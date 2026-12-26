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
imp 526 8
= 143 25
imp 528 8
all 529
imp 530 8
imp 531 284
+ 25 2
= 533 44
imp 534 8
all 535
imp 536 8
v n7
+ 538 22
= 539 209
= 50 66
imp 541 8
all 542
imp 543 8
imp 544 138
all 545
all 546
s 295
* 548 4
s 549
= 181 550
imp 551 8
all 552
imp 553 8
* 2 550
+ 555 25
= 12 556
imp 557 8
all 558
imp 559 8
imp 560 8
imp 554 561
imp 562 8
imp 563 8
imp 547 564
imp 565 8
imp 566 8
imp 98 567
imp 568 8
imp 569 8
all 570
imp 571 8
imp 572 8
all 573
imp 574 8
* 245 69
= 576 12
imp 577 8
imp 244 578
imp 579 8
imp 580 8
imp 575 581
imp 582 8
imp 583 8
imp 344 584
imp 585 8
imp 586 8
imp 540 587
imp 588 8
imp 589 8
all 590
imp 591 8
imp 592 8
all 593
imp 594 8
imp 595 8
all 596
imp 597 8
imp 598 8
all 599
imp 600 8
imp 537 601
imp 602 8
imp 532 603
imp 604 8
s 538
* 606 4
s 607
= 181 608
imp 609 8
all 610
imp 611 8
* 2 608
+ 613 25
= 12 614
imp 615 8
all 616
imp 617 8
imp 618 8
imp 612 619
imp 620 8
= 43 209
imp 622 8
all 623
imp 624 8
s 306
+ 626 2
= 627 69
imp 628 8
all 629
imp 630 8
imp 631 74
= 76 306
imp 633 8
all 634
imp 635 8
= 82 352
v n21
= 50 638
imp 639 8
all 640
imp 641 8
imp 642 138
all 643
all 644
v n19
s 646
* 647 4
s 648
= 143 649
imp 650 8
all 651
imp 652 8
* 2 649
+ 654 44
= 12 655
imp 656 8
all 657
imp 658 8
imp 659 8
imp 653 660
imp 661 8
imp 662 8
imp 645 663
imp 664 8
imp 665 8
imp 98 666
imp 667 8
imp 668 8
all 669
imp 670 8
imp 671 8
all 672
imp 673 8
imp 674 254
imp 675 8
imp 676 8
imp 637 677
imp 678 8
imp 679 8
all 680
imp 681 8
imp 682 8
all 683
imp 684 8
imp 685 8
all 686
imp 687 8
imp 688 8
all 689
imp 690 8
imp 636 691
imp 692 8
imp 632 693
imp 694 8
imp 695 289
imp 696 8
imp 697 8
all 698
imp 699 8
= 143 316
imp 701 8
all 702
imp 703 8
imp 704 74
+ 316 2
= 706 44
imp 707 8
all 708
imp 709 8
+ 173 22
= 711 209
= 50 646
imp 713 8
all 714
imp 715 8
imp 716 138
all 717
all 718
v n17
s 720
* 721 4
s 722
= 181 723
imp 724 8
all 725
imp 726 8
* 2 723
+ 728 25
= 12 729
imp 730 8
all 731
imp 732 8
imp 733 8
imp 727 734
imp 735 8
imp 736 8
imp 719 737
imp 738 8
imp 739 8
imp 98 740
imp 741 8
imp 742 8
all 743
imp 744 8
imp 745 8
all 746
imp 747 8
imp 748 251
imp 749 8
imp 750 8
imp 344 751
imp 752 8
imp 753 8
imp 712 754
imp 755 8
imp 756 8
all 757
imp 758 8
imp 759 8
all 760
imp 761 8
imp 762 8
all 763
imp 764 8
imp 765 8
all 766
imp 767 8
imp 710 768
imp 769 8
imp 705 770
imp 771 8
imp 772 406
imp 773 8
imp 774 8
imp 700 775
imp 776 8
imp 777 8
all 778
imp 779 8
imp 780 8
all 781
imp 782 8
imp 783 437
imp 784 8
imp 785 8
imp 65 786
imp 787 8
imp 788 8
all 789
imp 790 8
imp 791 8
all 792
imp 793 8
imp 625 794
all 795
imp 796 8
imp 621 797
imp 798 8
imp 799 8
imp 21 800
imp 801 8
imp 802 8
all 803
imp 804 8
imp 805 8
all 806
imp 807 8
= 24 608
imp 809 8
all 810
imp 811 8
+ 613 22
= 12 813
imp 814 8
all 815
imp 816 8
imp 817 8
imp 812 818
imp 819 8
imp 695 474
imp 821 8
imp 822 8
all 823
imp 824 8
imp 825 775
imp 826 8
imp 827 8
all 828
imp 829 8
imp 830 8
all 831
imp 832 8
imp 833 437
imp 834 8
imp 835 8
imp 65 836
imp 837 8
imp 838 8
all 839
imp 840 8
imp 841 8
all 842
imp 843 8
imp 625 844
all 845
imp 846 8
imp 820 847
imp 848 8
imp 849 8
imp 21 850
imp 851 8
imp 852 8
all 853
imp 854 8
imp 855 8
all 856
imp 857 8
+ 2 12
= 4 859
imp 858 860
imp 808 861
imp 605 862
imp 527 863
imp 522 864
all 865
all 866
all 867
all 868
all 869
= 86 4
imp 871 8
all 872
imp 873 8
= 4 276
imp 875 8
all 876
imp 877 8
imp 878 8
* 142 4
s 880
= 181 881
imp 882 8
all 883
imp 884 8
* 2 881
+ 886 25
= 12 887
imp 888 8
all 889
imp 890 8
imp 891 8
imp 885 892
imp 893 8
= 43 69
imp 895 8
all 896
imp 897 8
+ 317 2
= 899 69
imp 900 8
all 901
imp 902 8
imp 903 74
= 76 316
imp 905 8
all 906
imp 907 8
= 82 173
= 143 723
imp 910 8
all 911
imp 912 8
+ 728 44
= 12 914
imp 915 8
all 916
imp 917 8
imp 918 8
imp 913 919
imp 920 8
imp 921 8
imp 719 922
imp 923 8
imp 924 8
imp 98 925
imp 926 8
imp 927 8
all 928
imp 929 8
imp 930 8
all 931
imp 932 8
imp 933 254
imp 934 8
imp 935 8
imp 909 936
imp 937 8
imp 938 8
all 939
imp 940 8
imp 941 8
all 942
imp 943 8
imp 944 8
all 945
imp 946 8
imp 947 8
all 948
imp 949 8
imp 908 950
imp 951 8
imp 904 952
imp 953 8
imp 954 289
imp 955 8
imp 956 8
all 957
imp 958 8
= 143 1
imp 960 8
all 961
imp 962 8
imp 963 74
= 3 44
imp 965 8
all 966
imp 967 8
+ 1 22
= 969 209
= 50 1
imp 971 8
all 972
imp 973 8
imp 974 138
all 975
all 976
* 85 4
s 978
= 181 979
imp 980 8
all 981
imp 982 8
* 2 979
+ 984 25
= 12 985
imp 986 8
all 987
imp 988 8
imp 989 8
imp 983 990
imp 991 8
imp 992 8
imp 977 993
imp 994 8
imp 995 8
imp 98 996
imp 997 8
imp 998 8
all 999
imp 1000 8
imp 1001 8
all 1002
imp 1003 8
imp 1004 251
imp 1005 8
imp 1006 8
imp 344 1007
imp 1008 8
imp 1009 8
imp 970 1010
imp 1011 8
imp 1012 8
all 1013
imp 1014 8
imp 1015 8
all 1016
imp 1017 8
imp 1018 8
all 1019
imp 1020 8
imp 1021 8
all 1022
imp 1023 8
imp 968 1024
imp 1025 8
imp 964 1026
imp 1027 8
imp 1028 406
imp 1029 8
imp 1030 8
imp 959 1031
imp 1032 8
imp 1033 8
all 1034
imp 1035 8
imp 1036 8
all 1037
imp 1038 8
imp 1039 437
imp 1040 8
imp 1041 8
imp 65 1042
imp 1043 8
imp 1044 8
all 1045
imp 1046 8
imp 1047 8
all 1048
imp 1049 8
imp 898 1050
all 1051
imp 1052 8
imp 894 1053
imp 1054 8
imp 1055 8
imp 21 1056
imp 1057 8
imp 1058 8
all 1059
imp 1060 8
imp 1061 8
all 1062
imp 1063 8
= 24 881
imp 1065 8
all 1066
imp 1067 8
+ 886 22
= 12 1069
imp 1070 8
all 1071
imp 1072 8
imp 1073 8
imp 1068 1074
imp 1075 8
imp 954 474
imp 1077 8
imp 1078 8
all 1079
imp 1080 8
imp 1081 1031
imp 1082 8
imp 1083 8
all 1084
imp 1085 8
imp 1086 8
all 1087
imp 1088 8
imp 1089 437
imp 1090 8
imp 1091 8
imp 65 1092
imp 1093 8
imp 1094 8
all 1095
imp 1096 8
imp 1097 8
all 1098
imp 1099 8
imp 898 1100
all 1101
imp 1102 8
imp 1076 1103
imp 1104 8
imp 1105 8
imp 21 1106
imp 1107 8
imp 1108 8
all 1109
imp 1110 8
imp 1111 8
all 1112
imp 1113 8
imp 860 8
imp 1114 1115
imp 1116 8
imp 1117 8
imp 1064 1118
imp 1119 8
imp 1120 8
all 1121
imp 1122 8
imp 1123 8
all 1124
imp 1125 8
imp 879 1126
imp 874 1127
all 1128
imp 870 1129
imp 518 1130
imp 468 1131"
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
imp 2433 89
imp 1460 2139
* 59 375
= 2436 17
imp 2437 89
imp 403 2438
imp 2439 89
imp 2440 89
imp 1538 2441
imp 2442 89
imp 2443 89
imp 1503 2444
imp 2445 89
imp 2446 89
imp 1468 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 1466 2461
imp 2462 89
imp 2435 2463
imp 2464 89
= 7 298
imp 2466 89
all 2467
imp 2468 89
+ 1120 1
= 2470 375
imp 2471 89
all 2472
imp 2473 89
imp 2474 191
= 1104 1119
imp 2476 89
all 2477
imp 2478 89
= 1109 2169
v n21
= 169 2481
imp 2482 89
all 2483
imp 2484 89
imp 2485 292
all 2486
all 2487
v n19
s 2489
* 2490 5
s 2491
= 297 2492
imp 2493 89
all 2494
imp 2495 89
* 1 2492
+ 2497 234
= 17 2498
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
imp 2496 2503
imp 2504 89
imp 2505 89
imp 2488 2506
imp 2507 89
imp 2508 89
imp 252 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 2517 2109
imp 2518 89
imp 2519 89
imp 2480 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 2479 2534
imp 2535 89
imp 2475 2536
imp 2537 89
imp 2538 2144
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
= 297 1035
imp 2544 89
all 2545
imp 2546 89
imp 2547 191
+ 1035 1
= 2549 234
imp 2550 89
all 2551
imp 2552 89
+ 1148 112
= 2554 298
= 169 2489
imp 2556 89
all 2557
imp 2558 89
imp 2559 292
all 2560
all 2561
v n17
s 2563
* 2564 5
s 2565
= 336 2566
imp 2567 89
all 2568
imp 2569 89
* 1 2566
+ 2571 127
= 17 2572
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
imp 2570 2577
imp 2578 89
imp 2579 89
imp 2562 2580
imp 2581 89
imp 2582 89
imp 252 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 1618
imp 2592 89
imp 2593 89
imp 1503 2594
imp 2595 89
imp 2596 89
imp 2555 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 2553 2611
imp 2612 89
imp 2548 2613
imp 2614 89
imp 2615 2223
imp 2616 89
imp 2617 89
imp 2543 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 2626 2253
imp 2627 89
imp 2628 89
imp 692 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
imp 2469 2637
all 2638
imp 2639 89
imp 353 2640
imp 2641 89
imp 2642 89
imp 2054 2643
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
all 2649
imp 2650 89
= 374 340
imp 2652 89
all 2653
imp 2654 89
+ 345 112
= 17 2656
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
imp 2655 2661
imp 2662 89
imp 2538 2291
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2668 2618
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 2676 2253
imp 2677 89
imp 2678 89
imp 692 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2469 2687
all 2688
imp 2689 89
imp 2663 2690
imp 2691 89
imp 2692 89
imp 2054 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
= 5 42
imp 2701 2702
imp 2651 2703
imp 2465 2704
imp 2434 2705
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
+ 1 112
= 5 2835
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
= 297 2566
imp 2864 89
all 2865
imp 2866 89
+ 2571 234
= 17 2868
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
imp 2867 2873
imp 2874 89
imp 2875 89
imp 2562 2876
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
imp 2543 2226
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
imp 2543 2768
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
imp 2469 3025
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
imp 2668 2768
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
imp 2469 3058
all 3059
imp 3060 89
imp 2663 3061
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
+ 1 127
= 5 3073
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
= 1109 2563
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
+ 1 234
= 5 3308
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
= 17 3073
imp 3333 89
imp 3072 3334
imp 3335 89
imp 3336 89
imp 3332 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
spec 3319 5 2716
spec 3340 1 2716
mp 2801 2716 2716
mp 2834 2716 2716
= 17 8
= 336 51
imp 3348 89
all 3349
imp 3350 89
imp 3351 2139
= 2342 337
imp 2377 2441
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
imp 3386 89
= 237 127
imp 3388 89
all 3389
imp 3390 89
= 237 234
imp 3392 89
all 3393
imp 3394 89
= 112 0
imp 2738 3396
* 59 337
= 3398 17
imp 3399 89
imp 403 3400
imp 3401 89
imp 3402 89
imp 2377 3403
imp 3404 89
imp 3405 89
imp 1503 3406
imp 3407 89
imp 3408 89
imp 2744 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 2743 3423
imp 3424 89
imp 3397 3425
imp 3426 89
= 17 2835
imp 3072 3428
imp 3332 3429
imp 3427 3430
imp 2434 3431
imp 3395 3432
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
imp 2138 3499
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
imp 3510 89
= 1097 51
imp 3512 89
all 3513
imp 3514 89
imp 3515 2139
= 456 337
imp 3517 89
all 3518
imp 3519 89
= 2342 253
imp 1147 3356
imp 3522 89
imp 3523 89
imp 3521 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 3520 3538
imp 3539 89
imp 3516 3540
imp 3541 89
= 7 253
imp 3543 89
all 3544
imp 3545 89
s 1111
+ 3547 1
= 3548 375
imp 3549 89
all 3550
imp 3551 89
imp 3552 191
= 1104 1111
imp 3554 89
all 3555
imp 3556 89
= 1109 2078
v n23
= 169 3559
imp 3560 89
all 3561
imp 3562 89
imp 3563 292
all 3564
all 3565
s 2481
* 3567 5
s 3568
= 297 3569
imp 3570 89
all 3571
imp 3572 89
* 1 3569
+ 3574 234
= 17 3575
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
imp 3573 3580
imp 3581 89
imp 3582 89
imp 3566 3583
imp 3584 89
imp 3585 89
imp 252 3586
imp 3587 89
imp 3588 89
all 3589
imp 3590 89
imp 3591 89
all 3592
imp 3593 89
imp 3594 2109
imp 3595 89
imp 3596 89
imp 3558 3597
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
imp 3557 3611
imp 3612 89
imp 3553 3613
imp 3614 89
imp 3615 2144
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3620 2768
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
imp 3628 2253
imp 3629 89
imp 3630 89
imp 692 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3546 3639
all 3640
imp 3641 89
imp 1808 3642
imp 3643 89
imp 3644 89
imp 2054 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
= 374 1045
imp 3654 89
all 3655
imp 3656 89
+ 1050 112
= 17 3658
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
imp 3657 3663
imp 3664 89
imp 3615 2291
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 3670 2768
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3678 2253
imp 3679 89
imp 3680 89
imp 692 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
imp 3546 3689
all 3690
imp 3691 89
imp 3665 3692
imp 3693 89
imp 3694 89
imp 2054 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
imp 3703 2702
imp 3653 3704
imp 3542 3705
imp 3511 3706
imp 3506 3707
all 3708
all 3709
= 336 298
imp 3711 89
all 3712
imp 3713 89
= 298 2131
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
+ 299 1
= 3720 127
imp 3721 89
all 3722
imp 3723 89
imp 3724 2139
= 128 298
imp 3726 89
all 3727
imp 3728 89
= 1467 1035
= 169 2169
imp 3731 89
all 3732
imp 3733 89
imp 3734 292
all 3735
all 3736
* 3106 5
s 3738
= 297 3739
imp 3740 89
all 3741
imp 3742 89
* 1 3739
+ 3744 234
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
imp 252 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 3764 2444
imp 3765 89
imp 3766 89
imp 3730 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3729 3781
imp 3782 89
imp 3725 3783
imp 3784 89
= 7 1035
imp 3786 89
all 3787
imp 3788 89
+ 2170 1
= 3790 375
imp 3791 89
all 3792
imp 3793 89
imp 3794 191
= 1104 2169
imp 3796 89
all 3797
imp 3798 89
= 1109 2489
v n24
= 169 3801
imp 3802 89
all 3803
imp 3804 89
imp 3805 292
all 3806
all 3807
s 3118
* 3809 5
s 3810
= 297 3811
imp 3812 89
all 3813
imp 3814 89
* 1 3811
+ 3816 234
= 17 3817
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
imp 3815 3822
imp 3823 89
imp 3824 89
imp 3808 3825
imp 3826 89
imp 3827 89
imp 252 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3836 2109
imp 3837 89
imp 3838 89
imp 3800 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 3799 3853
imp 3854 89
imp 3795 3855
imp 3856 89
imp 3857 2144
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 3862 2618
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
all 3868
imp 3869 89
imp 3870 2253
imp 3871 89
imp 3872 89
imp 692 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3789 3881
all 3882
imp 3883 89
imp 1526 3884
imp 3885 89
imp 3886 89
imp 2054 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
= 374 1513
imp 3896 89
all 3897
imp 3898 89
+ 1518 112
= 17 3900
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
imp 3899 3905
imp 3906 89
imp 3857 2291
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3912 2618
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 3920 2253
imp 3921 89
imp 3922 89
imp 692 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 3789 3931
all 3932
imp 3933 89
imp 3907 3934
imp 3935 89
imp 3936 89
imp 2054 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 3945 2702
imp 3895 3946
imp 3785 3947
imp 3719 3948
imp 3714 3949
all 3950
all 3951
all 3952
mp 2712 2716 2716
spec 2711 112 3954
spec 3953 51 3955
spec 3710 17 3956
spec 3502 5 3957
spec 3433 1 3958
mp 3391 3959 2716
mp 3387 3960 2716
mp 3377 3961 2716
mp 2801 3962 2716
mp 2834 3963 2716
subst 3347 17 112 3382 3964
mp 2836 3346 3965
intro 3966
mp 2839 3345 3967
intro 3968
mp 2842 3344 3969
intro 3970
mp 3342 3343 3971
intro 3972
mp 3321 2716 3973
intro 3974
gen 3975
mp 3088 3220 3976
intro 3977
dne 3978
mp 3086 2716 3979
intro 3980
gen 3981
mp 2948 3006 3982
intro 3983
dne 3984
mp 2848 2716 3985
intro 3986
gen 3987
mp 2715 2718 3988
intro 3989
dne 3990
intro 3991
intro 3992
gen 3993
intro 3994
intro 3995
intro 3996
intro 3997
intro 2716
mp 2713 3998 3999
intro 4000
imp 2347 1461
imp 2377 1544
imp 4003 89
imp 4004 89
imp 326 4005
imp 4006 89
imp 4007 89
imp 2404 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
all 4020
imp 4021 89
imp 465 4022
imp 4023 89
imp 4002 4024
imp 4025 89
= 374 51
imp 4027 89
all 4028
imp 4029 89
imp 4030 1461
= 2342 375
imp 1070 4005
imp 4033 89
imp 4034 89
imp 4032 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
imp 716 4049
imp 4050 89
imp 4031 4051
imp 4052 89
imp 4030 191
imp 1070 2380
imp 4055 89
imp 4056 89
imp 4032 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 716 4071
imp 4072 89
imp 4054 4073
imp 4074 89
imp 4075 104
imp 4053 4076
imp 3351 1461
imp 1796 4005
imp 4079 89
imp 4080 89
imp 3353 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
imp 4092 89
all 4093
imp 4094 89
imp 583 4095
imp 4096 89
imp 4078 4097
imp 4098 89
imp 3351 191
imp 1796 2380
imp 4101 89
imp 4102 89
imp 3353 4103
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
imp 4114 89
all 4115
imp 4116 89
imp 583 4117
imp 4118 89
imp 4100 4119
imp 4120 89
imp 4121 104
imp 4099 4122
all 4123
= 297 112
imp 4125 89
all 4126
imp 4127 89
imp 4128 1461
= 113 234
imp 4130 89
all 4131
imp 4132 89
= 1771 298
imp 1503 1823
imp 4135 89
imp 4136 89
imp 4134 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4133 4151
imp 4152 89
imp 4129 4153
imp 4154 89
imp 4128 191
imp 1503 1848
imp 4157 89
imp 4158 89
imp 4134 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4133 4173
imp 4174 89
imp 4156 4175
imp 4176 89
imp 4177 104
imp 4155 4178
all 4179
all 4180
spec 1874 5 2716
spec 4181 51 4182
spec 4124 1 4183
spec 4077 5 4184
mp 2425 4185 2716
spec 2401 5 2716
mp 4026 4186 4187
intro 4188
gen 4189
gen 4190
mp 2429 4001 4191
intro 4192
s 6
+ 4194 1
= 4195 51
imp 4196 89
all 4197
imp 4198 89
= 193 0
imp 4199 4200
= 2342 335
= 169 1043
imp 4203 89
all 4204
imp 4205 89
imp 4206 292
all 4207
all 4208
s 338
* 4210 5
s 4211
= 297 4212
imp 4213 89
all 4214
imp 4215 89
* 1 4212
+ 4217 234
= 17 4218
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
imp 4216 4223
imp 4224 89
imp 4225 89
imp 4209 4226
imp 4227 89
imp 4228 89
imp 252 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
* 59 335
= 4238 17
imp 4239 89
imp 403 4240
imp 4241 89
imp 4242 89
imp 2377 4243
imp 4244 89
imp 4245 89
imp 4237 4246
imp 4247 89
imp 4248 89
imp 4202 4249
imp 4250 89
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 460 4263
imp 4264 89
imp 4201 4265
imp 4266 89
imp 2401 4267
all 4268
= 456 51
imp 4270 89
all 4271
imp 4272 89
imp 4273 231
= 456 0
imp 4275 89
all 4276
imp 4277 89
= 2342 0
= 297 239
imp 4280 89
all 4281
imp 4282 89
+ 244 234
= 17 4284
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
imp 4283 4289
imp 4290 89
imp 4291 89
imp 443 4292
imp 4293 89
imp 4294 89
imp 252 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 2377 409
imp 4304 89
imp 4305 89
imp 4303 4306
imp 4307 89
imp 4308 89
imp 4279 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
imp 4278 4323
imp 4324 89
imp 4274 4325
imp 4326 89
ind 2401
imp 469 231
imp 216 89
all 4330
imp 4331 89
= 233 0
imp 4303 412
imp 4334 89
imp 4335 89
imp 4333 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 4332 4350
imp 4351 89
imp 4329 4352
imp 4353 89
imp 469 4354
spec 435 0 2716
spec 4355 51 4356
spec 92 51 2716
mp 4273 4357 4358
mp 4327 4328 4359
+ 276 1
= 4361 51
imp 4362 89
all 4363
imp 4364 89
imp 4365 191
= 456 168
imp 4367 89
all 4368
imp 4369 89
= 2342 296
= 169 1511
imp 4372 89
all 4373
imp 4374 89
imp 4375 292
all 4376
all 4377
s 299
* 4379 5
s 4380
= 297 4381
imp 4382 89
all 4383
imp 4384 89
* 1 4381
+ 4386 234
= 17 4387
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
imp 4385 4392
imp 4393 89
imp 4394 89
imp 4378 4395
imp 4396 89
imp 4397 89
imp 252 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 4406 2380
imp 4407 89
imp 4408 89
imp 4371 4409
imp 4410 89
imp 4411 89
all 4412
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
imp 4370 4423
imp 4424 89
imp 4366 4425
imp 4426 89
= 1 6
= 6 1
+ 1 51
spec 15 1 2716
spec 14 51 4431
+ 5 51
= 1 4433
= 4433 1
+ 1 0
s 4436
+ 5 0
s 4438
= 4439 193
add0 1
law 4441
refl 4437
law 4443
subst 4440 4436 1 4442 4444
addS 1 0
law 4446
subst 4435 4437 193 4445 4447
refl 4430
law 4449
subst 4434 4430 193 4448 4450
subst 4429 4430 456 4432 4451
refl 193
law 4453
subst 4428 193 456 4452 4454
imp 440 1231
= 2 17
imp 4457 89
all 4458
imp 4459 89
= 1233 234
imp 326 1291
imp 4462 89
imp 4463 89
imp 4461 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 4460 4478
imp 4479 89
imp 4456 4480
imp 4481 89
imp 4365 4275
+ 51 127
* 59 4484
= 4485 17
imp 4486 89
imp 403 4487
imp 4488 89
imp 4489 89
imp 2377 4490
imp 4491 89
imp 4492 89
imp 4406 4493
imp 4494 89
imp 4495 89
imp 4371 4496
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
imp 4507 89
all 4508
imp 4509 89
imp 4370 4510
imp 4511 89
imp 4483 4512
imp 4513 89
imp 2425 4514
imp 4482 4515
= 374 0
imp 4517 89
all 4518
imp 4519 89
imp 4520 1461
= 2 112
imp 4522 89
all 4523
imp 4524 89
= 1233 375
imp 1282 1544
imp 4527 89
imp 4528 89
imp 1070 4529
imp 4530 89
imp 4531 89
imp 4526 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
imp 4525 4546
imp 4547 89
imp 4521 4548
imp 4549 89
+ 2237 1
= 4551 51
imp 4552 89
all 4553
imp 4554 89
imp 4555 216
= 456 373
imp 4557 89
all 4558
imp 4559 89
= 2342 376
= 297 1923
imp 4562 89
all 4563
imp 4564 89
+ 1928 234
= 17 4566
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
imp 4565 4571
imp 4572 89
imp 4573 89
imp 1920 4574
imp 4575 89
imp 4576 89
imp 252 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
imp 2377 1692
imp 4586 89
imp 4587 89
imp 4585 4588
imp 4589 89
imp 4590 89
imp 4561 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 4560 4605
imp 4606 89
imp 4556 4607
imp 4608 89
imp 4075 4609
imp 4550 4610
all 4611
spec 2036 1 2716
spec 2035 0 4613
spec 4612 51 4614
spec 4516 1 4615
spec 1312 1 2716
mp 1312 4616 4617
mp 2401 4618 2716
subst 4427 456 193 4455 4619
intro 4620
gen 4621
mp 4269 4360 4622
mp 2402 4193 4623
intro 4624
mp 2336 4625 3999
intro 4626
mp 2285 4627 3999
intro 4628
= 4551 17
imp 4630 89
all 4631
imp 4632 89
imp 4633 191
= 25 373
imp 4635 89
all 4636
imp 4637 89
= 1033 376
imp 4585 1735
imp 4640 89
imp 4641 89
imp 4639 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
imp 4638 4656
imp 4657 89
imp 4634 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
all 4663
imp 2041 4664
all 4665
imp 465 191
= 25 0
imp 4668 89
all 4669
imp 4670 89
= 1033 0
imp 4303 1735
imp 4673 89
imp 4674 89
imp 4672 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
imp 4671 4689
imp 4690 89
imp 4667 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
all 4696
ind 2041
spec 4694 0 2716
spec 4355 1 4356
= 0 1
imp 4701 89
imp 4702 469
imp 97 4703
spec 210 0 2716
spec 4704 1 4705
spec 97 1 2716
mp 97 4706 4707
refl 0
law 4709
subst 191 0 1 2716 4710
mp 191 2716 4711
intro 4712
mp 4702 4708 4713
mp 469 4700 4714
mp 4354 4699 4715
intro 4716
mp 4696 2716 4717
intro 4718
imp 469 1231
imp 4303 1880
imp 4721 89
imp 4722 89
imp 4333 4723
imp 4724 89
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 4332 4737
imp 4738 89
imp 4720 4739
imp 4740 89
spec 4694 51 2716
refl 1
law 4743
subst 2426 1 0 2716 4744
spec 1312 0 2716
subst 4741 0 1 4745 4746
mp 4741 4742 4747
intro 4748
mp 4696 2716 4749
intro 4750
mp 192 4719 4751
intro 4752
dne 4753
gen 4754
mp 4697 4698 4755
spec 198 1 2716
mp 192 4757 2716
= 1973 112
imp 4759 89
all 4760
imp 4761 89
imp 4762 191
= 113 335
imp 4764 89
all 4765
imp 4766 89
= 1771 338
imp 2007 1848
imp 4769 89
imp 4770 89
imp 4768 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 4767 4785
imp 4786 89
imp 4763 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
= 336 17
imp 4793 89
all 4794
imp 4795 89
imp 4796 191
= 25 127
imp 4798 89
all 4799
imp 4800 89
= 1033 337
imp 1796 1735
imp 4803 89
imp 4804 89
imp 4802 4805
imp 4806 89
imp 4807 89
all 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
imp 4801 4819
imp 4820 89
imp 4797 4821
imp 4822 89
imp 4823 89
all 4824
= 297 17
imp 4826 89
all 4827
imp 4828 89
imp 4829 191
= 25 234
imp 4831 89
all 4832
imp 4833 89
= 1033 298
imp 1503 1735
imp 4836 89
imp 4837 89
imp 4835 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 4834 4852
imp 4853 89
imp 4830 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
spec 4859 1 2716
= 1644 127
imp 4861 89
all 4862
imp 4863 89
imp 4864 191
= 128 296
imp 4866 89
all 4867
imp 4868 89
= 1467 299
imp 1538 1618
imp 4871 89
imp 4872 89
imp 1685 4873
imp 4874 89
imp 4875 89
imp 4870 4876
imp 4877 89
imp 4878 89
all 4879
imp 4880 89
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 4869 4890
imp 4891 89
imp 4865 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
= 297 373
imp 4898 89
all 4899
imp 4900 89
imp 4901 191
= 374 234
imp 4903 89
all 4904
imp 4905 89
= 1912 298
imp 1503 1951
imp 4908 89
imp 4909 89
imp 4907 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4906 4924
imp 4925 89
imp 4902 4926
imp 4927 89
imp 4928 89
all 4929
= 3438 17
imp 4931 89
all 4932
imp 4933 89
imp 4934 191
= 25 375
imp 4936 89
all 4937
imp 4938 89
= 1033 327
imp 3472 1735
imp 4941 89
imp 4942 89
imp 4940 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4939 4957
imp 4958 89
imp 4935 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
spec 4964 6 2716
s 376
+ 4966 1
= 4967 234
imp 4968 89
all 4969
imp 4970 89
imp 4971 191
+ 234 1
= 4973 376
imp 4974 89
all 4975
imp 4976 89
+ 298 112
= 4978 1043
= 169 3106
imp 4980 89
all 4981
imp 4982 89
imp 4983 292
all 4984
all 4985
s 1157
* 4987 5
s 4988
= 297 4989
imp 4990 89
all 4991
imp 4992 89
* 1 4989
+ 4994 234
= 17 4995
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
imp 4993 5000
imp 5001 89
imp 5002 89
imp 4986 5003
imp 5004 89
imp 5005 89
imp 252 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
= 336 1478
imp 5015 89
all 5016
imp 5017 89
+ 1483 127
= 17 5019
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
imp 5018 5024
imp 5025 89
imp 5026 89
imp 1475 5027
imp 5028 89
imp 5029 89
imp 252 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
imp 5038 1618
imp 5039 89
imp 5040 89
imp 5014 5041
imp 5042 89
imp 5043 89
imp 4979 5044
imp 5045 89
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 4977 5058
imp 5059 89
imp 4972 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 4864 216
imp 1538 1692
imp 5067 89
imp 5068 89
imp 1685 5069
imp 5070 89
imp 5071 89
imp 4870 5072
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
imp 4869 5086
imp 5087 89
imp 5066 5088
imp 5089 89
spec 5063 8 2716
= 4967 5
imp 5092 89
all 5093
imp 5094 89
= 18 0
imp 5095 5096
= 8 376
imp 5098 89
all 5099
imp 5100 89
= 233 1043
+ 375 234
* 59 5103
= 5104 17
imp 5105 89
imp 403 5106
imp 5107 89
imp 5108 89
imp 365 5109
imp 5110 89
imp 5111 89
imp 5014 5112
imp 5113 89
imp 5114 89
imp 5102 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
all 5127
imp 5128 89
imp 5101 5129
imp 5130 89
imp 5097 5131
imp 5132 89
refl 112
law 5134
subst 3378 112 168 2716 5135
= 3438 127
imp 5137 89
all 5138
imp 5139 89
imp 5140 2139
= 128 375
imp 5142 89
all 5143
imp 5144 89
= 1467 327
imp 3472 2444
imp 5147 89
imp 5148 89
imp 5146 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
imp 5145 5163
imp 5164 89
imp 5141 5165
imp 5166 89
= 3438 335
imp 5168 89
all 5169
imp 5170 89
imp 5171 191
= 336 375
imp 5173 89
all 5174
imp 5175 89
= 1578 327
imp 3472 1621
imp 5178 89
imp 5179 89
imp 5177 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 5176 5194
imp 5195 89
imp 5172 5196
imp 5197 89
= 4967 335
imp 5199 89
all 5200
imp 5201 89
imp 5202 4668
= 336 376
imp 5204 89
all 5205
imp 5206 89
= 1578 1043
+ 375 127
* 59 5209
= 5210 17
imp 5211 89
imp 403 5212
imp 5213 89
imp 5214 89
imp 1614 5215
imp 5216 89
imp 5217 89
imp 5014 5218
imp 5219 89
imp 5220 89
imp 5208 5221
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
imp 5207 5235
imp 5236 89
imp 5203 5237
imp 5238 89
imp 5198 5239
imp 5167 5240
= 1097 234
imp 5242 89
all 5243
imp 5244 89
imp 5245 1461
= 4973 337
imp 5247 89
all 5248
imp 5249 89
= 4978 253
imp 5038 1544
imp 5252 89
imp 5253 89
imp 1147 5254
imp 5255 89
imp 5256 89
imp 5251 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
imp 5250 5271
imp 5272 89
imp 5246 5273
imp 5274 89
= 1097 296
imp 5276 89
all 5277
imp 5278 89
imp 5279 191
= 297 337
imp 5281 89
all 5282
imp 5283 89
+ 299 112
= 5285 253
= 336 1660
imp 5287 89
all 5288
imp 5289 89
+ 1665 127
= 17 5291
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
imp 5290 5296
imp 5297 89
imp 5298 89
imp 1657 5299
imp 5300 89
imp 5301 89
imp 252 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
imp 5310 1618
imp 5311 89
imp 5312 89
imp 1147 5313
imp 5314 89
imp 5315 89
imp 5286 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
imp 5284 5330
imp 5331 89
imp 5280 5332
imp 5333 89
+ 4210 1
= 5335 296
imp 5336 89
all 5337
imp 5338 89
imp 5339 216
= 297 338
imp 5341 89
all 5342
imp 5343 89
= 5285 1511
= 169 3547
imp 5346 89
all 5347
imp 5348 89
imp 5349 292
all 5350
all 5351
s 1120
* 5353 5
s 5354
= 297 5355
imp 5356 89
all 5357
imp 5358 89
* 1 5355
+ 5360 234
= 17 5361
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
imp 5359 5366
imp 5367 89
imp 5368 89
imp 5352 5369
imp 5370 89
imp 5371 89
imp 252 5372
imp 5373 89
imp 5374 89
all 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
imp 5310 1692
imp 5381 89
imp 5382 89
imp 5380 5383
imp 5384 89
imp 5385 89
imp 5345 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 5344 5400
imp 5401 89
imp 5340 5402
imp 5403 89
imp 5334 5404
imp 5275 5405
all 5406
= 3720 112
imp 5408 89
all 5409
imp 5410 89
imp 5411 1461
= 113 298
imp 5413 89
all 5414
imp 5415 89
= 1771 1035
imp 3764 1823
imp 5418 89
imp 5419 89
imp 5417 5420
imp 5421 89
imp 5422 89
all 5423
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
imp 5416 5434
imp 5435 89
imp 5412 5436
imp 5437 89
= 3720 373
imp 5439 89
all 5440
imp 5441 89
imp 5442 191
= 374 298
imp 5444 89
all 5445
imp 5446 89
= 1912 1035
imp 3764 1951
imp 5449 89
imp 5450 89
imp 5448 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5447 5465
imp 5466 89
imp 5443 5467
imp 5468 89
+ 4379 1
= 5470 373
imp 5471 89
all 5472
imp 5473 89
imp 5474 216
= 374 299
imp 5476 89
all 5477
imp 5478 89
= 1912 1476
= 169 2170
imp 5481 89
all 5482
imp 5483 89
imp 5484 292
all 5485
all 5486
s 3106
* 5488 5
s 5489
= 297 5490
imp 5491 89
all 5492
imp 5493 89
* 1 5490
+ 5495 234
= 17 5496
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
imp 5494 5501
imp 5502 89
imp 5503 89
imp 5487 5504
imp 5505 89
imp 5506 89
imp 252 5507
imp 5508 89
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
imp 5515 2010
imp 5516 89
imp 5517 89
imp 5480 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
imp 5479 5532
imp 5533 89
imp 5475 5534
imp 5535 89
imp 5469 5536
imp 5438 5537
all 5538
all 5539
spec 2036 127 2716
spec 5540 17 5541
spec 5407 5 5542
spec 5241 1 5543
mp 4155 5544 2716
mp 4928 5545 2716
subst 5133 168 112 5136 5546
mp 5090 5091 5547
intro 5548
mp 5065 2716 5549
intro 5550
gen 5551
mp 4930 4965 5552
intro 5553
dne 5554
mp 4897 2716 5555
intro 5556
gen 5557
mp 4825 4860 5558
intro 5559
dne 5560
mp 4792 2716 5561
intro 5562
gen 5563
mp 196 4758 5564
intro 5565
dne 5566
mp 4663 2716 5567
intro 5568
= 4361 5
imp 5570 89
all 5571
imp 5572 89
imp 5573 1231
= 8 168
imp 5575 89
all 5576
imp 5577 89
= 233 296
imp 4406 1880
imp 5580 89
imp 5581 89
imp 5579 5582
imp 5583 89
imp 5584 89
all 5585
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
imp 5578 5596
imp 5597 89
imp 5574 5598
imp 5599 89
spec 4661 51 2716
= 4551 5
imp 5602 89
all 5603
imp 5604 89
imp 5605 1231
= 8 373
imp 5607 89
all 5608
imp 5609 89
= 233 376
imp 4585 1880
imp 5612 89
imp 5613 89
imp 5611 5614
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
imp 5625 89
all 5626
imp 5627 89
imp 5610 5628
imp 5629 89
imp 5606 5630
imp 5631 89
spec 1312 6 2716
subst 5632 0 1 4745 5633
mp 5600 5601 5634
intro 5635
mp 4663 2716 5636
intro 5637
mp 192 5569 5638
intro 5639
dne 5640
gen 5641
intro 5642
gen 5643
mp 4666 4756 5644
mp 2042 4629 5645
intro 5646
imp 1765 89
= 112 17
imp 5649 89
= 17 112
imp 5651 89
= 112 1
imp 5653 89
= 336 5
imp 5655 89
all 5656
imp 5657 89
imp 5654 5658
imp 853 5659
spec 210 17 2716
spec 5660 112 5661
= 297 5
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
= 8 234
imp 5668 89
all 5669
imp 5670 89
imp 5667 5671
spec 1316 112 2716
spec 5672 17 5673
mp 5648 5674 2716
mp 1770 5662 5675
= 1 112
refl 17
law 5678
subst 5677 17 112 2716 5679
mp 5649 2716 5680
intro 5681
mp 5652 5676 5682
imp 1648 5096
imp 1614 5109
imp 5685 89
imp 5686 89
imp 1685 5687
imp 5688 89
imp 5689 89
imp 1650 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
imp 785 5704
imp 5705 89
imp 5684 5706
imp 5707 89
imp 1572 1461
imp 1614 1544
imp 5710 89
imp 5711 89
imp 1503 5712
imp 5713 89
imp 5714 89
imp 1579 5715
imp 5716 89
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
imp 1577 5729
imp 5730 89
imp 5709 5731
imp 5732 89
+ 335 5
= 5734 234
= 3438 234
imp 5736 89
all 5737
imp 5738 89
imp 5739 3396
= 4973 375
imp 5741 89
all 5742
imp 5743 89
= 4978 327
imp 5038 3403
imp 5746 89
imp 5747 89
imp 3472 5748
imp 5749 89
imp 5750 89
imp 5745 5751
imp 5752 89
imp 5753 89
all 5754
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
imp 5744 5765
imp 5766 89
imp 5740 5767
imp 5768 89
= 3438 296
imp 5770 89
all 5771
imp 5772 89
imp 5773 191
= 297 375
imp 5775 89
all 5776
imp 5777 89
= 5285 327
imp 3472 5313
imp 5780 89
imp 5781 89
imp 5779 5782
imp 5783 89
imp 5784 89
all 5785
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
imp 5778 5796
imp 5797 89
imp 5774 5798
imp 5799 89
= 4967 296
imp 5801 89
all 5802
imp 5803 89
= 113 0
imp 5804 5805
= 297 376
imp 5807 89
all 5808
imp 5809 89
= 5285 1043
+ 337 127
* 59 5812
= 5813 17
imp 5814 89
imp 403 5815
imp 5816 89
imp 5817 89
imp 5310 5818
imp 5819 89
imp 5820 89
imp 5014 5821
imp 5822 89
imp 5823 89
imp 5811 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
imp 5810 5838
imp 5839 89
imp 5806 5840
imp 5841 89
imp 5800 5842
imp 5769 5843
imp 5735 5844
+ 296 17
= 5846 375
imp 1101 1461
imp 1184 1544
imp 5849 89
imp 5850 89
imp 1147 5851
imp 5852 89
imp 5853 89
imp 1110 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 1108 5868
imp 5869 89
imp 5848 5870
imp 5871 89
= 1097 376
imp 5873 89
all 5874
imp 5875 89
imp 5876 191
= 3438 337
imp 5878 89
all 5879
imp 5880 89
+ 1043 112
= 5882 253
= 336 4989
imp 5884 89
all 5885
imp 5886 89
+ 4994 127
= 17 5888
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
imp 5887 5893
imp 5894 89
imp 5895 89
imp 4986 5896
imp 5897 89
imp 5898 89
imp 252 5899
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
imp 5907 1618
imp 5908 89
imp 5909 89
imp 1147 5910
imp 5911 89
imp 5912 89
imp 5883 5913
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
imp 5881 5927
imp 5928 89
imp 5877 5929
imp 5930 89
= 5335 376
imp 5932 89
all 5933
imp 5934 89
imp 5935 216
= 3438 338
imp 5937 89
all 5938
imp 5939 89
= 5882 1511
imp 5907 1692
imp 5942 89
imp 5943 89
imp 5380 5944
imp 5945 89
imp 5946 89
imp 5941 5947
imp 5948 89
imp 5949 89
all 5950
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
imp 5940 5961
imp 5962 89
imp 5936 5963
imp 5964 89
imp 5931 5965
imp 5872 5966
imp 5847 5967
all 5968
+ 376 17
= 5970 337
= 3720 337
imp 5972 89
all 5973
imp 5974 89
imp 5975 1461
+ 337 1
= 5977 298
imp 5978 89
all 5979
imp 5980 89
+ 253 112
= 5982 1035
= 336 1122
imp 5984 89
all 5985
imp 5986 89
+ 1127 127
= 17 5988
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
imp 5987 5993
imp 5994 89
imp 5995 89
imp 1118 5996
imp 5997 89
imp 5998 89
imp 252 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
imp 6007 1544
imp 6008 89
imp 6009 89
imp 3764 6010
imp 6011 89
imp 6012 89
imp 5983 6013
imp 6014 89
imp 6015 89
all 6016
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
imp 5981 6027
imp 6028 89
imp 5976 6029
imp 6030 89
= 3720 338
imp 6032 89
all 6033
imp 6034 89
imp 6035 191
= 1097 298
imp 6037 89
all 6038
imp 6039 89
+ 1511 112
= 6041 1035
= 336 5355
imp 6043 89
all 6044
imp 6045 89
+ 5360 127
= 17 6047
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
imp 6046 6052
imp 6053 89
imp 6054 89
imp 5352 6055
imp 6056 89
imp 6057 89
imp 252 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
imp 6066 1618
imp 6067 89
imp 6068 89
imp 3764 6069
imp 6070 89
imp 6071 89
imp 6042 6072
imp 6073 89
imp 6074 89
all 6075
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
imp 6040 6086
imp 6087 89
imp 6036 6088
imp 6089 89
= 5470 338
imp 6091 89
all 6092
imp 6093 89
imp 6094 216
= 1097 299
imp 6096 89
all 6097
imp 6098 89
= 6041 1476
imp 6066 1692
imp 6101 89
imp 6102 89
imp 5515 6103
imp 6104 89
imp 6105 89
imp 6100 6106
imp 6107 89
imp 6108 89
all 6109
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
imp 6099 6120
imp 6121 89
imp 6095 6122
imp 6123 89
imp 6090 6124
imp 6031 6125
imp 5971 6126
all 6127
all 6128
= 1455 298
+ 1043 1
= 6131 127
imp 6132 89
all 6133
imp 6134 89
imp 6135 1461
= 128 327
imp 6137 89
all 6138
imp 6139 89
= 1467 1156
= 169 2563
imp 6142 89
all 6143
imp 6144 89
imp 6145 292
all 6146
all 6147
* 3547 5
s 6149
= 297 6150
imp 6151 89
all 6152
imp 6153 89
* 1 6150
+ 6155 234
= 17 6156
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
imp 6154 6161
imp 6162 89
imp 6163 89
imp 6148 6164
imp 6165 89
imp 6166 89
imp 252 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
imp 6175 1547
imp 6176 89
imp 6177 89
imp 6141 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
all 6184
imp 6185 89
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
imp 6140 6192
imp 6193 89
imp 6136 6194
imp 6195 89
= 6131 335
imp 6197 89
all 6198
imp 6199 89
imp 6200 191
= 336 327
imp 6202 89
all 6203
imp 6204 89
= 1578 1156
imp 6175 1621
imp 6207 89
imp 6208 89
imp 6206 6209
imp 6210 89
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
all 6221
imp 6222 89
imp 6205 6223
imp 6224 89
imp 6201 6225
imp 6226 89
+ 1921 1
= 6228 335
imp 6229 89
all 6230
imp 6231 89
imp 6232 216
= 336 1043
imp 6234 89
all 6235
imp 6236 89
= 1578 1157
= 169 2564
imp 6239 89
all 6240
imp 6241 89
imp 6242 292
all 6243
all 6244
s 3547
* 6246 5
s 6247
= 297 6248
imp 6249 89
all 6250
imp 6251 89
* 1 6248
+ 6253 234
= 17 6254
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
imp 6252 6259
imp 6260 89
imp 6261 89
imp 6245 6262
imp 6263 89
imp 6264 89
imp 252 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 6273 1695
imp 6274 89
imp 6275 89
imp 6238 6276
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
imp 6237 6290
imp 6291 89
imp 6233 6292
imp 6293 89
imp 6227 6294
imp 6196 6295
imp 6130 6296
all 6297
all 6298
all 6299
spec 1723 127 2716
spec 6300 112 6301
spec 6129 1 6302
spec 5969 17 6303
spec 5845 5 6304
mp 1908 6305 2716
mp 2465 6306 2716
mp 5733 6307 2716
mp 5708 2716 6308
intro 6309
gen 6310
mp 1910 5683 6311
intro 6312
dne 6313
mp 2031 2716 6314
intro 6315
imp 1648 191
imp 1685 1621
imp 6318 89
imp 6319 89
imp 1650 6320
imp 6321 89
imp 6322 89
all 6323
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
imp 785 6334
imp 6335 89
imp 6317 6336
imp 6337 89
= 1 18
= 13 51
= 1 17
= 374 112
imp 6342 89
all 6343
imp 6344 89
imp 6345 1231
= 113 112
imp 6347 89
all 6348
imp 6349 89
= 1771 375
imp 1820 1288
imp 6352 89
imp 6353 89
imp 1070 6354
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
imp 6345 1461
imp 1070 1823
imp 6377 89
imp 6378 89
imp 6351 6379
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
imp 6390 89
all 6391
imp 6392 89
imp 6350 6393
imp 6394 89
imp 6376 6395
imp 6396 89
= 336 127
imp 6398 89
all 6399
imp 6400 89
imp 6401 2139
= 128 127
imp 6403 89
all 6404
imp 6405 89
= 1467 337
imp 1796 2444
imp 6408 89
imp 6409 89
imp 6407 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
all 6422
imp 6423 89
imp 6406 6424
imp 6425 89
imp 6402 6426
imp 6427 89
imp 6401 191
imp 1796 4873
imp 6430 89
imp 6431 89
imp 6407 6432
imp 6433 89
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
all 6441
imp 6442 89
imp 6443 89
all 6444
imp 6445 89
imp 6406 6446
imp 6447 89
imp 6429 6448
imp 6449 89
imp 6450 2136
imp 6428 6451
= 297 234
imp 6453 89
all 6454
imp 6455 89
imp 6456 1461
= 4973 234
imp 6458 89
all 6459
imp 6460 89
= 4978 298
imp 1503 5254
imp 6463 89
imp 6464 89
imp 6462 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
all 6477
imp 6478 89
imp 6461 6479
imp 6480 89
imp 6457 6481
imp 6482 89
imp 6456 191
imp 1503 5041
imp 6485 89
imp 6486 89
imp 6462 6487
imp 6488 89
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 6461 6501
imp 6502 89
imp 6484 6503
imp 6504 89
imp 6505 104
imp 6483 6506
all 6507
= 3438 112
imp 6509 89
all 6510
imp 6511 89
imp 6512 1461
= 113 375
imp 6514 89
all 6515
imp 6516 89
= 1771 327
imp 3472 1823
imp 6519 89
imp 6520 89
imp 6518 6521
imp 6522 89
imp 6523 89
all 6524
imp 6525 89
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
all 6533
imp 6534 89
imp 6517 6535
imp 6536 89
imp 6513 6537
imp 6538 89
imp 6512 191
imp 3472 1848
imp 6541 89
imp 6542 89
imp 6518 6543
imp 6544 89
imp 6545 89
all 6546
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
imp 6517 6557
imp 6558 89
imp 6540 6559
imp 6560 89
imp 6561 104
imp 6539 6562
all 6563
all 6564
spec 1874 17 2716
spec 6565 17 6566
spec 6508 5 6567
spec 6452 51 6568
= 7 127
imp 6570 89
all 6571
imp 6572 89
imp 6573 2139
= 1467 127
imp 1258 2444
imp 6576 89
imp 6577 89
imp 6575 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
all 6587
imp 6588 89
imp 6589 89
all 6590
imp 6591 89
imp 853 6592
imp 6593 89
imp 6574 6594
imp 6595 89
subst 6596 112 17 2716 2716
mp 6397 6569 6597
spec 1901 17 2716
mp 6375 6598 6599
refl 5
law 6601
subst 6341 5 51 6600 6602
imp 1642 191
imp 1572 6604
imp 4961 191
imp 4934 6606
all 6607
spec 1760 112 2716
spec 6608 168 6609
spec 6605 1 6610
= 7 335
imp 6612 89
all 6613
imp 6614 89
subst 3378 112 17 2716 5135
spec 92 168 2716
subst 6615 17 112 6616 6617
mp 1906 6611 6618
mp 1972 6619 2716
subst 2426 1 0 6620 4744
add0 51
law 6622
subst 4270 0 1 6621 6623
subst 6340 51 5 6603 6624
refl 8
law 6626
subst 6339 8 51 6625 6627
imp 6615 1231
= 1578 127
imp 1614 1288
imp 6631 89
imp 6632 89
imp 1258 6633
imp 6634 89
imp 6635 89
imp 6630 6636
imp 6637 89
imp 6638 89
all 6639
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
imp 5658 6650
imp 6651 89
imp 6629 6652
imp 6653 89
= 373 193
refl 168
law 6656
subst 6655 17 112 6616 6657
spec 1901 168 2716
subst 6654 168 373 6658 6659
subst 6338 51 8 6628 6660
mp 2031 2716 6661
intro 6662
mp 5650 6316 6663
intro 6664
dne 6665
mp 2031 2716 6666
intro 6667
= 13 0
imp 1460 191
imp 1503 4873
imp 6671 89
imp 6672 89
imp 1468 6673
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
imp 1466 6687
imp 6688 89
imp 6670 6689
imp 6690 89
imp 6691 191
imp 1460 6692
spec 6608 17 6609
spec 6693 5 6694
mp 1765 6695 2716
mp 1844 6696 2716
subst 6341 5 0 6697 6602
= 2 0
= 113 373
imp 6700 89
all 6701
imp 6702 89
imp 853 5666
imp 1460 6704
= 3438 5
imp 6706 89
all 6707
imp 6708 89
imp 108 6709
imp 4934 6710
all 6711
spec 125 373 2716
spec 6712 17 6713
spec 6705 168 6714
mp 1765 6715 2716
spec 102 17 2716
mp 6703 6716 6717
mp 1906 6611 6718
mp 1972 6719 2716
subst 2426 1 0 6720 4744
add0 0
law 6722
subst 6699 0 1 6721 6723
subst 6669 0 5 6698 6724
subst 6339 8 0 6725 6627
= 1644 5
imp 6727 89
all 6728
imp 6729 89
imp 6730 231
= 8 296
imp 6732 89
all 6733
imp 6734 89
= 233 299
imp 1685 412
imp 6737 89
imp 6738 89
imp 6736 6739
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
imp 6735 6753
imp 6754 89
imp 6731 6755
imp 6756 89
imp 6730 6757
spec 435 373 2716
spec 6758 168 6759
= 1644 6
imp 6761 89
all 6762
imp 6763 89
imp 5666 6764
spec 175 373 2716
spec 6765 17 6766
mp 1765 6767 2716
mp 1977 6760 6768
subst 6338 0 8 6726 6769
mp 2031 2716 6770
intro 6771
mp 5648 6668 6772
intro 6773
dne 6774
intro 6775
intro 6776
gen 6777
gen 6778
gen 6779
gen 6780
mp 2037 5647 6781
intro 6782
spec 1031 1 2716
= 169 17
imp 6785 89
all 6786
imp 6787 89
imp 6788 1231
= 25 17
imp 6790 89
all 6791
imp 6792 89
= 1033 234
imp 1094 1288
imp 6795 89
imp 6796 89
imp 326 6797
imp 6798 89
imp 6799 89
imp 6794 6800
imp 6801 89
imp 6802 89
all 6803
imp 6804 89
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
all 6812
imp 6813 89
imp 6793 6814
imp 6815 89
imp 6789 6816
imp 6817 89
* 52 51
= 6819 1
= 4438 5
+ 17 0
= 6822 17
= 1283 5
imp 6824 6375
imp 1341 6825
imp 1437 6826
imp 1437 6827
imp 6823 6828
+ 112 0
= 6830 112
= 297 378
imp 6832 89
all 6833
imp 6834 89
+ 383 234
= 17 6836
imp 6837 89
all 6838
imp 6839 89
imp 6840 89
imp 6835 6841
imp 6842 89
imp 6843 89
imp 372 6844
imp 6845 89
imp 6846 89
imp 252 6847
imp 6848 89
imp 6849 89
all 6850
imp 6851 89
imp 6852 89
all 6853
imp 6854 89
imp 2730 89
imp 372 6856
imp 6857 89
imp 6858 89
imp 252 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
imp 6401 1231
imp 1538 1288
imp 6869 89
imp 6870 89
imp 1796 6871
imp 6872 89
imp 6873 89
imp 6407 6874
imp 6875 89
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
all 6880
imp 6881 89
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
all 6886
imp 6887 89
imp 6406 6888
imp 6889 89
imp 6868 6890
imp 6891 89
imp 1284 6892
imp 1341 6893
imp 6867 6894
imp 6855 6895
imp 6831 6896
all 6897
+ 127 0
= 6899 127
imp 6456 1231
imp 5038 1288
imp 6902 89
imp 6903 89
imp 1503 6904
imp 6905 89
imp 6906 89
imp 6462 6907
imp 6908 89
imp 6909 89
all 6910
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
imp 6461 6921
imp 6922 89
imp 6901 6923
imp 6924 89
imp 1284 6925
imp 1341 6926
imp 365 6927
imp 1258 6928
imp 6900 6929
all 6930
all 6931
= 3438 375
imp 6933 89
all 6934
imp 6935 89
imp 6936 1231
= 1104 375
imp 6938 89
all 6939
imp 6940 89
= 1109 327
imp 1184 1288
imp 6943 89
imp 6944 89
imp 3472 6945
imp 6946 89
imp 6947 89
imp 6942 6948
imp 6949 89
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
all 6957
imp 6958 89
imp 6959 89
all 6960
imp 6961 89
imp 6941 6962
imp 6963 89
imp 6937 6964
imp 6965 89
imp 1284 6966
imp 403 6967
imp 1094 6968
imp 326 6969
imp 6794 6970
all 6971
all 6972
all 6973
= 1097 337
imp 6975 89
all 6976
imp 6977 89
imp 6978 1102
= 5977 337
imp 6980 89
all 6981
imp 6982 89
= 5982 253
imp 6007 1190
imp 6985 89
imp 6986 89
imp 1147 6987
imp 6988 89
imp 6989 89
imp 6984 6990
imp 6991 89
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
all 6999
imp 7000 89
imp 7001 89
all 7002
imp 7003 89
imp 6983 7004
imp 7005 89
imp 6979 7006
imp 7007 89
imp 1096 7008
imp 403 7009
imp 1820 7010
imp 1070 7011
imp 6351 7012
all 7013
all 7014
all 7015
all 7016
= 3720 375
imp 7018 89
all 7019
imp 7020 89
imp 7021 1102
= 1104 298
imp 7023 89
all 7024
imp 7025 89
= 1109 1035
imp 3764 1193
imp 7028 89
imp 7029 89
imp 7027 7030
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
imp 7041 89
all 7042
imp 7043 89
imp 7026 7044
imp 7045 89
imp 7022 7046
imp 7047 89
imp 1096 7048
imp 403 7049
imp 1094 7050
imp 1796 7051
imp 4802 7052
all 7053
all 7054
all 7055
all 7056
all 7057
spec 1225 5 2716
spec 7058 5 7059
spec 7017 51 7060
spec 6974 0 7061
spec 6932 1 7062
spec 6898 1 7063
spec 6829 51 7064
add0 5
law 7066
mp 6821 7065 7067
mp 987 7068 2716
mp 987 7069 2716
mp 455 7070 2716
* 5 51
* 7072 51
= 7073 1
spec 53 1 2716
= 7073 52
refl 6819
law 7077
subst 7076 52 1 7075 7078
subst 7074 52 1 7075 7079
mp 6820 7071 7080
mp 6818 2716 7081
intro 7082
gen 7083
mp 1030 6784 7084
intro 7085
dne 7086
gen 7087
mp 1902 6783 7088
intro 7089
imp 3274 89
imp 295 7091
imp 7092 89
imp 7093 89
imp 252 7094
imp 7095 89
imp 7096 89
all 7097
imp 7098 89
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
all 7103
spec 1031 127 2716
= 127 112
imp 403 89
all 7107
spec 1031 17 2716
= 234 127
= 69 193
imp 7111 89
all 7112
= 59 0
imp 7114 89
spec 198 59 2716
= 0 59
imp 469 4702
spec 189 0 2716
spec 7118 59 7119
= 456 148
imp 7121 89
all 7122
imp 7123 89
imp 469 7124
imp 716 7125
spec 476 5 2716
spec 7126 1 7127
imp 3907 89
imp 1510 7129
imp 7130 89
imp 7131 89
imp 252 7132
imp 7133 89
imp 7134 89
all 7135
imp 7136 89
imp 7137 89
all 7138
imp 7139 89
imp 7140 469
spec 1726 375 2716
spec 7141 5 7142
mp 1820 7143 2716
mp 465 7128 7144
imp 2663 89
imp 334 7146
imp 7147 89
imp 7148 89
imp 252 7149
imp 7150 89
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
all 7155
imp 7156 89
imp 7157 469
spec 1726 112 2716
spec 7158 1 7159
mp 403 7160 2716
mp 469 7145 7161
mp 473 7120 7162
= 1 69
refl 59
law 7165
subst 7164 59 0 2716 7166
mp 7117 7163 7167
intro 7168
mp 7115 7116 7169
= 375 234
* 375 193
* 234 193
= 7172 7173
* 337 193
= 7175 7172
= 337 375
imp 7176 7177
* 298 193
= 7179 221
= 298 5
imp 7180 7181
all 7182
spec 229 375 2716
spec 7183 234 7184
spec 7178 1 7185
* 337 1
* 375 1
= 7187 7188
* 337 572
= 7190 1
* 69 375
* 234 69
* 572 337
= 7194 1
= 127 1
* 69 234
* 572 375
= 7198 1
* 17 234
* 5 7200
* 375 572
= 1 7202
= 7202 1
* 5 17
* 234 7205
* 17 112
* 375 7207
= 7208 1
* 234 17
* 5 7210
* 375 112
* 17 7212
= 7213 70
* 1 375
= 7188 7215
spec 66 234 2716
spec 7216 17 7217
refl 7211
law 7219
subst 7214 7210 7200 7218 7220
* 5 234
* 7222 17
* 17 375
* 7224 1
* 17 7188
= 7225 7226
* 148 1
* 112 59
= 7228 7229
all 7230
spec 86 5 2716
spec 7231 234 7232
spec 7227 17 7233
* 234 5
* 7235 17
* 375 17
* 7237 112
* 1 112
= 7238 7239
spec 7216 5 7217
refl 7236
law 7242
subst 7240 7235 7222 7241 7243
= 1 7238
* 7237 1
* 375 70
= 7246 7247
* 337 5
* 7249 1
* 337 59
= 7250 7251
all 7252
spec 86 234 2716
spec 7253 5 7254
spec 7248 17 7255
subst 7245 7236 7206 7256 7243
subst 7209 7236 7223 7244 7257
subst 7209 7223 7211 7234 7258
subst 7209 7211 7201 7221 7259
= 7202 7188
= 478 7239
spec 66 17 2716
spec 7262 5 7263
refl 7193
law 7265
subst 7261 69 7205 7264 7266
subst 7204 7206 7201 7260 7267
subst 7203 7193 7201 7268 7266
* 7205 234
* 7207 1
* 17 478
= 7271 7272
spec 7231 17 7232
spec 7273 234 7274
= 7198 7215
refl 7197
law 7277
subst 7276 69 7205 7264 7278
subst 7199 7270 7201 7275 7279
subst 7199 7201 7193 7269 7280
= 1 7198
= 3438 1478
imp 7283 89
all 7284
imp 7285 89
+ 1483 375
= 17 7287
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
imp 7286 7292
imp 7293 89
imp 7294 89
imp 1475 7295
imp 7296 89
imp 7297 89
imp 252 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
all 7304
imp 7305 89
= 5812 298
= 6131 298
imp 7308 89
all 7309
imp 7310 89
= 234 0
imp 7311 7312
+ 298 1
= 7314 327
imp 7315 89
all 7316
imp 7317 89
+ 1035 112
= 7319 1156
= 336 3739
imp 7321 89
all 7322
imp 7323 89
+ 3744 127
= 17 7325
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
imp 7324 7330
imp 7331 89
imp 7332 89
imp 3737 7333
imp 7334 89
imp 7335 89
imp 252 7336
imp 7337 89
imp 7338 89
all 7339
imp 7340 89
imp 7341 89
all 7342
imp 7343 89
* 59 327
= 7345 17
imp 7346 89
imp 403 7347
imp 7348 89
imp 7349 89
imp 7344 7350
imp 7351 89
imp 7352 89
imp 6175 7353
imp 7354 89
imp 7355 89
imp 7320 7356
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
all 7365
imp 7366 89
imp 7367 89
all 7368
imp 7369 89
imp 7318 7370
imp 7371 89
imp 7313 7372
imp 7373 89
+ 1511 1
= 7375 327
imp 7376 89
all 7377
imp 7378 89
= 375 0
imp 7379 7380
+ 327 1
= 7382 253
imp 7383 89
all 7384
imp 7385 89
+ 1156 112
= 7387 1119
= 297 2172
imp 7389 89
all 7390
imp 7391 89
+ 2177 234
= 17 7393
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
imp 7392 7398
imp 7399 89
imp 7400 89
imp 2168 7401
imp 7402 89
imp 7403 89
imp 252 7404
imp 7405 89
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
all 7410
imp 7411 89
= 336 6150
imp 7413 89
all 7414
imp 7415 89
+ 6155 127
= 17 7417
imp 7418 89
all 7419
imp 7420 89
imp 7421 89
imp 7416 7422
imp 7423 89
imp 7424 89
imp 6148 7425
imp 7426 89
imp 7427 89
imp 252 7428
imp 7429 89
imp 7430 89
all 7431
imp 7432 89
imp 7433 89
all 7434
imp 7435 89
* 59 253
= 7437 17
imp 7438 89
imp 403 7439
imp 7440 89
imp 7441 89
imp 7436 7442
imp 7443 89
imp 7444 89
imp 7412 7445
imp 7446 89
imp 7447 89
imp 7388 7448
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
imp 7386 7462
imp 7463 89
imp 7381 7464
imp 7465 89
+ 298 234
= 7467 327
= 1097 1159
imp 7469 89
all 7470
imp 7471 89
+ 1164 337
= 17 7473
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
imp 7472 7478
imp 7479 89
imp 7480 89
imp 1155 7481
imp 7482 89
imp 7483 89
imp 252 7484
imp 7485 89
imp 7486 89
all 7487
imp 7488 89
imp 7489 89
all 7490
imp 7491 89
* 478 375
= 7493 127
imp 7102 7494
imp 7306 7495
imp 7492 7496
imp 7468 7497
imp 7466 7498
= 2853 253
imp 7500 89
all 7501
imp 7502 89
= 337 0
imp 7503 7504
= 2155 1035
imp 7506 89
all 7507
imp 7508 89
= 2160 1148
* 59 1035
= 7511 17
imp 7512 89
imp 403 7513
imp 7514 89
imp 7515 89
imp 2197 7516
imp 7517 89
imp 7518 89
imp 2887 7519
imp 7520 89
imp 7521 89
imp 7510 7522
imp 7523 89
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
imp 7509 7536
imp 7537 89
imp 7505 7538
imp 7539 89
+ 327 375
= 7541 253
= 3720 1122
imp 7543 89
all 7544
imp 7545 89
+ 1127 298
= 17 7547
imp 7548 89
all 7549
imp 7550 89
imp 7551 89
imp 7546 7552
imp 7553 89
imp 7554 89
imp 1118 7555
imp 7556 89
imp 7557 89
imp 252 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
all 7564
imp 7565 89
imp 3665 89
imp 1042 7567
imp 7568 89
imp 7569 89
imp 252 7570
imp 7571 89
imp 7572 89
all 7573
imp 7574 89
imp 7575 89
all 7576
imp 7577 89
= 3398 234
imp 7578 7579
imp 1184 7580
imp 7566 7581
imp 7542 7582
imp 7540 7583
all 7584
= 2059 1035
imp 7586 89
all 7587
imp 7588 89
= 298 0
imp 7589 7590
= 2549 1156
imp 7592 89
all 7593
imp 7594 89
= 2554 1111
* 59 1156
= 7597 17
imp 7598 89
imp 403 7599
imp 7600 89
imp 7601 89
imp 2591 7602
imp 7603 89
imp 7604 89
imp 2106 7605
imp 7606 89
imp 7607 89
imp 7596 7608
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
imp 7595 7622
imp 7623 89
imp 7591 7624
imp 7625 89
+ 253 337
= 7627 1035
imp 7140 1186
imp 6007 7629
imp 3764 7630
imp 7628 7631
imp 7626 7632
all 7633
all 7634
= 2470 1156
imp 7636 89
all 7637
imp 7638 89
= 327 0
imp 7639 7640
+ 1156 1
= 7642 1119
imp 7643 89
all 7644
imp 7645 89
+ 1111 112
= 7647 2169
= 336 2081
imp 7649 89
all 7650
imp 7651 89
+ 2086 127
= 17 7653
imp 7654 89
all 7655
imp 7656 89
imp 7657 89
imp 7652 7658
imp 7659 89
imp 7660 89
imp 2077 7661
imp 7662 89
imp 7663 89
imp 252 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
imp 7669 89
all 7670
imp 7671 89
* 59 1119
= 7673 17
imp 7674 89
imp 403 7675
imp 7676 89
imp 7677 89
imp 7672 7678
imp 7679 89
imp 7680 89
imp 2517 7681
imp 7682 89
imp 7683 89
imp 7648 7684
imp 7685 89
imp 7686 89
all 7687
imp 7688 89
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
imp 7646 7698
imp 7699 89
imp 7641 7700
imp 7701 89
imp 403 7346
imp 7344 7703
imp 6175 7704
imp 7320 7705
imp 7702 7706
all 7707
all 7708
all 7709
= 3107 1119
imp 7711 89
all 7712
imp 7713 89
imp 7714 1102
+ 1119 1
= 7716 1148
imp 7717 89
all 7718
imp 7719 89
+ 2169 112
= 7721 2563
= 336 2492
imp 7723 89
all 7724
imp 7725 89
+ 2497 127
= 17 7727
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
imp 7726 7732
imp 7733 89
imp 7734 89
imp 2488 7735
imp 7736 89
imp 7737 89
imp 252 7738
imp 7739 89
imp 7740 89
all 7741
imp 7742 89
imp 7743 89
all 7744
imp 7745 89
imp 7746 1190
imp 7747 89
imp 7748 89
imp 3153 7749
imp 7750 89
imp 7751 89
imp 7722 7752
imp 7753 89
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
imp 7760 89
all 7761
imp 7762 89
imp 7763 89
all 7764
imp 7765 89
imp 7720 7766
imp 7767 89
imp 7715 7768
imp 7769 89
imp 7436 1443
imp 7412 7771
imp 7388 7772
imp 7770 7773
all 7774
all 7775
all 7776
all 7777
imp 3552 1102
imp 3594 1193
imp 7780 89
imp 7781 89
imp 3558 7782
imp 7783 89
imp 7784 89
all 7785
imp 7786 89
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
all 7791
imp 7792 89
imp 7793 89
all 7794
imp 7795 89
imp 3557 7796
imp 7797 89
imp 7779 7798
imp 7799 89
= 1033 1148
imp 2887 1444
imp 7801 7802
imp 7800 7803
all 7804
all 7805
all 7806
all 7807
all 7808
spec 1453 298 2716
spec 7809 337 7810
spec 7778 234 7811
spec 7710 127 7812
spec 7635 112 7813
spec 7585 17 7814
spec 7499 5 7815
mp 7374 7816 2716
mp 7307 7817 2716
mp 7306 7818 2716
mp 1796 7819 2716
mp 365 7820 2716
subst 7282 7197 112 7821 7278
subst 7196 7197 7193 7281 7822
imp 7311 7380
imp 7344 7442
imp 7825 89
imp 7826 89
imp 6175 7827
imp 7828 89
imp 7829 89
imp 7320 7830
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
imp 7318 7844
imp 7845 89
imp 7824 7846
imp 7847 89
imp 7379 7504
imp 7436 7516
imp 7850 89
imp 7851 89
imp 7412 7852
imp 7853 89
imp 7854 89
imp 7388 7855
imp 7856 89
imp 7857 89
all 7858
imp 7859 89
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
all 7864
imp 7865 89
imp 7866 89
all 7867
imp 7868 89
imp 7386 7869
imp 7870 89
imp 7849 7871
imp 7872 89
* 478 337
= 7874 127
imp 7102 7875
imp 7306 7876
imp 7492 7877
imp 7468 7878
imp 7873 7879
imp 7503 7590
imp 2197 7602
imp 7882 89
imp 7883 89
imp 2887 7884
imp 7885 89
imp 7886 89
imp 7510 7887
imp 7888 89
imp 7889 89
all 7890
imp 7891 89
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 7509 7901
imp 7902 89
imp 7881 7903
imp 7904 89
= 1185 234
imp 7578 7906
imp 1184 7907
imp 7566 7908
imp 7542 7909
imp 7905 7910
all 7911
imp 7589 7640
imp 2591 7678
imp 7914 89
imp 7915 89
imp 2106 7916
imp 7917 89
imp 7918 89
imp 7596 7919
imp 7920 89
imp 7921 89
all 7922
imp 7923 89
imp 7924 89
all 7925
imp 7926 89
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
all 7931
imp 7932 89
imp 7595 7933
imp 7934 89
imp 7913 7935
imp 7936 89
imp 7140 7346
imp 6007 7938
imp 3764 7939
imp 7628 7940
imp 7937 7941
all 7942
all 7943
= 253 0
imp 7639 7945
* 59 1148
= 7947 17
imp 7948 89
imp 403 7949
imp 7950 89
imp 7951 89
imp 7672 7952
imp 7953 89
imp 7954 89
imp 2517 7955
imp 7956 89
imp 7957 89
imp 7648 7958
imp 7959 89
imp 7960 89
all 7961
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
imp 7646 7972
imp 7973 89
imp 7946 7974
imp 7975 89
imp 403 7438
imp 7344 7977
imp 6175 7978
imp 7320 7979
imp 7976 7980
all 7981
all 7982
all 7983
spec 7778 375 7811
spec 7984 127 7985
spec 7944 112 7986
spec 7912 17 7987
spec 7880 5 7988
mp 7848 7989 2716
mp 7307 7990 2716
mp 7306 7991 2716
mp 1796 7992 2716
mp 365 7993 2716
subst 7195 112 7193 7823 7994
* 5 7224
= 1 7194
* 7205 375
spec 7273 375 7274
* 1 337
= 7194 8000
refl 7192
law 8002
subst 8001 69 7205 7264 8003
subst 7195 7998 7996 7999 8004
subst 7997 7192 7996 8005 8003
* 375 7205
* 337 7207
= 8008 1
* 5 7237
* 337 112
* 17 8011
= 8012 70
= 7187 8000
spec 66 375 2716
spec 8014 17 8015
refl 8010
law 8017
subst 8013 7237 7224 8016 8018
* 5 375
* 8020 17
* 17 337
* 8022 1
* 17 7187
= 8023 8024
spec 7231 375 7232
spec 8025 17 8026
* 375 5
* 8028 17
* 337 17
* 8030 112
= 8031 7239
spec 8014 5 8015
refl 8029
law 8034
subst 8032 8028 8020 8033 8035
= 1 8031
* 8030 1
* 337 70
= 8038 8039
* 298 5
* 8041 1
* 298 59
= 8042 8043
all 8044
spec 86 375 2716
spec 8045 5 8046
spec 8040 17 8047
subst 8037 8029 8007 8048 8035
subst 8009 8029 8021 8036 8049
subst 8009 8021 8010 8027 8050
subst 8009 8010 7996 8019 8051
= 7190 7187
* 375 69
refl 8054
law 8055
subst 8053 69 7205 7264 8056
subst 7191 8007 7996 8052 8057
subst 7191 7996 7192 8006 8058
subst 7191 7192 7193 7995 8059
subst 7189 69 193 2716 8060
mp 7174 7186 8061
mp 7171 2716 8062
intro 8063
gen 8064
mp 7113 7170 8065
intro 8066
dne 8067
mp 7110 2716 8068
intro 8069
gen 8070
mp 7108 7109 8071
intro 8072
dne 8073
mp 7106 2716 8074
intro 8075
gen 8076
mp 7104 7105 8077
intro 8078
dne 8079
mp 5649 2716 8080
intro 8081
gen 8082
mp 7104 7105 8083
intro 8084
dne 8085
mp 37 2716 8086
intro 8087
gen 8088
mp 1769 5675 8089
intro 8090
dne 8091
mp 104 2716 8092
intro 8093
spec 6693 1 6694
mp 1765 8095 2716
mp 1869 8096 2716
subst 2426 1 0 8097 4744
subst 2136 0 1 8098 6697
mp 104 2716 8099
intro 8100
mp 5648 8094 8101
intro 8102
dne 8103
intro 8104
intro 8105
gen 8106
gen 8107
gen 8108
gen 8109
mp 1875 7090 8110
intro 8111
mp 1732 2716 2716
intro 8113
intro 8114
mp 1755 2716 8115
intro 8116
dne 8117
mp 1731 8118 2716
intro 8119
intro 8120
gen 8121
gen 8122
gen 8123
mp 1761 8112 8124
intro 8125
imp 1368 469
all 8127
imp 1726 8128
all 8129
imp 1341 469
all 8131
ind 1726
spec 1343 1 2716
mp 1341 8134 2716
subst 2426 1 51 8135 4744
spec 460 0 2716
subst 469 51 1 8136 8137
intro 8138
gen 8139
mp 8132 8133 8140
= 169 338
imp 8142 89
all 8143
imp 8144 89
imp 8145 292
all 8146
all 8147
* 1643 5
s 8149
= 374 8150
imp 8151 89
all 8152
imp 8153 89
* 1 8150
+ 8155 112
= 17 8156
imp 8157 89
all 8158
imp 8159 89
imp 8160 89
imp 8154 8161
imp 8162 89
imp 8163 89
imp 8148 8164
imp 8165 89
imp 8166 89
imp 252 8167
imp 8168 89
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
all 8173
imp 8174 89
= 5 527
imp 8176 89
imp 403 8177
imp 8178 89
imp 8179 89
all 8180
imp 8181 89
imp 8175 8182
spec 1412 5 2716
spec 8183 1 8184
mp 1368 8185 2716
subst 6341 5 1403 2716 6602
= 456 335
imp 8188 89
all 8189
imp 8190 89
= 456 786
imp 8192 89
all 8193
imp 8194 89
imp 469 8195
imp 8191 8196
spec 476 168 2716
spec 8197 1 8198
spec 460 17 2716
mp 4560 8199 8200
imp 403 469
spec 8202 1 2716
mp 1402 8203 2716
mp 469 8201 8204
subst 469 1403 5 8187 8205
intro 8206
mp 1404 2716 2716
intro 8208
intro 8209
mp 1406 2716 8210
intro 8211
dne 8212
mp 1404 8207 8213
intro 8214
mp 1402 2716 2716
intro 8216
intro 8217
mp 1406 2716 8218
intro 8219
dne 8220
mp 1402 8215 8221
intro 8222
mp 1407 8223 2716
mp 465 2716 8224
intro 8225
gen 8226
mp 1409 8186 8227
intro 8228
dne 8229
intro 8230
gen 8231
intro 8232
gen 8233
mp 8130 8141 8234
mp 1727 8126 8235
intro 8236
imp 5804 5096
imp 5310 5109
imp 8239 89
imp 8240 89
imp 5014 8241
imp 8242 89
imp 8243 89
imp 5811 8244
imp 8245 89
imp 8246 89
all 8247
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
imp 5810 8258
imp 8259 89
imp 8238 8260
imp 8261 89
+ 112 17
= 8263 0
imp 5935 8264
+ 337 375
* 59 8266
= 8267 17
imp 8268 89
imp 403 8269
imp 8270 89
imp 8271 89
imp 5907 8272
imp 8273 89
imp 8274 89
imp 5380 8275
imp 8276 89
imp 8277 89
imp 5941 8278
imp 8279 89
imp 8280 89
all 8281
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
imp 5940 8292
imp 8293 89
imp 8265 8294
imp 8295 89
imp 6094 4333
+ 298 337
* 59 8298
= 8299 17
imp 8300 89
imp 403 8301
imp 8302 89
imp 8303 89
imp 6066 8304
imp 8305 89
imp 8306 89
imp 5515 8307
imp 8308 89
imp 8309 89
imp 6100 8310
imp 8311 89
imp 8312 89
all 8313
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
imp 6099 8324
imp 8325 89
imp 8297 8326
imp 8327 89
* 296 1
* 377 8329
* 8330 233
* 338 17
= 8331 8332
* 299 112
s 8334
+ 8335 1
= 8336 4381
imp 8337 89
all 8338
imp 8339 89
+ 4386 8334
= 17 8341
imp 8342 89
all 8343
imp 8344 89
imp 8345 89
imp 8340 8346
imp 8347 89
imp 8348 89
imp 4378 8349
imp 8350 89
imp 8351 89
imp 252 8352
imp 8353 89
imp 8354 89
all 8355
imp 8356 89
imp 8357 89
all 8358
imp 8359 89
* 1043 127
s 8361
+ 8362 1
= 8363 1923
imp 8364 89
all 8365
imp 8366 89
+ 1928 8361
= 17 8368
imp 8369 89
all 8370
imp 8371 89
imp 8372 89
imp 8367 8373
imp 8374 89
imp 8375 89
imp 1920 8376
imp 8377 89
imp 8378 89
imp 252 8379
imp 8380 89
imp 8381 89
all 8382
imp 8383 89
imp 8384 89
all 8385
imp 8386 89
* 1511 234
s 8388
+ 8389 1
= 8390 1589
imp 8391 89
all 8392
imp 8393 89
+ 1594 8388
= 17 8395
imp 8396 89
all 8397
imp 8398 89
imp 8399 89
imp 8394 8400
imp 8401 89
imp 8402 89
imp 1586 8403
imp 8404 89
imp 8405 89
imp 252 8406
imp 8407 89
imp 8408 89
all 8409
imp 8410 89
imp 8411 89
all 8412
imp 8413 89
+ 376 296
= 8415 338
+ 338 376
= 8417 299
* 1476 375
s 8419
+ 8420 1
= 8421 1660
imp 8422 89
all 8423
imp 8424 89
+ 1665 8419
= 17 8426
imp 8427 89
all 8428
imp 8429 89
imp 8430 89
imp 8425 8431
imp 8432 89
imp 8433 89
imp 1657 8434
imp 8435 89
imp 8436 89
imp 252 8437
imp 8438 89
imp 8439 89
all 8440
imp 8441 89
imp 8442 89
all 8443
imp 8444 89
= 374 1923
imp 8446 89
all 8447
imp 8448 89
+ 1928 112
= 17 8450
imp 8451 89
all 8452
imp 8453 89
imp 8454 89
imp 8449 8455
imp 8456 89
imp 8457 89
imp 1920 8458
imp 8459 89
imp 8460 89
imp 252 8461
imp 8462 89
imp 8463 89
all 8464
imp 8465 89
imp 8466 89
all 8467
imp 8468 89
* 8332 1
* 8470 1686
= 8471 8334
= 6228 299
imp 8473 89
all 8474
imp 8475 89
= 1686 0
imp 8476 8477
= 3720 1043
imp 8479 89
all 8480
imp 8481 89
+ 1476 112
= 8483 1157
= 336 5490
imp 8485 89
all 8486
imp 8487 89
+ 5495 127
= 17 8489
imp 8490 89
all 8491
imp 8492 89
imp 8493 89
imp 8488 8494
imp 8495 89
imp 8496 89
imp 5487 8497
imp 8498 89
imp 8499 89
imp 252 8500
imp 8501 89
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
all 8506
imp 8507 89
+ 327 298
* 59 8509
= 8510 17
imp 8511 89
imp 403 8512
imp 8513 89
imp 8514 89
imp 8508 8515
imp 8516 89
imp 8517 89
imp 6273 8518
imp 8519 89
imp 8520 89
imp 8484 8521
imp 8522 89
imp 8523 89
all 8524
imp 8525 89
imp 8526 89
all 8527
imp 8528 89
imp 8529 89
all 8530
imp 8531 89
imp 8532 89
all 8533
imp 8534 89
imp 8482 8535
imp 8536 89
imp 8478 8537
imp 8538 89
imp 8472 8539
imp 8469 8540
imp 8414 8541
imp 8445 8542
imp 8418 8543
+ 299 338
= 8545 1043
* 1157 337
s 8547
+ 8548 1
= 8549 4989
imp 8550 89
all 8551
imp 8552 89
+ 4994 8547
= 17 8554
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
imp 8553 8559
imp 8560 89
imp 8561 89
imp 4986 8562
imp 8563 89
imp 8564 89
imp 252 8565
imp 8566 89
imp 8567 89
all 8568
imp 8569 89
imp 8570 89
all 8571
imp 8572 89
= 374 1589
imp 8574 89
all 8575
imp 8576 89
+ 1594 112
= 17 8578
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
imp 8577 8583
imp 8584 89
imp 8585 89
imp 1586 8586
imp 8587 89
imp 8588 89
imp 252 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
imp 8594 89
all 8595
imp 8596 89
= 5104 8361
+ 1587 1
= 8599 1043
imp 8600 89
all 8601
imp 8602 89
= 5103 0
imp 8603 8604
= 6131 1511
imp 8606 89
all 8607
imp 8608 89
+ 1157 112
= 8610 1120
= 169 2079
imp 8612 89
all 8613
imp 8614 89
imp 8615 292
all 8616
all 8617
s 2170
* 8619 5
s 8620
= 297 8621
imp 8622 89
all 8623
imp 8624 89
* 1 8621
+ 8626 234
= 17 8627
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
imp 8625 8632
imp 8633 89
imp 8634 89
imp 8618 8635
imp 8636 89
imp 8637 89
imp 252 8638
imp 8639 89
imp 8640 89
all 8641
imp 8642 89
imp 8643 89
all 8644
imp 8645 89
= 336 6248
imp 8647 89
all 8648
imp 8649 89
+ 6253 127
= 17 8651
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
imp 8650 8656
imp 8657 89
imp 8658 89
imp 6245 8659
imp 8660 89
imp 8661 89
imp 252 8662
imp 8663 89
imp 8664 89
all 8665
imp 8666 89
imp 8667 89
all 8668
imp 8669 89
+ 253 327
* 59 8671
= 8672 17
imp 8673 89
imp 403 8674
imp 8675 89
imp 8676 89
imp 8670 8677
imp 8678 89
imp 8679 89
imp 8646 8680
imp 8681 89
imp 8682 89
imp 8611 8683
imp 8684 89
imp 8685 89
all 8686
imp 8687 89
imp 8688 89
all 8689
imp 8690 89
imp 8691 89
all 8692
imp 8693 89
imp 8694 89
all 8695
imp 8696 89
imp 8609 8697
imp 8698 89
imp 8605 8699
imp 8700 89
imp 8598 8701
imp 8597 8702
imp 5310 8703
imp 8573 8704
imp 8546 8705
all 8706
+ 1043 299
= 8708 1511
= 374 1660
imp 8710 89
all 8711
imp 8712 89
+ 1665 112
= 17 8714
imp 8715 89
all 8716
imp 8717 89
imp 8718 89
imp 8713 8719
imp 8720 89
imp 8721 89
imp 1657 8722
imp 8723 89
imp 8724 89
imp 252 8725
imp 8726 89
imp 8727 89
all 8728
imp 8729 89
imp 8730 89
all 8731
imp 8732 89
+ 1658 1
= 8734 1511
imp 8735 89
all 8736
imp 8737 89
= 8266 0
imp 8738 8739
= 7375 1476
imp 8741 89
all 8742
imp 8743 89
+ 1120 112
= 8745 3106
= 169 2490
imp 8747 89
all 8748
imp 8749 89
imp 8750 292
all 8751
all 8752
s 2564
* 8754 5
s 8755
= 297 8756
imp 8757 89
all 8758
imp 8759 89
* 1 8756
+ 8761 234
= 17 8762
imp 8763 89
all 8764
imp 8765 89
imp 8766 89
imp 8760 8767
imp 8768 89
imp 8769 89
imp 8753 8770
imp 8771 89
imp 8772 89
imp 252 8773
imp 8774 89
imp 8775 89
all 8776
imp 8777 89
imp 8778 89
all 8779
imp 8780 89
= 336 8621
imp 8782 89
all 8783
imp 8784 89
+ 8626 127
= 17 8786
imp 8787 89
all 8788
imp 8789 89
imp 8790 89
imp 8785 8791
imp 8792 89
imp 8793 89
imp 8618 8794
imp 8795 89
imp 8796 89
imp 252 8797
imp 8798 89
imp 8799 89
all 8800
imp 8801 89
imp 8802 89
all 8803
imp 8804 89
+ 1035 253
* 59 8806
= 8807 17
imp 8808 89
imp 403 8809
imp 8810 89
imp 8811 89
imp 8805 8812
imp 8813 89
imp 8814 89
imp 8781 8815
imp 8816 89
imp 8817 89
imp 8746 8818
imp 8819 89
imp 8820 89
all 8821
imp 8822 89
imp 8823 89
all 8824
imp 8825 89
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
all 8830
imp 8831 89
imp 8744 8832
imp 8833 89
imp 8740 8834
imp 8835 89
imp 8268 8836
imp 8733 8837
imp 5907 8838
imp 5380 8839
imp 8709 8840
all 8841
all 8842
+ 4987 1
= 8844 1476
imp 8845 89
all 8846
imp 8847 89
= 8298 0
imp 8848 8849
= 2853 1157
imp 8851 89
all 8852
imp 8853 89
+ 3106 112
= 8855 3547
= 169 3126
imp 8857 89
all 8858
imp 8859 89
imp 8860 292
all 8861
all 8862
s 2079
* 8864 5
s 8865
= 297 8866
imp 8867 89
all 8868
imp 8869 89
* 1 8866
+ 8871 234
= 17 8872
imp 8873 89
all 8874
imp 8875 89
imp 8876 89
imp 8870 8877
imp 8878 89
imp 8879 89
imp 8863 8880
imp 8881 89
imp 8882 89
imp 252 8883
imp 8884 89
imp 8885 89
all 8886
imp 8887 89
imp 8888 89
all 8889
imp 8890 89
= 336 8756
imp 8892 89
all 8893
imp 8894 89
+ 8761 127
= 17 8896
imp 8897 89
all 8898
imp 8899 89
imp 8900 89
imp 8895 8901
imp 8902 89
imp 8903 89
imp 8753 8904
imp 8905 89
imp 8906 89
imp 252 8907
imp 8908 89
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
+ 1156 1035
* 59 8916
= 8917 17
imp 8918 89
imp 403 8919
imp 8920 89
imp 8921 89
imp 8915 8922
imp 8923 89
imp 8924 89
imp 8891 8925
imp 8926 89
imp 8927 89
imp 8856 8928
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
imp 8939 89
all 8940
imp 8941 89
imp 8854 8942
imp 8943 89
imp 8850 8944
imp 8945 89
imp 8300 8946
imp 403 8947
imp 6066 8948
imp 5515 8949
imp 6100 8950
all 8951
all 8952
all 8953
+ 5353 1
= 8955 1157
imp 8956 89
all 8957
imp 8958 89
imp 8959 1102
= 2059 1120
imp 8961 89
all 8962
imp 8963 89
+ 3547 112
= 8965 2170
= 169 3567
imp 8967 89
all 8968
imp 8969 89
imp 8970 292
all 8971
all 8972
s 2490
* 8974 5
s 8975
= 297 8976
imp 8977 89
all 8978
imp 8979 89
* 1 8976
+ 8981 234
= 17 8982
imp 8983 89
all 8984
imp 8985 89
imp 8986 89
imp 8980 8987
imp 8988 89
imp 8989 89
imp 8973 8990
imp 8991 89
imp 8992 89
imp 252 8993
imp 8994 89
imp 8995 89
all 8996
imp 8997 89
imp 8998 89
all 8999
imp 9000 89
= 336 8866
imp 9002 89
all 9003
imp 9004 89
+ 8871 127
= 17 9006
imp 9007 89
all 9008
imp 9009 89
imp 9010 89
imp 9005 9011
imp 9012 89
imp 9013 89
imp 8863 9014
imp 9015 89
imp 9016 89
imp 252 9017
imp 9018 89
imp 9019 89
all 9020
imp 9021 89
imp 9022 89
all 9023
imp 9024 89
imp 9025 1190
imp 9026 89
imp 9027 89
imp 9001 9028
imp 9029 89
imp 9030 89
imp 8966 9031
imp 9032 89
imp 9033 89
all 9034
imp 9035 89
imp 9036 89
all 9037
imp 9038 89
imp 9039 89
all 9040
imp 9041 89
imp 9042 89
all 9043
imp 9044 89
imp 8964 9045
imp 9046 89
imp 8960 9047
imp 9048 89
imp 1096 9049
imp 403 9050
imp 8508 9051
imp 6273 9052
imp 8484 9053
all 9054
all 9055
all 9056
all 9057
= 1033 1120
+ 5488 1
= 9060 375
imp 9061 89
all 9062
imp 9063 89
imp 9064 1102
= 1104 3106
imp 9066 89
all 9067
imp 9068 89
= 1109 2564
= 169 3809
imp 9071 89
all 9072
imp 9073 89
imp 9074 292
all 9075
all 9076
s 3126
* 9078 5
s 9079
= 297 9080
imp 9081 89
all 9082
imp 9083 89
* 1 9080
+ 9085 234
= 17 9086
imp 9087 89
all 9088
imp 9089 89
imp 9090 89
imp 9084 9091
imp 9092 89
imp 9093 89
imp 9077 9094
imp 9095 89
imp 9096 89
imp 252 9097
imp 9098 89
imp 9099 89
all 9100
imp 9101 89
imp 9102 89
all 9103
imp 9104 89
imp 9105 1193
imp 9106 89
imp 9107 89
imp 9070 9108
imp 9109 89
imp 9110 89
all 9111
imp 9112 89
imp 9113 89
all 9114
imp 9115 89
imp 9116 89
all 9117
imp 9118 89
imp 9119 89
all 9120
imp 9121 89
imp 9069 9122
imp 9123 89
imp 9065 9124
imp 9125 89
imp 1096 9126
imp 403 9127
imp 1094 9128
imp 8646 9129
imp 9059 9130
all 9131
all 9132
all 9133
all 9134
all 9135
spec 1225 338 2716
spec 9136 376 9137
spec 9058 233 9138
spec 8954 296 9139
spec 8843 8332 9140
spec 8707 377 9141
spec 8544 8329 9142
= 8417 1
+ 376 234
s 9145
+ 338 375
s 9147
= 9148 193
refl 9146
law 9150
subst 9149 9145 337 2716 9151
+ 234 375
+ 51 9153
+ 51 9154
= 1 9148
= 9148 1
+ 9154 51
+ 375 337
+ 51 9159
+ 9160 51
= 9161 1
+ 9153 51
+ 51 9163
+ 9159 51
+ 51 9165
= 9166 456
= 9165 1
+ 51 375
+ 234 9169
+ 375 456
+ 51 1104
= 9171 9172
+ 337 8
+ 5 5977
= 9174 9175
all 9176
spec 34 234 2716
spec 9177 51 9178
spec 9173 375 9179
+ 375 51
+ 234 9181
+ 337 51
+ 375 9183
= 9184 1104
+ 1 337
= 5977 9186
spec 15 375 2716
spec 9187 51 9188
refl 9182
law 9190
subst 9185 9181 9169 9189 9191
+ 9159 1
+ 375 5977
= 9193 9194
+ 337 5
+ 9196 1
= 9197 9174
all 9198
spec 23 234 2716
spec 9199 375 9200
spec 9195 51 9201
subst 9168 9182 9170 9192 9202
subst 9168 9170 9154 9180 9203
refl 9164
law 9205
subst 9167 9163 9154 9204 9206
+ 9160 1
+ 51 9193
= 9208 9209
+ 51 5
+ 9211 1
+ 51 8
= 9212 9213
all 9214
spec 23 51 2716
spec 9215 9153 9216
spec 9210 51 9217
subst 9162 9164 9155 9207 9218
s 9154
= 1 9161
+ 9154 0
s 9222
+ 9160 0
s 9224
= 9225 193
add0 9154
law 9227
refl 9223
law 9229
subst 9226 9222 9154 9228 9230
addS 9154 0
law 9232
subst 9162 9223 9220 9231 9233
refl 9158
law 9235
subst 9221 9158 9220 9234 9236
= 9147 1
+ 9169 234
+ 51 337
+ 9240 375
= 9241 1
+ 51 5103
+ 51 8266
= 9244 456
spec 9187 234 9188
refl 9243
law 9247
subst 9245 5103 9153 9246 9248
+ 9240 1
+ 51 5977
= 9250 9251
spec 9215 375 9216
spec 9252 234 9253
subst 9242 9243 9154 9249 9254
+ 1 375
= 9147 9256
= 338 1
= 1 9183
= 9183 1
+ 375 0
s 9261
+ 337 0
s 9263
= 9264 193
add0 375
law 9266
refl 9262
law 9268
subst 9265 9261 375 9267 9269
addS 375 0
law 9271
subst 9260 9262 376 9270 9272
refl 9181
law 9274
subst 9259 9181 376 9273 9275
subst 9258 9181 9169 9189 9276
refl 9145
law 9278
subst 9257 376 9169 9277 9279
subst 9238 9239 9154 9255 9280
subst 9149 9145 9154 9281 9151
subst 9157 9220 9158 9237 9282
subst 9157 9158 9155 9219 9283
subst 9156 9146 9155 9284 9151
+ 51 234
+ 9169 9286
+ 9240 9169
= 9288 1
+ 375 9286
+ 51 9290
+ 337 9169
+ 51 9292
= 9293 456
= 9292 1
+ 337 456
= 9296 9251
+ 298 8
+ 5 7314
= 9298 9299
all 9300
spec 34 375 2716
spec 9301 51 9302
spec 9297 234 9303
subst 9295 9243 9154 9249 9304
refl 9291
law 9306
subst 9294 9290 9154 9305 9307
spec 9252 9286 9253
subst 9289 9291 9155 9308 9309
+ 9169 296
+ 9240 376
= 9312 9250
= 376 1
+ 234 51
= 1104 9256
spec 15 234 2716
spec 9316 51 9317
= 1 9181
= 9181 1
+ 234 0
s 9321
= 9262 193
add0 234
law 9324
refl 9322
law 9326
subst 9323 9321 234 9325 9327
addS 234 0
law 9329
subst 9320 9322 296 9328 9330
refl 9315
law 9332
subst 9319 9315 296 9331 9333
subst 9314 9315 9286 9318 9334
refl 9311
law 9336
subst 9313 296 9286 9335 9337
+ 1 376
= 8417 9339
refl 8415
law 9341
subst 9340 376 9169 9277 9342
subst 9144 9311 9287 9338 9343
subst 9144 9287 9155 9310 9344
subst 9144 9155 9146 9285 9345
subst 9144 9146 338 9152 9346
mp 8416 9143 9347
= 374 1478
imp 9349 89
all 9350
imp 9351 89
+ 1483 112
= 17 9353
imp 9354 89
all 9355
imp 9356 89
imp 9357 89
imp 9352 9358
imp 9359 89
imp 9360 89
imp 1475 9361
imp 9362 89
imp 9363 89
imp 252 9364
imp 9365 89
imp 9366 89
all 9367
imp 9368 89
imp 9369 89
all 9370
imp 9371 89
* 1476 112
s 9373
+ 9374 1
= 9375 1660
imp 9376 89
all 9377
imp 9378 89
+ 1665 9373
= 17 9380
imp 9381 89
all 9382
imp 9383 89
imp 9384 89
imp 9379 9385
imp 9386 89
imp 9387 89
imp 1657 9388
imp 9389 89
imp 9390 89
imp 252 9391
imp 9392 89
imp 9393 89
all 9394
imp 9395 89
imp 9396 89
all 9397
imp 9398 89
imp 9372 9399
spec 1027 337 2716
spec 9400 17 9401
mp 1796 9402 2716
mp 8414 9348 9403
* 1511 112
s 9405
+ 9406 1
= 9407 1589
imp 9408 89
all 9409
imp 9410 89
+ 1594 9405
= 17 9412
imp 9413 89
all 9414
imp 9415 89
imp 9416 89
imp 9411 9417
imp 9418 89
imp 9419 89
imp 1586 9420
imp 9421 89
imp 9422 89
imp 252 9423
imp 9424 89
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
all 9429
imp 9430 89
imp 7140 9431
spec 1027 375 2716
spec 9432 5 9433
mp 1820 9434 2716
mp 8387 9404 9435
* 1043 112
s 9437
+ 9438 1
= 9439 1923
imp 9440 89
all 9441
imp 9442 89
+ 1928 9437
= 17 9444
imp 9445 89
all 9446
imp 9447 89
imp 9448 89
imp 9443 9449
imp 9450 89
imp 9451 89
imp 1920 9452
imp 9453 89
imp 9454 89
imp 252 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
imp 9460 89
all 9461
imp 9462 89
imp 7578 9463
spec 1027 234 2716
spec 9464 1 9465
mp 7102 9466 2716
mp 8360 9436 9467
* 8332 377
* 9469 1686
= 9470 1
* 5 8329
* 9472 127
* 376 9473
* 377 1
* 9475 112
* 296 9476
+ 9474 9477
* 17 377
* 9479 234
* 338 9480
* 8332 5
* 9482 127
* 376 9483
+ 9481 9484
= 9485 1
* 376 17
* 296 17
+ 9487 9488
* 338 112
* 376 112
+ 9490 9491
* 193 112
= 9492 9493
= 1 298
= 1 9147
subst 9496 9145 337 2716 9279
refl 337
law 9498
subst 9495 337 9145 9497 9499
= 9492 1
+ 7200 7224
+ 17 9502
+ 17 9503
* 9146 17
* 9148 112
= 1 9506
= 9506 1
* 9155 17
+ 51 9160
* 9510 112
= 9511 1
* 51 17
* 9154 17
+ 9513 9514
* 51 112
* 9160 112
+ 9516 9517
= 9518 1
+ 17 9514
+ 112 9517
= 9521 113
= 9517 1
* 9153 17
+ 9513 9524
* 9159 112
+ 9516 9526
= 9527 1
+ 17 9524
+ 112 9526
= 9530 113
= 9526 1
+ 7210 7237
+ 7212 8011
= 9534 1
+ 7200 7237
* 112 375
+ 9537 8011
+ 9537 1
= 9538 9539
refl 9536
law 9541
subst 9540 7237 7224 8016 9542
+ 1 8011
= 9534 9544
refl 9533
law 9546
subst 9545 7210 7200 7218 9547
subst 9535 9536 9502 9543 9548
* 9159 1
+ 7188 7187
= 9550 9551
* 9196 1
+ 7187 59
= 9553 9554
all 9555
spec 80 234 2716
spec 9556 375 9557
spec 9552 17 9558
subst 9532 9533 9502 9549 9559
refl 9529
law 9561
subst 9531 9524 9502 9560 9562
+ 1 9526
= 9527 9564
spec 56 17 2716
refl 9525
law 9567
subst 9565 9513 17 9566 9568
subst 9528 9529 9503 9563 9569
* 9160 1
+ 55 9550
= 9571 9572
* 9211 1
+ 55 59
= 9574 9575
all 9576
spec 80 51 2716
spec 9577 9153 9578
spec 9573 17 9579
subst 9523 9525 9503 9570 9580
refl 9520
law 9582
subst 9522 9514 9503 9581 9583
+ 1 9517
= 9518 9585
refl 9515
law 9587
subst 9586 9513 17 9566 9588
subst 9519 9520 9504 9584 9589
* 9510 1
+ 55 9571
= 9591 9592
spec 9577 9154 9578
spec 9593 17 9594
subst 9512 9515 9504 9590 9595
= 9506 7239
refl 9505
law 9598
subst 9597 9146 9155 9284 9599
subst 9508 9509 9504 9596 9600
subst 9507 9505 9504 9601 9599
+ 17 7224
+ 17 7200
+ 9603 9604
* 112 337
+ 112 9606
+ 112 9537
+ 9607 9608
= 9609 1
+ 7224 9604
+ 17 9611
+ 9606 9608
+ 112 9613
= 9614 113
= 9613 1
+ 7224 7200
+ 17 9617
+ 9606 9537
+ 112 9619
= 9620 113
+ 9606 1
+ 1 9606
= 9622 9623
spec 15 7224 2716
spec 9624 7200 9625
refl 9618
law 9627
subst 9621 9617 9502 9626 9628
+ 9606 113
+ 112 9622
= 9630 9631
* 127 298
+ 9633 8
+ 9633 1
+ 5 9635
= 9634 9636
all 9637
spec 34 7224 2716
spec 9638 17 9639
spec 9632 7200 9640
subst 9616 9618 9503 9629 9641
refl 9612
law 9643
subst 9615 9611 9503 9642 9644
+ 9607 1
= 9646 9631
+ 127 5
+ 9648 1
+ 127 8
= 9649 9650
all 9651
spec 23 17 2716
spec 9652 7224 9653
spec 9647 9604 9654
subst 9610 9612 9504 9645 9655
+ 9603 9488
+ 9607 9491
= 9658 9646
= 9491 1
* 9286 17
* 9169 112
= 9662 1
+ 9513 7210
+ 9516 7212
= 9665 1
+ 17 7210
+ 112 7212
= 9668 113
refl 9667
law 9670
subst 9669 7210 7200 7218 9671
+ 1 7212
= 9665 9673
refl 9664
law 9675
subst 9674 9513 17 9566 9676
subst 9666 9667 9604 9672 9677
* 9169 1
+ 55 7188
= 9679 9680
spec 9577 234 9578
spec 9681 17 9682
subst 9663 9664 9604 9678 9683
= 9491 7239
refl 9488
law 9686
subst 9685 296 9286 9335 9687
subst 9660 9661 9604 9684 9688
refl 9657
law 9690
subst 9659 9488 9604 9689 9691
+ 1 9491
= 9492 9693
= 9490 1
* 9169 17
* 9240 112
= 9697 1
+ 9513 7237
+ 9516 8011
= 9700 1
+ 17 7237
+ 112 8011
= 9703 113
refl 9702
law 9705
subst 9704 7237 7224 8016 9706
= 9700 9544
refl 9699
law 9709
subst 9708 9513 17 9566 9710
subst 9701 9702 9603 9707 9711
* 9240 1
+ 55 7187
= 9713 9714
spec 9577 375 9578
spec 9715 17 9716
subst 9698 9699 9603 9712 9717
= 9490 7239
refl 9487
law 9720
subst 9719 376 9169 9277 9721
subst 9695 9696 9603 9718 9722
refl 9489
law 9724
subst 9694 9487 9603 9723 9725
subst 9501 9657 9605 9692 9726
subst 9501 9605 9504 9656 9727
subst 9501 9504 9505 9602 9728
subst 9494 9145 337 9500 9729
* 338 1
+ 9731 9484
= 9732 9492
= 1 9480
+ 375 296
= 9735 337
imp 5975 1102
imp 3764 6987
imp 9738 89
imp 9739 89
imp 5983 9740
imp 9741 89
imp 9742 89
all 9743
imp 9744 89
imp 9745 89
all 9746
imp 9747 89
imp 9748 89
all 9749
imp 9750 89
imp 9751 89
all 9752
imp 9753 89
imp 5981 9754
imp 9755 89
imp 9737 9756
imp 9757 89
+ 337 376
= 9759 298
* 70 234
= 9761 112
imp 8469 9762
imp 1796 9763
imp 7306 9764
imp 9760 9765
imp 7374 9766
+ 298 338
= 9768 327
= 2436 127
imp 8597 9770
imp 5038 9771
imp 7492 9772
imp 9769 9773
imp 7466 9774
all 9775
+ 327 299
= 9777 253
imp 8733 3399
imp 1184 9779
imp 1147 9780
imp 9778 9781
imp 7540 9782
all 9783
all 9784
imp 403 1186
imp 6007 9786
imp 3764 9787
imp 5983 9788
imp 7626 9789
all 9790
all 9791
all 9792
imp 7639 1102
imp 7672 1190
imp 9795 89
imp 9796 89
imp 2517 9797
imp 9798 89
imp 9799 89
imp 7648 9800
imp 9801 89
imp 9802 89
all 9803
imp 9804 89
imp 9805 89
all 9806
imp 9807 89
imp 9808 89
all 9809
imp 9810 89
imp 9811 89
all 9812
imp 9813 89
imp 7646 9814
imp 9815 89
imp 9794 9816
imp 9817 89
imp 7344 1443
imp 6175 9819
imp 7320 9820
imp 9818 9821
all 9822
all 9823
all 9824
all 9825
imp 3111 1102
imp 3153 1193
imp 9828 89
imp 9829 89
imp 3117 9830
imp 9831 89
imp 9832 89
all 9833
imp 9834 89
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
all 9839
imp 9840 89
imp 9841 89
all 9842
imp 9843 89
imp 3116 9844
imp 9845 89
imp 9827 9846
imp 9847 89
= 1033 1119
imp 7412 1444
imp 9849 9850
imp 9848 9851
all 9852
all 9853
all 9854
all 9855
all 9856
spec 1453 337 2716
spec 9857 375 9858
spec 9826 127 9859
spec 9793 296 9860
spec 9785 17 9861
spec 9776 5 9862
spec 9767 8329 9863
mp 9758 9864 2716
= 9759 1
subst 9496 9145 9154 9281 9279
= 9759 5977
refl 9735
law 9869
subst 9868 296 9286 9335 9870
subst 9866 9290 9154 9305 9871
subst 9866 9154 9145 9867 9872
subst 9866 9145 337 2716 9873
mp 9736 9865 9874
mp 1796 9875 2716
mp 1820 9876 2716
mp 8360 9877 9467
refl 9473
law 9879
subst 9734 9473 17 9878 9880
* 376 1
+ 9490 9882
= 9883 9492
= 1 9483
= 9145 337
imp 6035 3396
imp 6066 3403
imp 9888 89
imp 9889 89
imp 3764 9890
imp 9891 89
imp 9892 89
imp 6042 9893
imp 9894 89
imp 9895 89
all 9896
imp 9897 89
imp 9898 89
all 9899
imp 9900 89
imp 9901 89
all 9902
imp 9903 89
imp 9904 89
all 9905
imp 9906 89
imp 6040 9907
imp 9908 89
imp 9887 9909
imp 9910 89
= 6131 299
imp 9912 89
all 9913
imp 9914 89
imp 9915 1102
= 3720 327
imp 9917 89
all 9918
imp 9919 89
= 8483 1156
imp 8508 1190
imp 9922 89
imp 9923 89
imp 6175 9924
imp 9925 89
imp 9926 89
imp 9921 9927
imp 9928 89
imp 9929 89
all 9930
imp 9931 89
imp 9932 89
all 9933
imp 9934 89
imp 9935 89
all 9936
imp 9937 89
imp 9938 89
all 9939
imp 9940 89
imp 9920 9941
imp 9942 89
imp 9916 9943
imp 9944 89
= 9147 298
* 8470 127
= 9947 112
imp 7578 9948
imp 8414 9949
imp 7306 9950
imp 9946 9951
imp 9945 9952
= 7375 1043
imp 9954 89
all 9955
imp 9956 89
imp 9957 7312
= 6131 253
imp 9959 89
all 9960
imp 9961 89
= 8610 1119
imp 8670 7350
imp 9964 89
imp 9965 89
imp 7412 9966
imp 9967 89
imp 9968 89
imp 9963 9969
imp 9970 89
imp 9971 89
all 9972
imp 9973 89
imp 9974 89
all 9975
imp 9976 89
imp 9977 89
all 9978
imp 9979 89
imp 9980 89
all 9981
imp 9982 89
imp 9962 9983
imp 9984 89
imp 9958 9985
imp 9986 89
+ 299 337
= 9988 327
= 1539 127
imp 7140 9990
imp 5310 9991
imp 7492 9992
imp 9989 9993
imp 9987 9994
all 9995
= 2853 1511
imp 9997 89
all 9998
imp 9999 89
imp 10000 7380
= 7375 1035
imp 10002 89
all 10003
imp 10004 89
= 8745 1148
imp 8805 7442
imp 10007 89
imp 10008 89
imp 2887 10009
imp 10010 89
imp 10011 89
imp 10006 10012
imp 10013 89
imp 10014 89
all 10015
imp 10016 89
imp 10017 89
all 10018
imp 10019 89
imp 10020 89
all 10021
imp 10022 89
imp 10023 89
all 10024
imp 10025 89
imp 10005 10026
imp 10027 89
imp 10001 10028
imp 10029 89
+ 1043 298
= 10031 253
imp 9372 2437
imp 5907 10033
imp 1147 10034
imp 10032 10035
imp 10030 10036
all 10037
all 10038
= 2059 1476
imp 10040 89
all 10041
imp 10042 89
imp 10043 7504
= 2853 1156
imp 10045 89
all 10046
imp 10047 89
= 8855 1111
imp 8915 7516
imp 10050 89
imp 10051 89
imp 2106 10052
imp 10053 89
imp 10054 89
imp 10049 10055
imp 10056 89
imp 10057 89
all 10058
imp 10059 89
imp 10060 89
all 10061
imp 10062 89
imp 10063 89
all 10064
imp 10065 89
imp 10066 89
all 10067
imp 10068 89
imp 10048 10069
imp 10070 89
imp 10044 10071
imp 10072 89
imp 403 3399
imp 6066 10074
imp 3764 10075
imp 6042 10076
imp 10073 10077
all 10078
all 10079
all 10080
= 2470 1157
imp 10082 89
all 10083
imp 10084 89
imp 10085 1102
= 2059 1119
imp 10087 89
all 10088
imp 10089 89
= 8965 2169
imp 2517 9028
imp 10092 89
imp 10093 89
imp 10091 10094
imp 10095 89
imp 10096 89
all 10097
imp 10098 89
imp 10099 89
all 10100
imp 10101 89
imp 10102 89
all 10103
imp 10104 89
imp 10105 89
all 10106
imp 10107 89
imp 10090 10108
imp 10109 89
imp 10086 10110
imp 10111 89
imp 8508 1443
imp 6175 10113
imp 9921 10114
imp 10112 10115
all 10116
all 10117
all 10118
all 10119
spec 9857 376 9858
spec 10120 112 10121
spec 10081 234 10122
spec 10039 17 10123
spec 9996 377 10124
spec 9953 1 10125
mp 9911 10126 2716
mp 9886 10127 2716
mp 1796 10128 2716
mp 8387 10129 9435
mp 7102 10130 2716
refl 9476
law 10132
subst 9885 9476 17 10131 10133
subst 9884 17 9476 10134 9725
subst 9733 17 9473 9881 10135
subst 9486 9489 8332 9730 10136
* 5 112
* 1 10138
* 112 234
* 5 10140
* 1 10141
* 234 375
* 112 10143
* 5 10144
* 1 10145
* 5 9537
* 1 10147
* 5 127
* 1 10149
* 127 234
* 5 10151
* 1 10152
* 127 10143
* 5 10154
* 1 10155
* 127 375
* 5 10157
* 1 10158
+ 10156 10159
+ 10153 10160
+ 10150 10161
+ 10148 10162
+ 10146 10163
+ 10142 10164
+ 10139 10165
= 1 9485
+ 10146 10148
+ 10142 10168
+ 10139 10169
+ 10162 10170
* 17 10143
* 5 10172
* 375 337
* 234 10174
* 17 10175
* 5 10176
* 234 337
* 17 10178
* 5 10179
+ 10177 10180
+ 10173 10181
+ 7201 10182
* 17 127
* 5 10184
* 17 10157
* 5 10186
* 127 10174
* 17 10188
* 5 10189
* 127 337
* 17 10191
* 5 10192
+ 10190 10193
+ 10187 10194
+ 10185 10195
+ 10183 10196
= 10197 1
+ 10148 10161
+ 10146 10199
+ 10142 10200
+ 10139 10201
+ 10150 10202
+ 10193 10182
+ 10190 10204
+ 10187 10205
+ 10185 10206
+ 7201 10207
= 10208 1
+ 10150 10201
+ 10139 10210
+ 7201 10206
+ 10185 10212
+ 10185 1
= 10213 10214
= 10212 1
+ 10150 10200
+ 10142 10217
+ 7201 10205
+ 10187 10219
+ 10187 1
= 10220 10221
= 10219 1
+ 10150 10199
+ 10146 10224
+ 7201 10204
+ 10190 10226
+ 10190 1
= 10227 10228
+ 10193 1
+ 7201 10230
+ 7201 1
+ 10193 10232
= 10231 10233
* 17 9537
+ 10235 8
+ 10235 1
+ 5 10237
= 10236 10238
all 10239
spec 34 10150 2716
spec 10240 10148 10241
spec 10234 10161 10242
refl 10225
law 10244
subst 10229 10224 10163 10243 10245
+ 7201 10228
+ 10190 10232
= 10247 10248
spec 10240 10146 10241
spec 10249 10199 10250
subst 10223 10225 10164 10246 10251
refl 10218
law 10253
subst 10222 10217 10164 10252 10254
+ 7201 10221
+ 10187 10232
= 10256 10257
spec 10240 10142 10241
spec 10258 10200 10259
subst 10216 10218 10165 10255 10260
refl 10211
law 10262
subst 10215 10210 10165 10261 10263
+ 7201 10214
+ 10185 10232
= 10265 10266
spec 10240 10139 10241
spec 10267 10201 10268
subst 10209 10211 10166 10264 10269
+ 10161 10170
+ 10150 10271
+ 10182 10196
+ 7201 10273
= 10274 10232
= 10273 1
+ 10148 10160
+ 10146 10277
+ 10142 10278
+ 10139 10279
+ 10153 10280
+ 10193 10181
+ 10190 10282
+ 10187 10283
+ 10185 10284
+ 10173 10285
= 10286 1
+ 10153 10279
+ 10139 10288
+ 10173 10284
+ 10185 10290
= 10291 10214
= 10290 1
+ 10153 10278
+ 10142 10294
+ 10173 10283
+ 10187 10296
= 10297 10221
= 10296 1
+ 10153 10277
+ 10146 10300
+ 10173 10282
+ 10190 10302
= 10303 10228
+ 10173 10230
+ 10173 1
+ 10193 10306
= 10305 10307
* 112 10174
* 17 10309
+ 10310 8
+ 10310 1
+ 5 10312
= 10311 10313
all 10314
spec 34 10153 2716
spec 10315 10148 10316
spec 10308 10160 10317
refl 10301
law 10319
subst 10304 10300 10199 10318 10320
+ 10173 10228
+ 10190 10306
= 10322 10323
spec 10315 10146 10316
spec 10324 10277 10325
subst 10299 10301 10200 10321 10326
refl 10295
law 10328
subst 10298 10294 10200 10327 10329
+ 10173 10221
+ 10187 10306
= 10331 10332
spec 10315 10142 10316
spec 10333 10278 10334
subst 10293 10295 10201 10330 10335
refl 10289
law 10337
subst 10292 10288 10201 10336 10338
+ 10173 10214
+ 10185 10306
= 10340 10341
spec 10315 10139 10316
spec 10342 10279 10343
subst 10287 10289 10202 10339 10344
+ 10160 10170
+ 10153 10346
+ 10181 10196
+ 10173 10348
= 10349 10306
= 10348 1
+ 10148 10159
+ 10146 10352
+ 10142 10353
+ 10139 10354
+ 10156 10355
+ 10193 10180
+ 10190 10357
+ 10187 10358
+ 10185 10359
+ 10177 10360
= 10361 1
+ 10156 10354
+ 10139 10363
+ 10177 10359
+ 10185 10365
= 10366 10214
= 10365 1
+ 10156 10353
+ 10142 10369
+ 10177 10358
+ 10187 10371
= 10372 10221
= 10371 1
+ 10156 10352
+ 10146 10375
+ 10177 10357
+ 10190 10377
= 10378 10228
+ 10177 10230
+ 10177 1
+ 10193 10381
= 10380 10382
* 337 298
* 375 10384
* 112 10385
* 17 10386
+ 10387 8
+ 10387 1
+ 5 10389
= 10388 10390
all 10391
spec 34 10156 2716
spec 10392 10148 10393
spec 10383 10159 10394
refl 10376
law 10396
subst 10379 10375 10277 10395 10397
+ 10177 10228
+ 10190 10381
= 10399 10400
spec 10392 10146 10393
spec 10401 10352 10402
subst 10374 10376 10278 10398 10403
refl 10370
law 10405
subst 10373 10369 10278 10404 10406
+ 10177 10221
+ 10187 10381
= 10408 10409
spec 10392 10142 10393
spec 10410 10353 10411
subst 10368 10370 10279 10407 10412
refl 10364
law 10414
subst 10367 10363 10279 10413 10415
+ 10177 10214
+ 10185 10381
= 10417 10418
spec 10392 10139 10393
spec 10419 10354 10420
subst 10362 10364 10280 10416 10421
+ 10159 10170
+ 10156 10423
+ 10180 10196
+ 10177 10425
= 10426 10381
= 10425 1
+ 10159 10169
+ 10139 10429
+ 10180 10195
+ 10185 10431
= 10432 10214
= 10431 1
+ 10159 10168
+ 10142 10435
+ 10180 10194
+ 10187 10437
= 10438 10221
= 10437 1
+ 10159 10148
+ 10146 10441
+ 10180 10193
+ 10190 10443
= 10444 10228
+ 10180 1
+ 1 10180
= 10446 10447
spec 15 10159 2716
spec 10448 10148 10449
refl 10442
law 10451
subst 10445 10441 10352 10450 10452
+ 10180 10228
+ 10190 10446
= 10454 10455
* 375 298
* 112 10457
* 17 10458
+ 10459 8
+ 10459 1
+ 5 10461
= 10460 10462
all 10463
spec 34 10159 2716
spec 10464 10146 10465
spec 10456 10148 10466
subst 10440 10442 10353 10453 10467
refl 10436
law 10469
subst 10439 10435 10353 10468 10470
+ 10180 10221
+ 10187 10446
= 10472 10473
spec 10464 10142 10465
spec 10474 10168 10475
subst 10434 10436 10354 10471 10476
refl 10430
law 10478
subst 10433 10429 10354 10477 10479
+ 10180 10214
+ 10185 10446
= 10481 10482
spec 10464 10139 10465
spec 10483 10169 10484
subst 10428 10430 10355 10480 10485
refl 10424
law 10487
subst 10427 10423 10355 10486 10488
+ 10181 1
+ 10177 10446
= 10490 10491
+ 10387 5
+ 10493 1
= 10494 10388
all 10495
spec 23 10156 2716
spec 10496 10159 10497
spec 10492 10170 10498
subst 10351 10424 10356 10489 10499
subst 10351 10356 10280 10422 10500
refl 10347
law 10502
subst 10350 10346 10280 10501 10503
+ 10182 1
+ 10173 10490
= 10505 10506
+ 10310 5
+ 10508 1
= 10509 10311
all 10510
spec 23 10153 2716
spec 10511 10160 10512
spec 10507 10170 10513
subst 10276 10347 10281 10504 10514
subst 10276 10281 10202 10345 10515
refl 10272
law 10517
subst 10275 10271 10202 10516 10518
+ 10183 1
+ 7201 10505
= 10520 10521
+ 10235 5
+ 10523 1
= 10524 10236
all 10525
spec 23 10150 2716
spec 10526 10161 10527
spec 10522 10170 10528
subst 10198 10272 10203 10519 10529
subst 10198 10203 10166 10270 10530
+ 10162 9477
+ 10183 9484
= 10533 10520
= 9484 1
+ 10139 10148
* 9286 10536
+ 10185 10193
* 9169 10538
= 10539 1
+ 10142 10146
+ 10536 10541
+ 10187 10190
+ 10538 10543
= 10544 1
+ 10148 10541
+ 10139 10546
+ 10193 10543
+ 10185 10548
= 10549 10214
= 10548 1
+ 10148 10146
+ 10142 10552
+ 10193 10190
+ 10187 10554
= 10555 10221
+ 1 10193
= 10230 10557
spec 15 10148 2716
spec 10558 10146 10559
refl 10553
law 10561
subst 10556 10552 10168 10560 10562
+ 10193 10221
+ 10187 10230
= 10564 10565
* 234 298
* 112 10567
* 17 10568
+ 10569 8
+ 10569 1
+ 5 10571
= 10570 10572
all 10573
spec 34 10148 2716
spec 10574 10142 10575
spec 10566 10146 10576
subst 10551 10553 10169 10563 10577
refl 10547
law 10579
subst 10550 10546 10169 10578 10580
+ 10538 1
+ 10185 10230
= 10582 10583
* 17 10140
+ 10585 5
+ 10586 1
+ 10585 8
= 10587 10588
all 10589
spec 23 10139 2716
spec 10590 10148 10591
spec 10584 10541 10592
subst 10545 10547 10170 10581 10593
* 51 10536
* 234 10536
+ 10595 10596
* 51 10538
* 375 10538
+ 10598 10599
= 10600 1
+ 10536 10596
+ 10538 10599
= 10603 10582
= 10599 1
* 234 10139
* 234 10148
+ 10606 10607
* 375 10185
* 375 10193
+ 10609 10610
= 10611 1
+ 10142 10607
+ 10187 10610
= 10614 10221
= 10610 1
* 234 10147
* 1 10617
* 375 10192
* 5 10619
= 10620 59
= 10619 1
* 234 9537
* 5 10623
* 375 10191
* 17 10625
= 10626 70
= 10625 1
* 10140 375
* 10157 1
* 127 7188
= 10630 10631
* 7235 1
* 234 59
= 10633 10634
all 10635
spec 86 112 2716
spec 10636 234 10637
spec 10632 375 10638
* 234 112
* 10640 375
* 375 127
* 10642 337
= 10643 8000
spec 7216 112 7217
refl 10641
law 10646
subst 10644 10640 10140 10645 10647
= 1 10643
* 10642 1
* 127 1
* 375 10651
= 10650 10652
spec 7253 112 7254
spec 10653 375 10654
subst 10649 10641 10623 10655 10647
subst 10628 10641 10629 10648 10656
subst 10628 10629 10144 10639 10657
refl 10624
law 10659
subst 10627 10623 10144 10658 10660
* 7222 9537
spec 7227 9537 7233
* 7235 9537
* 7237 10191
* 1 10191
= 10665 10666
refl 10664
law 10668
subst 10667 7235 7222 7241 10669
= 1 10665
spec 7248 9537 7255
subst 10671 10664 10617 10672 10669
subst 10622 10664 10662 10670 10673
subst 10622 10662 10624 10663 10674
subst 10622 10624 10145 10661 10675
refl 10618
law 10677
subst 10621 10617 10145 10676 10678
* 1 234
* 10680 10147
* 8020 1
* 5 7188
= 10682 10683
spec 86 1 2716
spec 85 234 10685
spec 10684 10147 10686
* 234 1
* 10688 10147
* 8028 10192
* 1 10192
= 10690 10691
spec 7216 1 7217
refl 10689
law 10694
subst 10692 10688 10680 10693 10695
= 1 10690
* 8028 1
* 375 59
= 10698 10699
spec 7253 1 7254
spec 10700 10147 10701
subst 10697 10689 10607 10702 10695
subst 10616 10689 10681 10696 10703
subst 10616 10681 10618 10687 10704
subst 10616 10618 10146 10679 10705
refl 10613
law 10707
subst 10615 10607 10146 10706 10708
+ 1 10610
= 10611 10710
= 10609 1
* 234 10138
* 1 10713
* 375 10184
* 5 10715
= 10716 59
= 10715 1
* 5 10640
* 17 10642
= 10720 70
refl 10719
law 10722
subst 10721 10640 10140 10645 10723
* 7222 112
spec 7227 112 7233
* 7235 112
* 7237 127
* 1 127
= 10728 10729
refl 10727
law 10731
subst 10730 7235 7222 7241 10732
= 1 10728
spec 7248 112 7255
subst 10734 10727 10713 10735 10732
subst 10718 10727 10725 10733 10736
subst 10718 10725 10719 10726 10737
subst 10718 10719 10141 10724 10738
refl 10714
law 10740
subst 10717 10713 10141 10739 10741
* 10680 10138
spec 10684 10138 10686
* 10688 10138
* 8028 10184
* 1 10184
= 10746 10747
refl 10745
law 10749
subst 10748 10688 10680 10693 10750
= 1 10746
spec 10700 10138 10701
subst 10752 10745 10606 10753 10750
subst 10712 10745 10743 10751 10754
subst 10712 10743 10714 10744 10755
subst 10712 10714 10142 10742 10756
refl 10608
law 10758
subst 10711 10606 10142 10757 10759
subst 10612 10613 10541 10709 10760
* 375 10214
+ 10609 7188
= 10762 10763
* 337 8
+ 7249 7187
= 10765 10766
all 10767
spec 74 234 2716
spec 10768 10139 10769
spec 10764 10148 10770
subst 10605 10608 10541 10761 10771
refl 10602
law 10773
subst 10604 10596 10541 10772 10774
+ 1 10599
= 10600 10776
= 10598 1
* 51 10139
* 51 10148
+ 10779 10780
* 51 10185
* 51 10193
+ 10782 10783
= 10784 1
+ 10139 10780
+ 10185 10783
= 10787 10214
spec 56 10148 2716
refl 10786
law 10790
subst 10788 10780 10148 10789 10791
+ 1 10783
= 10784 10793
spec 56 10139 2716
refl 10781
law 10796
subst 10794 10779 10139 10795 10797
subst 10785 10786 10536 10792 10798
* 51 10214
+ 10782 55
= 10800 10801
* 51 8
+ 238 55
= 10803 10804
all 10805
spec 74 51 2716
spec 10806 10139 10807
spec 10802 10148 10808
subst 10778 10781 10536 10799 10809
refl 10597
law 10811
subst 10777 10595 10536 10810 10812
subst 10601 10602 10542 10775 10813
spec 9681 10536 9682
subst 10540 10597 10542 10814 10815
subst 10540 10542 10170 10594 10816
* 9286 9476
* 9169 9483
= 10819 9679
= 9483 1
* 1 8020
+ 64 10822
* 10823 112
* 5 8022
+ 7205 10825
* 10826 127
= 10827 1
* 64 112
* 10822 112
+ 10829 10830
* 7205 127
* 10825 127
+ 10832 10833
= 10834 1
+ 10139 10830
+ 10185 10833
= 10837 10214
= 10833 1
* 8020 112
* 1 10840
* 8022 127
* 5 10842
= 10843 59
= 10842 1
* 5 7212
* 337 127
* 17 10847
= 10848 70
spec 8014 112 8015
refl 10846
law 10851
subst 10849 7212 9537 10850 10852
spec 8025 112 8026
subst 10845 10846 10147 10853 10854
refl 10841
law 10856
subst 10844 10840 10147 10855 10857
* 10825 1
* 5 8023
= 10859 10860
spec 85 8020 10685
spec 10861 112 10862
subst 10839 10841 10148 10858 10863
refl 10836
law 10865
subst 10838 10830 10148 10864 10866
+ 1 10833
= 10834 10868
* 7205 1
* 5 70
= 10870 10871
spec 85 5 10685
spec 10872 112 10873
refl 10831
law 10875
subst 10869 10829 10139 10874 10876
subst 10835 10836 10536 10867 10877
* 10826 1
+ 10870 10859
= 10879 10880
+ 7207 5
* 10882 1
+ 7271 59
= 10883 10884
all 10885
spec 80 64 2716
spec 10886 10822 10887
spec 10881 112 10888
subst 10828 10831 10536 10878 10889
= 9483 10729
= 9482 1
+ 5 8020
* 10893 1
+ 17 8022
* 10895 5
= 10896 1
+ 59 10682
* 8022 5
+ 69 10899
= 10900 1
+ 64 10682
+ 7205 10899
+ 7205 1
= 10903 10904
= 10899 1
* 5 7215
* 5 337
* 17 10908
= 10909 1
* 64 375
spec 10872 375 10873
* 69 337
= 10913 8000
* 1 17
= 70 10915
spec 66 5 2716
spec 10916 1 10917
refl 2436
law 10919
subst 10914 59 64 10918 10920
= 1 10913
spec 7231 1 7232
spec 84 375 10923
subst 10922 2436 10907 10924 10920
subst 10910 2436 10911 10921 10925
subst 10910 10911 10822 10912 10926
* 17 7249
= 10928 70
spec 8014 1 8015
refl 10683
law 10931
subst 10929 7188 7215 10930 10932
spec 8025 1 8026
subst 10906 10683 10907 10933 10934
subst 10906 10907 10822 10927 10935
refl 10902
law 10937
subst 10905 10682 10822 10936 10938
+ 1 10899
= 10900 10940
refl 10898
law 10942
subst 10941 59 64 10918 10943
subst 10901 10902 10823 10939 10944
* 10895 1
+ 70 8023
= 10946 10947
* 135 1
+ 478 59
= 10949 10950
all 10951
spec 80 5 2716
spec 10952 8020 10953
spec 10948 1 10954
subst 10897 10898 10823 10945 10955
= 9482 64
= 8332 1
* 9169 5
* 9240 17
= 10960 1
+ 238 8028
+ 9513 8030
= 10963 1
+ 5 8028
+ 17 8030
= 10966 25
refl 10965
law 10968
subst 10967 8028 8020 8033 10969
+ 1 8030
= 10963 10971
spec 56 5 2716
refl 10962
law 10974
subst 10972 238 5 10973 10975
subst 10964 10965 10893 10970 10976
spec 9715 5 9716
subst 10961 10962 10893 10977 10978
= 8332 10915
refl 377
law 10981
subst 10980 376 9169 9277 10982
subst 10958 10959 10893 10979 10983
refl 9475
law 10985
subst 10957 377 10893 10984 10986
subst 10892 10894 10823 10956 10987
subst 10891 9475 10823 10988 10133
subst 10821 10824 10536 10890 10989
refl 10818
law 10991
subst 10820 9476 10536 10990 10992
* 1 9483
= 9484 10994
refl 9477
law 10996
subst 10995 296 9286 9335 10997
subst 10535 10818 10537 10993 10998
subst 10535 10537 10170 10817 10999
refl 10532
law 11001
subst 10534 9477 10170 11000 11002
+ 1 9484
= 9485 11004
= 9481 1
+ 10150 10153
* 9169 11007
+ 7201 10173
* 9240 11009
= 11010 1
+ 11007 10160
+ 11009 1
+ 7201 10306
= 11013 11014
spec 10526 10153 10527
spec 11015 10160 11016
* 51 11007
* 375 11007
+ 11018 11019
* 51 11009
* 337 11009
+ 11021 11022
= 11023 1
+ 11007 11019
+ 11009 11022
= 11026 11013
= 11022 1
+ 10159 10156
spec 10448 10156 10449
* 375 10150
* 375 10153
+ 11031 11032
* 337 7201
* 337 10173
+ 11034 11035
= 11036 1
+ 10159 11032
+ 10180 11035
= 11039 10446
= 11035 1
* 375 10152
* 1 11042
* 337 10172
* 5 11044
= 11045 59
= 11044 1
* 375 10151
* 5 11048
* 337 10143
* 17 11050
= 11051 70
= 11050 1
* 375 234
* 127 11054
* 337 375
* 234 11056
= 11057 10688
spec 8014 234 8015
refl 11055
law 11060
subst 11058 11054 10143 11059 11061
* 10157 234
* 10178 1
* 234 7187
= 11064 11065
all 10700
spec 86 127 2716
spec 11067 375 11068
spec 11066 234 11069
* 10642 234
* 337 234
* 11072 375
= 11073 7215
spec 8014 127 8015
refl 11071
law 11076
subst 11074 10642 10157 11075 11077
= 1 11073
* 11072 1
* 337 10688
= 11080 11081
spec 8045 127 8046
spec 11082 234 11083
subst 11079 11071 11048 11084 11077
subst 11053 11071 11063 11078 11085
subst 11053 11063 11055 11070 11086
subst 11053 11055 10154 11062 11087
refl 11049
law 11089
subst 11052 11048 10154 11088 11090
* 8020 10151
spec 8025 10151 8026
* 8028 10151
* 8030 10143
* 1 10143
= 11095 11096
refl 11094
law 11098
subst 11097 8028 8020 8033 11099
= 1 11095
spec 8040 10151 8047
subst 11101 11094 11042 11102 11099
subst 11047 11094 11092 11100 11103
subst 11047 11092 11049 11093 11104
subst 11047 11049 10155 11091 11105
refl 11043
law 11107
subst 11046 11042 10155 11106 11108
* 7215 10152
* 10908 1
* 5 7187
= 11111 11112
spec 85 375 10685
spec 11113 10152 11114
* 7188 10152
* 7249 10172
* 1 10172
= 11117 11118
refl 11116
law 11120
subst 11119 7188 7215 10930 11121
= 1 11117
spec 8045 1 8046
spec 7252 10152 11124
subst 11123 11116 11032 11125 11121
subst 11041 11116 11110 11122 11126
subst 11041 11110 11043 11115 11127
subst 11041 11043 10156 11109 11128
refl 11038
law 11130
subst 11040 11032 10156 11129 11131
+ 1 11035
= 11036 11133
= 11034 1
* 375 10149
* 1 11136
* 337 7200
* 5 11138
= 11139 59
= 11138 1
* 5 10642
* 17 11072
= 11143 70
refl 11142
law 11145
subst 11144 10642 10157 11075 11146
* 8020 127
spec 8025 127 8026
* 8028 127
* 8030 234
= 11151 10680
refl 11150
law 11153
subst 11152 8028 8020 8033 11154
= 1 11151
spec 8040 127 8047
subst 11156 11150 11136 11157 11154
subst 11141 11150 11148 11155 11158
subst 11141 11148 11142 11149 11159
subst 11141 11142 10158 11147 11160
refl 11137
law 11162
subst 11140 11136 10158 11161 11163
* 7215 10149
spec 11113 10149 11114
* 7188 10149
* 7249 7200
* 1 7200
= 11168 11169
refl 11167
law 11171
subst 11170 7188 7215 10930 11172
= 1 11168
spec 7252 10149 11124
subst 11174 11167 11031 11175 11172
subst 11135 11167 11165 11173 11176
subst 11135 11165 11137 11166 11177
subst 11135 11137 10159 11164 11178
refl 11033
law 11180
subst 11134 11031 10159 11179 11181
subst 11037 11038 11029 11132 11182
* 337 10232
+ 11034 7187
= 11184 11185
* 298 8
* 298 1
+ 8041 11188
= 11187 11189
all 11190
spec 74 375 2716
spec 11191 10150 11192
spec 11186 10153 11193
subst 11028 11033 11029 11183 11194
subst 11028 11029 10160 11030 11195
refl 11025
law 11197
subst 11027 11019 10160 11196 11198
+ 1 11022
= 11023 11200
= 11021 1
* 51 10150
* 51 10153
+ 11203 11204
* 51 7201
* 51 10173
+ 11206 11207
= 11208 1
+ 10150 11204
+ 7201 11207
= 11211 10232
spec 56 10153 2716
refl 11210
law 11214
subst 11212 11204 10153 11213 11215
+ 1 11207
= 11208 11217
spec 56 10150 2716
refl 11205
law 11220
subst 11218 11203 10150 11219 11221
subst 11209 11210 11007 11216 11222
* 51 10232
+ 11206 55
= 11224 11225
spec 10806 10150 10807
spec 11226 10153 11227
subst 11202 11205 11007 11223 11228
refl 11020
law 11230
subst 11201 11018 11007 11229 11231
subst 11024 11025 11012 11199 11232
spec 9715 11007 9716
subst 11011 11020 11012 11233 11234
subst 11011 11012 10162 11017 11235
* 9169 9473
* 9240 9480
= 11238 9713
= 9480 1
* 1 7222
+ 64 11241
* 11242 127
+ 7205 7996
* 11244 234
= 11245 1
* 64 127
* 11241 127
+ 11247 11248
* 7996 234
+ 7270 11250
= 11251 1
+ 10150 11248
+ 7201 11250
= 11254 10232
= 11250 1
* 7222 127
* 1 11257
* 7224 234
* 5 11259
= 11260 59
= 11259 1
* 234 127
* 5 11263
* 17 11054
= 11265 70
spec 7216 127 7217
refl 11264
law 11268
subst 11266 11263 10151 11267 11269
spec 7227 127 7233
subst 11262 11264 10152 11270 11271
refl 11258
law 11273
subst 11261 11257 10152 11272 11274
* 7996 1
* 5 7225
= 11276 11277
spec 85 7222 10685
spec 11278 127 11279
subst 11256 11258 10153 11275 11280
refl 11253
law 11282
subst 11255 11248 10153 11281 11283
+ 1 11250
= 11251 11285
spec 10872 127 10873
refl 11249
law 11288
subst 11286 11247 10150 11287 11289
subst 11252 11253 11007 11284 11290
* 11244 1
+ 10870 11276
= 11292 11293
spec 10886 11241 10887
spec 11294 127 11295
subst 11246 11249 11007 11291 11296
= 9480 10680
= 9479 1
+ 1 10680
* 5 11300
* 17 10893
= 11302 1
* 5 10680
+ 59 11304
* 17 8020
+ 69 11306
= 11307 1
+ 64 11304
+ 7205 11306
= 11310 10904
= 11306 1
* 64 234
spec 10872 234 10873
= 7192 7215
refl 1539
law 11316
subst 11315 59 64 10918 11317
= 1 7192
spec 84 234 10923
subst 11319 1539 11304 11320 11317
subst 11312 1539 11313 11318 11321
subst 11312 11313 11241 11314 11322
refl 11309
law 11324
subst 11311 11304 11241 11323 11325
+ 1 11306
= 11307 11327
refl 11305
law 11329
subst 11328 59 64 10918 11330
subst 11308 11309 11242 11326 11331
* 112 8
+ 148 478
= 11333 11334
all 11335
spec 74 5 2716
spec 11336 1 11337
spec 72 10680 11338
subst 11303 11305 11242 11332 11339
= 9479 70
= 377 1
* 9286 1
= 10959 1
+ 55 10688
= 10962 1
+ 1 10688
= 10965 8
refl 11347
law 11349
subst 11348 10688 10680 10693 11350
+ 1 8028
= 10962 11352
spec 56 1 2716
refl 11345
law 11355
subst 11353 55 1 11354 11356
subst 11346 11347 11300 11351 11357
spec 9681 1 9682
subst 11344 11345 11300 11358 11359
= 377 64
refl 8329
law 11362
subst 11361 296 9286 9335 11363
subst 11342 11343 11300 11360 11364
refl 9472
law 11366
subst 11341 8329 11300 11365 11367
subst 11299 11301 11242 11340 11368
subst 11298 9472 11242 11369 9880
subst 11240 11243 11007 11297 11370
refl 11237
law 11372
subst 11239 9473 11007 11371 11373
* 1 9480
= 9481 11375
refl 9474
law 11377
subst 11376 376 9169 9277 11378
subst 11006 11237 11008 11374 11379
subst 11006 11008 10162 11236 11380
refl 9478
law 11382
subst 11005 9474 10162 11381 11383
subst 9486 10532 10171 11003 11384
subst 9486 10171 10166 10531 11385
subst 10167 9478 10166 11386 11383
* 5 10143
* 1 11388
+ 11389 10822
+ 11241 11390
+ 64 11391
+ 112 127
* 11392 11393
* 17 10174
* 5 11395
+ 11396 10825
+ 7996 11397
+ 7205 11398
+ 127 234
* 11399 11400
= 11401 1
+ 10139 10150
+ 11403 10201
+ 10185 7201
+ 11405 10206
= 11406 1
+ 11405 1
= 11408 10266
spec 10590 10150 10591
spec 11409 10201 11410
subst 11407 10211 10166 10264 11411
* 64 11393
* 11391 11393
+ 11413 11414
* 7205 11400
* 11398 11400
+ 11416 11417
= 11418 1
+ 11403 11414
+ 11405 11417
= 11421 11408
= 11417 1
+ 10142 10153
+ 11424 10278
+ 10187 10173
+ 11426 10283
= 11427 1
+ 11426 1
= 11429 10332
* 112 10178
* 17 11431
+ 11432 5
+ 11433 1
+ 11432 8
= 11434 11435
all 11436
spec 23 10142 2716
spec 11437 10153 11438
spec 11430 10278 11439
subst 11428 10295 10201 10330 11440
* 11241 11393
* 11390 11393
+ 11442 11443
* 7996 11400
* 11397 11400
+ 11445 11446
= 11447 1
+ 11424 11443
+ 11426 11446
= 11450 11429
= 11446 1
+ 10146 10156
+ 11453 10352
+ 10190 10177
+ 11455 10357
= 11456 1
+ 11455 1
= 11458 10400
* 234 10384
* 112 11460
* 17 11461
+ 11462 5
+ 11463 1
+ 11462 8
= 11464 11465
all 11466
spec 23 10146 2716
spec 11467 10156 11468
spec 11459 10352 11469
subst 11457 10376 10278 10398 11470
* 11389 11393
* 10822 11393
+ 11472 11473
* 11396 11400
* 10825 11400
+ 11475 11476
= 11477 1
+ 11453 11473
+ 11455 11476
= 11480 11458
= 11476 1
* 10822 127
+ 10830 11483
* 10825 234
+ 10833 11485
= 11486 1
+ 10148 11483
+ 10193 11485
= 11489 10230
= 11485 1
* 1 11148
* 8022 234
* 5 11493
= 11494 59
= 11493 1
subst 11496 11142 10158 11147 11149
refl 11492
law 11498
subst 11495 11148 10158 11497 11499
spec 10861 127 10862
subst 11491 11492 10159 11500 11501
refl 11488
law 11503
subst 11490 11483 10159 11502 11504
+ 1 11485
= 11486 11506
refl 11484
law 11508
subst 11507 10830 10148 10864 11509
subst 11487 11488 10352 11505 11510
* 10825 128
+ 10833 10859
= 11512 11513
* 112 298
* 17 11515
* 11516 8
* 11516 5
* 11516 1
+ 11518 11519
= 11517 11520
all 11521
spec 74 10822 2716
spec 11522 112 11523
spec 11514 127 11524
subst 11482 11484 10352 11511 11525
refl 11479
law 11527
subst 11481 11473 10352 11526 11528
+ 1 11476
= 11477 11530
= 11475 1
* 11389 112
* 11389 127
+ 11533 11534
* 11396 127
* 11396 234
+ 11536 11537
= 11538 1
+ 10146 11534
+ 10190 11537
= 11541 10228
= 11537 1
* 11388 127
* 1 11544
* 11395 234
* 5 11546
= 11547 59
= 11546 1
* 10143 127
* 5 11550
* 10174 234
* 17 11552
= 11553 70
= 11552 1
* 234 10157
* 375 10178
= 11557 1
* 10151 375
* 10143 1
* 234 7188
= 11560 11561
spec 11067 234 11068
spec 11562 375 11563
* 11263 375
* 11054 337
= 11566 8000
refl 11565
law 11568
subst 11567 11263 10151 11267 11569
= 1 11566
* 11054 1
* 375 10688
= 11572 11573
spec 7253 127 7254
spec 11574 375 11575
subst 11571 11565 11556 11576 11569
subst 11558 11565 11559 11570 11577
subst 11558 11559 10154 11564 11578
* 234 10642
* 375 11072
= 11581 7188
refl 11580
law 11583
subst 11582 10642 10157 11075 11584
* 10174 1
* 375 7187
= 11586 11587
spec 7253 375 7254
spec 11588 127 11589
subst 11555 11580 11556 11585 11590
subst 11555 11556 10154 11579 11591
refl 11551
law 11593
subst 11554 11550 10154 11592 11594
* 11395 1
* 17 11586
= 11596 11597
spec 7231 10143 7232
spec 11598 127 11599
subst 11549 11551 10155 11595 11600
refl 11545
law 11602
subst 11548 11544 10155 11601 11603
* 11396 1
* 5 11596
= 11605 11606
spec 85 11388 10685
spec 11607 127 11608
subst 11543 11545 10156 11604 11609
refl 11540
law 11611
subst 11542 11534 10156 11610 11612
+ 1 11537
= 11538 11614
= 11536 1
* 11388 112
* 1 11617
* 11395 127
* 5 11619
= 11620 59
= 11619 1
* 10143 112
* 5 11623
* 10174 127
* 17 11625
= 11626 70
= 11625 1
* 234 7212
* 375 10847
= 11630 7188
refl 11629
law 11632
subst 11631 7212 9537 10850 11633
spec 11588 112 11589
subst 11628 11629 10623 11634 11635
subst 11628 10623 10144 10658 11636
refl 11624
law 11638
subst 11627 11623 10144 11637 11639
spec 11598 112 11599
subst 11622 11624 10145 11640 11641
refl 11618
law 11643
subst 11621 11617 10145 11642 11644
spec 11607 112 11608
subst 11616 11618 10146 11645 11646
refl 11535
law 11648
subst 11615 11533 10146 11647 11649
subst 11539 11540 11453 11613 11650
* 11396 128
+ 11536 11605
= 11652 11653
* 112 10384
* 17 11655
* 11656 8
* 11656 5
* 11656 1
+ 11658 11659
= 11657 11660
all 11661
spec 74 11389 2716
spec 11662 112 11663
spec 11654 127 11664
subst 11532 11535 11453 11651 11665
refl 11474
law 11667
subst 11531 11472 11453 11666 11668
subst 11478 11479 11454 11529 11669
* 11397 1
+ 11605 10859
= 11671 11672
+ 11656 5
* 11674 1
+ 11659 59
= 11675 11676
all 11677
spec 80 11389 2716
spec 11678 10822 11679
spec 11673 11393 11680
subst 11452 11474 11454 11670 11681
subst 11452 11454 10278 11471 11682
refl 11449
law 11684
subst 11451 11443 10278 11683 11685
+ 1 11446
= 11447 11687
= 11445 1
* 11241 112
+ 11690 11248
* 7996 127
+ 11692 11250
= 11693 1
+ 10142 11248
+ 10187 11250
= 11696 10221
refl 11695
law 11698
subst 11697 11248 10153 11281 11699
= 11693 11285
= 11692 1
* 1 10725
* 7224 127
* 5 11704
= 11705 59
= 11704 1
subst 11707 10719 10141 10724 10726
refl 11703
law 11709
subst 11706 10725 10141 11708 11710
spec 11278 112 11279
subst 11702 11703 10142 11711 11712
refl 11691
law 11714
subst 11701 11690 10142 11713 11715
subst 11694 11695 11424 11700 11716
* 7996 128
+ 11692 11276
= 11718 11719
* 17 9606
* 11721 8
* 11721 5
* 11721 1
+ 11723 11724
= 11722 11725
all 11726
spec 74 11241 2716
spec 11727 112 11728
spec 11720 127 11729
subst 11689 11691 11424 11717 11730
refl 11444
law 11732
subst 11688 11442 11424 11731 11733
subst 11448 11449 11425 11686 11734
* 11398 1
+ 11276 11671
= 11736 11737
+ 11721 5
* 11739 1
+ 11724 59
= 11740 11741
all 11742
spec 80 11241 2716
spec 11743 11390 11744
spec 11738 11393 11745
subst 11423 11444 11425 11735 11746
subst 11423 11425 10201 11441 11747
refl 11420
law 11749
subst 11422 11414 10201 11748 11750
+ 1 11417
= 11418 11752
= 11416 1
+ 10829 11247
+ 10832 7270
= 11756 1
+ 10139 11247
+ 10185 7270
= 11759 10214
refl 11758
law 11761
subst 11760 11247 10150 11287 11762
+ 1 7270
= 11756 11764
refl 11755
law 11766
subst 11765 10829 10139 10874 11767
subst 11757 11758 11403 11763 11768
* 7205 128
+ 10832 10870
= 11770 11771
* 7207 8
* 7207 5
+ 11774 7271
= 11773 11775
all 11776
spec 74 64 2716
spec 11777 112 11778
spec 11772 127 11779
subst 11754 11755 11403 11769 11780
refl 11415
law 11782
subst 11753 11413 11403 11781 11783
subst 11419 11420 11404 11751 11784
* 11399 1
+ 10870 11736
= 11786 11787
spec 10886 11391 10887
spec 11788 11393 11789
subst 11402 11415 11404 11785 11790
subst 11402 11404 10166 11412 11791
* 11392 233
* 11399 1686
= 11794 11786
= 4973 3308
spec 15 127 2716
spec 11796 112 11797
refl 11793
law 11799
subst 11795 233 11393 11798 11800
* 1 1686
= 9470 11802
= 9469 1
* 10893 11300
* 10895 10893
= 11806 1
+ 11242 11390
+ 11244 1
+ 7996 1
+ 7205 11810
= 11809 11811
+ 10882 1
+ 7207 8
= 11813 11814
all 11815
spec 23 64 2716
spec 11816 11241 11817
spec 11812 11390 11818
* 8020 11300
+ 11301 11820
* 8022 10893
+ 11302 11822
= 11823 1
+ 11242 11820
+ 11244 11822
= 11826 11809
= 11822 1
+ 10822 11389
+ 10825 1
+ 1 10825
= 11830 11831
spec 15 10822 2716
spec 11832 11389 11833
* 8020 10680
+ 10682 11835
* 8022 8020
+ 10899 11837
= 11838 1
+ 10822 11835
+ 10825 11837
= 11841 11830
= 11837 1
* 5 11096
* 5 10174
* 17 11845
= 11846 1
* 64 10143
spec 10872 10143 10873
* 59 10143
* 69 10174
* 1 10174
= 11851 11852
refl 11850
law 11854
subst 11853 59 64 10918 11855
= 1 11851
spec 84 10143 10923
subst 11857 11850 11844 11858 11855
subst 11847 11850 11848 11856 11859
subst 11847 11848 11389 11849 11860
* 375 10680
* 5 11862
* 337 8020
* 17 11864
= 11865 70
= 11864 1
* 1 11054
* 5 11056
= 11869 59
refl 11868
law 11871
subst 11870 11054 10143 11059 11872
* 7215 234
spec 11113 234 11114
* 7188 234
* 7249 375
= 11877 7215
refl 11876
law 11879
subst 11878 7188 7215 10930 11880
= 1 11877
spec 7252 234 11124
subst 11882 11876 11862 11883 11880
subst 11867 11876 11874 11881 11884
subst 11867 11874 11868 11875 11885
subst 11867 11868 11096 11873 11886
refl 11863
law 11888
subst 11866 11862 11096 11887 11889
spec 8025 10680 8026
subst 11843 11863 11844 11890 11891
subst 11843 11844 11389 11861 11892
refl 11840
law 11894
subst 11842 11835 11389 11893 11895
+ 1 11837
= 11838 11897
refl 11836
law 11899
subst 11898 10682 10822 10936 11900
subst 11839 11840 11829 11896 11901
* 8022 8
+ 10899 8023
= 11903 11904
* 11515 8
* 11515 5
* 11515 1
+ 11907 11908
= 11906 11909
all 11910
spec 74 8020 2716
spec 11911 1 11912
spec 11905 10680 11913
subst 11828 11836 11829 11902 11914
subst 11828 11829 11390 11834 11915
refl 11825
law 11917
subst 11827 11820 11390 11916 11918
+ 1 11822
= 11823 11920
refl 11821
law 11922
subst 11921 11301 11242 11340 11923
subst 11824 11825 11808 11919 11924
spec 10948 11300 10954
subst 11807 11821 11808 11925 11926
subst 11807 11808 11392 11819 11927
* 10893 8329
* 10895 377
= 11930 10946
refl 11929
law 11932
subst 11931 8329 11300 11365 11933
* 1 377
= 9469 11935
refl 8330
law 11937
subst 11936 377 10893 10984 11938
subst 11804 11929 11805 11934 11939
subst 11804 11805 11392 11928 11940
refl 8331
law 11942
subst 11803 8330 11392 11941 11943
subst 9471 11793 11394 11801 11944
subst 9471 11394 10166 11792 11945
subst 9471 10166 9478 11387 11946
subst 9471 9478 8332 10137 11947
mp 8333 9468 11948
mp 8328 2716 11949
intro 11950
gen 11951
mp 7104 7105 11952
intro 11953
dne 11954
mp 8296 2716 11955
intro 11956
gen 11957
mp 7104 7105 11958
intro 11959
dne 11960
mp 8262 2716 11961
intro 11962
gen 11963
mp 7104 7105 11964
intro 11965
dne 11966
intro 11967
intro 11968
intro 11969
gen 11970
gen 11971
gen 11972
gen 11973
gen 11974
mp 1724 8237 11975
intro 11976
mp 1211 2716 2716
intro 11978
intro 11979
mp 1213 2716 11980
intro 11981
dne 11982
spec 1106 112 2716
mp 1034 11984 2716
intro 11985
mp 1108 11983 11986
= 7197 112
= 7198 127
* 127 112
* 11990 337
= 11991 234
* 11263 298
= 11993 375
* 11054 327
= 11995 1
= 1 337
= 6131 1122
imp 11998 89
all 11999
imp 12000 89
+ 1127 327
= 17 12002
imp 12003 89
all 12004
imp 12005 89
imp 12006 89
imp 12001 12007
imp 12008 89
imp 12009 89
imp 1118 12010
imp 12011 89
imp 12012 89
imp 252 12013
imp 12014 89
imp 12015 89
all 12016
imp 12017 89
imp 12018 89
all 12019
imp 12020 89
= 7375 3739
imp 12022 89
all 12023
imp 12024 89
+ 3744 253
= 17 12026
imp 12027 89
all 12028
imp 12029 89
imp 12030 89
imp 12025 12031
imp 12032 89
imp 12033 89
imp 3737 12034
imp 12035 89
imp 12036 89
imp 252 12037
imp 12038 89
imp 12039 89
all 12040
imp 12041 89
imp 12042 89
all 12043
imp 12044 89
= 374 3739
imp 12046 89
all 12047
imp 12048 89
+ 3744 112
= 17 12050
imp 12051 89
all 12052
imp 12053 89
imp 12054 89
imp 12049 12055
imp 12056 89
imp 12057 89
imp 3737 12058
imp 12059 89
imp 12060 89
imp 252 12061
imp 12062 89
imp 12063 89
all 12064
imp 12065 89
imp 12066 89
all 12067
imp 12068 89
= 337 1
imp 12069 12070
imp 12045 12071
= 374 6150
imp 12073 89
all 12074
imp 12075 89
+ 6155 112
= 17 12077
imp 12078 89
all 12079
imp 12080 89
imp 12081 89
imp 12076 12082
imp 12083 89
imp 12084 89
imp 6148 12085
imp 12086 89
imp 12087 89
imp 252 12088
imp 12089 89
imp 12090 89
all 12091
imp 12092 89
imp 12093 89
all 12094
imp 12095 89
imp 12096 104
imp 7436 12097
all 12098
spec 1441 253 2716
spec 12099 375 12100
spec 12072 17 12101
mp 12021 12102 2716
mp 1147 12103 2716
refl 375
law 12105
subst 11997 375 17 12104 12106
* 10680 327
= 12108 112
= 1 375
= 3720 1159
imp 12111 89
all 12112
imp 12113 89
+ 1164 298
= 17 12115
imp 12116 89
all 12117
imp 12118 89
imp 12119 89
imp 12114 12120
imp 12121 89
imp 12122 89
imp 1155 12123
imp 12124 89
imp 12125 89
imp 252 12126
imp 12127 89
imp 12128 89
all 12129
imp 12130 89
imp 12131 89
all 12132
imp 12133 89
= 374 1122
imp 12135 89
all 12136
imp 12137 89
+ 1127 112
= 17 12139
imp 12140 89
all 12141
imp 12142 89
imp 12143 89
imp 12138 12144
imp 12145 89
imp 12146 89
imp 1118 12147
imp 12148 89
imp 12149 89
imp 252 12150
imp 12151 89
imp 12152 89
all 12153
imp 12154 89
imp 12155 89
all 12156
imp 12157 89
= 375 1
imp 12158 12159
imp 12021 12160
imp 12069 104
imp 7344 12162
all 12163
spec 1441 327 2716
spec 12164 234 12165
spec 12161 5 12166
mp 12134 12167 2716
mp 1184 12168 2716
refl 234
law 12170
subst 12110 234 5 12169 12171
* 70 327
= 12173 112
= 1 234
= 1097 1513
imp 12176 89
all 12177
imp 12178 89
+ 1518 337
= 17 12180
imp 12181 89
all 12182
imp 12183 89
imp 12184 89
imp 12179 12185
imp 12186 89
imp 12187 89
imp 1510 12188
imp 12189 89
imp 12190 89
imp 252 12191
imp 12192 89
imp 12193 89
all 12194
imp 12195 89
imp 12196 89
all 12197
imp 12198 89
= 3720 1478
imp 12200 89
all 12201
imp 12202 89
+ 1483 298
= 17 12204
imp 12205 89
all 12206
imp 12207 89
imp 12208 89
imp 12203 12209
imp 12210 89
imp 12211 89
imp 1475 12212
imp 12213 89
imp 12214 89
imp 252 12215
imp 12216 89
imp 12217 89
all 12218
imp 12219 89
imp 12220 89
all 12221
imp 12222 89
= 234 1
imp 9372 12224
imp 12223 12225
= 374 1159
imp 12227 89
all 12228
imp 12229 89
+ 1164 112
= 17 12231
imp 12232 89
all 12233
imp 12234 89
imp 12235 89
imp 12230 12236
imp 12237 89
imp 12238 89
imp 1155 12239
imp 12240 89
imp 12241 89
imp 252 12242
imp 12243 89
imp 12244 89
all 12245
imp 12246 89
imp 12247 89
all 12248
imp 12249 89
imp 12250 104
imp 1184 12251
all 12252
spec 1441 337 2716
spec 12253 127 12254
spec 12226 1 12255
mp 12199 12256 2716
imp 734 292
all 12258
all 12259
* 373 5
s 12261
= 336 12262
imp 12263 89
all 12264
imp 12265 89
* 1 12262
+ 12267 127
= 17 12268
imp 12269 89
all 12270
imp 12271 89
imp 12272 89
imp 12266 12273
imp 12274 89
imp 12275 89
imp 12260 12276
imp 12277 89
imp 12278 89
imp 252 12279
imp 12280 89
imp 12281 89
all 12282
imp 12283 89
imp 12284 89
all 12285
imp 12286 89
+ 327 337
= 1109 12288
+ 1 298
= 3073 12290
= 127 298
imp 12291 12292
= 3308 13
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
refl 12288
law 12305
subst 12304 12288 253 2716 12306
subst 12302 253 12288 12307 2716
mp 12289 12300 12308
subst 12287 112 337 12309 2716
mp 7140 12257 12310
refl 127
law 12312
subst 12175 127 1 12311 12313
subst 12174 1 127 12314 2716
subst 12109 5 234 12172 12315
subst 11996 17 375 12107 12316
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
mp 11994 2716 12383
intro 12384
gen 12385
mp 1200 2716 12386
intro 12387
dne 12388
mp 11992 2716 12389
intro 12390
gen 12391
mp 1203 2716 12392
intro 12393
dne 12394
mp 11989 2716 12395
intro 12396
gen 12397
mp 1206 2716 12398
intro 12399
dne 12400
mp 11988 2716 12401
intro 12402
gen 12403
mp 1209 11987 12404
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
mp 1454 11977 12419
intro 12420
= 336 8150
imp 12422 89
all 12423
imp 12424 89
+ 8155 127
= 17 12426
imp 12427 89
all 12428
imp 12429 89
imp 12430 89
imp 12425 12431
imp 12432 89
imp 12433 89
imp 8148 12434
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
imp 8175 104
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
subst 2136 51 1 8136 12458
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
* 4966 5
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
imp 7157 12506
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
imp 7157 12517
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
= 374 4212
imp 12546 89
all 12547
imp 12548 89
+ 4217 112
= 17 12550
imp 12551 89
all 12552
imp 12553 89
imp 12554 89
imp 12549 12555
imp 12556 89
imp 12557 89
imp 4209 12558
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
= 5 8329
imp 12570 89
imp 7102 12571
imp 12572 89
imp 12573 89
all 12574
imp 12575 89
imp 12569 12576
spec 1412 112 2716
spec 12577 5 12578
mp 12545 12579 2716
= 9488 1
mp 12516 2716 2716
intro 12582
intro 12583
mp 12518 2716 12584
intro 12585
dne 12586
subst 5677 17 789 12587 5679
= 9488 8329
imp 7102 2136
imp 326 12590
imp 7578 104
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
mp 7157 2716 2716
intro 12607
intro 12608
mp 12518 2716 12609
intro 12610
dne 12611
mp 7157 12606 12612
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
subst 7196 786 17 12617 12623
mp 5649 2716 12624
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
imp 7157 12648
imp 12649 89
imp 12650 89
all 12651
imp 12652 89
s 9488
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
= 127 8329
imp 12684 89
imp 7102 12685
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
spec 7155 17 2716
s 9513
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
+ 12262 1
* 2237 234
s 12793
= 12792 12794
imp 12795 89
all 12796
imp 12797 89
* 1 12794
+ 12799 12261
= 375 12800
imp 12801 89
all 12802
imp 12803 89
imp 12804 89
imp 12798 12805
imp 12806 89
imp 12791 12807
imp 5479 12808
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
imp 4206 12825
all 12826
spec 12827 5 2716
spec 12809 1 12828
= 5977 338
imp 12830 89
all 12831
imp 12832 89
= 7314 5
imp 12834 89
all 12835
imp 12836 89
= 374 5
imp 12838 89
all 12839
imp 12840 89
imp 12837 12841
imp 5447 12842
imp 108 5658
imp 4796 12844
all 12845
spec 125 6 2716
spec 12846 375 12847
spec 12843 376 12848
mp 1372 12849 2716
spec 102 375 2716
mp 12833 12850 12851
mp 8145 12829 12852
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
mp 7157 2716 12867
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
* 4966 112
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
imp 12923 7196
imp 12911 12924
* 4210 127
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
s 9491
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
imp 8145 12768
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
imp 13128 5653
imp 13116 13129
s 9516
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
imp 4520 1231
imp 1070 1291
imp 13253 89
imp 13254 89
imp 4526 13255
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
imp 4525 13269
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
imp 6855 13313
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
imp 7157 13350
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
imp 4461 13391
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
imp 4526 13433
all 13434
all 13435
all 13436
all 13437
spec 7058 0 7059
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
subst 13452 55 1 11354 13454
subst 13451 52 1 7075 13455
mp 13246 13449 13456
mp 4482 2716 13457
intro 13458
gen 13459
mp 1030 6784 13460
intro 13461
dne 13462
gen 13463
mp 1313 13244 13464
intro 13465
spec 181 375 2716
= 5977 5
imp 13468 89
all 13469
imp 13470 89
= 3720 5
imp 13472 89
all 13473
imp 13474 89
imp 13471 13475
imp 5975 13476
= 6131 17
imp 13478 89
all 13479
imp 13480 89
= 6131 5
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
mp 1108 13492 11986
mp 6978 13467 13493
intro 13494
dne 13495
intro 13496
mp 1103 2716 13497
+ 298 375
= 13499 327
imp 7578 3400
imp 13501 89
imp 13502 89
imp 5038 13503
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
imp 9770 89
imp 7102 13548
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
= 5209 337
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
imp 9762 89
imp 7157 13592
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
imp 8175 89
all 13658
imp 13659 89
spec 13658 58 2716
* 296 112
s 13662
+ 13663 1
= 13664 8150
imp 13665 89
all 13666
imp 13667 89
+ 8155 13662
= 17 13669
imp 13670 89
all 13671
imp 13672 89
imp 13673 89
imp 13668 13674
imp 13675 89
imp 13676 89
imp 8148 13677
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
= 13708 8150
imp 13709 89
all 13710
imp 13711 89
+ 8155 13706
= 17 13713
imp 13714 89
all 13715
imp 13716 89
imp 13717 89
imp 13712 13718
imp 13719 89
imp 13720 89
imp 8148 13721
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
imp 4206 13785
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
= 13827 4212
imp 13828 89
all 13829
imp 13830 89
+ 4217 13825
= 17 13832
imp 13833 89
all 13834
imp 13835 89
imp 13836 89
imp 13831 13837
imp 13838 89
imp 13839 89
imp 4209 13840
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
= 13854 4381
imp 13855 89
all 13856
imp 13857 89
+ 4386 13852
= 17 13859
imp 13860 89
all 13861
imp 13862 89
imp 13863 89
imp 13858 13864
imp 13865 89
imp 13866 89
imp 4378 13867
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
imp 4206 13893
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
= 4361 299
imp 13975 89
all 13976
imp 13977 89
= 4551 1043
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
imp 4375 14012
all 14013
spec 14014 6 2716
spec 14011 58 14015
= 4551 6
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
+ 13989 12261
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
imp 4375 14110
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
* 4194 127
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
subst 6341 5 337 2716 6602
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
= 7 8335
imp 14299 89
all 14300
imp 14301 89
* 1 8335
+ 14303 5
= 127 14304
imp 14305 89
all 14306
imp 14307 89
imp 14308 89
imp 14302 14309
imp 14310 89
= 1097 8335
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
= 3720 8362
imp 14324 89
all 14325
imp 14326 89
* 1 8362
+ 14328 298
= 234 14329
imp 14330 89
all 14331
imp 14332 89
imp 14333 89
imp 14327 14334
imp 14335 89
= 7 8362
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
imp 14348 12070
imp 14336 14349
= 169 8389
imp 14351 89
all 14352
imp 14353 89
* 1 8389
+ 14355 17
= 375 14356
imp 14357 89
all 14358
imp 14359 89
imp 14360 89
imp 14354 14361
imp 14362 89
= 7 8389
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
= 3720 299
imp 14434 89
all 14435
imp 14436 89
= 6131 1043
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
= 4973 5
imp 14834 89
all 14835
imp 14836 89
imp 5671 508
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
= 4973 14785
imp 14891 89
all 14892
imp 14893 89
= 1104 1771
imp 14895 89
all 14896
imp 14897 89
imp 14803 14844
imp 14898 14899
= 5977 17
imp 14901 89
all 14902
imp 14903 89
imp 108 13471
imp 14904 14905
all 14906
spec 125 127 2716
spec 14907 9648 14908
spec 14900 1 14909
= 9648 9648
spec 14892 5 2716
refl 9648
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
imp 6843 14924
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
imp 5671 639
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
= 128 5812
imp 15066 89
all 15067
imp 15068 89
+ 5812 1
= 15070 5
imp 15071 89
all 15072
imp 15073 89
imp 15074 853
imp 15069 15075
= 4973 17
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
= 113 2835
spec 15 17 2716
spec 15090 234 15091
mp 15088 15089 15092
intro 15093
mp 15065 15086 15094
mp 15061 15095 2716
mp 117 15057 15096
= 3438 340
imp 15098 89
all 15099
imp 15100 89
+ 345 375
= 17 15102
imp 15103 89
all 15104
imp 15105 89
imp 15106 89
imp 15101 15107
imp 15108 89
imp 14128 272
imp 331 15110
all 15111
all 15112
imp 15113 89
imp 15109 15114
imp 15115 89
imp 15116 89
all 15117
imp 15118 89
imp 15119 89
all 15120
imp 15121 89
spec 15120 1 2716
imp 947 14959
imp 1372 15124
all 15125
all 15126
imp 15127 89
imp 14945 15128
imp 15129 89
spec 14927 17 2716
mp 14945 2716 2716
= 234 14037
imp 15133 89
all 15134
imp 15135 89
imp 15136 89
imp 14035 15137
imp 15138 89
= 127 14037
imp 15140 89
all 15141
imp 15142 89
imp 15143 89
imp 14035 15144
imp 15145 89
imp 15139 15146
imp 5447 15147
= 234 908
imp 15149 89
all 15150
imp 15151 89
imp 15152 89
imp 906 15153
imp 15154 89
imp 15030 15155
imp 331 15156
all 15157
spec 15158 5 2716
spec 15148 1 15159
mp 1372 15160 2716
* 373 327
s 15162
= 7 15163
imp 15164 89
all 15165
imp 15166 89
* 1 15163
+ 15168 5
= 253 15169
imp 15170 89
all 15171
imp 15172 89
imp 15173 89
imp 15167 15174
imp 15175 89
imp 15176 15139
imp 5447 15177
imp 14128 15030
imp 331 15179
all 15180
spec 15181 5 2716
spec 15178 1 15182
mp 1372 15183 2716
mp 947 15184 2716
mp 14952 15161 15185
intro 15186
intro 15187
gen 15188
gen 15189
mp 15127 15132 15190
intro 15191
mp 15130 15131 15192
intro 15193
mp 14929 15123 15194
intro 15195
intro 15196
mp 14963 2716 2716
intro 15198
intro 15199
mp 14965 2716 15200
intro 15201
dne 15202
mp 14963 15197 15203
intro 15204
intro 15132
intro 15206
mp 14965 2716 15207
intro 15208
dne 15209
mp 14945 15205 15210
intro 15211
mp 14966 15212 2716
mp 15122 2716 15213
intro 15214
gen 15215
mp 14968 15097 15216
intro 15217
dne 15218
mp 14932 2716 15219
intro 15220
gen 15221
mp 14833 14919 15222
intro 15223
dne 15224
intro 15225
mp 14790 2716 2716
intro 15227
intro 15228
mp 14792 2716 15229
intro 15230
dne 15231
mp 14790 15226 15232
intro 15233
mp 14784 2716 2716
intro 15235
intro 15236
mp 14792 2716 15237
intro 15238
dne 15239
mp 14784 15234 15240
intro 15241
mp 14793 2716 2716
intro 15243
intro 15244
mp 14795 2716 15245
intro 15246
dne 15247
mp 14793 15242 15248
intro 15249
mp 469 2716 2716
intro 15251
intro 15252
mp 14795 2716 15253
intro 15254
dne 15255
mp 469 15250 15256
intro 15257
mp 14796 15258 2716
mp 14827 2716 15259
intro 15260
gen 15261
mp 14798 14814 15262
intro 15263
dne 15264
gen 15265
gen 15266
gen 15267
gen 15268
mp 932 14781 15269
intro 15270
= 169 127
imp 15272 89
all 15273
imp 15274 89
imp 915 14959
imp 15275 15276
all 15277
all 15278
imp 15279 89
all 15280
imp 15281 89
imp 504 15282
all 15283
spec 15283 5 2716
spec 92 5 2716
mp 6793 15285 15286
intro 15287
= 169 335
imp 15289 89
all 15290
imp 15291 89
imp 15292 15276
all 15293
all 15294
imp 15295 89
all 15296
imp 15297 89
imp 646 15298
imp 15283 15299
all 15300
imp 440 869
all 15302
all 15303
imp 15304 89
all 15305
imp 15306 89
imp 4460 15307
ind 15283
= 0 265
imp 15310 89
all 15311
imp 15312 89
imp 15313 89
imp 263 15314
imp 15315 89
imp 13772 15316
imp 440 15317
all 15318
all 15319
spec 15305 0 2716
spec 181 5 2716
imp 97 12841
imp 4520 15323
spec 12846 0 12847
spec 15324 5 15325
mp 440 15326 2716
spec 97 5 2716
mp 4460 15327 15328
mp 6788 15322 15329
intro 15330
dne 15331
intro 15332
intro 15333
gen 15334
gen 15335
mp 15320 15321 15336
intro 15337
intro 15338
mp 15308 15309 15339
mp 504 2716 2716
= 169 296
imp 15342 89
all 15343
imp 15344 89
imp 947 756
imp 15345 15346
all 15347
all 15348
imp 15349 89
all 15350
imp 15351 89
imp 14044 89
all 15353
imp 915 89
all 15355
imp 15356 89
= 327 265
imp 15358 89
all 15359
imp 15360 89
imp 15361 89
imp 263 15362
imp 15363 89
imp 15364 89
all 15365
imp 15366 89
all 15367
spec 559 234 2716
spec 15368 127 15369
spec 15357 5 15370
imp 14105 15037
imp 991 15372
all 15373
all 15374
imp 15375 89
all 15376
imp 15377 89
* 335 234
s 15379
= 169 15380
imp 15381 89
all 15382
imp 15383 89
* 1 15380
+ 15385 17
= 5 15386
imp 15387 89
all 15388
imp 15389 89
imp 15390 89
imp 15384 15391
imp 15392 89
imp 15155 15037
imp 900 15394
all 15395
all 15396
imp 15397 89
imp 15393 15398
imp 15399 89
imp 15400 89
all 15401
= 59 375
imp 15403 89
all 15404
imp 15405 89
imp 5671 15406
imp 469 15407
all 15408
* 296 375
s 15410
= 169 15411
imp 15412 89
all 15413
imp 15414 89
* 1 15411
+ 15416 17
= 5 15417
imp 15418 89
all 15419
imp 15420 89
imp 15421 89
imp 15415 15422
imp 15423 89
= 375 940
imp 15425 89
all 15426
imp 15427 89
imp 15428 89
imp 938 15429
imp 15430 89
= 112 940
imp 15432 89
all 15433
imp 15434 89
imp 15435 89
imp 938 15436
imp 15437 89
imp 15431 15438
imp 1372 15439
all 15440
all 15441
imp 15442 89
imp 15424 15443
imp 15444 89
imp 15445 89
all 15446
imp 15447 89
imp 5671 15448
imp 15409 15449
imp 2743 15450
= 59 337
imp 15452 89
all 15453
imp 15454 89
imp 504 15455
imp 469 15456
all 15457
= 5 14616
imp 15459 89
all 15460
imp 15461 89
imp 15462 89
imp 14615 15463
imp 15464 89
= 337 14098
imp 15466 89
all 15467
imp 15468 89
imp 15469 89
imp 14096 15470
imp 15471 89
= 112 14098
imp 15473 89
all 15474
imp 15475 89
imp 15476 89
imp 14096 15477
imp 15478 89
imp 15472 15479
imp 734 15480
all 15481
all 15482
imp 15483 89
imp 15465 15484
imp 15485 89
imp 15486 89
all 15487
imp 15488 89
imp 14975 15489
imp 15458 15490
imp 3447 15491
all 15492
= 298 742
imp 15494 89
all 15495
imp 15496 89
imp 15497 89
imp 740 15498
imp 15499 89
imp 15500 756
imp 734 15501
all 15502
all 15503
imp 15504 89
imp 730 15505
imp 15506 89
imp 15507 89
all 15508
imp 15509 89
imp 504 15510
imp 723 15511
imp 716 15512
all 15513
all 15514
spec 772 5 2716
spec 15515 112 15516
spec 15493 17 15517
spec 15451 1 15518
mp 583 15519 2716
= 8 337
imp 15521 89
all 15522
imp 15523 89
imp 15524 15406
imp 469 15525
spec 15526 1 2716
mp 469 15527 2716
imp 14837 108
imp 4834 15529
spec 125 1 2716
spec 124 112 15531
spec 15530 234 15532
mp 587 15533 2716
mp 5145 15534 2716
mp 14975 15528 15535
intro 15536
intro 15537
gen 15538
mp 594 15520 15539
= 5977 127
imp 15541 89
all 15542
imp 15543 89
imp 12837 108
imp 14245 15545
spec 124 375 15531
spec 15546 112 15547
* 335 337
s 15549
= 7 15550
imp 15551 89
all 15552
imp 15553 89
* 1 15550
+ 15555 5
= 298 15556
imp 15557 89
all 15558
imp 15559 89
imp 15560 89
imp 15554 15561
imp 15562 89
= 8 298
imp 15564 89
all 15565
imp 15566 89
imp 15563 15567
= 8 327
imp 15569 89
all 15570
imp 15571 89
imp 947 15572
all 15573
= 8 253
imp 15575 89
all 15576
imp 15577 89
imp 14604 15578
all 15579
all 15580
spec 777 375 2716
spec 15581 234 15582
spec 15574 17 15583
spec 15568 1 15584
mp 14044 15585 2716
mp 15524 15548 15586
mp 15544 15587 2716
mp 587 15540 15588
imp 14128 15438
imp 8145 15590
all 15591
all 15592
imp 15593 89
all 15594
imp 15595 89
spec 15594 1 2716
= 5 234
imp 15598 89
= 374 337
imp 15600 89
all 15601
imp 15602 89
= 375 14717
imp 15604 89
all 15605
imp 15606 89
imp 15607 89
imp 14716 15608
imp 15609 89
= 127 14717
imp 15611 89
all 15612
imp 15613 89
imp 15614 89
imp 14716 15615
imp 15616 89
imp 15610 15617
imp 15603 15618
= 234 14098
imp 15620 89
all 15621
imp 15622 89
imp 15623 89
imp 14096 15624
imp 15625 89
imp 15472 15626
imp 369 15627
all 15628
spec 15629 5 2716
spec 15619 1 15630
mp 900 15631 2716
* 373 253
s 15633
= 7 15634
imp 15635 89
all 15636
imp 15637 89
* 1 15634
+ 15639 5
= 1035 15640
imp 15641 89
all 15642
imp 15643 89
imp 15644 89
imp 15638 15645
imp 15646 89
imp 15647 15610
imp 15603 15648
imp 14152 15472
imp 369 15650
all 15651
spec 15652 5 2716
spec 15649 1 15653
mp 900 15654 2716
mp 14105 15655 2716
mp 15155 15632 15656
intro 15657
spec 14248 234 14249
spec 14255 234 14256
mp 991 15660 2716
mp 4939 15659 15661
mp 15599 15662 2716
mp 900 15658 15663
mp 15037 2716 15664
intro 15665
* 6 298
s 15667
= 169 15668
imp 15669 89
all 15670
imp 15671 89
* 1 15668
+ 15673 17
= 127 15674
imp 15675 89
all 15676
imp 15677 89
imp 15678 89
imp 15672 15679
imp 15680 89
subst 6341 5 234 2716 6602
* 376 327
s 15683
= 7 15684
imp 15685 89
all 15686
imp 15687 89
* 1 15684
+ 15689 5
= 253 15690
imp 15691 89
all 15692
imp 15693 89
imp 15694 89
imp 15688 15695
imp 15696 89
* 338 298
s 15698
= 7 15699
imp 15700 89
all 15701
imp 15702 89
* 1 15699
+ 15704 5
= 127 15705
imp 15706 89
all 15707
imp 15708 89
imp 15709 89
imp 15703 15710
imp 15711 89
= 336 15684
imp 15713 89
all 15714
imp 15715 89
+ 15689 127
= 253 15717
imp 15718 89
all 15719
imp 15720 89
imp 15721 89
imp 15716 15722
imp 15723 89
* 338 253
s 15725
= 297 15726
imp 15727 89
all 15728
imp 15729 89
* 1 15726
+ 15731 234
= 1035 15732
imp 15733 89
all 15734
imp 15735 89
imp 15736 89
imp 15730 15737
imp 15738 89
= 7 15726
imp 15740 89
all 15741
imp 15742 89
+ 15731 5
= 1035 15744
imp 15745 89
all 15746
imp 15747 89
imp 15748 89
imp 15743 15749
imp 15750 89
imp 15751 7196
imp 15739 15752
* 299 1035
s 15754
= 169 15755
imp 15756 89
all 15757
imp 15758 89
* 1 15755
+ 15760 17
= 1156 15761
imp 15762 89
all 15763
imp 15764 89
imp 15765 89
imp 15759 15766
imp 15767 89
= 7 15755
imp 15769 89
all 15770
imp 15771 89
+ 15760 5
= 1156 15773
imp 15774 89
all 15775
imp 15776 89
imp 15777 89
imp 15772 15778
imp 15779 89
imp 15780 104
imp 15768 15781
all 15782
* 373 1156
s 15784
= 169 15785
imp 15786 89
all 15787
imp 15788 89
* 1 15785
+ 15790 17
= 1119 15791
imp 15792 89
all 15793
imp 15794 89
imp 15795 89
imp 15789 15796
imp 15797 89
= 7 15785
imp 15799 89
all 15800
imp 15801 89
+ 15790 5
= 1119 15803
imp 15804 89
all 15805
imp 15806 89
imp 15807 89
imp 15802 15808
imp 15809 89
imp 15810 104
imp 15798 15811
all 15812
all 15813
= 1148 685
imp 15815 89
all 15816
imp 15817 89
imp 15818 89
imp 683 15819
imp 15820 89
= 1148 835
imp 15822 89
all 15823
imp 15824 89
imp 15825 89
imp 834 15826
imp 15827 89
imp 15828 104
imp 15821 15829
all 15830
all 15831
all 15832
spec 848 327 2716
spec 15833 298 15834
spec 15814 234 15835
spec 15783 112 15836
spec 15753 1 15837
mp 15724 15838 2716
mp 15697 15839 2716
subst 15712 112 1 15840 2716
intro 15841
* 6 253
s 15843
= 169 15844
imp 15845 89
all 15846
imp 15847 89
* 1 15844
+ 15849 17
= 1035 15850
imp 15851 89
all 15852
imp 15853 89
imp 15854 89
imp 15848 15855
imp 15856 89
subst 12110 234 5 15682 12171
subst 15857 5 234 15858 2716
mp 15697 15842 15859
subst 15681 234 5 15682 15860
mp 15037 2716 15861
intro 15862
mp 15599 15666 15863
intro 15864
dne 15865
intro 15866
intro 15867
gen 15868
gen 15869
mp 15375 15597 15870
intro 15871
intro 15872
mp 15397 2716 2716
intro 15874
intro 15875
mp 15399 2716 15876
intro 15877
dne 15878
mp 15397 15873 15879
intro 15880
mp 15393 2716 2716
intro 15882
intro 15883
mp 15399 2716 15884
intro 15885
dne 15886
mp 15393 15881 15887
intro 15888
mp 15400 15889 2716
mp 15596 2716 15890
intro 15891
gen 15892
mp 15402 15589 15893
intro 15894
dne 15895
mp 15378 2716 15896
intro 15897
gen 15898
mp 15354 15371 15899
intro 15900
dne 15901
mp 15352 2716 15902
intro 15903
gen 15904
mp 15281 15341 15905
intro 15906
dne 15907
intro 15908
= 25 168
imp 15910 89
all 15911
imp 15912 89
imp 186 108
imp 15913 15914
spec 124 193 15531
spec 15915 17 15916
spec 102 1 2716
mp 102 15917 15918
mp 646 15919 2716
mp 504 15909 15920
intro 15921
intro 15922
gen 15923
mp 15301 15340 15924
mp 15284 15288 15925
intro 15926
intro 15927
intro 15928
gen 15929
gen 15930
gen 15931
gen 15932
mp 882 15271 15933
intro 15934
+ 693 5
= 15936 234
imp 15937 89
all 15938
imp 15939 89
imp 15940 89
imp 834 15941
imp 15942 89
+ 693 17
= 15944 234
imp 15945 89
all 15946
imp 15947 89
imp 15948 89
imp 683 15949
imp 15950 89
= 374 15380
imp 15952 89
all 15953
imp 15954 89
* 15380 1
+ 15956 112
= 15957 375
imp 15958 89
all 15959
imp 15960 89
imp 15961 89
imp 15955 15962
imp 15963 89
= 7 15380
imp 15965 89
all 15966
imp 15967 89
+ 15956 5
= 15969 375
imp 15970 89
all 15971
imp 15972 89
imp 15973 89
imp 15968 15974
imp 15975 89
imp 15976 2136
imp 15964 15977
* 15411 1
+ 15979 17
= 15980 337
imp 15981 89
all 15982
imp 15983 89
imp 15984 89
imp 15415 15985
imp 15986 89
= 7 15411
imp 15988 89
all 15989
imp 15990 89
+ 15979 5
= 15992 337
imp 15993 89
all 15994
imp 15995 89
imp 15996 89
imp 15991 15997
imp 15998 89
imp 15999 104
imp 15987 16000
all 16001
= 805 298
imp 16003 89
all 16004
imp 16005 89
imp 16006 89
imp 804 16007
imp 16008 89
= 528 298
imp 16010 89
all 16011
imp 16012 89
imp 16013 89
imp 526 16014
imp 16015 89
imp 16016 104
imp 16009 16017
all 16018
all 16019
spec 824 127 2716
spec 16020 258 16021
spec 16002 5 16022
spec 15978 1 16023
+ 15385 5
= 375 16025
imp 16026 89
all 16027
imp 16028 89
imp 16029 89
imp 15968 16030
imp 16031 89
imp 16032 15976
* 736 1
+ 16034 5
= 16035 337
imp 16036 89
all 16037
imp 16038 89
imp 16039 89
imp 740 16040
imp 16041 89
imp 749 16042
all 16043
= 298 265
imp 16045 89
all 16046
imp 16047 89
imp 16048 89
imp 263 16049
imp 16050 89
= 542 298
imp 16052 89
all 16053
imp 16054 89
imp 16055 89
imp 263 16056
imp 16057 89
imp 16051 16058
all 16059
all 16060
spec 829 127 2716
spec 16061 112 16062
spec 16044 17 16063
spec 16033 5 16064
mp 692 16065 2716
mp 15951 16024 16066
spec 16033 1 16064
mp 842 16068 2716
mp 15943 16067 16069
intro 16070
intro 16071
gen 16072
gen 16073
gen 16074
gen 16075
gen 16076
mp 849 15935 16077
intro 16078
mp 263 2716 2716
intro 16080
intro 16081
mp 271 2716 16082
intro 16083
dne 16084
mp 263 2716 16085
mp 269 2716 2716
intro 16087
intro 16088
mp 271 2716 16089
intro 16090
dne 16091
spec 15946 1 2716
* 651 5
+ 16094 17
= 16095 1
subst 12175 127 265 2716 12313
= 16095 42
= 693 684
spec 66 259 2716
spec 16099 1 16100
refl 542
law 16102
subst 16098 541 264 16101 16103
subst 16096 265 127 16097 16104
mp 543 16093 16105
intro 16106
mp 15948 2716 16107
intro 16108
gen 16109
mp 268 16092 16110
intro 16111
dne 16112
mp 546 16086 16113
intro 16114
intro 16115
gen 16116
gen 16117
gen 16118
gen 16119
mp 830 16079 16120
intro 16121
imp 791 89
all 16123
+ 786 17
= 787 16125
= 3073 2835
imp 16127 7106
spec 12297 17 12298
spec 16128 786 16129
+ 9488 127
= 16131 1
+ 8329 112
+ 9488 112
= 16133 16134
imp 504 2136
imp 121 16136
spec 214 5 2716
spec 16137 1 16138
= 374 296
imp 16140 89
all 16141
imp 16142 89
+ 1376 112
= 16144 375
+ 8329 127
= 16146 375
imp 16147 204
imp 16145 16148
imp 5207 16149
+ 377 127
= 16151 337
+ 9882 234
= 16153 337
imp 16154 204
imp 16152 16155
imp 5344 16156
all 16157
= 3438 299
imp 16159 89
all 16160
imp 16161 89
+ 339 234
= 16163 298
+ 9731 17
= 16165 298
imp 16166 204
imp 16164 16167
imp 16162 16168
all 16169
all 16170
+ 300 112
= 16172 327
* 299 1
+ 16174 17
= 16175 327
imp 16176 204
imp 16173 16177
imp 6237 16178
all 16179
all 16180
all 16181
= 787 253
= 790 253
imp 16184 204
imp 16183 16185
imp 785 16186
all 16187
all 16188
all 16189
all 16190
spec 799 234 2716
spec 16191 127 16192
spec 16182 17 16193
spec 16171 112 16194
spec 16158 1 16195
spec 16150 5 16196
mp 16143 16197 2716
mp 791 16198 2716
mp 788 16199 2716
mp 108 16139 16200
= 16131 375
= 16133 375
imp 16203 504
imp 16202 16204
imp 5810 16205
+ 377 234
= 16207 337
+ 9882 127
= 16209 337
imp 16210 204
imp 16208 16211
imp 5940 16212
all 16213
+ 339 375
= 16215 298
imp 16216 16167
imp 6099 16217
all 16218
all 16219
spec 16182 112 16193
spec 16220 17 16221
spec 16214 5 16222
spec 16206 1 16223
mp 785 16224 2716
mp 788 16225 2716
mp 791 16226 2716
mp 204 16201 16227
subst 6341 5 1 16228 6602
subst 2426 1 5 16229 4744
refl 16125
law 16231
subst 16135 5 1 16230 16232
= 1 16144
refl 790
law 16235
subst 16234 790 234 2716 16236
subst 12159 790 16125 16233 16237
subst 16132 234 16125 16238 2716
mp 16126 16130 16239
mp 5649 2716 16240
intro 16241
gen 16242
mp 16124 2716 16243
intro 16244
dne 16245
mp 37 2716 16246
intro 16247
gen 16248
mp 808 2716 16249
intro 16250
dne 16251
intro 16252
mp 816 2716 2716
intro 16254
intro 16255
mp 818 2716 16256
intro 16257
dne 16258
mp 816 16253 16259
intro 16260
mp 526 2716 2716
intro 16262
intro 16263
mp 818 2716 16264
intro 16265
dne 16266
mp 526 16261 16267
intro 16268
mp 819 16269 2716
intro 16270
mp 809 2716 2716
intro 16272
intro 16273
mp 811 2716 16274
intro 16275
dne 16276
mp 809 16271 16277
intro 16278
mp 804 2716 2716
intro 16280
intro 16281
mp 811 2716 16282
intro 16283
dne 16284
mp 804 16279 16285
intro 16286
mp 812 16287 2716
intro 16288
intro 16289
gen 16290
gen 16291
gen 16292
gen 16293
mp 825 16122 16294
intro 16295
s 16131
+ 16297 1
= 16298 16131
imp 16299 89
all 16300
imp 16301 89
spec 181 787 2716
+ 16144 1
= 16304 16131
imp 16305 89
all 16306
imp 16307 89
= 16298 16144
imp 16309 89
all 16310
imp 16311 89
+ 9491 234
s 16313
+ 16314 1
+ 9487 127
= 16315 16316
imp 16317 89
all 16318
imp 16319 89
+ 16316 1
= 16321 5
imp 16322 89
all 16323
imp 16324 89
= 16315 5
imp 16326 89
all 16327
imp 16328 89
imp 16325 16329
imp 16320 16330
* 338 127
+ 16332 375
s 16333
+ 16334 1
= 16335 17
imp 16336 89
all 16337
imp 16338 89
= 16335 5
imp 16340 89
all 16341
imp 16342 89
imp 108 16343
imp 16339 16344
all 16345
s 787
spec 125 16347 2716
spec 16346 790 16348
spec 16331 787 16349
+ 9488 296
+ 16351 1
= 16352 16144
imp 16353 89
all 16354
imp 16355 89
= 16298 16351
imp 16357 89
all 16358
imp 16359 89
+ 9491 376
= 16315 16361
imp 16362 89
all 16363
imp 16364 89
+ 16361 1
= 16366 5
imp 16367 89
all 16368
imp 16369 89
imp 16370 16329
imp 16365 16371
+ 786 335
spec 16346 16373 16348
spec 16372 790 16374
+ 9488 335
+ 16376 1
= 16377 16351
imp 16378 89
all 16379
imp 16380 89
= 16298 16376
imp 16382 89
all 16383
imp 16384 89
+ 9491 296
= 16315 16386
imp 16387 89
all 16388
imp 16389 89
+ 16386 1
= 16391 5
imp 16392 89
all 16393
imp 16394 89
imp 16395 16329
imp 16390 16396
+ 786 373
spec 16346 16398 16348
spec 16397 16373 16399
= 16347 16398
= 16297 1
imp 16402 16329
spec 110 16347 2716
spec 16403 16398 16404
= 1 16376
addS 786 112
law 16407
refl 16398
law 16409
subst 16406 16398 16347 16408 16410
mp 16401 16405 16411
mp 16385 16400 16412
+ 9488 1
= 16414 9488
imp 16415 89
all 16416
imp 16417 89
+ 9491 1
= 16419 9491
imp 16420 89
all 16421
imp 16422 89
+ 9491 5
= 16391 16424
imp 16425 89
all 16426
imp 16427 89
imp 5666 16428
imp 16423 16429
+ 16332 1
= 16431 16332
imp 16432 89
all 16433
imp 16434 89
+ 16332 17
+ 16436 1
+ 16332 5
= 16437 16438
imp 16439 89
all 16440
imp 16441 89
imp 108 16442
imp 16435 16443
all 16444
+ 14419 1
= 16446 112
imp 16447 89
all 16448
imp 16449 89
+ 14419 17
+ 16451 1
= 16452 135
imp 16453 89
all 16454
imp 16455 89
imp 108 16456
imp 16450 16457
all 16458
all 16459
spec 144 786 2716
spec 16460 786 16461
spec 16445 373 16462
spec 16430 335 16463
spec 92 786 2716
mp 16418 16464 16465
mp 785 16466 2716
mp 16381 16413 16467
mp 16360 16375 16468
+ 1376 1
= 16470 16144
imp 16471 89
all 16472
imp 16473 89
= 16352 1376
imp 16475 89
all 16476
imp 16477 89
= 16366 9487
imp 16479 89
all 16480
imp 16481 89
+ 9487 1
= 16483 5
imp 16484 89
all 16485
imp 16486 89
imp 16487 16370
imp 16482 16488
+ 16332 338
+ 16490 1
= 16491 17
imp 16492 89
all 16493
imp 16494 89
= 16491 5
imp 16496 89
all 16497
imp 16498 89
imp 108 16499
imp 16495 16500
all 16501
spec 125 16373 2716
spec 16502 789 16503
spec 16489 790 16504
* 296 168
+ 16506 1
= 16507 1376
imp 16508 89
all 16509
imp 16510 89
= 16352 16506
imp 16512 89
all 16513
imp 16514 89
* 376 373
= 16366 16516
imp 16517 89
all 16518
imp 16519 89
+ 16516 1
= 16521 5
imp 16522 89
all 16523
imp 16524 89
imp 16525 16370
imp 16520 16526
* 335 6
spec 16502 16528 16503
spec 16527 789 16529
= 16373 16528
= 16351 1
imp 16532 16370
spec 110 16373 2716
spec 16533 16528 16534
= 1 16506
mulS 335 5
law 16537
refl 16528
law 16539
subst 16536 16528 16373 16538 16540
mp 16531 16535 16541
mp 16515 16530 16542
= 16521 377
imp 16544 89
all 16545
imp 16546 89
imp 12841 16547
imp 13004 16548
= 1097 338
imp 16550 89
all 16551
imp 16552 89
+ 8332 1
= 16554 339
imp 16555 89
all 16556
imp 16557 89
imp 108 16558
imp 16553 16559
all 16560
* 299 17
+ 16562 1
= 16563 148
imp 16564 89
all 16565
imp 16566 89
imp 108 16567
imp 5411 16568
all 16569
all 16570
spec 157 335 2716
spec 16571 335 16572
spec 16561 6 16573
spec 16549 1 16574
mp 13000 16575 13038
mp 186 16576 2716
mp 16511 16543 16577
mp 16478 16505 16578
= 790 790
spec 16472 17 2716
mp 16580 16581 16236
intro 16582
mp 16474 16579 16583
mp 16356 16469 16584
mp 16312 16350 16585
= 790 787
= 16144 1
imp 16588 16325
spec 110 790 2716
spec 16589 787 16590
= 1 16131
refl 787
law 16593
subst 16592 787 234 2716 16594
subst 16588 234 787 16595 2716
mp 16587 16591 16596
mp 16308 16586 16597
mp 16302 16303 16598
intro 16599
mp 186 16600 13236
intro 16601
dne 16602
intro 16603
intro 16604
intro 16605
gen 16606
gen 16607
gen 16608
gen 16609
gen 16610
gen 16611
mp 800 16296 16612
intro 16613
imp 2426 89
spec 210 1 2716
spec 209 5 16616
imp 512 504
spec 206 5 2716
spec 16618 1 16619
mp 200 16620 2716
mp 204 16617 16621
imp 2136 121
spec 110 5 2716
spec 16623 1 16624
subst 2426 1 5 2716 4744
mp 104 16625 16626
mp 108 2716 16627
intro 16628
mp 16615 16622 16629
intro 16630
gen 16631
gen 16632
mp 781 16614 16633
intro 16634
+ 5 264
= 16636 127
spec 4832 264 2716
* 5 651
+ 17 16639
= 16640 1
= 25 42
spec 15 5 2716
spec 16642 264 16643
subst 16641 265 127 16097 16644
mp 16637 16638 16645
intro 16646
mp 4834 2716 16647
intro 16648
gen 16649
mp 268 16092 16650
intro 16651
dne 16652
intro 16653
gen 16654
gen 16655
gen 16656
gen 16657
mp 778 16635 16658
intro 16659
* 6 234
s 16661
* 16662 1
* 15380 17
s 16664
= 16663 16665
imp 16666 89
all 16667
imp 16668 89
imp 6573 16669
all 16670
imp 16671 89
all 16672
imp 204 591
imp 469 16674
all 16675
* 6 375
s 16677
* 16678 1
* 14031 17
s 16680
= 16679 16681
imp 16682 89
all 16683
imp 16684 89
imp 646 16685
all 16686
imp 16687 89
all 16688
imp 16689 89
imp 16676 16690
imp 583 16691
spec 665 17 2716
spec 16692 5 16693
mp 716 16694 2716
mp 723 16695 2716
+ 15385 112
= 5 16697
imp 16698 89
all 16699
imp 16700 89
imp 16701 89
imp 15955 16702
imp 16703 89
imp 915 15037
imp 900 16705
all 16706
all 16707
imp 16708 89
imp 16704 16709
imp 16710 89
imp 16711 89
all 16712
imp 16713 89
s 16094
* 650 234
+ 16716 17
* 16715 16717
+ 234 16718
= 16719 685
imp 16720 89
all 16721
imp 16722 89
imp 16723 89
imp 683 16724
imp 16725 89
* 15411 112
s 16727
* 15410 337
+ 16729 127
* 16728 16730
+ 337 16731
= 16732 742
imp 16733 89
all 16734
imp 16735 89
imp 16736 89
imp 740 16737
imp 16738 89
imp 749 16739
imp 734 16740
all 16741
all 16742
imp 16743 89
imp 16726 16744
imp 16745 89
s 541
* 258 127
+ 16748 5
* 16747 16749
+ 127 16750
spec 16712 16751 2716
= 25 650
imp 16753 89
all 16754
imp 16755 89
imp 121 14254
spec 175 5 2716
spec 16757 258 16758
= 128 650
imp 16760 89
all 16761
imp 16762 89
imp 14837 121
imp 4133 16764
= 128 17
imp 16766 89
all 16767
imp 16768 89
imp 108 853
imp 16769 16770
all 16771
spec 125 5 2716
spec 16772 112 16773
spec 16765 258 16774
mp 4801 16775 2716
+ 13935 1
= 16777 650
imp 16778 89
all 16779
imp 16780 89
= 128 13935
imp 16782 89
all 16783
imp 16784 89
* 51 234
= 4973 16786
imp 16787 89
all 16788
imp 16789 89
+ 16786 1
= 16791 5
imp 16792 89
all 16793
imp 16794 89
imp 16795 14837
imp 16790 16796
= 1104 17
imp 16798 89
all 16799
imp 16800 89
imp 108 14844
imp 16801 16802
all 16803
spec 125 112 2716
spec 16804 9516 16805
spec 16797 258 16806
= 112 9516
imp 7196 14837
spec 110 112 2716
spec 16809 9516 16810
= 1 13935
spec 56 112 2716
refl 9516
law 16814
subst 16812 9516 112 16813 16815
mp 16808 16811 16816
mp 16785 16807 16817
= 16791 786
imp 16819 89
all 16820
imp 16821 89
imp 14837 16822
imp 8191 16823
= 456 296
imp 16825 89
all 16826
imp 16827 89
+ 9513 1
= 16829 1376
imp 16830 89
all 16831
imp 16832 89
imp 108 16833
imp 16828 16834
all 16835
= 16829 148
imp 16837 89
all 16838
imp 16839 89
imp 108 16840
imp 716 16841
all 16842
all 16843
spec 157 51 2716
spec 16844 168 16845
spec 16836 112 16846
spec 16824 112 16847
mp 4560 16848 8200
spec 92 112 2716
mp 6406 16849 16850
mp 16781 16818 16851
mp 16763 16776 16852
mp 16756 16759 16853
mp 683 2716 16854
* 1 16749
+ 16856 127
* 16857 259
+ 16858 5
= 16751 16859
spec 16721 16857 2716
s 693
* 16862 16717
+ 234 16863
* 1 16717
+ 16865 234
* 16866 651
+ 16867 17
= 16864 16868
s 15956
* 15379 375
+ 16871 5
* 16870 16872
+ 375 16873
* 1 16872
+ 16875 375
* 16876 15380
+ 16877 5
= 16874 16878
all 16879
s 15979
* 15410 17
+ 16882 5
* 16881 16883
+ 17 16884
* 1 16883
+ 16886 17
* 16887 15411
+ 16888 5
= 16885 16889
all 16890
all 16891
spec 678 258 2716
spec 16892 127 16893
spec 16880 5 16894
spec 16869 1 16895
mp 16860 16861 16896
intro 16897
mp 16723 16855 16898
intro 16899
mp 16726 2716 16900
= 16034 16731
imp 16902 89
all 16903
imp 16904 89
* 14579 1
= 16906 5
imp 16907 89
all 16908
imp 16909 89
+ 298 5
= 16911 14616
imp 16912 89
all 16913
imp 16914 89
imp 16915 89
imp 14615 16916
imp 16917 89
imp 16910 16918
imp 14623 16919
+ 16871 112
* 16665 16921
= 169 14625
imp 16923 89
all 16924
imp 16925 89
+ 14630 17
= 327 16927
imp 16928 89
all 16929
imp 16930 89
imp 16931 89
imp 16926 16932
imp 16933 89
* 14625 1
= 16935 5
imp 16936 89
all 16937
imp 16938 89
+ 327 5
= 16940 16927
imp 16941 89
all 16942
imp 16943 89
imp 16944 89
imp 16926 16945
imp 16946 89
imp 16939 16947
imp 16934 16948
all 16949
= 169 15163
imp 16951 89
all 16952
imp 16953 89
+ 15168 17
= 253 16955
imp 16956 89
all 16957
imp 16958 89
imp 16959 89
imp 16954 16960
imp 16961 89
* 15163 1
= 16963 5
imp 16964 89
all 16965
imp 16966 89
+ 253 5
= 16968 16955
imp 16969 89
all 16970
imp 16971 89
imp 16972 89
imp 16954 16973
imp 16974 89
imp 16967 16975
imp 16962 16976
all 16977
all 16978
= 1035 685
imp 16980 89
all 16981
imp 16982 89
imp 16983 89
imp 683 16984
imp 16985 89
+ 1035 5
= 16987 685
imp 16988 89
all 16989
imp 16990 89
imp 16991 89
imp 683 16992
imp 16993 89
imp 697 16994
imp 16986 16995
all 16996
all 16997
all 16998
spec 711 375 2716
spec 16999 234 17000
spec 16979 5 17001
spec 16950 1 17002
spec 16920 16922 17003
mp 749 17004 2716
= 16034 16728
imp 17006 89
all 17007
imp 17008 89
* 376 337
s 17010
* 17011 127
s 17012
= 16906 17013
imp 17014 89
all 17015
imp 17016 89
* 17013 5
= 16906 17018
imp 17019 89
all 17020
imp 17021 89
imp 17017 17022
= 16935 17
imp 17024 89
all 17025
imp 17026 89
= 16935 69
imp 17028 89
all 17029
imp 17030 89
imp 17027 17031
all 17032
spec 489 16662 2716
spec 17033 16665 17034
spec 17023 16921 17035
* 6 337
s 17037
* 17038 1
= 17039 17013
imp 17040 89
all 17041
imp 17042 89
imp 2852 17043
spec 17044 5 2716
mp 734 17045 2716
mp 17009 17036 17046
mp 16905 17005 17047
intro 17048
intro 17049
gen 17050
gen 17051
mp 16743 16901 17052
intro 17053
mp 16746 16752 17054
intro 17055
mp 16714 2716 17056
intro 17057
gen 17058
mp 16673 16696 17059
intro 17060
dne 17061
intro 17062
intro 17063
intro 17064
gen 17065
gen 17066
gen 17067
gen 17068
mp 773 16660 17069
intro 17070
mp 683 2716 2716
intro 17072
intro 17073
mp 691 2716 17074
intro 17075
dne 17076
mp 683 2716 17077
mp 689 2716 2716
intro 17079
intro 17080
mp 691 2716 17081
intro 17082
dne 17083
+ 375 17
= 17085 16697
imp 17086 89
all 17087
imp 17088 89
= 15956 17
imp 17090 89
all 17091
+ 15416 127
= 1467 17093
imp 17094 89
all 17095
imp 17096 89
* 8 15380
+ 17098 112
= 17085 17099
spec 17095 8 2716
* 18 15411
+ 17102 127
= 2835 17103
* 5 15380
+ 17105 112
subst 11997 375 17106 2716 12106
* 17 15411
+ 17108 127
+ 17109 1
= 17110 17103
* 15411 5
= 1 17112
refl 15956
law 17114
subst 17113 15956 17 2716 17115
subst 5677 17 15956 17116 5679
+ 17109 17112
= 17118 1
* 1 10151
+ 7222 112
+ 10152 17121
+ 5 17122
+ 10680 17123
+ 17120 17124
+ 1 17125
= 1 17103
= 17103 1
+ 10152 7222
+ 5 17129
+ 10680 17130
+ 17120 17131
+ 1 17132
+ 17133 112
+ 10172 7224
+ 17 17135
+ 8020 17136
+ 11388 17137
+ 5 17138
+ 17139 127
= 17140 1
+ 17132 112
+ 1 17142
+ 17138 127
+ 5 17144
= 17145 8
= 17144 1
+ 17131 112
+ 17120 17148
+ 17137 127
+ 11388 17150
+ 11388 1
= 17151 17152
= 17150 1
+ 17130 112
+ 10680 17155
+ 17136 127
+ 8020 17157
+ 8020 1
= 17158 17159
= 17157 1
+ 17129 112
+ 5 17162
+ 17135 127
+ 17 17164
= 17165 25
+ 17135 1
+ 7224 1
+ 10172 17168
= 17167 17169
+ 10309 5
+ 17171 1
+ 10309 8
= 17172 17173
all 17174
spec 23 10152 2716
spec 17175 7222 17176
spec 17170 112 17177
refl 17163
law 17179
subst 17166 17162 17122 17178 17180
+ 17136 1
+ 17 17167
= 17182 17183
+ 112 8
= 159 17185
all 17186
spec 23 5 2716
spec 17187 17129 17188
spec 17184 112 17189
subst 17161 17163 17123 17181 17190
refl 17156
law 17192
subst 17160 17155 17123 17191 17193
+ 17137 1
+ 8020 17182
= 17195 17196
+ 8022 5
+ 17198 1
+ 8022 8
= 17199 17200
all 17201
spec 23 10680 2716
spec 17202 17130 17203
spec 17197 112 17204
subst 17154 17156 17124 17194 17205
refl 17149
law 17207
subst 17153 17148 17124 17206 17208
+ 17138 1
+ 11388 17195
= 17210 17211
+ 11395 5
+ 17213 1
+ 11395 8
= 17214 17215
all 17216
spec 23 17120 2716
spec 17217 17131 17218
spec 17212 112 17219
subst 17147 17149 17125 17209 17220
refl 17143
law 17222
subst 17146 17142 17125 17221 17223
+ 17139 1
+ 5 17210
= 17225 17226
spec 23 1 2716
spec 22 17132 17228
spec 17227 112 17229
subst 17141 17143 17126 17224 17230
= 17103 3073
= 17102 1
+ 10151 234
+ 51 17234
* 13 17235
+ 5 17
+ 10143 375
+ 51 17238
* 17237 17239
= 17240 1
+ 17120 10680
+ 1 17242
+ 17243 17130
+ 11388 8020
+ 5 17245
+ 17246 17136
= 17247 1
+ 17242 17130
+ 1 17249
+ 17245 17136
+ 5 17251
= 17252 8
+ 17245 1
+ 11388 17159
= 17254 17255
spec 17217 10680 17218
spec 17256 17130 17257
refl 17250
law 17259
subst 17253 17249 17132 17258 17260
+ 17246 1
+ 5 17254
= 17262 17263
spec 22 17242 17228
spec 17264 17130 17265
subst 17248 17250 17133 17261 17266
* 1 17235
* 5 17235
+ 17268 17269
* 5 17239
* 17 17239
+ 17271 17272
= 17273 1
+ 17243 17269
+ 17246 17272
= 17276 17262
= 17272 1
* 5 17234
+ 7072 17279
* 17 51
* 17 17238
+ 17281 17282
= 17283 1
+ 5 17279
+ 17 17282
= 17286 25
+ 10143 1
* 17 17288
+ 10172 70
= 17289 17290
spec 11336 10151 11337
spec 17291 234 17292
refl 17285
law 17294
subst 17287 17279 17129 17293 17295
+ 1 17282
= 17283 17297
spec 53 5 2716
refl 17280
law 17300
subst 17298 7072 5 17299 17301
subst 17284 17285 17130 17296 17302
* 17 456
+ 17281 70
= 17304 17305
spec 11336 51 11337
spec 17306 17234 17307
subst 17278 17280 17130 17303 17308
refl 17275
law 17310
subst 17277 17269 17130 17309 17311
+ 1 17272
= 17273 17313
= 17271 1
* 1 17234
+ 52 17316
* 5 17238
+ 7072 17318
= 17319 1
+ 1 17316
+ 5 17318
= 17322 8
* 5 17288
+ 11388 59
= 17324 17325
spec 74 1 2716
spec 73 10151 17327
spec 17326 234 17328
refl 17321
law 17330
subst 17323 17316 17242 17329 17331
+ 1 17318
= 17319 17333
refl 17317
law 17335
subst 17334 52 1 7075 17336
subst 17320 17321 17243 17332 17337
* 5 456
+ 7072 59
= 17339 17340
spec 73 51 17327
spec 17341 17234 17342
subst 17315 17317 17243 17338 17343
refl 17270
law 17345
subst 17314 17268 17243 17344 17346
subst 17274 17275 17244 17312 17347
* 17237 1
+ 59 70
= 17349 17350
spec 80 1 2716
spec 79 5 17352
spec 17351 17235 17353
subst 17241 17270 17244 17348 17354
subst 17241 17244 17133 17267 17355
* 13 15380
* 17237 15411
= 17358 17349
= 15411 1
+ 17234 51
+ 17238 51
= 17362 1
+ 10151 9286
+ 10143 456
+ 51 17288
= 17365 17366
+ 10174 8
+ 10174 1
+ 5 17369
= 17368 17370
all 17371
spec 34 10151 2716
spec 17372 51 17373
spec 17367 234 17374
+ 10151 9315
+ 10143 9181
= 17377 17288
refl 17376
law 17379
subst 17378 9315 9286 9318 17380
+ 17238 1
+ 10143 1104
= 17382 17383
+ 10174 5
+ 17385 1
= 17386 17368
all 17387
spec 23 10151 2716
spec 17388 234 17389
spec 17384 51 17390
subst 17363 17376 17364 17381 17391
subst 17363 17364 17235 17375 17392
s 17234
= 1 17362
+ 17234 0
s 17396
+ 17238 0
s 17398
= 17399 193
add0 17234
law 17401
refl 17397
law 17403
subst 17400 17396 17234 17402 17404
addS 17234 0
law 17406
subst 17363 17397 17394 17405 17407
refl 17361
law 17409
subst 17395 17361 17394 17408 17410
= 15411 193
= 15410 1
* 4484 234
* 9286 375
= 17415 1
+ 234 10151
spec 9316 10151 9317
+ 16786 10151
* 51 375
+ 17420 10143
+ 1 10143
= 17421 17422
spec 56 234 2716
refl 17419
law 17425
subst 17423 16786 234 17424 17426
= 11343 11345
spec 9577 127 9578
spec 17428 234 17429
subst 17416 17419 17417 17427 17430
subst 17416 17417 17234 17418 17431
= 15410 7215
= 296 1
+ 127 51
spec 11796 51 11797
= 1 9315
= 9315 1
s 6899
= 9322 193
add0 127
law 17441
refl 17439
law 17443
subst 17440 6899 127 17442 17444
addS 127 0
law 17446
subst 17438 17439 335 17445 17447
refl 17435
law 17449
subst 17437 17435 335 17448 17450
subst 17434 17435 4484 17436 17451
refl 15379
law 17453
subst 17433 335 4484 17452 17454
subst 17413 17414 17234 17432 17455
refl 15380
law 17457
subst 17412 15379 17234 17456 17458
subst 17360 17394 17361 17411 17459
subst 17360 17361 17235 17393 17460
refl 17357
law 17462
subst 17359 15380 17235 17461 17463
= 17102 15416
spec 16642 1 16643
refl 17098
law 17467
subst 17465 8 13 17466 17468
subst 17233 17357 17236 17464 17469
subst 17233 17236 17133 17356 17470
refl 17099
law 17472
subst 17232 17098 17133 17471 17473
subst 17128 17134 17126 17231 17474
subst 17127 17099 17126 17475 17473
+ 17123 17243
+ 7224 127
+ 10172 17478
+ 17 17479
+ 17480 17246
= 17481 1
+ 10680 17122
+ 17120 17483
+ 1 17484
+ 5 17485
+ 8020 17479
+ 11388 17487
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
+ 17120 17498
+ 17 17487
+ 11388 17500
= 17501 17152
+ 17 17159
+ 8020 25
= 17503 17504
+ 5 113
= 17185 17506
all 17507
spec 34 5 2716
spec 17508 10680 17509
spec 17505 17122 17510
refl 17499
law 17512
subst 17502 17498 17124 17511 17513
+ 17 17152
+ 11388 25
= 17515 17516
spec 17508 17120 17509
spec 17517 17483 17518
subst 17497 17499 17125 17514 17519
refl 17493
law 17521
subst 17496 17492 17125 17520 17522
spec 17508 1 17509
spec 32 17484 17524
subst 17491 17493 17126 17523 17525
+ 17122 17243
+ 5 17527
+ 17479 17246
+ 17 17529
= 17530 25
= 17529 1
+ 10680 17121
+ 17120 17533
+ 1 17534
+ 10152 17535
+ 8020 17478
+ 11388 17537
+ 5 17538
+ 10172 17539
= 17540 1
+ 10152 17534
+ 1 17542
+ 10172 17538
+ 5 17544
= 17545 8
= 17544 1
+ 10152 17533
+ 17120 17548
+ 10172 17537
+ 11388 17550
= 17551 17152
+ 10172 17159
+ 10172 1
+ 8020 17554
= 17553 17555
+ 10309 1
+ 5 17557
= 17173 17558
all 17559
spec 34 10152 2716
spec 17560 10680 17561
spec 17556 17121 17562
refl 17549
law 17564
subst 17552 17548 17483 17563 17565
+ 10172 17152
+ 11388 17554
= 17567 17568
spec 17560 17120 17561
spec 17569 17533 17570
subst 17547 17549 17484 17566 17571
refl 17543
law 17573
subst 17546 17542 17484 17572 17574
+ 10172 8
+ 5 17554
= 17576 17577
spec 17560 1 17561
spec 17578 17534 17579
subst 17541 17543 17485 17575 17580
+ 17121 17243
+ 10152 17582
+ 17478 17246
+ 10172 17584
= 17585 17554
= 17584 1
+ 10680 112
+ 17120 17588
+ 1 17589
+ 7222 17590
+ 8020 127
+ 11388 17592
+ 5 17593
+ 7224 17594
= 17595 1
+ 7222 17589
+ 1 17597
+ 7224 17593
+ 5 17599
= 17600 8
= 17599 1
+ 7222 17588
+ 17120 17603
+ 7224 17592
+ 11388 17605
= 17606 17152
+ 7224 17159
+ 8020 17168
= 17608 17609
+ 9606 8
+ 5 9622
= 17611 17612
all 17613
spec 34 7222 2716
spec 17614 10680 17615
spec 17610 112 17616
refl 17604
law 17618
subst 17607 17603 17533 17617 17619
+ 7224 17152
+ 11388 17168
= 17621 17622
spec 17614 17120 17615
spec 17623 17588 17624
subst 17602 17604 17534 17620 17625
refl 17598
law 17627
subst 17601 17597 17534 17626 17628
+ 7224 8
+ 5 17168
= 17630 17631
spec 17614 1 17615
spec 17632 17589 17633
subst 17596 17598 17535 17629 17634
+ 112 17243
+ 7222 17636
+ 127 17246
+ 7224 17638
= 17639 17168
= 17638 1
+ 112 17242
+ 1 17642
+ 127 17245
+ 5 17644
= 17645 8
= 17644 1
+ 112 10680
+ 17120 17648
+ 127 8020
+ 11388 17650
= 17651 17152
= 128 3073
spec 15 112 2716
spec 17653 10680 17654
refl 17649
law 17656
subst 17652 17648 17588 17655 17657
+ 127 17152
+ 11388 128
= 17659 17660
+ 234 8
+ 5 4973
= 17662 17663
all 17664
spec 34 112 2716
spec 17665 17120 17666
spec 17661 10680 17667
subst 17647 17649 17589 17658 17668
refl 17643
law 17670
subst 17646 17642 17589 17669 17671
+ 5 128
= 9650 17673
spec 17665 1 17666
spec 17674 17242 17675
subst 17641 17643 17590 17672 17676
refl 17637
law 17678
subst 17640 17636 17590 17677 17679
+ 17478 1
+ 7224 128
= 17681 17682
+ 9606 5
+ 17684 1
= 17685 17611
all 17686
spec 23 7222 2716
spec 17687 112 17688
spec 17683 17243 17689
subst 17587 17637 17591 17680 17690
subst 17587 17591 17535 17635 17691
refl 17583
law 17693
subst 17586 17582 17535 17692 17694
+ 17479 1
+ 10172 17681
= 17696 17697
spec 17175 17121 17176
spec 17698 17243 17699
subst 17532 17583 17536 17695 17700
subst 17532 17536 17485 17581 17701
refl 17528
law 17703
subst 17531 17527 17485 17702 17704
+ 17480 1
+ 17 17696
= 17706 17707
spec 17187 17122 17188
spec 17708 17243 17709
subst 17482 17528 17486 17705 17710
subst 17482 17486 17126 17526 17711
+ 17123 15956
+ 17480 17112
= 17714 17706
= 17112 1
* 17235 1
* 17239 5
= 17718 1
* 17234 1
+ 55 17720
* 17238 5
+ 238 17722
= 17723 1
+ 1 17720
+ 5 17722
= 17726 8
= 17722 1
* 10151 1
+ 17729 10688
* 10143 5
+ 17731 8028
= 17732 1
+ 17120 10688
+ 11388 8028
= 17735 17152
refl 17734
law 17737
subst 17736 10688 10680 10693 17738
= 17732 11352
= 17731 1
* 127 10680
* 234 8020
= 17743 1
* 10729 234
* 7222 1
* 5 10688
= 17746 17747
spec 85 127 10685
spec 17748 234 17749
* 10651 234
* 7235 375
= 17752 7215
= 10688 10680
spec 66 127 2716
spec 17754 1 17755
refl 17751
law 17757
subst 17753 10651 10729 17756 17758
= 1 17752
spec 11067 1 11068
spec 10635 234 17761
subst 17760 17751 17742 17762 17758
subst 17744 17751 17745 17759 17763
subst 17744 17745 17120 17750 17764
* 127 10688
* 234 8028
= 17767 10688
refl 17766
law 17769
subst 17768 10688 10680 10693 17770
spec 11562 1 11563
subst 17741 17766 17742 17771 17772
subst 17741 17742 17120 17765 17773
refl 17730
law 17775
subst 17740 17729 17120 17774 17776
subst 17733 17734 17242 17739 17777
* 17238 1
+ 11560 7188
= 17779 17780
* 17385 1
+ 11586 59
= 17782 17783
all 17784
spec 80 10151 2716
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
subst 17794 55 1 11354 17796
subst 17724 17725 17243 17792 17797
* 17239 1
+ 55 17779
= 17799 17800
spec 9577 17234 9578
spec 17801 1 17802
subst 17719 17721 17243 17798 17803
= 17112 64
subst 17805 15380 17235 17461 17115
subst 17716 17717 17243 17804 17806
refl 17713
law 17808
subst 17715 15956 17243 17807 17809
+ 1 17112
= 17118 17811
= 17109 1
= 17109 3073
= 17108 1
= 17108 70
refl 17105
law 17817
subst 17816 15380 17235 17461 17818
subst 17815 17269 17130 17309 17819
refl 17106
law 17821
subst 17814 17105 17130 17820 17822
subst 17813 17155 17123 17191 17823
+ 17106 15956
refl 17825
law 17826
subst 17812 17106 17123 17824 17827
subst 17119 17713 17477 17810 17828
subst 17119 17477 17126 17712 17829
subst 17119 17126 17099 17476 17830
subst 17111 15956 17 17117 17831
subst 17104 17106 375 17107 17832
mp 17100 17101 17833
intro 17834
mp 17097 2716 17835
intro 17836
gen 17837
mp 17092 2716 17838
intro 17839
dne 17840
mp 17089 2716 17841
intro 17842
gen 17843
mp 688 17084 17844
intro 17845
dne 17846
mp 702 17078 17847
intro 17848
intro 17849
intro 17850
gen 17851
gen 17852
gen 17853
gen 17854
gen 17855
mp 712 17071 17856
intro 17857
+ 11990 17
* 883 17859
+ 112 17860
= 17861 1
* 1 7207
* 112 112
* 17 17864
* 1 17865
+ 17 7207
+ 5 17867
+ 17866 17868
+ 17863 17869
+ 10139 17870
+ 64 17871
* 5 17859
+ 17873 112
* 17874 335
+ 17875 17
= 1 17876
= 17876 1
+ 17866 17867
+ 17863 17879
+ 10139 17880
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
+ 10185 17891
+ 7205 17892
+ 17893 17
= 17894 1
+ 17881 5
+ 64 17896
+ 17892 17
+ 7205 17898
= 17899 10904
= 17898 1
+ 17880 5
+ 10139 17902
+ 17891 17
+ 10185 17904
= 17905 10214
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
+ 5 7207
+ 17 17922
+ 112 25
+ 17 113
= 17924 17925
all 17674
spec 34 17 2716
spec 17927 5 17928
spec 17926 7207 17929
+ 17 10882
+ 17884 17
+ 112 17932
= 17933 113
+ 17884 1
+ 1 17884
= 17935 17936
spec 15 7207 2716
spec 17937 5 17938
refl 17931
law 17940
subst 17934 10882 17922 17939 17941
+ 17889 1
+ 112 17935
= 17943 17944
spec 9652 7207 9653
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
* 17 10151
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
+ 10185 17971
= 17987 17988
spec 10590 17880 10591
spec 17989 5 17990
subst 17901 17903 17871 17986 17991
refl 17897
law 17993
subst 17900 17896 17871 17992 17994
+ 17893 1
+ 7205 17987
= 17996 17997
spec 11816 17881 11817
spec 17998 5 17999
subst 17895 17897 17872 17995 18000
= 17876 42
= 17875 1
+ 17863 17
+ 64 18004
* 18005 2342
+ 17885 112
+ 7205 18007
* 18008 4484
= 18009 1
+ 64 10139
+ 18011 17880
+ 7205 10185
+ 18013 1
+ 7205 10214
= 18014 18015
spec 11816 10139 11817
spec 18016 17880 18017
* 64 2342
* 18004 2342
+ 18019 18020
* 7205 4484
* 18007 4484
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
* 17885 4484
* 112 4484
+ 18041 18042
= 18043 1
+ 18030 18039
+ 18032 18042
= 18046 18033
= 18042 1
+ 17281 7207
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
+ 18061 10651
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
* 7207 112
* 1 18086
* 17884 127
* 5 18088
= 18089 59
* 17884 1
* 112 10651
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
spec 85 7207 10685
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
+ 18155 10829
* 7205 51
+ 18157 10832
= 18158 1
+ 64 10829
+ 7205 10832
= 18161 10904
refl 18160
law 18163
subst 18162 10829 10139 10874 18164
+ 1 10832
= 18158 18166
spec 53 64 2716
refl 18156
law 18169
subst 18167 18155 64 18168 18170
subst 18159 18160 18011 18165 18171
* 7205 456
+ 18157 10870
= 18173 18174
spec 11777 51 11778
spec 18175 112 18176
subst 18154 18156 18011 18172 18177
refl 18021
law 18179
subst 18153 18019 18011 18178 18180
subst 18025 18026 18012 18151 18181
* 18008 1
+ 10870 18137
= 18183 18184
spec 10886 18004 10887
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
s 6830
= 17439 193
add0 112
law 18200
refl 18198
law 18202
subst 18199 6830 112 18201 18203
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
+ 7205 17885
+ 18220 1
+ 7205 17912
= 18221 18222
spec 11816 17863 11817
spec 18223 17 18224
= 17874 2835
= 17873 1
* 1 17922
* 5 25
+ 7205 59
= 18229 18230
spec 73 5 17327
spec 18231 7207 18232
= 17873 59
= 17859 1
= 17859 42
= 10651 10729
spec 66 112 2716
spec 18237 17 18238
refl 668
law 18240
subst 18236 572 7207 18239 18241
subst 18235 10882 17922 17939 18242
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
+ 10139 18263
+ 64 18264
+ 17 18265
+ 17 17884
+ 17888 18267
+ 17885 18268
+ 10185 18269
+ 7205 18270
+ 112 18271
= 18272 1
+ 17 18264
+ 64 18274
+ 112 18270
+ 7205 18276
= 18277 10904
= 18276 1
+ 17 18263
+ 10139 18280
+ 112 18269
+ 10185 18282
= 18283 10214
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
+ 112 10214
+ 10185 113
= 18317 18318
spec 17927 10139 17928
spec 18319 18263 18320
subst 18279 18281 17871 18316 18321
refl 18275
law 18323
subst 18278 18274 17871 18322 18324
+ 112 10904
+ 7205 113
= 18326 18327
spec 17927 64 17928
spec 18328 18264 18329
subst 18273 18275 17872 18325 18330
= 17861 113
= 17860 1
+ 1 7239
+ 51 18334
* 18335 17922
+ 5 10149
+ 51 18337
* 18338 18267
= 18339 1
+ 10139 18030
+ 64 18341
+ 17922 18342
+ 10185 18032
+ 7205 18344
+ 18267 18345
= 18346 1
+ 17866 7207
+ 17863 18348
+ 10139 18349
+ 64 18350
+ 5 18351
+ 17888 17884
+ 17885 18353
+ 10185 18354
+ 7205 18355
+ 17 18356
= 18357 1
+ 5 18350
+ 64 18359
+ 17 18355
+ 7205 18361
= 18362 10904
= 18361 1
+ 5 18349
+ 10139 18365
+ 17 18354
+ 10185 18367
= 18368 10214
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
spec 18378 7207 18379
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
+ 17 10214
+ 10185 25
= 18393 18394
spec 17508 10139 17509
spec 18395 18349 18396
subst 18364 18366 18264 18392 18397
refl 18360
law 18399
subst 18363 18359 18264 18398 18400
+ 17 10904
+ 7205 25
= 18402 18403
spec 17508 64 17509
spec 18404 18350 18405
subst 18358 18360 18265 18401 18406
+ 7207 18342
+ 5 18408
+ 17884 18345
+ 17 18410
= 18411 25
= 18410 1
+ 7207 18341
+ 64 18414
+ 17884 18344
+ 7205 18416
= 18417 10904
= 18416 1
+ 7207 18030
+ 10139 18420
+ 17884 18032
+ 10185 18422
= 18423 10214
= 18422 1
+ 7207 17866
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
+ 10151 8
+ 10151 1
+ 5 18439
= 18438 18440
all 18441
spec 34 7207 2716
spec 18442 17863 18443
spec 18437 17866 18444
subst 18425 18427 18349 18434 18445
refl 18421
law 18447
subst 18424 18420 18349 18446 18448
+ 17884 10214
+ 10185 17935
= 18450 18451
spec 18442 10139 18443
spec 18452 18030 18453
subst 18419 18421 18350 18449 18454
refl 18415
law 18456
subst 18418 18414 18350 18455 18457
+ 17884 10904
+ 7205 17935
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
spec 17187 7207 17188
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
+ 10139 17866
+ 18218 18486
+ 10185 17888
+ 18220 18488
= 18489 1
+ 17863 18486
+ 64 18491
+ 17885 18488
+ 7205 18493
= 18494 10904
+ 17885 10214
+ 10185 17912
= 18496 18497
+ 17974 1
+ 5 18499
= 17977 18500
all 18501
spec 34 17863 2716
spec 18502 10139 18503
spec 18498 17866 18504
refl 18492
law 18506
subst 18495 18491 18341 18505 18507
spec 18223 18486 18224
subst 18490 18492 18342 18508 18509
* 7239 17922
+ 18228 18511
* 5 18267
* 10149 18267
+ 18513 18514
= 18515 1
+ 18218 18511
+ 18220 18514
= 18518 18221
= 18514 1
* 7239 5
* 7239 7207
+ 18521 18522
* 10149 17
* 10149 17884
+ 18524 18525
= 18526 1
+ 10139 18522
+ 10185 18525
= 18529 10214
= 18525 1
* 112 7207
* 1 18532
* 127 17884
* 5 18534
= 18535 59
= 18534 1
* 572 112
* 11990 127
= 18539 10729
refl 18538
law 18541
subst 18540 572 7207 18239 18542
= 1 18539
* 11990 1
* 127 478
= 18545 18546
spec 10636 17 10637
spec 18547 112 18548
subst 18544 18538 18532 18549 18542
subst 18537 18538 18086 18543 18550
subst 18537 18086 17865 18100 18551
refl 18533
law 18553
subst 18536 18532 17865 18552 18554
* 10149 1
* 5 10651
= 18556 18557
spec 85 112 10685
spec 18558 7207 18559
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
subst 18570 148 10138 18571 18573
spec 18558 5 18559
subst 18567 18568 10139 18574 18575
refl 18523
law 18577
subst 18566 18521 10139 18576 18578
subst 18527 18528 18486 18564 18579
* 10149 25
+ 18524 18556
= 18581 18582
* 7200 8
* 7200 5
* 7200 1
+ 18585 18586
= 18584 18587
all 18588
spec 74 7239 2716
spec 18589 5 18590
spec 18583 7207 18591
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
spec 79 7239 17352
spec 18605 17922 18606
subst 18485 18512 18487 18602 18607
subst 18485 18487 18342 18510 18608
refl 18482
law 18610
subst 18484 18476 18342 18609 18611
+ 1 18479
= 18480 18613
= 18478 1
* 51 7207
+ 238 18616
* 51 17884
+ 9513 18618
= 18619 1
+ 5 18616
+ 17 18618
= 18622 25
spec 56 7207 2716
refl 18621
law 18625
subst 18623 18616 7207 18624 18626
+ 1 18618
= 18619 18628
refl 18617
law 18630
subst 18629 238 5 10973 18631
subst 18620 18621 17922 18627 18632
* 51 25
+ 9513 55
= 18634 18635
spec 10806 5 10807
spec 18636 7207 18637
subst 18615 18617 17922 18633 18638
refl 18477
law 18640
subst 18614 18475 17922 18639 18641
subst 18481 18482 18343 18612 18642
* 18338 1
+ 55 18603
= 18644 18645
spec 9577 18334 9578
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
+ 51 7239
+ 1 18663
+ 5 456
= 18665 9213
spec 34 1 2716
spec 33 51 18667
spec 18666 7239 18668
+ 7239 51
+ 1 18670
+ 10149 51
+ 5 18672
= 18673 8
+ 10149 1
+ 1 10149
= 18675 18676
spec 15 7239 2716
spec 18677 51 18678
refl 18671
law 18680
subst 18674 18670 18663 18679 18681
+ 18337 1
+ 5 18675
= 18683 18684
spec 22 7239 17228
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
* 4484 5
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
subst 18718 478 7239 18719 18721
+ 1 18061
= 18714 18723
refl 18713
law 18725
subst 18724 55 1 11354 18726
subst 18715 18716 18334 18722 18727
* 4484 1
+ 55 10651
= 18729 18730
spec 9577 112 9578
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
imp 646 16669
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
imp 526 16669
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
mp 97 18808 4707
mp 180 18799 18809
intro 18810
dne 18811
intro 18812
gen 18813
mp 18797 18798 18814
intro 18815
intro 18816
mp 18785 18786 18817
spec 15915 5 15916
mp 102 18819 15918
mp 602 18820 2716
mp 204 2716 18821
* 15411 17
s 18823
= 16679 18824
imp 18825 89
all 18826
imp 18827 89
imp 6615 18828
all 18829
imp 18830 89
all 18831
imp 18832 89
* 607 5
= 18834 16870
imp 18835 89
all 18836
imp 18837 89
imp 18838 89
all 18839
* 736 5
= 18841 16881
imp 18842 89
all 18843
imp 18844 89
imp 18845 89
all 18846
imp 18847 89
imp 6573 18848
imp 6406 18849
imp 15409 18850
imp 2743 18851
imp 14975 15455
imp 469 18853
all 18854
* 902 5
s 16906
= 18856 18857
imp 18858 89
all 18859
imp 18860 89
imp 18861 89
all 18862
imp 18863 89
imp 602 18864
imp 4834 18865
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
imp 3520 18889
all 18890
all 18891
spec 623 112 2716
spec 18892 17 18893
spec 18869 17 18894
spec 18852 5 18895
mp 583 18896 2716
mp 594 18897 2716
spec 92 17 2716
mp 6350 18898 18899
mp 955 18900 2716
= 7 296
imp 18902 89
all 18903
imp 18904 89
* 17011 17
s 18906
= 17039 18907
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
* 15668 1
* 15699 17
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
* 17011 18934
s 18935
= 17039 18936
imp 18937 89
all 18938
imp 18939 89
imp 18905 18940
all 18941
* 17 16870
+ 18943 1
spec 18930 18944 2716
* 934 1
= 18946 5
imp 18947 89
all 18948
imp 18949 89
s 17112
* 16728 18951
* 112 18951
+ 18953 5
* 15411 18954
s 18955
= 1 18936
* 17011 1
s 18958
* 127 18959
+ 18960 1
* 17011 18961
s 18962
* 17013 18959
= 18963 18964
* 15699 1
s 18966
* 5 18967
+ 18968 1
* 15699 18969
s 18970
* 15699 5
s 18972
* 18973 18967
= 18971 18974
all 18975
spec 634 15411 2716
spec 18976 112 18977
spec 18965 5 18978
refl 18956
law 18980
subst 18957 18956 18952 18979 18981
imp 3378 89
* 17013 18907
= 17039 18984
imp 18985 89
all 18986
imp 18987 89
* 15699 234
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
= 16963 17
imp 19001 89
all 19002
imp 19003 89
= 16963 69
imp 19005 89
all 19006
imp 19007 89
imp 19004 19008
all 19009
* 193 375
s 19011
spec 489 19012 2716
spec 19010 16728 19013
spec 19000 18951 19014
= 18921 18990
imp 19016 89
all 19017
imp 19018 89
imp 2852 19019
spec 19020 1 2716
spec 209 127 16616
spec 492 1 2716
spec 491 127 19023
mp 18905 19024 2716
mp 5671 19022 19025
mp 18983 19026 2716
mp 2058 19021 19027
mp 17043 19015 19028
mp 18988 2716 19029
intro 19030
* 15699 112
s 19032
* 18990 19033
= 18921 19034
imp 19035 89
all 19036
imp 19037 89
subst 2426 1 127 2716 4744
* 376 298
s 19040
* 19041 1
= 19042 5
imp 19043 89
all 19044
imp 19045 89
* 18951 16728
= 1 18984
* 17013 1
* 1 17013
= 19049 19050
spec 66 16728 2716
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
spec 19071 16728 19086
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
+ 10915 7205
+ 19143 19144
+ 51 19145
s 572
* 19147 19135
= 1 19148
= 19148 1
+ 51 7205
+ 51 10915
* 19151 19152
+ 51 7207
+ 51 10138
* 19154 19155
= 19156 1
+ 19143 7205
+ 19152 19158
* 5 17865
+ 19160 7207
+ 19155 19161
= 19162 1
+ 10915 19158
+ 51 19164
+ 10138 19161
+ 51 19166
= 19167 456
+ 19160 1
+ 10138 19169
+ 10138 1
+ 19160 19171
= 19170 19172
+ 10184 8
+ 10184 1
+ 5 19175
= 19174 19176
all 19177
spec 34 10915 2716
spec 19178 19143 19179
spec 19173 7205 19180
refl 19165
law 19182
subst 19168 19164 19145 19181 19183
+ 19155 1
+ 51 19171
= 19185 19186
spec 9215 10915 9216
spec 19187 19158 19188
subst 19163 19165 19146 19184 19189
* 51 19152
* 7205 19152
+ 19191 19192
* 51 19155
* 7207 19155
+ 19194 19195
= 19196 1
+ 19152 19192
+ 19155 19195
= 19199 19185
= 19195 1
+ 7205 19143
+ 7207 1
+ 1 7207
= 19203 19204
spec 15 7205 2716
spec 19205 19143 19206
* 7205 10915
+ 18157 19208
* 7207 51
* 7207 10138
+ 19210 19211
= 19212 1
+ 7205 19208
+ 7207 19211
= 19215 19203
= 19211 1
* 1 19141
* 5 19218
* 5 17864
* 17 19220
= 19221 1
* 64 19141
spec 10872 19141 10873
* 59 19141
* 69 17864
* 1 17864
= 19226 19227
refl 19225
law 19229
subst 19228 59 64 10918 19230
= 1 19226
spec 84 19141 10923
subst 19232 19225 19219 19233 19230
subst 19222 19225 19223 19231 19234
subst 19222 19223 19143 19224 19235
* 17 10915
* 5 19237
* 112 10138
* 17 19239
= 19240 70
= 19239 1
* 10915 17
* 10138 1
* 5 478
= 19244 19245
spec 85 17 10685
spec 19246 17 19247
* 70 17
* 148 112
= 19250 7239
spec 7262 1 7263
refl 19249
law 19253
subst 19251 70 10915 19252 19254
= 1 19250
spec 18097 1 18098
spec 7230 17 19257
subst 19256 19249 19237 19258 19254
subst 19242 19249 19243 19255 19259
subst 19242 19243 19218 19248 19260
refl 19238
law 19262
subst 19241 19237 19218 19261 19263
spec 7273 10915 7274
subst 19217 19238 19219 19264 19265
subst 19217 19219 19143 19236 19266
refl 19214
law 19268
subst 19216 19208 19143 19267 19269
+ 1 19211
= 19212 19271
spec 53 7205 2716
refl 19209
law 19274
subst 19272 18157 7205 19273 19275
subst 19213 19214 19202 19270 19276
* 7207 456
+ 19210 7271
= 19278 19279
* 17884 8
* 17884 5
+ 19282 18091
= 19281 19283
all 19284
spec 74 7205 2716
spec 19285 51 19286
spec 19280 10915 19287
subst 19201 19209 19202 19277 19288
subst 19201 19202 19158 19207 19289
refl 19198
law 19291
subst 19200 19192 19158 19290 19292
+ 1 19195
= 19196 19294
= 19194 1
* 51 51
* 51 10915
+ 19297 19298
* 51 10138
+ 19297 19300
= 19301 1
+ 51 19298
+ 51 19300
= 19304 456
spec 56 10915 2716
refl 19303
law 19307
subst 19305 19298 10915 19306 19308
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
spec 10806 51 10807
spec 19319 10915 19320
subst 19296 19299 19152 19316 19321
refl 19193
law 19323
subst 19295 19191 19152 19322 19324
subst 19197 19198 19159 19293 19325
* 19154 1
+ 55 7271
= 19327 19328
spec 9577 7205 9578
spec 19329 19152 19330
subst 19157 19193 19159 19326 19331
subst 19157 19159 19146 19190 19332
* 19151 625
* 19154 19135
= 19335 19327
= 19135 1
+ 10915 51
+ 1 10138
= 19171 19339
spec 15 10915 2716
spec 19340 51 19341
s 10915
+ 10138 51
= 1 19344
= 19344 1
+ 10915 0
s 19347
+ 10138 0
s 19349
= 19350 193
add0 10915
law 19352
refl 19348
law 19354
subst 19351 19347 10915 19353 19355
addS 10915 0
law 19357
subst 19346 19348 19343 19356 19358
refl 19338
law 19360
subst 19345 19338 19343 19359 19361
= 19135 193
refl 625
law 19364
subst 19363 70 10915 19252 19365
subst 19337 19343 19338 19362 19366
subst 19337 19338 19152 19342 19367
refl 19334
law 19369
subst 19336 625 19152 19368 19370
* 1 19135
= 19148 19372
= 19147 1
+ 7205 51
spec 19205 51 19206
s 7205
+ 7207 51
= 1 19378
= 19378 1
+ 7205 0
s 19381
+ 7207 0
s 19383
= 19384 193
add0 7205
law 19386
refl 19382
law 19388
subst 19385 19381 7205 19387 19389
addS 7205 0
law 19391
subst 19380 19382 19377 19390 19392
refl 19375
law 19394
subst 19379 19375 19377 19393 19395
= 19147 193
refl 630
law 19398
subst 19397 69 7205 7264 19399
subst 19374 19377 19375 19396 19400
subst 19374 19375 19151 19376 19401
refl 631
law 19403
subst 19373 630 19151 19402 19404
subst 19150 19334 19153 19371 19405
subst 19150 19153 19146 19333 19406
subst 19149 631 19146 19407 19404
+ 19145 51
+ 10138 7207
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
+ 10915 19151
+ 10138 456
= 19435 19186
spec 19178 51 19179
spec 19436 7205 19437
+ 10915 19375
+ 10138 19378
= 19440 19171
refl 19439
law 19442
subst 19441 19375 19151 19376 19443
+ 19410 1
+ 10138 19203
= 19445 19446
+ 10184 5
+ 19448 1
= 19449 19174
all 19450
spec 23 10915 2716
spec 19451 7205 19452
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
* 1 7205
+ 19492 5
+ 1 19493
* 17 19494
* 5 7207
+ 19496 17
+ 5 19497
* 112 19498
= 19499 1
* 17 19493
+ 70 19501
* 112 19497
+ 148 19503
= 19504 1
+ 10915 19501
+ 10138 19503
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
subst 19517 69 7205 7264 19519
+ 1 572
= 19513 19521
= 19512 1
* 17 7205
* 1 19524
* 5 18532
= 19526 59
= 18532 1
* 7205 17
spec 7273 17 7274
* 69 17
= 18538 7239
refl 19531
law 19533
subst 19532 69 7205 7264 19534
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
* 10915 7205
spec 19246 7205 19247
* 70 7205
* 148 7207
= 19551 17863
refl 19550
law 19553
subst 19552 70 10915 19252 19554
= 1 19551
spec 7230 7205 19257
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
subst 19577 70 10915 19252 19579
subst 19505 19506 19164 19575 19580
spec 18064 1 18065
spec 11335 19493 19582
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
spec 16642 19492 16643
* 5 10915
+ 7072 19629
* 17 10138
+ 17281 19631
= 19632 1
+ 5 19629
+ 17 19631
= 19635 25
= 19631 1
* 64 17
spec 10872 17 10873
* 59 17
* 69 112
= 19641 7239
refl 19640
law 19643
subst 19642 59 64 10918 19644
= 1 19641
spec 84 17 10923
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
subst 19655 7072 5 17299 19657
subst 19633 19634 19627 19653 19658
spec 17306 10915 17307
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
spec 15408 193 2716
spec 460 1 2716
mp 460 19700 19701
imp 853 186
imp 15275 19703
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
refl 9213
law 19721
subst 19720 8 13 17466 19722
+ 19716 1
+ 51 25
= 19724 19725
spec 9215 5 9216
spec 19726 1 19727
subst 19718 9213 19712 19723 19728
= 19713 13
= 168 1
spec 16642 51 16643
+ 17 51
= 1 19733
= 19733 1
s 6822
= 19736 193
refl 4439
law 19738
subst 19737 4438 5 7067 19739
addS 5 0
law 19741
subst 19735 4439 6 19740 19742
refl 4433
law 19744
subst 19734 4433 6 19743 19745
subst 19731 4433 9211 19732 19746
refl 7
law 19748
subst 19730 6 9211 19747 19749
subst 19715 9212 19712 19729 19750
subst 19714 7 19712 19751 19749
+ 456 5
spec 9215 1 9216
spec 9214 5 19754
= 19710 42
refl 19707
law 19757
subst 19756 193 456 4452 19758
subst 19711 19753 19712 19755 19759
subst 19711 19712 7 19752 19760
subst 19711 7 17 2716 19761
mp 19708 19709 19762
intro 19763
mp 646 19706 19764
mp 1770 19765 2716
mp 6573 19702 19766
* 15550 5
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
spec 8197 234 8198
mp 4560 19789 8200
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
* 335 15549
* 19804 19805
+ 19806 5
* 15550 19807
= 19808 19769
imp 19809 89
all 19810
imp 19811 89
* 373 14030
* 12261 19813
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
* 15550 19806
+ 19825 19768
= 19826 1
+ 19823 19780
* 15549 15549
* 15549 19829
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
+ 15550 14578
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
+ 15550 1
+ 15549 1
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
+ 8329 59
= 19876 19877
all 19878
spec 80 373 2716
spec 19879 168 19880
spec 19874 375 19881
refl 19854
law 19883
subst 19871 19853 19859 19882 19884
subst 19858 19860 19841 19870 19885
s 8000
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
* 15550 1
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
* 168 12261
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
+ 19496 10138
+ 7205 19963
+ 5 19964
= 1 19958
= 19958 1
+ 5 7205
* 2342 19968
* 4484 17867
= 19970 1
+ 19968 19963
+ 17867 1
+ 17 19203
= 19973 19974
spec 17187 7205 17188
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
+ 10138 19496
+ 1 10184
= 19175 19990
spec 15 10138 2716
spec 19991 19496 19992
* 112 7205
+ 148 19994
* 127 7207
+ 146 19996
= 19997 1
+ 10138 19994
+ 10184 19996
= 20000 19175
= 19996 1
* 5 572
* 17 11990
= 20004 70
refl 20003
law 20006
subst 20005 572 7207 18239 20007
* 10138 17
* 10184 1
* 17 10651
= 20010 20011
spec 7231 112 7232
spec 20012 17 20013
* 148 17
* 146 112
= 20016 7239
refl 20015
law 20018
subst 20017 148 10138 18571 20019
= 1 20016
* 146 1
* 127 70
= 20022 20023
spec 10636 5 10637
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
subst 20035 148 10138 18571 20037
subst 19998 19999 19989 20033 20038
* 127 25
+ 146 10651
= 20040 20041
* 234 8
+ 7235 10688
= 20043 20044
all 20045
spec 74 112 2716
spec 20046 5 20047
spec 20042 7205 20048
subst 19988 19995 19989 20039 20049
subst 19988 19989 19963 19993 20050
refl 19985
law 20052
subst 19987 19979 19963 20051 20053
+ 1 19982
= 19983 20055
= 19981 1
* 51 7205
+ 238 20058
+ 9513 18616
= 20060 1
+ 5 20058
+ 17 18616
= 20063 25
spec 56 7205 2716
refl 20062
law 20066
subst 20064 20058 7205 20065 20067
+ 1 18616
= 20060 20069
refl 20059
law 20071
subst 20070 238 5 10973 20072
subst 20061 20062 19968 20068 20073
spec 18636 7205 18637
subst 20057 20059 19968 20074 20075
refl 19980
law 20077
subst 20056 19978 19968 20076 20078
subst 19984 19985 19972 20054 20079
spec 18731 19968 18732
subst 19971 19980 19972 20080 20081
subst 19971 19972 19965 19977 20082
* 2342 273
* 4484 13798
= 20085 18729
= 13798 1
* 19716 5
* 2342 17
= 20089 1
+ 238 69
+ 9513 572
= 20092 1
+ 5 69
+ 17 572
= 20095 25
refl 20094
law 20097
subst 20096 69 7205 7264 20098
= 20092 19521
refl 20091
law 20101
subst 20100 238 5 10973 20102
subst 20093 20094 19968 20099 20103
= 18710 18713
spec 9577 17 9578
spec 20105 5 20106
subst 20090 20091 19968 20104 20107
= 13798 10915
= 373 1
spec 15090 51 15091
= 1 18194
= 18194 1
= 18198 193
add0 17
law 20115
refl 19736
law 20117
subst 20114 6822 17 20116 20118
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
+ 5 10138
* 19716 20140
+ 17 10184
* 2342 20142
= 20143 1
+ 7205 19496
+ 20140 20145
+ 7207 19595
+ 20142 20147
= 20148 1
+ 10138 20145
+ 5 20150
+ 10184 20147
+ 17 20152
= 20153 25
= 20152 1
+ 7205 19989
+ 10184 19595
+ 7207 20157
= 20158 19203
refl 20156
law 20160
subst 20159 19989 19963 19993 20161
+ 10184 19203
+ 7207 19175
= 20163 20164
+ 10140 8
+ 10140 1
+ 5 20167
= 20166 20168
all 20169
spec 34 10138 2716
spec 20170 7205 20171
spec 20165 19496 20172
subst 20155 20156 19964 20162 20173
refl 20151
law 20175
subst 20154 20150 19964 20174 20176
+ 20142 1
+ 17 19175
= 20178 20179
spec 17187 10138 17188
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
* 112 10184
+ 572 20196
= 20197 1
+ 7205 19631
+ 7207 20196
= 20200 19203
= 20196 1
* 7205 112
spec 7273 112 7274
* 572 127
= 20205 10729
refl 19641
law 20207
subst 20206 69 7205 7264 20208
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
subst 20219 69 7205 7264 20221
subst 20198 20199 20145 20217 20222
* 112 25
+ 572 478
= 20224 20225
spec 18064 5 18065
spec 20226 10138 20227
subst 20194 20195 20145 20223 20228
refl 20191
law 20230
subst 20193 20185 20145 20229 20231
+ 1 20188
= 20189 20233
= 20187 1
+ 238 19300
* 51 10184
+ 9513 20237
= 20238 1
+ 5 19300
+ 17 20237
= 20241 25
spec 56 10138 2716
refl 20240
law 20244
subst 20242 19300 10138 20243 20245
+ 1 20237
= 20238 20247
refl 20236
law 20249
subst 20248 238 5 10973 20250
subst 20239 20240 20140 20246 20251
spec 18636 10138 18637
subst 20235 20236 20140 20252 20253
refl 20186
law 20255
subst 20234 20184 20140 20254 20256
subst 20190 20191 20146 20232 20257
spec 20105 20140 20106
subst 20144 20186 20146 20258 20259
subst 20144 20146 19965 20183 20260
* 19716 12261
* 2342 19804
= 20263 18710
= 19804 1
* 2342 5
* 4484 17
= 20267 1
+ 238 148
+ 9513 146
= 20270 1
+ 5 148
+ 17 146
= 20273 25
refl 20272
law 20275
subst 20274 148 10138 18571 20276
+ 1 146
= 20270 20278
refl 20269
law 20280
subst 20279 238 5 10973 20281
subst 20271 20272 20140 20277 20282
spec 18731 5 18732
subst 20268 20269 20140 20283 20284
= 19804 10915
refl 12261
law 20287
subst 20286 373 2342 18211 20288
subst 20265 20266 20140 20285 20289
refl 20262
law 20291
subst 20264 12261 20140 20290 20292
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
* 15549 1
= 20304 19830
= 1 19951
= 19951 1
* 375 373
* 20308 14030
* 337 335
* 20310 15549
* 1 15549
= 20311 20312
spec 8014 373 8015
refl 20309
law 20315
subst 20313 20308 14030 20314 20316
= 1 20311
* 20310 1
* 337 789
= 20319 20320
spec 8045 373 8046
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
* 19954 7187
= 20334 20335
* 14624 59
* 786 11188
= 20337 20338
all 20339
* 9488 59
* 1376 70
= 20341 20342
all 20343
all 20344
spec 578 168 2716
spec 20345 375 20346
spec 20340 12261 20347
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
* 15550 20364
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
* 11990 69
= 20408 1
* 112 83
* 112 69
* 127 20411
= 20412 1
* 112 10871
* 146 148
= 1 20415
spec 20024 70 20025
refl 574
law 20418
subst 20416 574 20414 20417 20419
= 20412 10651
= 20411 1
* 17 148
= 1 20423
= 20423 1
= 20423 70
refl 10871
law 20427
subst 20426 70 10915 19252 20428
subst 20425 19629 19492 19650 20429
subst 20424 10871 19492 20430 20428
* 17 64
= 19994 1
* 1 69
= 20003 59
refl 20434
law 20436
subst 20435 69 7205 7264 20437
* 10915 5
spec 19246 5 19247
* 70 5
= 20015 10915
refl 20441
law 20443
subst 20442 70 10915 19252 20444
= 1 20015
spec 7230 5 19257
subst 20446 20441 20432 20447 20444
subst 20433 20441 20439 20445 20448
subst 20433 20439 20434 20440 20449
subst 20433 20434 19492 20438 20450
= 20411 478
refl 83
law 20453
subst 20452 59 64 10918 20454
subst 20422 20432 19492 20451 20455
subst 20422 19492 10871 20431 20456
refl 20410
law 20458
subst 20421 83 10871 20457 20459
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
subst 6341 5 193 2716 6602
* 6 5
s 20489
* 4194 20490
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
spec 22 20495 17228
spec 20634 51 20635
subst 20542 20547 20544 20631 20636
subst 20542 20544 20534 20545 20637
refl 20538
law 20639
subst 20541 20537 20534 20638 20640
+ 20514 1
+ 5 20632
= 20642 20643
spec 22 20496 17228
spec 20644 51 20645
subst 20533 20538 20535 20641 20646
subst 20533 20535 20525 20536 20647
refl 20529
law 20649
subst 20532 20528 20525 20648 20650
+ 20515 1
+ 5 20642
= 20652 20653
spec 22 20497 17228
spec 20654 51 20655
subst 20524 20529 20526 20651 20656
subst 20524 20526 20499 20527 20657
refl 20520
law 20659
subst 20523 20519 20499 20658 20660
+ 20516 1
+ 51 20652
= 20662 20663
spec 9215 20498 9216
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
* 9211 20694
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
spec 22 20484 17228
spec 20728 20697 20729
subst 20713 20715 20497 20726 20730
refl 20709
law 20732
subst 20712 20708 20497 20731 20733
+ 20693 1
+ 5 20727
= 20735 20736
spec 22 20688 17228
spec 20737 20697 20738
subst 20707 20709 20498 20734 20739
refl 20703
law 20741
subst 20706 20702 20498 20740 20742
+ 20694 1
+ 51 20735
= 20744 20745
spec 9215 20689 9216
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
+ 7072 20763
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
subst 20789 52 1 7075 20791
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
subst 20833 55 1 11354 20835
subst 20824 20825 20688 20831 20836
spec 10806 1 10807
spec 10805 20484 20838
subst 20819 20821 20688 20837 20839
refl 20816
law 20841
subst 20818 20811 20688 20840 20842
+ 1 20813
= 20814 20844
refl 20812
law 20846
subst 20845 55 1 11354 20847
subst 20815 20816 20689 20843 20848
spec 10805 20688 20838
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
spec 9577 1 9578
spec 9576 20690 20867
subst 20696 20752 20698 20866 20868
subst 20696 20698 20499 20749 20869
* 456 20501
* 9211 20504
= 20872 9574
= 20504 1
* 456 456
* 9211 9211
= 20876 1
+ 456 20688
spec 9214 20688 19754
* 1 456
+ 19317 20880
* 51 9211
* 5 9211
+ 20882 20883
= 20884 1
+ 456 20880
+ 9211 20883
= 20887 9212
= 20883 1
+ 52 20484
+ 7072 563
+ 1 563
= 20891 20892
refl 20890
law 20894
subst 20893 52 1 7075 20895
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
subst 20909 55 1 11354 20911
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
spec 9576 456 20867
subst 20877 20881 20878 20924 20925
subst 20877 20878 20690 20879 20926
* 456 193
* 9211 6
= 20929 9574
refl 20928
law 20931
subst 20930 193 456 4452 20932
* 1 6
= 20504 20934
refl 20501
law 20936
subst 20935 193 456 4452 20937
subst 20874 20928 20875 20933 20938
subst 20874 20875 20690 20927 20939
refl 20871
law 20941
subst 20873 20501 20690 20940 20942
* 1 20504
= 20505 20944
refl 20502
law 20946
subst 20945 193 456 4452 20947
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
+ 51 9211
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
spec 9215 20688 9216
spec 21007 20965 21008
subst 20970 20972 20500 21004 21009
* 51 20958
* 456 20958
+ 21011 21012
* 51 20961
* 9211 20961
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
+ 7072 20772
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
subst 21068 52 1 7075 21070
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
spec 9576 20958 20867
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
+ 55 9574
= 21113 21114
spec 9577 456 9578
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
* 9211 5
= 21167 1
+ 55 20484
+ 238 563
= 21170 20892
refl 21169
law 21172
subst 21171 55 1 11354 21173
spec 9576 1 20867
subst 21168 21169 20688 21174 21175
= 20489 64
refl 21120
law 21178
subst 21177 193 456 4452 21179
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
= 4194 1
+ 456 51
+ 9211 51
= 21195 1
+ 51 4430
+ 51 4433
= 21198 456
refl 21197
law 21200
subst 21199 4430 456 4432 21201
spec 9214 51 19754
subst 21196 21197 20957 21202 21203
s 456
= 1 21195
+ 456 0
s 21207
+ 9211 0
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
= 4194 193
refl 21192
law 21224
subst 21223 193 456 4452 21225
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
spec 7118 1 7119
mp 469 21249 2716
mp 4701 21250 4745
intro 21251
mp 192 4757 21252
intro 21253
gen 21254
mp 562 21248 21255
intro 21256
imp 549 89
all 21258
= 15936 17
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
imp 15943 842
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
mp 548 2716 16082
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
= 1 16095
subst 21335 542 127 2716 16103
subst 12224 542 265 16104 21336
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
imp 6615 21417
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
+ 8329 5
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
= 4361 335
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
imp 21455 5605
imp 12841 21456
spec 210 6 2716
spec 21457 373 21458
mp 15292 21459 2716
mp 21441 21460 2716
mp 21445 2716 21461
+ 527 6
= 21463 168
spec 21448 1 2716
+ 786 168
= 21466 1
s 528
s 16125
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
imp 8191 21490
imp 21491 89
spec 21437 0 2716
spec 460 112 2716
mp 8191 2716 21494
* 373 193
+ 21496 0
= 21497 168
spec 21487 193 2716
+ 16528 0
= 21500 1
+ 527 373
= 16373 1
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
mp 534 2716 16264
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
imp 5610 508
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
imp 4332 508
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
imp 4332 21588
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
mp 4332 21606 2716
mp 4278 21599 21607
intro 21608
dne 21609
intro 21610
intro 21611
gen 21612
mp 21591 2716 21613
mp 102 21614 15918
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
imp 5610 21647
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
mp 4370 21664 21665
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
spec 209 168 16616
mp 5610 21686 2716
mp 21668 21687 2716
mp 526 21685 21688
mp 504 21684 21689
mp 508 21680 21690
mp 21647 2716 21691
intro 21692
= 64 21638
spec 21645 5 2716
= 10915 21643
subst 2426 1 168 2716 4744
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
spec 16771 20934 21718
mp 121 21719 2716
spec 499 1 2716
spec 498 6 21721
mp 4370 21722 21665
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
mp 516 2716 15253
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
spec 16772 7072 16773
spec 21793 59 21794
= 5 7072
spec 16623 7072 16624
= 1 17281
refl 7072
law 21799
subst 21798 7072 5 17299 21800
mp 21796 21797 21801
mp 21782 21795 21802
= 21787 148
imp 21804 89
all 21805
imp 21806 89
imp 469 21807
imp 6350 21808
= 147 18061
imp 21810 89
all 21811
imp 21812 89
imp 108 21813
imp 6406 21814
all 21815
= 4973 112
imp 21817 89
all 21818
imp 21819 89
+ 7210 1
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
mp 6793 21833 15286
mp 469 21834 2716
mp 21778 21803 21835
intro 21836
gen 21837
gen 21838
mp 500 21773 21839
intro 21840
+ 19733 1
= 21842 4433
imp 21843 89
all 21844
imp 21845 89
= 9649 18
imp 21847 89
all 21848
imp 21849 89
imp 21850 16769
all 21851
spec 166 5 2716
spec 21852 1 21853
spec 164 51 21854
= 169 4433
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
spec 125 4433 2716
spec 21886 6 21887
spec 21874 4430 21888
= 4433 6
imp 19735 21872
spec 110 4433 2716
spec 21891 6 21892
subst 21508 6 9211 19747 21510
subst 19735 9211 6 21894 19732
mp 21890 21893 21895
mp 21863 21889 21896
= 7 4433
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
spec 21907 4430 21908
mp 173 21909 2716
= 193 4430
imp 4429 186
spec 110 193 2716
spec 21912 4430 21913
subst 4434 4430 456 4432 4450
subst 4429 456 4430 21915 4452
mp 21911 21914 21916
mp 21901 21910 21917
mp 21859 21897 21918
mp 21846 21855 21919
intro 21920
gen 21921
gen 21922
mp 493 21841 21923
intro 21924
= 10651 572
imp 21926 89
all 21927
imp 21928 89
* 112 64
= 21930 69
spec 21927 64 2716
* 127 7205
= 21933 1
* 478 5
* 18061 17
= 21936 10915
refl 21935
law 21938
subst 21937 478 17 2716 21939
= 1 21936
spec 10636 1 10637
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
= 16829 18061
imp 21994 89
all 21995
imp 21996 89
imp 108 21997
imp 583 21998
all 21999
spec 16844 5 16845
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
mp 97 22015 4707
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
subst 22121 22119 51 6623 22123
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
= 22110 4436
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
= 22150 4430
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
mp 22102 2716 15336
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
intro 4710
mp 232 2716 22187
spec 12846 1 12847
spec 18803 5 22189
mp 186 22190 2716
mp 204 22191 2716
mp 6788 15322 22192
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
imp 22207 5651
imp 1770 22208
= 22206 221
= 112 5
imp 22210 22211
imp 16769 22212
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
subst 6341 5 17 22228 6602
mp 37 2716 22229
intro 22230
= 22206 220
imp 22232 5649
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
= 1 6899
refl 6830
law 22260
subst 22259 6830 112 18201 22261
subst 22258 0 1 4745 22262
subst 7196 113 17 2716 22263
intro 22264
= 21504 0
= 10904 0
imp 22267 191
spec 218 64 2716
spec 22268 1 22269
+ 7205 5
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
= 22286 4436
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
* 9648 168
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
+ 10138 112
+ 64 22325
+ 1 22326
= 1 22302
* 2835 9211
+ 5 127
* 22330 19716
= 22331 1
+ 1 64
+ 22333 22325
+ 19968 1
+ 5 10904
= 22335 22336
spec 22 64 17228
spec 22337 22325 22338
* 1 9211
* 112 9211
+ 22340 22341
* 5 19716
* 127 19716
+ 22343 22344
= 22345 1
+ 22333 22341
+ 19968 22344
= 22348 22335
= 22344 1
+ 112 10138
spec 17653 10138 17654
+ 18050 148
* 127 51
+ 22354 146
= 22355 1
+ 112 148
+ 127 146
= 22358 128
refl 22357
law 22360
subst 22359 148 10138 18571 22361
= 22355 20278
spec 53 112 2716
refl 22353
law 22365
subst 22363 18050 112 22364 22366
subst 22356 22357 22351 22362 22367
* 127 456
+ 22354 10651
= 22369 22370
spec 20046 51 20047
spec 22371 5 22372
subst 22350 22353 22351 22368 22373
subst 22350 22351 22325 22352 22374
refl 22347
law 22376
subst 22349 22341 22325 22375 22377
+ 1 22344
= 22345 22379
= 22343 1
+ 52 64
+ 7072 7205
+ 1 7205
= 22383 22384
refl 22382
law 22386
subst 22385 52 1 7075 22387
spec 17341 5 17342
subst 22381 22382 22333 22388 22389
refl 22342
law 22391
subst 22380 22340 22333 22390 22392
subst 22346 22347 22334 22378 22393
* 22330 1
+ 59 10651
= 22395 22396
spec 79 112 17352
spec 22397 9211 22398
subst 22332 22342 22334 22394 22399
subst 22332 22334 22327 22339 22400
* 2835 6
* 22330 168
= 22403 22395
refl 22402
law 22405
subst 22404 6 9211 19747 22406
spec 17653 1 17654
subst 22320 113 2835 22408 22322
subst 22303 22402 22329 22407 22409
subst 22303 22329 22327 22401 22410
subst 22328 22301 22327 22411 22322
+ 22325 22333
+ 10184 127
+ 22414 19968
= 22415 1
+ 64 112
+ 1 22417
+ 10138 22418
+ 7205 127
+ 5 22420
+ 10184 22421
= 22422 1
+ 10138 22417
+ 1 22424
+ 10184 22420
+ 5 22426
= 22427 8
+ 10184 10904
+ 7205 19175
= 22429 22430
spec 20170 64 20171
spec 22431 112 22432
refl 22425
law 22434
subst 22428 22424 22326 22433 22435
spec 20170 1 20171
spec 19177 22417 22437
subst 22423 22425 22327 22436 22438
+ 112 22333
+ 10138 22440
+ 127 19968
+ 10184 22442
= 22443 19175
= 22442 1
+ 112 64
+ 1 22446
+ 127 7205
+ 5 22448
= 22449 8
spec 17653 64 17654
refl 22447
law 22452
subst 22450 22446 22417 22451 22453
spec 17674 64 17675
subst 22445 22447 22418 22454 22455
refl 22441
law 22457
subst 22444 22440 22418 22456 22458
+ 22414 1
+ 10184 128
= 22460 22461
+ 10140 5
+ 22463 1
= 22464 20166
all 22465
spec 23 10138 2716
spec 22466 112 22467
spec 22462 22333 22468
subst 22416 22441 22419 22459 22469
subst 22416 22419 22327 22439 22470
+ 22325 20934
+ 22414 21638
= 22473 22460
= 21638 1
= 21638 59
subst 22476 6 9211 19747 22277
subst 22475 22340 22333 22390 22477
refl 22472
law 22479
subst 22474 20934 22333 22478 22480
= 22299 22286
= 22298 1
= 22298 10651
subst 22484 6 9211 19747 22316
subst 22483 22341 22325 22375 22485
refl 22283
law 22487
subst 22482 22223 22325 22486 22488
subst 22300 22472 22413 22481 22489
subst 22300 22413 22327 22471 22490
subst 22300 22327 22301 22412 22491
subst 22300 22301 22284 22324 22492
mp 22285 22297 22493
mp 22257 22282 22494
mp 5649 2716 22495
intro 22496
gen 22497
mp 116 2716 22498
intro 22499
dne 22500
intro 22501
intro 22502
gen 22503
gen 22504
gen 22505
mp 227 22256 22506
intro 22507
+ 5 193
= 22509 0
imp 22510 4200
imp 217 22511
all 22512
= 4436 0
imp 22514 231
ind 217
mp 22515 22516 22187
= 9 0
nz 8
law 22519
= 2235 1
+ 17 6
= 1 22522
addS 5 1
law 22524
refl 22509
law 22526
subst 22523 22509 9 22525 22527
subst 22521 22509 0 2716 22528
mp 22518 22520 22529
intro 22530
dne 22531
intro 22532
intro 22533
gen 22534
mp 22513 22517 22535
gen 22536
mp 219 22508 22537
intro 22538
spec 14248 1 14249
mp 108 22540 2716
mp 187 22541 2716
mp 186 22190 22542
mp 204 22543 2716
mp 6788 15322 22544
intro 22545
dne 22546
intro 22547
intro 22548
gen 22549
gen 22550
mp 215 22539 22551
intro 22552
spec 1763 1 2716
= 5734 1
= 1 133
refl 135
law 22557
subst 22556 135 17 2716 22558
subst 5677 17 135 22559 5679
= 5734 128
+ 51 2835
+ 112 193
+ 127 6
= 1 22564
= 22564 1
+ 112 456
+ 127 9211
= 22568 1
+ 51 113
+ 51 9648
= 22571 456
refl 22570
law 22573
subst 22572 113 2835 22408 22574
+ 127 456
+ 51 128
= 22576 22577
spec 17665 51 17666
spec 22578 1 22579
subst 22569 22570 22562 22575 22580
= 22564 128
refl 22563
law 22583
subst 22582 193 456 4452 22584
subst 22566 22567 22562 22581 22585
subst 22565 22563 22562 22586 22584
+ 2342 1
+ 4484 5
= 22589 1
+ 4484 1
= 22591 22577
spec 9215 112 9216
spec 22592 1 22593
subst 22590 22570 22562 22575 22594
= 5734 13
refl 374
law 22597
subst 22596 373 2342 18211 22598
subst 22555 22588 22562 22595 22599
subst 22555 22562 22563 22587 22600
subst 22561 193 5 20488 22601
subst 22555 135 17 22560 22602
mp 1728 22554 22603
intro 22604
mp 1765 2716 22605
intro 22606
gen 22607
mp 196 4758 22608
intro 22609
dne 22610
mp 1731 2716 22611
intro 22612
= 112 113
= 1 6830
refl 6822
law 22616
subst 22615 6822 17 20116 22617
subst 22614 0 1 4745 22618
subst 5653 25 5 2716 22619
mp 37 2716 22620
intro 22621
dne 22622
mp 1731 2716 22623
intro 22624
mp 192 22613 22625
intro 22626
dne 22627
mp 1731 2716 22628
intro 22629
gen 22630
mp 107 2716 22631
intro 22632
dne 22633
intro 22634
intro 22635
gen 22636
gen 22637
mp 211 22553 22638
intro 22639
imp 1314 5578
all 22641
imp 206 22642
all 22643
imp 97 89
imp 22645 4332
all 22646
ind 206
mp 97 2716 4707
intro 22649
dne 22650
intro 22651
gen 22652
mp 22647 22648 22653
spec 175 1 2716
spec 174 17 22655
spec 22218 1 2716
= 336 6
imp 22658 89
all 22659
imp 22660 89
imp 853 22661
spec 175 17 2716
spec 22662 1 22663
mp 121 22664 2716
subst 5658 193 5 20488 22665
mp 1731 2716 22666
intro 22667
mp 512 22657 22668
mp 504 22656 22669
subst 21625 193 5 20488 22670
mp 4638 2716 22671
intro 22672
gen 22673
mp 196 4758 22674
intro 22675
dne 22676
mp 5578 2716 22677
intro 22678
spec 97 6 2716
subst 5610 0 1 4745 22680
mp 5578 2716 22681
intro 22682
mp 192 22679 22683
intro 22684
dne 22685
intro 22686
gen 22687
intro 22688
gen 22689
mp 22644 22654 22690
mp 207 22640 22691
intro 22692
imp 4200 89
= 6 193
imp 22695 89
all 22696
imp 22697 89
imp 22694 22698
imp 198 22699
all 22700
imp 231 89
= 0 193
imp 22703 89
all 22704
imp 22705 89
imp 22702 22706
ind 198
mp 231 2716 4710
intro 22709
dne 22710
intro 22711
mp 22707 22708 22712
= 193 193
spec 22696 1 2716
mp 22714 22715 4454
intro 22716
intro 22717
intro 22718
gen 22719
mp 22701 22713 22720
mp 199 22693 22721
intro 22722
spec 110 1 2716
spec 109 5 22724
subst 6341 5 1 2716 6602
mp 2426 22725 22726
mp 204 22191 22727
mp 6788 15322 22728
intro 22729
intro 22730
gen 22731
gen 22732
mp 190 22723 22733
intro 22734
nz 1
law 22736
= 22509 4438
+ 1 6
= 22739 4436
= 6 0
imp 22740 22741
+ 1 168
= 22743 13
= 168 5
imp 22744 22745
all 22746
spec 46 193 2716
spec 22747 0 22748
spec 22742 5 22749
= 22522 1
= 1 6822
refl 4438
law 22753
subst 22752 4438 5 7067 22754
subst 19715 5 4438 22755 2716
+ 17 9211
= 22757 1
+ 17 456
= 22759 19725
spec 17508 51 17509
spec 22760 1 22761
subst 22758 9213 19712 19723 22762
= 22522 25
subst 22764 193 456 4452 22527
subst 22751 18665 19712 22763 22765
subst 22751 19712 7 19752 22766
subst 22751 7 4438 22756 22767
mp 22738 22750 22768
mp 4200 22737 22769
mp 89 2716 22770
intro 22771
gen 22772
mp 179 2716 22773
intro 22774
dne 22775
intro 22776
gen 22777
mp 182 22735 22778
intro 22779
spec 21903 1 2716
+ 373 5
= 22782 193
= 1 135
refl 25
law 22785
subst 22784 25 5 2716 22786
subst 6341 5 25 22787 6602
= 22782 1
+ 51 42
s 25
s 135
= 1 22792
= 22792 1
+ 42 51
+ 5 112
+ 22796 51
= 22797 1
+ 1 19716
spec 18666 17 18668
+ 1 19733
+ 5 18194
= 22802 8
refl 22801
law 22804
subst 22803 19733 19716 20111 22805
+ 22796 1
= 22807 17506
spec 22 17 17228
spec 22808 51 22809
subst 22798 22801 22799 22806 22810
subst 22798 22799 22790 22800 22811
s 42
= 1 22797
+ 42 0
s 22815
+ 22796 0
s 22817
= 22818 193
add0 42
law 22820
refl 22816
law 22822
subst 22819 22815 42 22821 22823
addS 42 0
law 22825
subst 22798 22816 22813 22824 22826
refl 22795
law 22828
subst 22814 22795 22813 22827 22829
= 22792 193
spec 15090 1 15091
refl 22791
law 22833
subst 22831 25 42 22832 22834
subst 22794 22813 22795 22830 22835
subst 22794 22795 22790 22812 22836
subst 22793 22791 22790 22837 22834
+ 2342 5
= 22839 1
+ 51 135
= 22841 456
refl 19725
law 22843
subst 22842 25 42 22832 22844
= 22588 22570
spec 9215 17 9216
spec 22846 1 22847
subst 22840 19725 22790 22845 22848
= 22782 13
refl 169
law 22851
subst 22850 168 19716 20126 22852
subst 22789 19724 22790 22849 22853
subst 22789 22790 22791 22838 22854
subst 22783 25 5 22788 22855
mp 170 22781 22856
intro 22857
mp 21905 2716 22858
intro 22859
gen 22860
mp 107 2716 22861
intro 22862
dne 22863
intro 22864
gen 22865
gen 22866
mp 176 22780 22867
intro 22868
spec 130 1 2716
+ 113 5
= 22871 18
= 9649 113
= 9648 112
imp 22873 22874
= 14786 8
= 14785 5
imp 22876 22877
all 22878
spec 40 113 2716
spec 22879 17 22880
spec 22875 5 22881
+ 9648 17
= 22883 1
+ 1 22796
+ 133 5
= 1 22886
= 22886 1
+ 17 127
+ 22889 5
= 22890 1
+ 5 2835
spec 32 112 17524
+ 17 9648
= 22894 25
refl 17506
law 22896
subst 22895 113 2835 22408 22897
+ 22889 1
+ 17 128
= 22899 22900
spec 17187 112 17188
spec 22901 1 22902
subst 22891 17506 22892 22898 22903
subst 22891 22892 22885 22893 22904
= 22886 13
spec 17653 5 17654
refl 159
law 22908
subst 22906 135 22796 22907 22909
subst 22888 22807 22885 22905 22910
subst 22887 159 22885 22911 22909
+ 2835 5
+ 22330 17
= 22914 1
+ 1 135
+ 5 133
= 22917 8
refl 22916
law 22919
subst 22918 135 22796 22907 22920
+ 22330 1
= 22922 17673
spec 22 112 17228
spec 22923 5 22924
subst 22915 22916 22885 22921 22925
= 22883 42
refl 22871
law 22928
subst 22927 113 2835 22408 22929
subst 22884 22913 22885 22926 22930
subst 22884 22885 159 22912 22931
subst 22884 159 18 2716 22932
mp 22872 22882 22933
mp 114 22870 22934
intro 22935
mp 132 2716 22936
intro 22937
gen 22938
mp 162 2716 22939
intro 22940
dne 22941
intro 22942
gen 22943
gen 22944
gen 22945
mp 167 22869 22946
intro 22947
+ 10640 1
= 22949 146
imp 22950 89
all 22951
imp 22952 89
+ 10642 1
= 22954 10640
imp 22955 89
all 22956
imp 22957 89
+ 10138 10651
+ 10640 22959
= 22960 146
spec 22956 22959 2716
+ 10184 64
+ 10642 22963
= 22964 7239
= 1 17085
refl 698
law 22967
subst 22966 698 127 2716 22968
subst 12175 127 698 22969 12313
* 17085 5
+ 10184 22971
+ 10642 22972
* 17085 1
= 22973 22974
= 1 9648
refl 113
law 22977
subst 22976 113 17 2716 22978
subst 5677 17 113 22979 5679
= 22973 1
+ 10138 10140
+ 10680 22982
+ 64 22983
* 698 113
* 17085 9648
= 1 22986
= 22986 1
+ 5 234
* 22989 2835
+ 17 375
* 22991 22330
= 22992 1
+ 64 10138
+ 10680 10140
+ 22994 22995
+ 7205 10184
+ 8020 10157
+ 22997 22998
= 22999 1
+ 10138 22995
+ 64 23001
+ 10184 22998
+ 7205 23003
= 23004 10904
+ 10184 17159
+ 8020 19175
= 23006 23007
spec 20170 10680 20171
spec 23008 10140 23009
refl 23002
law 23011
subst 23005 23001 22983 23010 23012
+ 22997 1
= 23014 22430
spec 11816 10138 11817
spec 23015 22995 23016
subst 23000 23002 22984 23013 23017
* 5 2835
* 234 2835
+ 23019 23020
* 17 22330
* 375 22330
+ 23022 23023
= 23024 1
+ 22994 23020
+ 22997 23023
= 23027 23014
= 23023 1
+ 10688 10640
+ 8028 10642
= 23031 1
+ 10680 10640
+ 8020 10642
= 23034 17159
refl 23033
law 23036
subst 23035 10640 10140 10645 23037
+ 1 10642
= 23031 23039
refl 23030
law 23041
subst 23040 10688 10680 10693 23042
subst 23032 23033 22995 23038 23043
* 375 8
+ 8028 7188
= 23045 23046
spec 10768 1 10769
spec 23047 112 23048
subst 23029 23030 22995 23044 23049
refl 23026
law 23051
subst 23028 23020 22995 23050 23052
+ 1 23023
= 23024 23054
= 23022 1
+ 59 10138
+ 69 10184
= 23058 19990
refl 23057
law 23060
subst 23059 59 64 10918 23061
spec 72 112 11338
subst 23056 23057 22994 23062 23063
refl 23021
law 23065
subst 23055 23019 22994 23064 23066
subst 23025 23026 22996 23053 23067
* 22991 1
+ 70 7188
= 23069 23070
spec 10952 234 10953
spec 23071 2835 23072
subst 22993 23021 22996 23068 23073
subst 22993 22996 22984 23018 23074
* 22989 113
* 22991 9648
= 23077 23069
refl 23076
law 23079
subst 23078 113 2835 22408 23080
* 1 9648
= 22986 23082
spec 9316 5 9317
refl 22985
law 23085
subst 23083 698 22989 23084 23086
subst 22988 23076 22990 23081 23087
subst 22988 22990 22984 23075 23088
subst 22987 22985 22984 23089 23086
+ 10680 10138
+ 64 23091
+ 10140 23092
+ 8020 10184
+ 7205 23094
+ 10157 23095
= 23096 1
+ 10140 23091
+ 64 23098
+ 10157 23094
+ 7205 23100
= 23101 10904
= 23100 1
+ 10140 10138
+ 10680 23104
+ 10157 10184
+ 8020 23106
= 23107 17159
+ 10157 1
+ 1 10157
= 23109 23110
spec 15 10140 2716
spec 23111 10138 23112
refl 23105
law 23114
subst 23108 23104 22982 23113 23115
+ 10157 17159
+ 8020 23109
= 23117 23118
+ 10178 8
+ 10178 1
+ 5 23121
= 23120 23122
all 23123
spec 34 10140 2716
spec 23124 10680 23125
spec 23119 10138 23126
subst 23103 23105 22983 23116 23127
refl 23099
law 23129
subst 23102 23098 22983 23128 23130
+ 10157 10904
+ 7205 23109
= 23132 23133
spec 23124 64 23125
spec 23134 23091 23135
subst 23097 23099 22984 23131 23136
* 698 1
+ 10138 23138
+ 10140 23139
+ 10157 22972
= 23141 23109
= 22972 1
+ 64 10680
+ 10138 23144
+ 7205 8020
+ 10184 23146
= 23147 1
+ 10138 10680
+ 64 23149
+ 10184 8020
+ 7205 23151
= 23152 10904
spec 19991 10680 19992
refl 23150
law 23155
subst 23153 23149 23091 23154 23156
spec 22431 10680 22432
subst 23148 23150 23092 23157 23158
= 22972 19175
= 22971 1
* 22989 1
* 22991 5
= 23163 1
+ 59 10688
+ 69 8028
= 23166 1
+ 64 10688
+ 7205 8028
= 23169 10904
refl 23168
law 23171
subst 23170 10688 10680 10693 23172
= 23166 11352
refl 23165
law 23175
subst 23174 59 64 10918 23176
subst 23167 23168 23144 23173 23177
spec 23071 1 23072
subst 23164 23165 23144 23178 23179
= 22971 64
refl 23138
law 23182
subst 23181 698 22989 23084 23183
subst 23161 23162 23144 23180 23184
refl 23139
law 23186
subst 23160 23138 23144 23185 23187
subst 23143 23145 23092 23159 23188
refl 23140
law 23190
subst 23142 23139 23092 23189 23191
+ 1 22972
= 22973 23193
+ 10640 23139
refl 23195
law 23196
subst 23194 10640 10140 10645 23197
subst 22981 23140 23093 23192 23198
subst 22981 23093 22984 23137 23199
subst 22981 22984 22985 23090 23200
subst 22975 113 17 22980 23201
subst 22965 698 127 22970 23202
mp 22961 22962 23203
intro 23204
mp 22958 2716 23205
intro 23206
gen 23207
mp 116 2716 23208
intro 23209
dne 23210
mp 22953 2716 23211
intro 23212
gen 23213
mp 131 2716 23214
intro 23215
dne 23216
intro 23217
intro 23218
gen 23219
gen 23220
gen 23221
gen 23222
mp 158 22948 23223
intro 23224
+ 1033 1
= 23226 133
imp 23227 89
all 23228
imp 23229 89
+ 5209 1
= 23231 1033
imp 23232 89
all 23233
imp 23234 89
+ 1033 8
= 23236 133
spec 23233 8 2716
+ 5209 18
= 23239 2835
+ 17085 1
= 23239 23241
= 23239 1
+ 112 234
+ 5 23244
+ 1 23245
+ 698 113
+ 17085 9648
= 1 23248
= 23248 1
+ 22989 2835
+ 22991 22330
= 23252 1
+ 1 23244
+ 5 23254
spec 32 23244 17524
+ 234 2835
+ 5 23257
+ 375 22330
+ 17 23259
= 23260 25
= 23259 1
+ 1 1033
+ 5 5209
= 23264 8
spec 9316 112 9317
refl 23263
law 23267
subst 23265 1033 23244 23266 23268
+ 375 8
+ 5 1104
= 23270 23271
spec 9177 1 9178
spec 23272 112 23273
subst 23262 23263 23254 23269 23274
refl 23258
law 23276
subst 23261 23257 23254 23275 23277
+ 22991 1
+ 17 1104
= 23279 23280
spec 17187 234 17188
spec 23281 2835 23282
subst 23253 23258 23255 23278 23283
subst 23253 23255 23246 23256 23284
+ 22989 113
+ 22991 9648
= 23287 23279
refl 23286
law 23289
subst 23288 113 2835 22408 23290
+ 1 9648
= 23248 23292
refl 23247
law 23294
subst 23293 698 22989 23084 23295
subst 23250 23286 23251 23291 23296
subst 23250 23251 23246 23285 23297
subst 23249 23247 23246 23298 23295
+ 23244 13
+ 127 375
+ 23301 17237
= 23302 1
+ 1 22989
+ 112 23304
+ 5 22991
+ 127 23306
= 23307 1
+ 112 22989
+ 1 23309
+ 127 22991
+ 5 23311
= 23312 8
+ 127 25
= 23314 22900
spec 17665 5 17666
spec 23315 234 23316
refl 23310
law 23318
subst 23313 23309 23245 23317 23319
spec 17674 22989 17675
subst 23308 23310 23246 23320 23321
+ 234 13
+ 112 23323
+ 375 17237
+ 127 23325
= 23326 128
= 23325 1
+ 1 698
+ 5 17085
= 23330 8
refl 23329
law 23332
subst 23331 698 22989 23084 23333
spec 23272 5 23273
subst 23328 23329 23304 23334 23335
refl 23324
law 23337
subst 23327 23323 23304 23336 23338
+ 23301 1
+ 127 1104
= 23340 23341
+ 698 1
= 23343 17662
all 23344
spec 23 112 2716
spec 23345 234 23346
spec 23342 13 23347
subst 23303 23324 23305 23339 23348
subst 23303 23305 23246 23322 23349
+ 23244 8
+ 23301 18
= 23352 23340
refl 23351
law 23354
subst 23353 8 13 17466 23355
+ 1 18
= 23239 23357
refl 23236
law 23359
subst 23358 1033 23244 23266 23360
subst 23243 23351 23300 23356 23361
subst 23243 23300 23246 23350 23362
subst 23243 23246 23247 23299 23363
subst 23242 113 17 22980 23364
subst 23240 698 127 22970 23365
mp 23237 23238 23366
intro 23367
mp 23235 2716 23368
intro 23369
gen 23370
mp 116 2716 23371
intro 23372
dne 23373
mp 23230 2716 23374
intro 23375
gen 23376
mp 131 2716 23377
intro 23378
dne 23379
intro 23380
intro 23381
gen 23382
gen 23383
gen 23384
gen 23385
mp 145 23225 23386
intro 23387
= 9650 17
spec 21818 8 2716
+ 234 18
= 23391 1
= 23391 13
= 1 14785
subst 23394 9648 112 2716 14914
subst 3378 112 9648 23395 5135
+ 1 22330
+ 14785 5
= 1 23398
= 23398 1
+ 15087 5
= 23401 1
+ 5 3073
spec 32 127 17524
+ 17 698
= 23405 25
spec 11796 1 11797
refl 17673
law 23408
subst 23406 128 3073 23407 23409
+ 15087 1
+ 17 4973
= 23411 23412
spec 17187 127 17188
spec 23413 1 23414
subst 23402 17673 23403 23410 23415
subst 23402 23403 23397 23404 23416
= 23398 13
spec 11796 5 11797
refl 9649
law 23420
subst 23418 9648 22330 23419 23421
subst 23400 22922 23397 23417 23422
subst 23399 9649 23397 23423 23421
+ 127 13
+ 234 17237
= 23426 1
+ 5 14785
= 23428 8
refl 23292
law 23430
subst 23429 9648 22330 23419 23431
all 23272
spec 34 127 2716
spec 23433 1 23434
spec 17664 5 23435
subst 23427 23292 23397 23432 23436
= 23391 4973
refl 9650
law 23439
subst 23438 8 13 17466 23440
subst 23392 23425 23397 23437 23441
subst 23392 23397 9649 23424 23442
subst 23393 9648 112 23396 23443
subst 23392 113 17 22980 23444
mp 23389 23390 23445
intro 23446
mp 21820 2716 23447
intro 23448
gen 23449
mp 116 2716 23450
intro 23451
dne 23452
mp 16769 2716 23453
intro 23454
gen 23455
mp 116 2716 23456
intro 23457
dne 23458
intro 23459
intro 23460
gen 23461
gen 23462
gen 23463
mp 126 23388 23464
intro 23465
= 4438 1
spec 106 0 2716
= 6822 1
subst 23469 5 1 2716 7067
mp 23467 23468 23470
intro 23471
intro 23472
gen 23473
gen 23474
mp 111 23466 23475
intro 23476
= 4430 193
spec 100 51 2716
subst 4435 456 193 4455 4432
mp 23478 23479 23480
intro 23481
gen 23482
mp 103 23477 23483
intro 23484
spec 95 1 2716
spec 3 1 2716
mp 3 23486 23487
intro 23488
gen 23489
mp 98 23485 23490
intro 23491
= 4436 1
spec 90 0 2716
mp 23493 23494 4442
intro 23495
gen 23496
mp 93 23492 23497
intro 23498
* 69 193
* 17 221
= 23500 23501
imp 84 23502
all 23503
* 1 0
* 5 23505
= 404 23506
ind 84
* 69 0
= 23509 1
* 5 0
* 17 0
= 23512 70
= 1 23511
mul0 1
law 23515
refl 23505
law 23517
subst 23514 23505 0 23516 23518
refl 23511
law 23520
subst 23513 0 23505 23519 23521
= 1 23512
mul0 5
law 23524
subst 23523 23511 0 23525 23521
subst 4701 23511 23506 23522 23526
mul0 59
law 23528
subst 23510 0 23506 23527 23529
mp 23507 23508 23530
* 572 6
= 23532 1
+ 82 69
* 572 5
+ 23535 572
= 23536 1
+ 83 69
+ 20411 572
= 23539 1
+ 59 5
* 17 23541
+ 69 17
* 112 23543
= 23544 478
= 1 22304
mulS 5 1
law 23547
refl 221
law 23549
subst 23546 221 23541 23548 23550
refl 23542
law 23552
subst 23545 23541 221 23551 23553
= 1 23544
+ 69 1
* 112 23556
+ 20411 478
= 23557 23558
spec 18064 59 18065
spec 23559 5 23560
subst 23555 23542 23538 23561 23553
subst 23540 23542 23501 23554 23562
= 23536 19521
refl 23534
law 23565
subst 23564 82 83 2716 23566
subst 23537 23538 23501 23563 23567
mulS 69 1
law 23569
subst 23533 23534 23501 23568 23570
intro 23571
gen 23572
mp 23504 23531 23573
gen 23574
gen 23575
mp 87 23499 23576
intro 23577
* 8263 5
= 23579 1
* 1 18
* 5 8263
= 23582 1
+ 10915 64
+ 10138 7205
= 23585 1
+ 70 64
+ 148 7205
+ 148 1
= 23588 23589
spec 66 1 2716
spec 65 5 23591
refl 23587
law 23593
subst 23590 64 59 23592 23594
= 23585 22384
spec 65 17 23591
refl 23584
law 23598
subst 23596 10915 70 23597 23599
subst 23586 23587 77 23595 23600
* 5 113
+ 10138 59
= 23602 23603
spec 73 17 17327
spec 23604 5 23605
subst 23583 23584 77 23601 23606
* 8263 1
* 1 8263
= 23608 23609
spec 66 18 2716
spec 23610 1 23611
subst 23580 23581 77 23607 23612
gen 23613
gen 23614
gen 23615
mp 81 23578 23616
intro 23617
* 17 22509
+ 69 220
= 23619 23620
imp 72 23621
all 23622
* 5 4436
+ 59 23511
= 23624 23625
ind 72
* 17 4438
= 23628 1
= 69 1
+ 59 0
+ 69 0
= 23632 23556
refl 23631
law 23634
subst 23633 0 23511 23526 23635
= 1 23632
add0 59
law 23638
subst 23637 23631 59 23639 23635
subst 23630 23631 23625 23636 23640
= 23628 70
refl 23624
law 23643
subst 23642 4436 1 4442 23644
subst 23629 59 23625 23641 23645
mp 23626 23627 23646
* 112 22522
= 23648 1
* 17 9
* 112 2235
= 23651 1
+ 68 17
* 112 18
+ 23654 112
= 23655 1
+ 71 17
+ 572 148
+ 23658 112
= 23659 1
+ 70 17
+ 69 23661
+ 148 112
+ 572 23663
+ 572 1
= 23664 23665
mulS 17 1
law 23667
subst 22224 220 23661 23668 22226
refl 23662
law 23670
subst 23666 23661 220 23669 23671
+ 23658 1
+ 572 23589
= 23673 23674
+ 11990 5
+ 23676 1
+ 11990 8
= 23677 23678
all 23679
spec 23 69 2716
spec 23680 70 23681
spec 23675 17 23682
subst 23660 23662 23620 23672 23683
= 23655 2835
refl 23653
law 23686
subst 23685 68 71 2716 23687
subst 23656 23657 23620 23684 23688
mulS 17 8
law 23690
subst 23652 23653 23620 23689 23691
= 23648 478
refl 23619
law 23694
subst 23693 22509 9 22525 23695
subst 23649 23650 23620 23692 23696
intro 23697
gen 23698
mp 23623 23647 23699
gen 23700
gen 23701
mp 75 23618 23702
intro 23703
= 221 21270
imp 65 23705
all 23706
= 23505 48
ind 65
= 23511 1
* 0 5
= 1 23711
spec 49 1 2716
refl 48
law 23714
subst 23712 48 0 23713 23715
subst 23710 0 48 23716 23516
mp 23708 23709 23717
= 22304 1
= 23543 1
+ 64 5
= 1 14264
spec 62 1 2716
spec 61 5 23723
refl 21270
law 23725
subst 23722 21270 23721 23724 23726
= 23543 42
refl 23541
law 23729
subst 23728 59 64 2716 23730
subst 23720 23721 21270 23727 23731
subst 23719 23541 21270 23732 23548
intro 23733
gen 23734
mp 23707 23718 23735
gen 23736
mp 67 23704 23737
intro 23738
* 6 193
+ 221 193
= 23740 23741
imp 61 23742
all 23743
+ 23505 0
= 21393 23745
ind 61
= 21397 1
+ 23511 0
= 1 23749
add0 23505
law 23751
refl 23745
law 23753
subst 23750 23745 23505 23752 23754
subst 4701 23505 23745 23755 23519
subst 23748 0 23745 23756 21401
mp 23746 23747 23757
* 168 6
= 23759 1
+ 273 168
= 23761 1
+ 60 6
+ 69 5
+ 23764 168
= 23765 1
+ 60 5
s 23767
+ 23764 17
s 23769
= 23770 1
+ 23541 1
s 23772
+ 23543 5
s 23774
= 23775 1
+ 23541 193
+ 23543 6
= 23778 22739
refl 23777
law 23780
subst 23779 23541 221 23551 23781
= 1 23778
addS 23541 1
law 23784
subst 23783 23777 23773 23785 23781
subst 23776 23777 23741 23782 23786
= 23770 193
+ 23764 1
+ 23556 5
= 23789 23790
+ 668 1
+ 23665 5
= 23792 23793
all 23794
spec 29 59 2716
spec 23795 1 23796
spec 23791 5 23797
refl 23768
law 23799
subst 23788 23767 23772 23798 23800
subst 23771 23773 23741 23787 23801
addS 60 5
law 23803
subst 23766 23768 23741 23802 23804
= 23761 22743
subst 23806 58 60 2716 21517
subst 23762 23763 23741 23805 23807
mulS 6 1
law 23809
subst 23760 21515 23741 23808 23810
intro 23811
gen 23812
mp 23744 23758 23813
gen 23814
mp 63 23739 23815
intro 23816
* 51 193
= 23818 193
imp 56 23819
all 23820
* 51 0
= 23822 0
ind 56
mul0 51
law 23825
mp 23823 23824 23826
* 51 6
= 23828 1
+ 55 51
+ 238 51
= 23831 1
+ 55 0
s 23833
+ 238 0
s 23835
= 23836 1
s 55
= 239 193
refl 23838
law 23840
subst 23839 55 1 2716 23841
= 23836 193
add0 55
law 23844
refl 23834
law 23846
subst 23843 23833 55 23845 23847
subst 23837 23838 193 23842 23848
addS 55 0
law 23850
subst 23832 23834 193 23849 23851
mulS 51 1
law 23853
subst 23829 23830 193 23852 23854
intro 23855
gen 23856
mp 23821 23827 23857
mp 57 23817 23858
intro 23859
= 7072 1
+ 23505 1
+ 23511 5
= 23863 1
= 23863 13
refl 23862
law 23866
subst 23865 23505 0 23516 23867
subst 23864 2 1 23487 23868
mulS 1 0
law 23870
subst 23861 23862 1 23869 23871
gen 23872
mp 54 23860 23873
intro 23874
* 0 193
= 23876 0
imp 49 23877
all 23878
* 0 0
= 23880 0
ind 49
mul0 0
law 23883
mp 23881 23882 23884
* 0 6
= 23886 1
+ 48 0
+ 23711 0
= 23889 1
add0 48
law 23891
subst 23890 48 0 2716 23892
mulS 0 1
law 23894
subst 23887 23888 0 23893 23895
intro 23896
gen 23897
mp 23879 23885 23898
mp 50 23875 23899
intro 23900
= 113 25
imp 23902 5649
= 128 8
imp 23904 22237
all 23905
spec 40 17 2716
spec 23906 5 23907
spec 23903 1 23908
= 135 1
= 22796 1
spec 14 5 4431
subst 23911 13 8 23912 2716
subst 23910 42 8 23913 22832
mp 36 23909 23914
intro 23915
gen 23916
gen 23917
gen 23918
mp 47 23901 23919
intro 23920
+ 17 193
= 23922 22509
imp 23923 37
imp 38 23924
all 23925
= 4438 4436
imp 23927 104
ind 38
subst 23469 4436 1 4442 2716
subst 2136 4438 1 23930 22755
intro 23931
mp 23928 23929 23932
= 22791 9
inj 25 8
law 23935
+ 112 6
= 23937 1
subst 23938 22509 9 22525 2716
= 1 23937
addS 17 1
law 23941
refl 23922
law 23943
subst 23940 23922 22791 23942 23944
subst 22794 23922 9 23939 23945
mp 23934 23936 23946
mp 36 2716 23947
intro 23948
intro 23949
gen 23950
mp 23926 23933 23951
gen 23952
gen 23953
mp 41 23921 23954
intro 23955
+ 112 18
= 23957 1
+ 8263 5
= 23959 1
+ 17237 1
+ 17 112
+ 23962 1
= 23963 17925
spec 17187 17 17188
spec 23964 1 23965
= 23959 13
spec 15090 5 15091
refl 19
law 23969
subst 23967 18 17237 23968 23970
subst 23960 23961 31 23966 23971
= 1 23959
+ 8263 1
= 23974 17924
spec 9652 5 9653
spec 23975 1 23976
subst 23973 19 20 23977 23970
subst 23958 19 31 23972 23978
gen 23979
gen 23980
gen 23981
mp 35 23956 23982
intro 23983
+ 17 13
+ 135 17
= 1 23986
spec 9652 1 9653
spec 17186 5 23988
refl 26
law 23990
subst 23987 26 23985 23989 23991
= 23957 113
refl 20
law 23994
subst 23993 8 13 17466 23995
subst 23958 23985 26 23992 23996
subst 23960 20 26 23997 23977
gen 23998
gen 23999
gen 24000
mp 30 23984 24001
intro 24002
+ 18 193
+ 17 22509
= 24004 24005
imp 21 24006
all 24007
+ 8 0
+ 5 4436
= 24009 24010
ind 21
+ 18 0
= 24013 1
= 18 25
= 1 4438
refl 4436
law 24017
subst 24016 4436 1 4442 24018
subst 24015 1 4436 24019 6627
add0 8
law 24021
subst 24014 8 24010 24020 24022
mp 24011 24012 24023
+ 8263 6
= 24025 1
s 19
s 23959
= 24028 1
s 20
s 23957
= 24031 1
+ 17 9
+ 112 2235
= 24034 113
refl 24033
law 24036
subst 24035 9 22509 22528 24037
= 1 24034
addS 17 8
law 24040
subst 24039 24033 24030 24041 24037
subst 24032 24033 24005 24038 24042
= 24028 193
refl 24027
law 24045
subst 24044 19 20 2716 24046
subst 24029 24030 24005 24043 24047
addS 18 1
law 24049
subst 24026 24027 24005 24048 24050
intro 24051
gen 24052
mp 24008 24024 24053
gen 24054
gen 24055
mp 24 24003 24056
intro 24057
= 22509 19707
imp 14 24059
all 24060
= 4436 2
ind 14
= 1 13247
refl 2
law 24065
subst 24064 2 1 23487 24066
subst 23467 1 2 24067 4442
mp 24062 24063 24068
s 13
= 1 19710
spec 11 1 2716
spec 10 5 24072
subst 24071 19707 24070 24073 19758
= 2235 193
refl 9
law 24076
subst 24075 8 13 2716 24077
subst 22521 24070 19707 24074 24078
subst 22751 9 19707 24079 22525
intro 24080
gen 24081
mp 24061 24069 24082
gen 24083
mp 16 24058 24084
intro 24085
+ 6 193
s 22509
= 24087 24088
imp 10 24089
all 24090
+ 193 0
= 24092 4437
ind 10
+ 6 0
= 24095 1
subst 22695 1 4436 24019 4454
add0 193
law 24098
subst 24096 193 4437 24097 24099
mp 24093 24094 24100
+ 168 6
= 24102 1
s 7
s 19713
= 24105 1
s 9
s 2235
= 24108 193
refl 24107
law 24110
subst 24109 9 22509 22528 24111
= 24105 193
refl 24104
law 24114
subst 24113 7 9 2716 24115
subst 24106 24107 24088 24112 24116
addS 6 1
law 24118
subst 24103 24104 24088 24117 24119
intro 24120
gen 24121
mp 24091 24101 24122
gen 24123
mp 12 24086 24124
intro 24125
+ 0 193
= 24127 193
imp 3 24128
all 24129
+ 0 0
= 24131 0
ind 3
mp 24132 24133 6723
+ 0 6
= 24135 1
s 2
s 13247
= 24138 193
refl 24137
law 24140
subst 24139 2 1 2716 24141
addS 0 1
law 24143
subst 24136 24137 193 24142 24144
intro 24145
gen 24146
mp 24130 24134 24147
mp 4 24126 24148"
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
