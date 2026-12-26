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
  peanis_table% "v n3
v n0
+ 0 1
v n11
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
+ 10 1
v n1
* 10 12
s 13
= 11 14
imp 15 5
all 16
imp 17 5
v n2
* 1 14
+ 20 9
= 19 21
imp 22 5
all 23
imp 24 5
imp 25 5
imp 18 26
imp 27 5
v n4
s 29
+ 30 1
v n5
s 32
* 33 12
s 34
= 31 35
imp 36 5
all 37
imp 38 5
* 1 35
+ 40 29
= 19 41
imp 42 5
all 43
imp 44 5
imp 45 5
imp 39 46
imp 47 5
s 12
+ 49 1
v n6
= 50 51
imp 52 5
all 53
imp 54 5
s 19
+ 56 1
s 0
* 58 29
s 59
= 57 60
imp 61 5
all 62
imp 63 5
* 1 60
+ 65 19
= 32 66
imp 67 5
all 68
imp 69 5
imp 70 5
imp 64 71
imp 72 5
v n21
* 33 74
s 75
= 57 76
imp 77 5
all 78
imp 79 5
v n22
* 1 76
+ 82 19
= 81 83
imp 84 5
all 85
imp 86 5
imp 87 5
imp 80 88
imp 89 5
v n10
s 91
+ 92 1
= 93 32
imp 94 5
all 95
imp 96 5
= 1 9
imp 97 98
+ 32 1
= 100 91
imp 101 5
all 102
imp 103 5
v n8
+ 105 0
v n13
= 106 107
s 10
+ 109 1
= 110 14
imp 111 5
all 112
imp 113 5
+ 20 10
= 19 115
imp 116 5
all 117
imp 118 5
imp 119 5
imp 114 120
imp 121 5
v n18
= 57 123
imp 124 5
all 125
imp 126 5
* 56 0
s 128
= 50 129
imp 130 5
all 131
imp 132 5
* 1 129
+ 134 12
= 29 135
imp 136 5
all 137
imp 138 5
imp 139 5
imp 133 140
imp 141 5
* 56 12
s 143
+ 144 1
s 56
* 146 0
s 147
= 145 148
imp 149 5
all 150
imp 151 5
* 1 148
+ 153 143
= 29 154
imp 155 5
all 156
imp 157 5
imp 158 5
imp 152 159
imp 160 5
imp 142 161
imp 127 162
all 163
all 164
+ 33 1
v n16
s 167
* 168 12
s 169
= 166 170
imp 171 5
all 172
imp 173 5
* 1 170
+ 175 32
= 19 176
imp 177 5
all 178
imp 179 5
imp 180 5
imp 174 181
imp 182 5
imp 183 5
imp 165 184
imp 185 5
imp 186 5
imp 122 187
imp 188 5
imp 189 5
all 190
imp 191 5
imp 192 5
all 193
imp 194 5
= 57 107
imp 196 5
all 197
imp 198 5
imp 199 162
all 200
all 201
s 3
* 203 12
s 204
= 31 205
imp 206 5
all 207
imp 208 5
* 1 205
+ 210 29
= 19 211
imp 212 5
all 213
imp 214 5
imp 215 5
imp 209 216
imp 217 5
imp 218 5
imp 202 219
imp 220 5
imp 221 5
imp 122 222
imp 223 5
imp 224 5
all 225
imp 226 5
imp 227 5
all 228
imp 229 5
= 57 105
imp 231 5
all 232
imp 233 5
imp 234 162
all 235
all 236
+ 58 1
s 51
* 239 12
s 240
= 238 241
imp 242 5
all 243
imp 244 5
* 1 241
+ 246 0
= 19 247
imp 248 5
all 249
imp 250 5
imp 251 5
imp 245 252
imp 253 5
imp 254 5
imp 237 255
imp 256 5
imp 257 5
imp 122 258
imp 259 5
imp 260 5
all 261
imp 262 5
imp 263 5
all 264
imp 265 5
* 12 1
* 267 29
= 268 19
imp 269 5
imp 266 270
imp 271 5
imp 272 5
imp 230 273
imp 274 5
imp 275 5
imp 195 276
imp 277 5
imp 278 5
imp 108 279
imp 280 5
imp 281 5
all 282
imp 283 5
imp 284 5
all 285
imp 286 5
imp 287 5
all 288
imp 289 5
imp 290 5
all 291
imp 292 5
imp 104 293
imp 294 5
imp 99 295
imp 296 5
= 19 267
imp 298 5
imp 297 299
imp 300 5
imp 301 5
imp 90 302
imp 303 5
imp 304 5
all 305
imp 306 5
imp 307 5
all 308
imp 309 5
+ 19 12
s 311
+ 312 1
s 58
* 314 29
s 315
= 313 316
imp 317 5
all 318
imp 319 5
* 1 316
+ 321 311
= 32 322
imp 323 5
all 324
imp 325 5
imp 326 5
imp 320 327
imp 328 5
imp 329 5
imp 310 330
imp 331 5
imp 332 5
imp 73 333
imp 334 5
imp 335 5
all 336
imp 337 5
imp 338 5
all 339
imp 340 5
imp 55 341
all 342
imp 343 5
imp 48 344
imp 345 5
imp 346 5
imp 28 347
imp 348 5
imp 349 5
all 350
imp 351 5
imp 352 5
all 353
imp 354 5
= 238 35
imp 356 5
all 357
imp 358 5
+ 40 0
= 19 360
imp 361 5
all 362
imp 363 5
imp 364 5
imp 359 365
imp 366 5
v n19
* 33 368
s 369
= 57 370
imp 371 5
all 372
imp 373 5
v n20
* 1 370
+ 376 19
= 375 377
imp 378 5
all 379
imp 380 5
imp 381 5
imp 374 382
imp 383 5
imp 384 302
imp 385 5
imp 386 5
all 387
imp 388 5
imp 389 5
all 390
imp 391 5
imp 392 330
imp 393 5
imp 394 5
imp 73 395
imp 396 5
imp 397 5
all 398
imp 399 5
imp 400 5
all 401
imp 402 5
imp 55 403
all 404
imp 405 5
imp 367 406
imp 407 5
imp 408 5
imp 28 409
imp 410 5
imp 411 5
all 412
imp 413 5
imp 414 5
all 415
imp 416 5
v n9
* 19 418
+ 1 419
= 12 420
imp 417 421
imp 355 422
imp 8 423
all 424
all 425
all 426
= 57 91
imp 428 5
all 429
imp 430 5
v n7
* 56 432
s 433
= 50 434
imp 435 5
all 436
imp 437 5
* 1 434
+ 439 12
= 105 440
imp 441 5
all 442
imp 443 5
imp 444 5
imp 438 445
imp 446 5
v n15
* 30 448
s 449
= 57 450
imp 451 5
all 452
imp 453 5
* 1 450
+ 455 19
= 167 456
imp 457 5
all 458
imp 459 5
imp 460 5
imp 454 461
imp 462 5
* 30 107
s 464
= 50 465
imp 466 5
all 467
imp 468 5
v n14
* 1 465
+ 471 12
= 470 472
imp 473 5
all 474
imp 475 5
imp 476 5
imp 469 477
imp 478 5
+ 1 1
= 29 480
imp 481 5
all 482
imp 483 5
= 19 12
imp 484 485
imp 484 5
= 19 1
imp 487 488
imp 489 5
imp 486 490
imp 491 5
imp 492 5
imp 479 493
imp 494 5
imp 495 5
imp 463 496
imp 497 5
imp 498 5
all 499
imp 500 5
imp 501 5
all 502
imp 503 5
imp 447 504
imp 431 505
all 506
all 507
* 56 32
s 509
= 50 510
imp 511 5
all 512
imp 513 5
* 1 510
+ 515 12
= 51 516
imp 517 5
all 518
imp 519 5
imp 520 5
imp 514 521
imp 522 5
= 57 465
imp 524 5
all 525
imp 526 5
+ 471 19
= 470 528
imp 529 5
all 530
imp 531 5
imp 532 5
imp 527 533
imp 534 5
= 50 450
imp 536 5
all 537
imp 538 5
+ 455 12
= 167 540
imp 541 5
all 542
imp 543 5
imp 544 5
imp 539 545
imp 546 5
imp 547 493
imp 548 5
imp 549 5
imp 535 550
imp 551 5
imp 552 5
all 553
imp 554 5
imp 555 5
all 556
imp 557 5
imp 523 558
imp 431 559
all 560
all 561
= 11 105
imp 563 5
all 564
imp 565 5
* 109 12
s 567
= 31 568
imp 569 5
all 570
imp 571 5
* 1 568
+ 573 29
= 19 574
imp 575 5
all 576
imp 577 5
imp 578 5
imp 572 579
imp 580 5
= 50 10
imp 582 5
all 583
imp 584 5
v n12
* 33 586
s 587
= 57 588
imp 589 5
all 590
imp 591 5
* 1 588
+ 593 19
= 107 594
imp 595 5
all 596
imp 597 5
imp 598 5
imp 592 599
imp 600 5
= 110 32
imp 602 5
all 603
imp 604 5
imp 605 98
= 100 10
imp 607 5
all 608
imp 609 5
= 106 10
= 57 10
imp 612 5
all 613
imp 614 5
imp 615 162
all 616
all 617
= 166 568
imp 619 5
all 620
imp 621 5
+ 573 32
= 19 623
imp 624 5
all 625
imp 626 5
imp 627 5
imp 622 628
imp 629 5
imp 630 5
imp 618 631
imp 632 5
imp 633 5
imp 122 634
imp 635 5
imp 636 5
all 637
imp 638 5
imp 639 5
all 640
imp 641 5
imp 642 276
imp 643 5
imp 644 5
imp 611 645
imp 646 5
imp 647 5
all 648
imp 649 5
imp 650 5
all 651
imp 652 5
imp 653 5
all 654
imp 655 5
imp 656 5
all 657
imp 658 5
imp 610 659
imp 660 5
imp 606 661
imp 662 5
imp 663 299
imp 664 5
imp 665 5
imp 601 666
imp 667 5
imp 668 5
all 669
imp 670 5
imp 671 5
all 672
imp 673 5
imp 674 330
imp 675 5
imp 676 5
imp 73 677
imp 678 5
imp 679 5
all 680
imp 681 5
imp 682 5
all 683
imp 684 5
imp 585 685
all 686
imp 687 5
imp 581 688
imp 689 5
imp 690 5
imp 28 691
imp 692 5
imp 693 5
all 694
imp 695 5
imp 696 5
all 697
imp 698 5
= 238 568
imp 700 5
all 701
imp 702 5
+ 573 0
= 19 704
imp 705 5
all 706
imp 707 5
imp 708 5
imp 703 709
imp 710 5
* 33 91
s 712
= 57 713
imp 714 5
all 715
imp 716 5
* 1 713
+ 718 19
= 3 719
imp 720 5
all 721
imp 722 5
imp 723 5
imp 717 724
imp 725 5
imp 726 666
imp 727 5
imp 728 5
all 729
imp 730 5
imp 731 5
all 732
imp 733 5
imp 734 330
imp 735 5
imp 736 5
imp 73 737
imp 738 5
imp 739 5
all 740
imp 741 5
imp 742 5
all 743
imp 744 5
imp 585 745
all 746
imp 747 5
imp 711 748
imp 749 5
imp 750 5
imp 28 751
imp 752 5
imp 753 5
all 754
imp 755 5
imp 756 5
all 757
imp 758 5
+ 1 51
= 12 760
imp 759 761
imp 699 762
imp 566 763
imp 562 764
imp 508 765
imp 427 766
all 767
all 768
all 769
all 770
all 771
all 772
all 773
all 774
all 775
all 776
all 777
all 778"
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
s 112
= 7 237
imp 238 89
all 239
imp 240 89
* 237 1
+ 242 5
= 243 17
imp 244 89
all 245
imp 246 89
imp 247 89
imp 241 248
imp 249 89
imp 250 89
all 251
imp 252 89
all 253
all 254
* 168 112
s 256
= 7 257
imp 258 89
all 259
imp 260 89
* 257 1
+ 262 5
= 263 127
imp 264 89
all 265
imp 266 89
imp 267 89
imp 261 268
imp 269 89
* 1 257
+ 271 5
= 127 272
imp 273 89
all 274
imp 275 89
imp 276 89
imp 261 277
imp 278 89
imp 270 279
all 280
all 281
all 282
all 283
imp 279 89
all 285
imp 286 89
all 287
all 288
all 289
* 51 5
s 291
= 231 292
imp 293 89
all 294
imp 295 89
* 1 292
+ 297 0
= 17 298
imp 299 89
all 300
imp 301 89
imp 302 89
imp 296 303
imp 304 89
= 7 0
imp 306 89
all 307
imp 308 89
* 237 127
s 310
= 169 311
imp 312 89
all 313
imp 314 89
v n5
* 1 311
+ 317 17
= 316 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 315 323
imp 324 89
s 316
v n9
* 326 327
s 328
= 169 329
imp 330 89
all 331
imp 332 89
v n10
* 1 329
+ 335 17
= 334 336
imp 337 89
all 338
imp 339 89
imp 340 89
imp 333 341
imp 342 89
v n8
s 344
+ 345 1
= 346 316
imp 347 89
all 348
imp 349 89
imp 350 191
+ 316 1
= 352 344
imp 353 89
all 354
imp 355 89
+ 344 112
v n11
= 357 358
s 51
+ 360 1
= 361 292
imp 362 89
all 363
imp 364 89
+ 297 51
= 17 366
imp 367 89
all 368
imp 369 89
imp 370 89
imp 365 371
imp 372 89
v n16
= 169 374
imp 375 89
all 376
imp 377 89
* 168 5
s 379
+ 380 1
s 168
* 382 112
s 383
= 381 384
imp 385 89
all 386
imp 387 89
* 1 384
+ 389 379
= 127 390
imp 391 89
all 392
imp 393 89
imp 394 89
imp 388 395
imp 396 89
imp 279 397
imp 378 398
all 399
all 400
+ 326 1
v n14
s 403
* 404 5
s 405
= 402 406
imp 407 89
all 408
imp 409 89
* 1 406
+ 411 316
= 17 412
imp 413 89
all 414
imp 415 89
imp 416 89
imp 410 417
imp 418 89
imp 419 89
imp 401 420
imp 421 89
imp 422 89
imp 373 423
imp 424 89
imp 425 89
all 426
imp 427 89
imp 428 89
all 429
imp 430 89
v n13
= 169 432
imp 433 89
all 434
imp 435 89
imp 436 398
all 437
all 438
s 127
+ 440 1
s 358
* 442 5
s 443
= 441 444
imp 445 89
all 446
imp 447 89
* 1 444
+ 449 127
= 17 450
imp 451 89
all 452
imp 453 89
imp 454 89
imp 448 455
imp 456 89
imp 457 89
imp 439 458
imp 459 89
imp 460 89
imp 373 461
imp 462 89
imp 463 89
all 464
imp 465 89
imp 466 89
all 467
imp 468 89
= 169 344
imp 470 89
all 471
imp 472 89
imp 473 398
all 474
all 475
+ 237 1
v n6
s 478
* 479 5
s 480
= 477 481
imp 482 89
all 483
imp 484 89
* 1 481
+ 486 112
= 17 487
imp 488 89
all 489
imp 490 89
imp 491 89
imp 485 492
imp 493 89
imp 494 89
imp 476 495
imp 496 89
imp 497 89
imp 373 498
imp 499 89
imp 500 89
all 501
imp 502 89
imp 503 89
all 504
imp 505 89
* 59 127
= 507 17
imp 508 89
imp 506 509
imp 510 89
imp 511 89
imp 469 512
imp 513 89
imp 514 89
imp 431 515
imp 516 89
imp 517 89
imp 359 518
imp 519 89
imp 520 89
all 521
imp 522 89
imp 523 89
all 524
imp 525 89
imp 526 89
all 527
imp 528 89
imp 529 89
all 530
imp 531 89
imp 356 532
imp 533 89
imp 351 534
imp 535 89
= 17 59
imp 537 89
imp 536 538
imp 539 89
imp 540 89
imp 343 541
imp 542 89
imp 543 89
all 544
imp 545 89
imp 546 89
all 547
imp 548 89
s 18
+ 550 1
s 237
* 552 127
s 553
= 551 554
imp 555 89
all 556
imp 557 89
* 1 554
+ 559 18
= 316 560
imp 561 89
all 562
imp 563 89
imp 564 89
imp 558 565
imp 566 89
imp 567 89
imp 549 568
imp 569 89
imp 570 89
imp 325 571
imp 572 89
imp 573 89
all 574
imp 575 89
imp 576 89
all 577
imp 578 89
imp 309 579
all 580
imp 581 89
imp 305 582
imp 583 89
imp 584 89
imp 305 585
imp 586 89
imp 587 89
all 588
imp 589 89
imp 590 89
all 591
imp 592 89
all 593
all 594
all 595
= 0 0
imp 186 597
+ 127 112
= 599 316
= 169 334
imp 601 89
all 602
imp 603 89
imp 604 398
all 605
all 606
* 345 5
s 608
= 402 609
imp 610 89
all 611
imp 612 89
* 1 609
+ 614 316
= 17 615
imp 616 89
all 617
imp 618 89
imp 619 89
imp 613 620
imp 621 89
imp 622 89
imp 607 623
imp 624 89
imp 625 89
imp 373 626
imp 627 89
imp 628 89
all 629
imp 630 89
imp 631 89
all 632
imp 633 89
= 169 327
imp 635 89
all 636
imp 637 89
imp 638 398
all 639
all 640
v n7
s 642
* 643 5
s 644
= 441 645
imp 646 89
all 647
imp 648 89
* 1 645
+ 650 127
= 17 651
imp 652 89
all 653
imp 654 89
imp 655 89
imp 649 656
imp 657 89
imp 658 89
imp 641 659
imp 660 89
imp 661 89
imp 373 662
imp 663 89
imp 664 89
all 665
imp 666 89
imp 667 89
all 668
imp 669 89
* 59 0
= 671 17
imp 672 89
imp 506 673
imp 674 89
imp 675 89
imp 670 676
imp 677 89
imp 678 89
imp 634 679
imp 680 89
imp 681 89
imp 600 682
imp 683 89
imp 684 89
all 685
imp 686 89
imp 687 89
all 688
imp 689 89
imp 690 89
all 691
imp 692 89
imp 693 89
all 694
imp 695 89
imp 204 696
imp 697 89
imp 598 698
imp 699 89
imp 186 700
all 701
all 702
= 169 0
imp 704 89
all 705
imp 706 89
imp 707 398
all 708
all 709
imp 373 89
imp 710 711
imp 712 89
imp 713 89
imp 373 714
imp 715 89
imp 716 89
all 717
imp 718 89
imp 719 89
all 720
imp 721 89
= 231 17
imp 723 89
all 724
imp 725 89
= 231 5
imp 727 89
all 728
imp 729 89
= 231 69
imp 731 89
all 732
imp 733 89
imp 730 734
imp 726 735
all 736
all 737
* 112 1
= 739 17
imp 740 89
all 741
imp 742 89
= 739 69
imp 744 89
all 745
imp 746 89
imp 743 747
all 748
all 749
all 750
imp 173 108
all 752
all 753
= 25 69
imp 755 89
all 756
imp 757 89
imp 730 758
all 759
all 760
= 8 112
imp 762 89
all 763
imp 764 89
= 59 17
imp 766 89
all 767
imp 768 89
imp 765 769
imp 730 770
all 771
imp 121 89
imp 772 773
imp 774 89
imp 775 89
imp 730 776
imp 777 89
imp 778 89
all 779
imp 780 89
all 781
all 782
imp 730 197
all 784
* 5 5
* 5 786
s 787
= 58 788
imp 789 89
all 790
imp 791 89
imp 730 792
all 793
* 112 17
* 795 59
* 148 70
= 796 797
all 798
all 799
all 800
all 801
= 231 127
imp 803 89
all 804
imp 805 89
= 8 127
imp 807 89
all 808
imp 809 89
= 59 316
imp 811 89
all 812
imp 813 89
imp 810 814
imp 730 815
all 816
= 25 112
imp 818 89
all 819
imp 820 89
= 7 17
imp 822 89
all 823
imp 824 89
* 168 316
s 826
* 827 5
* 237 316
s 829
* 830 1
s 831
= 828 832
imp 833 89
all 834
imp 835 89
imp 836 89
all 837
imp 838 89
imp 825 839
imp 821 840
imp 817 841
imp 806 842
all 843
all 844
all 845
all 846
s 70
* 5 848
+ 849 1
* 17 850
s 851
s 69
* 853 848
= 852 854
all 855
all 856
all 857
= 59 112
imp 859 89
all 860
imp 861 89
imp 204 862
imp 730 863
all 864
= 7 112
imp 866 89
all 867
imp 868 89
* 6 127
s 870
* 871 1
* 311 17
s 873
= 872 874
imp 875 89
all 876
imp 877 89
imp 869 878
all 879
imp 880 89
all 881
imp 882 89
imp 865 883
imp 726 884
all 885
all 886
s 242
+ 795 5
* 888 889
+ 17 890
* 1 889
+ 892 17
* 893 237
+ 894 5
= 891 895
all 896
all 897
all 898
all 899
* 311 1
= 901 5
imp 902 89
all 903
imp 904 89
+ 316 5
= 906 318
imp 907 89
all 908
imp 909 89
imp 910 89
imp 315 911
imp 912 89
imp 905 913
imp 325 914
all 915
all 916
all 917
all 918
all 919
= 231 112
imp 921 89
all 922
imp 923 89
= 59 127
imp 925 89
all 926
imp 927 89
imp 765 928
imp 730 929
all 930
= 5 318
imp 932 89
all 933
imp 934 89
imp 935 89
imp 315 936
imp 937 89
= 169 316
imp 939 89
all 940
imp 941 89
* 168 478
s 943
= 7 944
imp 945 89
all 946
imp 947 89
* 1 944
+ 949 5
= 642 950
imp 951 89
all 952
imp 953 89
imp 954 89
imp 948 955
imp 956 89
= 112 950
imp 958 89
all 959
imp 960 89
imp 961 89
imp 948 962
imp 963 89
imp 957 964
imp 942 965
all 966
all 967
imp 968 89
imp 938 969
imp 970 89
imp 971 89
all 972
imp 973 89
imp 765 974
imp 931 975
imp 924 976
all 977
all 978
all 979
all 980
imp 279 810
all 982
all 983
all 984
all 985
imp 200 825
all 987
all 988
= 441 326
imp 990 89
all 991
imp 992 89
* 440 5
+ 994 112
= 995 316
* 440 1
+ 997 17
= 998 316
imp 999 204
imp 996 1000
imp 993 1001
all 1002
all 1003
all 1004
all 1005
all 1006
all 1007
= 169 237
imp 1009 89
all 1010
imp 1011 89
+ 242 17
= 1013 127
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
imp 1012 1018
imp 1019 89
= 243 127
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
imp 241 1025
imp 1026 89
imp 1027 104
imp 1020 1028
all 1029
all 1030
all 1031
all 1032
imp 279 270
all 1034
all 1035
all 1036
all 1037
= 7 311
imp 1039 89
all 1040
imp 1041 89
+ 317 5
= 316 1043
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
imp 1042 1048
imp 1049 89
imp 1050 104
imp 325 1051
all 1052
all 1053
all 1054
all 1055
all 1056
= 128 5
imp 1058 89
all 1059
imp 1060 89
* 168 127
s 1062
= 7 1063
imp 1064 89
all 1065
imp 1066 89
* 1 1063
+ 1068 5
= 112 1069
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
imp 1067 1074
imp 1075 89
imp 957 1076
imp 942 1077
all 1078
all 1079
imp 1080 89
all 1081
imp 1082 89
imp 1061 1083
imp 772 1084
imp 730 1085
all 1086
all 1087
all 1088
all 1089
s 994
= 477 1091
imp 1092 89
all 1093
imp 1094 89
* 1 1091
+ 1096 112
= 17 1097
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
imp 1095 1102
imp 1103 89
= 169 478
imp 1105 89
all 1106
imp 1107 89
* 168 642
s 1109
= 7 1110
imp 1111 89
all 1112
imp 1113 89
* 1 1110
+ 1115 5
= 344 1116
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
imp 1114 1121
imp 1122 89
imp 1123 279
imp 1108 1124
all 1125
all 1126
imp 1127 89
imp 1104 1128
imp 1129 89
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
all 1134
imp 1135 89
all 1136
all 1137
all 1138
all 1139
* 168 344
s 1141
= 7 1142
imp 1143 89
all 1144
imp 1145 89
* 1 1142
+ 1147 5
= 327 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
imp 1146 1153
imp 1154 89
imp 1155 957
imp 942 1156
all 1157
all 1158
= 169 112
imp 1160 89
all 1161
imp 1162 89
= 316 1069
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
imp 1067 1168
imp 1169 89
imp 1170 957
imp 1163 1171
imp 1159 1172
all 1173
all 1174
all 1175
all 1176
all 1177
all 1178
all 1179
imp 1108 398
all 1181
all 1182
imp 1104 89
imp 1183 1184
imp 1185 89
imp 1186 89
imp 373 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
= 169 479
imp 1196 89
all 1197
imp 1198 89
imp 1199 398
all 1200
all 1201
* 440 112
s 1203
+ 1204 1
s 440
* 1206 5
s 1207
= 1205 1208
imp 1209 89
all 1210
imp 1211 89
* 1 1208
+ 1213 1203
= 17 1214
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
imp 1212 1219
imp 1220 89
imp 1221 89
imp 1202 1222
imp 1223 89
imp 1224 89
imp 373 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
all 1231
imp 1232 89
imp 1195 1233
all 1234
all 1235
imp 1195 89
all 1237
imp 1238 89
all 1239
+ 316 112
= 1241 478
= 169 358
imp 1243 89
all 1244
imp 1245 89
imp 1246 398
all 1247
all 1248
s 327
* 1250 5
s 1251
= 402 1252
imp 1253 89
all 1254
imp 1255 89
* 1 1252
+ 1257 316
= 17 1258
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
imp 1256 1263
imp 1264 89
imp 1265 89
imp 1249 1266
imp 1267 89
imp 1268 89
imp 373 1269
imp 1270 89
imp 1271 89
all 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
= 441 609
imp 1278 89
all 1279
imp 1280 89
+ 614 127
= 17 1282
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
imp 1281 1287
imp 1288 89
imp 1289 89
imp 607 1290
imp 1291 89
imp 1292 89
imp 373 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
+ 643 1
= 1302 478
imp 1303 89
all 1304
imp 1305 89
= 127 0
imp 1306 1307
+ 478 1
= 1309 642
imp 1310 89
all 1311
imp 1312 89
+ 327 112
= 1314 334
v n15
= 169 1316
imp 1317 89
all 1318
imp 1319 89
imp 1320 398
all 1321
all 1322
s 432
* 1324 5
s 1325
= 402 1326
imp 1327 89
all 1328
imp 1329 89
* 1 1326
+ 1331 316
= 17 1332
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
imp 1330 1337
imp 1338 89
imp 1339 89
imp 1323 1340
imp 1341 89
imp 1342 89
imp 373 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
= 169 403
imp 1352 89
all 1353
imp 1354 89
imp 1355 398
all 1356
all 1357
v n12
s 1359
* 1360 5
s 1361
= 441 1362
imp 1363 89
all 1364
imp 1365 89
* 1 1362
+ 1367 127
= 17 1368
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
imp 1366 1373
imp 1374 89
imp 1375 89
imp 1358 1376
imp 1377 89
imp 1378 89
imp 373 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
* 59 344
= 1388 17
imp 1389 89
imp 506 1390
imp 1391 89
imp 1392 89
imp 1387 1393
imp 1394 89
imp 1395 89
imp 1351 1396
imp 1397 89
imp 1398 89
imp 1315 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
imp 1313 1413
imp 1414 89
imp 1308 1415
imp 1416 89
imp 508 1417
imp 506 1418
imp 1301 1419
imp 1277 1420
imp 1242 1421
all 1422
all 1423
all 1424
all 1425
all 1426
all 1427
all 1428
= 51 0
imp 309 1430
+ 0 112
= 1432 127
= 402 645
imp 1434 89
all 1435
imp 1436 89
+ 650 316
= 17 1438
imp 1439 89
all 1440
imp 1441 89
imp 1442 89
imp 1437 1443
imp 1444 89
imp 1445 89
imp 641 1446
imp 1447 89
imp 1448 89
imp 373 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
all 1455
imp 1456 89
= 441 292
imp 1458 89
all 1459
imp 1460 89
+ 297 127
= 17 1462
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
imp 1461 1467
imp 1468 89
imp 1469 89
imp 710 1470
imp 1471 89
imp 1472 89
imp 373 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
* 59 51
= 1482 17
imp 1483 89
imp 506 1484
imp 1485 89
imp 1486 89
imp 1481 1487
imp 1488 89
imp 1489 89
imp 1457 1490
imp 1491 89
imp 1492 89
imp 1433 1493
imp 1494 89
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
all 1505
imp 1506 89
imp 97 1507
imp 1508 89
imp 1431 1509
imp 1510 89
all 1511
imp 186 89
imp 1513 204
all 1514
all 1515
= 477 292
imp 1517 89
all 1518
imp 1519 89
+ 297 112
= 17 1521
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
imp 1520 1526
imp 1527 89
imp 1528 89
imp 710 1529
imp 1530 89
imp 1531 89
imp 373 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
= 1 51
imp 1540 1541
all 1542
= 477 1208
imp 1544 89
all 1545
imp 1546 89
+ 1213 112
= 17 1548
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
imp 1547 1553
imp 1554 89
imp 1555 89
imp 1202 1556
imp 1557 89
imp 1558 89
imp 373 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
= 169 642
imp 1568 89
all 1569
imp 1570 89
imp 1571 398
all 1572
all 1573
* 326 5
s 1575
= 477 1576
imp 1577 89
all 1578
imp 1579 89
* 1 1576
+ 1581 112
= 17 1582
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
imp 1580 1587
imp 1588 89
imp 1589 89
imp 1574 1590
imp 1591 89
imp 1592 89
imp 373 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
* 168 1
= 5 1602
imp 1603 89
imp 1601 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 1567 1609
all 1610
all 1611
= 441 1576
imp 1613 89
all 1614
imp 1615 89
+ 1581 127
= 17 1617
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
imp 1616 1622
imp 1623 89
imp 1624 89
imp 1574 1625
imp 1626 89
imp 1627 89
imp 373 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
all 1634
imp 1635 89
imp 1601 104
imp 1636 1637
all 1638
all 1639
all 1640
imp 506 508
imp 1301 1642
imp 1277 1643
imp 1242 1644
imp 1417 1645
all 1646
all 1647
all 1648
all 1649
all 1650
all 1651
all 1652
+ 237 17
= 1654 127
= 402 127
imp 1656 89
all 1657
imp 1658 89
= 5 0
imp 1659 1660
= 128 316
imp 1662 89
all 1663
imp 1664 89
+ 642 112
= 1666 344
= 402 444
imp 1668 89
all 1669
imp 1670 89
+ 449 316
= 17 1672
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
imp 1671 1677
imp 1678 89
imp 1679 89
imp 439 1680
imp 1681 89
imp 1682 89
imp 373 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
= 169 1359
imp 1692 89
all 1693
imp 1694 89
imp 1695 398
all 1696
all 1697
s 334
* 1699 5
s 1700
= 441 1701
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
imp 373 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
* 59 316
= 1727 17
imp 1728 89
imp 506 1729
imp 1730 89
imp 1731 89
imp 1726 1732
imp 1733 89
imp 1734 89
imp 1691 1735
imp 1736 89
imp 1737 89
imp 1667 1738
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
imp 1665 1752
imp 1753 89
imp 1661 1754
imp 1755 89
= 402 440
imp 1757 89
all 1758
imp 1759 89
imp 1760 191
= 441 316
imp 1762 89
all 1763
imp 1764 89
+ 643 112
= 1766 344
= 169 1360
imp 1768 89
all 1769
imp 1770 89
imp 1771 398
all 1772
all 1773
s 1699
* 1775 5
s 1776
= 441 1777
imp 1778 89
all 1779
imp 1780 89
* 1 1777
+ 1782 127
= 17 1783
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
imp 1781 1788
imp 1789 89
imp 1790 89
imp 1774 1791
imp 1792 89
imp 1793 89
imp 373 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
imp 1802 512
imp 1803 89
imp 1804 89
imp 1691 1805
imp 1806 89
imp 1807 89
imp 1767 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 1765 1822
imp 1823 89
imp 1761 1824
imp 1825 89
s 326
+ 1827 1
= 1828 440
imp 1829 89
all 1830
imp 1831 89
imp 1832 216
= 1766 345
= 169 1324
imp 1835 89
all 1836
imp 1837 89
imp 1838 398
all 1839
all 1840
s 442
* 1842 5
s 1843
= 402 1844
imp 1845 89
all 1846
imp 1847 89
* 1 1844
+ 1849 316
= 17 1850
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
imp 1848 1855
imp 1856 89
imp 1857 89
imp 1841 1858
imp 1859 89
imp 1860 89
imp 373 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
+ 316 127
* 59 1870
= 1871 17
imp 1872 89
imp 506 1873
imp 1874 89
imp 1875 89
imp 1802 1876
imp 1877 89
imp 1878 89
imp 1869 1879
imp 1880 89
imp 1881 89
imp 1834 1882
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 993 1896
imp 1897 89
imp 1833 1898
imp 1899 89
imp 1826 1900
imp 1756 1901
imp 1655 1902
all 1903
all 1904
all 1905
all 1906
all 1907
imp 1195 730
all 1909
all 1910
= 477 17
imp 1912 89
all 1913
imp 1914 89
imp 1915 191
imp 1301 512
imp 1917 89
imp 1918 89
imp 1277 1919
imp 1920 89
imp 1921 89
imp 1242 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 821 1936
imp 1937 89
imp 1916 1938
imp 1939 89
imp 1940 191
imp 1915 1941
all 1942
all 1943
all 1944
= 441 112
imp 1946 89
all 1947
imp 1948 89
imp 1949 1660
= 113 127
imp 1951 89
all 1952
imp 1953 89
+ 478 112
= 1955 642
= 402 1701
imp 1957 89
all 1958
imp 1959 89
+ 1706 316
= 17 1961
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
imp 1960 1966
imp 1967 89
imp 1968 89
imp 1698 1969
imp 1970 89
imp 1971 89
imp 373 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
= 441 1252
imp 1981 89
all 1982
imp 1983 89
+ 1257 127
= 17 1985
imp 1986 89
all 1987
imp 1988 89
imp 1989 89
imp 1984 1990
imp 1991 89
imp 1992 89
imp 1249 1993
imp 1994 89
imp 1995 89
imp 373 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 1732
imp 2005 89
imp 2006 89
imp 1980 2007
imp 2008 89
imp 2009 89
imp 1956 2010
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
imp 1954 2024
imp 2025 89
imp 1950 2026
imp 2027 89
imp 1949 191
imp 2004 512
imp 2030 89
imp 2031 89
imp 1980 2032
imp 2033 89
imp 2034 89
imp 1956 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
imp 1954 2049
imp 2050 89
imp 2029 2051
imp 2052 89
imp 2053 104
imp 2028 2054
all 2055
all 2056
all 2057
all 2058
imp 180 1430
= 599 127
imp 670 1487
imp 2062 89
imp 2063 89
imp 1457 2064
imp 2065 89
imp 2066 89
imp 2061 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 92 2081
imp 2082 89
imp 2060 2083
imp 2084 89
all 2085
= 441 237
imp 2087 89
all 2088
imp 2089 89
imp 2090 191
= 477 127
imp 2092 89
all 2093
imp 2094 89
+ 479 112
= 2096 642
= 169 442
imp 2098 89
all 2099
imp 2100 89
imp 2101 398
all 2102
all 2103
s 1250
* 2105 5
s 2106
= 441 2107
imp 2108 89
all 2109
imp 2110 89
* 1 2107
+ 2112 127
= 17 2113
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
imp 2111 2118
imp 2119 89
imp 2120 89
imp 2104 2121
imp 2122 89
imp 2123 89
imp 373 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2132 512
imp 2133 89
imp 2134 89
imp 1980 2135
imp 2136 89
imp 2137 89
imp 2097 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 2095 2152
imp 2153 89
imp 2091 2154
imp 2155 89
+ 1206 1
= 2157 237
imp 2158 89
all 2159
imp 2160 89
imp 2161 216
= 477 440
imp 2163 89
all 2164
imp 2165 89
= 2096 643
= 402 1777
imp 2168 89
all 2169
imp 2170 89
+ 1782 316
= 17 2172
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
imp 2171 2177
imp 2178 89
imp 2179 89
imp 1774 2180
imp 2181 89
imp 2182 89
imp 373 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
imp 2132 1876
imp 2192 89
imp 2193 89
imp 2191 2194
imp 2195 89
imp 2196 89
imp 2167 2197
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
imp 2208 89
all 2209
imp 2210 89
imp 2166 2211
imp 2212 89
imp 2162 2213
imp 2214 89
imp 2156 2215
imp 2028 2216
all 2217
all 2218
all 2219
all 2220
imp 1940 89
all 2222
imp 2223 89
all 2224
all 2225
* 440 478
s 2227
= 169 2228
imp 2229 89
all 2230
imp 2231 89
* 1 2228
+ 2233 17
= 642 2234
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
imp 2232 2239
imp 2240 89
imp 1659 191
imp 1726 512
imp 2243 89
imp 2244 89
imp 1691 2245
imp 2246 89
imp 2247 89
imp 1667 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
imp 1665 2262
imp 2263 89
imp 2242 2264
imp 2265 89
imp 2266 538
imp 2267 89
imp 2268 89
imp 2241 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
all 2280
all 2281
all 2282
all 2283
= 7 478
imp 2285 89
all 2286
imp 2287 89
* 326 1359
s 2289
= 169 2290
imp 2291 89
all 2292
imp 2293 89
* 1 2290
+ 2295 17
= 432 2296
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
imp 2294 2301
imp 2302 89
+ 442 1
= 2304 316
imp 2305 89
all 2306
imp 2307 89
imp 2308 191
= 352 358
imp 2310 89
all 2311
imp 2312 89
= 357 403
v n19
= 169 2315
imp 2316 89
all 2317
imp 2318 89
imp 2319 398
all 2320
all 2321
v n17
s 2323
* 2324 5
s 2325
= 402 2326
imp 2327 89
all 2328
imp 2329 89
* 1 2326
+ 2331 316
= 17 2332
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
imp 2330 2337
imp 2338 89
imp 2339 89
imp 2322 2340
imp 2341 89
imp 2342 89
imp 373 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 2351 515
imp 2352 89
imp 2353 89
imp 2314 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 2313 2368
imp 2369 89
imp 2309 2370
imp 2371 89
imp 2372 538
imp 2373 89
imp 2374 89
imp 2303 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2383 568
imp 2384 89
imp 2385 89
imp 325 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2288 2394
all 2395
imp 2396 89
imp 1624 2397
imp 2398 89
imp 2399 89
imp 305 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
* 326 642
s 2409
= 169 2410
imp 2411 89
all 2412
imp 2413 89
* 1 2410
+ 2415 17
= 344 2416
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
imp 2414 2421
imp 2422 89
+ 479 1
= 2424 316
imp 2425 89
all 2426
imp 2427 89
imp 2428 191
= 352 478
imp 2430 89
all 2431
imp 2432 89
= 357 327
= 402 1362
imp 2435 89
all 2436
imp 2437 89
+ 1367 316
= 17 2439
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
imp 2438 2444
imp 2445 89
imp 2446 89
imp 1358 2447
imp 2448 89
imp 2449 89
imp 373 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
imp 2458 515
imp 2459 89
imp 2460 89
imp 2434 2461
imp 2462 89
imp 2463 89
all 2464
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
imp 2433 2475
imp 2476 89
imp 2429 2477
imp 2478 89
imp 2479 538
imp 2480 89
imp 2481 89
imp 2423 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
s 599
+ 2491 1
* 1827 5
s 2493
= 2492 2494
imp 2495 89
all 2496
imp 2497 89
* 1 2494
+ 2499 599
= 17 2500
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
imp 2498 2505
imp 2506 89
= 7 479
imp 2508 89
all 2509
imp 2510 89
imp 2511 2394
all 2512
imp 2513 89
imp 2507 2514
imp 2515 89
imp 2516 89
imp 305 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2490 2525
imp 2408 2526
all 2527
all 2528
all 2529
all 2530
all 2531
all 2532
= 7 316
imp 2534 89
all 2535
imp 2536 89
* 326 358
s 2538
= 169 2539
imp 2540 89
all 2541
imp 2542 89
* 1 2539
+ 2544 17
= 1359 2545
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
imp 2543 2550
imp 2551 89
+ 1699 1
= 2553 316
imp 2554 89
all 2555
imp 2556 89
imp 2557 191
= 352 334
imp 2559 89
all 2560
imp 2561 89
= 357 432
v n18
= 169 2564
imp 2565 89
all 2566
imp 2567 89
imp 2568 398
all 2569
all 2570
s 374
* 2572 5
s 2573
= 402 2574
imp 2575 89
all 2576
imp 2577 89
* 1 2574
+ 2579 316
= 17 2580
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
imp 2578 2585
imp 2586 89
imp 2587 89
imp 2571 2588
imp 2589 89
imp 2590 89
imp 373 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 515
imp 2600 89
imp 2601 89
imp 2563 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2562 2616
imp 2617 89
imp 2558 2618
imp 2619 89
imp 2620 538
imp 2621 89
imp 2622 89
imp 2552 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 2631 568
imp 2632 89
imp 2633 89
imp 325 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
imp 2537 2642
all 2643
imp 2644 89
imp 1104 2645
imp 2646 89
imp 2647 89
imp 305 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
all 2659
all 2660
all 2661
all 2662
= 7 326
imp 2664 89
all 2665
imp 2666 89
imp 2667 2642
all 2668
imp 2669 89
imp 1555 2670
imp 2671 89
imp 2672 89
imp 305 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
= 441 481
imp 2682 89
all 2683
imp 2684 89
+ 486 127
= 17 2686
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
imp 2685 2691
imp 2692 89
= 7 642
imp 2694 89
all 2695
imp 2696 89
* 326 432
s 2698
= 169 2699
imp 2700 89
all 2701
imp 2702 89
* 1 2699
+ 2704 17
= 403 2705
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 2703 2710
imp 2711 89
+ 1360 1
= 2713 316
imp 2714 89
all 2715
imp 2716 89
imp 2717 191
= 352 1359
imp 2719 89
all 2720
imp 2721 89
= 357 1316
v n20
= 169 2724
imp 2725 89
all 2726
imp 2727 89
imp 2728 398
all 2729
all 2730
s 2564
* 2732 5
s 2733
= 402 2734
imp 2735 89
all 2736
imp 2737 89
* 1 2734
+ 2739 316
= 17 2740
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
imp 2738 2745
imp 2746 89
imp 2747 89
imp 2731 2748
imp 2749 89
imp 2750 89
imp 373 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 2759 515
imp 2760 89
imp 2761 89
imp 2723 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 2722 2776
imp 2777 89
imp 2718 2778
imp 2779 89
imp 2780 538
imp 2781 89
imp 2782 89
imp 2712 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 2791 568
imp 2792 89
imp 2793 89
imp 325 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 2697 2802
all 2803
imp 2804 89
imp 2693 2805
imp 2806 89
imp 2807 89
imp 305 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
* 479 344
s 2817
= 169 2818
imp 2819 89
all 2820
imp 2821 89
* 1 2818
+ 2823 17
= 327 2824
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
imp 2822 2829
imp 2830 89
imp 1306 191
imp 1387 512
imp 2833 89
imp 2834 89
imp 1351 2835
imp 2836 89
imp 2837 89
imp 1315 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 1313 2852
imp 2853 89
imp 2832 2854
imp 2855 89
imp 2856 538
imp 2857 89
imp 2858 89
imp 2831 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
= 17 8
imp 2868 89
imp 2867 2869
imp 2870 89
imp 2871 89
imp 2816 2872
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 2681 2880
all 2881
all 2882
all 2883
all 2884
all 2885
* 326 334
s 2887
= 169 2888
imp 2889 89
all 2890
imp 2891 89
* 1 2888
+ 2893 17
= 358 2894
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
imp 2892 2899
imp 2900 89
+ 1250 1
= 2902 316
imp 2903 89
all 2904
imp 2905 89
imp 2906 191
= 352 327
imp 2908 89
all 2909
imp 2910 89
= 357 1359
= 169 2323
imp 2913 89
all 2914
imp 2915 89
imp 2916 398
all 2917
all 2918
s 1316
* 2920 5
s 2921
= 402 2922
imp 2923 89
all 2924
imp 2925 89
* 1 2922
+ 2927 316
= 17 2928
imp 2929 89
all 2930
imp 2931 89
imp 2932 89
imp 2926 2933
imp 2934 89
imp 2935 89
imp 2919 2936
imp 2937 89
imp 2938 89
imp 373 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 2947 515
imp 2948 89
imp 2949 89
imp 2912 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 2911 2964
imp 2965 89
imp 2907 2966
imp 2967 89
imp 2968 538
imp 2969 89
imp 2970 89
imp 2901 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 2979 568
imp 2980 89
imp 2981 89
imp 325 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 309 2990
all 2991
imp 2992 89
imp 1528 2993
imp 2994 89
imp 2995 89
imp 305 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 3004 191
all 3005
all 3006
all 3007
all 3008
* 51 112
s 3010
= 7 3011
imp 3012 89
all 3013
imp 3014 89
* 1 3011
+ 3016 5
= 127 3017
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
imp 3015 3022
imp 3023 89
* 51 316
s 3025
= 169 3026
imp 3027 89
all 3028
imp 3029 89
* 1 3026
+ 3031 17
= 478 3032
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
imp 3030 3037
imp 3038 89
= 361 0
imp 3040 89
all 3041
imp 3042 89
imp 3043 191
= 2 51
imp 3045 89
all 3046
imp 3047 89
= 1432 51
= 169 51
imp 3050 89
all 3051
imp 3052 89
imp 3053 398
all 3054
all 3055
* 360 5
s 3057
= 402 3058
imp 3059 89
all 3060
imp 3061 89
* 1 3058
+ 3063 316
= 17 3064
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
imp 3062 3069
imp 3070 89
imp 3071 89
imp 3056 3072
imp 3073 89
imp 3074 89
imp 373 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 1481 512
imp 3084 89
imp 3085 89
imp 3083 3086
imp 3087 89
imp 3088 89
imp 3049 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 3048 3103
imp 3104 89
imp 3044 3105
imp 3106 89
= 112 59
imp 3108 89
imp 3107 3109
imp 3110 89
imp 3111 89
imp 3039 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 3120 104
imp 3024 3121
all 3122
all 3123
all 3124
all 3125
= 441 3058
imp 3127 89
all 3128
imp 3129 89
+ 3063 127
= 17 3131
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
imp 3130 3136
imp 3137 89
= 7 51
imp 3139 89
all 3140
imp 3141 89
= 361 316
imp 3143 89
all 3144
imp 3145 89
imp 3146 191
= 352 51
imp 3148 89
all 3149
imp 3150 89
= 357 51
imp 3083 515
imp 3153 89
imp 3154 89
imp 3152 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 3151 3169
imp 3170 89
imp 3147 3171
imp 3172 89
imp 3173 538
imp 3174 89
imp 3175 89
imp 2901 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 568
imp 3185 89
imp 3186 89
imp 325 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3142 3195
all 3196
imp 3197 89
imp 3138 3198
imp 3199 89
imp 3200 89
imp 305 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3209 104
imp 3024 3210
all 3211
all 3212
all 3213
all 3214
= 231 316
imp 3216 89
all 3217
imp 3218 89
= 7 827
imp 3220 89
all 3221
imp 3222 89
* 1 827
+ 3224 5
= 478 3225
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
imp 3223 3230
imp 3231 89
* 440 1359
s 3233
= 169 3234
imp 3235 89
all 3236
imp 3237 89
* 1 3234
+ 3239 17
= 432 3240
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
imp 3238 3245
imp 3246 89
* 440 334
s 3248
= 7 3249
imp 3250 89
all 3251
imp 3252 89
* 1 3249
+ 3254 5
= 358 3255
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
imp 3253 3260
imp 3261 89
+ 1 1
= 127 3263
imp 3264 89
all 3265
imp 3266 89
imp 3267 37
imp 3267 89
= 17 1
imp 3269 3270
imp 3271 89
imp 3268 3272
imp 3273 89
imp 3274 89
imp 3262 3275
imp 3276 89
imp 3277 89
imp 3247 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
imp 3232 3286
imp 1571 3287
all 3288
all 3289
= 169 3011
imp 3291 89
all 3292
imp 3293 89
+ 3016 17
= 127 3295
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
imp 3294 3300
imp 3301 89
* 51 344
s 3303
= 7 3304
imp 3305 89
all 3306
imp 3307 89
* 1 3304
+ 3309 5
= 327 3310
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
imp 3308 3315
imp 3316 89
imp 3317 104
imp 3302 3318
imp 3290 3319
imp 3219 3320
all 3321
all 3322
all 3323
all 3324
all 3325
all 3326
all 3327
all 3328
all 3329
* 51 478
s 3331
= 7 3332
imp 3333 89
all 3334
imp 3335 89
* 1 3332
+ 3337 5
= 642 3338
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
imp 3336 3343
imp 3344 89
imp 3345 89
all 3346
imp 1123 89
all 3348
imp 3349 89
= 327 272
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
imp 261 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
all 3360
hyp
spec 289 316 3362
spec 3361 127 3363
spec 3350 0 3364
+ 5 642
= 17 3366
= 7 3026
imp 3368 89
all 3369
imp 3370 89
+ 3031 5
= 478 3372
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
imp 3371 3377
imp 3378 89
imp 3379 89
all 3380
imp 957 89
all 3382
imp 3383 89
= 344 272
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
imp 261 3389
imp 3390 89
imp 3391 89
all 3392
imp 3393 89
all 3394
spec 289 127 3362
spec 3395 112 3396
spec 3384 0 3397
+ 17 344
= 112 3399
* 51 403
s 3401
= 7 3402
imp 3403 89
all 3404
imp 3405 89
* 1 3402
+ 3407 5
= 1316 3408
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
imp 3406 3413
imp 3414 89
imp 3415 89
all 3416
* 168 1316
s 3418
= 7 3419
imp 3420 89
all 3421
imp 3422 89
* 1 3419
+ 3424 5
= 374 3425
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
imp 3423 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
= 2323 272
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
imp 261 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
all 3445
spec 289 432 3362
spec 3446 1359 3447
spec 3435 0 3448
+ 112 327
= 127 3450
* 51 432
s 3452
= 7 3453
imp 3454 89
all 3455
imp 3456 89
* 1 3453
+ 3458 5
= 403 3459
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
imp 3457 3464
imp 3465 89
imp 3466 89
all 3467
* 168 403
s 3469
= 7 3470
imp 3471 89
all 3472
imp 3473 89
* 1 3470
+ 3475 5
= 1316 3476
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
imp 3474 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
= 374 272
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
imp 261 3491
imp 3492 89
imp 3493 89
all 3494
imp 3495 89
all 3496
spec 289 1359 3362
spec 3497 358 3498
spec 3486 0 3499
+ 127 334
= 316 3501
= 477 3058
imp 3503 89
all 3504
imp 3505 89
+ 3063 112
= 17 3507
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
imp 3506 3512
imp 3513 89
v n23
* 326 3515
s 3516
= 169 3517
imp 3518 89
all 3519
imp 3520 89
v n24
* 1 3517
+ 3523 17
= 3522 3524
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
imp 3521 3529
imp 3530 89
imp 3531 3176
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 3539 568
imp 3540 89
imp 3541 89
imp 325 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3142 3550
all 3551
imp 3552 89
imp 3514 3553
imp 3554 89
imp 3555 89
imp 305 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
all 3565
* 326 3522
s 3567
= 169 3568
imp 3569 89
all 3570
imp 3571 89
v n25
* 1 3568
+ 3574 17
= 3573 3575
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
imp 3572 3580
imp 3581 89
imp 3582 3176
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3590 568
imp 3591 89
imp 3592 89
imp 325 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 2537 3601
all 3602
imp 3603 89
imp 1104 3604
imp 3605 89
imp 3606 89
imp 305 3607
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
* 326 3573
s 3619
= 169 3620
imp 3621 89
all 3622
imp 3623 89
v n26
* 1 3620
+ 3626 17
= 3625 3627
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
imp 3624 3632
imp 3633 89
imp 3634 2623
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3642 568
imp 3643 89
imp 3644 89
imp 325 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 2537 3653
all 3654
imp 3655 89
imp 1104 3656
imp 3657 89
imp 3658 89
imp 305 3659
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
all 3670
v n27
= 3672 2545
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
imp 2543 3677
imp 3678 89
imp 3679 2623
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 3687 568
imp 3688 89
imp 3689 89
imp 325 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 2537 3698
all 3699
imp 3700 89
imp 1104 3701
imp 3702 89
imp 3703 89
imp 305 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
all 3715
all 3716
spec 2662 1316 3362
spec 3717 403 3718
spec 3671 51 3719
spec 3618 51 3720
+ 316 358
= 478 3722
v n22
* 326 3724
s 3725
= 169 3726
imp 3727 89
all 3728
imp 3729 89
* 1 3726
+ 3731 17
= 3515 3732
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
imp 3730 3737
imp 3738 89
imp 3739 3176
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
imp 3747 568
imp 3748 89
imp 3749 89
imp 325 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3142 3758
all 3759
imp 3760 89
imp 3514 3761
imp 3762 89
imp 3763 89
imp 305 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
all 3773
imp 2537 3550
all 3775
imp 3776 89
imp 1104 3777
imp 3778 89
imp 3779 89
imp 305 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3582 2623
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 3799 568
imp 3800 89
imp 3801 89
imp 325 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
imp 2537 3810
all 3811
imp 3812 89
imp 1104 3813
imp 3814 89
imp 3815 89
imp 305 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
all 3827
= 3625 2545
imp 3829 89
all 3830
imp 3831 89
imp 3832 89
imp 2543 3833
imp 3834 89
imp 3835 2623
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 3843 568
imp 3844 89
imp 3845 89
imp 325 3846
imp 3847 89
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
imp 2537 3854
all 3855
imp 3856 89
imp 1104 3857
imp 3858 89
imp 3859 89
imp 305 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
all 3871
all 3872
spec 2662 403 3362
spec 3873 432 3874
spec 3828 51 3875
spec 3791 51 3876
+ 478 1359
= 642 3878
= 344 1
= 478 1
= 127 1
* 51 1359
+ 1 3883
+ 1 3452
+ 642 432
= 3885 3886
= 1 5
* 51 1316
s 3889
= 477 3890
imp 3891 89
all 3892
imp 3893 89
* 1 3890
+ 3895 112
= 374 3896
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
imp 3894 3901
imp 3902 89
* 51 374
s 3904
= 7 3905
imp 3906 89
all 3907
imp 3908 89
* 1 3905
+ 3910 5
= 2323 3911
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
imp 3909 3916
imp 3917 89
imp 3138 3553
imp 3919 89
imp 3920 89
imp 305 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3929 104
imp 3918 3930
* 51 2323
s 3932
= 7 3933
imp 3934 89
all 3935
imp 3936 89
* 1 3933
+ 3938 5
= 2564 3939
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
imp 3937 3944
imp 3945 89
imp 3142 3601
all 3947
imp 3948 89
imp 3138 3949
imp 3950 89
imp 3951 89
imp 305 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 3960 104
imp 3946 3961
all 3962
= 2315 3017
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
imp 3015 3968
imp 3969 89
= 3625 2894
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
imp 2892 3975
imp 3976 89
imp 3977 3176
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 3985 568
imp 3986 89
imp 3987 89
imp 325 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3142 3996
all 3997
imp 3998 89
imp 3138 3999
imp 4000 89
imp 4001 89
imp 305 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
imp 4010 104
imp 3970 4011
all 4012
all 4013
spec 3214 1316 3362
spec 4014 403 4015
spec 3963 1 4016
spec 3931 17 4017
mp 3903 4018 3362
mp 3772 4019 3362
refl 1
law 4021
subst 3888 1 17 4020 4022
= 1 112
= 1 316
* 51 327
s 4026
= 402 4027
imp 4028 89
all 4029
imp 4030 89
* 1 4027
+ 4032 316
= 334 4033
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
imp 4031 4038
imp 4039 89
* 168 358
s 4041
= 7 4042
imp 4043 89
all 4044
imp 4045 89
* 1 4042
+ 4047 5
= 1359 4048
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
imp 4046 4053
imp 4054 89
* 440 2315
s 4056
= 169 4057
imp 4058 89
all 4059
imp 4060 89
* 1 4057
+ 4062 17
= 2724 4063
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
imp 4061 4068
imp 4069 89
v n21
* 440 4071
s 4072
= 7 4073
imp 4074 89
all 4075
imp 4076 89
* 1 4073
+ 4078 5
= 3724 4079
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
imp 4077 4084
imp 4085 89
imp 4086 3275
imp 4087 89
imp 4088 89
imp 4070 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4055 4097
imp 378 4098
all 4099
all 4100
= 231 403
imp 4102 89
all 4103
imp 4104 89
= 231 1316
imp 4106 89
all 4107
imp 4108 89
* 168 1359
s 4110
= 7 4111
imp 4112 89
all 4113
imp 4114 89
* 1 4111
+ 4116 5
= 432 4117
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
imp 4115 4122
imp 4123 89
* 440 2724
s 4125
= 169 4126
imp 4127 89
all 4128
imp 4129 89
* 1 4126
+ 4131 17
= 4071 4132
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
imp 4130 4137
imp 4138 89
* 440 3724
s 4140
= 7 4141
imp 4142 89
all 4143
imp 4144 89
* 1 4141
+ 4146 5
= 3515 4147
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
imp 4145 4152
imp 4153 89
imp 4154 3275
imp 4155 89
imp 4156 89
imp 4139 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4124 4165
imp 2916 4166
all 4167
all 4168
* 51 334
s 4170
= 2424 4171
imp 4172 89
all 4173
imp 4174 89
* 1 4171
+ 4176 478
= 358 4177
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
imp 4175 4182
imp 4183 89
= 316 1
imp 3918 4185
imp 4184 4186
imp 4169 4187
imp 4109 4188
= 231 374
imp 4190 89
all 4191
imp 4192 89
* 168 432
s 4194
= 7 4195
imp 4196 89
all 4197
imp 4198 89
* 1 4195
+ 4200 5
= 403 4201
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
imp 4199 4206
imp 4207 89
= 169 4073
imp 4209 89
all 4210
imp 4211 89
+ 4078 17
= 3724 4213
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
imp 4212 4218
imp 4219 89
* 440 3515
s 4221
= 7 4222
imp 4223 89
all 4224
imp 4225 89
* 1 4222
+ 4227 5
= 3522 4228
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
imp 4226 4233
imp 4234 89
imp 4235 3275
imp 4236 89
imp 4237 89
imp 4220 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 4208 4246
imp 2568 4247
all 4248
all 4249
* 51 358
s 4251
= 169 4252
imp 4253 89
all 4254
imp 4255 89
* 1 4252
+ 4257 17
= 1359 4258
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
imp 4256 4263
imp 4264 89
imp 3946 104
imp 4265 4266
imp 4250 4267
imp 4193 4268
all 4269
= 231 2323
imp 4271 89
all 4272
imp 4273 89
= 1316 3225
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
imp 3223 4279
imp 4280 89
= 169 4141
imp 4282 89
all 4283
imp 4284 89
+ 4146 17
= 3515 4286
imp 4287 89
all 4288
imp 4289 89
imp 4290 89
imp 4285 4291
imp 4292 89
* 440 3522
s 4294
= 7 4295
imp 4296 89
all 4297
imp 4298 89
* 1 4295
+ 4300 5
= 3573 4301
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
imp 4299 4306
imp 4307 89
imp 4308 3275
imp 4309 89
imp 4310 89
imp 4293 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 4281 4319
imp 2319 4320
all 4321
all 4322
= 432 3295
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
imp 3294 4328
imp 4329 89
* 51 2564
s 4331
= 7 4332
imp 4333 89
all 4334
imp 4335 89
* 1 4332
+ 4337 5
= 2315 4338
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
imp 4336 4343
imp 4344 89
imp 4345 104
imp 4330 4346
imp 4323 4347
imp 4274 4348
all 4349
all 4350
= 231 2564
imp 4352 89
all 4353
imp 4354 89
= 169 4222
imp 4356 89
all 4357
imp 4358 89
+ 4227 17
= 3522 4360
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
imp 4359 4365
imp 4366 89
* 440 3573
s 4368
= 7 4369
imp 4370 89
all 4371
imp 4372 89
* 1 4369
+ 4374 5
= 3625 4375
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
imp 4373 4380
imp 4381 89
imp 4382 3275
imp 4383 89
imp 4384 89
imp 4367 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
imp 3232 4393
imp 2728 4394
all 4395
all 4396
* 51 2315
s 4398
= 7 4399
imp 4400 89
all 4401
imp 4402 89
* 1 4399
+ 4404 5
= 2724 4405
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
imp 4403 4410
imp 4411 89
imp 4412 104
imp 3302 4413
imp 4397 4414
imp 4355 4415
all 4416
all 4417
all 4418
= 169 4295
imp 4420 89
all 4421
imp 4422 89
+ 4300 17
= 3573 4424
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
imp 4423 4429
imp 4430 89
* 440 3625
s 4432
= 7 4433
imp 4434 89
all 4435
imp 4436 89
* 1 4433
+ 4438 5
= 3672 4439
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
imp 4437 4444
imp 4445 89
imp 4446 3275
imp 4447 89
imp 4448 89
imp 4431 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
imp 3232 4457
imp 1571 4458
all 4459
all 4460
* 51 2724
s 4462
= 7 4463
imp 4464 89
all 4465
imp 4466 89
* 1 4463
+ 4468 5
= 4071 4469
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
imp 4467 4474
imp 4475 89
imp 4476 104
imp 3302 4477
imp 4461 4478
imp 3219 4479
all 4480
all 4481
all 4482
all 4483
= 169 4369
imp 4485 89
all 4486
imp 4487 89
+ 4374 17
= 3625 4489
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
imp 4488 4494
imp 4495 89
v n28
= 4497 3255
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
imp 3253 4502
imp 4503 89
imp 4504 3275
imp 4505 89
imp 4506 89
imp 4496 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
imp 3232 4515
imp 1571 4516
all 4517
all 4518
* 51 4071
s 4520
= 7 4521
imp 4522 89
all 4523
imp 4524 89
* 1 4521
+ 4526 5
= 3724 4527
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
imp 4525 4532
imp 4533 89
imp 4534 104
imp 3302 4535
imp 4519 4536
imp 3219 4537
all 4538
all 4539
all 4540
all 4541
all 4542
= 169 4433
imp 4544 89
all 4545
imp 4546 89
+ 4438 17
= 3672 4548
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
imp 4547 4553
imp 4554 89
imp 4555 3278
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
imp 3232 4563
imp 1571 4564
all 4565
all 4566
* 51 3724
s 4568
= 7 4569
imp 4570 89
all 4571
imp 4572 89
* 1 4569
+ 4574 5
= 3515 4575
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
imp 4573 4580
imp 4581 89
imp 4582 104
imp 3302 4583
imp 4567 4584
imp 3219 4585
all 4586
all 4587
all 4588
all 4589
all 4590
all 4591
= 4497 3240
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
imp 3238 4597
imp 4598 89
imp 4599 3278
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 3232 4607
imp 1571 4608
all 4609
all 4610
= 3522 3310
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
imp 3308 4616
imp 4617 89
imp 4618 104
imp 3302 4619
imp 4611 4620
imp 3219 4621
all 4622
all 4623
all 4624
all 4625
all 4626
all 4627
all 4628
spec 3329 1316 3362
spec 4629 403 4630
spec 4592 2323 4631
spec 4543 374 4632
spec 4484 432 4633
spec 4419 327 4634
spec 4351 344 4635
spec 4270 127 4636
spec 4189 17 4637
mp 4105 4638 3362
mp 4101 4639 3362
mp 4040 4640 3362
mp 3903 4641 3362
refl 127
law 4643
subst 4025 127 17 4642 4644
refl 17
law 4646
subst 4024 17 127 4645 4647
= 1 642
= 2902 3058
imp 4650 89
all 4651
imp 4652 89
+ 3063 327
= 17 4654
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
imp 4653 4659
imp 4660 89
* 326 374
s 4662
= 169 4663
imp 4664 89
all 4665
imp 4666 89
* 1 4663
+ 4668 17
= 2323 4669
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
imp 4667 4674
imp 4675 89
imp 4676 3176
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
imp 4684 568
imp 4685 89
imp 4686 89
imp 325 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
imp 3142 4695
all 4696
imp 4697 89
imp 4661 4698
imp 4699 89
imp 4700 89
imp 305 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
= 7 4171
imp 4710 89
all 4711
imp 4712 89
+ 4176 5
= 358 4714
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
imp 4713 4719
imp 4720 89
= 2553 3058
imp 4722 89
all 4723
imp 4724 89
+ 3063 334
= 17 4726
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
imp 4725 4731
imp 4732 89
* 326 2323
s 4734
= 169 4735
imp 4736 89
all 4737
imp 4738 89
* 1 4735
+ 4740 17
= 2564 4741
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
imp 4739 4746
imp 4747 89
imp 4748 3176
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 4756 568
imp 4757 89
imp 4758 89
imp 325 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 3142 4767
all 4768
imp 4769 89
imp 4733 4770
imp 4771 89
imp 4772 89
imp 305 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
= 642 1
imp 4781 4782
imp 4721 4783
= 7 4252
imp 4785 89
all 4786
imp 4787 89
+ 4257 5
= 1359 4789
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
imp 4788 4794
imp 4795 89
* 326 2564
s 4797
= 169 4798
imp 4799 89
all 4800
imp 4801 89
* 1 4798
+ 4803 17
= 2315 4804
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
imp 4802 4809
imp 4810 89
imp 4811 3176
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
imp 4819 568
imp 4820 89
imp 4821 89
imp 325 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 3142 4830
all 4831
imp 4832 89
imp 3138 4833
imp 4834 89
imp 4835 89
imp 305 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 4844 104
imp 4796 4845
all 4846
= 432 3017
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
imp 3015 4852
imp 4853 89
= 2724 2894
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
imp 2892 4859
imp 4860 89
imp 4861 3176
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
imp 4869 568
imp 4870 89
imp 4871 89
imp 325 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
imp 3142 4880
all 4881
imp 4882 89
imp 3138 4883
imp 4884 89
imp 4885 89
imp 305 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
imp 4894 104
imp 4854 4895
all 4896
all 4897
spec 3214 327 3362
spec 4898 344 4899
spec 4847 478 4900
spec 4784 127 4901
mp 4040 4902 3362
mp 4709 4903 3362
refl 478
law 4905
subst 4649 478 127 4904 4906
subst 4025 127 478 4907 4644
+ 642 3452
+ 642 1
= 4909 4910
spec 56 1359 3362
+ 478 3883
refl 4913
law 4914
subst 4911 3883 1359 4912 4915
subst 3887 478 127 4908 4916
subst 3887 127 17 4648 4917
subst 3887 17 1 4023 4918
imp 3634 3176
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 4927 568
imp 4928 89
imp 4929 89
imp 325 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 3142 4938
all 4939
imp 4940 89
imp 3071 4941
imp 4942 89
imp 4943 89
imp 305 4944
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
= 17 3885
imp 3564 4953
imp 4952 4954
imp 4109 4955
* 326 3625
s 4957
= 169 4958
imp 4959 89
all 4960
imp 4961 89
* 1 4958
+ 4963 17
= 3672 4964
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
imp 4962 4969
imp 4970 89
imp 4971 3176
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4979 568
imp 4980 89
imp 4981 89
imp 325 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
imp 3142 4990
all 4991
imp 4992 89
imp 3138 4993
imp 4994 89
imp 4995 89
imp 305 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 3514 3949
imp 5005 89
imp 5006 89
imp 305 5007
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
+ 1 3401
= 5 5016
imp 5015 5017
imp 5004 5018
imp 4193 5019
all 5020
= 113 2323
imp 5022 89
all 5023
imp 5024 89
* 326 3672
s 5026
= 169 5027
imp 5028 89
all 5029
imp 5030 89
* 1 5027
+ 5032 17
= 4497 5033
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
imp 5031 5038
imp 5039 89
imp 5040 2623
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
imp 5048 568
imp 5049 89
imp 5050 89
imp 325 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
imp 2288 5059
all 5060
imp 5061 89
imp 1624 5062
imp 5063 89
imp 5064 89
imp 305 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 2288 3653
all 5074
imp 5075 89
imp 1589 5076
imp 5077 89
imp 5078 89
imp 305 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
* 17 1316
+ 1 5088
= 5 5089
imp 5087 5090
imp 5073 5091
imp 5025 5092
all 5093
all 5094
spec 5095 51 3362
spec 5021 5 5096
spec 4956 1 5097
mp 4105 5098 3362
mp 3960 5099 3362
mp 3772 5100 3362
subst 3270 3884 3878 4919 5101
= 1 17
= 441 3933
imp 5104 89
all 5105
imp 5106 89
+ 3938 127
= 2564 5108
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
imp 5107 5113
imp 5114 89
imp 4952 3270
imp 4345 5116
imp 5004 104
imp 4412 5118
all 5119
= 4071 3017
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
imp 3015 5125
imp 5126 89
= 4497 2894
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
imp 2892 5132
imp 5133 89
imp 5134 3176
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
imp 5142 568
imp 5143 89
imp 5144 89
imp 325 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
all 5151
imp 5152 89
imp 3142 5153
all 5154
imp 5155 89
imp 3138 5156
imp 5157 89
imp 5158 89
imp 305 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
imp 5167 104
imp 5127 5168
all 5169
all 5170
spec 3214 2323 3362
spec 5171 374 5172
spec 5120 5 5173
spec 5117 112 5174
mp 5115 5175 3362
mp 3960 5176 3362
refl 5
law 5178
subst 5103 5 112 5177 5179
subst 3882 5 3878 5102 5180
= 2424 4252
imp 5182 89
all 5183
imp 5184 89
+ 4257 478
= 1359 5186
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
imp 5185 5191
imp 5192 89
= 7 4057
imp 5194 89
all 5195
imp 5196 89
+ 4062 5
= 2724 5198
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
imp 5197 5203
imp 5204 89
imp 5205 3275
imp 5206 89
imp 5207 89
imp 4220 5208
imp 5209 89
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
imp 4208 5216
imp 378 5217
all 5218
all 5219
= 7 4126
imp 5221 89
all 5222
imp 5223 89
+ 4131 5
= 4071 5225
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
imp 5224 5230
imp 5231 89
imp 5232 3275
imp 5233 89
imp 5234 89
imp 4293 5235
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 3483 5243
imp 2916 5244
all 5245
all 5246
s 3883
= 1302 5248
imp 5249 89
all 5250
imp 5251 89
* 1 5248
+ 5253 642
= 432 5254
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
imp 5252 5259
imp 5260 89
imp 4345 3881
imp 5261 5262
imp 5247 5263
imp 4109 5264
imp 4367 4089
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
imp 3432 5273
imp 2568 5274
all 5275
all 5276
= 169 3453
imp 5278 89
all 5279
imp 5280 89
+ 3458 17
= 403 5282
imp 5283 89
all 5284
imp 5285 89
imp 5286 89
imp 5281 5287
imp 5288 89
imp 5289 4413
imp 5277 5290
imp 4193 5291
all 5292
= 2323 3225
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
imp 3223 5298
imp 5299 89
imp 4431 4157
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
imp 5300 5308
imp 2319 5309
all 5310
all 5311
= 1316 3295
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
imp 3294 5317
imp 5318 89
imp 5319 4477
imp 5312 5320
imp 4274 5321
all 5322
all 5323
imp 4496 4238
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 3232 5332
imp 2728 5333
all 5334
all 5335
imp 5336 4536
imp 4355 5337
all 5338
all 5339
all 5340
imp 4555 4311
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
imp 3232 5349
imp 1571 5350
all 5351
all 5352
imp 5353 4584
imp 3219 5354
all 5355
all 5356
all 5357
all 5358
* 440 3672
s 5360
= 169 5361
imp 5362 89
all 5363
imp 5364 89
* 1 5361
+ 5366 17
= 4497 5367
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
imp 5365 5372
imp 5373 89
= 3625 3255
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
imp 3253 5379
imp 5380 89
imp 5381 3275
imp 5382 89
imp 5383 89
imp 5374 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
imp 3232 5392
imp 1571 5393
all 5394
all 5395
* 51 3515
s 5397
= 7 5398
imp 5399 89
all 5400
imp 5401 89
* 1 5398
+ 5403 5
= 3522 5404
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
imp 5402 5409
imp 5410 89
imp 5411 104
imp 3302 5412
imp 5396 5413
imp 3219 5414
all 5415
all 5416
all 5417
all 5418
all 5419
* 440 4497
s 5421
= 169 5422
imp 5423 89
all 5424
imp 5425 89
v n29
* 1 5422
+ 5428 17
= 5427 5429
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
imp 5426 5434
imp 5435 89
imp 5436 3278
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
all 5442
imp 5443 89
imp 3232 5444
imp 1571 5445
all 5446
all 5447
* 51 3522
s 5449
= 7 5450
imp 5451 89
all 5452
imp 5453 89
* 1 5450
+ 5455 5
= 3573 5456
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
imp 5454 5461
imp 5462 89
imp 5463 104
imp 3302 5464
imp 5448 5465
imp 3219 5466
all 5467
all 5468
all 5469
all 5470
all 5471
all 5472
v n30
= 5474 3240
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
imp 3238 5479
imp 5480 89
imp 5481 3278
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
imp 3232 5489
imp 1571 5490
all 5491
all 5492
= 3625 3310
imp 5494 89
all 5495
imp 5496 89
imp 5497 89
imp 3308 5498
imp 5499 89
imp 5500 104
imp 3302 5501
imp 5493 5502
imp 3219 5503
all 5504
all 5505
all 5506
all 5507
all 5508
all 5509
all 5510
spec 3329 2323 3362
spec 5511 374 5512
spec 5473 1316 5513
spec 5420 403 5514
spec 5359 432 5515
spec 5341 358 5516
spec 5324 334 5517
spec 5293 316 5518
spec 5265 112 5519
mp 4105 5520 3362
mp 5220 5521 3362
mp 5193 5522 3362
mp 5115 5523 3362
subst 3881 112 3878 5181 5524
imp 4733 4833
imp 5526 89
imp 5527 89
imp 305 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
imp 5533 89
all 5534
imp 5535 89
= 7 5248
imp 5537 89
all 5538
imp 5539 89
+ 5253 5
= 432 5541
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
imp 5540 5546
imp 5547 89
= 2304 3058
imp 5549 89
all 5550
imp 5551 89
+ 3063 358
= 17 5553
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
imp 5552 5558
imp 5559 89
* 326 2315
s 5561
= 169 5562
imp 5563 89
all 5564
imp 5565 89
* 1 5562
+ 5567 17
= 2724 5568
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
imp 5566 5573
imp 5574 89
imp 5575 3176
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
imp 5583 568
imp 5584 89
imp 5585 89
imp 325 5586
imp 5587 89
imp 5588 89
all 5589
imp 5590 89
imp 5591 89
all 5592
imp 5593 89
imp 3142 5594
all 5595
imp 5596 89
imp 5560 5597
imp 5598 89
imp 5599 89
imp 305 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
all 5606
imp 5607 89
imp 5608 3880
imp 5548 5609
* 326 2724
s 5611
= 169 5612
imp 5613 89
all 5614
imp 5615 89
* 1 5612
+ 5617 17
= 4071 5618
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
imp 5616 5623
imp 5624 89
imp 5625 3176
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
imp 5633 568
imp 5634 89
imp 5635 89
imp 325 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
imp 5641 89
all 5642
imp 5643 89
imp 3142 5644
all 5645
imp 5646 89
imp 3138 5647
imp 5648 89
imp 5649 89
imp 305 5650
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
imp 5658 104
imp 3466 5659
all 5660
= 1316 3017
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
imp 3015 5666
imp 5667 89
= 3724 2894
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
imp 2892 5673
imp 5674 89
imp 5675 3176
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 5683 568
imp 5684 89
imp 5685 89
imp 325 5686
imp 5687 89
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
imp 3142 5694
all 5695
imp 5696 89
imp 3138 5697
imp 5698 89
imp 5699 89
imp 305 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 5708 104
imp 5668 5709
all 5710
all 5711
spec 3214 358 3362
spec 5712 334 5713
spec 5661 642 5714
spec 5610 316 5715
mp 5193 5716 3362
mp 5536 5717 3362
subst 3880 316 3878 5525 5718
mp 3879 3362 5719
intro 5720
gen 5721
mp 3774 3877 5722
intro 5723
dne 5724
mp 3723 3362 5725
intro 5726
gen 5727
mp 3566 3721 5728
intro 5729
dne 5730
mp 3502 3362 5731
intro 5732
gen 5733
mp 3468 3500 5734
intro 5735
dne 5736
mp 3451 3362 5737
intro 5738
gen 5739
mp 3417 3449 5740
intro 5741
dne 5742
mp 3400 3362 5743
intro 5744
gen 5745
mp 3381 3398 5746
intro 5747
dne 5748
mp 3367 3362 5749
intro 5750
gen 5751
mp 3347 3365 5752
intro 5753
dne 5754
intro 5755
intro 5756
intro 5757
intro 5758
intro 5759
intro 5760
gen 5761
gen 5762
gen 5763
gen 5764
gen 5765
gen 5766
gen 5767
gen 5768
gen 5769
gen 5770
gen 5771
gen 5772
intro 5773
= 169 4171
imp 5775 89
all 5776
imp 5777 89
+ 4176 17
= 358 5779
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
imp 5778 5784
imp 5785 89
= 0 3263
imp 5787 89
all 5788
imp 5789 89
= 112 5
imp 5790 5791
imp 5790 89
= 112 1
imp 5793 5794
imp 5795 89
imp 5792 5796
imp 5797 89
imp 5798 89
imp 3317 5799
imp 5800 89
imp 5801 89
imp 5786 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
all 5808
= 231 478
imp 5810 89
all 5811
imp 5812 89
* 51 127
s 5814
= 7 5815
imp 5816 89
all 5817
imp 5818 89
* 1 5815
+ 5820 5
= 316 5821
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
imp 5819 5826
imp 5827 89
= 7 4027
imp 5829 89
all 5830
imp 5831 89
+ 4032 5
= 334 5833
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
imp 5832 5838
imp 5839 89
imp 5790 37
imp 5793 3270
imp 5842 89
imp 5841 5843
imp 5844 89
imp 5845 89
imp 5840 5846
imp 5847 89
imp 5848 89
imp 4265 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
imp 5828 5857
imp 5813 5858
spec 3289 0 3362
spec 5859 5 5860
mp 3219 5861 3362
mp 3302 5862 3362
= 112 17
= 477 4171
imp 5865 89
all 5866
imp 5867 89
+ 4176 112
= 358 5869
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
imp 5868 5874
imp 5875 89
= 477 4252
imp 5877 89
all 5878
imp 5879 89
+ 4257 112
= 1359 5881
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
imp 5880 5886
imp 5887 89
imp 4796 3270
imp 5888 5889
= 169 5248
imp 5891 89
all 5892
imp 5893 89
+ 5253 17
= 432 5895
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
imp 5894 5900
imp 5901 89
imp 5548 104
imp 5902 5903
all 5904
* 237 432
s 5906
= 169 5907
imp 5908 89
all 5909
imp 5910 89
* 1 5907
+ 5912 17
= 403 5913
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
imp 5911 5918
imp 5919 89
= 7 5907
imp 5921 89
all 5922
imp 5923 89
+ 5912 5
= 403 5925
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
imp 5924 5930
imp 5931 89
imp 5932 104
imp 5920 5933
all 5934
all 5935
= 1316 318
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
imp 315 5941
imp 5942 89
= 1316 1043
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
imp 1042 5948
imp 5949 89
imp 5950 104
imp 5943 5951
all 5952
all 5953
all 5954
spec 1056 334 3362
spec 5955 327 5956
spec 5936 0 5957
spec 5905 5 5958
spec 5890 17 5959
mp 5786 5960 3362
mp 5876 5961 3362
+ 0 0
= 0 5963
spec 5788 0 3362
= 1 5963
add0 0
law 5967
refl 5963
law 5969
subst 5966 5963 0 5968 5970
mp 5964 5965 5971
intro 5972
mp 5790 3362 5973
subst 3882 5 17 5962 5974
intro 5975
mp 5795 3362 3362
intro 5977
intro 5978
mp 5797 3362 5979
intro 5980
dne 5981
mp 5795 5976 5982
intro 5983
mp 5792 3362 3362
intro 5985
intro 5986
mp 5797 3362 5987
intro 5988
dne 5989
mp 5792 5984 5990
intro 5991
mp 5798 3362 3362
intro 5993
intro 5994
mp 5800 3362 5995
intro 5996
dne 5997
mp 5798 5992 5998
intro 5999
mp 3317 3362 3362
intro 6001
intro 6002
mp 5800 3362 6003
intro 6004
dne 6005
mp 3317 6000 6006
intro 6007
mp 5801 3362 3362
intro 6009
intro 6010
mp 5803 3362 6011
intro 6012
dne 6013
mp 5801 6008 6014
intro 6015
mp 5786 3362 3362
intro 6017
intro 6018
mp 5803 3362 6019
intro 6020
dne 6021
mp 5786 6016 6022
intro 6023
mp 5804 6024 3362
mp 5864 3362 6025
intro 6026
gen 6027
mp 5806 3362 6028
intro 6029
dne 6030
mp 37 3362 6031
intro 6032
gen 6033
mp 5809 5863 6034
intro 6035
dne 6036
intro 6037
intro 6038
intro 6039
intro 6040
gen 6041
gen 6042
gen 6043
gen 6044
gen 6045
gen 6046
gen 6047
gen 6048
gen 6049
mp 3330 5774 6050
intro 6051
imp 2303 3176
imp 6053 89
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
imp 6060 568
imp 6061 89
imp 6062 89
imp 325 6063
imp 6064 89
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
all 6069
imp 6070 89
imp 309 6071
all 6072
imp 6073 89
imp 1469 6074
imp 6075 89
imp 6076 89
imp 305 6077
imp 6078 89
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
all 6083
imp 6084 89
* 51 642
s 6086
= 169 6087
imp 6088 89
all 6089
imp 6090 89
* 1 6087
+ 6092 17
= 344 6093
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
imp 6091 6098
imp 6099 89
imp 3107 538
imp 6101 89
imp 6102 89
imp 6100 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
= 112 8
imp 6112 89
imp 6111 6113
imp 6114 89
imp 6115 89
imp 6085 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
all 6122
imp 2552 3176
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
imp 6131 568
imp 6132 89
imp 6133 89
imp 325 6134
imp 6135 89
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
all 6140
imp 6141 89
imp 3142 6142
all 6143
imp 6144 89
imp 3514 6145
imp 6146 89
imp 6147 89
imp 305 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
imp 2712 3176
imp 6157 89
imp 6158 89
all 6159
imp 6160 89
imp 6161 89
all 6162
imp 6163 89
imp 6164 568
imp 6165 89
imp 6166 89
imp 325 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
imp 309 6175
all 6176
imp 6177 89
imp 1469 6178
imp 6179 89
imp 6180 89
imp 305 6181
imp 6182 89
imp 6183 89
all 6184
imp 6185 89
imp 6186 89
all 6187
imp 6188 89
= 169 3304
imp 6190 89
all 6191
imp 6192 89
+ 3309 17
= 327 6194
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
imp 6193 6199
imp 6200 89
imp 6201 6103
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
all 6207
imp 6208 89
imp 6209 2869
imp 6210 89
imp 6211 89
imp 6189 6212
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
imp 6156 6220
imp 2667 6071
all 6222
imp 6223 89
imp 1555 6224
imp 6225 89
imp 6226 89
imp 305 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
* 326 403
s 6236
= 169 6237
imp 6238 89
all 6239
imp 6240 89
* 1 6237
+ 6242 17
= 1316 6243
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
imp 6241 6248
imp 6249 89
imp 6250 3176
imp 6251 89
imp 6252 89
all 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 6258 568
imp 6259 89
imp 6260 89
imp 325 6261
imp 6262 89
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
imp 2697 6269
all 6270
imp 6271 89
imp 2693 6272
imp 6273 89
imp 6274 89
imp 305 6275
imp 6276 89
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
* 479 327
s 6284
= 169 6285
imp 6286 89
all 6287
imp 6288 89
* 1 6285
+ 6290 17
= 334 6291
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
imp 6289 6296
imp 6297 89
= 361 478
imp 6299 89
all 6300
imp 6301 89
imp 6302 191
= 1309 51
imp 6304 89
all 6305
imp 6306 89
= 1314 51
imp 3083 2835
imp 6309 89
imp 6310 89
imp 6308 6311
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
all 6323
imp 6324 89
imp 6307 6325
imp 6326 89
imp 6303 6327
imp 6328 89
imp 6329 538
imp 6330 89
imp 6331 89
imp 6298 6332
imp 6333 89
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
all 6338
imp 6339 89
imp 6340 2869
imp 6341 89
imp 6342 89
imp 6283 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
all 6349
imp 6350 89
imp 6235 6351
all 6352
imp 2712 2623
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
all 6359
imp 6360 89
imp 6361 568
imp 6362 89
imp 6363 89
imp 325 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
imp 6369 89
all 6370
imp 6371 89
imp 2667 6372
all 6373
imp 6374 89
imp 1555 6375
imp 6376 89
imp 6377 89
imp 305 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
* 326 1316
s 6387
= 169 6388
imp 6389 89
all 6390
imp 6391 89
* 1 6388
+ 6393 17
= 374 6394
imp 6395 89
all 6396
imp 6397 89
imp 6398 89
imp 6392 6399
imp 6400 89
imp 6401 2783
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
imp 6406 89
all 6407
imp 6408 89
imp 6409 568
imp 6410 89
imp 6411 89
imp 325 6412
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
imp 2697 6420
all 6421
imp 6422 89
imp 2693 6423
imp 6424 89
imp 6425 89
imp 305 6426
imp 6427 89
imp 6428 89
all 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
* 479 334
s 6435
= 169 6436
imp 6437 89
all 6438
imp 6439 89
* 1 6436
+ 6441 17
= 358 6442
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
imp 6440 6447
imp 6448 89
imp 6449 2859
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
imp 6457 2869
imp 6458 89
imp 6459 89
imp 6434 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
imp 6386 6468
all 6469
all 6470
= 1316 2545
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
imp 2543 6476
imp 6477 89
imp 6478 2623
imp 6479 89
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
imp 6486 568
imp 6487 89
imp 6488 89
imp 325 6489
imp 6490 89
imp 6491 89
all 6492
imp 6493 89
imp 6494 89
all 6495
imp 6496 89
imp 2667 6497
all 6498
imp 6499 89
imp 1555 6500
imp 6501 89
imp 6502 89
imp 305 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
all 6509
imp 6510 89
= 2323 2705
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
imp 2703 6516
imp 6517 89
imp 6518 2783
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
all 6524
imp 6525 89
imp 6526 568
imp 6527 89
imp 6528 89
imp 325 6529
imp 6530 89
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
imp 2697 6537
all 6538
imp 6539 89
imp 2693 6540
imp 6541 89
imp 6542 89
imp 305 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
= 1359 2824
imp 6552 89
all 6553
imp 6554 89
imp 6555 89
imp 2822 6556
imp 6557 89
imp 6558 2859
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
imp 6566 2869
imp 6567 89
imp 6568 89
imp 6551 6569
imp 6570 89
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
all 6575
imp 6576 89
imp 6511 6577
all 6578
all 6579
all 6580
spec 2885 112 3362
spec 6581 17 6582
spec 6471 51 6583
spec 6353 0 6584
spec 6221 5 6585
mp 3209 6586 3362
= 13 112
imp 1528 6178
imp 6589 89
imp 6590 89
imp 305 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
imp 6599 191
imp 6250 2971
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
all 6606
imp 6607 89
imp 6608 568
imp 6609 89
imp 6610 89
imp 325 6611
imp 6612 89
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
imp 309 6619
all 6620
imp 6621 89
imp 1528 6622
imp 6623 89
imp 6624 89
imp 305 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
imp 6633 191
all 6634
= 374 2894
imp 6636 89
all 6637
imp 6638 89
imp 6639 89
imp 2892 6640
imp 6641 89
imp 6642 2971
imp 6643 89
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
all 6648
imp 6649 89
imp 6650 568
imp 6651 89
imp 6652 89
imp 325 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
imp 309 6661
all 6662
imp 6663 89
imp 1528 6664
imp 6665 89
imp 6666 89
imp 305 6667
imp 6668 89
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
imp 6675 191
all 6676
all 6677
spec 3008 316 3362
spec 6678 127 6679
spec 6635 51 6680
spec 6600 5 6681
mp 6085 6682 3362
subst 5103 5 0 6683 5179
= 2 112
= 477 3026
imp 6686 89
all 6687
imp 6688 89
+ 3031 112
= 478 6690
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
imp 6689 6695
imp 6696 89
imp 6201 3112
imp 6698 89
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
all 6703
imp 6704 89
imp 6705 104
imp 3345 6706
= 7 6087
imp 6708 89
all 6709
imp 6710 89
+ 6092 5
= 344 6712
imp 6713 89
all 6714
imp 6715 89
imp 6716 89
imp 6711 6717
imp 6718 89
= 169 4027
imp 6720 89
all 6721
imp 6722 89
+ 4032 17
= 334 6724
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
imp 6723 6729
imp 6730 89
imp 6731 3112
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
imp 6739 104
imp 6719 6740
all 6741
= 327 3017
imp 6743 89
all 6744
imp 6745 89
imp 6746 89
imp 3015 6747
imp 6748 89
= 358 3032
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
imp 3030 6754
imp 6755 89
imp 6756 3112
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
imp 6764 104
imp 6749 6765
all 6766
all 6767
spec 3125 316 3362
spec 6768 127 6769
spec 6742 1 6770
spec 6707 17 6771
mp 6697 6772 3362
mp 6111 6773 3362
subst 3888 1 17 6774 4022
spec 3 17 3362
subst 6685 17 1 6775 6776
subst 6588 0 5 6684 6777
subst 3882 8 17 6778 3362
intro 6779
mp 6112 3362 3362
intro 6781
intro 6782
mp 6114 3362 6783
intro 6784
dne 6785
mp 6112 6780 6786
intro 6787
mp 6111 3362 3362
intro 6789
intro 6790
mp 6114 3362 6791
intro 6792
dne 6793
mp 6111 6788 6794
intro 6795
mp 6115 3362 3362
intro 6797
intro 6798
mp 6117 3362 6799
intro 6800
dne 6801
mp 6115 6796 6802
intro 6803
mp 6085 3362 3362
intro 6805
intro 6806
mp 6117 3362 6807
intro 6808
dne 6809
mp 6085 6804 6810
intro 6811
mp 6118 6812 3362
mp 5864 3362 6813
intro 6814
gen 6815
mp 6120 3362 6816
intro 6817
dne 6818
mp 37 3362 6819
intro 6820
gen 6821
mp 6123 6587 6822
intro 6823
dne 6824
intro 6825
intro 6826
gen 6827
gen 6828
gen 6829
gen 6830
mp 3215 6052 6831
intro 6832
= 64 112
= 477 3332
imp 6835 89
all 6836
imp 6837 89
+ 3337 112
= 642 6839
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
imp 6838 6844
imp 6845 89
imp 3345 3270
imp 6846 6847
imp 6719 104
imp 6100 6849
all 6850
* 237 344
s 6852
= 169 6853
imp 6854 89
all 6855
imp 6856 89
* 1 6853
+ 6858 17
= 327 6859
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
imp 6857 6864
imp 6865 89
= 7 6853
imp 6867 89
all 6868
imp 6869 89
+ 6858 5
= 327 6871
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
imp 6870 6876
imp 6877 89
imp 6878 104
imp 6866 6879
all 6880
all 6881
= 334 318
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
imp 315 6887
imp 6888 89
= 334 1043
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
imp 1042 6894
imp 6895 89
imp 6896 104
imp 6889 6897
all 6898
all 6899
all 6900
spec 1056 316 3362
spec 6901 127 6902
spec 6882 0 6903
spec 6851 5 6904
spec 6848 17 6905
mp 3039 6906 3362
mp 6697 6907 3362
subst 5103 5 17 6908 5179
= 739 112
imp 3043 1430
imp 3083 1490
imp 6912 89
imp 6913 89
imp 3049 6914
imp 6915 89
imp 6916 89
all 6917
imp 6918 89
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
all 6926
imp 6927 89
imp 3048 6928
imp 6929 89
imp 6911 6930
imp 6931 89
imp 3043 1660
imp 1481 1732
imp 6934 89
imp 6935 89
imp 3083 6936
imp 6937 89
imp 6938 89
imp 3049 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
all 6948
imp 6949 89
imp 6950 89
all 6951
imp 6952 89
imp 3048 6953
imp 6954 89
imp 6933 6955
imp 6956 89
imp 3107 104
imp 6957 6958
all 6959
= 361 112
imp 6961 89
all 6962
imp 6963 89
imp 6964 1660
= 113 51
imp 6966 89
all 6967
imp 6968 89
= 1955 51
imp 3083 2007
imp 6971 89
imp 6972 89
imp 6970 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
all 6985
imp 6986 89
imp 6969 6987
imp 6988 89
imp 6965 6989
imp 6990 89
imp 6964 191
imp 3083 2032
imp 6993 89
imp 6994 89
imp 6970 6995
imp 6996 89
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
all 7001
imp 7002 89
imp 7003 89
all 7004
imp 7005 89
imp 7006 89
all 7007
imp 7008 89
imp 6969 7009
imp 7010 89
imp 6992 7011
imp 7012 89
imp 7013 104
imp 6991 7014
all 7015
all 7016
spec 2058 51 3362
spec 7017 0 7018
spec 6960 1 7019
spec 6959 51 7020
mp 3107 7021 3362
spec 1511 51 3362
mp 6932 7022 7023
subst 3888 1 51 7024 4022
spec 53 17 3362
subst 6910 51 1 7025 7026
subst 6834 17 5 6909 7027
subst 3882 59 17 7028 3362
intro 7029
mp 3108 3362 3362
intro 7031
intro 7032
mp 3110 3362 7033
intro 7034
dne 7035
mp 3108 7030 7036
intro 7037
mp 3107 3362 3362
intro 7039
intro 7040
mp 3110 3362 7041
intro 7042
dne 7043
mp 3107 7038 7044
intro 7045
mp 3111 3362 3362
intro 7047
intro 7048
mp 3113 3362 7049
intro 7050
dne 7051
mp 3111 7046 7052
intro 7053
mp 3039 3362 3362
intro 7055
intro 7056
mp 3113 3362 7057
intro 7058
dne 7059
mp 3039 7054 7060
intro 7061
mp 3114 7062 3362
mp 5864 3362 7063
intro 7064
gen 7065
mp 3116 3362 7066
intro 7067
dne 7068
mp 37 3362 7069
intro 7070
gen 7071
mp 3119 3362 7072
intro 7073
dne 7074
intro 7075
intro 7076
gen 7077
gen 7078
gen 7079
gen 7080
mp 3126 6833 7081
intro 7082
= 17 0
* 51 17
s 7085
= 441 7086
imp 7087 89
all 7088
imp 7089 89
* 1 7086
+ 7091 127
= 112 7092
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
imp 7090 7097
imp 7098 89
= 7 7086
imp 7100 89
all 7101
imp 7102 89
+ 7091 5
= 112 7104
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
imp 7103 7109
imp 7110 89
imp 7111 5794
imp 7099 7112
imp 3024 104
imp 3302 7114
all 7115
= 478 318
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
imp 315 7121
imp 7122 89
= 478 1043
imp 7124 89
all 7125
imp 7126 89
imp 7127 89
imp 1042 7128
imp 7129 89
imp 7130 104
imp 7123 7131
all 7132
all 7133
all 7134
spec 1056 5 3362
spec 7135 1 7136
spec 1054 0 7137
spec 7116 17 7138
spec 7113 0 7139
mp 1528 7140 3362
mp 305 7141 3362
intro 7142
mp 2992 3362 3362
intro 7144
intro 7145
mp 2994 3362 7146
intro 7147
dne 7148
mp 2992 7143 7149
intro 7150
mp 1528 3362 3362
intro 7152
intro 7153
mp 2994 3362 7154
intro 7155
dne 7156
mp 1528 7151 7157
intro 7158
mp 2995 3362 3362
intro 7160
intro 7161
mp 2997 3362 7162
intro 7163
dne 7164
mp 2995 7159 7165
intro 7166
mp 305 3362 3362
intro 7168
intro 7169
mp 2997 3362 7170
intro 7171
dne 7172
mp 305 7167 7173
intro 7174
mp 2998 7175 3362
mp 7084 3362 7176
intro 7177
gen 7178
mp 3000 3362 7179
intro 7180
dne 7181
mp 1660 3362 7182
intro 7183
gen 7184
mp 3003 3362 7185
intro 7186
dne 7187
intro 7188
gen 7189
gen 7190
gen 7191
gen 7192
mp 3009 7083 7193
intro 7194
= 7 344
imp 7196 89
all 7197
imp 7198 89
+ 1324 1
= 7200 316
imp 7201 89
all 7202
imp 7203 89
imp 7204 191
= 352 432
imp 7206 89
all 7207
imp 7208 89
= 357 374
= 169 4071
imp 7211 89
all 7212
imp 7213 89
imp 7214 398
all 7215
all 7216
s 2315
* 7218 5
s 7219
= 402 7220
imp 7221 89
all 7222
imp 7223 89
* 1 7220
+ 7225 316
= 17 7226
imp 7227 89
all 7228
imp 7229 89
imp 7230 89
imp 7224 7231
imp 7232 89
imp 7233 89
imp 7217 7234
imp 7235 89
imp 7236 89
imp 373 7237
imp 7238 89
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
all 7243
imp 7244 89
imp 7245 515
imp 7246 89
imp 7247 89
imp 7210 7248
imp 7249 89
imp 7250 89
all 7251
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
imp 7256 89
all 7257
imp 7258 89
imp 7259 89
all 7260
imp 7261 89
imp 7209 7262
imp 7263 89
imp 7205 7264
imp 7265 89
imp 7266 538
imp 7267 89
imp 7268 89
imp 6250 7269
imp 7270 89
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
imp 7277 568
imp 7278 89
imp 7279 89
imp 325 7280
imp 7281 89
imp 7282 89
all 7283
imp 7284 89
imp 7285 89
all 7286
imp 7287 89
imp 7199 7288
all 7289
imp 7290 89
imp 658 7291
imp 7292 89
imp 7293 89
imp 305 7294
imp 7295 89
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
all 7300
imp 7301 89
* 643 327
s 7303
= 169 7304
imp 7305 89
all 7306
imp 7307 89
* 1 7304
+ 7309 17
= 334 7310
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
imp 7308 7315
imp 7316 89
= 346 642
imp 7318 89
all 7319
imp 7320 89
imp 7321 191
= 4910 344
imp 7323 89
all 7324
imp 7325 89
+ 334 112
= 7327 358
= 441 1326
imp 7329 89
all 7330
imp 7331 89
+ 1331 127
= 17 7333
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
imp 7332 7338
imp 7339 89
imp 7340 89
imp 1323 7341
imp 7342 89
imp 7343 89
imp 373 7344
imp 7345 89
imp 7346 89
all 7347
imp 7348 89
imp 7349 89
all 7350
imp 7351 89
imp 7352 512
imp 7353 89
imp 7354 89
imp 431 7355
imp 7356 89
imp 7357 89
imp 7328 7358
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
imp 7326 7372
imp 7373 89
imp 7322 7374
imp 7375 89
imp 7376 538
imp 7377 89
imp 7378 89
imp 7317 7379
imp 7380 89
imp 7381 89
all 7382
imp 7383 89
imp 7384 89
all 7385
imp 7386 89
imp 7387 6113
imp 7388 89
imp 7389 89
imp 7302 7390
imp 7391 89
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
= 7 327
imp 7399 89
all 7400
imp 7401 89
+ 404 1
= 7403 316
imp 7404 89
all 7405
imp 7406 89
imp 7407 191
= 352 403
imp 7409 89
all 7410
imp 7411 89
= 357 2323
= 169 3724
imp 7414 89
all 7415
imp 7416 89
imp 7417 398
all 7418
all 7419
s 2724
* 7421 5
s 7422
= 402 7423
imp 7424 89
all 7425
imp 7426 89
* 1 7423
+ 7428 316
= 17 7429
imp 7430 89
all 7431
imp 7432 89
imp 7433 89
imp 7427 7434
imp 7435 89
imp 7436 89
imp 7420 7437
imp 7438 89
imp 7439 89
imp 373 7440
imp 7441 89
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
imp 7448 515
imp 7449 89
imp 7450 89
imp 7413 7451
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
imp 7412 7465
imp 7466 89
imp 7408 7467
imp 7468 89
imp 7469 538
imp 7470 89
imp 7471 89
imp 6401 7472
imp 7473 89
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
imp 7480 568
imp 7481 89
imp 7482 89
imp 325 7483
imp 7484 89
imp 7485 89
all 7486
imp 7487 89
imp 7488 89
all 7489
imp 7490 89
imp 7402 7491
all 7492
imp 7493 89
imp 1289 7494
imp 7495 89
imp 7496 89
imp 305 7497
imp 7498 89
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
all 7503
imp 7504 89
* 345 334
s 7506
= 169 7507
imp 7508 89
all 7509
imp 7510 89
* 1 7507
+ 7512 17
= 358 7513
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
imp 7511 7518
imp 7519 89
= 2902 344
imp 7521 89
all 7522
imp 7523 89
imp 7524 191
+ 344 1
= 7526 327
imp 7527 89
all 7528
imp 7529 89
+ 358 112
= 7531 1359
= 441 406
imp 7533 89
all 7534
imp 7535 89
+ 411 127
= 17 7537
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
imp 7536 7542
imp 7543 89
imp 7544 89
imp 401 7545
imp 7546 89
imp 7547 89
imp 373 7548
imp 7549 89
imp 7550 89
all 7551
imp 7552 89
imp 7553 89
all 7554
imp 7555 89
imp 7556 512
imp 7557 89
imp 7558 89
imp 2947 7559
imp 7560 89
imp 7561 89
imp 7532 7562
imp 7563 89
imp 7564 89
all 7565
imp 7566 89
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
imp 7530 7576
imp 7577 89
imp 7525 7578
imp 7579 89
imp 7580 538
imp 7581 89
imp 7582 89
imp 7520 7583
imp 7584 89
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
all 7589
imp 7590 89
= 127 8
imp 7592 89
imp 7591 7593
imp 7594 89
imp 7595 89
imp 7505 7596
imp 7597 89
imp 7598 89
all 7599
imp 7600 89
imp 7601 89
all 7602
imp 7603 89
* 479 112
s 7605
= 169 7606
imp 7607 89
all 7608
imp 7609 89
* 1 7606
+ 7611 17
= 127 7612
imp 7613 89
all 7614
imp 7615 89
imp 7616 89
imp 7610 7617
imp 7618 89
s 479
* 7620 112
s 7621
= 551 7622
imp 7623 89
all 7624
imp 7625 89
* 1 7622
+ 7627 18
= 127 7628
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
imp 7626 7633
imp 7634 89
imp 7635 89
imp 7591 7636
imp 7637 89
imp 7638 89
imp 7619 7639
imp 7640 89
imp 7641 89
all 7642
imp 7643 89
imp 7644 89
all 7645
= 441 440
imp 7647 89
all 7648
imp 7649 89
spec 2668 112 3362
spec 92 237 3362
mp 7650 7651 7652
= 7 334
imp 7654 89
all 7655
imp 7656 89
+ 2920 1
= 7658 316
imp 7659 89
all 7660
imp 7661 89
imp 7662 191
= 352 1316
imp 7664 89
all 7665
imp 7666 89
= 357 2564
= 169 3515
imp 7669 89
all 7670
imp 7671 89
imp 7672 398
all 7673
all 7674
s 4071
* 7676 5
s 7677
= 402 7678
imp 7679 89
all 7680
imp 7681 89
* 1 7678
+ 7683 316
= 17 7684
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
imp 7682 7689
imp 7690 89
imp 7691 89
imp 7675 7692
imp 7693 89
imp 7694 89
imp 373 7695
imp 7696 89
imp 7697 89
all 7698
imp 7699 89
imp 7700 89
all 7701
imp 7702 89
imp 7703 515
imp 7704 89
imp 7705 89
imp 7668 7706
imp 7707 89
imp 7708 89
all 7709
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
imp 7667 7720
imp 7721 89
imp 7663 7722
imp 7723 89
imp 7724 538
imp 7725 89
imp 7726 89
imp 4676 7727
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
imp 7732 89
all 7733
imp 7734 89
imp 7735 568
imp 7736 89
imp 7737 89
imp 325 7738
imp 7739 89
imp 7740 89
all 7741
imp 7742 89
imp 7743 89
all 7744
imp 7745 89
imp 7657 7746
all 7747
imp 7748 89
imp 1992 7749
imp 7750 89
imp 7751 89
imp 305 7752
imp 7753 89
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
* 1250 358
s 7761
= 169 7762
imp 7763 89
all 7764
imp 7765 89
* 1 7762
+ 7767 17
= 1359 7768
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
imp 7766 7773
imp 7774 89
= 2553 327
imp 7776 89
all 7777
imp 7778 89
imp 7779 191
+ 327 1
= 7781 334
imp 7782 89
all 7783
imp 7784 89
+ 1359 112
= 7786 432
= 441 2922
imp 7788 89
all 7789
imp 7790 89
+ 2927 127
= 17 7792
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
imp 7791 7797
imp 7798 89
imp 7799 89
imp 2919 7800
imp 7801 89
imp 7802 89
imp 373 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
imp 7811 512
imp 7812 89
imp 7813 89
imp 2599 7814
imp 7815 89
imp 7816 89
imp 7787 7817
imp 7818 89
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
all 7823
imp 7824 89
imp 7825 89
all 7826
imp 7827 89
imp 7828 89
all 7829
imp 7830 89
imp 7785 7831
imp 7832 89
imp 7780 7833
imp 7834 89
imp 7835 538
imp 7836 89
imp 7837 89
imp 7775 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
imp 7843 89
all 7844
imp 7845 89
= 316 8
imp 7847 89
imp 7846 7848
imp 7849 89
imp 7850 89
imp 7760 7851
imp 7852 89
imp 7853 89
all 7854
imp 7855 89
imp 7856 89
all 7857
imp 7858 89
= 7 358
imp 7860 89
all 7861
imp 7862 89
+ 2572 1
= 7864 316
imp 7865 89
all 7866
imp 7867 89
imp 7868 191
= 352 374
imp 7870 89
all 7871
imp 7872 89
= 357 2315
= 169 3522
imp 7875 89
all 7876
imp 7877 89
imp 7878 398
all 7879
all 7880
s 3724
* 7882 5
s 7883
= 402 7884
imp 7885 89
all 7886
imp 7887 89
* 1 7884
+ 7889 316
= 17 7890
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
imp 7888 7895
imp 7896 89
imp 7897 89
imp 7881 7898
imp 7899 89
imp 7900 89
imp 373 7901
imp 7902 89
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
all 7907
imp 7908 89
imp 7909 515
imp 7910 89
imp 7911 89
imp 7874 7912
imp 7913 89
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
all 7921
imp 7922 89
imp 7923 89
all 7924
imp 7925 89
imp 7873 7926
imp 7927 89
imp 7869 7928
imp 7929 89
imp 7930 538
imp 7931 89
imp 7932 89
imp 4748 7933
imp 7934 89
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
imp 7941 568
imp 7942 89
imp 7943 89
imp 325 7944
imp 7945 89
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
all 7950
imp 7951 89
imp 7863 7952
all 7953
imp 7954 89
imp 1714 7955
imp 7956 89
imp 7957 89
imp 305 7958
imp 7959 89
imp 7960 89
all 7961
imp 7962 89
imp 7963 89
all 7964
imp 7965 89
* 1699 1359
s 7967
= 169 7968
imp 7969 89
all 7970
imp 7971 89
* 1 7968
+ 7973 17
= 432 7974
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
imp 7972 7979
imp 7980 89
= 2304 334
imp 7982 89
all 7983
imp 7984 89
imp 7985 191
+ 334 1
= 7987 358
imp 7988 89
all 7989
imp 7990 89
+ 432 112
= 7992 403
= 441 2574
imp 7994 89
all 7995
imp 7996 89
+ 2579 127
= 17 7998
imp 7999 89
all 8000
imp 8001 89
imp 8002 89
imp 7997 8003
imp 8004 89
imp 8005 89
imp 2571 8006
imp 8007 89
imp 8008 89
imp 373 8009
imp 8010 89
imp 8011 89
all 8012
imp 8013 89
imp 8014 89
all 8015
imp 8016 89
imp 8017 512
imp 8018 89
imp 8019 89
imp 2351 8020
imp 8021 89
imp 8022 89
imp 7993 8023
imp 8024 89
imp 8025 89
all 8026
imp 8027 89
imp 8028 89
all 8029
imp 8030 89
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
all 8035
imp 8036 89
imp 7991 8037
imp 8038 89
imp 7986 8039
imp 8040 89
imp 8041 538
imp 8042 89
imp 8043 89
imp 7981 8044
imp 8045 89
imp 8046 89
all 8047
imp 8048 89
imp 8049 89
all 8050
imp 8051 89
= 478 8
imp 8053 89
imp 8052 8054
imp 8055 89
imp 8056 89
imp 7966 8057
imp 8058 89
imp 8059 89
all 8060
imp 8061 89
imp 8062 89
all 8063
imp 8064 89
imp 1265 7749
imp 8066 89
imp 8067 89
imp 305 8068
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
imp 8073 89
all 8074
imp 8075 89
= 316 25
imp 8077 89
imp 7846 8078
imp 8079 89
imp 8080 89
imp 8076 8081
imp 8082 89
imp 8083 89
all 8084
imp 8085 89
spec 8063 5 3362
spec 8084 1 3362
= 316 298
imp 8089 89
all 8090
imp 8091 89
imp 8092 89
imp 296 8093
imp 8094 89
= 477 645
imp 8096 89
all 8097
imp 8098 89
+ 650 112
= 316 8100
imp 8101 89
all 8102
imp 8103 89
imp 8104 89
imp 8099 8105
imp 8106 89
= 344 318
imp 8108 89
all 8109
imp 8110 89
imp 8111 89
imp 315 8112
imp 8113 89
= 344 560
imp 8115 89
all 8116
imp 8117 89
imp 8118 89
imp 558 8119
imp 8120 89
imp 8121 89
imp 7277 8122
imp 8123 89
imp 8124 89
imp 8114 8125
imp 8126 89
imp 8127 89
all 8128
imp 8129 89
imp 8130 89
all 8131
imp 8132 89
imp 7199 8133
all 8134
imp 8135 89
imp 8107 8136
imp 8137 89
imp 8138 89
imp 8095 8139
imp 8140 89
imp 8141 89
all 8142
imp 8143 89
spec 7503 112 3362
= 231 3011
imp 8146 89
all 8147
imp 8148 89
+ 3016 0
= 127 8150
imp 8151 89
all 8152
imp 8153 89
imp 8154 89
imp 8149 8155
imp 8156 89
* 237 478
s 8158
= 169 8159
imp 8160 89
all 8161
imp 8162 89
* 1 8159
+ 8164 17
= 642 8165
imp 8166 89
all 8167
imp 8168 89
imp 8169 89
imp 8163 8170
imp 8171 89
* 552 478
s 8173
= 551 8174
imp 8175 89
all 8176
imp 8177 89
* 1 8174
+ 8179 18
= 642 8180
imp 8181 89
all 8182
imp 8183 89
imp 8184 89
imp 8178 8185
imp 8186 89
imp 8187 89
imp 2791 8188
imp 8189 89
imp 8190 89
imp 8172 8191
imp 8192 89
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
all 8197
imp 8198 89
imp 2697 8199
all 8200
imp 8201 89
imp 7619 8202
imp 8203 89
imp 8204 89
imp 8157 8205
imp 8206 89
spec 8142 17 3362
mp 8157 3362 3362
mp 7619 3362 3362
= 7 643
imp 8211 89
all 8212
imp 8213 89
= 7 345
imp 8215 89
all 8216
imp 8217 89
* 237 642
s 8219
= 169 8220
imp 8221 89
all 8222
imp 8223 89
* 1 8220
+ 8225 17
= 344 8226
imp 8227 89
all 8228
imp 8229 89
imp 8230 89
imp 8224 8231
imp 8232 89
* 552 642
s 8234
= 551 8235
imp 8236 89
all 8237
imp 8238 89
* 1 8235
+ 8240 18
= 344 8241
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
imp 8239 8246
imp 8247 89
imp 8248 89
imp 7277 8249
imp 8250 89
imp 8251 89
imp 8233 8252
imp 8253 89
imp 8254 89
all 8255
imp 8256 89
imp 8257 89
all 8258
imp 8259 89
imp 8218 8260
spec 8261 1 3362
= 4910 643
imp 8263 89
all 8264
imp 8265 89
= 7526 5
imp 8267 89
all 8268
imp 8269 89
imp 8270 186
imp 473 8271
= 477 5
imp 8273 89
all 8274
imp 8275 89
imp 108 8276
imp 1915 8277
all 8278
spec 125 193 3362
spec 8279 478 8280
spec 8272 479 8281
mp 2697 8282 3362
spec 102 478 3362
mp 8266 8283 8284
mp 8214 8262 8285
intro 8286
gen 8287
mp 8201 8210 8288
intro 8289
mp 8204 8209 8290
intro 8291
mp 8207 8208 8292
intro 8293
mp 8144 8145 8294
intro 8295
mp 7505 3362 8296
mp 7591 3362 3362
= 402 7622
imp 8299 89
all 8300
imp 8301 89
+ 7627 316
= 127 8303
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
imp 8302 8308
imp 8309 89
s 643
* 8311 127
s 8312
= 2424 8313
imp 8314 89
all 8315
imp 8316 89
* 1 8313
+ 8318 478
= 316 8319
imp 8320 89
all 8321
imp 8322 89
imp 8323 89
imp 8317 8324
imp 8325 89
= 7 8313
imp 8327 89
all 8328
imp 8329 89
+ 8318 5
= 316 8331
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
imp 8330 8336
imp 8337 89
imp 8338 4185
imp 8326 8339
s 345
* 8341 316
s 8342
= 169 8343
imp 8344 89
all 8345
imp 8346 89
* 1 8343
+ 8348 17
= 478 8349
imp 8350 89
all 8351
imp 8352 89
imp 8353 89
imp 8347 8354
imp 8355 89
= 7 8343
imp 8357 89
all 8358
imp 8359 89
+ 8348 5
= 478 8361
imp 8362 89
all 8363
imp 8364 89
imp 8365 89
imp 8360 8366
imp 8367 89
imp 8368 104
imp 8356 8369
all 8370
= 7 8159
imp 8372 89
all 8373
imp 8374 89
+ 8164 5
= 642 8376
imp 8377 89
all 8378
imp 8379 89
imp 8380 89
imp 8375 8381
imp 8382 89
imp 8383 104
imp 8172 8384
all 8385
all 8386
= 344 1043
imp 8388 89
all 8389
imp 8390 89
imp 8391 89
imp 1042 8392
imp 8393 89
imp 8394 104
imp 8114 8395
all 8396
all 8397
all 8398
spec 1056 112 3362
spec 8399 17 8400
spec 8387 326 8401
spec 8371 127 8402
spec 8340 8 8403
mp 8310 8404 3362
mp 7635 8405 3362
mp 7592 8298 8406
intro 8407
mp 7595 8297 8408
intro 8409
mp 7598 8088 8410
intro 8411
mp 8086 8087 8412
intro 8413
intro 8414
mp 7635 3362 3362
intro 8416
intro 8417
mp 7637 3362 8418
intro 8419
dne 8420
mp 7635 8415 8421
intro 8422
intro 8298
intro 8424
mp 7637 3362 8425
intro 8426
dne 8427
mp 7591 8423 8428
intro 8429
mp 7638 3362 3362
intro 8431
intro 8432
mp 7640 3362 8433
intro 8434
dne 8435
mp 7638 8430 8436
intro 8437
intro 8210
intro 8439
mp 7640 3362 8440
intro 8441
dne 8442
mp 7619 8438 8443
intro 8444
mp 7641 8445 3362
mp 8065 3362 8446
intro 8447
gen 8448
mp 7643 3362 8449
intro 8450
dne 8451
mp 7859 3362 8452
intro 8453
gen 8454
mp 7646 7653 8455
intro 8456
dne 8457
intro 8458
mp 2669 3362 3362
intro 8460
intro 8461
mp 2671 3362 8462
intro 8463
dne 8464
mp 2669 8459 8465
intro 8466
mp 1555 3362 3362
intro 8468
intro 8469
mp 2671 3362 8470
intro 8471
dne 8472
mp 1555 8467 8473
intro 8474
mp 2672 3362 3362
intro 8476
intro 8477
mp 2674 3362 8478
intro 8479
dne 8480
mp 2672 8475 8481
intro 8482
mp 2674 3362 7170
intro 8484
dne 8485
mp 305 8483 8486
intro 8487
mp 2675 8488 3362
mp 7604 3362 8489
intro 8490
gen 8491
mp 2677 3362 8492
intro 8493
dne 8494
mp 7398 3362 8495
intro 8496
gen 8497
mp 2680 3362 8498
intro 8499
dne 8500
intro 8501
gen 8502
gen 8503
gen 8504
gen 8505
gen 8506
mp 2886 7195 8507
intro 8508
imp 2681 89
all 8510
imp 8511 89
imp 2659 8512
all 8513
imp 3004 89
all 8515
imp 8516 89
ind 2659
spec 8515 0 3362
imp 2901 541
imp 8520 89
imp 8521 89
all 8522
imp 8523 89
imp 8524 89
all 8525
imp 8526 89
imp 8527 568
imp 8528 89
imp 8529 89
imp 325 8530
imp 8531 89
imp 8532 89
all 8533
imp 8534 89
imp 8535 89
all 8536
imp 8537 89
imp 309 8538
all 8539
imp 8540 89
imp 305 8541
imp 8542 89
imp 8543 89
imp 305 8544
imp 8545 89
imp 8546 89
all 8547
imp 8548 89
imp 8549 89
all 8550
imp 8551 89
= 1359 336
imp 8553 89
all 8554
imp 8555 89
imp 8556 89
imp 333 8557
imp 8558 89
imp 8559 541
imp 8560 89
imp 8561 89
all 8562
imp 8563 89
imp 8564 89
all 8565
imp 8566 89
imp 8567 568
imp 8568 89
imp 8569 89
imp 325 8570
imp 8571 89
imp 8572 89
all 8573
imp 8574 89
imp 8575 89
all 8576
imp 8577 89
imp 309 8578
all 8579
imp 8580 89
imp 305 8581
imp 8582 89
imp 8583 89
imp 305 8584
imp 8585 89
imp 8586 89
all 8587
imp 8588 89
imp 8589 89
all 8590
imp 8591 89
all 8592
spec 595 17 3362
spec 8593 5 8594
spec 8552 1 8595
mp 593 8519 8596
intro 8597
mp 8517 8518 8598
= 477 2494
imp 8600 89
all 8601
imp 8602 89
+ 2499 112
= 17 8604
imp 8605 89
all 8606
imp 8607 89
imp 8608 89
imp 8603 8609
imp 8610 89
imp 8611 2514
imp 8612 89
imp 8613 89
imp 305 8614
imp 8615 89
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
all 8620
imp 8621 89
imp 8622 89
all 8623
imp 8624 89
imp 2490 89
all 8626
* 440 344
s 8628
= 169 8629
imp 8630 89
all 8631
imp 8632 89
* 1 8629
+ 8634 17
= 327 8635
imp 8636 89
all 8637
imp 8638 89
imp 8639 89
imp 8633 8640
imp 8641 89
= 1302 127
imp 8643 89
all 8644
imp 8645 89
imp 8646 191
= 128 642
imp 8648 89
all 8649
imp 8650 89
= 1666 334
imp 1351 2245
imp 8653 89
imp 8654 89
imp 8652 8655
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
imp 8651 8669
imp 8670 89
imp 8647 8671
imp 8672 89
imp 8673 538
imp 8674 89
imp 8675 89
imp 8642 8676
imp 8677 89
imp 8678 89
all 8679
imp 8680 89
imp 8681 89
all 8682
imp 8683 89
imp 8684 89
all 8685
imp 8686 89
* 440 327
s 8688
= 169 8689
imp 8690 89
all 8691
imp 8692 89
* 1 8689
+ 8694 17
= 334 8695
imp 8696 89
all 8697
imp 8698 89
imp 8699 89
imp 8693 8700
imp 8701 89
imp 8702 2269
imp 8703 89
imp 8704 89
all 8705
imp 8706 89
imp 8707 89
all 8708
imp 8709 89
imp 8710 89
all 8711
imp 8712 89
all 8713
= 358 2234
imp 8715 89
all 8716
imp 8717 89
imp 8718 89
imp 2232 8719
imp 8720 89
imp 8721 2269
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
all 8732
all 8733
spec 2283 127 3362
spec 8734 112 8735
spec 8714 17 8736
spec 8687 5 8737
* 7620 5
s 8739
= 477 8740
imp 8741 89
all 8742
imp 8743 89
* 1 8740
+ 8745 112
= 17 8746
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
imp 8744 8751
imp 8752 89
imp 8214 2802
all 8754
imp 8755 89
imp 8753 8756
imp 8757 89
imp 8758 89
imp 305 8759
imp 8760 89
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
all 8765
imp 8766 89
imp 8767 89
all 8768
imp 8769 89
spec 8768 8 3362
= 402 481
imp 8772 89
all 8773
imp 8774 89
+ 486 316
= 17 8776
imp 8777 89
all 8778
imp 8779 89
imp 8780 89
imp 8775 8781
imp 8782 89
imp 8783 2805
imp 8784 89
imp 8785 89
imp 305 8786
imp 8787 89
imp 8788 89
all 8789
imp 8790 89
imp 8791 89
all 8792
imp 8793 89
s 1241
+ 8795 1
= 8796 8740
imp 8797 89
all 8798
imp 8799 89
+ 8745 1241
= 17 8801
imp 8802 89
all 8803
imp 8804 89
imp 8805 89
imp 8800 8806
imp 8807 89
imp 8808 8756
imp 8809 89
imp 8810 89
imp 305 8811
imp 8812 89
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
all 8817
imp 8818 89
imp 2867 8819
imp 8794 8820
* 8311 5
s 8822
= 2492 8823
imp 8824 89
all 8825
imp 8826 89
* 1 8823
+ 8828 599
= 17 8829
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
imp 8827 8834
imp 8835 89
imp 8218 7288
all 8837
imp 8838 89
imp 8836 8839
imp 8840 89
imp 8841 89
imp 305 8842
imp 8843 89
imp 8844 89
all 8845
imp 8846 89
imp 8847 89
all 8848
imp 8849 89
imp 7387 8850
imp 7302 8851
all 8852
imp 2288 7491
all 8854
imp 8855 89
imp 1624 8856
imp 8857 89
imp 8858 89
imp 305 8859
imp 8860 89
imp 8861 89
all 8862
imp 8863 89
imp 8864 89
all 8865
imp 8866 89
imp 2511 7491
all 8868
imp 8869 89
imp 2507 8870
imp 8871 89
imp 8872 89
imp 305 8873
imp 8874 89
imp 8875 89
all 8876
imp 8877 89
imp 8878 89
all 8879
imp 8880 89
imp 2979 8881
imp 8867 8882
all 8883
all 8884
imp 4676 2375
imp 8886 89
imp 8887 89
all 8888
imp 8889 89
imp 8890 89
all 8891
imp 8892 89
imp 8893 568
imp 8894 89
imp 8895 89
imp 325 8896
imp 8897 89
imp 8898 89
all 8899
imp 8900 89
imp 8901 89
all 8902
imp 8903 89
imp 2288 8904
all 8905
imp 8906 89
imp 1624 8907
imp 8908 89
imp 8909 89
imp 305 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
all 8916
imp 8917 89
imp 2552 2482
imp 8919 89
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
all 8924
imp 8925 89
imp 2511 8904
all 8927
imp 8928 89
imp 2507 8929
imp 8930 89
imp 8931 89
imp 305 8932
imp 8933 89
imp 8934 89
all 8935
imp 8936 89
imp 8937 89
all 8938
imp 8939 89
imp 8926 8940
imp 8918 8941
all 8942
all 8943
all 8944
= 2564 2296
imp 8946 89
all 8947
imp 8948 89
imp 8949 89
imp 2294 8950
imp 8951 89
imp 8952 2375
imp 8953 89
imp 8954 89
all 8955
imp 8956 89
imp 8957 89
all 8958
imp 8959 89
imp 8960 568
imp 8961 89
imp 8962 89
imp 325 8963
imp 8964 89
imp 8965 89
all 8966
imp 8967 89
imp 8968 89
all 8969
imp 8970 89
imp 2288 8971
all 8972
imp 8973 89
imp 1624 8974
imp 8975 89
imp 8976 89
imp 305 8977
imp 8978 89
imp 8979 89
all 8980
imp 8981 89
imp 8982 89
all 8983
imp 8984 89
= 432 2416
imp 8986 89
all 8987
imp 8988 89
imp 8989 89
imp 2414 8990
imp 8991 89
imp 8992 2482
imp 8993 89
imp 8994 89
all 8995
imp 8996 89
imp 8997 89
all 8998
imp 8999 89
imp 2511 8971
all 9001
imp 9002 89
imp 2507 9003
imp 9004 89
imp 9005 89
imp 305 9006
imp 9007 89
imp 9008 89
all 9009
imp 9010 89
imp 9011 89
all 9012
imp 9013 89
imp 9000 9014
imp 8985 9015
all 9016
all 9017
all 9018
all 9019
spec 2532 316 3362
spec 9020 127 9021
spec 8945 112 9022
spec 8885 17 9023
spec 8853 5 9024
spec 8821 1 9025
mp 2408 9026 3362
mp 2490 9027 3362
mp 2525 8771 9028
intro 9029
mp 8770 3362 9030
intro 9031
gen 9032
mp 8627 8738 9033
intro 9034
dne 9035
mp 8625 3362 9036
intro 9037
gen 9038
mp 2658 3362 9039
intro 9040
dne 9041
intro 9042
gen 9043
mp 8514 8599 9044
gen 9045
gen 9046
gen 9047
mp 2663 8509 9048
intro 9049
s 1870
+ 9051 1
= 9052 8740
imp 9053 89
all 9054
imp 9055 89
+ 8745 1870
= 17 9057
imp 9058 89
all 9059
imp 9060 89
imp 9061 89
imp 9056 9062
imp 9063 89
imp 9064 8756
imp 9065 89
imp 9066 89
imp 305 9067
imp 9068 89
imp 9069 89
all 9070
imp 9071 89
imp 9072 89
all 9073
imp 9074 89
+ 478 316
s 9076
+ 9077 1
= 9078 8823
imp 9079 89
all 9080
imp 9081 89
+ 8828 9076
= 17 9083
imp 9084 89
all 9085
imp 9086 89
imp 9087 89
imp 9082 9088
imp 9089 89
imp 9090 8839
imp 9091 89
imp 9092 89
imp 305 9093
imp 9094 89
imp 9095 89
all 9096
imp 9097 89
imp 9098 89
all 9099
imp 9100 89
= 169 1250
imp 9102 89
all 9103
imp 9104 89
imp 3232 279
imp 9105 9106
all 9107
all 9108
imp 9109 89
imp 9090 9110
imp 9111 89
imp 9112 89
all 9113
imp 9114 89
imp 9115 89
all 9116
* 8341 5
s 9118
= 477 9119
imp 9120 89
all 9121
imp 9122 89
* 1 9119
+ 9124 112
= 17 9125
imp 9126 89
all 9127
imp 9128 89
imp 9129 89
imp 9123 9130
imp 9131 89
= 169 1699
imp 9133 89
all 9134
imp 9135 89
imp 957 279
imp 9136 9137
all 9138
all 9139
imp 9140 89
imp 9132 9141
imp 9142 89
imp 9143 89
all 9144
imp 9145 89
imp 9146 89
all 9147
imp 9148 89
+ 112 17
= 327 1116
imp 9151 89
all 9152
imp 9153 89
imp 9154 89
imp 1114 9155
imp 9156 89
imp 9157 279
imp 1108 9158
all 9159
all 9160
imp 9161 89
imp 1104 9162
imp 9163 89
imp 9164 89
all 9165
imp 9166 89
imp 9167 89
all 9168
imp 9169 89
all 9170
all 9171
spec 1139 5 3362
spec 9172 1 9173
spec 1137 440 9174
spec 9149 9150 9175
+ 642 478
s 9177
+ 9178 1
= 9179 9119
imp 9180 89
all 9181
imp 9182 89
+ 9124 9177
= 17 9184
imp 9185 89
all 9186
imp 9187 89
imp 9188 89
imp 9183 9189
imp 9190 89
= 7 1250
imp 9192 89
all 9193
imp 9194 89
imp 9195 7491
all 9196
imp 9197 89
imp 9191 9198
imp 9199 89
imp 9200 89
imp 305 9201
imp 9202 89
imp 9203 89
all 9204
imp 9205 89
imp 9206 89
all 9207
imp 9208 89
+ 344 642
s 9210
+ 9211 1
= 9212 2107
imp 9213 89
all 9214
imp 9215 89
+ 2112 9210
= 17 9217
imp 9218 89
all 9219
imp 9220 89
imp 9221 89
imp 9216 9222
imp 9223 89
= 7 1699
imp 9225 89
all 9226
imp 9227 89
imp 9228 7746
all 9229
imp 9230 89
imp 9224 9231
imp 9232 89
imp 9233 89
imp 305 9234
imp 9235 89
imp 9236 89
all 9237
imp 9238 89
imp 9239 89
all 9240
imp 9241 89
= 112 298
imp 9243 89
all 9244
imp 9245 89
imp 9246 89
imp 296 9247
imp 9248 89
= 112 9184
imp 9250 89
all 9251
imp 9252 89
imp 9253 89
imp 9183 9254
imp 9255 89
= 478 560
imp 9257 89
all 9258
imp 9259 89
imp 9260 89
imp 558 9261
imp 9262 89
imp 9263 89
imp 7480 9264
imp 9265 89
imp 9266 89
imp 7123 9267
imp 9268 89
imp 9269 89
all 9270
imp 9271 89
imp 9272 89
all 9273
imp 9274 89
imp 9195 9275
all 9276
imp 9277 89
imp 9256 9278
imp 9279 89
imp 9280 89
imp 9249 9281
imp 9282 89
imp 9283 89
all 9284
imp 9285 89
spec 9240 5 3362
spec 9284 1 3362
= 231 643
imp 9289 89
all 9290
imp 9291 89
= 231 345
imp 9293 89
all 9294
imp 9295 89
imp 5828 7111
imp 9296 9297
spec 9108 0 3362
spec 9298 0 9299
spec 235 478 3362
mp 9292 9300 9301
mp 8157 9302 3362
mp 305 3362 9303
mp 9090 3362 3362
imp 4649 89
imp 7277 8188
imp 9307 89
imp 9308 89
imp 8172 9309
imp 9310 89
imp 9311 89
all 9312
imp 9313 89
imp 9314 89
all 9315
imp 7480 8249
imp 9317 89
imp 9318 89
imp 8233 9319
imp 9320 89
imp 9321 89
all 9322
imp 9323 89
imp 9324 89
all 9325
imp 9326 89
imp 7402 9327
spec 9328 1 3362
mp 7199 9329 3362
* 440 316
s 9331
= 169 9332
imp 9333 89
all 9334
imp 9335 89
* 1 9332
+ 9337 17
= 478 9338
imp 9339 89
all 9340
imp 9341 89
imp 9342 89
imp 9336 9343
imp 9344 89
* 479 1316
s 9346
= 169 9347
imp 9348 89
all 9349
imp 9350 89
* 1 9347
+ 9352 17
= 374 9353
imp 9354 89
all 9355
imp 9356 89
imp 9357 89
imp 9351 9358
imp 9359 89
= 7403 478
imp 9361 89
all 9362
imp 9363 89
imp 9364 191
= 1309 403
imp 9366 89
all 9367
imp 9368 89
= 1314 2323
imp 7448 2835
imp 9371 89
imp 9372 89
imp 9370 9373
imp 9374 89
imp 9375 89
all 9376
imp 9377 89
imp 9378 89
all 9379
imp 9380 89
imp 9381 89
all 9382
imp 9383 89
imp 9384 89
all 9385
imp 9386 89
imp 9369 9387
imp 9388 89
imp 9365 9389
imp 9390 89
imp 9391 538
imp 9392 89
imp 9393 89
imp 9360 9394
imp 9395 89
imp 9396 89
all 9397
imp 9398 89
imp 9399 89
all 9400
imp 9401 89
* 1206 316
s 9403
= 551 9404
imp 9405 89
all 9406
imp 9407 89
* 1 9404
+ 9409 18
= 478 9410
imp 9411 89
all 9412
imp 9413 89
imp 9414 89
imp 9408 9415
imp 9416 89
imp 9417 89
imp 9402 9418
imp 9419 89
imp 9420 89
imp 9345 9421
imp 9422 89
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
all 9427
imp 9428 89
* 326 478
s 9430
= 169 9431
imp 9432 89
all 9433
imp 9434 89
* 1 9431
+ 9436 17
= 642 9437
imp 9438 89
all 9439
imp 9440 89
imp 9441 89
imp 9435 9442
imp 9443 89
* 643 374
s 9445
= 169 9446
imp 9447 89
all 9448
imp 9449 89
* 1 9446
+ 9451 17
= 2323 9452
imp 9453 89
all 9454
imp 9455 89
imp 9456 89
imp 9450 9457
imp 9458 89
= 7658 642
imp 9460 89
all 9461
imp 9462 89
imp 9463 191
= 4910 1316
imp 9465 89
all 9466
imp 9467 89
= 7327 2564
imp 7703 7355
imp 9470 89
imp 9471 89
imp 9469 9472
imp 9473 89
imp 9474 89
all 9475
imp 9476 89
imp 9477 89
all 9478
imp 9479 89
imp 9480 89
all 9481
imp 9482 89
imp 9483 89
all 9484
imp 9485 89
imp 9468 9486
imp 9487 89
imp 9464 9488
imp 9489 89
imp 9490 538
imp 9491 89
imp 9492 89
imp 9459 9493
imp 9494 89
imp 9495 89
all 9496
imp 9497 89
imp 9498 89
all 9499
imp 9500 89
* 1827 478
s 9502
= 551 9503
imp 9504 89
all 9505
imp 9506 89
* 1 9503
+ 9508 18
= 642 9509
imp 9510 89
all 9511
imp 9512 89
imp 9513 89
imp 9507 9514
imp 9515 89
imp 9516 89
imp 9501 9517
imp 9518 89
imp 9519 89
imp 9444 9520
imp 9521 89
imp 9522 89
all 9523
imp 9524 89
imp 9525 89
all 9526
imp 9527 89
= 477 9332
imp 9529 89
all 9530
imp 9531 89
+ 9337 112
= 478 9533
imp 9534 89
all 9535
imp 9536 89
imp 9537 89
imp 9532 9538
imp 9539 89
s 135
+ 9541 1
= 9542 9404
imp 9543 89
all 9544
imp 9545 89
+ 9409 135
= 478 9547
imp 9548 89
all 9549
imp 9550 89
imp 9551 89
imp 9546 9552
imp 9553 89
imp 9554 89
imp 9402 9555
imp 9556 89
imp 9557 89
imp 9540 9558
imp 9559 89
imp 9560 89
all 9561
imp 9562 89
spec 9526 5 3362
spec 9561 1 3362
= 477 1699
imp 9566 89
all 9567
imp 9568 89
= 441 442
imp 9570 89
all 9571
imp 9572 89
* 440 642
s 9574
= 7 9575
imp 9576 89
all 9577
imp 9578 89
* 1 9575
+ 9580 5
= 344 9581
imp 9582 89
all 9583
imp 9584 89
imp 9585 89
imp 9579 9586
imp 9587 89
= 7 9332
imp 9589 89
all 9590
imp 9591 89
+ 9337 5
= 478 9593
imp 9594 89
all 9595
imp 9596 89
imp 9597 89
imp 9592 9598
imp 9599 89
imp 9588 9600
imp 9573 9601
imp 1771 1156
all 9603
spec 9604 17 3362
spec 9602 5 9605
mp 9569 9606 3362
mp 8172 9607 3362
mp 325 3362 9608
mp 7277 3362 3362
+ 552 1
= 9611 1699
imp 9612 89
all 9613
imp 9614 89
= 2157 442
imp 9616 89
all 9617
imp 9618 89
* 1206 642
s 9620
= 7 9621
imp 9622 89
all 9623
imp 9624 89
* 1 9621
+ 9626 5
= 344 9627
imp 9628 89
all 9629
imp 9630 89
imp 9631 89
imp 9625 9632
imp 9633 89
= 7 9404
imp 9635 89
all 9636
imp 9637 89
+ 9409 5
= 478 9639
imp 9640 89
all 9641
imp 9642 89
imp 9643 89
imp 9638 9644
imp 9645 89
imp 9634 9646
imp 9619 9647
spec 9604 168 3362
spec 9648 8 9649
= 477 334
imp 9651 89
all 9652
imp 9653 89
= 441 5
imp 9655 89
all 9656
imp 9657 89
= 2157 6
imp 9659 89
all 9660
imp 9661 89
imp 9658 9662
spec 175 168 3362
spec 9663 327 9664
mp 9654 9665 3362
mp 9615 9650 9666
mp 8187 9667 3362
mp 567 9610 9668
intro 9669
mp 7279 9609 9670
intro 9671
mp 7282 9565 9672
intro 9673
mp 9563 9564 9674
intro 9675
intro 9676
mp 8187 3362 3362
intro 9678
intro 9679
mp 9307 3362 9680
intro 9681
dne 9682
mp 8187 9677 9683
intro 9684
intro 9610
intro 9686
mp 9307 3362 9687
intro 9688
dne 9689
mp 7277 9685 9690
intro 9691
mp 9308 3362 3362
intro 9693
intro 9694
mp 9310 3362 9695
intro 9696
dne 9697
mp 9308 9692 9698
intro 9699
mp 8172 3362 3362
intro 9701
intro 9702
mp 9310 3362 9703
intro 9704
dne 9705
mp 8172 9700 9706
intro 9707
mp 9311 9708 3362
mp 9528 3362 9709
intro 9710
gen 9711
mp 9313 3362 9712
intro 9713
dne 9714
mp 9429 3362 9715
intro 9716
gen 9717
mp 9316 9330 9718
intro 9719
dne 9720
intro 9721
= 8 344
imp 9723 89
all 9724
imp 9725 89
spec 210 1 3362
spec 209 642 9727
spec 753 1 3362
spec 752 642 9729
mp 8218 9730 3362
mp 9726 9728 9731
mp 9306 9732 3362
mp 7199 9722 9733
mp 7288 3362 9734
intro 9735
= 169 830
imp 9737 89
all 9738
imp 9739 89
* 1 830
+ 9741 17
= 478 9742
imp 9743 89
all 9744
imp 9745 89
imp 9746 89
imp 9740 9747
imp 9748 89
* 552 316
s 9750
= 551 9751
imp 9752 89
all 9753
imp 9754 89
* 1 9751
+ 9756 18
= 478 9757
imp 9758 89
all 9759
imp 9760 89
imp 9761 89
imp 9755 9762
imp 9763 89
imp 9764 89
imp 7480 9765
imp 9766 89
imp 9767 89
imp 9749 9768
imp 9769 89
imp 9770 89
all 9771
imp 9772 89
imp 9773 89
all 9774
imp 9775 89
subst 3888 1 642 3362 4022
* 1250 112
s 9778
= 346 9779
imp 9780 89
all 9781
imp 9782 89
* 1 9779
+ 9784 344
= 127 9785
imp 9786 89
all 9787
imp 9788 89
imp 9789 89
imp 9783 9790
imp 9791 89
* 442 432
s 9793
= 169 9794
imp 9795 89
all 9796
imp 9797 89
* 1 9794
+ 9799 17
= 403 9800
imp 9801 89
all 9802
imp 9803 89
imp 9804 89
imp 9798 9805
imp 9806 89
= 2713 358
imp 9808 89
all 9809
imp 9810 89
imp 9811 191
+ 358 1
= 9813 1359
imp 9814 89
all 9815
imp 9816 89
+ 403 112
= 9818 1316
= 441 2326
imp 9820 89
all 9821
imp 9822 89
+ 2331 127
= 17 9824
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
imp 9823 9829
imp 9830 89
imp 9831 89
imp 2322 9832
imp 9833 89
imp 9834 89
imp 373 9835
imp 9836 89
imp 9837 89
all 9838
imp 9839 89
imp 9840 89
all 9841
imp 9842 89
imp 9843 512
imp 9844 89
imp 9845 89
imp 2759 9846
imp 9847 89
imp 9848 89
imp 9819 9849
imp 9850 89
imp 9851 89
all 9852
imp 9853 89
imp 9854 89
all 9855
imp 9856 89
imp 9857 89
all 9858
imp 9859 89
imp 9860 89
all 9861
imp 9862 89
imp 9817 9863
imp 9864 89
imp 9812 9865
imp 9866 89
imp 9867 538
imp 9868 89
imp 9869 89
imp 9807 9870
imp 9871 89
imp 9872 89
all 9873
imp 9874 89
imp 9875 89
all 9876
imp 9877 89
+ 344 5
s 9879
+ 9880 1
* 2105 112
s 9882
= 9881 9883
imp 9884 89
all 9885
imp 9886 89
* 1 9883
+ 9888 9879
= 127 9889
imp 9890 89
all 9891
imp 9892 89
imp 9893 89
imp 9887 9894
imp 9895 89
imp 9896 89
imp 9878 9897
imp 9898 89
imp 9899 89
imp 9792 9900
imp 9901 89
imp 9902 89
all 9903
imp 9904 89
* 1699 127
s 9906
= 169 9907
imp 9908 89
all 9909
imp 9910 89
* 1 9907
+ 9912 17
= 316 9913
imp 9914 89
all 9915
imp 9916 89
imp 9917 89
imp 9911 9918
imp 9919 89
* 1360 403
s 9921
= 169 9922
imp 9923 89
all 9924
imp 9925 89
* 1 9922
+ 9927 17
= 1316 9928
imp 9929 89
all 9930
imp 9931 89
imp 9932 89
imp 9926 9933
imp 9934 89
= 7200 1359
imp 9936 89
all 9937
imp 9938 89
imp 9939 191
+ 1359 1
= 9941 432
imp 9942 89
all 9943
imp 9944 89
+ 1316 112
= 9946 374
= 441 2734
imp 9948 89
all 9949
imp 9950 89
+ 2739 127
= 17 9952
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
imp 9951 9957
imp 9958 89
imp 9959 89
imp 2731 9960
imp 9961 89
imp 9962 89
imp 373 9963
imp 9964 89
imp 9965 89
all 9966
imp 9967 89
imp 9968 89
all 9969
imp 9970 89
imp 9971 512
imp 9972 89
imp 9973 89
imp 7245 9974
imp 9975 89
imp 9976 89
imp 9947 9977
imp 9978 89
imp 9979 89
all 9980
imp 9981 89
imp 9982 89
all 9983
imp 9984 89
imp 9985 89
all 9986
imp 9987 89
imp 9988 89
all 9989
imp 9990 89
imp 9945 9991
imp 9992 89
imp 9940 9993
imp 9994 89
imp 9995 538
imp 9996 89
imp 9997 89
imp 9935 9998
imp 9999 89
imp 10000 89
all 10001
imp 10002 89
imp 10003 89
all 10004
imp 10005 89
* 1775 127
s 10007
= 551 10008
imp 10009 89
all 10010
imp 10011 89
* 1 10008
+ 10013 18
= 316 10014
imp 10015 89
all 10016
imp 10017 89
imp 10018 89
imp 10012 10019
imp 10020 89
imp 10021 89
imp 10006 10022
imp 10023 89
imp 10024 89
imp 9920 10025
imp 10026 89
imp 10027 89
all 10028
imp 10029 89
imp 10030 89
spec 10031 478 3362
* 345 17
s 10033
= 1302 10034
imp 10035 89
all 10036
imp 10037 89
* 1 10034
+ 10039 642
= 112 10040
imp 10041 89
all 10042
imp 10043 89
imp 10044 89
imp 10038 10045
imp 10046 89
= 642 59
imp 10048 89
imp 8041 10049
imp 10050 89
imp 10051 89
imp 7981 10052
imp 10053 89
imp 10054 89
all 10055
imp 10056 89
imp 10057 89
all 10058
imp 10059 89
* 8341 17
s 10061
= 9179 10062
imp 10063 89
all 10064
imp 10065 89
* 1 10062
+ 10067 9177
= 112 10068
imp 10069 89
all 10070
imp 10071 89
imp 10072 89
imp 10066 10073
imp 10074 89
imp 10075 89
imp 10060 10076
imp 10077 89
imp 10078 89
imp 10047 10079
imp 10080 89
spec 9903 316 3362
* 345 127
s 10083
= 1302 10084
imp 10085 89
all 10086
imp 10087 89
* 1 10084
+ 10089 642
= 316 10090
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
imp 10088 10095
imp 10096 89
= 346 345
imp 10098 89
all 10099
imp 10100 89
= 2902 1250
imp 10102 89
all 10103
imp 10104 89
* 1250 316
s 10106
= 7 10107
imp 10108 89
all 10109
imp 10110 89
* 1 10107
+ 10112 5
= 478 10113
imp 10114 89
all 10115
imp 10116 89
imp 10117 89
imp 10111 10118
imp 10119 89
= 7 9779
imp 10121 89
all 10122
imp 10123 89
+ 9784 5
= 127 10125
imp 10126 89
all 10127
imp 10128 89
imp 10129 89
imp 10124 10130
imp 10131 89
imp 10120 10132
imp 10105 10133
imp 957 1170
imp 9136 10135
all 10136
spec 10137 642 3362
spec 10134 478 10138
spec 92 643 3362
mp 10101 10139 10140
mp 10097 10141 3362
mp 10047 3362 10142
mp 10060 3362 3362
mp 10075 10144 3362
intro 10145
mp 10078 10143 10146
intro 10147
mp 10081 10082 10148
intro 10149
mp 9905 10032 10150
intro 10151
subst 9776 642 1 9777 10152
mp 7288 3362 10153
intro 10154
mp 9306 9736 10155
intro 10156
dne 10157
intro 10158
gen 10159
mp 8838 9305 10160
intro 10161
mp 9092 9304 10162
intro 10163
mp 9095 9288 10164
intro 10165
mp 9286 9287 10166
intro 10167
intro 10168
mp 9109 3362 3362
intro 10170
intro 10171
mp 9111 3362 10172
intro 10173
dne 10174
mp 9109 10169 10175
intro 10176
intro 9305
intro 10178
mp 9111 3362 10179
intro 10180
dne 10181
mp 9090 10177 10182
intro 10183
mp 9112 10184 3362
mp 9242 3362 10185
intro 10186
gen 10187
mp 9114 3362 10188
intro 10189
dne 10190
mp 9209 3362 10191
intro 10192
gen 10193
mp 9117 9176 10194
intro 10195
dne 10196
intro 10197
mp 2396 3362 3362
intro 10199
intro 10200
mp 2398 3362 10201
intro 10202
dne 10203
mp 2396 10198 10204
intro 10205
mp 1624 3362 3362
intro 10207
intro 10208
mp 2398 3362 10209
intro 10210
dne 10211
mp 1624 10206 10212
intro 10213
mp 2399 3362 3362
intro 10215
intro 10216
mp 2401 3362 10217
intro 10218
dne 10219
mp 2399 10214 10220
intro 10221
mp 2401 3362 7170
intro 10223
dne 10224
mp 305 10222 10225
intro 10226
mp 2402 10227 3362
mp 9101 3362 10228
intro 10229
gen 10230
mp 2404 3362 10231
intro 10232
dne 10233
mp 9075 3362 10234
intro 10235
gen 10236
mp 2407 3362 10237
intro 10238
dne 10239
intro 10240
intro 10241
gen 10242
gen 10243
gen 10244
gen 10245
gen 10246
gen 10247
mp 2533 9050 10248
intro 10249
imp 1170 89
all 10251
imp 3232 89
all 10253
imp 10254 89
= 642 272
imp 10256 89
all 10257
imp 10258 89
imp 10259 89
imp 261 10260
imp 10261 89
imp 10262 89
all 10263
imp 10264 89
all 10265
spec 289 112 3362
spec 10266 17 10267
spec 10255 1 10268
imp 8627 89
imp 2053 89
all 10271
= 402 17
imp 10273 89
all 10274
imp 10275 89
imp 10276 191
= 25 316
imp 10278 89
all 10279
imp 10280 89
= 1241 344
imp 1691 1919
imp 10283 89
imp 10284 89
imp 10282 10285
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
imp 10281 10299
imp 10300 89
imp 10277 10301
imp 10302 89
imp 10303 89
all 10304
imp 10305 89
spec 2225 17 3362
spec 10306 5 10307
imp 2867 89
all 10309
imp 10310 89
= 795 59
imp 10312 89
imp 2479 10313
imp 10314 89
imp 10315 89
imp 2423 10316
imp 10317 89
imp 10318 89
all 10319
imp 10320 89
imp 10321 89
all 10322
imp 10323 89
spec 10309 59 3362
= 477 2228
imp 10326 89
all 10327
imp 10328 89
+ 2233 112
= 642 10330
imp 10331 89
all 10332
imp 10333 89
imp 10334 89
imp 10329 10335
imp 10336 89
= 69 70
imp 10338 89
imp 2266 10339
imp 10340 89
imp 10341 89
imp 10337 10342
imp 10343 89
imp 10344 89
all 10345
imp 10346 89
spec 10322 5 3362
= 59 59
imp 10349 89
imp 2053 10350
imp 10351 89
imp 10352 89
imp 9749 10353
imp 10354 89
spec 10345 1 3362
mp 9749 3362 3362
mp 2053 3362 3362
refl 59
law 10359
mp 10349 10358 10360
intro 10361
mp 10352 10357 10362
intro 10363
mp 10355 10356 10364
intro 10365
mp 10347 10348 10366
intro 10367
mp 10324 10325 10368
intro 10369
mp 10311 3362 10370
intro 10371
gen 10372
mp 10272 10308 10373
intro 10374
dne 10375
mp 10270 3362 10376
intro 10377
gen 10378
mp 10252 10269 10379
intro 10380
dne 10381
gen 10382
gen 10383
gen 10384
gen 10385
mp 2284 10250 10386
intro 10387
= 9611 17
imp 10389 89
all 10390
imp 10391 89
imp 10392 191
= 25 237
imp 10394 89
all 10395
imp 10396 89
= 1241 479
= 402 2107
imp 10399 89
all 10400
imp 10401 89
+ 2112 316
= 17 10403
imp 10404 89
all 10405
imp 10406 89
imp 10407 89
imp 10402 10408
imp 10409 89
imp 10410 89
imp 2104 10411
imp 10412 89
imp 10413 89
imp 373 10414
imp 10415 89
imp 10416 89
all 10417
imp 10418 89
imp 10419 89
all 10420
imp 10421 89
imp 10422 1919
imp 10423 89
imp 10424 89
imp 10398 10425
imp 10426 89
imp 10427 89
all 10428
imp 10429 89
imp 10430 89
all 10431
imp 10432 89
imp 10433 89
all 10434
imp 10435 89
imp 10436 89
all 10437
imp 10438 89
imp 10397 10439
imp 10440 89
imp 10393 10441
imp 10442 89
imp 10443 89
all 10444
imp 10445 89
all 10446
imp 2225 10447
all 10448
imp 726 191
= 25 0
imp 10451 89
all 10452
imp 10453 89
= 1241 0
= 402 292
imp 10456 89
all 10457
imp 10458 89
+ 297 316
= 17 10460
imp 10461 89
all 10462
imp 10463 89
imp 10464 89
imp 10459 10465
imp 10466 89
imp 10467 89
imp 710 10468
imp 10469 89
imp 10470 89
imp 373 10471
imp 10472 89
imp 10473 89
all 10474
imp 10475 89
imp 10476 89
all 10477
imp 10478 89
imp 10479 1919
imp 10480 89
imp 10481 89
imp 10455 10482
imp 10483 89
imp 10484 89
all 10485
imp 10486 89
imp 10487 89
all 10488
imp 10489 89
imp 10490 89
all 10491
imp 10492 89
imp 10493 89
all 10494
imp 10495 89
imp 10454 10496
imp 10497 89
imp 10450 10498
imp 10499 89
imp 10500 89
all 10501
imp 10502 89
all 10503
ind 2225
imp 730 597
imp 216 89
all 10507
imp 10508 89
= 599 0
imp 10479 679
imp 10511 89
imp 10512 89
imp 10510 10513
imp 10514 89
imp 10515 89
all 10516
imp 10517 89
imp 10518 89
all 10519
imp 10520 89
imp 10521 89
all 10522
imp 10523 89
imp 10524 89
all 10525
imp 10526 89
imp 10509 10527
imp 10528 89
imp 10506 10529
imp 10530 89
spec 10501 0 3362
imp 730 10531
spec 702 0 3362
spec 10533 1 10534
= 0 1
imp 10536 89
imp 10537 730
imp 97 10538
spec 210 0 3362
spec 10539 1 10540
spec 97 1 3362
mp 97 10541 10542
refl 0
law 10544
subst 191 0 1 3362 10545
mp 191 3362 10546
intro 10547
mp 10537 10543 10548
mp 730 10535 10549
mp 10531 10532 10550
intro 10551
mp 10503 3362 10552
intro 10553
imp 730 1430
imp 10479 2064
imp 10556 89
imp 10557 89
imp 10510 10558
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
imp 10569 89
all 10570
imp 10571 89
imp 10509 10572
imp 10573 89
imp 10555 10574
imp 10575 89
spec 10501 51 3362
subst 3888 1 0 3362 4022
spec 1511 0 3362
subst 10576 0 1 10578 10579
mp 10576 10577 10580
intro 10581
mp 10503 3362 10582
intro 10583
mp 192 10554 10584
intro 10585
dne 10586
gen 10587
mp 10504 10505 10588
spec 198 1 3362
mp 192 10590 3362
= 2157 112
imp 10592 89
all 10593
imp 10594 89
imp 10595 191
= 113 440
imp 10597 89
all 10598
imp 10599 89
= 1955 643
imp 2191 2032
imp 10602 89
imp 10603 89
imp 10601 10604
imp 10605 89
imp 10606 89
all 10607
imp 10608 89
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
all 10613
imp 10614 89
imp 10615 89
all 10616
imp 10617 89
imp 10600 10618
imp 10619 89
imp 10596 10620
imp 10621 89
imp 10622 89
all 10623
imp 10624 89
= 441 17
imp 10626 89
all 10627
imp 10628 89
imp 10629 191
= 25 127
imp 10631 89
all 10632
imp 10633 89
= 1241 642
imp 1980 1919
imp 10636 89
imp 10637 89
imp 10635 10638
imp 10639 89
imp 10640 89
all 10641
imp 10642 89
imp 10643 89
all 10644
imp 10645 89
imp 10646 89
all 10647
imp 10648 89
imp 10649 89
all 10650
imp 10651 89
imp 10634 10652
imp 10653 89
imp 10630 10654
imp 10655 89
imp 10656 89
all 10657
spec 10306 1 3362
= 1828 127
imp 10660 89
all 10661
imp 10662 89
imp 10663 191
= 128 326
imp 10665 89
all 10666
imp 10667 89
= 1666 345
imp 1869 2245
imp 10670 89
imp 10671 89
imp 10669 10672
imp 10673 89
imp 10674 89
all 10675
imp 10676 89
imp 10677 89
all 10678
imp 10679 89
imp 10680 89
all 10681
imp 10682 89
imp 10683 89
all 10684
imp 10685 89
imp 10668 10686
imp 10687 89
imp 10664 10688
imp 10689 89
imp 10690 89
all 10691
imp 10692 89
= 402 237
imp 10694 89
all 10695
imp 10696 89
imp 10697 191
= 477 316
imp 10699 89
all 10700
imp 10701 89
= 2096 344
imp 1691 2135
imp 10704 89
imp 10705 89
imp 10703 10706
imp 10707 89
imp 10708 89
all 10709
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
imp 10702 10720
imp 10721 89
imp 10698 10722
imp 10723 89
imp 10724 89
all 10725
= 2424 17
imp 10727 89
all 10728
imp 10729 89
imp 10730 191
= 25 478
imp 10732 89
all 10733
imp 10734 89
= 1241 327
imp 2458 1919
imp 10737 89
imp 10738 89
imp 10736 10739
imp 10740 89
imp 10741 89
all 10742
imp 10743 89
imp 10744 89
all 10745
imp 10746 89
imp 10747 89
all 10748
imp 10749 89
imp 10750 89
all 10751
imp 10752 89
imp 10735 10753
imp 10754 89
imp 10731 10755
imp 10756 89
imp 10757 89
all 10758
imp 10759 89
spec 10760 6 3362
+ 7620 1
= 10762 316
imp 10763 89
all 10764
imp 10765 89
imp 10766 191
= 352 479
imp 10768 89
all 10769
imp 10770 89
= 357 1250
= 169 404
imp 10773 89
all 10774
imp 10775 89
imp 10776 398
all 10777
all 10778
s 1360
* 10780 5
s 10781
= 402 10782
imp 10783 89
all 10784
imp 10785 89
* 1 10782
+ 10787 316
= 17 10788
imp 10789 89
all 10790
imp 10791 89
imp 10792 89
imp 10786 10793
imp 10794 89
imp 10795 89
imp 10779 10796
imp 10797 89
imp 10798 89
imp 373 10799
imp 10800 89
imp 10801 89
all 10802
imp 10803 89
imp 10804 89
all 10805
imp 10806 89
imp 10807 515
imp 10808 89
imp 10809 89
imp 10772 10810
imp 10811 89
imp 10812 89
all 10813
imp 10814 89
imp 10815 89
all 10816
imp 10817 89
imp 10818 89
all 10819
imp 10820 89
imp 10821 89
all 10822
imp 10823 89
imp 10771 10824
imp 10825 89
imp 10767 10826
imp 10827 89
imp 10828 89
all 10829
imp 10830 89
imp 10663 216
imp 1726 1876
imp 10833 89
imp 10834 89
imp 1869 10835
imp 10836 89
imp 10837 89
imp 10669 10838
imp 10839 89
imp 10840 89
all 10841
imp 10842 89
imp 10843 89
all 10844
imp 10845 89
imp 10846 89
all 10847
imp 10848 89
imp 10849 89
all 10850
imp 10851 89
imp 10668 10852
imp 10853 89
imp 10832 10854
imp 10855 89
spec 10829 8 3362
= 10762 5
imp 10858 89
all 10859
imp 10860 89
= 18 0
imp 10861 10862
= 8 479
imp 10864 89
all 10865
imp 10866 89
= 599 1250
* 59 9076
= 10869 17
imp 10870 89
imp 506 10871
imp 10872 89
imp 10873 89
imp 670 10874
imp 10875 89
imp 10876 89
imp 10807 10877
imp 10878 89
imp 10879 89
imp 10868 10880
imp 10881 89
imp 10882 89
all 10883
imp 10884 89
imp 10885 89
all 10886
imp 10887 89
imp 10888 89
all 10889
imp 10890 89
imp 10891 89
all 10892
imp 10893 89
imp 10867 10894
imp 10895 89
imp 10863 10896
imp 10897 89
= 1 127
refl 112
law 10900
subst 10899 112 168 3362 10901
= 402 112
imp 10903 89
all 10904
imp 10905 89
imp 10906 1660
= 113 316
imp 10908 89
all 10909
imp 10910 89
= 1955 344
imp 1691 2007
imp 10913 89
imp 10914 89
imp 10912 10915
imp 10916 89
imp 10917 89
all 10918
imp 10919 89
imp 10920 89
all 10921
imp 10922 89
imp 10923 89
all 10924
imp 10925 89
imp 10926 89
all 10927
imp 10928 89
imp 10911 10929
imp 10930 89
imp 10907 10931
imp 10932 89
= 2424 127
imp 10934 89
all 10935
imp 10936 89
imp 10937 7084
= 128 478
imp 10939 89
all 10940
imp 10941 89
= 1666 327
* 59 478
= 10944 17
imp 10945 89
imp 506 10946
imp 10947 89
imp 10948 89
imp 1726 10949
imp 10950 89
imp 10951 89
imp 2458 10952
imp 10953 89
imp 10954 89
imp 10943 10955
imp 10956 89
imp 10957 89
all 10958
imp 10959 89
imp 10960 89
all 10961
imp 10962 89
imp 10963 89
all 10964
imp 10965 89
imp 10966 89
all 10967
imp 10968 89
imp 10942 10969
imp 10970 89
imp 10938 10971
imp 10972 89
= 2424 440
imp 10974 89
all 10975
imp 10976 89
imp 10977 191
= 441 478
imp 10979 89
all 10980
imp 10981 89
= 1766 327
imp 2458 1805
imp 10984 89
imp 10985 89
imp 10983 10986
imp 10987 89
imp 10988 89
all 10989
imp 10990 89
imp 10991 89
all 10992
imp 10993 89
imp 10994 89
all 10995
imp 10996 89
imp 10997 89
all 10998
imp 10999 89
imp 10982 11000
imp 11001 89
imp 10978 11002
imp 11003 89
= 10762 440
imp 11005 89
all 11006
imp 11007 89
imp 11008 10451
= 441 479
imp 11010 89
all 11011
imp 11012 89
= 1766 1250
+ 478 127
* 59 11015
= 11016 17
imp 11017 89
imp 506 11018
imp 11019 89
imp 11020 89
imp 1802 11021
imp 11022 89
imp 11023 89
imp 10807 11024
imp 11025 89
imp 11026 89
imp 11014 11027
imp 11028 89
imp 11029 89
all 11030
imp 11031 89
imp 11032 89
all 11033
imp 11034 89
imp 11035 89
all 11036
imp 11037 89
imp 11038 89
all 11039
imp 11040 89
imp 11013 11041
imp 11042 89
imp 11009 11043
imp 11044 89
imp 11004 11045
imp 10973 11046
= 1302 316
imp 11048 89
all 11049
imp 11050 89
imp 11051 1660
= 352 642
imp 11053 89
all 11054
imp 11055 89
= 357 334
imp 469 1732
imp 11058 89
imp 11059 89
imp 1351 11060
imp 11061 89
imp 11062 89
imp 11057 11063
imp 11064 89
imp 11065 89
all 11066
imp 11067 89
imp 11068 89
all 11069
imp 11070 89
imp 11071 89
all 11072
imp 11073 89
imp 11074 89
all 11075
imp 11076 89
imp 11056 11077
imp 11078 89
imp 11052 11079
imp 11080 89
= 1302 326
imp 11082 89
all 11083
imp 11084 89
imp 11085 191
= 402 642
imp 11087 89
all 11088
imp 11089 89
+ 345 112
= 11091 334
= 441 1844
imp 11093 89
all 11094
imp 11095 89
+ 1849 127
= 17 11097
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
imp 11096 11102
imp 11103 89
imp 11104 89
imp 1841 11105
imp 11106 89
imp 11107 89
imp 373 11108
imp 11109 89
imp 11110 89
all 11111
imp 11112 89
imp 11113 89
all 11114
imp 11115 89
imp 11116 512
imp 11117 89
imp 11118 89
imp 1351 11119
imp 11120 89
imp 11121 89
imp 11092 11122
imp 11123 89
imp 11124 89
all 11125
imp 11126 89
imp 11127 89
all 11128
imp 11129 89
imp 11130 89
all 11131
imp 11132 89
imp 11133 89
all 11134
imp 11135 89
imp 11090 11136
imp 11137 89
imp 11086 11138
imp 11139 89
+ 8311 1
= 11141 326
imp 11142 89
all 11143
imp 11144 89
imp 11145 216
= 402 643
imp 11147 89
all 11148
imp 11149 89
= 11091 1699
= 169 2920
imp 11152 89
all 11153
imp 11154 89
imp 11155 398
all 11156
all 11157
s 1324
* 11159 5
s 11160
= 402 11161
imp 11162 89
all 11163
imp 11164 89
* 1 11161
+ 11166 316
= 17 11167
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
imp 11165 11172
imp 11173 89
imp 11174 89
imp 11158 11175
imp 11176 89
imp 11177 89
imp 373 11178
imp 11179 89
imp 11180 89
all 11181
imp 11182 89
imp 11183 89
all 11184
imp 11185 89
imp 11116 1876
imp 11187 89
imp 11188 89
imp 11186 11189
imp 11190 89
imp 11191 89
imp 11151 11192
imp 11193 89
imp 11194 89
all 11195
imp 11196 89
imp 11197 89
all 11198
imp 11199 89
imp 11200 89
all 11201
imp 11202 89
imp 11203 89
all 11204
imp 11205 89
imp 11150 11206
imp 11207 89
imp 11146 11208
imp 11209 89
imp 11140 11210
imp 11081 11211
all 11212
= 346 112
imp 11214 89
all 11215
imp 11216 89
imp 11217 1660
= 113 344
imp 11219 89
all 11220
imp 11221 89
= 1955 358
imp 431 2007
imp 11224 89
imp 11225 89
imp 11223 11226
imp 11227 89
imp 11228 89
all 11229
imp 11230 89
imp 11231 89
all 11232
imp 11233 89
imp 11234 89
all 11235
imp 11236 89
imp 11237 89
all 11238
imp 11239 89
imp 11222 11240
imp 11241 89
imp 11218 11242
imp 11243 89
= 346 237
imp 11245 89
all 11246
imp 11247 89
imp 11248 191
= 477 344
imp 11250 89
all 11251
imp 11252 89
= 2096 358
imp 431 2135
imp 11255 89
imp 11256 89
imp 11254 11257
imp 11258 89
imp 11259 89
all 11260
imp 11261 89
imp 11262 89
all 11263
imp 11264 89
imp 11265 89
all 11266
imp 11267 89
imp 11268 89
all 11269
imp 11270 89
imp 11253 11271
imp 11272 89
imp 11249 11273
imp 11274 89
+ 8341 1
= 11276 237
imp 11277 89
all 11278
imp 11279 89
imp 11280 216
= 477 345
imp 11282 89
all 11283
imp 11284 89
= 2096 442
= 169 2572
imp 11287 89
all 11288
imp 11289 89
imp 11290 398
all 11291
all 11292
s 404
* 11294 5
s 11295
= 402 11296
imp 11297 89
all 11298
imp 11299 89
* 1 11296
+ 11301 316
= 17 11302
imp 11303 89
all 11304
imp 11305 89
imp 11306 89
imp 11300 11307
imp 11308 89
imp 11309 89
imp 11293 11310
imp 11311 89
imp 11312 89
imp 373 11313
imp 11314 89
imp 11315 89
all 11316
imp 11317 89
imp 11318 89
all 11319
imp 11320 89
imp 11321 2194
imp 11322 89
imp 11323 89
imp 11286 11324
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
imp 11285 11338
imp 11339 89
imp 11281 11340
imp 11341 89
imp 11275 11342
imp 11244 11343
all 11344
all 11345
spec 2220 127 3362
spec 11346 17 11347
spec 11213 5 11348
spec 11047 1 11349
mp 10933 11350 3362
mp 10724 11351 3362
subst 10898 168 112 10902 11352
mp 10856 10857 11353
intro 11354
mp 10831 3362 11355
intro 11356
gen 11357
mp 10726 10761 11358
intro 11359
dne 11360
mp 10693 3362 11361
intro 11362
gen 11363
mp 10658 10659 11364
intro 11365
dne 11366
mp 10625 3362 11367
intro 11368
gen 11369
mp 196 10591 11370
intro 11371
dne 11372
mp 10446 3362 11373
intro 11374
+ 382 1
= 11376 5
imp 11377 89
all 11378
imp 11379 89
imp 11380 1430
= 8 168
imp 11382 89
all 11383
imp 11384 89
= 599 326
imp 9136 398
all 11387
all 11388
= 402 9119
imp 11390 89
all 11391
imp 11392 89
+ 9124 316
= 17 11394
imp 11395 89
all 11396
imp 11397 89
imp 11398 89
imp 11393 11399
imp 11400 89
imp 11401 89
imp 11389 11402
imp 11403 89
imp 11404 89
imp 373 11405
imp 11406 89
imp 11407 89
all 11408
imp 11409 89
imp 11410 89
all 11411
imp 11412 89
imp 11413 2064
imp 11414 89
imp 11415 89
imp 11386 11416
imp 11417 89
imp 11418 89
all 11419
imp 11420 89
imp 11421 89
all 11422
imp 11423 89
imp 11424 89
all 11425
imp 11426 89
imp 11427 89
all 11428
imp 11429 89
imp 11385 11430
imp 11431 89
imp 11381 11432
imp 11433 89
spec 10444 51 3362
= 9611 5
imp 11436 89
all 11437
imp 11438 89
imp 11439 1430
= 8 237
imp 11441 89
all 11442
imp 11443 89
= 599 479
imp 10422 2064
imp 11446 89
imp 11447 89
imp 11445 11448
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
imp 11444 11462
imp 11463 89
imp 11440 11464
imp 11465 89
spec 1511 6 3362
subst 11466 0 1 10578 11467
mp 11434 11435 11468
intro 11469
mp 10446 3362 11470
intro 11471
mp 192 11375 11472
intro 11473
dne 11474
gen 11475
intro 11476
gen 11477
mp 10449 10589 11478
mp 2226 10388 11479
intro 11480
imp 1949 89
imp 5864 89
= 17 112
imp 11484 89
imp 5794 89
imp 11486 9658
imp 1061 11487
spec 210 17 3362
spec 11488 112 11489
= 402 5
imp 11491 89
all 11492
imp 11493 89
imp 11494 89
= 8 316
imp 11496 89
all 11497
imp 11498 89
imp 11495 11499
spec 1515 112 3362
spec 11500 17 11501
mp 11482 11502 3362
mp 1954 11490 11503
subst 4024 17 112 3362 4647
mp 5864 3362 11505
intro 11506
mp 11485 11504 11507
imp 1832 10862
imp 1802 10874
imp 11510 89
imp 11511 89
imp 1869 11512
imp 11513 89
imp 11514 89
imp 1834 11515
imp 11516 89
imp 11517 89
all 11518
imp 11519 89
imp 11520 89
all 11521
imp 11522 89
imp 11523 89
all 11524
imp 11525 89
imp 11526 89
all 11527
imp 11528 89
imp 993 11529
imp 11530 89
imp 11509 11531
imp 11532 89
imp 1760 1660
imp 1802 1732
imp 11535 89
imp 11536 89
imp 1691 11537
imp 11538 89
imp 11539 89
imp 1767 11540
imp 11541 89
imp 11542 89
all 11543
imp 11544 89
imp 11545 89
all 11546
imp 11547 89
imp 11548 89
all 11549
imp 11550 89
imp 11551 89
all 11552
imp 11553 89
imp 1765 11554
imp 11555 89
imp 11534 11556
imp 11557 89
imp 1659 7084
imp 1691 10952
imp 11560 89
imp 11561 89
imp 1667 11562
imp 11563 89
imp 11564 89
all 11565
imp 11566 89
imp 11567 89
all 11568
imp 11569 89
imp 11570 89
all 11571
imp 11572 89
imp 11573 89
all 11574
imp 11575 89
imp 1665 11576
imp 11577 89
imp 11559 11578
imp 11579 89
+ 440 5
= 11581 316
= 112 0
imp 2428 11583
* 59 642
= 11585 17
imp 11586 89
imp 506 11587
imp 11588 89
imp 11589 89
imp 469 11590
imp 11591 89
imp 11592 89
imp 2458 11593
imp 11594 89
imp 11595 89
imp 2434 11596
imp 11597 89
imp 11598 89
all 11599
imp 11600 89
imp 11601 89
all 11602
imp 11603 89
imp 11604 89
all 11605
imp 11606 89
imp 11607 89
all 11608
imp 11609 89
imp 2433 11610
imp 11611 89
imp 11584 11612
imp 11613 89
= 2424 326
imp 11615 89
all 11616
imp 11617 89
imp 11618 191
= 402 478
imp 11620 89
all 11621
imp 11622 89
= 11091 327
imp 2458 11119
imp 11625 89
imp 11626 89
imp 11624 11627
imp 11628 89
imp 11629 89
all 11630
imp 11631 89
imp 11632 89
all 11633
imp 11634 89
imp 11635 89
all 11636
imp 11637 89
imp 11638 89
all 11639
imp 11640 89
imp 11623 11641
imp 11642 89
imp 11619 11643
imp 11644 89
= 10762 326
imp 11646 89
all 11647
imp 11648 89
= 113 0
imp 11649 11650
= 402 479
imp 11652 89
all 11653
imp 11654 89
= 11091 1250
+ 642 127
* 59 11657
= 11658 17
imp 11659 89
imp 506 11660
imp 11661 89
imp 11662 89
imp 11116 11663
imp 11664 89
imp 11665 89
imp 10807 11666
imp 11667 89
imp 11668 89
imp 11656 11669
imp 11670 89
imp 11671 89
all 11672
imp 11673 89
imp 11674 89
all 11675
imp 11676 89
imp 11677 89
all 11678
imp 11679 89
imp 11680 89
all 11681
imp 11682 89
imp 11655 11683
imp 11684 89
imp 11651 11685
imp 11686 89
imp 11645 11687
imp 11614 11688
imp 11582 11689
+ 326 17
= 11691 478
imp 1306 1660
imp 1387 1732
imp 11694 89
imp 11695 89
imp 1351 11696
imp 11697 89
imp 11698 89
imp 1315 11699
imp 11700 89
imp 11701 89
all 11702
imp 11703 89
imp 11704 89
all 11705
imp 11706 89
imp 11707 89
all 11708
imp 11709 89
imp 11710 89
all 11711
imp 11712 89
imp 1313 11713
imp 11714 89
imp 11693 11715
imp 11716 89
= 1302 479
imp 11718 89
all 11719
imp 11720 89
imp 11721 191
= 2424 642
imp 11723 89
all 11724
imp 11725 89
+ 1250 112
= 11727 334
= 441 10782
imp 11729 89
all 11730
imp 11731 89
+ 10787 127
= 17 11733
imp 11734 89
all 11735
imp 11736 89
imp 11737 89
imp 11732 11738
imp 11739 89
imp 11740 89
imp 10779 11741
imp 11742 89
imp 11743 89
imp 373 11744
imp 11745 89
imp 11746 89
all 11747
imp 11748 89
imp 11749 89
all 11750
imp 11751 89
imp 11752 512
imp 11753 89
imp 11754 89
imp 1351 11755
imp 11756 89
imp 11757 89
imp 11728 11758
imp 11759 89
imp 11760 89
all 11761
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
imp 11726 11772
imp 11773 89
imp 11722 11774
imp 11775 89
= 11141 479
imp 11777 89
all 11778
imp 11779 89
imp 11780 216
= 2424 643
imp 11782 89
all 11783
imp 11784 89
= 11727 1699
imp 11752 1876
imp 11787 89
imp 11788 89
imp 11186 11789
imp 11790 89
imp 11791 89
imp 11786 11792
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
imp 11785 11806
imp 11807 89
imp 11781 11808
imp 11809 89
imp 11776 11810
imp 11717 11811
imp 11692 11812
all 11813
+ 479 17
= 11815 642
imp 7321 1660
imp 7352 1732
imp 11818 89
imp 11819 89
imp 431 11820
imp 11821 89
imp 11822 89
imp 7328 11823
imp 11824 89
imp 11825 89
all 11826
imp 11827 89
imp 11828 89
all 11829
imp 11830 89
imp 11831 89
all 11832
imp 11833 89
imp 11834 89
all 11835
imp 11836 89
imp 7326 11837
imp 11838 89
imp 11817 11839
imp 11840 89
= 346 643
imp 11842 89
all 11843
imp 11844 89
imp 11845 191
= 1302 344
imp 11847 89
all 11848
imp 11849 89
+ 1699 112
= 11851 358
= 441 11161
imp 11853 89
all 11854
imp 11855 89
+ 11166 127
= 17 11857
imp 11858 89
all 11859
imp 11860 89
imp 11861 89
imp 11856 11862
imp 11863 89
imp 11864 89
imp 11158 11865
imp 11866 89
imp 11867 89
imp 373 11868
imp 11869 89
imp 11870 89
all 11871
imp 11872 89
imp 11873 89
all 11874
imp 11875 89
imp 11876 512
imp 11877 89
imp 11878 89
imp 431 11879
imp 11880 89
imp 11881 89
imp 11852 11882
imp 11883 89
imp 11884 89
all 11885
imp 11886 89
imp 11887 89
all 11888
imp 11889 89
imp 11890 89
all 11891
imp 11892 89
imp 11893 89
all 11894
imp 11895 89
imp 11850 11896
imp 11897 89
imp 11846 11898
imp 11899 89
= 11276 643
imp 11901 89
all 11902
imp 11903 89
imp 11904 216
= 1302 345
imp 11906 89
all 11907
imp 11908 89
= 11851 442
imp 11876 1876
imp 11911 89
imp 11912 89
imp 11321 11913
imp 11914 89
imp 11915 89
imp 11910 11916
imp 11917 89
imp 11918 89
all 11919
imp 11920 89
imp 11921 89
all 11922
imp 11923 89
imp 11924 89
all 11925
imp 11926 89
imp 11927 89
all 11928
imp 11929 89
imp 11909 11930
imp 11931 89
imp 11905 11932
imp 11933 89
imp 11900 11934
imp 11841 11935
imp 11816 11936
all 11937
all 11938
= 1654 344
= 2902 127
imp 11941 89
all 11942
imp 11943 89
imp 11944 1660
= 128 327
imp 11946 89
all 11947
imp 11948 89
= 1666 1359
imp 2947 1735
imp 11951 89
imp 11952 89
imp 11950 11953
imp 11954 89
imp 11955 89
all 11956
imp 11957 89
imp 11958 89
all 11959
imp 11960 89
imp 11961 89
all 11962
imp 11963 89
imp 11964 89
all 11965
imp 11966 89
imp 11949 11967
imp 11968 89
imp 11945 11969
imp 11970 89
= 2902 440
imp 11972 89
all 11973
imp 11974 89
imp 11975 191
= 441 327
imp 11977 89
all 11978
imp 11979 89
= 1766 1359
imp 2947 1805
imp 11982 89
imp 11983 89
imp 11981 11984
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
imp 11995 89
all 11996
imp 11997 89
imp 11980 11998
imp 11999 89
imp 11976 12000
imp 12001 89
+ 2105 1
= 12003 440
imp 12004 89
all 12005
imp 12006 89
imp 12007 216
= 441 1250
imp 12009 89
all 12010
imp 12011 89
= 1766 1360
= 169 2324
imp 12014 89
all 12015
imp 12016 89
imp 12017 398
all 12018
all 12019
s 2920
* 12021 5
s 12022
= 402 12023
imp 12024 89
all 12025
imp 12026 89
* 1 12023
+ 12028 316
= 17 12029
imp 12030 89
all 12031
imp 12032 89
imp 12033 89
imp 12027 12034
imp 12035 89
imp 12036 89
imp 12020 12037
imp 12038 89
imp 12039 89
imp 373 12040
imp 12041 89
imp 12042 89
all 12043
imp 12044 89
imp 12045 89
all 12046
imp 12047 89
imp 12048 1879
imp 12049 89
imp 12050 89
imp 12013 12051
imp 12052 89
imp 12053 89
all 12054
imp 12055 89
imp 12056 89
all 12057
imp 12058 89
imp 12059 89
all 12060
imp 12061 89
imp 12062 89
all 12063
imp 12064 89
imp 12012 12065
imp 12066 89
imp 12008 12067
imp 12068 89
imp 12002 12069
imp 11971 12070
imp 11940 12071
all 12072
all 12073
all 12074
spec 1907 127 3362
spec 12075 112 12076
spec 11939 1 12077
spec 11814 17 12078
spec 11690 5 12079
mp 2092 12080 3362
mp 11580 12081 3362
mp 11558 12082 3362
mp 11533 3362 12083
intro 12084
gen 12085
mp 2094 11508 12086
intro 12087
dne 12088
mp 2215 3362 12089
intro 12090
imp 1832 191
imp 1869 1805
imp 12093 89
imp 12094 89
imp 1834 12095
imp 12096 89
imp 12097 89
all 12098
imp 12099 89
imp 12100 89
all 12101
imp 12102 89
imp 12103 89
all 12104
imp 12105 89
imp 12106 89
all 12107
imp 12108 89
imp 993 12109
imp 12110 89
imp 12092 12111
imp 12112 89
= 1 18
= 13 51
= 477 112
imp 12116 89
all 12117
imp 12118 89
imp 12119 1430
= 113 112
imp 12121 89
all 12122
imp 12123 89
= 1955 478
imp 2004 1487
imp 12126 89
imp 12127 89
imp 1277 12128
imp 12129 89
imp 12130 89
imp 12125 12131
imp 12132 89
imp 12133 89
all 12134
imp 12135 89
imp 12136 89
all 12137
imp 12138 89
imp 12139 89
all 12140
imp 12141 89
imp 12142 89
all 12143
imp 12144 89
imp 12124 12145
imp 12146 89
imp 12120 12147
imp 12148 89
imp 12119 1660
imp 1277 2007
imp 12151 89
imp 12152 89
imp 12125 12153
imp 12154 89
imp 12155 89
all 12156
imp 12157 89
imp 12158 89
all 12159
imp 12160 89
imp 12161 89
all 12162
imp 12163 89
imp 12164 89
all 12165
imp 12166 89
imp 12124 12167
imp 12168 89
imp 12150 12169
imp 12170 89
= 441 127
imp 12172 89
all 12173
imp 12174 89
imp 12175 7084
= 128 127
imp 12177 89
all 12178
imp 12179 89
= 1666 642
imp 1980 10952
imp 12182 89
imp 12183 89
imp 12181 12184
imp 12185 89
imp 12186 89
all 12187
imp 12188 89
imp 12189 89
all 12190
imp 12191 89
imp 12192 89
all 12193
imp 12194 89
imp 12195 89
all 12196
imp 12197 89
imp 12180 12198
imp 12199 89
imp 12176 12200
imp 12201 89
imp 12175 191
imp 1980 2245
imp 12204 89
imp 12205 89
imp 12181 12206
imp 12207 89
imp 12208 89
all 12209
imp 12210 89
imp 12211 89
all 12212
imp 12213 89
imp 12214 89
all 12215
imp 12216 89
imp 12217 89
all 12218
imp 12219 89
imp 12180 12220
imp 12221 89
imp 12203 12222
imp 12223 89
imp 12224 3270
imp 12202 12225
= 402 316
imp 12227 89
all 12228
imp 12229 89
imp 12230 1660
= 352 316
imp 12232 89
all 12233
imp 12234 89
= 357 344
imp 1691 11060
imp 12237 89
imp 12238 89
imp 12236 12239
imp 12240 89
imp 12241 89
all 12242
imp 12243 89
imp 12244 89
all 12245
imp 12246 89
imp 12247 89
all 12248
imp 12249 89
imp 12250 89
all 12251
imp 12252 89
imp 12235 12253
imp 12254 89
imp 12231 12255
imp 12256 89
imp 12230 191
imp 1691 515
imp 12259 89
imp 12260 89
imp 12236 12261
imp 12262 89
imp 12263 89
all 12264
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
imp 12235 12275
imp 12276 89
imp 12258 12277
imp 12278 89
imp 12279 104
imp 12257 12280
all 12281
= 2424 112
imp 12283 89
all 12284
imp 12285 89
imp 12286 1660
= 113 478
imp 12288 89
all 12289
imp 12290 89
= 1955 327
imp 2458 2007
imp 12293 89
imp 12294 89
imp 12292 12295
imp 12296 89
imp 12297 89
all 12298
imp 12299 89
imp 12300 89
all 12301
imp 12302 89
imp 12303 89
all 12304
imp 12305 89
imp 12306 89
all 12307
imp 12308 89
imp 12291 12309
imp 12310 89
imp 12287 12311
imp 12312 89
imp 12286 191
imp 2458 2032
imp 12315 89
imp 12316 89
imp 12292 12317
imp 12318 89
imp 12319 89
all 12320
imp 12321 89
imp 12322 89
all 12323
imp 12324 89
imp 12325 89
all 12326
imp 12327 89
imp 12328 89
all 12329
imp 12330 89
imp 12291 12331
imp 12332 89
imp 12314 12333
imp 12334 89
imp 12335 104
imp 12313 12336
all 12337
all 12338
spec 2058 17 3362
spec 12339 17 12340
spec 12282 5 12341
spec 12226 51 12342
= 7 127
imp 12344 89
all 12345
imp 12346 89
imp 12347 7084
= 1666 127
imp 1457 10952
imp 12350 89
imp 12351 89
imp 12349 12352
imp 12353 89
imp 12354 89
all 12355
imp 12356 89
imp 12357 89
all 12358
imp 12359 89
imp 12360 89
all 12361
imp 12362 89
imp 12363 89
all 12364
imp 12365 89
imp 1061 12366
imp 12367 89
imp 12348 12368
imp 12369 89
subst 12370 112 17 3362 3362
mp 12171 12343 12371
spec 2085 17 3362
mp 12149 12372 12373
subst 5103 5 51 12374 5179
= 231 51
imp 1826 191
imp 1760 12377
imp 10757 191
imp 10730 12379
all 12380
spec 1944 112 3362
spec 12381 168 12382
spec 12378 1 12383
= 7 440
imp 12385 89
all 12386
imp 12387 89
subst 10899 112 17 3362 10901
spec 92 168 3362
subst 12388 17 112 12389 12390
mp 2090 12384 12391
mp 2156 12392 3362
subst 3888 1 0 12393 4022
add0 51
law 12395
subst 12376 0 1 12394 12396
subst 12115 51 5 12375 12397
refl 8
law 12399
subst 12114 8 51 12398 12400
imp 12388 1430
= 1766 127
imp 1802 1487
imp 12404 89
imp 12405 89
imp 1457 12406
imp 12407 89
imp 12408 89
imp 12403 12409
imp 12410 89
imp 12411 89
all 12412
imp 12413 89
imp 12414 89
all 12415
imp 12416 89
imp 12417 89
all 12418
imp 12419 89
imp 12420 89
all 12421
imp 12422 89
imp 9658 12423
imp 12424 89
imp 12402 12425
imp 12426 89
= 237 193
refl 168
law 12429
subst 12428 17 112 12389 12430
spec 2085 168 3362
subst 12427 168 237 12431 12432
subst 12113 51 8 12401 12433
mp 2215 3362 12434
intro 12435
mp 11483 12091 12436
intro 12437
dne 12438
mp 2215 3362 12439
intro 12440
= 13 0
imp 2266 191
imp 1659 12443
spec 12381 17 12382
spec 12444 5 12445
mp 1949 12446 3362
mp 2028 12447 3362
subst 5103 5 0 12448 5179
= 2 0
= 113 237
imp 12451 89
all 12452
imp 12453 89
imp 1061 11494
imp 1659 12455
= 2424 5
imp 12457 89
all 12458
imp 12459 89
imp 108 12460
imp 10730 12461
all 12462
spec 125 237 3362
spec 12463 17 12464
spec 12456 168 12465
mp 1949 12466 3362
spec 102 17 3362
mp 12454 12467 12468
mp 2090 12384 12469
mp 2156 12470 3362
subst 3888 1 0 12471 4022
subst 12450 0 1 12472 5968
subst 12442 0 5 12449 12473
subst 12114 8 0 12474 12400
= 1828 5
imp 12476 89
all 12477
imp 12478 89
imp 12479 597
= 8 326
imp 12481 89
all 12482
imp 12483 89
= 599 345
imp 1869 679
imp 12486 89
imp 12487 89
imp 12485 12488
imp 12489 89
imp 12490 89
all 12491
imp 12492 89
imp 12493 89
all 12494
imp 12495 89
imp 12496 89
all 12497
imp 12498 89
imp 12499 89
all 12500
imp 12501 89
imp 12484 12502
imp 12503 89
imp 12480 12504
imp 12505 89
imp 12479 12506
spec 702 237 3362
spec 12507 168 12508
= 1828 6
imp 12510 89
all 12511
imp 12512 89
imp 11494 12513
spec 175 237 3362
spec 12514 17 12515
mp 1949 12516 3362
mp 2161 12509 12517
subst 12113 0 8 12475 12518
mp 2215 3362 12519
intro 12520
mp 11482 12441 12521
intro 12522
dne 12523
intro 12524
intro 12525
gen 12526
gen 12527
gen 12528
gen 12529
mp 2221 11481 12530
intro 12531
spec 1239 1 3362
= 169 17
imp 12534 89
all 12535
imp 12536 89
imp 12537 1430
= 25 17
imp 12539 89
all 12540
imp 12541 89
= 1241 316
imp 1301 1487
imp 12544 89
imp 12545 89
imp 634 12546
imp 12547 89
imp 12548 89
imp 12543 12549
imp 12550 89
imp 12551 89
all 12552
imp 12553 89
imp 12554 89
all 12555
imp 12556 89
imp 12557 89
all 12558
imp 12559 89
imp 12560 89
all 12561
imp 12562 89
imp 12542 12563
imp 12564 89
imp 12538 12565
imp 12566 89
* 52 51
= 12568 1
+ 5 0
= 12570 5
+ 17 0
= 12572 17
= 1482 5
imp 12574 12149
imp 1540 12575
imp 1636 12576
imp 1636 12577
imp 12573 12578
+ 112 0
= 12580 112
imp 8783 89
imp 476 12582
imp 12583 89
imp 12584 89
imp 373 12585
imp 12586 89
imp 12587 89
all 12588
imp 12589 89
imp 12590 89
all 12591
imp 12592 89
imp 2693 89
imp 476 12594
imp 12595 89
imp 12596 89
imp 373 12597
imp 12598 89
imp 12599 89
all 12600
imp 12601 89
imp 12602 89
all 12603
imp 12604 89
imp 12175 1430
imp 1726 1487
imp 12607 89
imp 12608 89
imp 1980 12609
imp 12610 89
imp 12611 89
imp 12181 12612
imp 12613 89
imp 12614 89
all 12615
imp 12616 89
imp 12617 89
all 12618
imp 12619 89
imp 12620 89
all 12621
imp 12622 89
imp 12623 89
all 12624
imp 12625 89
imp 12180 12626
imp 12627 89
imp 12606 12628
imp 12629 89
imp 1483 12630
imp 1540 12631
imp 12605 12632
imp 12593 12633
imp 12581 12634
all 12635
+ 127 0
= 12637 127
imp 12230 1430
imp 469 1487
imp 12640 89
imp 12641 89
imp 1691 12642
imp 12643 89
imp 12644 89
imp 12236 12645
imp 12646 89
imp 12647 89
all 12648
imp 12649 89
imp 12650 89
all 12651
imp 12652 89
imp 12653 89
all 12654
imp 12655 89
imp 12656 89
all 12657
imp 12658 89
imp 12235 12659
imp 12660 89
imp 12639 12661
imp 12662 89
imp 1483 12663
imp 1540 12664
imp 670 12665
imp 1457 12666
imp 12638 12667
all 12668
all 12669
= 2424 478
imp 12671 89
all 12672
imp 12673 89
imp 12674 1430
= 1309 478
imp 12676 89
all 12677
imp 12678 89
= 1314 327
imp 1387 1487
imp 12681 89
imp 12682 89
imp 2458 12683
imp 12684 89
imp 12685 89
imp 12680 12686
imp 12687 89
imp 12688 89
all 12689
imp 12690 89
imp 12691 89
all 12692
imp 12693 89
imp 12694 89
all 12695
imp 12696 89
imp 12697 89
all 12698
imp 12699 89
imp 12679 12700
imp 12701 89
imp 12675 12702
imp 12703 89
imp 1483 12704
imp 506 12705
imp 1301 12706
imp 634 12707
imp 12543 12708
all 12709
all 12710
all 12711
= 1302 642
imp 12713 89
all 12714
imp 12715 89
imp 12716 1307
= 4910 642
imp 12718 89
all 12719
imp 12720 89
= 7327 334
imp 7352 1393
imp 12723 89
imp 12724 89
imp 1351 12725
imp 12726 89
imp 12727 89
imp 12722 12728
imp 12729 89
imp 12730 89
all 12731
imp 12732 89
imp 12733 89
all 12734
imp 12735 89
imp 12736 89
all 12737
imp 12738 89
imp 12739 89
all 12740
imp 12741 89
imp 12721 12742
imp 12743 89
imp 12717 12744
imp 12745 89
imp 508 12746
imp 506 12747
imp 2004 12748
imp 1277 12749
imp 12125 12750
all 12751
all 12752
all 12753
all 12754
= 346 478
imp 12756 89
all 12757
imp 12758 89
imp 12759 1307
= 1309 344
imp 12761 89
all 12762
imp 12763 89
= 1314 358
imp 431 1396
imp 12766 89
imp 12767 89
imp 12765 12768
imp 12769 89
imp 12770 89
all 12771
imp 12772 89
imp 12773 89
all 12774
imp 12775 89
imp 12776 89
all 12777
imp 12778 89
imp 12779 89
all 12780
imp 12781 89
imp 12764 12782
imp 12783 89
imp 12760 12784
imp 12785 89
imp 508 12786
imp 506 12787
imp 1301 12788
imp 1980 12789
imp 10635 12790
all 12791
all 12792
all 12793
all 12794
all 12795
spec 1428 5 3362
spec 12796 5 12797
spec 12755 51 12798
spec 12712 0 12799
spec 12670 1 12800
spec 12636 1 12801
spec 12579 51 12802
add0 5
law 12804
mp 12571 12803 12805
mp 1195 12806 3362
mp 1195 12807 3362
mp 722 12808 3362
* 5 51
* 12810 51
= 12811 1
spec 53 1 3362
= 12811 52
refl 12568
law 12815
subst 12814 52 1 12813 12816
subst 12812 52 1 12813 12817
mp 12569 12809 12818
mp 12567 3362 12819
intro 12820
gen 12821
mp 1238 12533 12822
intro 12823
dne 12824
gen 12825
mp 2086 12532 12826
intro 12827
= 477 609
imp 12829 89
all 12830
imp 12831 89
+ 614 112
= 17 12833
imp 12834 89
all 12835
imp 12836 89
imp 12837 89
imp 12832 12838
imp 12839 89
imp 12840 89
imp 607 12841
imp 12842 89
imp 12843 89
imp 373 12844
imp 12845 89
imp 12846 89
all 12847
imp 12848 89
imp 12849 89
all 12850
imp 12851 89
imp 12852 89
all 12853
spec 1239 127 3362
= 127 112
imp 506 89
all 12857
spec 1239 17 3362
= 316 127
= 69 193
imp 12861 89
all 12862
= 59 0
imp 12864 89
spec 198 59 3362
= 0 59
imp 730 10537
spec 189 0 3362
spec 12868 59 12869
= 231 148
imp 12871 89
all 12872
imp 12873 89
imp 730 12874
imp 924 12875
spec 737 5 3362
spec 12876 1 12877
= 477 1701
imp 12879 89
all 12880
imp 12881 89
+ 1706 112
= 17 12883
imp 12884 89
all 12885
imp 12886 89
imp 12887 89
imp 12882 12888
imp 12889 89
imp 12890 89
imp 1698 12891
imp 12892 89
imp 12893 89
imp 373 12894
imp 12895 89
imp 12896 89
all 12897
imp 12898 89
imp 12899 89
all 12900
imp 12901 89
imp 12902 730
spec 1910 478 3362
spec 12903 5 12904
mp 2004 12905 3362
mp 726 12878 12906
= 17 8100
imp 12908 89
all 12909
imp 12910 89
imp 12911 89
imp 8099 12912
imp 12913 89
imp 12914 89
imp 641 12915
imp 12916 89
imp 12917 89
imp 373 12918
imp 12919 89
imp 12920 89
all 12921
imp 12922 89
imp 12923 89
all 12924
imp 12925 89
imp 12926 730
spec 1910 112 3362
spec 12927 1 12928
mp 506 12929 3362
mp 730 12907 12930
mp 734 12870 12931
= 1 69
subst 12933 59 0 3362 10360
mp 12867 12932 12934
intro 12935
mp 12865 12866 12936
= 478 316
* 478 193
* 316 193
= 12939 12940
* 642 193
= 12942 12939
= 642 478
imp 12943 12944
* 344 193
= 12946 221
= 344 5
imp 12947 12948
all 12949
spec 229 478 3362
spec 12950 316 12951
spec 12945 1 12952
* 642 1
* 478 1
= 12954 12955
* 642 795
= 12957 1
* 69 478
* 316 69
* 795 642
= 12961 1
* 69 316
* 795 478
= 12964 1
* 17 316
* 5 12966
* 478 795
= 1 12968
= 12968 1
* 5 17
* 316 12971
* 17 112
* 478 12973
= 12974 1
* 316 17
* 5 12976
* 478 112
* 17 12978
= 12979 70
* 1 478
= 12955 12981
spec 66 316 3362
spec 12982 17 12983
refl 12977
law 12985
subst 12980 12976 12966 12984 12986
* 5 316
* 12988 17
* 17 478
* 12990 1
* 17 12955
= 12991 12992
* 148 1
* 112 59
= 12994 12995
all 12996
spec 86 5 3362
spec 12997 316 12998
spec 12993 17 12999
* 316 5
* 13001 17
* 478 17
* 13003 112
* 1 112
= 13004 13005
spec 12982 5 12983
refl 13002
law 13008
subst 13006 13001 12988 13007 13009
= 1 13004
* 13003 1
* 478 70
= 13012 13013
* 642 5
* 13015 1
* 642 59
= 13016 13017
all 13018
spec 86 316 3362
spec 13019 5 13020
spec 13014 17 13021
subst 13011 13002 12972 13022 13009
subst 12975 13002 12989 13010 13023
subst 12975 12989 12977 13000 13024
subst 12975 12977 12967 12987 13025
= 12968 12955
= 739 13005
spec 66 17 3362
spec 13028 5 13029
refl 12960
law 13031
subst 13027 69 12971 13030 13032
subst 12970 12972 12967 13026 13033
subst 12969 12960 12967 13034 13032
* 12971 316
* 12973 1
* 17 739
= 13037 13038
spec 12997 17 12998
spec 13039 316 13040
= 12964 12981
refl 12963
law 13043
subst 13042 69 12971 13030 13044
subst 12965 13036 12967 13041 13045
subst 12965 12967 12960 13035 13046
= 1 12964
= 2424 444
imp 13049 89
all 13050
imp 13051 89
+ 449 478
= 17 13053
imp 13054 89
all 13055
imp 13056 89
imp 13057 89
imp 13052 13058
imp 13059 89
imp 13060 89
imp 439 13061
imp 13062 89
imp 13063 89
imp 373 13064
imp 13065 89
imp 13066 89
all 13067
imp 13068 89
imp 13069 89
all 13070
imp 13071 89
= 11657 344
= 316 0
imp 7524 13074
* 59 327
= 13076 17
imp 13077 89
imp 506 13078
imp 13079 89
imp 13080 89
imp 7556 13081
imp 13082 89
imp 13083 89
imp 2947 13084
imp 13085 89
imp 13086 89
imp 7532 13087
imp 13088 89
imp 13089 89
all 13090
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
imp 7530 13101
imp 13102 89
imp 13075 13103
imp 13104 89
= 478 0
imp 7779 13106
* 59 334
= 13108 17
imp 13109 89
imp 506 13110
imp 13111 89
imp 13112 89
imp 7811 13113
imp 13114 89
imp 13115 89
imp 2599 13116
imp 13117 89
imp 13118 89
imp 7787 13119
imp 13120 89
imp 13121 89
all 13122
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
imp 7785 13133
imp 13134 89
imp 13107 13135
imp 13136 89
+ 344 316
= 13138 327
= 1302 1362
imp 13140 89
all 13141
imp 13142 89
+ 1367 642
= 17 13144
imp 13145 89
all 13146
imp 13147 89
imp 13148 89
imp 13143 13149
imp 13150 89
imp 13151 89
imp 1358 13152
imp 13153 89
imp 13154 89
imp 373 13155
imp 13156 89
imp 13157 89
all 13158
imp 13159 89
imp 13160 89
all 13161
imp 13162 89
* 739 478
= 13164 127
imp 12852 13165
imp 13072 13166
imp 13163 13167
imp 13139 13168
imp 13137 13169
= 642 0
imp 7985 13171
* 59 358
= 13173 17
imp 13174 89
imp 506 13175
imp 13176 89
imp 13177 89
imp 8017 13178
imp 13179 89
imp 13180 89
imp 2351 13181
imp 13182 89
imp 13183 89
imp 7993 13184
imp 13185 89
imp 13186 89
all 13187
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
imp 7991 13198
imp 13199 89
imp 13172 13200
imp 13201 89
+ 327 478
= 13203 334
= 346 1326
imp 13205 89
all 13206
imp 13207 89
+ 1331 344
= 17 13209
imp 13210 89
all 13211
imp 13212 89
imp 13213 89
imp 13208 13214
imp 13215 89
imp 13216 89
imp 1323 13217
imp 13218 89
imp 13219 89
imp 373 13220
imp 13221 89
imp 13222 89
all 13223
imp 13224 89
imp 13225 89
all 13226
imp 13227 89
= 477 1252
imp 13229 89
all 13230
imp 13231 89
+ 1257 112
= 17 13233
imp 13234 89
all 13235
imp 13236 89
imp 13237 89
imp 13232 13238
imp 13239 89
imp 13240 89
imp 1249 13241
imp 13242 89
imp 13243 89
imp 373 13244
imp 13245 89
imp 13246 89
all 13247
imp 13248 89
imp 13249 89
all 13250
imp 13251 89
= 11585 316
imp 13252 13253
imp 1387 13254
imp 13228 13255
imp 13204 13256
imp 13202 13257
all 13258
= 344 0
imp 9811 13260
* 59 1359
= 13262 17
imp 13263 89
imp 506 13264
imp 13265 89
imp 13266 89
imp 9843 13267
imp 13268 89
imp 13269 89
imp 2759 13270
imp 13271 89
imp 13272 89
imp 9819 13273
imp 13274 89
imp 13275 89
all 13276
imp 13277 89
imp 13278 89
all 13279
imp 13280 89
imp 13281 89
all 13282
imp 13283 89
imp 13284 89
all 13285
imp 13286 89
imp 9817 13287
imp 13288 89
imp 13261 13289
imp 13290 89
+ 334 642
= 13292 358
imp 12902 1389
imp 7352 13294
imp 431 13295
imp 13293 13296
imp 13291 13297
all 13298
all 13299
= 327 0
imp 9939 13301
* 59 432
= 13303 17
imp 13304 89
imp 506 13305
imp 13306 89
imp 13307 89
imp 9971 13308
imp 13309 89
imp 13310 89
imp 7245 13311
imp 13312 89
imp 13313 89
imp 9947 13314
imp 13315 89
imp 13316 89
all 13317
imp 13318 89
imp 13319 89
all 13320
imp 13321 89
imp 13322 89
all 13323
imp 13324 89
imp 13325 89
all 13326
imp 13327 89
imp 9945 13328
imp 13329 89
imp 13302 13330
imp 13331 89
imp 506 13077
imp 7556 13333
imp 2947 13334
imp 7532 13335
imp 13332 13336
all 13337
all 13338
all 13339
= 7403 432
imp 13341 89
all 13342
imp 13343 89
imp 13344 1307
+ 432 1
= 13346 403
imp 13347 89
all 13348
imp 13349 89
+ 374 112
= 13351 2323
= 441 7220
imp 13353 89
all 13354
imp 13355 89
+ 7225 127
= 17 13357
imp 13358 89
all 13359
imp 13360 89
imp 13361 89
imp 13356 13362
imp 13363 89
imp 13364 89
imp 7217 13365
imp 13366 89
imp 13367 89
imp 373 13368
imp 13369 89
imp 13370 89
all 13371
imp 13372 89
imp 13373 89
all 13374
imp 13375 89
imp 13376 1393
imp 13377 89
imp 13378 89
imp 7448 13379
imp 13380 89
imp 13381 89
imp 13352 13382
imp 13383 89
imp 13384 89
all 13385
imp 13386 89
imp 13387 89
all 13388
imp 13389 89
imp 13390 89
all 13391
imp 13392 89
imp 13393 89
all 13394
imp 13395 89
imp 13350 13396
imp 13397 89
imp 13345 13398
imp 13399 89
imp 7811 1642
imp 2599 13401
imp 7787 13402
imp 13400 13403
all 13404
all 13405
all 13406
all 13407
= 7658 478
imp 13409 89
all 13410
imp 13411 89
imp 13412 1307
= 1309 1316
imp 13414 89
all 13415
imp 13416 89
= 1314 2564
imp 7703 1396
imp 13419 89
imp 13420 89
imp 13418 13421
imp 13422 89
imp 13423 89
all 13424
imp 13425 89
imp 13426 89
all 13427
imp 13428 89
imp 13429 89
all 13430
imp 13431 89
imp 13432 89
all 13433
imp 13434 89
imp 13417 13435
imp 13436 89
imp 13413 13437
imp 13438 89
= 1241 403
imp 2351 1643
imp 13440 13441
imp 13439 13442
all 13443
all 13444
all 13445
all 13446
all 13447
spec 1652 344 3362
spec 13448 642 13449
spec 13408 316 13450
spec 13340 127 13451
spec 13300 112 13452
spec 13259 17 13453
spec 13170 5 13454
mp 13105 13455 3362
mp 13073 13456 3362
mp 13072 13457 3362
mp 1980 13458 3362
mp 670 13459 3362
subst 13048 12963 112 13460 13044
subst 3882 12963 12960 13047 13461
imp 7524 13106
imp 7556 13113
imp 13464 89
imp 13465 89
imp 2947 13466
imp 13467 89
imp 13468 89
imp 7532 13469
imp 13470 89
imp 13471 89
all 13472
imp 13473 89
imp 13474 89
all 13475
imp 13476 89
imp 13477 89
all 13478
imp 13479 89
imp 13480 89
all 13481
imp 13482 89
imp 7530 13483
imp 13484 89
imp 13463 13485
imp 13486 89
imp 7779 13171
imp 7811 13178
imp 13489 89
imp 13490 89
imp 2599 13491
imp 13492 89
imp 13493 89
imp 7787 13494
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
imp 13505 89
all 13506
imp 13507 89
imp 7785 13508
imp 13509 89
imp 13488 13510
imp 13511 89
* 739 642
= 13513 127
imp 12852 13514
imp 13072 13515
imp 13163 13516
imp 13139 13517
imp 13512 13518
imp 7985 13260
imp 8017 13267
imp 13521 89
imp 13522 89
imp 2351 13523
imp 13524 89
imp 13525 89
imp 7993 13526
imp 13527 89
imp 13528 89
all 13529
imp 13530 89
imp 13531 89
all 13532
imp 13533 89
imp 13534 89
all 13535
imp 13536 89
imp 13537 89
all 13538
imp 13539 89
imp 7991 13540
imp 13541 89
imp 13520 13542
imp 13543 89
= 1388 316
imp 13252 13545
imp 1387 13546
imp 13228 13547
imp 13204 13548
imp 13544 13549
all 13550
imp 9811 13301
imp 9843 13308
imp 13553 89
imp 13554 89
imp 2759 13555
imp 13556 89
imp 13557 89
imp 9819 13558
imp 13559 89
imp 13560 89
all 13561
imp 13562 89
imp 13563 89
all 13564
imp 13565 89
imp 13566 89
all 13567
imp 13568 89
imp 13569 89
all 13570
imp 13571 89
imp 9817 13572
imp 13573 89
imp 13552 13574
imp 13575 89
imp 12902 13077
imp 7352 13577
imp 431 13578
imp 13293 13579
imp 13576 13580
all 13581
all 13582
= 334 0
imp 9939 13584
* 59 403
= 13586 17
imp 13587 89
imp 506 13588
imp 13589 89
imp 13590 89
imp 9971 13591
imp 13592 89
imp 13593 89
imp 7245 13594
imp 13595 89
imp 13596 89
imp 9947 13597
imp 13598 89
imp 13599 89
all 13600
imp 13601 89
imp 13602 89
all 13603
imp 13604 89
imp 13605 89
all 13606
imp 13607 89
imp 13608 89
all 13609
imp 13610 89
imp 9945 13611
imp 13612 89
imp 13585 13613
imp 13614 89
imp 506 13109
imp 7556 13616
imp 2947 13617
imp 7532 13618
imp 13615 13619
all 13620
all 13621
all 13622
spec 13408 478 13450
spec 13623 127 13624
spec 13583 112 13625
spec 13551 17 13626
spec 13519 5 13627
mp 13487 13628 3362
mp 13073 13629 3362
mp 13072 13630 3362
mp 1980 13631 3362
mp 670 13632 3362
subst 12962 112 12960 13462 13633
* 5 12990
= 1 12961
* 12971 478
spec 13039 478 13040
* 1 642
= 12961 13639
refl 12959
law 13641
subst 13640 69 12971 13030 13642
subst 12962 13637 13635 13638 13643
subst 13636 12959 13635 13644 13642
* 478 12971
* 642 12973
= 13647 1
* 5 13003
* 642 112
* 17 13650
= 13651 70
= 12954 13639
spec 66 478 3362
spec 13653 17 13654
refl 13649
law 13656
subst 13652 13003 12990 13655 13657
* 5 478
* 13659 17
* 17 642
* 13661 1
* 17 12954
= 13662 13663
spec 12997 478 12998
spec 13664 17 13665
* 478 5
* 13667 17
* 642 17
* 13669 112
= 13670 13005
spec 13653 5 13654
refl 13668
law 13673
subst 13671 13667 13659 13672 13674
= 1 13670
* 13669 1
* 642 70
= 13677 13678
* 344 5
* 13680 1
* 344 59
= 13681 13682
all 13683
spec 86 478 3362
spec 13684 5 13685
spec 13679 17 13686
subst 13676 13668 13646 13687 13674
subst 13648 13668 13660 13675 13688
subst 13648 13660 13649 13666 13689
subst 13648 13649 13635 13658 13690
= 12957 12954
* 478 69
refl 13693
law 13694
subst 13692 69 12971 13030 13695
subst 12958 13646 13635 13691 13696
subst 12958 13635 12959 13645 13697
subst 12958 12959 12960 13634 13698
subst 12956 69 193 3362 13699
mp 12941 12953 13700
mp 12938 3362 13701
intro 13702
gen 13703
mp 12863 12937 13704
intro 13705
dne 13706
mp 12860 3362 13707
intro 13708
gen 13709
mp 12858 12859 13710
intro 13711
dne 13712
mp 12856 3362 13713
intro 13714
gen 13715
mp 12854 12855 13716
intro 13717
dne 13718
mp 5864 3362 13719
intro 13720
gen 13721
mp 12854 12855 13722
intro 13723
dne 13724
mp 37 3362 13725
intro 13726
gen 13727
mp 1953 11503 13728
intro 13729
dne 13730
mp 104 3362 13731
intro 13732
spec 12444 1 12445
mp 1949 13734 3362
mp 2053 13735 3362
subst 3888 1 0 13736 4022
subst 3270 0 1 13737 12448
mp 104 3362 13738
intro 13739
mp 11482 13733 13740
intro 13741
dne 13742
intro 13743
intro 13744
gen 13745
gen 13746
gen 13747
gen 13748
mp 2059 12828 13749
intro 13750
mp 1916 3362 3362
intro 13752
intro 13753
mp 1939 3362 13754
intro 13755
dne 13756
mp 1915 13757 3362
intro 13758
intro 13759
gen 13760
gen 13761
gen 13762
mp 1945 13751 13763
intro 13764
imp 1567 730
all 13766
imp 1910 13767
all 13768
imp 1540 730
all 13770
ind 1910
spec 1542 1 3362
mp 1540 13773 3362
subst 3888 1 51 13774 4022
spec 235 0 3362
subst 730 51 1 13775 13776
intro 13777
gen 13778
mp 13771 13772 13779
= 169 643
imp 13781 89
all 13782
imp 13783 89
imp 13784 398
all 13785
all 13786
imp 8611 89
imp 13787 13788
imp 13789 89
imp 13790 89
imp 373 13791
imp 13792 89
imp 13793 89
all 13794
imp 13795 89
imp 13796 89
all 13797
imp 13798 89
= 5 242
imp 13800 89
imp 506 13801
imp 13802 89
imp 13803 89
all 13804
imp 13805 89
imp 13799 13806
spec 1611 5 3362
spec 13807 1 13808
mp 1567 13809 3362
subst 5103 5 1602 3362 5179
= 231 237
imp 13812 89
all 13813
imp 13814 89
= 231 440
imp 13816 89
all 13817
imp 13818 89
= 231 994
imp 13820 89
all 13821
imp 13822 89
imp 730 13823
imp 13819 13824
spec 737 168 3362
spec 13825 1 13826
spec 235 17 3362
mp 13815 13827 13828
imp 506 730
spec 13830 1 3362
mp 1601 13831 3362
mp 730 13829 13832
subst 730 1602 5 13811 13833
intro 13834
mp 1603 3362 3362
intro 13836
intro 13837
mp 1605 3362 13838
intro 13839
dne 13840
mp 1603 13835 13841
intro 13842
mp 1601 3362 3362
intro 13844
intro 13845
mp 1605 3362 13846
intro 13847
dne 13848
mp 1601 13843 13849
intro 13850
mp 1606 13851 3362
mp 726 3362 13852
intro 13853
gen 13854
mp 1608 13810 13855
intro 13856
dne 13857
intro 13858
gen 13859
intro 13860
gen 13861
mp 13769 13780 13862
mp 1911 13765 13863
intro 13864
imp 11649 10862
imp 11116 10874
imp 13867 89
imp 13868 89
imp 10807 13869
imp 13870 89
imp 13871 89
imp 11656 13872
imp 13873 89
imp 13874 89
all 13875
imp 13876 89
imp 13877 89
all 13878
imp 13879 89
imp 13880 89
all 13881
imp 13882 89
imp 13883 89
all 13884
imp 13885 89
imp 11655 13886
imp 13887 89
imp 13866 13888
imp 13889 89
= 9150 0
imp 11780 13891
* 59 9177
= 13893 17
imp 13894 89
imp 506 13895
imp 13896 89
imp 13897 89
imp 11752 13898
imp 13899 89
imp 13900 89
imp 11186 13901
imp 13902 89
imp 13903 89
imp 11786 13904
imp 13905 89
imp 13906 89
all 13907
imp 13908 89
imp 13909 89
all 13910
imp 13911 89
imp 13912 89
all 13913
imp 13914 89
imp 13915 89
all 13916
imp 13917 89
imp 11785 13918
imp 13919 89
imp 13892 13920
imp 13921 89
imp 11904 10510
* 59 9210
= 13924 17
imp 13925 89
imp 506 13926
imp 13927 89
imp 13928 89
imp 11876 13929
imp 13930 89
imp 13931 89
imp 11321 13932
imp 13933 89
imp 13934 89
imp 11910 13935
imp 13936 89
imp 13937 89
all 13938
imp 13939 89
imp 13940 89
all 13941
imp 13942 89
imp 13943 89
all 13944
imp 13945 89
imp 13946 89
all 13947
imp 13948 89
imp 11909 13949
imp 13950 89
imp 13923 13951
imp 13952 89
* 326 1
* 480 13954
* 13955 599
* 643 17
= 13956 13957
* 345 112
s 13959
+ 13960 1
= 13961 9119
imp 13962 89
all 13963
imp 13964 89
+ 9124 13959
= 17 13966
imp 13967 89
all 13968
imp 13969 89
imp 13970 89
imp 13965 13971
imp 13972 89
imp 13973 89
imp 11389 13974
imp 13975 89
imp 13976 89
imp 373 13977
imp 13978 89
imp 13979 89
all 13980
imp 13981 89
imp 13982 89
all 13983
imp 13984 89
* 1250 127
s 13986
+ 13987 1
= 13988 2107
imp 13989 89
all 13990
imp 13991 89
+ 2112 13986
= 17 13993
imp 13994 89
all 13995
imp 13996 89
imp 13997 89
imp 13992 13998
imp 13999 89
imp 14000 89
imp 2104 14001
imp 14002 89
imp 14003 89
imp 373 14004
imp 14005 89
imp 14006 89
all 14007
imp 14008 89
imp 14009 89
all 14010
imp 14011 89
* 1699 316
s 14013
+ 14014 1
= 14015 1777
imp 14016 89
all 14017
imp 14018 89
+ 1782 14013
= 17 14020
imp 14021 89
all 14022
imp 14023 89
imp 14024 89
imp 14019 14025
imp 14026 89
imp 14027 89
imp 1774 14028
imp 14029 89
imp 14030 89
imp 373 14031
imp 14032 89
imp 14033 89
all 14034
imp 14035 89
imp 14036 89
all 14037
imp 14038 89
+ 479 326
= 14040 643
+ 643 479
= 14042 345
* 442 478
s 14044
+ 14045 1
= 14046 1844
imp 14047 89
all 14048
imp 14049 89
+ 1849 14044
= 17 14051
imp 14052 89
all 14053
imp 14054 89
imp 14055 89
imp 14050 14056
imp 14057 89
imp 14058 89
imp 1841 14059
imp 14060 89
imp 14061 89
imp 373 14062
imp 14063 89
imp 14064 89
all 14065
imp 14066 89
imp 14067 89
all 14068
imp 14069 89
= 477 2107
imp 14071 89
all 14072
imp 14073 89
+ 2112 112
= 17 14075
imp 14076 89
all 14077
imp 14078 89
imp 14079 89
imp 14074 14080
imp 14081 89
imp 14082 89
imp 2104 14083
imp 14084 89
imp 14085 89
imp 373 14086
imp 14087 89
imp 14088 89
all 14089
imp 14090 89
imp 14091 89
all 14092
imp 14093 89
* 13957 1
* 14095 1870
= 14096 13959
= 12003 345
imp 14098 89
all 14099
imp 14100 89
= 1870 0
imp 14101 14102
= 346 1250
imp 14104 89
all 14105
imp 14106 89
+ 442 112
= 14108 1360
= 441 11296
imp 14110 89
all 14111
imp 14112 89
+ 11301 127
= 17 14114
imp 14115 89
all 14116
imp 14117 89
imp 14118 89
imp 14113 14119
imp 14120 89
imp 14121 89
imp 11293 14122
imp 14123 89
imp 14124 89
imp 373 14125
imp 14126 89
imp 14127 89
all 14128
imp 14129 89
imp 14130 89
all 14131
imp 14132 89
+ 327 344
* 59 14134
= 14135 17
imp 14136 89
imp 506 14137
imp 14138 89
imp 14139 89
imp 14133 14140
imp 14141 89
imp 14142 89
imp 12048 14143
imp 14144 89
imp 14145 89
imp 14109 14146
imp 14147 89
imp 14148 89
all 14149
imp 14150 89
imp 14151 89
all 14152
imp 14153 89
imp 14154 89
all 14155
imp 14156 89
imp 14157 89
all 14158
imp 14159 89
imp 14107 14160
imp 14161 89
imp 14103 14162
imp 14163 89
imp 14097 14164
imp 14094 14165
imp 14039 14166
imp 14070 14167
imp 14043 14168
+ 345 643
= 14170 1250
* 1360 642
s 14172
+ 14173 1
= 14174 10782
imp 14175 89
all 14176
imp 14177 89
+ 10787 14172
= 17 14179
imp 14180 89
all 14181
imp 14182 89
imp 14183 89
imp 14178 14184
imp 14185 89
imp 14186 89
imp 10779 14187
imp 14188 89
imp 14189 89
imp 373 14190
imp 14191 89
imp 14192 89
all 14193
imp 14194 89
imp 14195 89
all 14196
imp 14197 89
= 477 1777
imp 14199 89
all 14200
imp 14201 89
+ 1782 112
= 17 14203
imp 14204 89
all 14205
imp 14206 89
imp 14207 89
imp 14202 14208
imp 14209 89
imp 14210 89
imp 1774 14211
imp 14212 89
imp 14213 89
imp 373 14214
imp 14215 89
imp 14216 89
all 14217
imp 14218 89
imp 14219 89
all 14220
imp 14221 89
= 10869 13986
+ 1775 1
= 14224 1250
imp 14225 89
all 14226
imp 14227 89
= 9076 0
imp 14228 14229
= 2902 1699
imp 14231 89
all 14232
imp 14233 89
+ 1360 112
= 14235 1324
= 169 2732
imp 14237 89
all 14238
imp 14239 89
imp 14240 398
all 14241
all 14242
s 2572
* 14244 5
s 14245
= 402 14246
imp 14247 89
all 14248
imp 14249 89
* 1 14246
+ 14251 316
= 17 14252
imp 14253 89
all 14254
imp 14255 89
imp 14256 89
imp 14250 14257
imp 14258 89
imp 14259 89
imp 14243 14260
imp 14261 89
imp 14262 89
imp 373 14263
imp 14264 89
imp 14265 89
all 14266
imp 14267 89
imp 14268 89
all 14269
imp 14270 89
= 441 12023
imp 14272 89
all 14273
imp 14274 89
+ 12028 127
= 17 14276
imp 14277 89
all 14278
imp 14279 89
imp 14280 89
imp 14275 14281
imp 14282 89
imp 14283 89
imp 12020 14284
imp 14285 89
imp 14286 89
imp 373 14287
imp 14288 89
imp 14289 89
all 14290
imp 14291 89
imp 14292 89
all 14293
imp 14294 89
+ 334 327
* 59 14296
= 14297 17
imp 14298 89
imp 506 14299
imp 14300 89
imp 14301 89
imp 14295 14302
imp 14303 89
imp 14304 89
imp 14271 14305
imp 14306 89
imp 14307 89
imp 14236 14308
imp 14309 89
imp 14310 89
all 14311
imp 14312 89
imp 14313 89
all 14314
imp 14315 89
imp 14316 89
all 14317
imp 14318 89
imp 14319 89
all 14320
imp 14321 89
imp 14234 14322
imp 14323 89
imp 14230 14324
imp 14325 89
imp 14223 14326
imp 14222 14327
imp 11116 14328
imp 14198 14329
imp 14171 14330
all 14331
+ 1250 345
= 14333 1699
= 477 1844
imp 14335 89
all 14336
imp 14337 89
+ 1849 112
= 17 14339
imp 14340 89
all 14341
imp 14342 89
imp 14343 89
imp 14338 14344
imp 14345 89
imp 14346 89
imp 1841 14347
imp 14348 89
imp 14349 89
imp 373 14350
imp 14351 89
imp 14352 89
all 14353
imp 14354 89
imp 14355 89
all 14356
imp 14357 89
+ 1842 1
= 14359 1699
imp 14360 89
all 14361
imp 14362 89
= 9177 0
imp 14363 14364
= 2553 442
imp 14366 89
all 14367
imp 14368 89
+ 1324 112
= 14370 404
= 169 7218
imp 14372 89
all 14373
imp 14374 89
imp 14375 398
all 14376
all 14377
s 2324
* 14379 5
s 14380
= 402 14381
imp 14382 89
all 14383
imp 14384 89
* 1 14381
+ 14386 316
= 17 14387
imp 14388 89
all 14389
imp 14390 89
imp 14391 89
imp 14385 14392
imp 14393 89
imp 14394 89
imp 14378 14395
imp 14396 89
imp 14397 89
imp 373 14398
imp 14399 89
imp 14400 89
all 14401
imp 14402 89
imp 14403 89
all 14404
imp 14405 89
= 441 14246
imp 14407 89
all 14408
imp 14409 89
+ 14251 127
= 17 14411
imp 14412 89
all 14413
imp 14414 89
imp 14415 89
imp 14410 14416
imp 14417 89
imp 14418 89
imp 14243 14419
imp 14420 89
imp 14421 89
imp 373 14422
imp 14423 89
imp 14424 89
all 14425
imp 14426 89
imp 14427 89
all 14428
imp 14429 89
+ 358 334
* 59 14431
= 14432 17
imp 14433 89
imp 506 14434
imp 14435 89
imp 14436 89
imp 14430 14437
imp 14438 89
imp 14439 89
imp 14406 14440
imp 14441 89
imp 14442 89
imp 14371 14443
imp 14444 89
imp 14445 89
all 14446
imp 14447 89
imp 14448 89
all 14449
imp 14450 89
imp 14451 89
all 14452
imp 14453 89
imp 14454 89
all 14455
imp 14456 89
imp 14369 14457
imp 14458 89
imp 14365 14459
imp 14460 89
imp 13894 14461
imp 14358 14462
imp 11752 14463
imp 11186 14464
imp 14334 14465
all 14466
all 14467
+ 10780 1
= 14469 442
imp 14470 89
all 14471
imp 14472 89
= 9210 0
imp 14473 14474
= 2304 1360
imp 14476 89
all 14477
imp 14478 89
+ 404 112
= 14480 2920
= 169 7421
imp 14482 89
all 14483
imp 14484 89
imp 14485 398
all 14486
all 14487
s 2732
* 14489 5
s 14490
= 402 14491
imp 14492 89
all 14493
imp 14494 89
* 1 14491
+ 14496 316
= 17 14497
imp 14498 89
all 14499
imp 14500 89
imp 14501 89
imp 14495 14502
imp 14503 89
imp 14504 89
imp 14488 14505
imp 14506 89
imp 14507 89
imp 373 14508
imp 14509 89
imp 14510 89
all 14511
imp 14512 89
imp 14513 89
all 14514
imp 14515 89
= 441 14381
imp 14517 89
all 14518
imp 14519 89
+ 14386 127
= 17 14521
imp 14522 89
all 14523
imp 14524 89
imp 14525 89
imp 14520 14526
imp 14527 89
imp 14528 89
imp 14378 14529
imp 14530 89
imp 14531 89
imp 373 14532
imp 14533 89
imp 14534 89
all 14535
imp 14536 89
imp 14537 89
all 14538
imp 14539 89
+ 1359 358
* 59 14541
= 14542 17
imp 14543 89
imp 506 14544
imp 14545 89
imp 14546 89
imp 14540 14547
imp 14548 89
imp 14549 89
imp 14516 14550
imp 14551 89
imp 14552 89
imp 14481 14553
imp 14554 89
imp 14555 89
all 14556
imp 14557 89
imp 14558 89
all 14559
imp 14560 89
imp 14561 89
all 14562
imp 14563 89
imp 14564 89
all 14565
imp 14566 89
imp 14479 14567
imp 14568 89
imp 14475 14569
imp 14570 89
imp 13925 14571
imp 506 14572
imp 11876 14573
imp 11321 14574
imp 11910 14575
all 14576
all 14577
all 14578
+ 11159 1
= 14580 1360
imp 14581 89
all 14582
imp 14583 89
imp 14584 1307
= 2713 1324
imp 14586 89
all 14587
imp 14588 89
+ 2920 112
= 14590 2572
= 169 7676
imp 14592 89
all 14593
imp 14594 89
imp 14595 398
all 14596
all 14597
s 7218
* 14599 5
s 14600
= 402 14601
imp 14602 89
all 14603
imp 14604 89
* 1 14601
+ 14606 316
= 17 14607
imp 14608 89
all 14609
imp 14610 89
imp 14611 89
imp 14605 14612
imp 14613 89
imp 14614 89
imp 14598 14615
imp 14616 89
imp 14617 89
imp 373 14618
imp 14619 89
imp 14620 89
all 14621
imp 14622 89
imp 14623 89
all 14624
imp 14625 89
= 441 14491
imp 14627 89
all 14628
imp 14629 89
+ 14496 127
= 17 14631
imp 14632 89
all 14633
imp 14634 89
imp 14635 89
imp 14630 14636
imp 14637 89
imp 14638 89
imp 14488 14639
imp 14640 89
imp 14641 89
imp 373 14642
imp 14643 89
imp 14644 89
all 14645
imp 14646 89
imp 14647 89
all 14648
imp 14649 89
imp 14650 1393
imp 14651 89
imp 14652 89
imp 14626 14653
imp 14654 89
imp 14655 89
imp 14591 14656
imp 14657 89
imp 14658 89
all 14659
imp 14660 89
imp 14661 89
all 14662
imp 14663 89
imp 14664 89
all 14665
imp 14666 89
imp 14667 89
all 14668
imp 14669 89
imp 14589 14670
imp 14671 89
imp 14585 14672
imp 14673 89
imp 508 14674
imp 506 14675
imp 14133 14676
imp 12048 14677
imp 14109 14678
all 14679
all 14680
all 14681
all 14682
= 1241 1324
+ 11294 1
= 14685 478
imp 14686 89
all 14687
imp 14688 89
imp 14689 1307
= 1309 404
imp 14691 89
all 14692
imp 14693 89
= 1314 2324
= 169 7882
imp 14696 89
all 14697
imp 14698 89
imp 14699 398
all 14700
all 14701
s 7421
* 14703 5
s 14704
= 402 14705
imp 14706 89
all 14707
imp 14708 89
* 1 14705
+ 14710 316
= 17 14711
imp 14712 89
all 14713
imp 14714 89
imp 14715 89
imp 14709 14716
imp 14717 89
imp 14718 89
imp 14702 14719
imp 14720 89
imp 14721 89
imp 373 14722
imp 14723 89
imp 14724 89
all 14725
imp 14726 89
imp 14727 89
all 14728
imp 14729 89
imp 14730 1396
imp 14731 89
imp 14732 89
imp 14695 14733
imp 14734 89
imp 14735 89
all 14736
imp 14737 89
imp 14738 89
all 14739
imp 14740 89
imp 14741 89
all 14742
imp 14743 89
imp 14744 89
all 14745
imp 14746 89
imp 14694 14747
imp 14748 89
imp 14690 14749
imp 14750 89
imp 508 14751
imp 506 14752
imp 1301 14753
imp 14271 14754
imp 14684 14755
all 14756
all 14757
all 14758
all 14759
all 14760
spec 1428 643 3362
spec 14761 479 14762
spec 14683 599 14763
spec 14579 326 14764
spec 14468 13957 14765
spec 14332 480 14766
spec 14169 13954 14767
= 14042 1
+ 479 316
s 14770
+ 643 478
s 14772
= 14773 193
refl 14771
law 14775
subst 14774 14770 642 3362 14776
+ 316 478
+ 51 14778
+ 51 14779
= 1 14773
= 14773 1
+ 14779 51
+ 478 642
+ 51 14784
+ 14785 51
= 14786 1
+ 14778 51
+ 51 14788
+ 14784 51
+ 51 14790
= 14791 231
= 14790 1
+ 51 478
+ 316 14794
+ 478 231
+ 51 1309
= 14796 14797
+ 642 8
+ 5 4910
= 14799 14800
all 14801
spec 34 316 3362
spec 14802 51 14803
spec 14798 478 14804
+ 478 51
+ 316 14806
+ 642 51
+ 478 14808
= 14809 1309
+ 1 642
= 4910 14811
spec 15 478 3362
spec 14812 51 14813
refl 14807
law 14815
subst 14810 14806 14794 14814 14816
+ 14784 1
+ 478 4910
= 14818 14819
+ 642 5
+ 14821 1
= 14822 14799
all 14823
spec 23 316 3362
spec 14824 478 14825
spec 14820 51 14826
subst 14793 14807 14795 14817 14827
subst 14793 14795 14779 14805 14828
refl 14789
law 14830
subst 14792 14788 14779 14829 14831
+ 14785 1
+ 51 14818
= 14833 14834
+ 51 5
+ 14836 1
+ 51 8
= 14837 14838
all 14839
spec 23 51 3362
spec 14840 14778 14841
spec 14835 51 14842
subst 14787 14789 14780 14832 14843
s 14779
= 1 14786
+ 14779 0
s 14847
+ 14785 0
s 14849
= 14850 193
add0 14779
law 14852
refl 14848
law 14854
subst 14851 14847 14779 14853 14855
addS 14779 0
law 14857
subst 14787 14848 14845 14856 14858
refl 14783
law 14860
subst 14846 14783 14845 14859 14861
= 14772 1
+ 14794 316
+ 51 642
+ 14865 478
= 14866 1
+ 51 9076
+ 51 9177
= 14869 231
spec 14812 316 14813
refl 14868
law 14872
subst 14870 9076 14778 14871 14873
+ 14865 1
+ 51 4910
= 14875 14876
spec 14840 478 14841
spec 14877 316 14878
subst 14867 14868 14779 14874 14879
+ 1 478
= 14772 14881
= 643 1
= 1 14808
= 14808 1
+ 478 0
s 14886
+ 642 0
s 14888
= 14889 193
add0 478
law 14891
refl 14887
law 14893
subst 14890 14886 478 14892 14894
addS 478 0
law 14896
subst 14885 14887 479 14895 14897
refl 14806
law 14899
subst 14884 14806 479 14898 14900
subst 14883 14806 14794 14814 14901
refl 14770
law 14903
subst 14882 479 14794 14902 14904
subst 14863 14864 14779 14880 14905
subst 14774 14770 14779 14906 14776
subst 14782 14845 14783 14862 14907
subst 14782 14783 14780 14844 14908
subst 14781 14771 14780 14909 14776
+ 51 316
+ 14794 14911
+ 14865 14794
= 14913 1
+ 478 14911
+ 51 14915
+ 642 14794
+ 51 14917
= 14918 231
= 14917 1
+ 642 231
= 14921 14876
+ 344 8
+ 5 7526
= 14923 14924
all 14925
spec 34 478 3362
spec 14926 51 14927
spec 14922 316 14928
subst 14920 14868 14779 14874 14929
refl 14916
law 14931
subst 14919 14915 14779 14930 14932
spec 14877 14911 14878
subst 14914 14916 14780 14933 14934
+ 14794 326
+ 14865 479
= 14937 14875
= 479 1
+ 316 51
= 1309 14881
spec 15 316 3362
spec 14941 51 14942
= 1 14806
= 14806 1
+ 316 0
s 14946
= 14887 193
add0 316
law 14949
refl 14947
law 14951
subst 14948 14946 316 14950 14952
addS 316 0
law 14954
subst 14945 14947 326 14953 14955
refl 14940
law 14957
subst 14944 14940 326 14956 14958
subst 14939 14940 14911 14943 14959
refl 14936
law 14961
subst 14938 326 14911 14960 14962
+ 1 479
= 14042 14964
refl 14040
law 14966
subst 14965 479 14794 14902 14967
subst 14769 14936 14912 14963 14968
subst 14769 14912 14780 14935 14969
subst 14769 14780 14771 14910 14970
subst 14769 14771 643 14777 14971
mp 14041 14768 14972
= 477 444
imp 14974 89
all 14975
imp 14976 89
+ 449 112
= 17 14978
imp 14979 89
all 14980
imp 14981 89
imp 14982 89
imp 14977 14983
imp 14984 89
imp 14985 89
imp 439 14986
imp 14987 89
imp 14988 89
imp 373 14989
imp 14990 89
imp 14991 89
all 14992
imp 14993 89
imp 14994 89
all 14995
imp 14996 89
* 442 112
s 14998
+ 14999 1
= 15000 1844
imp 15001 89
all 15002
imp 15003 89
+ 1849 14998
= 17 15005
imp 15006 89
all 15007
imp 15008 89
imp 15009 89
imp 15004 15010
imp 15011 89
imp 15012 89
imp 1841 15013
imp 15014 89
imp 15015 89
imp 373 15016
imp 15017 89
imp 15018 89
all 15019
imp 15020 89
imp 15021 89
all 15022
imp 15023 89
imp 14997 15024
spec 1235 642 3362
spec 15025 17 15026
mp 1980 15027 3362
mp 14039 14973 15028
* 1699 112
s 15030
+ 15031 1
= 15032 1777
imp 15033 89
all 15034
imp 15035 89
+ 1782 15030
= 17 15037
imp 15038 89
all 15039
imp 15040 89
imp 15041 89
imp 15036 15042
imp 15043 89
imp 15044 89
imp 1774 15045
imp 15046 89
imp 15047 89
imp 373 15048
imp 15049 89
imp 15050 89
all 15051
imp 15052 89
imp 15053 89
all 15054
imp 15055 89
imp 12902 15056
spec 1235 478 3362
spec 15057 5 15058
mp 2004 15059 3362
mp 14012 15029 15060
+ 9779 1
= 15062 2107
imp 15063 89
all 15064
imp 15065 89
+ 2112 9778
= 17 15067
imp 15068 89
all 15069
imp 15070 89
imp 15071 89
imp 15066 15072
imp 15073 89
imp 15074 89
imp 2104 15075
imp 15076 89
imp 15077 89
imp 373 15078
imp 15079 89
imp 15080 89
all 15081
imp 15082 89
imp 15083 89
all 15084
imp 15085 89
imp 13252 15086
spec 1235 316 3362
spec 15087 1 15088
mp 12852 15089 3362
mp 13985 15061 15090
* 13957 480
* 15092 1870
= 15093 1
* 5 13954
* 15095 127
* 479 15096
* 480 1
* 15098 112
* 326 15099
+ 15097 15100
* 17 480
* 15102 316
* 643 15103
* 13957 5
* 15105 127
* 479 15106
+ 15104 15107
= 15108 1
* 479 17
* 326 17
+ 15110 15111
* 643 112
+ 15113 7605
* 193 112
= 15114 15115
= 1 344
= 1 14772
subst 15118 14770 642 3362 14904
refl 642
law 15120
subst 15117 642 14770 15119 15121
= 15114 1
+ 12966 12990
+ 17 15124
+ 17 15125
* 14771 17
* 14773 112
= 1 15128
= 15128 1
* 14780 17
+ 51 14785
* 15132 112
= 15133 1
* 14779 17
+ 7085 15135
* 14785 112
+ 3010 15137
= 15138 1
+ 17 15135
+ 112 15137
= 15141 113
= 15137 1
* 14778 17
+ 7085 15144
* 14784 112
+ 3010 15146
= 15147 1
+ 17 15144
+ 112 15146
= 15150 113
= 15146 1
+ 12976 13003
+ 12978 13650
= 15154 1
+ 12966 13003
* 112 478
+ 15157 13650
+ 15157 1
= 15158 15159
refl 15156
law 15161
subst 15160 13003 12990 13655 15162
+ 1 13650
= 15154 15164
refl 15153
law 15166
subst 15165 12976 12966 12984 15167
subst 15155 15156 15124 15163 15168
* 14784 1
+ 12955 12954
= 15170 15171
* 14821 1
+ 12954 59
= 15173 15174
all 15175
spec 80 316 3362
spec 15176 478 15177
spec 15172 17 15178
subst 15152 15153 15124 15169 15179
refl 15149
law 15181
subst 15151 15144 15124 15180 15182
+ 1 15146
= 15147 15184
spec 56 17 3362
refl 15145
law 15187
subst 15185 7085 17 15186 15188
subst 15148 15149 15125 15183 15189
* 14785 1
+ 55 15170
= 15191 15192
* 14836 1
+ 55 59
= 15194 15195
all 15196
spec 80 51 3362
spec 15197 14778 15198
spec 15193 17 15199
subst 15143 15145 15125 15190 15200
refl 15140
law 15202
subst 15142 15135 15125 15201 15203
+ 1 15137
= 15138 15205
refl 15136
law 15207
subst 15206 7085 17 15186 15208
subst 15139 15140 15126 15204 15209
* 15132 1
+ 55 15191
= 15211 15212
spec 15197 14779 15198
spec 15213 17 15214
subst 15134 15136 15126 15210 15215
= 15128 13005
refl 15127
law 15218
subst 15217 14771 14780 14909 15219
subst 15130 15131 15126 15216 15220
subst 15129 15127 15126 15221 15219
+ 17 12990
+ 17 12966
+ 15223 15224
* 112 642
+ 112 15226
+ 112 15157
+ 15227 15228
= 15229 1
+ 12990 15224
+ 17 15231
+ 15226 15228
+ 112 15233
= 15234 113
= 15233 1
+ 12990 12966
+ 17 15237
+ 15226 15157
+ 112 15239
= 15240 113
+ 15226 1
+ 1 15226
= 15242 15243
spec 15 12990 3362
spec 15244 12966 15245
refl 15238
law 15247
subst 15241 15237 15124 15246 15248
+ 15226 113
+ 112 15242
= 15250 15251
* 127 344
+ 15253 8
+ 15253 1
+ 5 15255
= 15254 15256
all 15257
spec 34 12990 3362
spec 15258 17 15259
spec 15252 12966 15260
subst 15236 15238 15125 15249 15261
refl 15232
law 15263
subst 15235 15231 15125 15262 15264
+ 15227 1
= 15266 15251
+ 127 5
+ 15268 1
+ 127 8
= 15269 15270
all 15271
spec 23 17 3362
spec 15272 12990 15273
spec 15267 15224 15274
subst 15230 15232 15126 15265 15275
+ 15223 15111
+ 15227 7605
= 15278 15266
= 7605 1
* 14911 17
* 14794 112
= 15282 1
+ 7085 12976
+ 3010 12978
= 15285 1
+ 17 12976
+ 112 12978
= 15288 113
refl 15287
law 15290
subst 15289 12976 12966 12984 15291
+ 1 12978
= 15285 15293
refl 15284
law 15295
subst 15294 7085 17 15186 15296
subst 15286 15287 15224 15292 15297
* 14794 1
+ 55 12955
= 15299 15300
spec 15197 316 15198
spec 15301 17 15302
subst 15283 15284 15224 15298 15303
= 7605 13005
refl 15111
law 15306
subst 15305 326 14911 14960 15307
subst 15280 15281 15224 15304 15308
refl 15277
law 15310
subst 15279 15111 15224 15309 15311
+ 1 7605
= 15114 15313
= 15113 1
* 14794 17
* 14865 112
= 15317 1
+ 7085 13003
+ 3010 13650
= 15320 1
+ 17 13003
+ 112 13650
= 15323 113
refl 15322
law 15325
subst 15324 13003 12990 13655 15326
= 15320 15164
refl 15319
law 15329
subst 15328 7085 17 15186 15330
subst 15321 15322 15223 15327 15331
* 14865 1
+ 55 12954
= 15333 15334
spec 15197 478 15198
spec 15335 17 15336
subst 15318 15319 15223 15332 15337
= 15113 13005
refl 15110
law 15340
subst 15339 479 14794 14902 15341
subst 15315 15316 15223 15338 15342
refl 15112
law 15344
subst 15314 15110 15223 15343 15345
subst 15123 15277 15225 15312 15346
subst 15123 15225 15126 15276 15347
subst 15123 15126 15127 15222 15348
subst 15116 14770 642 15122 15349
* 643 1
+ 15351 15107
= 15352 15114
= 1 15103
+ 478 326
= 15355 642
imp 7321 1307
imp 431 12725
imp 15358 89
imp 15359 89
imp 7328 15360
imp 15361 89
imp 15362 89
all 15363
imp 15364 89
imp 15365 89
all 15366
imp 15367 89
imp 15368 89
all 15369
imp 15370 89
imp 15371 89
all 15372
imp 15373 89
imp 7326 15374
imp 15375 89
imp 15357 15376
imp 15377 89
+ 642 479
= 15379 344
* 70 316
= 15381 112
imp 14094 15382
imp 1980 15383
imp 13072 15384
imp 15380 15385
imp 13105 15386
+ 344 643
= 15388 327
= 10944 127
imp 14222 15390
imp 469 15391
imp 13163 15392
imp 15389 15393
imp 13137 15394
all 15395
+ 327 345
= 15397 334
imp 14358 11586
imp 1387 15399
imp 1351 15400
imp 15398 15401
imp 13202 15402
all 15403
all 15404
imp 506 1389
imp 7352 15406
imp 431 15407
imp 7328 15408
imp 13291 15409
all 15410
all 15411
all 15412
imp 9939 1307
imp 9971 1393
imp 15415 89
imp 15416 89
imp 7245 15417
imp 15418 89
imp 15419 89
imp 9947 15420
imp 15421 89
imp 15422 89
all 15423
imp 15424 89
imp 15425 89
all 15426
imp 15427 89
imp 15428 89
all 15429
imp 15430 89
imp 15431 89
all 15432
imp 15433 89
imp 9945 15434
imp 15435 89
imp 15414 15436
imp 15437 89
imp 7556 1642
imp 2947 15439
imp 7532 15440
imp 15438 15441
all 15442
all 15443
all 15444
all 15445
imp 9364 1307
imp 7448 1396
imp 15448 89
imp 15449 89
imp 9370 15450
imp 15451 89
imp 15452 89
all 15453
imp 15454 89
imp 15455 89
all 15456
imp 15457 89
imp 15458 89
all 15459
imp 15460 89
imp 15461 89
all 15462
imp 15463 89
imp 9369 15464
imp 15465 89
imp 15447 15466
imp 15467 89
= 1241 432
imp 2599 1643
imp 15469 15470
imp 15468 15471
all 15472
all 15473
all 15474
all 15475
all 15476
spec 1652 642 3362
spec 15477 478 15478
spec 15446 127 15479
spec 15413 326 15480
spec 15405 17 15481
spec 15396 5 15482
spec 15387 13954 15483
mp 15378 15484 3362
= 15379 1
subst 15118 14770 14779 14906 14904
= 15379 4910
refl 15355
law 15489
subst 15488 326 14911 14960 15490
subst 15486 14915 14779 14930 15491
subst 15486 14779 14770 15487 15492
subst 15486 14770 642 3362 15493
mp 15356 15485 15494
mp 1980 15495 3362
mp 2004 15496 3362
mp 13985 15497 15090
refl 15096
law 15499
subst 15354 15096 17 15498 15500
* 479 1
+ 15113 15502
= 15503 15114
= 1 15106
= 14770 642
imp 11845 11583
imp 11876 11590
imp 15508 89
imp 15509 89
imp 431 15510
imp 15511 89
imp 15512 89
imp 11852 15513
imp 15514 89
imp 15515 89
all 15516
imp 15517 89
imp 15518 89
all 15519
imp 15520 89
imp 15521 89
all 15522
imp 15523 89
imp 15524 89
all 15525
imp 15526 89
imp 11850 15527
imp 15528 89
imp 15507 15529
imp 15530 89
= 2902 345
imp 15532 89
all 15533
imp 15534 89
imp 15535 1307
= 346 327
imp 15537 89
all 15538
imp 15539 89
= 14108 1359
imp 14133 1393
imp 15542 89
imp 15543 89
imp 2947 15544
imp 15545 89
imp 15546 89
imp 15541 15547
imp 15548 89
imp 15549 89
all 15550
imp 15551 89
imp 15552 89
all 15553
imp 15554 89
imp 15555 89
all 15556
imp 15557 89
imp 15558 89
all 15559
imp 15560 89
imp 15540 15561
imp 15562 89
imp 15536 15563
imp 15564 89
= 14772 344
* 14095 127
= 15567 112
imp 13252 15568
imp 14039 15569
imp 13072 15570
imp 15566 15571
imp 15565 15572
= 2553 1250
imp 15574 89
all 15575
imp 15576 89
imp 15577 13074
= 2902 334
imp 15579 89
all 15580
imp 15581 89
= 14235 432
imp 14295 13081
imp 15584 89
imp 15585 89
imp 2599 15586
imp 15587 89
imp 15588 89
imp 15583 15589
imp 15590 89
imp 15591 89
all 15592
imp 15593 89
imp 15594 89
all 15595
imp 15596 89
imp 15597 89
all 15598
imp 15599 89
imp 15600 89
all 15601
imp 15602 89
imp 15582 15603
imp 15604 89
imp 15578 15605
imp 15606 89
+ 345 642
= 15608 327
= 1727 127
imp 12902 15610
imp 11116 15611
imp 13163 15612
imp 15609 15613
imp 15607 15614
all 15615
= 2304 1699
imp 15617 89
all 15618
imp 15619 89
imp 15620 13106
= 2553 358
imp 15622 89
all 15623
imp 15624 89
= 14370 403
imp 14430 13113
imp 15627 89
imp 15628 89
imp 2351 15629
imp 15630 89
imp 15631 89
imp 15626 15632
imp 15633 89
imp 15634 89
all 15635
imp 15636 89
imp 15637 89
all 15638
imp 15639 89
imp 15640 89
all 15641
imp 15642 89
imp 15643 89
all 15644
imp 15645 89
imp 15625 15646
imp 15647 89
imp 15621 15648
imp 15649 89
+ 1250 344
= 15651 334
imp 14997 10945
imp 11752 15653
imp 1351 15654
imp 15652 15655
imp 15650 15656
all 15657
all 15658
= 2713 442
imp 15660 89
all 15661
imp 15662 89
imp 15663 13171
= 2304 1359
imp 15665 89
all 15666
imp 15667 89
= 14480 1316
imp 14540 13178
imp 15670 89
imp 15671 89
imp 2759 15672
imp 15673 89
imp 15674 89
imp 15669 15675
imp 15676 89
imp 15677 89
all 15678
imp 15679 89
imp 15680 89
all 15681
imp 15682 89
imp 15683 89
all 15684
imp 15685 89
imp 15686 89
all 15687
imp 15688 89
imp 15668 15689
imp 15690 89
imp 15664 15691
imp 15692 89
imp 506 11586
imp 11876 15694
imp 431 15695
imp 11852 15696
imp 15693 15697
all 15698
all 15699
all 15700
= 7200 1360
imp 15702 89
all 15703
imp 15704 89
imp 15705 1307
= 2713 432
imp 15707 89
all 15708
imp 15709 89
= 14590 374
imp 7245 14653
imp 15712 89
imp 15713 89
imp 15711 15714
imp 15715 89
imp 15716 89
all 15717
imp 15718 89
imp 15719 89
all 15720
imp 15721 89
imp 15722 89
all 15723
imp 15724 89
imp 15725 89
all 15726
imp 15727 89
imp 15710 15728
imp 15729 89
imp 15706 15730
imp 15731 89
imp 14133 1642
imp 2947 15733
imp 15541 15734
imp 15732 15735
all 15736
all 15737
all 15738
all 15739
spec 15477 479 15478
spec 15740 112 15741
spec 15701 316 15742
spec 15659 17 15743
spec 15616 480 15744
spec 15573 1 15745
mp 15531 15746 3362
mp 15506 15747 3362
mp 1980 15748 3362
mp 14012 15749 15060
mp 12852 15750 3362
refl 15099
law 15752
subst 15505 15099 17 15751 15753
subst 15504 17 15099 15754 15345
subst 15353 17 15096 15501 15755
subst 15109 15112 13957 15350 15756
* 5 112
* 1 15758
* 112 316
* 5 15760
* 1 15761
* 316 478
* 112 15763
* 5 15764
* 1 15765
* 5 15157
* 1 15767
* 5 127
* 1 15769
* 127 316
* 5 15771
* 1 15772
* 127 15763
* 5 15774
* 1 15775
* 127 478
* 5 15777
* 1 15778
+ 15776 15779
+ 15773 15780
+ 15770 15781
+ 15768 15782
+ 15766 15783
+ 15762 15784
+ 15759 15785
= 1 15108
+ 15766 15768
+ 15762 15788
+ 15759 15789
+ 15782 15790
* 17 15763
* 5 15792
* 478 642
* 316 15794
* 17 15795
* 5 15796
* 316 642
* 17 15798
* 5 15799
+ 15797 15800
+ 15793 15801
+ 12967 15802
* 17 127
* 5 15804
* 17 15777
* 5 15806
* 127 15794
* 17 15808
* 5 15809
* 127 642
* 17 15811
* 5 15812
+ 15810 15813
+ 15807 15814
+ 15805 15815
+ 15803 15816
= 15817 1
+ 15768 15781
+ 15766 15819
+ 15762 15820
+ 15759 15821
+ 15770 15822
+ 15813 15802
+ 15810 15824
+ 15807 15825
+ 15805 15826
+ 12967 15827
= 15828 1
+ 15770 15821
+ 15759 15830
+ 12967 15826
+ 15805 15832
+ 15805 1
= 15833 15834
= 15832 1
+ 15770 15820
+ 15762 15837
+ 12967 15825
+ 15807 15839
+ 15807 1
= 15840 15841
= 15839 1
+ 15770 15819
+ 15766 15844
+ 12967 15824
+ 15810 15846
+ 15810 1
= 15847 15848
+ 15813 1
+ 12967 15850
+ 12967 1
+ 15813 15852
= 15851 15853
* 17 15157
+ 15855 8
+ 15855 1
+ 5 15857
= 15856 15858
all 15859
spec 34 15770 3362
spec 15860 15768 15861
spec 15854 15781 15862
refl 15845
law 15864
subst 15849 15844 15783 15863 15865
+ 12967 15848
+ 15810 15852
= 15867 15868
spec 15860 15766 15861
spec 15869 15819 15870
subst 15843 15845 15784 15866 15871
refl 15838
law 15873
subst 15842 15837 15784 15872 15874
+ 12967 15841
+ 15807 15852
= 15876 15877
spec 15860 15762 15861
spec 15878 15820 15879
subst 15836 15838 15785 15875 15880
refl 15831
law 15882
subst 15835 15830 15785 15881 15883
+ 12967 15834
+ 15805 15852
= 15885 15886
spec 15860 15759 15861
spec 15887 15821 15888
subst 15829 15831 15786 15884 15889
+ 15781 15790
+ 15770 15891
+ 15802 15816
+ 12967 15893
= 15894 15852
= 15893 1
+ 15768 15780
+ 15766 15897
+ 15762 15898
+ 15759 15899
+ 15773 15900
+ 15813 15801
+ 15810 15902
+ 15807 15903
+ 15805 15904
+ 15793 15905
= 15906 1
+ 15773 15899
+ 15759 15908
+ 15793 15904
+ 15805 15910
= 15911 15834
= 15910 1
+ 15773 15898
+ 15762 15914
+ 15793 15903
+ 15807 15916
= 15917 15841
= 15916 1
+ 15773 15897
+ 15766 15920
+ 15793 15902
+ 15810 15922
= 15923 15848
+ 15793 15850
+ 15793 1
+ 15813 15926
= 15925 15927
* 112 15794
* 17 15929
+ 15930 8
+ 15930 1
+ 5 15932
= 15931 15933
all 15934
spec 34 15773 3362
spec 15935 15768 15936
spec 15928 15780 15937
refl 15921
law 15939
subst 15924 15920 15819 15938 15940
+ 15793 15848
+ 15810 15926
= 15942 15943
spec 15935 15766 15936
spec 15944 15897 15945
subst 15919 15921 15820 15941 15946
refl 15915
law 15948
subst 15918 15914 15820 15947 15949
+ 15793 15841
+ 15807 15926
= 15951 15952
spec 15935 15762 15936
spec 15953 15898 15954
subst 15913 15915 15821 15950 15955
refl 15909
law 15957
subst 15912 15908 15821 15956 15958
+ 15793 15834
+ 15805 15926
= 15960 15961
spec 15935 15759 15936
spec 15962 15899 15963
subst 15907 15909 15822 15959 15964
+ 15780 15790
+ 15773 15966
+ 15801 15816
+ 15793 15968
= 15969 15926
= 15968 1
+ 15768 15779
+ 15766 15972
+ 15762 15973
+ 15759 15974
+ 15776 15975
+ 15813 15800
+ 15810 15977
+ 15807 15978
+ 15805 15979
+ 15797 15980
= 15981 1
+ 15776 15974
+ 15759 15983
+ 15797 15979
+ 15805 15985
= 15986 15834
= 15985 1
+ 15776 15973
+ 15762 15989
+ 15797 15978
+ 15807 15991
= 15992 15841
= 15991 1
+ 15776 15972
+ 15766 15995
+ 15797 15977
+ 15810 15997
= 15998 15848
+ 15797 15850
+ 15797 1
+ 15813 16001
= 16000 16002
* 642 344
* 478 16004
* 112 16005
* 17 16006
+ 16007 8
+ 16007 1
+ 5 16009
= 16008 16010
all 16011
spec 34 15776 3362
spec 16012 15768 16013
spec 16003 15779 16014
refl 15996
law 16016
subst 15999 15995 15897 16015 16017
+ 15797 15848
+ 15810 16001
= 16019 16020
spec 16012 15766 16013
spec 16021 15972 16022
subst 15994 15996 15898 16018 16023
refl 15990
law 16025
subst 15993 15989 15898 16024 16026
+ 15797 15841
+ 15807 16001
= 16028 16029
spec 16012 15762 16013
spec 16030 15973 16031
subst 15988 15990 15899 16027 16032
refl 15984
law 16034
subst 15987 15983 15899 16033 16035
+ 15797 15834
+ 15805 16001
= 16037 16038
spec 16012 15759 16013
spec 16039 15974 16040
subst 15982 15984 15900 16036 16041
+ 15779 15790
+ 15776 16043
+ 15800 15816
+ 15797 16045
= 16046 16001
= 16045 1
+ 15779 15789
+ 15759 16049
+ 15800 15815
+ 15805 16051
= 16052 15834
= 16051 1
+ 15779 15788
+ 15762 16055
+ 15800 15814
+ 15807 16057
= 16058 15841
= 16057 1
+ 15779 15768
+ 15766 16061
+ 15800 15813
+ 15810 16063
= 16064 15848
+ 15800 1
+ 1 15800
= 16066 16067
spec 15 15779 3362
spec 16068 15768 16069
refl 16062
law 16071
subst 16065 16061 15972 16070 16072
+ 15800 15848
+ 15810 16066
= 16074 16075
* 478 344
* 112 16077
* 17 16078
+ 16079 8
+ 16079 1
+ 5 16081
= 16080 16082
all 16083
spec 34 15779 3362
spec 16084 15766 16085
spec 16076 15768 16086
subst 16060 16062 15973 16073 16087
refl 16056
law 16089
subst 16059 16055 15973 16088 16090
+ 15800 15841
+ 15807 16066
= 16092 16093
spec 16084 15762 16085
spec 16094 15788 16095
subst 16054 16056 15974 16091 16096
refl 16050
law 16098
subst 16053 16049 15974 16097 16099
+ 15800 15834
+ 15805 16066
= 16101 16102
spec 16084 15759 16085
spec 16103 15789 16104
subst 16048 16050 15975 16100 16105
refl 16044
law 16107
subst 16047 16043 15975 16106 16108
+ 15801 1
+ 15797 16066
= 16110 16111
+ 16007 5
+ 16113 1
= 16114 16008
all 16115
spec 23 15776 3362
spec 16116 15779 16117
spec 16112 15790 16118
subst 15971 16044 15976 16109 16119
subst 15971 15976 15900 16042 16120
refl 15967
law 16122
subst 15970 15966 15900 16121 16123
+ 15802 1
+ 15793 16110
= 16125 16126
+ 15930 5
+ 16128 1
= 16129 15931
all 16130
spec 23 15773 3362
spec 16131 15780 16132
spec 16127 15790 16133
subst 15896 15967 15901 16124 16134
subst 15896 15901 15822 15965 16135
refl 15892
law 16137
subst 15895 15891 15822 16136 16138
+ 15803 1
+ 12967 16125
= 16140 16141
+ 15855 5
+ 16143 1
= 16144 15856
all 16145
spec 23 15770 3362
spec 16146 15781 16147
spec 16142 15790 16148
subst 15818 15892 15823 16139 16149
subst 15818 15823 15786 15890 16150
+ 15782 15100
+ 15803 15107
= 16153 16140
= 15107 1
+ 15759 15768
* 14911 16156
+ 15805 15813
* 14794 16158
= 16159 1
+ 15762 15766
+ 16156 16161
+ 15807 15810
+ 16158 16163
= 16164 1
+ 15768 16161
+ 15759 16166
+ 15813 16163
+ 15805 16168
= 16169 15834
= 16168 1
+ 15768 15766
+ 15762 16172
+ 15813 15810
+ 15807 16174
= 16175 15841
+ 1 15813
= 15850 16177
spec 15 15768 3362
spec 16178 15766 16179
refl 16173
law 16181
subst 16176 16172 15788 16180 16182
+ 15813 15841
+ 15807 15850
= 16184 16185
* 316 344
* 112 16187
* 17 16188
+ 16189 8
+ 16189 1
+ 5 16191
= 16190 16192
all 16193
spec 34 15768 3362
spec 16194 15762 16195
spec 16186 15766 16196
subst 16171 16173 15789 16183 16197
refl 16167
law 16199
subst 16170 16166 15789 16198 16200
+ 16158 1
+ 15805 15850
= 16202 16203
* 17 15760
+ 16205 5
+ 16206 1
+ 16205 8
= 16207 16208
all 16209
spec 23 15759 3362
spec 16210 15768 16211
spec 16204 16161 16212
subst 16165 16167 15790 16201 16213
* 51 16156
* 316 16156
+ 16215 16216
* 51 16158
* 478 16158
+ 16218 16219
= 16220 1
+ 16156 16216
+ 16158 16219
= 16223 16202
= 16219 1
* 316 15759
* 316 15768
+ 16226 16227
* 478 15805
* 478 15813
+ 16229 16230
= 16231 1
+ 15762 16227
+ 15807 16230
= 16234 15841
= 16230 1
* 316 15767
* 1 16237
* 478 15812
* 5 16239
= 16240 59
= 16239 1
* 316 15157
* 5 16243
* 478 15811
* 17 16245
= 16246 70
= 16245 1
* 15760 478
* 15777 1
* 127 12955
= 16250 16251
* 13001 1
* 316 59
= 16253 16254
all 16255
spec 86 112 3362
spec 16256 316 16257
spec 16252 478 16258
* 316 112
* 16260 478
* 478 127
* 16262 642
= 16263 13639
spec 12982 112 12983
refl 16261
law 16266
subst 16264 16260 15760 16265 16267
= 1 16263
* 16262 1
* 127 1
* 478 16271
= 16270 16272
spec 13019 112 13020
spec 16273 478 16274
subst 16269 16261 16243 16275 16267
subst 16248 16261 16249 16268 16276
subst 16248 16249 15764 16259 16277
refl 16244
law 16279
subst 16247 16243 15764 16278 16280
* 12988 15157
spec 12993 15157 12999
* 13001 15157
* 13003 15811
* 1 15811
= 16285 16286
refl 16284
law 16288
subst 16287 13001 12988 13007 16289
= 1 16285
spec 13014 15157 13021
subst 16291 16284 16237 16292 16289
subst 16242 16284 16282 16290 16293
subst 16242 16282 16244 16283 16294
subst 16242 16244 15765 16281 16295
refl 16238
law 16297
subst 16241 16237 15765 16296 16298
* 1 316
* 16300 15767
* 13659 1
* 5 12955
= 16302 16303
spec 86 1 3362
spec 85 316 16305
spec 16304 15767 16306
* 316 1
* 16308 15767
* 13667 15812
* 1 15812
= 16310 16311
spec 12982 1 12983
refl 16309
law 16314
subst 16312 16308 16300 16313 16315
= 1 16310
* 13667 1
* 478 59
= 16318 16319
spec 13019 1 13020
spec 16320 15767 16321
subst 16317 16309 16227 16322 16315
subst 16236 16309 16301 16316 16323
subst 16236 16301 16238 16307 16324
subst 16236 16238 15766 16299 16325
refl 16233
law 16327
subst 16235 16227 15766 16326 16328
+ 1 16230
= 16231 16330
= 16229 1
* 316 15758
* 1 16333
* 478 15804
* 5 16335
= 16336 59
= 16335 1
* 5 16260
* 17 16262
= 16340 70
refl 16339
law 16342
subst 16341 16260 15760 16265 16343
* 12988 112
spec 12993 112 12999
* 13001 112
* 13003 127
* 1 127
= 16348 16349
refl 16347
law 16351
subst 16350 13001 12988 13007 16352
= 1 16348
spec 13014 112 13021
subst 16354 16347 16333 16355 16352
subst 16338 16347 16345 16353 16356
subst 16338 16345 16339 16346 16357
subst 16338 16339 15761 16344 16358
refl 16334
law 16360
subst 16337 16333 15761 16359 16361
* 16300 15758
spec 16304 15758 16306
* 16308 15758
* 13667 15804
* 1 15804
= 16366 16367
refl 16365
law 16369
subst 16368 16308 16300 16313 16370
= 1 16366
spec 16320 15758 16321
subst 16372 16365 16226 16373 16370
subst 16332 16365 16363 16371 16374
subst 16332 16363 16334 16364 16375
subst 16332 16334 15762 16362 16376
refl 16228
law 16378
subst 16331 16226 15762 16377 16379
subst 16232 16233 16161 16329 16380
* 478 15834
+ 16229 12955
= 16382 16383
* 642 8
+ 13015 12954
= 16385 16386
all 16387
spec 74 316 3362
spec 16388 15759 16389
spec 16384 15768 16390
subst 16225 16228 16161 16381 16391
refl 16222
law 16393
subst 16224 16216 16161 16392 16394
+ 1 16219
= 16220 16396
= 16218 1
* 51 15759
* 51 15768
+ 16399 16400
* 51 15805
* 51 15813
+ 16402 16403
= 16404 1
+ 15759 16400
+ 15805 16403
= 16407 15834
spec 56 15768 3362
refl 16406
law 16410
subst 16408 16400 15768 16409 16411
+ 1 16403
= 16404 16413
spec 56 15759 3362
refl 16401
law 16416
subst 16414 16399 15759 16415 16417
subst 16405 16406 16156 16412 16418
* 51 15834
+ 16402 55
= 16420 16421
* 51 8
+ 291 55
= 16423 16424
all 16425
spec 74 51 3362
spec 16426 15759 16427
spec 16422 15768 16428
subst 16398 16401 16156 16419 16429
refl 16217
law 16431
subst 16397 16215 16156 16430 16432
subst 16221 16222 16162 16395 16433
spec 15301 16156 15302
subst 16160 16217 16162 16434 16435
subst 16160 16162 15790 16214 16436
* 14911 15099
* 14794 15106
= 16439 15299
= 15106 1
* 1 13659
+ 64 16442
* 16443 112
* 5 13661
+ 12971 16445
* 16446 127
= 16447 1
* 64 112
* 16442 112
+ 16449 16450
* 12971 127
* 16445 127
+ 16452 16453
= 16454 1
+ 15759 16450
+ 15805 16453
= 16457 15834
= 16453 1
* 13659 112
* 1 16460
* 13661 127
* 5 16462
= 16463 59
= 16462 1
* 5 12978
* 642 127
* 17 16467
= 16468 70
spec 13653 112 13654
refl 16466
law 16471
subst 16469 12978 15157 16470 16472
spec 13664 112 13665
subst 16465 16466 15767 16473 16474
refl 16461
law 16476
subst 16464 16460 15767 16475 16477
* 16445 1
* 5 13662
= 16479 16480
spec 85 13659 16305
spec 16481 112 16482
subst 16459 16461 15768 16478 16483
refl 16456
law 16485
subst 16458 16450 15768 16484 16486
+ 1 16453
= 16454 16488
* 12971 1
* 5 70
= 16490 16491
spec 85 5 16305
spec 16492 112 16493
refl 16451
law 16495
subst 16489 16449 15759 16494 16496
subst 16455 16456 16156 16487 16497
* 16446 1
+ 16490 16479
= 16499 16500
+ 12973 5
* 16502 1
+ 13037 59
= 16503 16504
all 16505
spec 80 64 3362
spec 16506 16442 16507
spec 16501 112 16508
subst 16448 16451 16156 16498 16509
= 15106 16349
= 15105 1
+ 5 13659
* 16513 1
+ 17 13661
* 16515 5
= 16516 1
+ 59 16302
* 13661 5
+ 69 16519
= 16520 1
+ 64 16302
+ 12971 16519
+ 12971 1
= 16523 16524
= 16519 1
* 5 12981
* 5 642
* 17 16528
= 16529 1
* 64 478
spec 16492 478 16493
* 69 642
= 16533 13639
* 1 17
= 70 16535
spec 66 5 3362
spec 16536 1 16537
refl 10944
law 16539
subst 16534 59 64 16538 16540
= 1 16533
spec 12997 1 12998
spec 84 478 16543
subst 16542 10944 16527 16544 16540
subst 16530 10944 16531 16541 16545
subst 16530 16531 16442 16532 16546
* 17 13015
= 16548 70
spec 13653 1 13654
refl 16303
law 16551
subst 16549 12955 12981 16550 16552
spec 13664 1 13665
subst 16526 16303 16527 16553 16554
subst 16526 16527 16442 16547 16555
refl 16522
law 16557
subst 16525 16302 16442 16556 16558
+ 1 16519
= 16520 16560
refl 16518
law 16562
subst 16561 59 64 16538 16563
subst 16521 16522 16443 16559 16564
* 16515 1
+ 70 13662
= 16566 16567
* 135 1
+ 739 59
= 16569 16570
all 16571
spec 80 5 3362
spec 16572 13659 16573
spec 16568 1 16574
subst 16517 16518 16443 16565 16575
= 15105 64
= 13957 1
* 14794 5
* 14865 17
= 16580 1
+ 291 13667
+ 7085 13669
= 16583 1
+ 5 13667
+ 17 13669
= 16586 25
refl 16585
law 16588
subst 16587 13667 13659 13672 16589
+ 1 13669
= 16583 16591
spec 56 5 3362
refl 16582
law 16594
subst 16592 291 5 16593 16595
subst 16584 16585 16513 16590 16596
spec 15335 5 15336
subst 16581 16582 16513 16597 16598
= 13957 16535
refl 480
law 16601
subst 16600 479 14794 14902 16602
subst 16578 16579 16513 16599 16603
refl 15098
law 16605
subst 16577 480 16513 16604 16606
subst 16512 16514 16443 16576 16607
subst 16511 15098 16443 16608 15753
subst 16441 16444 16156 16510 16609
refl 16438
law 16611
subst 16440 15099 16156 16610 16612
* 1 15106
= 15107 16614
refl 15100
law 16616
subst 16615 326 14911 14960 16617
subst 16155 16438 16157 16613 16618
subst 16155 16157 15790 16437 16619
refl 16152
law 16621
subst 16154 15100 15790 16620 16622
+ 1 15107
= 15108 16624
= 15104 1
+ 15770 15773
* 14794 16627
+ 12967 15793
* 14865 16629
= 16630 1
+ 16627 15780
+ 16629 1
+ 12967 15926
= 16633 16634
spec 16146 15773 16147
spec 16635 15780 16636
* 51 16627
* 478 16627
+ 16638 16639
* 51 16629
* 642 16629
+ 16641 16642
= 16643 1
+ 16627 16639
+ 16629 16642
= 16646 16633
= 16642 1
+ 15779 15776
spec 16068 15776 16069
* 478 15770
* 478 15773
+ 16651 16652
* 642 12967
* 642 15793
+ 16654 16655
= 16656 1
+ 15779 16652
+ 15800 16655
= 16659 16066
= 16655 1
* 478 15772
* 1 16662
* 642 15792
* 5 16664
= 16665 59
= 16664 1
* 478 15771
* 5 16668
* 642 15763
* 17 16670
= 16671 70
= 16670 1
* 478 316
* 127 16674
* 642 478
* 316 16676
= 16677 16308
spec 13653 316 13654
refl 16675
law 16680
subst 16678 16674 15763 16679 16681
* 15777 316
* 15798 1
* 316 12954
= 16684 16685
all 16320
spec 86 127 3362
spec 16687 478 16688
spec 16686 316 16689
* 16262 316
* 642 316
* 16692 478
= 16693 12981
spec 13653 127 13654
refl 16691
law 16696
subst 16694 16262 15777 16695 16697
= 1 16693
* 16692 1
* 642 16308
= 16700 16701
spec 13684 127 13685
spec 16702 316 16703
subst 16699 16691 16668 16704 16697
subst 16673 16691 16683 16698 16705
subst 16673 16683 16675 16690 16706
subst 16673 16675 15774 16682 16707
refl 16669
law 16709
subst 16672 16668 15774 16708 16710
* 13659 15771
spec 13664 15771 13665
* 13667 15771
* 13669 15763
* 1 15763
= 16715 16716
refl 16714
law 16718
subst 16717 13667 13659 13672 16719
= 1 16715
spec 13679 15771 13686
subst 16721 16714 16662 16722 16719
subst 16667 16714 16712 16720 16723
subst 16667 16712 16669 16713 16724
subst 16667 16669 15775 16711 16725
refl 16663
law 16727
subst 16666 16662 15775 16726 16728
* 12981 15772
* 16528 1
* 5 12954
= 16731 16732
spec 85 478 16305
spec 16733 15772 16734
* 12955 15772
* 13015 15792
* 1 15792
= 16737 16738
refl 16736
law 16740
subst 16739 12955 12981 16550 16741
= 1 16737
spec 13684 1 13685
spec 13018 15772 16744
subst 16743 16736 16652 16745 16741
subst 16661 16736 16730 16742 16746
subst 16661 16730 16663 16735 16747
subst 16661 16663 15776 16729 16748
refl 16658
law 16750
subst 16660 16652 15776 16749 16751
+ 1 16655
= 16656 16753
= 16654 1
* 478 15769
* 1 16756
* 642 12966
* 5 16758
= 16759 59
= 16758 1
* 5 16262
* 17 16692
= 16763 70
refl 16762
law 16765
subst 16764 16262 15777 16695 16766
* 13659 127
spec 13664 127 13665
* 13667 127
* 13669 316
= 16771 16300
refl 16770
law 16773
subst 16772 13667 13659 13672 16774
= 1 16771
spec 13679 127 13686
subst 16776 16770 16756 16777 16774
subst 16761 16770 16768 16775 16778
subst 16761 16768 16762 16769 16779
subst 16761 16762 15778 16767 16780
refl 16757
law 16782
subst 16760 16756 15778 16781 16783
* 12981 15769
spec 16733 15769 16734
* 12955 15769
* 13015 12966
* 1 12966
= 16788 16789
refl 16787
law 16791
subst 16790 12955 12981 16550 16792
= 1 16788
spec 13018 15769 16744
subst 16794 16787 16651 16795 16792
subst 16755 16787 16785 16793 16796
subst 16755 16785 16757 16786 16797
subst 16755 16757 15779 16784 16798
refl 16653
law 16800
subst 16754 16651 15779 16799 16801
subst 16657 16658 16649 16752 16802
* 642 15852
+ 16654 12954
= 16804 16805
* 344 8
* 344 1
+ 13680 16808
= 16807 16809
all 16810
spec 74 478 3362
spec 16811 15770 16812
spec 16806 15773 16813
subst 16648 16653 16649 16803 16814
subst 16648 16649 15780 16650 16815
refl 16645
law 16817
subst 16647 16639 15780 16816 16818
+ 1 16642
= 16643 16820
= 16641 1
* 51 15770
* 51 15773
+ 16823 16824
* 51 12967
* 51 15793
+ 16826 16827
= 16828 1
+ 15770 16824
+ 12967 16827
= 16831 15852
spec 56 15773 3362
refl 16830
law 16834
subst 16832 16824 15773 16833 16835
+ 1 16827
= 16828 16837
spec 56 15770 3362
refl 16825
law 16840
subst 16838 16823 15770 16839 16841
subst 16829 16830 16627 16836 16842
* 51 15852
+ 16826 55
= 16844 16845
spec 16426 15770 16427
spec 16846 15773 16847
subst 16822 16825 16627 16843 16848
refl 16640
law 16850
subst 16821 16638 16627 16849 16851
subst 16644 16645 16632 16819 16852
spec 15335 16627 15336
subst 16631 16640 16632 16853 16854
subst 16631 16632 15782 16637 16855
* 14794 15096
* 14865 15103
= 16858 15333
= 15103 1
* 1 12988
+ 64 16861
* 16862 127
+ 12971 13635
* 16864 316
= 16865 1
* 64 127
* 16861 127
+ 16867 16868
* 13635 316
+ 13036 16870
= 16871 1
+ 15770 16868
+ 12967 16870
= 16874 15852
= 16870 1
* 12988 127
* 1 16877
* 12990 316
* 5 16879
= 16880 59
= 16879 1
* 316 127
* 5 16883
* 17 16674
= 16885 70
spec 12982 127 12983
refl 16884
law 16888
subst 16886 16883 15771 16887 16889
spec 12993 127 12999
subst 16882 16884 15772 16890 16891
refl 16878
law 16893
subst 16881 16877 15772 16892 16894
* 13635 1
* 5 12991
= 16896 16897
spec 85 12988 16305
spec 16898 127 16899
subst 16876 16878 15773 16895 16900
refl 16873
law 16902
subst 16875 16868 15773 16901 16903
+ 1 16870
= 16871 16905
spec 16492 127 16493
refl 16869
law 16908
subst 16906 16867 15770 16907 16909
subst 16872 16873 16627 16904 16910
* 16864 1
+ 16490 16896
= 16912 16913
spec 16506 16861 16507
spec 16914 127 16915
subst 16866 16869 16627 16911 16916
= 15103 16300
= 15102 1
+ 1 16300
* 5 16920
* 17 16513
= 16922 1
* 5 16300
+ 59 16924
* 17 13659
+ 69 16926
= 16927 1
+ 64 16924
+ 12971 16926
= 16930 16524
= 16926 1
* 64 316
spec 16492 316 16493
= 12959 12981
refl 1727
law 16936
subst 16935 59 64 16538 16937
= 1 12959
spec 84 316 16543
subst 16939 1727 16924 16940 16937
subst 16932 1727 16933 16938 16941
subst 16932 16933 16861 16934 16942
refl 16929
law 16944
subst 16931 16924 16861 16943 16945
+ 1 16926
= 16927 16947
refl 16925
law 16949
subst 16948 59 64 16538 16950
subst 16928 16929 16862 16946 16951
* 112 8
+ 148 739
= 16953 16954
all 16955
spec 74 5 3362
spec 16956 1 16957
spec 72 16300 16958
subst 16923 16925 16862 16952 16959
= 15102 70
= 480 1
* 14911 1
= 16579 1
+ 55 16308
= 16582 1
+ 1 16308
= 16585 8
refl 16967
law 16969
subst 16968 16308 16300 16313 16970
+ 1 13667
= 16582 16972
spec 56 1 3362
refl 16965
law 16975
subst 16973 55 1 16974 16976
subst 16966 16967 16920 16971 16977
spec 15301 1 15302
subst 16964 16965 16920 16978 16979
= 480 64
refl 13954
law 16982
subst 16981 326 14911 14960 16983
subst 16962 16963 16920 16980 16984
refl 15095
law 16986
subst 16961 13954 16920 16985 16987
subst 16919 16921 16862 16960 16988
subst 16918 15095 16862 16989 15500
subst 16860 16863 16627 16917 16990
refl 16857
law 16992
subst 16859 15096 16627 16991 16993
* 1 15103
= 15104 16995
refl 15097
law 16997
subst 16996 479 14794 14902 16998
subst 16626 16857 16628 16994 16999
subst 16626 16628 15782 16856 17000
refl 15101
law 17002
subst 16625 15097 15782 17001 17003
subst 15109 16152 15791 16623 17004
subst 15109 15791 15786 16151 17005
subst 15787 15101 15786 17006 17003
* 5 15763
* 1 17008
+ 17009 16442
+ 16861 17010
+ 64 17011
+ 112 127
* 17012 17013
* 17 15794
* 5 17015
+ 17016 16445
+ 13635 17017
+ 12971 17018
+ 127 316
* 17019 17020
= 17021 1
+ 15759 15770
+ 17023 15821
+ 15805 12967
+ 17025 15826
= 17026 1
+ 17025 1
= 17028 15886
spec 16210 15770 16211
spec 17029 15821 17030
subst 17027 15831 15786 15884 17031
* 64 17013
* 17011 17013
+ 17033 17034
* 12971 17020
* 17018 17020
+ 17036 17037
= 17038 1
+ 17023 17034
+ 17025 17037
= 17041 17028
= 17037 1
+ 15762 15773
+ 17044 15898
+ 15807 15793
+ 17046 15903
= 17047 1
+ 17046 1
= 17049 15952
* 112 15798
* 17 17051
+ 17052 5
+ 17053 1
+ 17052 8
= 17054 17055
all 17056
spec 23 15762 3362
spec 17057 15773 17058
spec 17050 15898 17059
subst 17048 15915 15821 15950 17060
* 16861 17013
* 17010 17013
+ 17062 17063
* 13635 17020
* 17017 17020
+ 17065 17066
= 17067 1
+ 17044 17063
+ 17046 17066
= 17070 17049
= 17066 1
+ 15766 15776
+ 17073 15972
+ 15810 15797
+ 17075 15977
= 17076 1
+ 17075 1
= 17078 16020
* 316 16004
* 112 17080
* 17 17081
+ 17082 5
+ 17083 1
+ 17082 8
= 17084 17085
all 17086
spec 23 15766 3362
spec 17087 15776 17088
spec 17079 15972 17089
subst 17077 15996 15898 16018 17090
* 17009 17013
* 16442 17013
+ 17092 17093
* 17016 17020
* 16445 17020
+ 17095 17096
= 17097 1
+ 17073 17093
+ 17075 17096
= 17100 17078
= 17096 1
* 16442 127
+ 16450 17103
* 16445 316
+ 16453 17105
= 17106 1
+ 15768 17103
+ 15813 17105
= 17109 15850
= 17105 1
* 1 16768
* 13661 316
* 5 17113
= 17114 59
= 17113 1
subst 17116 16762 15778 16767 16769
refl 17112
law 17118
subst 17115 16768 15778 17117 17119
spec 16481 127 16482
subst 17111 17112 15779 17120 17121
refl 17108
law 17123
subst 17110 17103 15779 17122 17124
+ 1 17105
= 17106 17126
refl 17104
law 17128
subst 17127 16450 15768 16484 17129
subst 17107 17108 15972 17125 17130
* 16445 128
+ 16453 16479
= 17132 17133
* 112 344
* 17 17135
* 17136 8
* 17136 5
* 17136 1
+ 17138 17139
= 17137 17140
all 17141
spec 74 16442 3362
spec 17142 112 17143
spec 17134 127 17144
subst 17102 17104 15972 17131 17145
refl 17099
law 17147
subst 17101 17093 15972 17146 17148
+ 1 17096
= 17097 17150
= 17095 1
* 17009 112
* 17009 127
+ 17153 17154
* 17016 127
* 17016 316
+ 17156 17157
= 17158 1
+ 15766 17154
+ 15810 17157
= 17161 15848
= 17157 1
* 17008 127
* 1 17164
* 17015 316
* 5 17166
= 17167 59
= 17166 1
* 15763 127
* 5 17170
* 15794 316
* 17 17172
= 17173 70
= 17172 1
* 316 15777
* 478 15798
= 17177 1
* 15771 478
* 15763 1
* 316 12955
= 17180 17181
spec 16687 316 16688
spec 17182 478 17183
* 16883 478
* 16674 642
= 17186 13639
refl 17185
law 17188
subst 17187 16883 15771 16887 17189
= 1 17186
* 16674 1
* 478 16308
= 17192 17193
spec 13019 127 13020
spec 17194 478 17195
subst 17191 17185 17176 17196 17189
subst 17178 17185 17179 17190 17197
subst 17178 17179 15774 17184 17198
* 316 16262
* 478 16692
= 17201 12955
refl 17200
law 17203
subst 17202 16262 15777 16695 17204
* 15794 1
* 478 12954
= 17206 17207
spec 13019 478 13020
spec 17208 127 17209
subst 17175 17200 17176 17205 17210
subst 17175 17176 15774 17199 17211
refl 17171
law 17213
subst 17174 17170 15774 17212 17214
* 17015 1
* 17 17206
= 17216 17217
spec 12997 15763 12998
spec 17218 127 17219
subst 17169 17171 15775 17215 17220
refl 17165
law 17222
subst 17168 17164 15775 17221 17223
* 17016 1
* 5 17216
= 17225 17226
spec 85 17008 16305
spec 17227 127 17228
subst 17163 17165 15776 17224 17229
refl 17160
law 17231
subst 17162 17154 15776 17230 17232
+ 1 17157
= 17158 17234
= 17156 1
* 17008 112
* 1 17237
* 17015 127
* 5 17239
= 17240 59
= 17239 1
* 15763 112
* 5 17243
* 15794 127
* 17 17245
= 17246 70
= 17245 1
* 316 12978
* 478 16467
= 17250 12955
refl 17249
law 17252
subst 17251 12978 15157 16470 17253
spec 17208 112 17209
subst 17248 17249 16243 17254 17255
subst 17248 16243 15764 16278 17256
refl 17244
law 17258
subst 17247 17243 15764 17257 17259
spec 17218 112 17219
subst 17242 17244 15765 17260 17261
refl 17238
law 17263
subst 17241 17237 15765 17262 17264
spec 17227 112 17228
subst 17236 17238 15766 17265 17266
refl 17155
law 17268
subst 17235 17153 15766 17267 17269
subst 17159 17160 17073 17233 17270
* 17016 128
+ 17156 17225
= 17272 17273
* 112 16004
* 17 17275
* 17276 8
* 17276 5
* 17276 1
+ 17278 17279
= 17277 17280
all 17281
spec 74 17009 3362
spec 17282 112 17283
spec 17274 127 17284
subst 17152 17155 17073 17271 17285
refl 17094
law 17287
subst 17151 17092 17073 17286 17288
subst 17098 17099 17074 17149 17289
* 17017 1
+ 17225 16479
= 17291 17292
+ 17276 5
* 17294 1
+ 17279 59
= 17295 17296
all 17297
spec 80 17009 3362
spec 17298 16442 17299
spec 17293 17013 17300
subst 17072 17094 17074 17290 17301
subst 17072 17074 15898 17091 17302
refl 17069
law 17304
subst 17071 17063 15898 17303 17305
+ 1 17066
= 17067 17307
= 17065 1
* 16861 112
+ 17310 16868
* 13635 127
+ 17312 16870
= 17313 1
+ 15762 16868
+ 15807 16870
= 17316 15841
refl 17315
law 17318
subst 17317 16868 15773 16901 17319
= 17313 16905
= 17312 1
* 1 16345
* 12990 127
* 5 17324
= 17325 59
= 17324 1
subst 17327 16339 15761 16344 16346
refl 17323
law 17329
subst 17326 16345 15761 17328 17330
spec 16898 112 16899
subst 17322 17323 15762 17331 17332
refl 17311
law 17334
subst 17321 17310 15762 17333 17335
subst 17314 17315 17044 17320 17336
* 13635 128
+ 17312 16896
= 17338 17339
* 17 15226
* 17341 8
* 17341 5
* 17341 1
+ 17343 17344
= 17342 17345
all 17346
spec 74 16861 3362
spec 17347 112 17348
spec 17340 127 17349
subst 17309 17311 17044 17337 17350
refl 17064
law 17352
subst 17308 17062 17044 17351 17353
subst 17068 17069 17045 17306 17354
* 17018 1
+ 16896 17291
= 17356 17357
+ 17341 5
* 17359 1
+ 17344 59
= 17360 17361
all 17362
spec 80 16861 3362
spec 17363 17010 17364
spec 17358 17013 17365
subst 17043 17064 17045 17355 17366
subst 17043 17045 15821 17061 17367
refl 17040
law 17369
subst 17042 17034 15821 17368 17370
+ 1 17037
= 17038 17372
= 17036 1
+ 16449 16867
+ 16452 13036
= 17376 1
+ 15759 16867
+ 15805 13036
= 17379 15834
refl 17378
law 17381
subst 17380 16867 15770 16907 17382
+ 1 13036
= 17376 17384
refl 17375
law 17386
subst 17385 16449 15759 16494 17387
subst 17377 17378 17023 17383 17388
* 12971 128
+ 16452 16490
= 17390 17391
* 12973 8
* 12973 5
+ 17394 13037
= 17393 17395
all 17396
spec 74 64 3362
spec 17397 112 17398
spec 17392 127 17399
subst 17374 17375 17023 17389 17400
refl 17035
law 17402
subst 17373 17033 17023 17401 17403
subst 17039 17040 17024 17371 17404
* 17019 1
+ 16490 17356
= 17406 17407
spec 16506 17011 16507
spec 17408 17013 17409
subst 17022 17035 17024 17405 17410
subst 17022 17024 15786 17032 17411
* 17012 599
* 17019 1870
= 17414 17406
+ 1 316
= 352 17416
spec 15 127 3362
spec 17417 112 17418
refl 17413
law 17420
subst 17415 599 17013 17419 17421
* 1 1870
= 15093 17423
= 15092 1
* 16513 16920
* 16515 16513
= 17427 1
+ 16862 17010
+ 16864 1
+ 13635 1
+ 12971 17431
= 17430 17432
+ 16502 1
+ 12973 8
= 17434 17435
all 17436
spec 23 64 3362
spec 17437 16861 17438
spec 17433 17010 17439
* 13659 16920
+ 16921 17441
* 13661 16513
+ 16922 17443
= 17444 1
+ 16862 17441
+ 16864 17443
= 17447 17430
= 17443 1
+ 16442 17009
+ 16445 1
+ 1 16445
= 17451 17452
spec 15 16442 3362
spec 17453 17009 17454
* 13659 16300
+ 16302 17456
* 13661 13659
+ 16519 17458
= 17459 1
+ 16442 17456
+ 16445 17458
= 17462 17451
= 17458 1
* 5 16716
* 5 15794
* 17 17466
= 17467 1
* 64 15763
spec 16492 15763 16493
* 59 15763
* 69 15794
* 1 15794
= 17472 17473
refl 17471
law 17475
subst 17474 59 64 16538 17476
= 1 17472
spec 84 15763 16543
subst 17478 17471 17465 17479 17476
subst 17468 17471 17469 17477 17480
subst 17468 17469 17009 17470 17481
* 478 16300
* 5 17483
* 642 13659
* 17 17485
= 17486 70
= 17485 1
* 1 16674
* 5 16676
= 17490 59
refl 17489
law 17492
subst 17491 16674 15763 16679 17493
* 12981 316
spec 16733 316 16734
* 12955 316
* 13015 478
= 17498 12981
refl 17497
law 17500
subst 17499 12955 12981 16550 17501
= 1 17498
spec 13018 316 16744
subst 17503 17497 17483 17504 17501
subst 17488 17497 17495 17502 17505
subst 17488 17495 17489 17496 17506
subst 17488 17489 16716 17494 17507
refl 17484
law 17509
subst 17487 17483 16716 17508 17510
spec 13664 16300 13665
subst 17464 17484 17465 17511 17512
subst 17464 17465 17009 17482 17513
refl 17461
law 17515
subst 17463 17456 17009 17514 17516
+ 1 17458
= 17459 17518
refl 17457
law 17520
subst 17519 16302 16442 16556 17521
subst 17460 17461 17450 17517 17522
* 13661 8
+ 16519 13662
= 17524 17525
* 17135 8
* 17135 5
* 17135 1
+ 17528 17529
= 17527 17530
all 17531
spec 74 13659 3362
spec 17532 1 17533
spec 17526 16300 17534
subst 17449 17457 17450 17523 17535
subst 17449 17450 17010 17455 17536
refl 17446
law 17538
subst 17448 17441 17010 17537 17539
+ 1 17443
= 17444 17541
refl 17442
law 17543
subst 17542 16921 16862 16960 17544
subst 17445 17446 17429 17540 17545
spec 16568 16920 16574
subst 17428 17442 17429 17546 17547
subst 17428 17429 17012 17440 17548
* 16513 13954
* 16515 480
= 17551 16566
refl 17550
law 17553
subst 17552 13954 16920 16985 17554
* 1 480
= 15092 17556
refl 13955
law 17558
subst 17557 480 16513 16604 17559
subst 17425 17550 17426 17555 17560
subst 17425 17426 17012 17549 17561
refl 13956
law 17563
subst 17424 13955 17012 17562 17564
subst 15094 17413 17014 17422 17565
subst 15094 17014 15786 17412 17566
subst 15094 15786 15101 17007 17567
subst 15094 15101 13957 15757 17568
mp 13958 15091 17569
mp 13953 3362 17570
intro 17571
gen 17572
mp 12854 12855 17573
intro 17574
dne 17575
mp 13922 3362 17576
intro 17577
gen 17578
mp 12854 12855 17579
intro 17580
dne 17581
mp 13890 3362 17582
intro 17583
gen 17584
mp 12854 12855 17585
intro 17586
dne 17587
intro 17588
intro 17589
intro 17590
gen 17591
gen 17592
gen 17593
gen 17594
gen 17595
mp 1908 13865 17596
intro 17597
mp 1414 3362 3362
intro 17599
intro 17600
mp 1416 3362 17601
intro 17602
dne 17603
spec 1311 112 3362
mp 1242 17605 3362
intro 17606
mp 1313 17604 17607
= 12963 112
= 12964 127
* 127 112
* 17611 642
= 17612 316
* 16883 344
= 17614 478
* 16674 327
= 17616 1
= 2902 1326
imp 17618 89
all 17619
imp 17620 89
+ 1331 327
= 17 17622
imp 17623 89
all 17624
imp 17625 89
imp 17626 89
imp 17621 17627
imp 17628 89
imp 17629 89
imp 1323 17630
imp 17631 89
imp 17632 89
imp 373 17633
imp 17634 89
imp 17635 89
all 17636
imp 17637 89
imp 17638 89
all 17639
imp 17640 89
= 2553 406
imp 17642 89
all 17643
imp 17644 89
+ 411 334
= 17 17646
imp 17647 89
all 17648
imp 17649 89
imp 17650 89
imp 17645 17651
imp 17652 89
imp 17653 89
imp 401 17654
imp 17655 89
imp 17656 89
imp 373 17657
imp 17658 89
imp 17659 89
all 17660
imp 17661 89
imp 17662 89
all 17663
imp 17664 89
= 477 406
imp 17666 89
all 17667
imp 17668 89
+ 411 112
= 17 17670
imp 17671 89
all 17672
imp 17673 89
imp 17674 89
imp 17669 17675
imp 17676 89
imp 17677 89
imp 401 17678
imp 17679 89
imp 17680 89
imp 373 17681
imp 17682 89
imp 17683 89
all 17684
imp 17685 89
imp 17686 89
all 17687
imp 17688 89
imp 17689 4782
imp 17665 17690
= 477 2922
imp 17692 89
all 17693
imp 17694 89
+ 2927 112
= 17 17696
imp 17697 89
all 17698
imp 17699 89
imp 17700 89
imp 17695 17701
imp 17702 89
imp 17703 89
imp 2919 17704
imp 17705 89
imp 17706 89
imp 373 17707
imp 17708 89
imp 17709 89
all 17710
imp 17711 89
imp 17712 89
all 17713
imp 17714 89
imp 17715 104
imp 7811 17716
all 17717
spec 1640 334 3362
spec 17718 478 17719
spec 17691 17 17720
mp 17641 17721 3362
mp 1351 17722 3362
subst 4649 478 17 17723 4906
* 16300 327
= 17725 112
= 1 478
= 346 1362
imp 17728 89
all 17729
imp 17730 89
+ 1367 344
= 17 17732
imp 17733 89
all 17734
imp 17735 89
imp 17736 89
imp 17731 17737
imp 17738 89
imp 17739 89
imp 1358 17740
imp 17741 89
imp 17742 89
imp 373 17743
imp 17744 89
imp 17745 89
all 17746
imp 17747 89
imp 17748 89
all 17749
imp 17750 89
= 477 1326
imp 17752 89
all 17753
imp 17754 89
+ 1331 112
= 17 17756
imp 17757 89
all 17758
imp 17759 89
imp 17760 89
imp 17755 17761
imp 17762 89
imp 17763 89
imp 1323 17764
imp 17765 89
imp 17766 89
imp 373 17767
imp 17768 89
imp 17769 89
all 17770
imp 17771 89
imp 17772 89
all 17773
imp 17774 89
imp 17775 3881
imp 17641 17776
imp 17689 104
imp 7556 17778
all 17779
spec 1640 327 3362
spec 17780 316 17781
spec 17777 5 17782
mp 17751 17783 3362
mp 1387 17784 3362
refl 316
law 17786
subst 17727 316 5 17785 17787
* 70 327
= 17789 112
= 1302 1701
imp 17791 89
all 17792
imp 17793 89
+ 1706 642
= 17 17795
imp 17796 89
all 17797
imp 17798 89
imp 17799 89
imp 17794 17800
imp 17801 89
imp 17802 89
imp 1698 17803
imp 17804 89
imp 17805 89
imp 373 17806
imp 17807 89
imp 17808 89
all 17809
imp 17810 89
imp 17811 89
all 17812
imp 17813 89
= 346 444
imp 17815 89
all 17816
imp 17817 89
+ 449 344
= 17 17819
imp 17820 89
all 17821
imp 17822 89
imp 17823 89
imp 17818 17824
imp 17825 89
imp 17826 89
imp 439 17827
imp 17828 89
imp 17829 89
imp 373 17830
imp 17831 89
imp 17832 89
all 17833
imp 17834 89
imp 17835 89
all 17836
imp 17837 89
imp 14997 4185
imp 17838 17839
= 477 1362
imp 17841 89
all 17842
imp 17843 89
+ 1367 112
= 17 17845
imp 17846 89
all 17847
imp 17848 89
imp 17849 89
imp 17844 17850
imp 17851 89
imp 17852 89
imp 1358 17853
imp 17854 89
imp 17855 89
imp 373 17856
imp 17857 89
imp 17858 89
all 17859
imp 17860 89
imp 17861 89
all 17862
imp 17863 89
imp 17864 104
imp 1387 17865
all 17866
spec 1640 642 3362
spec 17867 127 17868
spec 17840 1 17869
mp 17814 17870 3362
imp 942 398
all 17872
all 17873
* 237 5
s 17875
= 441 17876
imp 17877 89
all 17878
imp 17879 89
* 1 17876
+ 17881 127
= 17 17882
imp 17883 89
all 17884
imp 17885 89
imp 17886 89
imp 17880 17887
imp 17888 89
imp 17889 89
imp 17874 17890
imp 17891 89
imp 17892 89
imp 373 17893
imp 17894 89
imp 17895 89
all 17896
imp 17897 89
imp 17898 89
all 17899
imp 17900 89
+ 327 642
= 1314 17902
+ 1 127
+ 1 344
= 17904 17905
= 127 344
imp 17906 17907
= 17416 13
= 316 5
imp 17909 17910
all 17911
spec 46 112 3362
spec 17912 642 17913
spec 17908 327 17914
+ 334 127
= 17916 1
+ 334 344
= 1 17918
refl 17902
law 17920
subst 17919 17902 334 3362 17921
subst 17917 334 17902 17922 3362
mp 17903 17915 17923
subst 17901 112 642 17924 3362
mp 12902 17871 17925
subst 4025 127 1 17926 4644
subst 17790 1 127 17927 3362
subst 17726 5 316 17788 17928
subst 17617 17 478 17724 17929
intro 17930
mp 1389 3362 3362
intro 17932
intro 17933
mp 1391 3362 17934
intro 17935
dne 17936
mp 1389 17931 17937
intro 17938
mp 506 3362 3362
intro 17940
intro 17941
mp 1391 3362 17942
intro 17943
dne 17944
mp 506 17939 17945
intro 17946
mp 1392 3362 3362
intro 17948
intro 17949
mp 1394 3362 17950
intro 17951
dne 17952
mp 1392 17947 17953
intro 17954
mp 1387 3362 3362
intro 17956
intro 17957
mp 1394 3362 17958
intro 17959
dne 17960
mp 1387 17955 17961
intro 17962
mp 1395 3362 3362
intro 17964
intro 17965
mp 1397 3362 17966
intro 17967
dne 17968
mp 1395 17963 17969
intro 17970
mp 1351 3362 3362
intro 17972
intro 17973
mp 1397 3362 17974
intro 17975
dne 17976
mp 1351 17971 17977
intro 17978
mp 1398 3362 3362
intro 17980
intro 17981
mp 1400 3362 17982
intro 17983
dne 17984
mp 1398 17979 17985
intro 17986
mp 1315 3362 3362
intro 17988
intro 17989
mp 1400 3362 17990
intro 17991
dne 17992
mp 1315 17987 17993
intro 17994
mp 1401 17995 3362
mp 17615 3362 17996
intro 17997
gen 17998
mp 1403 3362 17999
intro 18000
dne 18001
mp 17613 3362 18002
intro 18003
gen 18004
mp 1406 3362 18005
intro 18006
dne 18007
mp 17610 3362 18008
intro 18009
gen 18010
mp 1409 3362 18011
intro 18012
dne 18013
mp 17609 3362 18014
intro 18015
gen 18016
mp 1412 17608 18017
intro 18018
dne 18019
intro 18020
intro 18021
intro 18022
intro 18023
intro 18024
gen 18025
gen 18026
gen 18027
gen 18028
gen 18029
gen 18030
gen 18031
mp 1653 17598 18032
intro 18033
= 441 2494
imp 18035 89
all 18036
imp 18037 89
+ 2499 127
= 17 18039
imp 18040 89
all 18041
imp 18042 89
imp 18043 89
imp 18038 18044
imp 18045 89
imp 18046 89
imp 13787 18047
imp 18048 89
imp 18049 89
imp 373 18050
imp 18051 89
imp 18052 89
all 18053
imp 18054 89
imp 18055 89
all 18056
imp 18057 89
imp 13799 104
imp 18058 18059
all 18060
all 18061
imp 1640 18062
all 18063
imp 1540 104
imp 1481 18065
all 18066
all 18067
ind 1640
spec 1542 5 3362
mp 1481 18070 3362
subst 3270 51 1 13775 18071
intro 18072
intro 18073
gen 18074
gen 18075
mp 18068 18069 18076
= 17 242
imp 18078 89
imp 506 18079
imp 18080 89
imp 18081 89
all 18082
= 169 345
imp 18084 89
all 18085
imp 18086 89
imp 18087 398
all 18088
all 18089
imp 8753 89
imp 18090 18091
imp 18092 89
imp 18093 89
imp 373 18094
imp 18095 89
imp 18096 89
all 18097
imp 18098 89
imp 18099 89
all 18100
imp 18101 89
= 5 997
imp 18103 89
imp 12926 18104
imp 18105 89
imp 18106 89
all 18107
imp 18108 89
imp 18102 18109
spec 1611 17 3362
spec 18110 5 18111
mp 18058 18112 3362
= 17 997
imp 18114 89
imp 12926 18115
imp 18116 89
imp 18117 89
all 18118
= 441 8740
imp 18120 89
all 18121
imp 18122 89
+ 8745 127
= 17 18124
imp 18125 89
all 18126
imp 18127 89
imp 18128 89
imp 18123 18129
imp 18130 89
imp 18131 89
imp 18090 18132
imp 18133 89
imp 18134 89
imp 373 18135
imp 18136 89
imp 18137 89
all 18138
imp 18139 89
imp 18140 89
all 18141
imp 18142 89
imp 9105 398
all 18144
all 18145
= 477 8823
imp 18147 89
all 18148
imp 18149 89
+ 8828 112
= 17 18151
imp 18152 89
all 18153
imp 18154 89
imp 18155 89
imp 18150 18156
imp 18157 89
imp 18158 89
imp 18146 18159
imp 18160 89
imp 18161 89
imp 373 18162
imp 18163 89
imp 18164 89
all 18165
imp 18166 89
imp 18167 89
all 18168
imp 18169 89
= 5 13954
imp 18171 89
imp 12852 18172
imp 18173 89
imp 18174 89
all 18175
imp 18176 89
imp 18170 18177
spec 1611 112 3362
spec 18178 5 18179
mp 18143 18180 3362
= 15111 1
mp 18114 3362 3362
intro 18183
intro 18184
mp 18116 3362 18185
intro 18186
dne 18187
subst 4024 17 997 18188 4647
= 15111 13954
imp 12852 3270
imp 634 18191
imp 13252 104
imp 2004 18193
all 18194
spec 18195 5 3362
spec 18192 1 18196
= 112 994
imp 18198 89
imp 670 18199
mp 670 3362 3362
intro 18201
intro 18202
mp 18200 3362 18203
intro 18204
dne 18205
mp 670 18197 18206
mp 12926 3362 3362
intro 18208
intro 18209
mp 18116 3362 18210
intro 18211
dne 18212
mp 12926 18207 18213
refl 994
law 18215
subst 18190 5 1 18214 18216
subst 18182 997 17 18189 18217
mp 18198 3362 3362
intro 18219
intro 18220
mp 18200 3362 18221
intro 18222
dne 18223
subst 3882 994 17 18218 18224
mp 5864 3362 18225
intro 18226
gen 18227
mp 18119 18181 18228
intro 18229
dne 18230
mp 37 3362 18231
intro 18232
gen 18233
mp 18083 18113 18234
intro 18235
dne 18236
intro 18237
intro 18238
gen 18239
gen 18240
intro 18241
gen 18242
mp 18064 18077 18243
mp 1641 18034 18244
intro 18245
imp 18083 89
= 112 997
imp 18248 89
imp 12926 18249
imp 18250 89
imp 18251 89
all 18252
imp 18253 89
s 15111
= 7 18255
imp 18256 89
all 18257
imp 18258 89
* 1 18255
+ 18260 5
= 112 18261
imp 18262 89
all 18263
imp 18264 89
imp 18265 89
imp 18259 18266
imp 18267 89
imp 18268 89
all 18269
= 316 272
imp 18271 89
all 18272
imp 18273 89
imp 18274 89
imp 261 18275
imp 18276 89
imp 18277 89
all 18278
imp 18279 89
all 18280
spec 289 5 3362
spec 18281 1 18282
spec 287 112 18283
= 127 13954
imp 18285 89
imp 12852 18286
imp 18287 89
imp 18288 89
all 18289
imp 18290 89
spec 18289 1 3362
= 127 366
imp 18293 89
all 18294
imp 18295 89
imp 18296 89
imp 365 18297
imp 18298 89
= 478 272
imp 18300 89
all 18301
imp 18302 89
imp 18303 89
imp 261 18304
imp 18305 89
= 478 390
imp 18307 89
all 18308
imp 18309 89
imp 18310 89
imp 388 18311
imp 18312 89
imp 18306 18313
imp 473 18314
all 18315
all 18316
= 169 481
imp 18318 89
all 18319
imp 18320 89
+ 486 17
= 127 18322
imp 18323 89
all 18324
imp 18325 89
imp 18326 89
imp 18321 18327
imp 18328 89
imp 18329 89
imp 18317 18330
imp 18331 89
imp 18332 89
imp 18299 18333
imp 18334 89
imp 18335 89
all 18336
imp 18337 89
spec 12924 17 3362
= 361 7086
imp 18340 89
all 18341
imp 18342 89
+ 7091 51
= 112 18344
imp 18345 89
all 18346
imp 18347 89
imp 18348 89
imp 18343 18349
imp 18350 89
* 382 127
s 18352
= 381 18353
imp 18354 89
all 18355
imp 18356 89
* 1 18353
+ 18358 379
= 316 18359
imp 18360 89
all 18361
imp 18362 89
imp 18363 89
imp 18357 18364
imp 18365 89
imp 1170 18366
imp 1571 18367
all 18368
all 18369
imp 18370 18269
imp 18371 89
imp 18372 89
imp 18351 18373
imp 18374 89
spec 18336 5 3362
mp 18351 3362 3362
= 7 830
imp 18378 89
all 18379
imp 18380 89
+ 9741 5
= 478 18382
imp 18383 89
all 18384
imp 18385 89
imp 18386 89
imp 18381 18387
imp 18388 89
+ 17876 1
= 18390 9751
imp 18391 89
all 18392
imp 18393 89
+ 9756 17875
= 478 18395
imp 18396 89
all 18397
imp 18398 89
imp 18399 89
imp 18394 18400
imp 18401 89
imp 18389 18402
imp 11285 18403
* 382 478
s 18405
= 381 18406
imp 18407 89
all 18408
imp 18409 89
* 1 18406
+ 18411 379
= 642 18412
imp 18413 89
all 18414
imp 18415 89
imp 18416 89
imp 18410 18417
imp 18418 89
imp 957 18419
imp 9105 18420
all 18421
spec 18422 5 3362
spec 18404 1 18423
imp 8270 8276
imp 11253 18425
imp 108 9658
imp 10629 18427
all 18428
spec 125 6 3362
spec 18429 478 18430
spec 18426 479 18431
mp 1571 18432 3362
mp 8266 18433 8284
mp 13784 18424 18434
mp 1170 18435 3362
intro 18436
intro 18437
gen 18438
gen 18439
mp 18370 3362 18440
mp 18268 18441 3362
intro 18442
mp 18372 18377 18443
intro 18444
mp 18375 18376 18445
intro 18446
mp 18338 18339 18447
intro 18448
mp 12926 3362 18449
+ 1576 1
* 1827 17
s 18452
= 18451 18453
imp 18454 89
all 18455
imp 18456 89
* 1 18453
+ 18458 1575
= 112 18459
imp 18460 89
all 18461
imp 18462 89
imp 18463 89
imp 18457 18464
imp 18465 89
= 441 18453
imp 18467 89
all 18468
imp 18469 89
+ 18458 127
= 112 18471
imp 18472 89
all 18473
imp 18474 89
imp 18475 89
imp 18470 18476
imp 18477 89
= 7 7622
imp 18479 89
all 18480
imp 18481 89
+ 7627 5
= 127 18483
imp 18484 89
all 18485
imp 18486 89
imp 18487 89
imp 18482 18488
imp 18489 89
imp 18490 3882
imp 8310 18491
= 169 8313
imp 18493 89
all 18494
imp 18495 89
+ 8318 17
= 316 18497
imp 18498 89
all 18499
imp 18500 89
imp 18501 89
imp 18496 18502
imp 18503 89
imp 8338 104
imp 18504 18505
all 18506
imp 18389 104
imp 9749 18508
all 18509
all 18510
= 642 318
imp 18512 89
all 18513
imp 18514 89
imp 18515 89
imp 315 18516
imp 18517 89
= 642 1043
imp 18519 89
all 18520
imp 18521 89
imp 18522 89
imp 1042 18523
imp 18524 89
imp 18525 104
imp 18518 18526
all 18527
all 18528
all 18529
spec 1056 17 3362
spec 18530 5 18531
spec 18511 440 18532
spec 18507 112 18533
spec 18492 997 18534
mp 18478 18535 3362
= 402 326
imp 18537 89
all 18538
imp 18539 89
= 2424 479
imp 18541 89
all 18542
imp 18543 89
= 7 7606
imp 18545 89
all 18546
imp 18547 89
+ 7611 5
= 127 18549
imp 18550 89
all 18551
imp 18552 89
imp 18553 89
imp 18548 18554
imp 18555 89
+ 481 1
= 18557 7622
imp 18558 89
all 18559
imp 18560 89
+ 7627 480
= 127 18562
imp 18563 89
all 18564
imp 18565 89
imp 18566 89
imp 18561 18567
imp 18568 89
imp 18556 18569
imp 18544 18570
imp 13784 18367
all 18572
spec 18573 127 3362
spec 18571 1 18574
spec 92 440 3362
mp 18540 18575 18576
mp 18268 18577 3362
mp 18466 18536 18578
mp 18248 18450 18579
intro 18580
mp 18251 18292 18581
intro 18582
mp 18291 3362 18583
intro 18584
gen 18585
mp 18270 18284 18586
intro 18587
dne 18588
intro 18589
mp 1557 3362 8470
intro 18591
dne 18592
mp 1555 18590 18593
intro 18594
mp 1202 3362 3362
intro 18596
intro 18597
mp 1557 3362 18598
intro 18599
dne 18600
mp 1202 18595 18601
intro 18602
mp 1558 3362 3362
intro 18604
intro 18605
mp 1560 3362 18606
intro 18607
dne 18608
mp 1558 18603 18609
intro 18610
mp 373 3362 3362
intro 18612
intro 18613
mp 1560 3362 18614
intro 18615
dne 18616
mp 373 18611 18617
intro 18618
mp 1561 18619 3362
mp 18254 3362 18620
intro 18621
gen 18622
mp 1563 3362 18623
intro 18624
dne 18625
mp 18247 3362 18626
intro 18627
gen 18628
mp 1566 3362 18629
intro 18630
dne 18631
intro 18632
gen 18633
gen 18634
mp 1612 18246 18635
intro 18636
= 5 51
= 17 51
spec 7113 51 7139
mp 1528 18640 3362
mp 373 18641 3362
intro 18642
mp 1530 3362 7154
intro 18644
dne 18645
mp 1528 18643 18646
intro 18647
mp 710 3362 3362
intro 18649
intro 18650
mp 1530 3362 18651
intro 18652
dne 18653
mp 710 18648 18654
intro 18655
mp 1531 3362 3362
intro 18657
intro 18658
mp 1533 3362 18659
intro 18660
dne 18661
mp 1531 18656 18662
intro 18663
mp 1533 3362 18614
intro 18665
dne 18666
mp 373 18664 18667
intro 18668
mp 1534 18669 3362
mp 18639 3362 18670
intro 18671
gen 18672
mp 1536 3362 18673
intro 18674
dne 18675
mp 18638 3362 18676
intro 18677
gen 18678
mp 1539 3362 18679
intro 18680
dne 18681
intro 18682
gen 18683
mp 1543 18637 18684
intro 18685
imp 204 89
spec 988 1 3362
spec 987 5 18688
mp 18687 18689 3362
mp 186 3362 18690
intro 18691
dne 18692
intro 18693
gen 18694
gen 18695
mp 1516 18686 18696
intro 18697
imp 707 1430
= 2 17
imp 18700 89
all 18701
imp 18702 89
= 1432 316
imp 634 1490
imp 18705 89
imp 18706 89
imp 18704 18707
imp 18708 89
imp 18709 89
all 18710
imp 18711 89
imp 18712 89
all 18713
imp 18714 89
imp 18715 89
all 18716
imp 18717 89
imp 18718 89
all 18719
imp 18720 89
imp 18703 18721
imp 18722 89
imp 18699 18723
imp 18724 89
* 55 51
= 18726 1
+ 0 5
= 18728 5
+ 0 17
= 18730 17
= 18726 5
= 477 0
imp 18733 89
all 18734
imp 18735 89
imp 18736 1430
imp 6685 89
all 18738
imp 18739 89
= 1432 478
imp 1277 1490
imp 18742 89
imp 18743 89
imp 18741 18744
imp 18745 89
imp 18746 89
all 18747
imp 18748 89
imp 18749 89
all 18750
imp 18751 89
imp 18752 89
all 18753
imp 18754 89
imp 18755 89
all 18756
imp 18757 89
imp 18740 18758
imp 18759 89
imp 18737 18760
imp 18761 89
imp 18732 18762
imp 1601 18763
imp 722 18764
imp 1636 18765
imp 18731 18766
= 1432 112
= 441 0
imp 18769 89
all 18770
imp 18771 89
imp 18772 1430
= 2 127
imp 18774 89
all 18775
imp 18776 89
= 1432 642
imp 1980 1490
imp 18779 89
imp 18780 89
imp 18778 18781
imp 18782 89
imp 18783 89
all 18784
imp 18785 89
imp 18786 89
all 18787
imp 18788 89
imp 18789 89
all 18790
imp 18791 89
imp 18792 89
all 18793
imp 18794 89
imp 18777 18795
imp 18796 89
imp 18773 18797
imp 18798 89
imp 1483 18799
imp 506 18800
imp 1481 18801
imp 12593 18802
imp 18768 18803
all 18804
+ 0 127
= 18806 127
= 402 0
imp 18808 89
all 18809
imp 18810 89
imp 18811 1430
= 2 316
imp 18813 89
all 18814
imp 18815 89
= 1432 344
imp 1691 1490
imp 18818 89
imp 18819 89
imp 18817 18820
imp 18821 89
imp 18822 89
all 18823
imp 18824 89
imp 18825 89
all 18826
imp 18827 89
imp 18828 89
all 18829
imp 18830 89
imp 18831 89
all 18832
imp 18833 89
imp 18816 18834
imp 18835 89
imp 18812 18836
imp 18837 89
imp 1483 18838
imp 12926 18839
imp 1481 18840
imp 1457 18841
imp 18807 18842
all 18843
all 18844
= 2424 0
imp 18846 89
all 18847
imp 18848 89
imp 18849 1430
= 2 478
imp 18851 89
all 18852
imp 18853 89
= 1432 327
imp 2458 1490
imp 18856 89
imp 18857 89
imp 18855 18858
imp 18859 89
imp 18860 89
all 18861
imp 18862 89
imp 18863 89
all 18864
imp 18865 89
imp 18866 89
all 18867
imp 18868 89
imp 18869 89
all 18870
imp 18871 89
imp 18854 18872
imp 18873 89
imp 18850 18874
imp 18875 89
imp 1483 18876
imp 506 18877
imp 1481 18878
imp 634 18879
imp 18704 18880
all 18881
all 18882
all 18883
= 1302 0
imp 18885 89
all 18886
imp 18887 89
imp 18888 1307
= 2 642
imp 18890 89
all 18891
imp 18892 89
= 1432 334
imp 1481 1393
imp 18895 89
imp 18896 89
imp 1351 18897
imp 18898 89
imp 18899 89
imp 18894 18900
imp 18901 89
imp 18902 89
all 18903
imp 18904 89
imp 18905 89
all 18906
imp 18907 89
imp 18908 89
all 18909
imp 18910 89
imp 18911 89
all 18912
imp 18913 89
imp 18893 18914
imp 18915 89
imp 18889 18916
imp 18917 89
imp 508 18918
imp 506 18919
imp 1481 18920
imp 1277 18921
imp 18741 18922
all 18923
all 18924
all 18925
all 18926
spec 12796 0 12797
spec 18927 51 18928
spec 18884 5 18929
spec 18845 1 18930
spec 18805 51 18931
spec 18767 1 18932
spec 3 5 3362
mp 18729 18933 18934
mp 1195 18935 3362
mp 722 18936 3362
mp 1195 18937 3362
* 291 51
= 18939 1
= 18939 52
refl 18726
law 18942
subst 18941 55 1 16974 18943
subst 18940 52 1 12813 18944
mp 18727 18938 18945
mp 18725 3362 18946
intro 18947
gen 18948
mp 1238 12533 18949
intro 18950
dne 18951
gen 18952
mp 1512 18698 18953
intro 18954
spec 181 478 3362
= 4910 5
imp 18957 89
all 18958
imp 18959 89
= 346 5
imp 18961 89
all 18962
imp 18963 89
imp 18960 18964
imp 7321 18965
= 2902 17
imp 18967 89
all 18968
imp 18969 89
= 2902 5
imp 18971 89
all 18972
imp 18973 89
imp 108 18974
imp 18970 18975
all 18976
spec 125 479 3362
spec 18977 316 18978
spec 18966 478 18979
mp 1306 18980 3362
mp 1313 18981 17607
mp 12716 18956 18982
intro 18983
dne 18984
intro 18985
mp 1308 3362 18986
+ 344 478
= 18988 327
imp 13252 11587
imp 18990 89
imp 18991 89
imp 469 18992
imp 18993 89
imp 18994 89
imp 2458 18995
imp 18996 89
imp 18997 89
imp 18989 18998
imp 18999 89
imp 19000 89
all 19001
imp 19002 89
imp 19003 89
all 19004
imp 19005 89
imp 19006 89
all 19007
imp 19008 89
spec 1411 112 3362
+ 642 316
= 19011 344
= 1302 444
imp 19013 89
all 19014
imp 19015 89
+ 449 642
= 17 19017
imp 19018 89
all 19019
imp 19020 89
imp 19021 89
imp 19016 19022
imp 19023 89
imp 19024 89
imp 439 19025
imp 19026 89
imp 19027 89
imp 373 19028
imp 19029 89
imp 19030 89
all 19031
imp 19032 89
imp 19033 89
all 19034
imp 19035 89
imp 15390 89
imp 12852 19037
imp 19038 89
imp 19039 89
imp 1726 19040
imp 19041 89
imp 19042 89
imp 19036 19043
imp 19044 89
imp 19045 89
imp 19012 19046
imp 19047 89
imp 19048 89
all 19049
imp 19050 89
imp 19051 89
all 19052
imp 19053 89
spec 19007 17 3362
= 11015 642
= 2424 1701
imp 19057 89
all 19058
imp 19059 89
+ 1706 478
= 17 19061
imp 19062 89
all 19063
imp 19064 89
imp 19065 89
imp 19060 19066
imp 19067 89
imp 19068 89
imp 1698 19069
imp 19070 89
imp 19071 89
imp 373 19072
imp 19073 89
imp 19074 89
all 19075
imp 19076 89
imp 19077 89
all 19078
imp 19079 89
imp 15382 89
imp 12926 19081
imp 19082 89
imp 19083 89
imp 1277 19084
imp 19085 89
imp 19086 89
imp 19080 19087
imp 19088 89
imp 19089 89
imp 19056 19090
imp 19091 89
imp 19092 89
all 19093
imp 19094 89
spec 19052 5 3362
spec 19093 1 3362
mp 1242 3362 3362
mp 1277 3362 3362
mp 1301 3362 3362
mp 508 17940 3362
intro 19101
mp 511 19100 19102
intro 19103
mp 1918 19099 19104
intro 19105
mp 1921 19098 19106
intro 19107
mp 1924 19097 19108
intro 19109
mp 19095 19096 19110
intro 19111
mp 19054 19055 19112
intro 19113
mp 19009 19010 19114
intro 19115
intro 19116
mp 1414 18987 19117
intro 19118
intro 19119
intro 19120
intro 19121
intro 19122
intro 19123
gen 19124
gen 19125
gen 19126
gen 19127
gen 19128
gen 19129
gen 19130
mp 1429 18955 19131
intro 19132
imp 1567 89
all 19134
imp 19135 89
imp 1239 19136
all 19137
imp 1540 89
all 19139
imp 19140 89
ind 1239
spec 19139 51 3362
mp 722 19143 3362
intro 19144
mp 19141 19142 19145
imp 13799 89
all 19147
imp 19148 89
spec 19147 58 3362
* 326 112
s 19151
+ 19152 1
= 19153 2494
imp 19154 89
all 19155
imp 19156 89
+ 2499 19151
= 17 19158
imp 19159 89
all 19160
imp 19161 89
imp 19162 89
imp 19157 19163
imp 19164 89
imp 19165 89
imp 13787 19166
imp 19167 89
imp 19168 89
imp 373 19169
imp 19170 89
imp 19171 89
all 19172
imp 19173 89
imp 19174 89
all 19175
imp 19176 89
imp 1601 19177
spec 1235 5 3362
spec 19178 1 19179
mp 1195 19180 3362
mp 1233 19150 19181
intro 19182
mp 19149 3362 19183
intro 19184
gen 19185
mp 1238 3362 19186
intro 19187
dne 19188
intro 19189
gen 19190
mp 19138 19146 19191
mp 1240 19133 19192
intro 19193
* 326 127
s 19195
+ 19196 1
= 19197 2494
imp 19198 89
all 19199
imp 19200 89
+ 2499 19195
= 17 19202
imp 19203 89
all 19204
imp 19205 89
imp 19206 89
imp 19201 19207
imp 19208 89
imp 19209 89
imp 13787 19210
imp 19211 89
imp 19212 89
imp 373 19213
imp 19214 89
imp 19215 89
all 19216
imp 19217 89
imp 19218 89
all 19219
imp 19220 89
* 479 316
s 19222
+ 19223 1
= 19224 8740
imp 19225 89
all 19226
imp 19227 89
+ 8745 19222
= 17 19229
imp 19230 89
all 19231
imp 19232 89
imp 19233 89
imp 19228 19234
imp 19235 89
imp 19236 89
imp 18090 19237
imp 19238 89
imp 19239 89
imp 373 19240
imp 19241 89
imp 19242 89
all 19243
imp 19244 89
imp 19245 89
all 19246
imp 19247 89
imp 18087 9106
all 19249
all 19250
imp 19251 89
imp 19236 19252
imp 19253 89
imp 19254 89
all 19255
imp 19256 89
imp 19257 89
all 19258
imp 9105 9137
all 19260
all 19261
imp 19262 89
imp 18158 19263
imp 19264 89
imp 19265 89
all 19266
imp 19267 89
imp 19268 89
all 19269
imp 19270 89
* 237 17
spec 1137 237 9174
spec 19271 19272 19273
* 643 478
s 19275
+ 19276 1
= 19277 8823
imp 19278 89
all 19279
imp 19280 89
+ 8828 19275
= 17 19282
imp 19283 89
all 19284
imp 19285 89
imp 19286 89
imp 19281 19287
imp 19288 89
imp 19289 89
imp 18146 19290
imp 19291 89
imp 19292 89
imp 373 19293
imp 19294 89
imp 19295 89
all 19296
imp 19297 89
imp 19298 89
all 19299
imp 19300 89
* 345 642
s 19302
+ 19303 1
= 19304 9119
imp 19305 89
all 19306
imp 19307 89
+ 9124 19302
= 17 19309
imp 19310 89
all 19311
imp 19312 89
imp 19313 89
imp 19308 19314
imp 19315 89
imp 19316 89
imp 11389 19317
imp 19318 89
imp 19319 89
imp 373 19320
imp 19321 89
imp 19322 89
all 19323
imp 19324 89
imp 19325 89
all 19326
imp 19327 89
= 112 366
imp 19329 89
all 19330
imp 19331 89
imp 19332 89
imp 365 19333
imp 19334 89
= 316 390
imp 19336 89
all 19337
imp 19338 89
imp 19339 89
imp 388 19340
imp 19341 89
imp 18277 19342
imp 9105 19343
all 19344
all 19345
= 112 19282
imp 19347 89
all 19348
imp 19349 89
imp 19350 89
imp 19281 19351
imp 19352 89
imp 19353 89
imp 19346 19354
imp 19355 89
imp 19356 89
imp 19335 19357
imp 19358 89
imp 19359 89
all 19360
imp 19361 89
spec 19326 5 3362
spec 19360 1 3362
= 361 3011
imp 19365 89
all 19366
imp 19367 89
+ 3016 51
= 127 19369
imp 19370 89
all 19371
imp 19372 89
imp 19373 89
imp 19368 19374
imp 19375 89
= 231 479
imp 19377 89
all 19378
imp 19379 89
imp 9292 9297
spec 19250 0 3362
spec 19381 51 19382
spec 235 316 3362
mp 19380 19383 19384
mp 19376 19385 3362
mp 373 3362 19386
= 5 642
imp 19388 89
* 382 316
s 19390
= 381 19391
imp 19392 89
all 19393
imp 19394 89
* 1 19391
+ 19396 379
= 478 19397
imp 19398 89
all 19399
imp 19400 89
imp 19401 89
imp 19395 19402
imp 19403 89
= 11376 345
imp 19405 89
all 19406
imp 19407 89
= 9611 1250
imp 19409 89
all 19410
imp 19411 89
= 7 8174
imp 19413 89
all 19414
imp 19415 89
+ 8179 5
= 642 19417
imp 19418 89
all 19419
imp 19420 89
imp 19421 89
imp 19416 19422
imp 19423 89
= 7 554
imp 19425 89
all 19426
imp 19427 89
+ 559 5
= 316 19429
imp 19430 89
all 19431
imp 19432 89
imp 19433 89
imp 19428 19434
imp 19435 89
imp 19424 19436
imp 19412 19437
imp 1123 3232
imp 9136 19439
all 19440
spec 19441 6 3362
spec 19438 58 19442
= 9611 6
imp 19444 89
all 19445
imp 19446 89
imp 8276 19447
spec 175 6 3362
spec 19448 642 19449
mp 473 19450 3362
mp 19408 19443 19451
= 477 327
imp 19453 89
all 19454
imp 19455 89
= 18390 8174
imp 19457 89
all 19458
imp 19459 89
+ 8179 17875
= 642 19461
imp 19462 89
all 19463
imp 19464 89
imp 19465 89
imp 19460 19466
imp 19467 89
imp 8383 19468
imp 19456 19469
* 382 642
s 19471
= 381 19472
imp 19473 89
all 19474
imp 19475 89
* 1 19472
+ 19477 379
= 344 19478
imp 19479 89
all 19480
imp 19481 89
imp 19482 89
imp 19476 19483
imp 19484 89
imp 1123 19485
imp 604 19486
all 19487
spec 19488 5 3362
spec 19470 1 19489
mp 473 19490 3362
all 19441
imp 2101 1156
all 19493
all 19494
= 477 1250
imp 19496 89
all 19497
imp 19498 89
imp 1050 8383
imp 19499 19500
imp 19495 19501
* 168 327
s 19503
= 7 19504
imp 19505 89
all 19506
imp 19507 89
* 1 19504
+ 19509 5
= 334 19510
imp 19511 89
all 19512
imp 19513 89
imp 19514 89
imp 19508 19515
imp 19516 89
imp 19517 1123
imp 1771 19518
all 19519
all 19520
imp 3232 1123
imp 9136 19522
imp 19521 19523
all 19524
* 168 334
s 19526
= 7 19527
imp 19528 89
all 19529
imp 19530 89
* 1 19527
+ 19532 5
= 358 19533
imp 19534 89
all 19535
imp 19536 89
imp 19537 89
imp 19531 19538
imp 19539 89
imp 19540 1155
imp 942 19541
all 19542
all 19543
imp 957 1155
imp 1163 19545
imp 19544 19546
all 19547
all 19548
= 334 950
imp 19550 89
all 19551
imp 19552 89
imp 19553 89
imp 948 19554
imp 19555 89
imp 4055 19556
imp 942 19557
all 19558
all 19559
= 344 1069
imp 19561 89
all 19562
imp 19563 89
imp 19564 89
imp 1067 19565
imp 19566 89
imp 19567 19517
imp 1163 19568
imp 19560 19569
all 19570
all 19571
all 19572
imp 4124 957
imp 942 19574
all 19575
all 19576
imp 1170 19540
imp 1163 19578
imp 19577 19579
all 19580
all 19581
all 19582
all 19583
= 403 1148
imp 19585 89
all 19586
imp 19587 89
imp 19588 89
imp 1146 19589
imp 19590 89
imp 19591 957
imp 942 19592
all 19593
all 19594
= 1359 950
imp 19596 89
all 19597
imp 19598 89
imp 19599 89
imp 948 19600
imp 19601 89
imp 1170 19602
imp 1163 19603
imp 19595 19604
all 19605
all 19606
all 19607
all 19608
all 19609
spec 1179 316 3362
spec 19610 127 19611
spec 19584 112 19612
spec 19573 17 19613
spec 19549 643 19614
spec 19525 5 19615
spec 19502 1 19616
mp 19492 19617 3362
mp 18087 19618 3362
mp 279 19619 3362
mp 3232 19491 19620
mp 19404 19452 19621
intro 19622
= 25 344
imp 19624 89
all 19625
imp 19626 89
imp 3270 89
imp 19628 8276
imp 121 19629
spec 210 5 3362
spec 19630 642 19631
= 477 6
imp 19633 89
all 19634
imp 19635 89
imp 19636 121
spec 753 5 3362
spec 19637 642 19638
mp 18087 19639 3362
mp 19627 19632 19640
mp 19389 19641 3362
mp 473 19623 19642
mp 397 3362 19643
intro 19644
* 6 17
s 19646
+ 19647 1
s 6
* 19649 127
s 19650
= 19648 19651
imp 19652 89
all 19653
imp 19654 89
* 1 19651
+ 19656 19646
= 316 19657
imp 19658 89
all 19659
imp 19660 89
imp 19661 89
imp 19655 19662
imp 19663 89
subst 5103 5 642 3362 5179
+ 1252 1
* 2105 127
s 19667
= 19666 19668
imp 19669 89
all 19670
imp 19671 89
* 1 19668
+ 19673 1251
= 316 19674
imp 19675 89
all 19676
imp 19677 89
imp 19678 89
imp 19672 19679
imp 19680 89
= 7 13960
imp 19682 89
all 19683
imp 19684 89
* 1 13960
+ 19686 5
= 127 19687
imp 19688 89
all 19689
imp 19690 89
imp 19691 89
imp 19685 19692
imp 19693 89
= 1302 13960
imp 19695 89
all 19696
imp 19697 89
+ 19686 642
= 127 19699
imp 19700 89
all 19701
imp 19702 89
imp 19703 89
imp 19698 19704
imp 19705 89
= 346 13987
imp 19707 89
all 19708
imp 19709 89
* 1 13987
+ 19711 344
= 316 19712
imp 19713 89
all 19714
imp 19715 89
imp 19716 89
imp 19710 19717
imp 19718 89
= 7 13987
imp 19720 89
all 19721
imp 19722 89
+ 19711 5
= 316 19724
imp 19725 89
all 19726
imp 19727 89
imp 19728 89
imp 19723 19729
imp 19730 89
imp 19731 4782
imp 19719 19732
= 169 14014
imp 19734 89
all 19735
imp 19736 89
* 1 14014
+ 19738 17
= 478 19739
imp 19740 89
all 19741
imp 19742 89
imp 19743 89
imp 19737 19744
imp 19745 89
= 7 14014
imp 19747 89
all 19748
imp 19749 89
+ 19738 5
= 478 19751
imp 19752 89
all 19753
imp 19754 89
imp 19755 89
imp 19750 19756
imp 19757 89
imp 19758 104
imp 19746 19759
all 19760
spec 8387 642 8401
spec 19761 478 19762
spec 19733 1 19763
* 345 316
s 19765
= 1302 19766
imp 19767 89
all 19768
imp 19769 89
* 1 19766
+ 19771 642
= 478 19772
imp 19773 89
all 19774
imp 19775 89
imp 19776 89
imp 19770 19777
imp 19778 89
* 1250 478
s 19780
= 7 19781
imp 19782 89
all 19783
imp 19784 89
* 1 19781
+ 19786 5
= 642 19787
imp 19788 89
all 19789
imp 19790 89
imp 19791 89
imp 19785 19792
imp 19793 89
imp 19794 19731
imp 10105 19795
spec 19441 642 3362
spec 19796 478 19797
mp 10101 19798 10140
mp 19779 19799 3362
mp 19706 19764 19800
= 169 871
imp 19802 89
all 19803
imp 19804 89
* 1 871
+ 19806 17
= 316 19807
imp 19808 89
all 19809
imp 19810 89
imp 19811 89
imp 19805 19812
imp 19813 89
subst 19814 5 642 3362 3362
mp 19694 19801 19815
subst 19681 478 1 19816 3362
subst 19664 642 5 19665 19817
mp 397 3362 19818
intro 19819
mp 19389 19645 19820
intro 19821
dne 19822
intro 19823
intro 19824
gen 19825
gen 19826
mp 18090 3362 19827
mp 19236 19828 3362
intro 19829
mp 19239 19387 19830
intro 19831
mp 19242 19364 19832
intro 19833
mp 19362 19363 19834
intro 19835
intro 19836
mp 19251 3362 3362
intro 19838
intro 19839
mp 19253 3362 19840
intro 19841
dne 19842
mp 19251 19837 19843
intro 19844
mp 19236 3362 3362
intro 19846
intro 19847
mp 19253 3362 19848
intro 19849
dne 19850
mp 19236 19845 19851
intro 19852
mp 19254 19853 3362
mp 19328 3362 19854
intro 19855
gen 19856
mp 19256 3362 19857
intro 19858
dne 19859
mp 19301 3362 19860
intro 19861
gen 19862
mp 19259 19274 19863
intro 19864
dne 19865
intro 19866
mp 1104 3362 3362
intro 19868
intro 19869
mp 1185 3362 19870
intro 19871
dne 19872
mp 1104 19867 19873
intro 19874
mp 1183 3362 3362
intro 19876
intro 19877
mp 1185 3362 19878
intro 19879
dne 19880
mp 1183 19875 19881
intro 19882
mp 1186 3362 3362
intro 19884
intro 19885
mp 1188 3362 19886
intro 19887
dne 19888
mp 1186 19883 19889
intro 19890
mp 1188 3362 18614
intro 19892
dne 19893
mp 373 19891 19894
intro 19895
mp 1189 19896 3362
mp 19248 3362 19897
intro 19898
gen 19899
mp 1191 3362 19900
intro 19901
dne 19902
mp 19221 3362 19903
intro 19904
gen 19905
mp 1194 3362 19906
intro 19907
dne 19908
intro 19909
gen 19910
gen 19911
mp 1236 19194 19912
intro 19913
= 7 8220
imp 19915 89
all 19916
imp 19917 89
+ 8225 5
= 344 19919
imp 19920 89
all 19921
imp 19922 89
imp 19923 89
imp 19918 19924
imp 19925 89
imp 19926 89
all 19927
imp 1155 89
all 19929
imp 19930 89
= 334 272
imp 19932 89
all 19933
imp 19934 89
imp 19935 89
imp 261 19936
imp 19937 89
imp 19938 89
all 19939
imp 19940 89
all 19941
spec 289 478 3362
spec 19942 316 19943
spec 19931 5 19944
= 7 8629
imp 19946 89
all 19947
imp 19948 89
+ 8634 5
= 327 19950
imp 19951 89
all 19952
imp 19953 89
imp 19954 89
imp 19949 19955
imp 19956 89
= 7 2228
imp 19958 89
all 19959
imp 19960 89
+ 2233 5
= 642 19962
imp 19963 89
all 19964
imp 19965 89
imp 19966 89
imp 19961 19967
imp 19968 89
imp 19969 104
imp 2241 19970
= 7 2410
imp 19972 89
all 19973
imp 19974 89
+ 2415 5
= 344 19976
imp 19977 89
all 19978
imp 19979 89
imp 19980 89
imp 19975 19981
imp 19982 89
imp 19983 104
imp 2423 19984
all 19985
spec 6882 17 6903
spec 19986 1 19987
spec 19971 5 19988
imp 19957 19969
imp 1765 19990
imp 1108 19518
all 19992
spec 19993 17 3362
spec 19991 1 19994
mp 2095 19995 3362
mp 19926 19996 3362
mp 18389 19989 19997
mp 9749 19998 3362
subst 19957 1 5 19999 3362
mp 8233 3362 20000
intro 20001
gen 20002
mp 19928 19945 20003
intro 20004
dne 20005
intro 20006
intro 20007
intro 20008
gen 20009
gen 20010
gen 20011
gen 20012
gen 20013
gen 20014
gen 20015
mp 1180 19914 20016
intro 20017
imp 810 769
imp 730 20019
all 20020
+ 316 17
+ 20022 1
= 20023 5
imp 20024 89
all 20025
imp 20026 89
imp 20027 89
imp 20021 20028
imp 20029 89
imp 20030 89
imp 730 20031
imp 20032 89
imp 20033 89
all 20034
+ 1955 1
= 20036 5
imp 20037 89
all 20038
imp 20039 89
imp 20040 89
imp 772 20041
imp 20042 89
imp 20043 89
imp 730 20044
imp 20045 89
imp 20046 89
all 20047
imp 20048 89
spec 782 113 3362
spec 20049 5 20050
imp 1155 279
imp 1571 20052
all 20053
all 20054
imp 20055 89
imp 1624 20056
imp 20057 89
imp 20058 89
all 20059
imp 20060 89
imp 20061 89
all 20062
imp 20063 89
imp 1123 1076
imp 1108 20065
all 20066
all 20067
imp 20068 89
all 20069
= 352 5
imp 20071 89
all 20072
imp 20073 89
imp 11499 769
imp 730 20075
all 20076
= 1309 5
imp 20078 89
all 20079
imp 20080 89
imp 1155 1076
imp 1571 20082
all 20083
all 20084
imp 20085 89
all 20086
imp 20087 89
imp 20081 20088
imp 20077 20089
imp 730 20090
imp 19517 1076
imp 942 20092
all 20093
all 20094
imp 20095 89
all 20096
imp 20097 89
imp 18960 20098
imp 772 20099
imp 730 20100
all 20101
= 358 950
imp 20103 89
all 20104
imp 20105 89
imp 20106 89
imp 948 20107
imp 20108 89
imp 20109 1076
imp 942 20110
all 20111
all 20112
imp 20113 89
all 20114
imp 20115 89
imp 8270 20116
imp 772 20117
imp 730 20118
all 20119
all 20120
spec 1089 127 3362
spec 20121 112 20122
spec 20102 17 20123
spec 20091 1 20124
mp 730 20125 3362
mp 20021 20126 3362
= 352 20022
imp 20128 89
all 20129
imp 20130 89
= 1309 1955
imp 20132 89
all 20133
imp 20134 89
imp 20040 20081
imp 20135 20136
= 4910 17
imp 20138 89
all 20139
imp 20140 89
imp 108 18960
imp 20141 20142
all 20143
spec 125 127 3362
spec 20144 15268 20145
spec 20137 1 20146
= 15268 15268
spec 20129 5 3362
refl 15268
law 20150
mp 20148 20149 20151
intro 20152
mp 20131 20147 20153
mp 20027 20154 3362
mp 20074 20127 20155
imp 19517 279
imp 473 20157
all 20158
all 20159
imp 20160 89
imp 8783 20161
imp 20162 89
imp 20163 89
all 20164
imp 20165 89
imp 20166 89
all 20167
imp 20168 89
= 441 19152
imp 20170 89
all 20171
imp 20172 89
* 1 19152
+ 20174 127
= 5 20175
imp 20176 89
all 20177
imp 20178 89
imp 20179 89
imp 20173 20180
imp 20181 89
= 127 3225
imp 20183 89
all 20184
imp 20185 89
imp 20186 89
imp 3223 20187
imp 20188 89
= 112 3225
imp 20190 89
all 20191
imp 20192 89
imp 20193 89
imp 3223 20194
imp 20195 89
imp 20189 20196
imp 1571 20197
all 20198
all 20199
imp 20200 89
imp 20182 20201
imp 20202 89
imp 20203 89
all 20204
imp 11499 862
imp 730 20206
all 20207
= 8 478
imp 20209 89
all 20210
imp 20211 89
imp 20212 928
imp 730 20213
all 20214
* 479 127
s 20216
= 169 20217
imp 20218 89
all 20219
imp 20220 89
* 1 20217
+ 20222 17
= 5 20223
imp 20224 89
all 20225
imp 20226 89
imp 20227 89
imp 20221 20228
imp 20229 89
= 316 950
imp 20231 89
all 20232
imp 20233 89
imp 20234 89
imp 948 20235
imp 20236 89
imp 20237 964
imp 473 20238
all 20239
all 20240
imp 20241 89
imp 20230 20242
imp 20243 89
imp 20244 89
all 20245
imp 20246 89
imp 765 20247
imp 20215 20248
imp 924 20249
imp 765 814
imp 730 20251
all 20252
= 5 9742
imp 20254 89
all 20255
imp 20256 89
imp 20257 89
imp 9740 20258
imp 20259 89
= 478 1116
imp 20261 89
all 20262
imp 20263 89
imp 20264 89
imp 1114 20265
imp 20266 89
= 112 1116
imp 20268 89
all 20269
imp 20270 89
imp 20271 89
imp 1114 20272
imp 20273 89
imp 20267 20274
imp 942 20275
all 20276
all 20277
imp 20278 89
imp 20260 20279
imp 20280 89
imp 20281 89
all 20282
imp 20283 89
imp 810 20284
imp 20253 20285
imp 806 20286
all 20287
spec 980 1 3362
spec 979 5 20289
spec 20288 112 20290
spec 20250 17 20291
mp 726 20292 3362
mp 20208 20293 3362
= 20036 17
imp 20295 89
all 20296
imp 20297 89
= 113 1955
imp 20299 89
all 20300
imp 20301 89
= 128 11657
imp 20303 89
all 20304
imp 20305 89
+ 11657 1
= 20307 5
imp 20308 89
all 20309
imp 20310 89
imp 20311 1061
imp 20306 20312
= 352 17
imp 20314 89
all 20315
imp 20316 89
imp 108 20074
imp 20317 20318
all 20319
spec 125 17 3362
spec 20320 20022 20321
spec 20313 5 20322
+ 17 316
= 20324 20022
spec 20300 316 3362
+ 1 112
= 113 20327
spec 15 17 3362
spec 20328 316 20329
mp 20325 20326 20330
intro 20331
mp 20302 20323 20332
mp 20298 20333 3362
mp 117 20294 20334
= 2424 645
imp 20336 89
all 20337
imp 20338 89
+ 650 478
= 17 20340
imp 20341 89
all 20342
imp 20343 89
imp 20344 89
imp 20339 20345
imp 20346 89
imp 19540 279
imp 638 20348
all 20349
all 20350
imp 20351 89
imp 20347 20352
imp 20353 89
imp 20354 89
all 20355
imp 20356 89
imp 20357 89
all 20358
imp 20359 89
spec 20358 1 3362
imp 1155 20196
imp 1571 20362
all 20363
all 20364
imp 20365 89
imp 20182 20366
imp 20367 89
spec 20164 17 3362
mp 20182 3362 3362
= 316 8376
imp 20371 89
all 20372
imp 20373 89
imp 20374 89
imp 8375 20375
imp 20376 89
= 127 8376
imp 20378 89
all 20379
imp 20380 89
imp 20381 89
imp 8375 20382
imp 20383 89
imp 20377 20384
imp 11253 20385
= 316 1116
imp 20387 89
all 20388
imp 20389 89
imp 20390 89
imp 1114 20391
imp 20392 89
imp 20267 20393
imp 638 20394
all 20395
spec 20396 5 3362
spec 20386 1 20397
mp 1571 20398 3362
* 237 327
s 20400
= 7 20401
imp 20402 89
all 20403
imp 20404 89
* 1 20401
+ 20406 5
= 334 20407
imp 20408 89
all 20409
imp 20410 89
imp 20411 89
imp 20405 20412
imp 20413 89
imp 20414 20377
imp 11253 20415
imp 19540 20267
imp 638 20417
all 20418
spec 20419 5 3362
spec 20416 1 20420
mp 1571 20421 3362
mp 1155 20422 3362
mp 20189 20399 20423
intro 20424
intro 20425
gen 20426
gen 20427
mp 20365 20370 20428
intro 20429
mp 20368 20369 20430
intro 20431
mp 20166 20361 20432
intro 20433
intro 20434
mp 20200 3362 3362
intro 20436
intro 20437
mp 20202 3362 20438
intro 20439
dne 20440
mp 20200 20435 20441
intro 20442
intro 20370
intro 20444
mp 20202 3362 20445
intro 20446
dne 20447
mp 20182 20443 20448
intro 20449
mp 20203 20450 3362
mp 20360 3362 20451
intro 20452
gen 20453
mp 20205 20335 20454
intro 20455
dne 20456
mp 20169 3362 20457
intro 20458
gen 20459
mp 20070 20156 20460
intro 20461
dne 20462
intro 20463
mp 20027 3362 3362
intro 20465
intro 20466
mp 20029 3362 20467
intro 20468
dne 20469
mp 20027 20464 20470
intro 20471
mp 20021 3362 3362
intro 20473
intro 20474
mp 20029 3362 20475
intro 20476
dne 20477
mp 20021 20472 20478
intro 20479
mp 20030 3362 3362
intro 20481
intro 20482
mp 20032 3362 20483
intro 20484
dne 20485
mp 20030 20480 20486
intro 20487
mp 730 3362 3362
intro 20489
intro 20490
mp 20032 3362 20491
intro 20492
dne 20493
mp 730 20488 20494
intro 20495
mp 20033 20496 3362
mp 20064 3362 20497
intro 20498
gen 20499
mp 20035 20051 20500
intro 20501
dne 20502
gen 20503
gen 20504
gen 20505
gen 20506
mp 1140 20018 20507
intro 20508
= 169 127
imp 20510 89
all 20511
imp 20512 89
imp 1123 20196
imp 20513 20514
all 20515
all 20516
imp 20517 89
all 20518
imp 20519 89
imp 765 20520
all 20521
spec 20521 5 3362
spec 92 5 3362
mp 12542 20523 20524
intro 20525
= 169 440
imp 20527 89
all 20528
imp 20529 89
imp 20530 20514
all 20531
all 20532
imp 20533 89
all 20534
imp 20535 89
imp 869 20536
imp 20521 20537
all 20538
imp 707 1077
all 20540
all 20541
imp 20542 89
all 20543
imp 20544 89
imp 18703 20545
ind 20521
= 0 272
imp 20548 89
all 20549
imp 20550 89
imp 20551 89
imp 261 20552
imp 20553 89
imp 3232 20554
imp 707 20555
all 20556
all 20557
spec 20543 0 3362
spec 181 5 3362
imp 97 8276
imp 18736 20561
spec 18429 0 18430
spec 20562 5 20563
mp 707 20564 3362
spec 97 5 3362
mp 18703 20565 20566
mp 12537 20560 20567
intro 20568
dne 20569
intro 20570
intro 20571
gen 20572
gen 20573
mp 20558 20559 20574
intro 20575
intro 20576
mp 20546 20547 20577
mp 765 3362 3362
= 169 326
imp 20580 89
all 20581
imp 20582 89
imp 1155 964
imp 20583 20584
all 20585
all 20586
imp 20587 89
all 20588
imp 20589 89
imp 8383 89
all 20591
spec 3350 5 3364
imp 19517 20274
imp 1199 20594
all 20595
all 20596
imp 20597 89
all 20598
imp 20599 89
= 5 9338
imp 20601 89
all 20602
imp 20603 89
imp 20604 89
imp 9336 20605
imp 20606 89
imp 20393 20274
imp 1108 20608
all 20609
all 20610
imp 20611 89
imp 20607 20612
imp 20613 89
imp 20614 89
all 20615
= 59 478
imp 20617 89
all 20618
imp 20619 89
imp 11499 20620
imp 730 20621
all 20622
= 5 9437
imp 20624 89
all 20625
imp 20626 89
imp 20627 89
imp 9435 20628
imp 20629 89
= 478 1148
imp 20631 89
all 20632
imp 20633 89
imp 20634 89
imp 1146 20635
imp 20636 89
= 112 1148
imp 20638 89
all 20639
imp 20640 89
imp 20641 89
imp 1146 20642
imp 20643 89
imp 20637 20644
imp 1571 20645
all 20646
all 20647
imp 20648 89
imp 20630 20649
imp 20650 89
imp 20651 89
all 20652
imp 20653 89
imp 11499 20654
imp 20623 20655
imp 3219 20656
= 59 642
imp 20658 89
all 20659
imp 20660 89
imp 765 20661
imp 730 20662
all 20663
= 5 8226
imp 20665 89
all 20666
imp 20667 89
imp 20668 89
imp 8224 20669
imp 20670 89
= 642 19510
imp 20672 89
all 20673
imp 20674 89
imp 20675 89
imp 19508 20676
imp 20677 89
= 112 19510
imp 20679 89
all 20680
imp 20681 89
imp 20682 89
imp 19508 20683
imp 20684 89
imp 20678 20685
imp 942 20686
all 20687
all 20688
imp 20689 89
imp 20671 20690
imp 20691 89
imp 20692 89
all 20693
imp 20694 89
imp 20212 20695
imp 20664 20696
imp 5813 20697
all 20698
= 344 950
imp 20700 89
all 20701
imp 20702 89
imp 20703 89
imp 948 20704
imp 20705 89
imp 20706 964
imp 942 20707
all 20708
all 20709
imp 20710 89
imp 938 20711
imp 20712 89
imp 20713 89
all 20714
imp 20715 89
imp 765 20716
imp 931 20717
imp 924 20718
all 20719
all 20720
spec 980 5 3362
spec 20721 112 20722
spec 20699 17 20723
spec 20657 1 20724
mp 806 20725 3362
= 8 642
imp 20727 89
all 20728
imp 20729 89
imp 20730 20620
imp 730 20731
spec 20732 1 3362
mp 730 20733 3362
imp 20074 108
imp 10281 20735
spec 125 1 3362
spec 124 112 20737
spec 20736 316 20738
mp 810 20739 3362
mp 10942 20740 3362
mp 20212 20734 20741
intro 20742
intro 20743
gen 20744
mp 817 20726 20745
= 4910 127
imp 20747 89
all 20748
imp 20749 89
imp 8270 108
imp 19627 20751
spec 124 478 20737
spec 20752 112 20753
imp 9588 9726
= 8 327
imp 20756 89
all 20757
imp 20758 89
imp 1155 20759
all 20760
= 8 334
imp 20762 89
all 20763
imp 20764 89
imp 19938 20765
all 20766
all 20767
spec 985 478 3362
spec 20768 316 20769
spec 20761 17 20770
spec 20755 1 20771
mp 8383 20772 3362
mp 20730 20754 20773
mp 20750 20774 3362
mp 810 20746 20775
imp 19540 20644
imp 13784 20777
all 20778
all 20779
imp 20780 89
all 20781
imp 20782 89
spec 20781 1 3362
= 5 316
imp 20785 89
= 477 642
imp 20787 89
all 20788
imp 20789 89
= 478 6871
imp 20791 89
all 20792
imp 20793 89
imp 20794 89
imp 6870 20795
imp 20796 89
= 127 6871
imp 20798 89
all 20799
imp 20800 89
imp 20801 89
imp 6870 20802
imp 20803 89
imp 20797 20804
imp 20790 20805
= 316 19510
imp 20807 89
all 20808
imp 20809 89
imp 20810 89
imp 19508 20811
imp 20812 89
imp 20678 20813
imp 473 20814
all 20815
spec 20816 5 3362
spec 20806 1 20817
mp 1108 20818 3362
* 237 334
s 20820
= 7 20821
imp 20822 89
all 20823
imp 20824 89
* 1 20821
+ 20826 5
= 358 20827
imp 20828 89
all 20829
imp 20830 89
imp 20831 89
imp 20825 20832
imp 20833 89
imp 20834 20797
imp 20790 20835
imp 4055 20678
imp 473 20837
all 20838
spec 20839 5 3362
spec 20836 1 20840
mp 1108 20841 3362
mp 19517 20842 3362
mp 20393 20819 20843
intro 20844
spec 19630 316 19631
spec 19637 316 19638
mp 1199 20847 3362
mp 10735 20846 20848
mp 20786 20849 3362
mp 1108 20845 20850
mp 20274 3362 20851
intro 20852
* 6 344
s 20854
= 169 20855
imp 20856 89
all 20857
imp 20858 89
* 1 20855
+ 20860 17
= 127 20861
imp 20862 89
all 20863
imp 20864 89
imp 20865 89
imp 20859 20866
imp 20867 89
subst 5103 5 316 3362 5179
= 7 6285
imp 20870 89
all 20871
imp 20872 89
+ 6290 5
= 334 20874
imp 20875 89
all 20876
imp 20877 89
imp 20878 89
imp 20873 20879
imp 20880 89
* 643 344
s 20882
= 7 20883
imp 20884 89
all 20885
imp 20886 89
* 1 20883
+ 20888 5
= 127 20889
imp 20890 89
all 20891
imp 20892 89
imp 20893 89
imp 20887 20894
imp 20895 89
= 441 6285
imp 20897 89
all 20898
imp 20899 89
+ 6290 127
= 334 20901
imp 20902 89
all 20903
imp 20904 89
imp 20905 89
imp 20900 20906
imp 20907 89
* 643 334
s 20909
= 402 20910
imp 20911 89
all 20912
imp 20913 89
* 1 20910
+ 20915 316
= 358 20916
imp 20917 89
all 20918
imp 20919 89
imp 20920 89
imp 20914 20921
imp 20922 89
= 7 20910
imp 20924 89
all 20925
imp 20926 89
+ 20915 5
= 358 20928
imp 20929 89
all 20930
imp 20931 89
imp 20932 89
imp 20927 20933
imp 20934 89
imp 20935 3882
imp 20923 20936
* 345 358
s 20938
= 169 20939
imp 20940 89
all 20941
imp 20942 89
* 1 20939
+ 20944 17
= 1359 20945
imp 20946 89
all 20947
imp 20948 89
imp 20949 89
imp 20943 20950
imp 20951 89
= 7 20939
imp 20953 89
all 20954
imp 20955 89
+ 20944 5
= 1359 20957
imp 20958 89
all 20959
imp 20960 89
imp 20961 89
imp 20956 20962
imp 20963 89
imp 20964 104
imp 20952 20965
all 20966
* 237 1359
s 20968
= 169 20969
imp 20970 89
all 20971
imp 20972 89
* 1 20969
+ 20974 17
= 432 20975
imp 20976 89
all 20977
imp 20978 89
imp 20979 89
imp 20973 20980
imp 20981 89
= 7 20969
imp 20983 89
all 20984
imp 20985 89
+ 20974 5
= 432 20987
imp 20988 89
all 20989
imp 20990 89
imp 20991 89
imp 20986 20992
imp 20993 89
imp 20994 104
imp 20982 20995
all 20996
all 20997
= 403 318
imp 20999 89
all 21000
imp 21001 89
imp 21002 89
imp 315 21003
imp 21004 89
= 403 1043
imp 21006 89
all 21007
imp 21008 89
imp 21009 89
imp 1042 21010
imp 21011 89
imp 21012 104
imp 21005 21013
all 21014
all 21015
all 21016
spec 1056 327 3362
spec 21017 344 21018
spec 20998 316 21019
spec 20967 112 21020
spec 20937 1 21021
mp 20908 21022 3362
mp 20881 21023 3362
subst 20896 112 1 21024 3362
intro 21025
* 6 334
s 21027
= 169 21028
imp 21029 89
all 21030
imp 21031 89
* 1 21028
+ 21033 17
= 358 21034
imp 21035 89
all 21036
imp 21037 89
imp 21038 89
imp 21032 21039
imp 21040 89
subst 17727 316 5 20869 17787
subst 21041 5 316 21042 3362
mp 20881 21026 21043
subst 20868 316 5 20869 21044
mp 20274 3362 21045
intro 21046
mp 20786 20853 21047
intro 21048
dne 21049
intro 21050
intro 21051
gen 21052
gen 21053
mp 20597 20784 21054
intro 21055
intro 21056
mp 20611 3362 3362
intro 21058
intro 21059
mp 20613 3362 21060
intro 21061
dne 21062
mp 20611 21057 21063
intro 21064
mp 20607 3362 3362
intro 21066
intro 21067
mp 20613 3362 21068
intro 21069
dne 21070
mp 20607 21065 21071
intro 21072
mp 20614 21073 3362
mp 20783 3362 21074
intro 21075
gen 21076
mp 20616 20776 21077
intro 21078
dne 21079
mp 20600 3362 21080
intro 21081
gen 21082
mp 20592 20593 21083
intro 21084
dne 21085
mp 20590 3362 21086
intro 21087
gen 21088
mp 20519 20579 21089
intro 21090
dne 21091
intro 21092
= 25 168
imp 21094 89
all 21095
imp 21096 89
imp 186 108
imp 21097 21098
spec 124 193 20737
spec 21099 17 21100
spec 102 1 3362
mp 102 21101 21102
mp 869 21103 3362
mp 765 21093 21104
intro 21105
intro 21106
gen 21107
mp 20539 20578 21108
mp 20522 20526 21109
intro 21110
intro 21111
intro 21112
gen 21113
gen 21114
gen 21115
gen 21116
mp 1090 20509 21117
intro 21118
+ 901 5
= 21120 316
imp 21121 89
all 21122
imp 21123 89
imp 21124 89
imp 1042 21125
imp 21126 89
+ 901 17
= 21128 316
imp 21129 89
all 21130
imp 21131 89
imp 21132 89
imp 315 21133
imp 21134 89
* 9332 1
+ 21136 112
= 21137 478
imp 21138 89
all 21139
imp 21140 89
imp 21141 89
imp 9532 21142
imp 21143 89
+ 21136 5
= 21145 478
imp 21146 89
all 21147
imp 21148 89
imp 21149 89
imp 9592 21150
imp 21151 89
imp 21152 3270
imp 21144 21153
* 9431 1
+ 21155 17
= 21156 642
imp 21157 89
all 21158
imp 21159 89
imp 21160 89
imp 9435 21161
imp 21162 89
= 7 9431
imp 21164 89
all 21165
imp 21166 89
+ 21155 5
= 21168 642
imp 21169 89
all 21170
imp 21171 89
imp 21172 89
imp 21167 21173
imp 21174 89
imp 21175 104
imp 21163 21176
all 21177
= 1013 344
imp 21179 89
all 21180
imp 21181 89
imp 21182 89
imp 1012 21183
imp 21184 89
= 243 344
imp 21186 89
all 21187
imp 21188 89
imp 21189 89
imp 241 21190
imp 21191 89
imp 21192 104
imp 21185 21193
all 21194
all 21195
spec 1032 127 3362
spec 21196 256 21197
spec 21178 5 21198
spec 21154 1 21199
imp 9600 21152
* 944 1
+ 21202 5
= 21203 642
imp 21204 89
all 21205
imp 21206 89
imp 21207 89
imp 948 21208
imp 21209 89
imp 957 21210
all 21211
= 263 344
imp 21213 89
all 21214
imp 21215 89
imp 21216 89
imp 261 21217
imp 21218 89
imp 3391 21219
all 21220
all 21221
spec 1037 127 3362
spec 21222 112 21223
spec 21212 17 21224
spec 21201 5 21225
mp 325 21226 3362
mp 21135 21200 21227
spec 21201 1 21225
mp 1050 21229 3362
mp 21127 21228 21230
intro 21231
intro 21232
gen 21233
gen 21234
gen 21235
gen 21236
gen 21237
mp 1057 21119 21238
intro 21239
mp 261 3362 3362
intro 21241
intro 21242
mp 278 3362 21243
intro 21244
dne 21245
mp 261 3362 21246
mp 276 3362 3362
intro 21248
intro 21249
mp 278 3362 21250
intro 21251
dne 21252
spec 21130 1 3362
* 311 5
+ 21255 17
= 21256 1
subst 4025 127 272 3362 4644
= 21256 42
= 901 317
spec 66 257 3362
spec 21260 1 21261
refl 263
law 21263
subst 21259 262 271 21262 21264
subst 21257 272 127 21258 21265
mp 264 21254 21266
intro 21267
mp 21132 3362 21268
intro 21269
gen 21270
mp 275 21253 21271
intro 21272
dne 21273
mp 267 21247 21274
intro 21275
intro 21276
gen 21277
gen 21278
gen 21279
gen 21280
mp 1038 21240 21281
intro 21282
imp 999 89
all 21284
+ 994 17
= 995 21286
= 17904 20327
imp 21288 12856
spec 17912 17 17913
spec 21289 994 21290
+ 15111 127
= 21292 1
+ 13954 112
+ 15111 112
= 21294 21295
imp 765 3270
imp 121 21297
spec 214 5 3362
spec 21298 1 21299
= 477 326
imp 21301 89
all 21302
imp 21303 89
+ 1575 112
= 21305 478
+ 13954 127
= 21307 478
imp 21308 204
imp 21306 21309
imp 11013 21310
+ 480 127
= 21312 642
+ 15502 316
= 21314 642
imp 21315 204
imp 21313 21316
imp 11150 21317
all 21318
= 2424 345
imp 21320 89
all 21321
imp 21322 89
+ 644 316
= 21324 344
+ 15351 17
= 21326 344
imp 21327 204
imp 21325 21328
imp 21323 21329
all 21330
all 21331
+ 608 112
= 21333 327
* 345 1
+ 21335 17
= 21336 327
imp 21337 204
imp 21334 21338
imp 12012 21339
all 21340
all 21341
all 21342
= 995 334
= 998 334
imp 21345 204
imp 21344 21346
imp 993 21347
all 21348
all 21349
all 21350
all 21351
spec 1007 316 3362
spec 21352 127 21353
spec 21343 17 21354
spec 21332 112 21355
spec 21319 1 21356
spec 21311 5 21357
mp 21304 21358 3362
mp 999 21359 3362
mp 996 21360 3362
mp 108 21300 21361
= 21292 478
= 21294 478
imp 21364 765
imp 21363 21365
imp 11655 21366
+ 480 316
= 21368 642
+ 15502 127
= 21370 642
imp 21371 204
imp 21369 21372
imp 11785 21373
all 21374
+ 644 478
= 21376 344
imp 21377 21328
imp 11909 21378
all 21379
all 21380
spec 21343 112 21354
spec 21381 17 21382
spec 21375 5 21383
spec 21367 1 21384
mp 993 21385 3362
mp 996 21386 3362
mp 999 21387 3362
mp 204 21362 21388
subst 5103 5 1 21389 5179
subst 3888 1 5 21390 4022
refl 21286
law 21392
subst 21296 5 1 21391 21393
= 1 21305
refl 998
law 21396
subst 21395 998 316 3362 21397
subst 3881 998 21286 21394 21398
subst 21293 316 21286 21399 3362
mp 21287 21291 21400
mp 5864 3362 21401
intro 21402
gen 21403
mp 21285 3362 21404
intro 21405
dne 21406
mp 37 3362 21407
intro 21408
gen 21409
mp 1016 3362 21410
intro 21411
dne 21412
intro 21413
mp 1024 3362 3362
intro 21415
intro 21416
mp 1026 3362 21417
intro 21418
dne 21419
mp 1024 21414 21420
intro 21421
mp 241 3362 3362
intro 21423
intro 21424
mp 1026 3362 21425
intro 21426
dne 21427
mp 241 21422 21428
intro 21429
mp 1027 21430 3362
intro 21431
mp 1017 3362 3362
intro 21433
intro 21434
mp 1019 3362 21435
intro 21436
dne 21437
mp 1017 21432 21438
intro 21439
mp 1012 3362 3362
intro 21441
intro 21442
mp 1019 3362 21443
intro 21444
dne 21445
mp 1012 21440 21446
intro 21447
mp 1020 21448 3362
intro 21449
intro 21450
gen 21451
gen 21452
gen 21453
gen 21454
mp 1033 21283 21455
intro 21456
s 21292
+ 21458 1
= 21459 21292
imp 21460 89
all 21461
imp 21462 89
spec 181 995 3362
+ 21305 1
= 21465 21292
imp 21466 89
all 21467
imp 21468 89
= 21459 21305
imp 21470 89
all 21471
imp 21472 89
+ 7605 316
s 21474
+ 21475 1
+ 15110 127
= 21476 21477
imp 21478 89
all 21479
imp 21480 89
+ 21477 1
= 21482 5
imp 21483 89
all 21484
imp 21485 89
= 21476 5
imp 21487 89
all 21488
imp 21489 89
imp 21486 21490
imp 21481 21491
* 643 127
+ 21493 478
s 21494
+ 21495 1
= 21496 17
imp 21497 89
all 21498
imp 21499 89
= 21496 5
imp 21501 89
all 21502
imp 21503 89
imp 108 21504
imp 21500 21505
all 21506
s 995
spec 125 21508 3362
spec 21507 998 21509
spec 21492 995 21510
+ 15111 326
+ 21512 1
= 21513 21305
imp 21514 89
all 21515
imp 21516 89
= 21459 21512
imp 21518 89
all 21519
imp 21520 89
+ 7605 479
= 21476 21522
imp 21523 89
all 21524
imp 21525 89
+ 21522 1
= 21527 5
imp 21528 89
all 21529
imp 21530 89
imp 21531 21490
imp 21526 21532
+ 994 440
spec 21507 21534 21509
spec 21533 998 21535
+ 15111 440
+ 21537 1
= 21538 21512
imp 21539 89
all 21540
imp 21541 89
= 21459 21537
imp 21543 89
all 21544
imp 21545 89
+ 7605 326
= 21476 21547
imp 21548 89
all 21549
imp 21550 89
+ 21547 1
= 21552 5
imp 21553 89
all 21554
imp 21555 89
imp 21556 21490
imp 21551 21557
+ 994 237
spec 21507 21559 21509
spec 21558 21534 21560
= 21508 21559
= 21458 1
imp 21563 21490
spec 110 21508 3362
spec 21564 21559 21565
= 1 21537
addS 994 112
law 21568
refl 21559
law 21570
subst 21567 21559 21508 21569 21571
mp 21562 21566 21572
mp 21546 21561 21573
+ 15111 1
= 21575 15111
imp 21576 89
all 21577
imp 21578 89
+ 7605 1
= 21580 7605
imp 21581 89
all 21582
imp 21583 89
+ 7605 5
= 21552 21585
imp 21586 89
all 21587
imp 21588 89
imp 11494 21589
imp 21584 21590
+ 21493 1
= 21592 21493
imp 21593 89
all 21594
imp 21595 89
+ 21493 17
+ 21597 1
+ 21493 5
= 21598 21599
imp 21600 89
all 21601
imp 21602 89
imp 108 21603
imp 21596 21604
all 21605
+ 19765 1
= 21607 112
imp 21608 89
all 21609
imp 21610 89
+ 19765 17
+ 21612 1
= 21613 135
imp 21614 89
all 21615
imp 21616 89
imp 108 21617
imp 21611 21618
all 21619
all 21620
spec 144 994 3362
spec 21621 994 21622
spec 21606 237 21623
spec 21591 440 21624
spec 92 994 3362
mp 21579 21625 21626
mp 993 21627 3362
mp 21542 21574 21628
mp 21521 21536 21629
+ 1575 1
= 21631 21305
imp 21632 89
all 21633
imp 21634 89
= 21513 1575
imp 21636 89
all 21637
imp 21638 89
= 21527 15110
imp 21640 89
all 21641
imp 21642 89
+ 15110 1
= 21644 5
imp 21645 89
all 21646
imp 21647 89
imp 21648 21531
imp 21643 21649
+ 21493 643
+ 21651 1
= 21652 17
imp 21653 89
all 21654
imp 21655 89
= 21652 5
imp 21657 89
all 21658
imp 21659 89
imp 108 21660
imp 21656 21661
all 21662
spec 125 21534 3362
spec 21663 997 21664
spec 21650 998 21665
* 326 168
+ 21667 1
= 21668 1575
imp 21669 89
all 21670
imp 21671 89
= 21513 21667
imp 21673 89
all 21674
imp 21675 89
* 479 237
= 21527 21677
imp 21678 89
all 21679
imp 21680 89
+ 21677 1
= 21682 5
imp 21683 89
all 21684
imp 21685 89
imp 21686 21531
imp 21681 21687
* 440 6
spec 21663 21689 21664
spec 21688 997 21690
= 21534 21689
= 21512 1
imp 21693 21531
spec 110 21534 3362
spec 21694 21689 21695
= 1 21667
mulS 440 5
law 21698
refl 21689
law 21700
subst 21697 21689 21534 21699 21701
mp 21692 21696 21702
mp 21676 21691 21703
= 21682 480
imp 21705 89
all 21706
imp 21707 89
imp 8276 21708
imp 18544 21709
= 1302 643
imp 21711 89
all 21712
imp 21713 89
+ 13957 1
= 21715 644
imp 21716 89
all 21717
imp 21718 89
imp 108 21719
imp 21714 21720
all 21721
+ 10033 1
= 21723 148
imp 21724 89
all 21725
imp 21726 89
imp 108 21727
imp 11217 21728
all 21729
all 21730
spec 157 440 3362
spec 21731 440 21732
spec 21722 6 21733
spec 21710 1 21734
mp 18540 21735 18576
mp 186 21736 3362
mp 21672 21704 21737
mp 21639 21666 21738
= 998 998
spec 21633 17 3362
mp 21740 21741 21397
intro 21742
mp 21635 21739 21743
mp 21517 21630 21744
mp 21473 21511 21745
= 998 995
= 21305 1
imp 21748 21486
spec 110 998 3362
spec 21749 995 21750
= 1 21292
refl 995
law 21753
subst 21752 995 316 3362 21754
subst 21748 316 995 21755 3362
mp 21747 21751 21756
mp 21469 21746 21757
mp 21463 21464 21758
intro 21759
mp 186 21760 18690
intro 21761
dne 21762
intro 21763
intro 21764
intro 21765
gen 21766
gen 21767
gen 21768
gen 21769
gen 21770
gen 21771
mp 1008 21457 21772
intro 21773
imp 3888 89
spec 209 5 9727
imp 773 765
spec 206 5 3362
spec 21777 1 21778
mp 200 21779 3362
mp 204 21776 21780
imp 3270 121
spec 110 5 3362
spec 21782 1 21783
subst 3888 1 5 3362 4022
mp 104 21784 21785
mp 108 3362 21786
intro 21787
mp 21775 21781 21788
intro 21789
gen 21790
gen 21791
mp 989 21774 21792
intro 21793
+ 5 271
= 21795 127
spec 10279 271 3362
* 5 311
+ 17 21798
= 21799 1
= 25 42
spec 15 5 3362
spec 21801 271 21802
subst 21800 272 127 21258 21803
mp 21796 21797 21804
intro 21805
mp 10281 3362 21806
intro 21807
gen 21808
mp 275 21253 21809
intro 21810
dne 21811
intro 21812
gen 21813
gen 21814
gen 21815
gen 21816
mp 986 21794 21817
intro 21818
* 6 316
s 21820
* 21821 1
* 9332 17
s 21823
= 21822 21824
imp 21825 89
all 21826
imp 21827 89
imp 12347 21828
all 21829
imp 21830 89
all 21831
imp 204 814
imp 730 21833
all 21834
* 6 478
s 21836
* 21837 1
* 8159 17
s 21839
= 21838 21840
imp 21841 89
all 21842
imp 21843 89
imp 869 21844
all 21845
imp 21846 89
all 21847
imp 21848 89
imp 21835 21849
imp 806 21850
spec 886 17 3362
spec 21851 5 21852
mp 924 21853 3362
mp 931 21854 3362
= 5 9533
imp 21856 89
all 21857
imp 21858 89
imp 21859 89
imp 9532 21860
imp 21861 89
imp 1123 20274
imp 1108 21863
all 21864
all 21865
imp 21866 89
imp 21862 21867
imp 21868 89
imp 21869 89
all 21870
imp 21871 89
s 21255
* 310 316
+ 21874 17
* 21873 21875
+ 316 21876
= 21877 318
imp 21878 89
all 21879
imp 21880 89
imp 21881 89
imp 315 21882
imp 21883 89
* 9431 112
s 21885
* 9430 642
+ 21887 127
* 21886 21888
+ 642 21889
= 21890 950
imp 21891 89
all 21892
imp 21893 89
imp 21894 89
imp 948 21895
imp 21896 89
imp 957 21897
imp 942 21898
all 21899
all 21900
imp 21901 89
imp 21884 21902
imp 21903 89
s 262
* 256 127
+ 21906 5
* 21905 21907
+ 127 21908
spec 21870 21909 3362
= 25 310
imp 21911 89
all 21912
imp 21913 89
imp 121 19636
spec 175 5 3362
spec 21915 256 21916
= 128 310
imp 21918 89
all 21919
imp 21920 89
imp 20074 121
imp 10911 21922
= 128 17
imp 21924 89
all 21925
imp 21926 89
imp 108 1061
imp 21927 21928
all 21929
spec 125 5 3362
spec 21930 112 21931
spec 21923 256 21932
mp 10634 21933 3362
+ 5814 1
= 21935 310
imp 21936 89
all 21937
imp 21938 89
= 128 5814
imp 21940 89
all 21941
imp 21942 89
= 352 3025
imp 21944 89
all 21945
imp 21946 89
+ 3025 1
= 21948 5
imp 21949 89
all 21950
imp 21951 89
imp 21952 20074
imp 21947 21953
= 1309 17
imp 21955 89
all 21956
imp 21957 89
imp 108 20081
imp 21958 21959
all 21960
spec 125 112 3362
spec 21961 3010 21962
spec 21954 256 21963
= 112 3010
imp 3882 20074
spec 110 112 3362
spec 21966 3010 21967
= 1 5814
spec 56 112 3362
refl 3010
law 21971
subst 21969 3010 112 21970 21972
mp 21965 21968 21973
mp 21943 21964 21974
= 21948 994
imp 21976 89
all 21977
imp 21978 89
imp 20074 21979
imp 13819 21980
= 231 326
imp 21982 89
all 21983
imp 21984 89
+ 7085 1
= 21986 1575
imp 21987 89
all 21988
imp 21989 89
imp 108 21990
imp 21985 21991
all 21992
= 21986 148
imp 21994 89
all 21995
imp 21996 89
imp 108 21997
imp 924 21998
all 21999
all 22000
spec 157 51 3362
spec 22001 168 22002
spec 21993 112 22003
spec 21981 112 22004
mp 13815 22005 13828
spec 92 112 3362
mp 12180 22006 22007
mp 21939 21975 22008
mp 21921 21934 22009
mp 21914 21917 22010
mp 315 3362 22011
* 1 21907
+ 22013 127
* 22014 257
+ 22015 5
= 21909 22016
spec 21879 22014 3362
s 901
* 22019 21875
+ 316 22020
* 1 21875
+ 22022 316
* 22023 311
+ 22024 17
= 22021 22025
s 21136
* 9331 478
+ 22028 5
* 22027 22029
+ 478 22030
* 1 22029
+ 22032 478
* 22033 9332
+ 22034 5
= 22031 22035
all 22036
s 21155
* 9430 17
+ 22039 5
* 22038 22040
+ 17 22041
* 1 22040
+ 22043 17
* 22044 9431
+ 22045 5
= 22042 22046
all 22047
all 22048
spec 899 256 3362
spec 22049 127 22050
spec 22037 5 22051
spec 22026 1 22052
mp 22017 22018 22053
intro 22054
mp 21881 22012 22055
intro 22056
mp 21884 3362 22057
= 21202 21889
imp 22059 89
all 22060
imp 22061 89
* 8220 1
= 22063 5
imp 22064 89
all 22065
imp 22066 89
= 9879 8226
imp 22068 89
all 22069
imp 22070 89
imp 22071 89
imp 8224 22072
imp 22073 89
imp 22067 22074
imp 8233 22075
+ 22028 112
* 21824 22077
* 8629 1
= 22079 5
imp 22080 89
all 22081
imp 22082 89
+ 327 5
= 22084 8635
imp 22085 89
all 22086
imp 22087 89
imp 22088 89
imp 8633 22089
imp 22090 89
imp 22083 22091
imp 8642 22092
all 22093
= 169 20401
imp 22095 89
all 22096
imp 22097 89
+ 20406 17
= 334 22099
imp 22100 89
all 22101
imp 22102 89
imp 22103 89
imp 22098 22104
imp 22105 89
* 20401 1
= 22107 5
imp 22108 89
all 22109
imp 22110 89
+ 334 5
= 22112 22099
imp 22113 89
all 22114
imp 22115 89
imp 22116 89
imp 22098 22117
imp 22118 89
imp 22111 22119
imp 22106 22120
all 22121
all 22122
= 358 318
imp 22124 89
all 22125
imp 22126 89
imp 22127 89
imp 315 22128
imp 22129 89
+ 358 5
= 22131 318
imp 22132 89
all 22133
imp 22134 89
imp 22135 89
imp 315 22136
imp 22137 89
imp 905 22138
imp 22130 22139
all 22140
all 22141
all 22142
spec 919 478 3362
spec 22143 316 22144
spec 22123 5 22145
spec 22094 1 22146
spec 22076 22078 22147
mp 957 22148 3362
= 21202 21886
imp 22150 89
all 22151
imp 22152 89
* 479 642
s 22154
* 22155 127
s 22156
= 22063 22157
imp 22158 89
all 22159
imp 22160 89
* 22157 5
= 22063 22162
imp 22163 89
all 22164
imp 22165 89
imp 22161 22166
= 22079 17
imp 22168 89
all 22169
imp 22170 89
= 22079 69
imp 22172 89
all 22173
imp 22174 89
imp 22171 22175
all 22176
spec 750 21821 3362
spec 22177 21824 22178
spec 22167 22077 22179
* 6 642
s 22181
* 22182 1
= 22183 22157
imp 22184 89
all 22185
imp 22186 89
imp 2288 22187
spec 22188 5 3362
mp 942 22189 3362
mp 22153 22180 22190
mp 22062 22149 22191
intro 22192
intro 22193
gen 22194
gen 22195
mp 21901 22058 22196
intro 22197
mp 21904 21910 22198
intro 22199
mp 21872 3362 22200
intro 22201
gen 22202
mp 21832 21855 22203
intro 22204
dne 22205
intro 22206
intro 22207
intro 22208
gen 22209
gen 22210
gen 22211
gen 22212
mp 981 21819 22213
intro 22214
mp 315 3362 3362
intro 22216
intro 22217
mp 324 3362 22218
intro 22219
dne 22220
mp 315 3362 22221
mp 322 3362 3362
intro 22223
intro 22224
mp 324 3362 22225
intro 22226
dne 22227
+ 478 17
= 22229 9533
imp 22230 89
all 22231
imp 22232 89
= 21136 17
imp 22234 89
all 22235
+ 9436 127
= 1666 22237
imp 22238 89
all 22239
imp 22240 89
* 8 9332
+ 22242 112
= 22229 22243
spec 22239 8 3362
* 18 9431
+ 22246 127
= 20327 22247
* 5 9332
+ 22249 112
subst 4649 478 22250 3362 4906
* 17 9431
+ 22252 127
+ 22253 1
= 22254 22247
* 9431 5
= 1 22256
refl 21136
law 22258
subst 22257 21136 17 3362 22259
subst 4024 17 21136 22260 4647
+ 22253 22256
= 22262 1
* 1 15771
+ 12988 112
+ 15772 22265
+ 5 22266
+ 16300 22267
+ 22264 22268
+ 1 22269
= 1 22247
= 22247 1
+ 15772 12988
+ 5 22273
+ 16300 22274
+ 22264 22275
+ 1 22276
+ 22277 112
+ 15792 12990
+ 17 22279
+ 13659 22280
+ 17008 22281
+ 5 22282
+ 22283 127
= 22284 1
+ 22276 112
+ 1 22286
+ 22282 127
+ 5 22288
= 22289 8
= 22288 1
+ 22275 112
+ 22264 22292
+ 22281 127
+ 17008 22294
+ 17008 1
= 22295 22296
= 22294 1
+ 22274 112
+ 16300 22299
+ 22280 127
+ 13659 22301
+ 13659 1
= 22302 22303
= 22301 1
+ 22273 112
+ 5 22306
+ 22279 127
+ 17 22308
= 22309 25
+ 22279 1
+ 12990 1
+ 15792 22312
= 22311 22313
+ 15929 5
+ 22315 1
+ 15929 8
= 22316 22317
all 22318
spec 23 15772 3362
spec 22319 12988 22320
spec 22314 112 22321
refl 22307
law 22323
subst 22310 22306 22266 22322 22324
+ 22280 1
+ 17 22311
= 22326 22327
+ 112 8
= 159 22329
all 22330
spec 23 5 3362
spec 22331 22273 22332
spec 22328 112 22333
subst 22305 22307 22267 22325 22334
refl 22300
law 22336
subst 22304 22299 22267 22335 22337
+ 22281 1
+ 13659 22326
= 22339 22340
+ 13661 5
+ 22342 1
+ 13661 8
= 22343 22344
all 22345
spec 23 16300 3362
spec 22346 22274 22347
spec 22341 112 22348
subst 22298 22300 22268 22338 22349
refl 22293
law 22351
subst 22297 22292 22268 22350 22352
+ 22282 1
+ 17008 22339
= 22354 22355
+ 17015 5
+ 22357 1
+ 17015 8
= 22358 22359
all 22360
spec 23 22264 3362
spec 22361 22275 22362
spec 22356 112 22363
subst 22291 22293 22269 22353 22364
refl 22287
law 22366
subst 22290 22286 22269 22365 22367
+ 22283 1
+ 5 22354
= 22369 22370
spec 23 1 3362
spec 22 22276 22372
spec 22371 112 22373
subst 22285 22287 22270 22368 22374
= 22247 17904
= 22246 1
+ 15771 316
+ 51 22378
* 13 22379
+ 5 17
+ 15763 478
+ 51 22382
* 22381 22383
= 22384 1
+ 22264 16300
+ 1 22386
+ 22387 22274
+ 17008 13659
+ 5 22389
+ 22390 22280
= 22391 1
+ 22386 22274
+ 1 22393
+ 22389 22280
+ 5 22395
= 22396 8
+ 22389 1
+ 17008 22303
= 22398 22399
spec 22361 16300 22362
spec 22400 22274 22401
refl 22394
law 22403
subst 22397 22393 22276 22402 22404
+ 22390 1
+ 5 22398
= 22406 22407
spec 22 22386 22372
spec 22408 22274 22409
subst 22392 22394 22277 22405 22410
* 1 22379
* 5 22379
+ 22412 22413
* 5 22383
* 17 22383
+ 22415 22416
= 22417 1
+ 22387 22413
+ 22390 22416
= 22420 22406
= 22416 1
* 5 22378
+ 12810 22423
* 17 51
* 17 22382
+ 22425 22426
= 22427 1
+ 5 22423
+ 17 22426
= 22430 25
+ 15763 1
* 17 22432
+ 15792 70
= 22433 22434
spec 16956 15771 16957
spec 22435 316 22436
refl 22429
law 22438
subst 22431 22423 22273 22437 22439
+ 1 22426
= 22427 22441
spec 53 5 3362
refl 22424
law 22444
subst 22442 12810 5 22443 22445
subst 22428 22429 22274 22440 22446
* 17 231
+ 22425 70
= 22448 22449
spec 16956 51 16957
spec 22450 22378 22451
subst 22422 22424 22274 22447 22452
refl 22419
law 22454
subst 22421 22413 22274 22453 22455
+ 1 22416
= 22417 22457
= 22415 1
* 1 22378
+ 52 22460
* 5 22382
+ 12810 22462
= 22463 1
+ 1 22460
+ 5 22462
= 22466 8
* 5 22432
+ 17008 59
= 22468 22469
spec 74 1 3362
spec 73 15771 22471
spec 22470 316 22472
refl 22465
law 22474
subst 22467 22460 22386 22473 22475
+ 1 22462
= 22463 22477
refl 22461
law 22479
subst 22478 52 1 12813 22480
subst 22464 22465 22387 22476 22481
* 5 231
+ 12810 59
= 22483 22484
spec 73 51 22471
spec 22485 22378 22486
subst 22459 22461 22387 22482 22487
refl 22414
law 22489
subst 22458 22412 22387 22488 22490
subst 22418 22419 22388 22456 22491
* 22381 1
+ 59 70
= 22493 22494
spec 80 1 3362
spec 79 5 22496
spec 22495 22379 22497
subst 22385 22414 22388 22492 22498
subst 22385 22388 22277 22411 22499
* 13 9332
* 22381 9431
= 22502 22493
= 9431 1
+ 22378 51
+ 22382 51
= 22506 1
+ 15771 14911
+ 15763 231
+ 51 22432
= 22509 22510
+ 15794 8
+ 15794 1
+ 5 22513
= 22512 22514
all 22515
spec 34 15771 3362
spec 22516 51 22517
spec 22511 316 22518
+ 15771 14940
+ 15763 14806
= 22521 22432
refl 22520
law 22523
subst 22522 14940 14911 14943 22524
+ 22382 1
+ 15763 1309
= 22526 22527
+ 15794 5
+ 22529 1
= 22530 22512
all 22531
spec 23 15771 3362
spec 22532 316 22533
spec 22528 51 22534
subst 22507 22520 22508 22525 22535
subst 22507 22508 22379 22519 22536
s 22378
= 1 22506
+ 22378 0
s 22540
+ 22382 0
s 22542
= 22543 193
add0 22378
law 22545
refl 22541
law 22547
subst 22544 22540 22378 22546 22548
addS 22378 0
law 22550
subst 22507 22541 22538 22549 22551
refl 22505
law 22553
subst 22539 22505 22538 22552 22554
= 9431 193
= 9430 1
+ 51 127
* 22558 316
* 14911 478
= 22560 1
+ 316 15771
spec 14941 15771 14942
+ 3025 15771
+ 3331 15763
+ 1 15763
= 22565 22566
spec 56 316 3362
refl 22564
law 22569
subst 22567 3025 316 22568 22570
= 16963 16965
spec 15197 127 15198
spec 22572 316 22573
subst 22561 22564 22562 22571 22574
subst 22561 22562 22378 22563 22575
= 9430 12981
= 326 1
+ 127 51
spec 17417 51 17418
= 1 14940
= 14940 1
s 12637
= 14947 193
add0 127
law 22585
refl 22583
law 22587
subst 22584 12637 127 22586 22588
addS 127 0
law 22590
subst 22582 22583 440 22589 22591
refl 22579
law 22593
subst 22581 22579 440 22592 22594
subst 22578 22579 22558 22580 22595
refl 9331
law 22597
subst 22577 440 22558 22596 22598
subst 22557 22559 22378 22576 22599
refl 9332
law 22601
subst 22556 9331 22378 22600 22602
subst 22504 22538 22505 22555 22603
subst 22504 22505 22379 22537 22604
refl 22501
law 22606
subst 22503 9332 22379 22605 22607
= 22246 9436
spec 21801 1 21802
refl 22242
law 22611
subst 22609 8 13 22610 22612
subst 22377 22501 22380 22608 22613
subst 22377 22380 22277 22500 22614
refl 22243
law 22616
subst 22376 22242 22277 22615 22617
subst 22272 22278 22270 22375 22618
subst 22271 22243 22270 22619 22617
+ 22267 22387
+ 12990 127
+ 15792 22622
+ 17 22623
+ 22624 22390
= 22625 1
+ 16300 22266
+ 22264 22627
+ 1 22628
+ 5 22629
+ 13659 22623
+ 17008 22631
+ 5 22632
+ 17 22633
= 22634 1
+ 5 22628
+ 1 22636
+ 17 22632
+ 5 22638
= 22639 8
= 22638 1
+ 5 22627
+ 22264 22642
+ 17 22631
+ 17008 22644
= 22645 22296
+ 17 22303
+ 13659 25
= 22647 22648
+ 5 113
= 22329 22650
all 22651
spec 34 5 3362
spec 22652 16300 22653
spec 22649 22266 22654
refl 22643
law 22656
subst 22646 22642 22268 22655 22657
+ 17 22296
+ 17008 25
= 22659 22660
spec 22652 22264 22653
spec 22661 22627 22662
subst 22641 22643 22269 22658 22663
refl 22637
law 22665
subst 22640 22636 22269 22664 22666
spec 22652 1 22653
spec 32 22628 22668
subst 22635 22637 22270 22667 22669
+ 22266 22387
+ 5 22671
+ 22623 22390
+ 17 22673
= 22674 25
= 22673 1
+ 16300 22265
+ 22264 22677
+ 1 22678
+ 15772 22679
+ 13659 22622
+ 17008 22681
+ 5 22682
+ 15792 22683
= 22684 1
+ 15772 22678
+ 1 22686
+ 15792 22682
+ 5 22688
= 22689 8
= 22688 1
+ 15772 22677
+ 22264 22692
+ 15792 22681
+ 17008 22694
= 22695 22296
+ 15792 22303
+ 15792 1
+ 13659 22698
= 22697 22699
+ 15929 1
+ 5 22701
= 22317 22702
all 22703
spec 34 15772 3362
spec 22704 16300 22705
spec 22700 22265 22706
refl 22693
law 22708
subst 22696 22692 22627 22707 22709
+ 15792 22296
+ 17008 22698
= 22711 22712
spec 22704 22264 22705
spec 22713 22677 22714
subst 22691 22693 22628 22710 22715
refl 22687
law 22717
subst 22690 22686 22628 22716 22718
+ 15792 8
+ 5 22698
= 22720 22721
spec 22704 1 22705
spec 22722 22678 22723
subst 22685 22687 22629 22719 22724
+ 22265 22387
+ 15772 22726
+ 22622 22390
+ 15792 22728
= 22729 22698
= 22728 1
+ 16300 112
+ 22264 22732
+ 1 22733
+ 12988 22734
+ 13659 127
+ 17008 22736
+ 5 22737
+ 12990 22738
= 22739 1
+ 12988 22733
+ 1 22741
+ 12990 22737
+ 5 22743
= 22744 8
= 22743 1
+ 12988 22732
+ 22264 22747
+ 12990 22736
+ 17008 22749
= 22750 22296
+ 12990 22303
+ 13659 22312
= 22752 22753
+ 15226 8
+ 5 15242
= 22755 22756
all 22757
spec 34 12988 3362
spec 22758 16300 22759
spec 22754 112 22760
refl 22748
law 22762
subst 22751 22747 22677 22761 22763
+ 12990 22296
+ 17008 22312
= 22765 22766
spec 22758 22264 22759
spec 22767 22732 22768
subst 22746 22748 22678 22764 22769
refl 22742
law 22771
subst 22745 22741 22678 22770 22772
+ 12990 8
+ 5 22312
= 22774 22775
spec 22758 1 22759
spec 22776 22733 22777
subst 22740 22742 22679 22773 22778
+ 112 22387
+ 12988 22780
+ 127 22390
+ 12990 22782
= 22783 22312
= 22782 1
+ 112 22386
+ 1 22786
+ 127 22389
+ 5 22788
= 22789 8
= 22788 1
+ 112 16300
+ 22264 22792
+ 127 13659
+ 17008 22794
= 22795 22296
= 128 17904
spec 15 112 3362
spec 22797 16300 22798
refl 22793
law 22800
subst 22796 22792 22732 22799 22801
+ 127 22296
+ 17008 128
= 22803 22804
+ 316 8
+ 5 352
= 22806 22807
all 22808
spec 34 112 3362
spec 22809 22264 22810
spec 22805 16300 22811
subst 22791 22793 22733 22802 22812
refl 22787
law 22814
subst 22790 22786 22733 22813 22815
+ 5 128
= 15270 22817
spec 22809 1 22810
spec 22818 22386 22819
subst 22785 22787 22734 22816 22820
refl 22781
law 22822
subst 22784 22780 22734 22821 22823
+ 22622 1
+ 12990 128
= 22825 22826
+ 15226 5
+ 22828 1
= 22829 22755
all 22830
spec 23 12988 3362
spec 22831 112 22832
spec 22827 22387 22833
subst 22731 22781 22735 22824 22834
subst 22731 22735 22679 22779 22835
refl 22727
law 22837
subst 22730 22726 22679 22836 22838
+ 22623 1
+ 15792 22825
= 22840 22841
spec 22319 22265 22320
spec 22842 22387 22843
subst 22676 22727 22680 22839 22844
subst 22676 22680 22629 22725 22845
refl 22672
law 22847
subst 22675 22671 22629 22846 22848
+ 22624 1
+ 17 22840
= 22850 22851
spec 22331 22266 22332
spec 22852 22387 22853
subst 22626 22672 22630 22849 22854
subst 22626 22630 22270 22670 22855
+ 22267 21136
+ 22624 22256
= 22858 22850
= 22256 1
* 22379 1
* 22383 5
= 22862 1
* 22378 1
+ 55 22864
* 22382 5
+ 291 22866
= 22867 1
+ 1 22864
+ 5 22866
= 22870 8
= 22866 1
* 15771 1
+ 22873 16308
* 15763 5
+ 22875 13667
= 22876 1
+ 22264 16308
+ 17008 13667
= 22879 22296
refl 22878
law 22881
subst 22880 16308 16300 16313 22882
= 22876 16972
= 22875 1
* 127 16300
* 316 13659
= 22887 1
* 16349 316
* 12988 1
* 5 16308
= 22890 22891
spec 85 127 16305
spec 22892 316 22893
* 16271 316
* 13001 478
= 22896 12981
= 16308 16300
spec 66 127 3362
spec 22898 1 22899
refl 22895
law 22901
subst 22897 16271 16349 22900 22902
= 1 22896
spec 16687 1 16688
spec 16255 316 22905
subst 22904 22895 22886 22906 22902
subst 22888 22895 22889 22903 22907
subst 22888 22889 22264 22894 22908
* 127 16308
* 316 13667
= 22911 16308
refl 22910
law 22913
subst 22912 16308 16300 16313 22914
spec 17182 1 17183
subst 22885 22910 22886 22915 22916
subst 22885 22886 22264 22909 22917
refl 22874
law 22919
subst 22884 22873 22264 22918 22920
subst 22877 22878 22386 22883 22921
* 22382 1
+ 17180 12955
= 22923 22924
* 22529 1
+ 17206 59
= 22926 22927
all 22928
spec 80 15771 3362
spec 22929 316 22930
spec 22925 1 22931
subst 22872 22874 22386 22922 22932
refl 22869
law 22934
subst 22871 22864 22386 22933 22935
+ 1 22866
= 22867 22937
refl 22865
law 22939
subst 22938 55 1 16974 22940
subst 22868 22869 22387 22936 22941
* 22383 1
+ 55 22923
= 22943 22944
spec 15197 22378 15198
spec 22945 1 22946
subst 22863 22865 22387 22942 22947
= 22256 64
subst 22949 9332 22379 22605 22259
subst 22860 22861 22387 22948 22950
refl 22857
law 22952
subst 22859 21136 22387 22951 22953
+ 1 22256
= 22262 22955
= 22253 1
= 22253 17904
= 22252 1
= 22252 70
refl 22249
law 22961
subst 22960 9332 22379 22605 22962
subst 22959 22413 22274 22453 22963
refl 22250
law 22965
subst 22958 22249 22274 22964 22966
subst 22957 22299 22267 22335 22967
+ 22250 21136
refl 22969
law 22970
subst 22956 22250 22267 22968 22971
subst 22263 22857 22621 22954 22972
subst 22263 22621 22270 22856 22973
subst 22263 22270 22243 22620 22974
subst 22255 21136 17 22261 22975
subst 22248 22250 478 22251 22976
mp 22244 22245 22977
intro 22978
mp 22241 3362 22979
intro 22980
gen 22981
mp 22236 3362 22982
intro 22983
dne 22984
mp 22233 3362 22985
intro 22986
gen 22987
mp 321 22228 22988
intro 22989
dne 22990
mp 910 22222 22991
intro 22992
intro 22993
intro 22994
gen 22995
gen 22996
gen 22997
gen 22998
gen 22999
mp 920 22215 23000
intro 23001
+ 17611 17
* 1091 23003
+ 112 23004
= 23005 1
* 1 12973
* 112 112
* 17 23008
* 1 23009
+ 17 12973
+ 5 23011
+ 23010 23012
+ 23007 23013
+ 15759 23014
+ 64 23015
* 5 23003
+ 23017 112
* 23018 440
+ 23019 17
= 1 23020
= 23020 1
+ 23010 23011
+ 23007 23023
+ 15759 23024
+ 64 23025
+ 23026 5
* 112 127
* 5 23028
* 127 127
* 112 23030
* 5 23031
+ 112 23028
+ 23032 23033
+ 23029 23034
+ 15805 23035
+ 12971 23036
+ 23037 17
= 23038 1
+ 23025 5
+ 64 23040
+ 23036 17
+ 12971 23042
= 23043 16524
= 23042 1
+ 23024 5
+ 15759 23046
+ 23035 17
+ 15805 23048
= 23049 15834
= 23048 1
+ 23023 5
+ 23007 23052
+ 23034 17
+ 23029 23054
+ 23029 1
= 23055 23056
= 23054 1
+ 23011 5
+ 23010 23059
+ 23033 17
+ 23032 23061
+ 23032 1
= 23062 23063
= 23061 1
+ 5 12973
+ 17 23066
+ 112 25
+ 17 113
= 23068 23069
all 22818
spec 34 17 3362
spec 23071 5 23072
spec 23070 12973 23073
+ 17 16502
+ 23028 17
+ 112 23076
= 23077 113
+ 23028 1
+ 1 23028
= 23079 23080
spec 15 12973 3362
spec 23081 5 23082
refl 23075
law 23084
subst 23078 16502 23066 23083 23085
+ 23033 1
+ 112 23079
= 23087 23088
spec 15272 12973 15273
spec 23089 5 23090
subst 23065 23075 23067 23086 23091
subst 23065 23067 23012 23074 23092
refl 23060
law 23094
subst 23064 23059 23012 23093 23095
+ 23034 1
+ 23032 23087
= 23097 23098
* 316 316
* 127 23100
* 17 23101
+ 23102 5
+ 23103 1
+ 23102 8
= 23104 23105
all 23106
spec 23 23010 3362
spec 23107 23011 23108
spec 23099 5 23109
subst 23058 23060 23013 23096 23110
refl 23053
law 23112
subst 23057 23052 23013 23111 23113
+ 23035 1
+ 23029 23097
= 23115 23116
* 17 15771
+ 23118 5
+ 23119 1
+ 23118 8
= 23120 23121
all 23122
spec 23 23007 3362
spec 23123 23023 23124
spec 23117 5 23125
subst 23051 23053 23014 23114 23126
refl 23047
law 23128
subst 23050 23046 23014 23127 23129
+ 23036 1
+ 15805 23115
= 23131 23132
spec 16210 23024 16211
spec 23133 5 23134
subst 23045 23047 23015 23130 23135
refl 23041
law 23137
subst 23044 23040 23015 23136 23138
+ 23037 1
+ 12971 23131
= 23140 23141
spec 17437 23025 17438
spec 23142 5 23143
subst 23039 23041 23016 23139 23144
= 23020 42
= 23019 1
+ 23007 17
+ 64 23148
+ 51 112
* 23149 23150
+ 23029 112
+ 12971 23152
* 23153 22558
= 23154 1
+ 64 15759
+ 23156 23024
+ 12971 15805
+ 23158 1
+ 12971 15834
= 23159 23160
spec 17437 15759 17438
spec 23161 23024 23162
* 64 23150
* 23148 23150
+ 23164 23165
* 12971 22558
* 23152 22558
+ 23167 23168
= 23169 1
+ 23156 23165
+ 23158 23168
= 23172 23159
= 23168 1
+ 23007 23010
+ 23175 23011
+ 23029 23032
+ 23177 1
+ 23029 23063
= 23178 23179
spec 23123 23010 23124
spec 23180 23011 23181
* 23007 23150
* 17 23150
+ 23183 23184
* 23029 22558
* 112 22558
+ 23186 23187
= 23188 1
+ 23175 23184
+ 23177 23187
= 23191 23178
= 23187 1
+ 22425 12973
* 112 51
+ 23195 23028
= 23196 23080
refl 23194
law 23198
subst 23197 22425 17 7026 23199
* 112 231
+ 23195 739
= 23201 23202
* 127 8
* 127 5
+ 23205 16271
= 23204 23206
all 23207
spec 74 17 3362
spec 23208 51 23209
spec 23203 112 23210
subst 23193 23194 23011 23200 23211
refl 23190
law 23213
subst 23192 23184 23011 23212 23214
+ 1 23187
= 23188 23216
= 23186 1
* 23007 51
* 23007 112
+ 23219 23220
* 23029 51
* 23029 127
+ 23222 23223
= 23224 1
+ 23007 23220
+ 23029 23223
= 23227 23056
= 23223 1
* 12973 112
* 1 23230
* 23028 127
* 5 23232
= 23233 59
* 23028 1
* 112 16271
= 23235 23236
* 23205 1
* 127 59
= 23238 23239
all 23240
spec 86 17 3362
spec 23241 112 23242
spec 23237 112 23243
refl 23231
law 23245
subst 23234 23230 23009 23244 23246
* 23029 1
* 5 23235
= 23248 23249
spec 85 12973 16305
spec 23250 112 23251
subst 23229 23231 23010 23247 23252
refl 23226
law 23254
subst 23228 23220 23010 23253 23255
+ 1 23223
= 23224 23257
spec 53 23007 3362
refl 23221
law 23260
subst 23258 23219 23007 23259 23261
subst 23225 23226 23175 23256 23262
* 23029 231
+ 23222 23248
= 23264 23265
* 23118 8
* 23118 5
* 23118 1
+ 23268 23269
= 23267 23270
all 23271
spec 74 23007 3362
spec 23272 51 23273
spec 23266 112 23274
subst 23218 23221 23175 23263 23275
refl 23185
law 23277
subst 23217 23183 23175 23276 23278
subst 23189 23190 23176 23215 23279
* 23152 1
+ 23248 739
= 23281 23282
* 23119 1
+ 23269 59
= 23284 23285
all 23286
spec 80 23007 3362
spec 23287 17 23288
spec 23283 23150 23289
subst 23174 23185 23176 23280 23290
subst 23174 23176 23024 23182 23291
refl 23171
law 23293
subst 23173 23165 23024 23292 23294
+ 1 23168
= 23169 23296
= 23167 1
* 64 51
+ 23299 16449
* 12971 51
+ 23301 16452
= 23302 1
+ 64 16449
+ 12971 16452
= 23305 16524
refl 23304
law 23307
subst 23306 16449 15759 16494 23308
+ 1 16452
= 23302 23310
spec 53 64 3362
refl 23300
law 23313
subst 23311 23299 64 23312 23314
subst 23303 23304 23156 23309 23315
* 12971 231
+ 23301 16490
= 23317 23318
spec 17397 51 17398
spec 23319 112 23320
subst 23298 23300 23156 23316 23321
refl 23166
law 23323
subst 23297 23164 23156 23322 23324
subst 23170 23171 23157 23295 23325
* 23153 1
+ 16490 23281
= 23327 23328
spec 16506 23148 16507
spec 23329 23150 23330
subst 23155 23166 23157 23326 23331
subst 23155 23157 23026 23163 23332
* 23149 237
* 23153 440
= 23335 23327
= 440 1
+ 112 51
spec 22797 51 22798
= 1 22579
= 22579 1
s 12580
= 22583 193
add0 112
law 23344
refl 23342
law 23346
subst 23343 12580 112 23345 23347
addS 112 0
law 23349
subst 23341 23342 237 23348 23350
refl 23338
law 23352
subst 23340 23338 237 23351 23353
subst 23337 23338 23150 23339 23354
refl 23334
law 23356
subst 23336 237 23150 23355 23357
* 1 440
= 23019 23359
= 23018 1
+ 64 23007
+ 23362 17
+ 12971 23029
+ 23364 1
+ 12971 23056
= 23365 23366
spec 17437 23007 17438
spec 23367 17 23368
= 23018 20327
= 23017 1
* 1 23066
* 5 25
+ 12971 59
= 23373 23374
spec 73 5 22471
spec 23375 12973 23376
= 23017 59
= 23003 1
= 23003 42
= 16271 16349
spec 66 112 3362
spec 23381 17 23382
refl 889
law 23384
subst 23380 795 12973 23383 23385
subst 23379 16502 23066 23083 23386
refl 892
law 23388
subst 23378 889 23066 23387 23389
subst 23371 23372 23362 23377 23390
refl 893
law 23392
subst 23370 892 23362 23391 23393
subst 23361 23363 23149 23369 23394
refl 894
law 23396
subst 23360 893 23149 23395 23397
subst 23147 23334 23151 23358 23398
subst 23147 23151 23026 23333 23399
refl 895
law 23401
subst 23146 894 23026 23400 23402
subst 23022 23027 23016 23145 23403
subst 23021 895 23016 23404 23402
+ 23010 23066
+ 23007 23406
+ 15759 23407
+ 64 23408
+ 17 23409
+ 17 23028
+ 23032 23411
+ 23029 23412
+ 15805 23413
+ 12971 23414
+ 112 23415
= 23416 1
+ 17 23408
+ 64 23418
+ 112 23414
+ 12971 23420
= 23421 16524
= 23420 1
+ 17 23407
+ 15759 23424
+ 112 23413
+ 15805 23426
= 23427 15834
= 23426 1
+ 17 23406
+ 23007 23430
+ 112 23412
+ 23029 23432
= 23433 23056
= 23432 1
+ 23010 23067
+ 112 23411
+ 23032 23437
= 23438 23063
refl 23436
law 23440
subst 23439 23067 23012 23074 23441
+ 112 23063
+ 23032 113
= 23443 23444
spec 23071 23010 23072
spec 23445 23066 23446
subst 23435 23436 23013 23442 23447
refl 23431
law 23449
subst 23434 23430 23013 23448 23450
+ 112 23056
+ 23029 113
= 23452 23453
spec 23071 23007 23072
spec 23454 23406 23455
subst 23429 23431 23014 23451 23456
refl 23425
law 23458
subst 23428 23424 23014 23457 23459
+ 112 15834
+ 15805 113
= 23461 23462
spec 23071 15759 23072
spec 23463 23407 23464
subst 23423 23425 23015 23460 23465
refl 23419
law 23467
subst 23422 23418 23015 23466 23468
+ 112 16524
+ 12971 113
= 23470 23471
spec 23071 64 23072
spec 23472 23408 23473
subst 23417 23419 23016 23469 23474
= 23005 113
= 23004 1
+ 1 13005
+ 51 23478
* 23479 23066
+ 5 15769
+ 51 23481
* 23482 23411
= 23483 1
+ 15759 23175
+ 64 23485
+ 23066 23486
+ 15805 23177
+ 12971 23488
+ 23411 23489
= 23490 1
+ 23010 12973
+ 23007 23492
+ 15759 23493
+ 64 23494
+ 5 23495
+ 23032 23028
+ 23029 23497
+ 15805 23498
+ 12971 23499
+ 17 23500
= 23501 1
+ 5 23494
+ 64 23503
+ 17 23499
+ 12971 23505
= 23506 16524
= 23505 1
+ 5 23493
+ 15759 23509
+ 17 23498
+ 15805 23511
= 23512 15834
= 23511 1
+ 5 23492
+ 23007 23515
+ 17 23497
+ 23029 23517
= 23518 23056
+ 17 23063
+ 23032 25
= 23520 23521
spec 22652 23010 22653
spec 23522 12973 23523
refl 23516
law 23525
subst 23519 23515 23406 23524 23526
+ 17 23056
+ 23029 25
= 23528 23529
spec 22652 23007 22653
spec 23530 23492 23531
subst 23514 23516 23407 23527 23532
refl 23510
law 23534
subst 23513 23509 23407 23533 23535
+ 17 15834
+ 15805 25
= 23537 23538
spec 22652 15759 22653
spec 23539 23493 23540
subst 23508 23510 23408 23536 23541
refl 23504
law 23543
subst 23507 23503 23408 23542 23544
+ 17 16524
+ 12971 25
= 23546 23547
spec 22652 64 22653
spec 23548 23494 23549
subst 23502 23504 23409 23545 23550
+ 12973 23486
+ 5 23552
+ 23028 23489
+ 17 23554
= 23555 25
= 23554 1
+ 12973 23485
+ 64 23558
+ 23028 23488
+ 12971 23560
= 23561 16524
= 23560 1
+ 12973 23175
+ 15759 23564
+ 23028 23177
+ 15805 23566
= 23567 15834
= 23566 1
+ 12973 23010
+ 23007 23570
+ 23028 23032
+ 23029 23572
= 23573 23056
spec 23081 23010 23082
refl 23571
law 23576
subst 23574 23570 23492 23575 23577
+ 23028 23056
+ 23029 23079
= 23579 23580
+ 15771 8
+ 15771 1
+ 5 23583
= 23582 23584
all 23585
spec 34 12973 3362
spec 23586 23007 23587
spec 23581 23010 23588
subst 23569 23571 23493 23578 23589
refl 23565
law 23591
subst 23568 23564 23493 23590 23592
+ 23028 15834
+ 15805 23079
= 23594 23595
spec 23586 15759 23587
spec 23596 23175 23597
subst 23563 23565 23494 23593 23598
refl 23559
law 23600
subst 23562 23558 23494 23599 23601
+ 23028 16524
+ 12971 23079
= 23603 23604
spec 23586 64 23587
spec 23605 23485 23606
subst 23557 23559 23495 23602 23607
refl 23553
law 23609
subst 23556 23552 23495 23608 23610
+ 23411 1
+ 17 23079
= 23612 23613
spec 22331 12973 22332
spec 23614 23486 23615
subst 23491 23553 23496 23611 23616
subst 23491 23496 23409 23551 23617
* 51 23066
* 23478 23066
+ 23619 23620
* 51 23411
* 23481 23411
+ 23622 23623
= 23624 1
+ 23066 23620
+ 23411 23623
= 23627 23612
= 23623 1
+ 15759 23010
+ 23362 23630
+ 15805 23032
+ 23364 23632
= 23633 1
+ 23007 23630
+ 64 23635
+ 23029 23632
+ 12971 23637
= 23638 16524
+ 23029 15834
+ 15805 23056
= 23640 23641
+ 23118 1
+ 5 23643
= 23121 23644
all 23645
spec 34 23007 3362
spec 23646 15759 23647
spec 23642 23010 23648
refl 23636
law 23650
subst 23639 23635 23485 23649 23651
spec 23367 23630 23368
subst 23634 23636 23486 23652 23653
* 13005 23066
+ 23372 23655
* 5 23411
* 15769 23411
+ 23657 23658
= 23659 1
+ 23362 23655
+ 23364 23658
= 23662 23365
= 23658 1
* 13005 5
* 13005 12973
+ 23665 23666
* 15769 17
* 15769 23028
+ 23668 23669
= 23670 1
+ 15759 23666
+ 15805 23669
= 23673 15834
= 23669 1
* 112 12973
* 1 23676
* 127 23028
* 5 23678
= 23679 59
= 23678 1
* 795 112
* 17611 127
= 23683 16349
refl 23682
law 23685
subst 23684 795 12973 23383 23686
= 1 23683
* 17611 1
* 127 739
= 23689 23690
spec 16256 17 16257
spec 23691 112 23692
subst 23688 23682 23676 23693 23686
subst 23681 23682 23230 23687 23694
subst 23681 23230 23009 23244 23695
refl 23677
law 23697
subst 23680 23676 23009 23696 23698
* 15769 1
* 5 16271
= 23700 23701
spec 85 112 16305
spec 23702 12973 23703
subst 23675 23677 23010 23699 23704
refl 23672
law 23706
subst 23674 23666 23010 23705 23707
+ 1 23669
= 23670 23709
= 23668 1
* 1 148
* 5 146
= 23713 59
spec 23381 5 23382
refl 23712
law 23716
subst 23714 148 15758 23715 23717
spec 23702 5 23703
subst 23711 23712 15759 23718 23719
refl 23667
law 23721
subst 23710 23665 15759 23720 23722
subst 23671 23672 23630 23708 23723
* 15769 25
+ 23668 23700
= 23725 23726
* 12966 8
* 12966 5
* 12966 1
+ 23729 23730
= 23728 23731
all 23732
spec 74 13005 3362
spec 23733 5 23734
spec 23727 12973 23735
subst 23664 23667 23630 23724 23736
refl 23661
law 23738
subst 23663 23655 23630 23737 23739
+ 1 23658
= 23659 23741
refl 23656
law 23743
subst 23742 23372 23362 23377 23744
subst 23660 23661 23631 23740 23745
* 23481 1
+ 59 23700
= 23747 23748
spec 79 13005 22496
spec 23749 23066 23750
subst 23629 23656 23631 23746 23751
subst 23629 23631 23486 23654 23752
refl 23626
law 23754
subst 23628 23620 23486 23753 23755
+ 1 23623
= 23624 23757
= 23622 1
* 51 12973
+ 291 23760
* 51 23028
+ 7085 23762
= 23763 1
+ 5 23760
+ 17 23762
= 23766 25
spec 56 12973 3362
refl 23765
law 23769
subst 23767 23760 12973 23768 23770
+ 1 23762
= 23763 23772
refl 23761
law 23774
subst 23773 291 5 16593 23775
subst 23764 23765 23066 23771 23776
* 51 25
+ 7085 55
= 23778 23779
spec 16426 5 16427
spec 23780 12973 23781
subst 23759 23761 23066 23777 23782
refl 23621
law 23784
subst 23758 23619 23066 23783 23785
subst 23625 23626 23487 23756 23786
* 23482 1
+ 55 23747
= 23788 23789
spec 15197 23478 15198
spec 23790 23066 23791
subst 23484 23621 23487 23787 23792
subst 23484 23487 23409 23618 23793
* 23479 889
* 23482 23003
= 23796 23788
refl 23795
law 23798
subst 23797 889 23066 23387 23799
* 1 23003
= 23004 23801
= 1091 1
+ 23478 51
+ 23481 51
= 23805 1
+ 51 13005
+ 1 23807
+ 5 231
= 23809 14838
spec 34 1 3362
spec 33 51 23811
spec 23810 13005 23812
+ 13005 51
+ 1 23814
+ 15769 51
+ 5 23816
= 23817 8
+ 15769 1
+ 1 15769
= 23819 23820
spec 15 13005 3362
spec 23821 51 23822
refl 23815
law 23824
subst 23818 23814 23807 23823 23825
+ 23481 1
+ 5 23819
= 23827 23828
spec 22 13005 22372
spec 23829 51 23830
subst 23806 23815 23808 23826 23831
subst 23806 23808 23479 23813 23832
s 23478
= 1 23805
+ 23478 0
s 23836
+ 23481 0
s 23838
= 23839 193
add0 23478
law 23841
refl 23837
law 23843
subst 23840 23836 23478 23842 23844
addS 23478 0
law 23846
subst 23806 23837 23834 23845 23847
refl 23804
law 23849
subst 23835 23804 23834 23848 23850
= 1091 193
= 994 1
* 23150 1
* 22558 5
= 23855 1
+ 55 739
+ 291 23205
= 23858 1
+ 1 739
+ 5 23205
= 23861 8
spec 23381 1 23382
refl 23860
law 23864
subst 23862 739 13005 23863 23865
+ 1 23205
= 23858 23867
refl 23857
law 23869
subst 23868 55 1 16974 23870
subst 23859 23860 23478 23866 23871
* 22558 1
+ 55 16271
= 23873 23874
spec 15197 112 15198
spec 23875 1 23876
subst 23856 23857 23478 23872 23877
= 994 64
refl 242
law 23880
subst 23879 237 23150 23355 23881
subst 23853 23854 23478 23878 23882
refl 888
law 23884
subst 23852 242 23478 23883 23885
subst 23803 23834 23804 23851 23886
subst 23803 23804 23479 23833 23887
refl 890
law 23889
subst 23802 888 23479 23888 23890
subst 23477 23795 23480 23800 23891
subst 23477 23480 23409 23794 23892
refl 891
law 23894
subst 23476 890 23409 23893 23895
subst 23006 23410 23016 23475 23896
subst 23006 23016 895 23405 23897
gen 23898
gen 23899
gen 23900
gen 23901
mp 900 23002 23902
intro 23903
imp 869 21828
all 23905
imp 23906 89
all 23907
imp 23908 89
imp 204 23909
all 23910
spec 23910 1 3362
spec 92 1 3362
mp 92 23912 23913
intro 23914
imp 241 21828
all 23916
imp 23917 89
all 23918
imp 23919 89
imp 825 23920
imp 23910 23921
all 23922
imp 309 878
all 23924
imp 23925 89
all 23926
imp 23927 89
imp 97 23928
ind 23910
* 6 112
s 23931
* 23932 1
* 257 0
s 23934
= 23933 23935
imp 23936 89
all 23937
imp 23938 89
imp 309 23939
all 23940
spec 23926 0 3362
spec 181 1 3362
imp 97 186
imp 707 23944
spec 8279 0 8280
spec 23945 1 23946
mp 309 23947 3362
mp 97 23948 10542
mp 180 23943 23949
intro 23950
dne 23951
intro 23952
gen 23953
mp 23941 23942 23954
intro 23955
intro 23956
mp 23929 23930 23957
spec 21099 5 21100
mp 102 23959 21102
mp 825 23960 3362
mp 204 3362 23961
* 9431 17
s 23963
= 21838 23964
imp 23965 89
all 23966
imp 23967 89
imp 12388 23968
all 23969
imp 23970 89
all 23971
imp 23972 89
* 830 5
= 23974 22027
imp 23975 89
all 23976
imp 23977 89
imp 23978 89
all 23979
* 944 5
= 23981 22038
imp 23982 89
all 23983
imp 23984 89
imp 23985 89
all 23986
imp 23987 89
imp 12347 23988
imp 12180 23989
imp 20623 23990
imp 3219 23991
imp 20212 20661
imp 730 23993
all 23994
* 1110 5
s 22063
= 23996 23997
imp 23998 89
all 23999
imp 24000 89
imp 24001 89
all 24002
imp 24003 89
imp 825 24004
imp 10281 24005
imp 23995 24006
imp 5813 24007
all 24008
= 231 642
imp 24010 89
all 24011
imp 24012 89
= 59 344
imp 24014 89
all 24015
imp 24016 89
imp 810 24017
imp 730 24018
all 24019
* 1142 5
* 6853 1
s 24022
= 24021 24023
imp 24024 89
all 24025
imp 24026 89
imp 24027 89
all 24028
imp 24029 89
imp 825 24030
imp 821 24031
imp 24020 24032
imp 24013 24033
all 24034
all 24035
spec 846 112 3362
spec 24036 17 24037
spec 24009 17 24038
spec 23992 5 24039
mp 806 24040 3362
mp 817 24041 3362
spec 92 17 3362
mp 12124 24042 24043
mp 1163 24044 3362
* 22155 17
s 24046
= 22183 24047
imp 24048 89
all 24049
imp 24050 89
imp 2667 24051
all 24052
imp 24053 89
all 24054
imp 24055 89
* 20855 1
* 20883 17
s 24058
= 24057 24059
imp 24060 89
all 24061
imp 24062 89
imp 2511 24063
all 24064
imp 24065 89
all 24066
imp 24067 89
* 127 24047
+ 24069 17
* 22155 24070
s 24071
= 22183 24072
imp 24073 89
all 24074
imp 24075 89
imp 2667 24076
all 24077
* 17 22027
+ 24079 1
spec 24066 24080 3362
* 1142 1
= 24082 5
imp 24083 89
all 24084
imp 24085 89
s 22256
* 21886 24087
* 112 24087
+ 24089 5
* 9431 24090
s 24091
= 1 24072
* 22155 1
s 24094
* 127 24095
+ 24096 1
* 22155 24097
s 24098
* 22157 24095
= 24099 24100
* 20883 1
s 24102
* 5 24103
+ 24104 1
* 20883 24105
s 24106
* 20883 5
s 24108
* 24109 24103
= 24107 24110
all 24111
spec 857 9431 3362
spec 24112 112 24113
spec 24101 5 24114
refl 24092
law 24116
subst 24093 24092 24088 24115 24117
imp 10899 89
* 22157 24047
= 22183 24120
imp 24121 89
all 24122
imp 24123 89
* 20883 316
s 24125
= 24082 24126
imp 24127 89
all 24128
imp 24129 89
* 24126 5
= 24082 24131
imp 24132 89
all 24133
imp 24134 89
imp 24130 24135
= 22107 17
imp 24137 89
all 24138
imp 24139 89
= 22107 69
imp 24141 89
all 24142
imp 24143 89
imp 24140 24144
all 24145
* 193 478
s 24147
spec 750 24148 3362
spec 24146 21886 24149
spec 24136 24087 24150
= 24057 24126
imp 24152 89
all 24153
imp 24154 89
imp 2288 24155
spec 24156 1 3362
spec 209 127 9727
spec 752 127 9729
mp 2667 24159 3362
mp 11499 24158 24160
mp 24119 24161 3362
mp 2537 24157 24162
mp 22187 24151 24163
mp 24124 3362 24164
intro 24165
* 20883 112
s 24167
* 24126 24168
= 24057 24169
imp 24170 89
all 24171
imp 24172 89
subst 3888 1 127 3362 4022
* 2818 1
= 24175 5
imp 24176 89
all 24177
imp 24178 89
* 24087 21886
= 1 24120
* 22157 1
* 1 22157
= 24182 24183
spec 66 21886 3362
spec 24184 24087 24185
refl 24088
law 24187
subst 24181 24088 24180 24186 24188
* 2410 1
= 24190 24047
imp 24191 89
all 24192
imp 24193 89
= 24175 24168
imp 24195 89
all 24196
imp 24197 89
* 24168 5
= 24175 24199
imp 24200 89
all 24201
imp 24202 89
imp 24198 24203
* 7304 1
= 24205 17
imp 24206 89
all 24207
imp 24208 89
= 24205 69
imp 24210 89
all 24211
imp 24212 89
imp 24209 24213
all 24214
spec 750 2228 3362
spec 24215 24087 24216
spec 24204 21886 24217
* 2228 17
= 24219 24087
spec 24192 17 3362
mp 24220 24221 3362
intro 24222
mp 24194 24218 24223
subst 24179 24180 24088 24189 24224
subst 24173 127 1 24174 24225
mp 24124 3362 24226
intro 24227
mp 24119 24166 24228
intro 24229
dne 24230
subst 24086 24088 24092 24118 24231
intro 24232
gen 24233
mp 24078 24081 24234
intro 24235
mp 24068 3362 24236
intro 24237
gen 24238
mp 23977 3362 24239
intro 24240
dne 24241
mp 24056 3362 24242
intro 24243
gen 24244
mp 23980 24045 24245
intro 24246
dne 24247
mp 23973 3362 24248
intro 24249
gen 24250
mp 23908 23962 24251
intro 24252
dne 24253
intro 24254
intro 24255
gen 24256
mp 23923 23958 24257
mp 23911 23915 24258
intro 24259
intro 24260
gen 24261
gen 24262
mp 887 23904 24263
intro 24264
s 148
* 17 24266
+ 24267 5
* 112 24268
s 24269
= 24270 1
* 17 17
* 5 24272
* 1 24273
+ 16535 12971
+ 24274 24275
+ 51 24276
s 795
* 24278 24266
= 1 24279
= 24279 1
+ 51 12971
+ 51 16535
* 24282 24283
+ 51 12973
+ 51 15758
* 24285 24286
= 24287 1
+ 24274 12971
+ 24283 24289
* 5 23009
+ 24291 12973
+ 24286 24292
= 24293 1
+ 16535 24289
+ 51 24295
+ 15758 24292
+ 51 24297
= 24298 231
+ 24291 1
+ 15758 24300
+ 15758 1
+ 24291 24302
= 24301 24303
+ 15804 8
+ 15804 1
+ 5 24306
= 24305 24307
all 24308
spec 34 16535 3362
spec 24309 24274 24310
spec 24304 12971 24311
refl 24296
law 24313
subst 24299 24295 24276 24312 24314
+ 24286 1
+ 51 24302
= 24316 24317
spec 14840 16535 14841
spec 24318 24289 24319
subst 24294 24296 24277 24315 24320
* 51 24283
* 12971 24283
+ 24322 24323
* 51 24286
* 12973 24286
+ 24325 24326
= 24327 1
+ 24283 24323
+ 24286 24326
= 24330 24316
= 24326 1
+ 12971 24274
+ 12973 1
+ 1 12973
= 24334 24335
spec 15 12971 3362
spec 24336 24274 24337
* 12971 16535
+ 23301 24339
* 12973 51
* 12973 15758
+ 24341 24342
= 24343 1
+ 12971 24339
+ 12973 24342
= 24346 24334
= 24342 1
* 1 24272
* 5 24349
* 5 23008
* 17 24351
= 24352 1
* 64 24272
spec 16492 24272 16493
* 59 24272
* 69 23008
* 1 23008
= 24357 24358
refl 24356
law 24360
subst 24359 59 64 16538 24361
= 1 24357
spec 84 24272 16543
subst 24363 24356 24350 24364 24361
subst 24353 24356 24354 24362 24365
subst 24353 24354 24274 24355 24366
* 17 16535
* 5 24368
* 112 15758
* 17 24370
= 24371 70
= 24370 1
* 16535 17
* 15758 1
* 5 739
= 24375 24376
spec 85 17 16305
spec 24377 17 24378
* 70 17
* 148 112
= 24381 13005
spec 13028 1 13029
refl 24380
law 24384
subst 24382 70 16535 24383 24385
= 1 24381
spec 23241 1 23242
spec 12996 17 24388
subst 24387 24380 24368 24389 24385
subst 24373 24380 24374 24386 24390
subst 24373 24374 24349 24379 24391
refl 24369
law 24393
subst 24372 24368 24349 24392 24394
spec 13039 16535 13040
subst 24348 24369 24350 24395 24396
subst 24348 24350 24274 24367 24397
refl 24345
law 24399
subst 24347 24339 24274 24398 24400
+ 1 24342
= 24343 24402
spec 53 12971 3362
refl 24340
law 24405
subst 24403 23301 12971 24404 24406
subst 24344 24345 24333 24401 24407
* 12973 231
+ 24341 13037
= 24409 24410
* 23028 8
* 23028 5
+ 24413 23235
= 24412 24414
all 24415
spec 74 12971 3362
spec 24416 51 24417
spec 24411 16535 24418
subst 24332 24340 24333 24408 24419
subst 24332 24333 24289 24338 24420
refl 24329
law 24422
subst 24331 24323 24289 24421 24423
+ 1 24326
= 24327 24425
= 24325 1
* 51 51
* 51 16535
+ 24428 24429
* 51 15758
+ 24428 24431
= 24432 1
+ 51 24429
+ 51 24431
= 24435 231
spec 56 16535 3362
refl 24434
law 24438
subst 24436 24429 16535 24437 24439
+ 1 24431
= 24432 24441
spec 56 51 3362
refl 24430
law 24444
subst 24442 24428 51 24443 24445
subst 24433 24434 24283 24440 24446
* 51 231
+ 24428 55
= 24448 24449
spec 16426 51 16427
spec 24450 16535 24451
subst 24427 24430 24283 24447 24452
refl 24324
law 24454
subst 24426 24322 24283 24453 24455
subst 24328 24329 24290 24424 24456
* 24285 1
+ 55 13037
= 24458 24459
spec 15197 12971 15198
spec 24460 24283 24461
subst 24288 24324 24290 24457 24462
subst 24288 24290 24277 24321 24463
* 24282 848
* 24285 24266
= 24466 24458
= 24266 1
+ 16535 51
+ 1 15758
= 24302 24470
spec 15 16535 3362
spec 24471 51 24472
s 16535
+ 15758 51
= 1 24475
= 24475 1
+ 16535 0
s 24478
+ 15758 0
s 24480
= 24481 193
add0 16535
law 24483
refl 24479
law 24485
subst 24482 24478 16535 24484 24486
addS 16535 0
law 24488
subst 24477 24479 24474 24487 24489
refl 24469
law 24491
subst 24476 24469 24474 24490 24492
= 24266 193
refl 848
law 24495
subst 24494 70 16535 24383 24496
subst 24468 24474 24469 24493 24497
subst 24468 24469 24283 24473 24498
refl 24465
law 24500
subst 24467 848 24283 24499 24501
* 1 24266
= 24279 24503
= 24278 1
+ 12971 51
spec 24336 51 24337
s 12971
+ 12973 51
= 1 24509
= 24509 1
+ 12971 0
s 24512
+ 12973 0
s 24514
= 24515 193
add0 12971
law 24517
refl 24513
law 24519
subst 24516 24512 12971 24518 24520
addS 12971 0
law 24522
subst 24511 24513 24508 24521 24523
refl 24506
law 24525
subst 24510 24506 24508 24524 24526
= 24278 193
refl 853
law 24529
subst 24528 69 12971 13030 24530
subst 24505 24508 24506 24527 24531
subst 24505 24506 24282 24507 24532
refl 854
law 24534
subst 24504 853 24282 24533 24535
subst 24281 24465 24284 24502 24536
subst 24281 24284 24277 24464 24537
subst 24280 854 24277 24538 24535
+ 24276 51
+ 15758 12973
+ 24291 24541
+ 24542 51
= 24543 1
+ 51 24275
+ 24274 24545
+ 24291 231
+ 51 24300
= 24547 24548
* 17 23031
+ 24550 8
+ 24550 1
+ 5 24552
= 24551 24553
all 24554
spec 34 24274 3362
spec 24555 51 24556
spec 24549 24275 24557
+ 24275 51
+ 24274 24559
+ 24541 51
+ 24291 24561
= 24562 24300
= 24561 1
+ 16535 24282
+ 15758 231
= 24566 24317
spec 24309 51 24310
spec 24567 12971 24568
+ 16535 24506
+ 15758 24509
= 24571 24302
refl 24570
law 24573
subst 24572 24506 24282 24507 24574
+ 24541 1
+ 15758 24334
= 24576 24577
+ 15804 5
+ 24579 1
= 24580 24305
all 24581
spec 23 16535 3362
spec 24582 12971 24583
spec 24578 51 24584
subst 24564 24570 24565 24575 24585
subst 24564 24565 24545 24569 24586
refl 24560
law 24588
subst 24563 24559 24545 24587 24589
+ 24542 1
+ 24291 24576
= 24591 24592
+ 24550 5
+ 24594 1
= 24595 24551
all 24596
spec 23 24274 3362
spec 24597 24275 24598
spec 24593 51 24599
subst 24544 24560 24546 24590 24600
subst 24544 24546 24277 24558 24601
s 24276
= 1 24543
+ 24276 0
s 24605
+ 24542 0
s 24607
= 24608 193
add0 24276
law 24610
refl 24606
law 24612
subst 24609 24605 24276 24611 24613
addS 24276 0
law 24615
subst 24544 24606 24603 24614 24616
refl 24540
law 24618
subst 24604 24540 24603 24617 24619
= 24270 193
= 24269 1
* 1 12971
+ 24623 5
+ 1 24624
* 17 24625
* 5 12973
+ 24627 17
+ 5 24628
* 112 24629
= 24630 1
* 17 24624
+ 70 24632
* 112 24628
+ 148 24634
= 24635 1
+ 16535 24632
+ 15758 24634
= 24638 24302
= 24634 1
* 17 24623
+ 24641 69
* 112 24627
+ 24643 795
= 24644 1
+ 24274 69
+ 24291 795
= 24647 24300
refl 24646
law 24649
subst 24648 69 12971 13030 24650
+ 1 795
= 24644 24652
= 24643 1
* 17 12971
* 1 24655
* 5 23676
= 24657 59
= 23676 1
* 12971 17
spec 13039 17 13040
* 69 17
= 23682 13005
refl 24662
law 24664
subst 24663 69 12971 13030 24665
= 1 23682
* 795 1
* 112 70
= 24668 24669
spec 23241 5 23242
spec 24670 17 24671
subst 24667 24662 24655 24672 24665
subst 24659 24662 24660 24666 24673
subst 24659 24660 24273 24661 24674
refl 24656
law 24676
subst 24658 24655 24273 24675 24677
* 16535 12971
spec 24377 12971 24378
* 70 12971
* 148 12973
= 24682 23007
refl 24681
law 24684
subst 24683 70 16535 24383 24685
= 1 24682
spec 12996 12971 24388
subst 24687 24681 24641 24688 24685
subst 24654 24681 24679 24686 24689
subst 24654 24679 24656 24680 24690
subst 24654 24656 24274 24678 24691
refl 24642
law 24693
subst 24653 24641 24274 24692 24694
subst 24645 24646 24289 24651 24695
+ 24627 1
* 112 24697
+ 24643 739
= 24698 24699
spec 23208 24623 23209
spec 24700 5 24701
subst 24640 24642 24289 24696 24702
refl 24637
law 24704
subst 24639 24632 24289 24703 24705
+ 1 24634
= 24635 24707
refl 24633
law 24709
subst 24708 70 16535 24383 24710
subst 24636 24637 24295 24706 24711
spec 23208 1 23209
spec 16955 24624 24713
subst 24631 24633 24295 24712 24714
subst 24631 24295 24276 24312 24715
= 24269 739
= 24268 1
+ 24624 1
+ 24628 5
= 24720 1
+ 24623 13
+ 24627 8
+ 5 24697
= 24723 24724
* 17 23028
+ 24726 8
+ 24726 1
+ 5 24728
= 24727 24729
all 24730
spec 34 24623 3362
spec 24731 1 24732
spec 24725 5 24733
+ 24623 8
+ 24627 18
= 24736 24697
refl 24735
law 24738
subst 24737 8 13 22610 24739
+ 24628 1
+ 24627 25
= 24741 24742
+ 24726 5
+ 24744 1
= 24745 24727
all 24746
spec 23 24623 3362
spec 24747 5 24748
spec 24743 1 24749
subst 24721 24735 24722 24740 24750
subst 24721 24722 24625 24734 24751
= 24268 13
= 24267 1
* 5 24283
* 17 24286
= 24756 1
+ 5 24623
spec 21801 24623 21802
* 5 16535
+ 12810 24760
* 17 15758
+ 22425 24762
= 24763 1
+ 5 24760
+ 17 24762
= 24766 25
= 24762 1
* 64 17
spec 16492 17 16493
* 59 17
* 69 112
= 24772 13005
refl 24771
law 24774
subst 24773 59 64 16538 24775
= 1 24772
spec 84 17 16543
subst 24777 24771 24760 24778 24775
subst 24768 24771 24769 24776 24779
subst 24768 24769 24623 24770 24780
refl 24765
law 24782
subst 24767 24760 24623 24781 24783
+ 1 24762
= 24763 24785
refl 24761
law 24787
subst 24786 12810 5 22443 24788
subst 24764 24765 24758 24784 24789
spec 22450 16535 22451
subst 24757 24761 24758 24790 24791
subst 24757 24758 24624 24759 24792
= 24267 70
refl 849
law 24795
subst 24794 848 24283 24499 24796
subst 24754 24755 24624 24793 24797
refl 850
law 24799
subst 24753 849 24624 24798 24800
subst 24718 24719 24625 24752 24801
refl 851
law 24803
subst 24717 850 24625 24802 24804
subst 24622 24626 24276 24716 24805
refl 852
law 24807
subst 24621 851 24276 24806 24808
subst 24271 24603 24540 24620 24809
subst 24271 24540 24277 24602 24810
subst 24271 24277 854 24539 24811
gen 24812
gen 24813
gen 24814
mp 858 24265 24815
intro 24816
* 8159 5
* 2228 1
s 24819
= 24818 24820
imp 24821 89
all 24822
imp 24823 89
imp 24824 89
all 24825
imp 24826 89
= 58 316
imp 24828 89
all 24829
spec 20622 193 3362
spec 235 1 3362
mp 235 24831 24832
imp 1061 186
imp 20513 24834
spec 8279 17 8280
spec 24835 112 24836
+ 193 5
= 24838 17
spec 867 5 3362
+ 6 17
= 24841 1
+ 51 13
+ 168 5
= 1 24844
= 24844 1
+ 51 17
+ 24847 5
= 24848 1
+ 51 18
= 24850 231
refl 14838
law 24852
subst 24851 8 13 22610 24853
+ 24847 1
+ 51 25
= 24855 24856
spec 14840 5 14841
spec 24857 1 24858
subst 24849 14838 24843 24854 24859
= 24844 13
= 168 1
+ 5 51
spec 21801 51 21802
+ 17 51
= 1 24865
= 24865 1
s 12570
s 12572
= 24869 193
refl 24868
law 24871
subst 24870 12570 5 12805 24872
addS 5 0
law 24874
subst 24867 24868 6 24873 24875
refl 24863
law 24877
subst 24866 24863 6 24876 24878
subst 24862 24863 14836 24864 24879
refl 7
law 24881
subst 24861 6 14836 24880 24882
subst 24846 14837 24843 24860 24883
subst 24845 7 24843 24884 24882
+ 231 5
spec 14840 1 14841
spec 14839 5 24887
= 24841 42
= 6 1
+ 1 51
spec 15 1 3362
spec 14 51 24892
= 1 24863
= 24863 1
+ 1 0
s 24896
= 24868 193
add0 1
law 24899
refl 24897
law 24901
subst 24898 24896 1 24900 24902
addS 1 0
law 24904
subst 24895 24897 193 24903 24905
refl 24891
law 24907
subst 24894 24891 193 24906 24908
subst 24890 24891 231 24893 24909
refl 24838
law 24911
subst 24889 193 231 24910 24912
subst 24842 24886 24843 24888 24913
subst 24842 24843 7 24885 24914
subst 24842 7 17 3362 24915
mp 24839 24840 24916
intro 24917
mp 869 24837 24918
mp 1954 24919 3362
mp 12347 24833 24920
* 9575 5
s 24190
= 24922 24923
imp 24924 89
all 24925
imp 24926 89
imp 24927 89
all 24928
imp 24929 89
* 8159 1
* 8158 8158
* 8158 24932
s 24933
= 24931 24934
imp 24935 89
all 24936
= 231 8158
imp 24938 89
all 24939
imp 24940 89
spec 793 826 3362
spec 13825 316 13826
mp 13815 24943 13828
mp 5813 24944 3362
mp 24941 24942 24945
* 326 344
s 24947
* 24948 5
s 24175
= 24949 24950
imp 24951 89
all 24952
imp 24953 89
imp 24954 89
all 24955
imp 24956 89
* 440 17
* 440 9574
* 24958 24959
+ 24960 5
* 9575 24961
= 24962 24923
imp 24963 89
all 24964
imp 24965 89
* 237 8158
* 17875 24967
+ 24968 1
spec 24955 24969 3362
* 8159 24969
* 2228 24968
s 24972
= 24971 24973
spec 24964 24968 3362
= 24962 1
* 8159 24968
+ 24977 24931
* 9575 24960
+ 24979 24922
= 24980 1
+ 24977 24934
* 9574 9574
* 9574 24983
s 24984
+ 24979 24985
= 24986 1
* 943 24968
s 24988
+ 24977 24989
* 8219 24960
s 24991
+ 24979 24992
= 24993 1
+ 8159 943
* 24995 24968
s 24996
+ 9575 8219
* 24998 24960
s 24999
* 1 24960
s 25001
= 25000 25002
= 1 2410
= 2410 1
+ 237 168
* 25006 478
s 25007
+ 440 237
* 25009 642
s 25010
= 25011 1
+ 8158 943
s 25013
= 1 24998
+ 9575 1
+ 9574 1
s 25017
= 25016 25018
spec 11 8158 3362
spec 25019 943 25020
refl 24995
law 25022
subst 25015 24995 25014 25021 25023
= 25011 193
* 25009 1
+ 997 242
= 25026 25027
+ 326 5
* 25029 1
+ 13954 59
= 25030 25031
all 25032
spec 80 237 3362
spec 25033 168 25034
spec 25028 478 25035
refl 25008
law 25037
subst 25025 25007 25013 25036 25038
subst 25012 25014 24995 25024 25039
s 13639
= 2410 25041
s 1654
= 1 25009
addS 237 17
law 25045
refl 25006
law 25047
subst 25044 25006 25043 25046 25048
= 326 193
+ 440 112
= 1 25051
refl 1654
law 25053
subst 25052 1654 127 3362 25054
refl 440
law 25056
subst 25050 127 1654 25055 25057
subst 22578 25043 25006 25049 25058
refl 2228
law 25060
subst 25042 440 25006 25059 25061
subst 25005 25008 24995 25040 25062
subst 25004 2228 24995 25063 25061
refl 24997
law 25065
subst 25003 24995 2228 25064 25066
+ 24977 24988
s 25068
+ 24979 24991
s 25070
= 25071 193
= 1 24999
* 24998 1
* 9575 1
* 8219 1
+ 25075 25076
= 25074 25077
+ 24948 5
* 25079 1
* 24948 1
+ 25081 59
= 25080 25082
all 25083
spec 80 8159 3362
spec 25084 943 25085
spec 25078 24968 25086
refl 24996
law 25088
subst 25073 24996 25068 25087 25089
refl 25069
law 25091
subst 25072 25068 24996 25090 25092
addS 24977 24988
law 25094
subst 24994 25069 24997 25093 25095
subst 24994 24997 24973 25067 25096
+ 24979 193
= 24986 25098
= 1 24991
= 24991 1
* 168 17875
* 478 24967
* 25102 25103
* 642 24959
* 1 25105
= 25106 24984
* 237 24958
= 1 25108
= 25108 1
* 237 379
* 440 19272
= 25112 997
refl 25111
law 25114
subst 25113 379 478 3362 25115
+ 24627 15758
+ 12971 25117
+ 5 25118
= 1 25112
= 25112 1
+ 5 12971
* 23150 25122
* 22558 23011
= 25124 1
+ 25122 25117
+ 23011 1
+ 17 24334
= 25127 25128
spec 22331 12971 22332
spec 25129 25117 25130
* 51 25122
* 112 25122
+ 25132 25133
* 51 23011
* 127 23011
+ 25135 25136
= 25137 1
+ 25122 25133
+ 23011 25136
= 25140 25127
= 25136 1
+ 15758 24627
+ 1 15804
= 24306 25144
spec 15 15758 3362
spec 25145 24627 25146
* 112 12971
+ 148 25148
* 127 12973
+ 146 25150
= 25151 1
+ 15758 25148
+ 15804 25150
= 25154 24306
= 25150 1
* 5 795
* 17 17611
= 25158 70
refl 25157
law 25160
subst 25159 795 12973 23383 25161
* 15758 17
* 15804 1
* 17 16271
= 25164 25165
spec 12997 112 12998
spec 25166 17 25167
* 148 17
* 146 112
= 25170 13005
refl 25169
law 25172
subst 25171 148 15758 23715 25173
= 1 25170
* 146 1
* 127 70
= 25176 25177
spec 16256 5 16257
spec 25178 17 25179
subst 25175 25169 25148 25180 25173
subst 25156 25169 25163 25174 25181
subst 25156 25163 25157 25168 25182
subst 25156 25157 24627 25162 25183
refl 25153
law 25185
subst 25155 25148 24627 25184 25186
+ 1 25150
= 25151 25188
refl 25149
law 25190
subst 25189 148 15758 23715 25191
subst 25152 25153 25143 25187 25192
* 127 25
+ 146 16271
= 25194 25195
* 316 8
+ 13001 16308
= 25197 25198
all 25199
spec 74 112 3362
spec 25200 5 25201
spec 25196 12971 25202
subst 25142 25149 25143 25193 25203
subst 25142 25143 25117 25147 25204
refl 25139
law 25206
subst 25141 25133 25117 25205 25207
+ 1 25136
= 25137 25209
= 25135 1
* 51 12971
+ 291 25212
+ 7085 23760
= 25214 1
+ 5 25212
+ 17 23760
= 25217 25
spec 56 12971 3362
refl 25216
law 25220
subst 25218 25212 12971 25219 25221
+ 1 23760
= 25214 25223
refl 25213
law 25225
subst 25224 291 5 16593 25226
subst 25215 25216 25122 25222 25227
spec 23780 12971 23781
subst 25211 25213 25122 25228 25229
refl 25134
law 25231
subst 25210 25132 25122 25230 25232
subst 25138 25139 25126 25208 25233
spec 23875 25122 23876
subst 25125 25134 25126 25234 25235
subst 25125 25126 25119 25131 25236
* 23150 379
* 22558 19272
= 25239 23873
= 19272 1
* 24847 5
* 23150 17
= 25243 1
+ 291 69
+ 7085 795
= 25246 1
+ 5 69
+ 17 795
= 25249 25
refl 25248
law 25251
subst 25250 69 12971 13030 25252
= 25246 24652
refl 25245
law 25255
subst 25254 291 5 16593 25256
subst 25247 25248 25122 25253 25257
= 23854 23857
spec 15197 17 15198
spec 25259 5 25260
subst 25244 25245 25122 25258 25261
= 19272 16535
= 237 1
spec 20328 51 20329
= 1 23338
= 23338 1
= 23342 193
add0 17
law 25269
refl 24869
law 25271
subst 25268 12572 17 25270 25272
addS 17 0
law 25274
subst 25267 24869 168 25273 25275
refl 24865
law 25277
subst 25266 24865 168 25276 25278
subst 25264 24865 24847 25265 25279
refl 379
law 25281
subst 25263 168 24847 25280 25282
subst 25241 25242 25122 25262 25283
refl 25238
law 25285
subst 25240 379 25122 25284 25286
* 1 19272
= 25112 25288
subst 25289 237 23150 23355 25115
subst 25121 25238 25123 25287 25290
subst 25121 25123 25119 25237 25291
subst 25120 25111 25119 25292 25115
+ 5 15758
* 24847 25294
+ 17 15804
* 23150 25296
= 25297 1
+ 12971 24627
+ 25294 25299
+ 12973 24726
+ 25296 25301
= 25302 1
+ 15758 25299
+ 5 25304
+ 15804 25301
+ 17 25306
= 25307 25
= 25306 1
+ 12971 25143
+ 15804 24726
+ 12973 25311
= 25312 24334
refl 25310
law 25314
subst 25313 25143 25117 25147 25315
+ 15804 24334
+ 12973 24306
= 25317 25318
+ 15760 8
+ 15760 1
+ 5 25321
= 25320 25322
all 25323
spec 34 15758 3362
spec 25324 12971 25325
spec 25319 24627 25326
subst 25309 25310 25118 25316 25327
refl 25305
law 25329
subst 25308 25304 25118 25328 25330
+ 25296 1
+ 17 24306
= 25332 25333
spec 22331 15758 22332
spec 25334 25299 25335
subst 25303 25305 25119 25331 25336
* 51 25294
* 17 25294
+ 25338 25339
* 51 25296
* 112 25296
+ 25341 25342
= 25343 1
+ 25294 25339
+ 25296 25342
= 25346 25332
= 25342 1
+ 69 24762
* 112 15804
+ 795 25350
= 25351 1
+ 12971 24762
+ 12973 25350
= 25354 24334
= 25350 1
* 12971 112
spec 13039 112 13040
* 795 127
= 25359 16349
refl 24772
law 25361
subst 25360 69 12971 13030 25362
= 1 25359
spec 24670 112 24671
subst 25364 24772 24762 25365 25362
subst 25356 24772 25357 25363 25366
subst 25356 25357 24627 25358 25367
refl 25353
law 25369
subst 25355 24762 24627 25368 25370
+ 1 25350
= 25351 25372
refl 25349
law 25374
subst 25373 69 12971 13030 25375
subst 25352 25353 25299 25371 25376
* 112 25
+ 795 739
= 25378 25379
spec 23208 5 23209
spec 25380 15758 25381
subst 25348 25349 25299 25377 25382
refl 25345
law 25384
subst 25347 25339 25299 25383 25385
+ 1 25342
= 25343 25387
= 25341 1
+ 291 24431
* 51 15804
+ 7085 25391
= 25392 1
+ 5 24431
+ 17 25391
= 25395 25
spec 56 15758 3362
refl 25394
law 25398
subst 25396 24431 15758 25397 25399
+ 1 25391
= 25392 25401
refl 25390
law 25403
subst 25402 291 5 16593 25404
subst 25393 25394 25294 25400 25405
spec 23780 15758 23781
subst 25389 25390 25294 25406 25407
refl 25340
law 25409
subst 25388 25338 25294 25408 25410
subst 25344 25345 25300 25386 25411
spec 25259 25294 25260
subst 25298 25340 25300 25412 25413
subst 25298 25300 25119 25337 25414
* 24847 17875
* 23150 24958
= 25417 23854
= 24958 1
* 23150 5
* 22558 17
= 25421 1
+ 291 148
+ 7085 146
= 25424 1
+ 5 148
+ 17 146
= 25427 25
refl 25426
law 25429
subst 25428 148 15758 23715 25430
+ 1 146
= 25424 25432
refl 25423
law 25434
subst 25433 291 5 16593 25435
subst 25425 25426 25294 25431 25436
spec 23875 5 23876
subst 25422 25423 25294 25437 25438
= 24958 16535
refl 17875
law 25441
subst 25440 237 23150 23355 25442
subst 25419 25420 25294 25439 25443
refl 25416
law 25445
subst 25418 17875 25294 25444 25446
* 1 24958
= 25108 25448
refl 25102
law 25450
subst 25449 168 24847 25280 25451
subst 25110 25416 25295 25447 25452
subst 25110 25295 25119 25415 25453
subst 25110 25119 25111 25293 25454
subst 25110 25111 8158 25116 25455
subst 25109 25102 8158 25456 25451
* 9574 1
= 25458 24984
= 1 25105
= 25105 1
* 478 237
* 25462 8158
* 642 440
* 25464 9574
* 1 9574
= 25465 25466
spec 13653 237 13654
refl 25463
law 25469
subst 25467 25462 8158 25468 25470
= 1 25465
* 25464 1
* 642 997
= 25473 25474
spec 13684 237 13685
spec 25475 8158 25476
subst 25472 25463 25103 25477 25470
subst 25461 25463 24932 25471 25478
refl 25103
law 25480
subst 25460 25103 24932 25479 25481
refl 24933
law 25483
subst 25459 24932 25103 25482 25484
subst 25107 8158 25102 25457 25485
* 24958 1
* 8219 25487
* 25108 12954
= 25488 25489
* 8628 59
* 994 16808
= 25491 25492
all 25493
* 15111 59
* 1575 70
= 25495 25496
all 25497
all 25498
spec 801 168 3362
spec 25499 478 25500
spec 25494 17875 25501
spec 25490 24967 25502
subst 25101 25104 24933 25486 25503
refl 24988
law 25505
subst 25100 24988 24933 25504 25506
refl 24982
law 25508
subst 25099 24933 24988 25507 25509
subst 24987 24990 24973 25097 25510
+ 24979 1
= 24980 25512
refl 24978
law 25514
subst 25513 24931 24934 3362 25515
subst 24981 24982 24973 25511 25516
+ 24960 1
* 9575 25518
+ 24979 25075
= 25519 25520
* 24948 8
+ 24949 25081
= 25522 25523
all 25524
spec 74 8159 3362
spec 25525 24968 25526
spec 25521 1 25527
subst 24976 24978 24973 25517 25528
mp 24974 24975 25529
intro 25530
mp 24966 24970 25531
intro 25532
mp 24957 3362 25533
intro 25534
gen 25535
mp 24937 24946 25536
intro 25537
dne 25538
mp 24930 3362 25539
intro 25540
gen 25541
mp 24830 24921 25542
intro 25543
dne 25544
mp 24827 3362 25545
intro 25546
gen 25547
mp 824 3362 25548
intro 25549
dne 25550
intro 25551
intro 25552
intro 25553
intro 25554
gen 25555
gen 25556
gen 25557
gen 25558
mp 847 24817 25559
intro 25560
* 17611 69
= 25562 1
* 112 83
* 112 69
* 127 25565
= 25566 1
* 112 16491
* 146 148
= 1 25569
spec 25178 70 25179
refl 797
law 25572
subst 25570 797 25568 25571 25573
= 25566 16271
= 25565 1
* 17 148
= 1 25577
= 25577 1
= 25577 70
refl 16491
law 25581
subst 25580 70 16535 24383 25582
subst 25579 24760 24623 24781 25583
subst 25578 16491 24623 25584 25582
* 17 64
= 25148 1
* 1 69
= 25157 59
refl 25588
law 25590
subst 25589 69 12971 13030 25591
* 16535 5
spec 24377 5 24378
* 70 5
= 25169 16535
refl 25595
law 25597
subst 25596 70 16535 24383 25598
= 1 25169
spec 12996 5 24388
subst 25600 25595 25586 25601 25598
subst 25587 25595 25593 25599 25602
subst 25587 25593 25588 25594 25603
subst 25587 25588 24623 25592 25604
= 25565 739
refl 83
law 25607
subst 25606 59 64 16538 25608
subst 25576 25586 24623 25605 25609
subst 25576 24623 16491 25585 25610
refl 25564
law 25612
subst 25575 83 16491 25611 25613
subst 25567 25568 797 25574 25614
spec 23691 59 23692
subst 25563 25564 797 25615 25616
gen 25617
gen 25618
gen 25619
gen 25620
mp 802 25561 25621
intro 25622
spec 784 1 3362
mp 730 25624 3362
* 17 24272
s 25626
= 1602 25627
imp 25628 89
all 25629
imp 25630 89
s 59
* 6 25632
= 25633 788
spec 25629 25632 3362
s 64
* 193 25636
* 1 1
* 1 25638
s 25639
= 25637 25640
subst 5103 5 193 3362 5179
* 6 5
s 25643
* 19649 25644
= 25645 1
+ 25638 25639
+ 25638 25647
+ 25638 25648
+ 1 25649
+ 1 25650
+ 1 25651
+ 51 25652
+ 51 25653
* 193 193
* 193 25655
s 25656
* 6 6
* 6 25658
s 25659
= 1 25660
= 25660 1
+ 25653 51
+ 786 787
+ 786 25664
+ 786 25665
+ 5 25666
+ 5 25667
+ 5 25668
+ 51 25669
+ 25670 51
= 25671 1
+ 25652 51
+ 51 25673
+ 25669 51
+ 51 25675
= 25676 231
= 25675 1
+ 51 25651
+ 1 25679
spec 23810 25651 23812
+ 25651 51
+ 1 25682
+ 25668 51
+ 5 25684
= 25685 8
= 25684 1
+ 51 25650
+ 1 25688
spec 23810 25650 23812
+ 25650 51
+ 1 25691
+ 25667 51
+ 5 25693
= 25694 8
= 25693 1
+ 51 25649
+ 1 25697
spec 23810 25649 23812
+ 25649 51
+ 1 25700
+ 25666 51
+ 5 25702
= 25703 8
= 25702 1
+ 51 25648
+ 25638 25706
+ 786 231
+ 786 1
+ 51 25709
= 25708 25710
+ 24272 8
+ 24272 1
+ 5 25713
= 25712 25714
all 25715
spec 34 25638 3362
spec 25716 51 25717
spec 25711 25648 25718
+ 25648 51
+ 25638 25720
+ 25665 51
+ 786 25722
= 25723 25709
= 25722 1
+ 51 25647
+ 25638 25726
spec 25711 25647 25718
+ 25647 51
+ 25638 25729
+ 25664 51
+ 786 25731
= 25732 25709
= 25731 1
+ 51 25639
+ 25638 25735
spec 25711 25639 25718
+ 25639 51
+ 25638 25738
+ 787 51
+ 786 25740
= 25741 25709
+ 787 1
+ 1 787
= 25743 25744
spec 15 25639 3362
spec 25745 51 25746
refl 25739
law 25748
subst 25742 25738 25735 25747 25749
+ 25664 1
+ 786 25743
= 25751 25752
+ 24272 5
+ 25754 1
= 25755 25712
all 25756
spec 23 25638 3362
spec 25757 25639 25758
spec 25753 51 25759
subst 25734 25739 25736 25750 25760
subst 25734 25736 25726 25737 25761
refl 25730
law 25763
subst 25733 25729 25726 25762 25764
+ 25665 1
+ 786 25751
= 25766 25767
spec 25757 25647 25758
spec 25768 51 25769
subst 25725 25730 25727 25765 25770
subst 25725 25727 25706 25728 25771
refl 25721
law 25773
subst 25724 25720 25706 25772 25774
+ 25666 1
+ 786 25766
= 25776 25777
spec 25757 25648 25758
spec 25778 51 25779
subst 25705 25721 25707 25775 25780
subst 25705 25707 25697 25719 25781
refl 25701
law 25783
subst 25704 25700 25697 25782 25784
+ 25667 1
+ 5 25776
= 25786 25787
spec 22 25649 22372
spec 25788 51 25789
subst 25696 25701 25698 25785 25790
subst 25696 25698 25688 25699 25791
refl 25692
law 25793
subst 25695 25691 25688 25792 25794
+ 25668 1
+ 5 25786
= 25796 25797
spec 22 25650 22372
spec 25798 51 25799
subst 25687 25692 25689 25795 25800
subst 25687 25689 25679 25690 25801
refl 25683
law 25803
subst 25686 25682 25679 25802 25804
+ 25669 1
+ 5 25796
= 25806 25807
spec 22 25651 22372
spec 25808 51 25809
subst 25678 25683 25680 25805 25810
subst 25678 25680 25653 25681 25811
refl 25674
law 25813
subst 25677 25673 25653 25812 25814
+ 25670 1
+ 51 25806
= 25816 25817
spec 14840 25652 14841
spec 25818 51 25819
subst 25672 25674 25654 25815 25820
s 25653
= 1 25671
+ 25653 0
s 25824
+ 25670 0
s 25826
= 25827 193
add0 25653
law 25829
refl 25825
law 25831
subst 25828 25824 25653 25830 25832
addS 25653 0
law 25834
subst 25672 25825 25822 25833 25835
refl 25663
law 25837
subst 25823 25663 25822 25836 25838
= 25660 193
= 25659 1
+ 1 25638
+ 1 25842
+ 51 25843
* 231 25844
+ 5 786
+ 5 25846
+ 51 25847
* 14836 25848
= 25849 1
+ 1 25648
+ 25844 25851
+ 5 25665
+ 25848 25853
= 25854 1
+ 25843 25851
+ 51 25856
+ 25847 25853
+ 51 25858
= 25859 231
= 25858 1
+ 25842 25851
+ 1 25862
+ 25846 25853
+ 5 25864
= 25865 8
= 25864 1
+ 25638 25851
+ 1 25868
+ 786 25853
+ 5 25870
= 25871 8
+ 786 8
+ 5 25709
= 25873 25874
spec 25716 1 25717
spec 25875 25648 25876
refl 25869
law 25878
subst 25872 25868 25650 25877 25879
+ 25846 1
= 25881 25874
spec 22 25638 22372
spec 25882 25851 25883
subst 25867 25869 25651 25880 25884
refl 25863
law 25886
subst 25866 25862 25651 25885 25887
+ 25847 1
+ 5 25881
= 25889 25890
spec 22 25842 22372
spec 25891 25851 25892
subst 25861 25863 25652 25888 25893
refl 25857
law 25895
subst 25860 25856 25652 25894 25896
+ 25848 1
+ 51 25889
= 25898 25899
spec 14840 25843 14841
spec 25900 25851 25901
subst 25855 25857 25653 25897 25902
* 51 25844
* 1 25844
+ 25904 25905
* 51 25848
* 5 25848
+ 25907 25908
= 25909 1
+ 25844 25905
+ 25848 25908
= 25912 25898
= 25908 1
* 1 25843
+ 52 25915
* 5 25847
+ 12810 25917
= 25918 1
+ 1 25915
+ 5 25917
= 25921 8
= 25917 1
* 1 25842
+ 25638 25924
* 5 25846
+ 786 25926
= 25927 25709
* 5 8
+ 786 59
= 25929 25930
spec 73 1 22471
spec 25931 25638 25932
refl 25925
law 25934
subst 25928 25924 25647 25933 25935
spec 25931 25842 25932
subst 25923 25925 25648 25936 25937
refl 25920
law 25939
subst 25922 25915 25648 25938 25940
+ 1 25917
= 25918 25942
refl 25916
law 25944
subst 25943 52 1 12813 25945
subst 25919 25920 25851 25941 25946
spec 22485 25843 22486
subst 25914 25916 25851 25947 25948
refl 25911
law 25950
subst 25913 25905 25851 25949 25951
+ 1 25908
= 25909 25953
= 25907 1
* 51 25843
+ 24428 25956
* 51 25847
+ 24428 25958
= 25959 1
+ 51 25956
+ 51 25958
= 25962 231
= 25958 1
* 51 25842
+ 55 25965
* 51 25846
+ 291 25967
= 25968 1
+ 1 25965
+ 5 25967
= 25971 8
= 25967 1
* 51 25638
+ 55 25974
* 51 786
+ 291 25976
= 25977 1
+ 1 25974
+ 5 25976
= 25980 8
spec 56 25638 3362
refl 25979
law 25983
subst 25981 25974 25638 25982 25984
+ 1 25976
= 25977 25986
refl 25975
law 25988
subst 25987 55 1 16974 25989
subst 25978 25979 25842 25985 25990
spec 16426 1 16427
spec 16425 25638 25992
subst 25973 25975 25842 25991 25993
refl 25970
law 25995
subst 25972 25965 25842 25994 25996
+ 1 25967
= 25968 25998
refl 25966
law 26000
subst 25999 55 1 16974 26001
subst 25969 25970 25843 25997 26002
spec 16425 25842 25992
subst 25964 25966 25843 26003 26004
refl 25961
law 26006
subst 25963 25956 25843 26005 26007
+ 1 25958
= 25959 26009
refl 25957
law 26011
subst 26010 24428 51 24443 26012
subst 25960 25961 25844 26008 26013
spec 24450 25843 24451
subst 25955 25957 25844 26014 26015
refl 25906
law 26017
subst 25954 25904 25844 26016 26018
subst 25910 25911 25852 25952 26019
spec 15197 1 15198
spec 15196 25844 26021
subst 25850 25906 25852 26020 26022
subst 25850 25852 25653 25903 26023
* 231 25655
* 14836 25658
= 26026 15194
= 25658 1
* 231 231
* 14836 14836
= 26030 1
+ 231 25842
spec 14839 25842 24887
* 1 231
+ 24448 26034
* 51 14836
* 5 14836
+ 26036 26037
= 26038 1
+ 231 26034
+ 14836 26037
= 26041 14837
= 26037 1
+ 52 25638
+ 12810 786
+ 1 786
= 26045 26046
refl 26044
law 26048
subst 26047 52 1 12813 26049
spec 22485 1 22486
subst 26043 26044 25842 26050 26051
refl 26040
law 26053
subst 26042 26034 25842 26052 26054
+ 1 26037
= 26038 26056
= 26036 1
+ 24428 291
= 26059 1
+ 51 55
+ 51 291
= 26062 231
refl 26061
law 26064
subst 26063 55 1 16974 26065
+ 1 291
= 26059 26067
refl 24449
law 26069
subst 26068 24428 51 24443 26070
subst 26060 26061 231 26066 26071
spec 24450 1 24451
subst 26058 24449 231 26072 26073
refl 26035
law 26075
subst 26057 24448 231 26074 26076
subst 26039 26040 26032 26055 26077
spec 15196 231 26021
subst 26031 26035 26032 26078 26079
subst 26031 26032 25844 26033 26080
* 231 193
* 14836 6
= 26083 15194
refl 26082
law 26085
subst 26084 193 231 24910 26086
* 1 6
= 25658 26088
refl 25655
law 26090
subst 26089 193 231 24910 26091
subst 26028 26082 26029 26087 26092
subst 26028 26029 25844 26081 26093
refl 26025
law 26095
subst 26027 25655 25844 26094 26096
* 1 25658
= 25659 26098
refl 25656
law 26100
subst 26099 193 231 24910 26101
subst 25841 26025 25845 26097 26102
subst 25841 25845 25653 26024 26103
refl 25657
law 26105
subst 25840 25656 25653 26104 26106
subst 25662 25822 25663 25839 26107
subst 25662 25663 25654 25821 26108
subst 25661 25657 25654 26109 26106
+ 51 231
+ 51 25842
* 26111 26112
+ 51 14836
+ 51 25846
* 26114 26115
= 26116 1
+ 1 25851
+ 51 26118
+ 26112 26119
+ 5 25853
+ 51 26121
+ 26115 26122
= 26123 1
+ 25842 26119
+ 51 26125
+ 25846 26122
+ 51 26127
= 26128 231
= 26127 1
+ 25638 26119
+ 1 26131
+ 786 26122
+ 5 26133
= 26134 8
= 26133 1
+ 25638 26118
+ 51 26137
+ 786 26121
+ 51 26139
= 26140 231
= 26139 1
spec 25875 25851 25876
subst 26142 25869 25651 25880 26143
refl 26138
law 26145
subst 26141 26137 25651 26144 26146
spec 25711 26118 25718
subst 26136 26138 25679 26147 26148
refl 26132
law 26150
subst 26135 26131 25679 26149 26151
spec 25882 26119 25883
subst 26130 26132 25680 26152 26153
subst 26130 25680 25653 25681 26154
refl 26126
law 26156
subst 26129 26125 25653 26155 26157
+ 26115 1
+ 51 25881
= 26159 26160
spec 14840 25842 14841
spec 26161 26119 26162
subst 26124 26126 25654 26158 26163
* 51 26112
* 231 26112
+ 26165 26166
* 51 26115
* 14836 26115
+ 26168 26169
= 26170 1
+ 26112 26166
+ 26115 26169
= 26173 26159
= 26169 1
+ 1 25647
+ 26112 26176
+ 5 25664
+ 26115 26178
= 26179 1
+ 25842 26176
+ 51 26181
+ 25846 26178
+ 51 26183
= 26184 231
= 26183 1
+ 25638 26176
+ 1 26187
+ 786 26178
+ 5 26189
= 26190 8
spec 25875 25647 25876
refl 26188
law 26193
subst 26191 26187 25851 26192 26194
spec 25882 26176 25883
subst 26186 26188 26118 26195 26196
refl 26182
law 26198
subst 26185 26181 26118 26197 26199
spec 26161 26176 26162
subst 26180 26182 26119 26200 26201
* 1 26112
+ 26165 26203
* 5 26115
+ 26168 26205
= 26206 1
+ 26112 26203
+ 26115 26205
= 26209 26159
= 26205 1
+ 52 25924
+ 12810 25926
= 26213 1
+ 1 25924
+ 5 25926
= 26216 8
refl 26215
law 26218
subst 26217 25924 25647 25933 26219
+ 1 25926
= 26213 26221
refl 26212
law 26223
subst 26222 52 1 12813 26224
subst 26214 26215 26176 26220 26225
spec 22485 25842 22486
subst 26211 26212 26176 26226 26227
refl 26208
law 26229
subst 26210 26203 26176 26228 26230
+ 1 26205
= 26206 26232
= 26168 1
+ 24428 25965
+ 24428 25967
= 26236 1
+ 51 25965
+ 51 25967
= 26239 231
refl 26238
law 26241
subst 26240 25965 25842 25994 26242
= 26236 25998
refl 26235
law 26245
subst 26244 24428 51 24443 26246
subst 26237 26238 26112 26243 26247
spec 24450 25842 24451
subst 26234 26235 26112 26248 26249
refl 26204
law 26251
subst 26233 26165 26112 26250 26252
subst 26207 26208 26177 26231 26253
spec 15196 26112 26021
subst 26175 26204 26177 26254 26255
subst 26175 26177 26119 26202 26256
refl 26172
law 26258
subst 26174 26166 26119 26257 26259
+ 1 26169
= 26170 26261
refl 26167
law 26263
subst 26262 26165 26112 26250 26264
subst 26171 26172 26120 26260 26265
* 26114 1
+ 55 15194
= 26267 26268
spec 15197 231 15198
spec 26269 26112 26270
subst 26117 26167 26120 26266 26271
subst 26117 26120 25654 26164 26272
* 193 1
s 26274
* 26111 26275
* 26114 25644
= 26277 26267
= 25644 1
+ 25842 51
+ 25846 51
= 26281 1
+ 51 25638
+ 1 26283
spec 23810 25638 23812
+ 25638 51
+ 1 26286
+ 786 51
+ 5 26288
= 26289 8
= 25709 26046
spec 15 25638 3362
spec 26291 51 26292
refl 26287
law 26294
subst 26290 26286 26283 26293 26295
spec 25882 51 25883
subst 26282 26287 26284 26296 26297
subst 26282 26284 26112 26285 26298
s 25842
= 1 26281
+ 25842 0
s 26302
+ 25846 0
s 26304
= 26305 193
add0 25842
law 26307
refl 26303
law 26309
subst 26306 26302 25842 26308 26310
addS 25842 0
law 26312
subst 26282 26303 26300 26311 26313
refl 26280
law 26315
subst 26301 26280 26300 26314 26316
= 25644 193
= 25643 1
* 231 1
* 14836 5
= 26321 1
+ 55 25638
+ 291 786
= 26324 26046
refl 26323
law 26326
subst 26325 55 1 16974 26327
spec 15196 1 26021
subst 26322 26323 25842 26328 26329
= 25643 64
refl 26274
law 26332
subst 26331 193 231 24910 26333
subst 26319 26320 25842 26330 26334
refl 26275
law 26336
subst 26318 26274 25842 26335 26337
subst 26279 26300 26280 26317 26338
subst 26279 26280 26112 26299 26339
refl 26276
law 26341
subst 26278 26275 26112 26340 26342
* 1 25644
= 25645 26344
s 193
= 19649 1
+ 231 51
+ 14836 51
= 26349 1
+ 51 24891
+ 51 24863
= 26352 231
refl 26351
law 26354
subst 26353 24891 231 24893 26355
spec 14839 51 24887
subst 26350 26351 26111 26356 26357
s 231
= 1 26349
+ 231 0
s 26361
+ 14836 0
s 26363
= 26364 193
add0 231
law 26366
refl 26362
law 26368
subst 26365 26361 231 26367 26369
addS 231 0
law 26371
subst 26350 26362 26359 26370 26372
refl 26348
law 26374
subst 26360 26348 26359 26373 26375
= 19649 193
refl 26346
law 26378
subst 26377 193 231 24910 26379
subst 26347 26359 26348 26376 26380
subst 26347 26348 26111 26358 26381
* 26346 26275
refl 26383
law 26384
subst 26345 26346 26111 26382 26385
subst 25646 26276 26113 26343 26386
subst 25646 26113 25654 26273 26387
subst 25646 25654 25657 26110 26388
subst 25641 193 5 25642 26389
mp 25634 25635 26390
intro 26391
mp 25631 3362 26392
intro 26393
gen 26394
mp 196 25625 26395
intro 26396
dne 26397
intro 26398
gen 26399
mp 794 25623 26400
intro 26401
spec 12868 1 12869
mp 730 26403 3362
mp 10536 26404 10578
intro 26405
mp 192 10590 26406
intro 26407
gen 26408
mp 785 26402 26409
intro 26410
imp 11444 769
imp 730 26412
all 26413
imp 26414 773
imp 26415 89
imp 26416 89
imp 730 26417
imp 26418 89
imp 26419 89
all 26420
imp 26421 89
imp 781 26422
all 26423
imp 10509 769
imp 730 26425
all 26426
imp 26427 200
imp 26428 89
imp 26429 89
imp 730 26430
imp 26431 89
imp 26432 89
all 26433
imp 26434 89
ind 781
= 59 168
imp 26437 89
all 26438
imp 26439 89
imp 10509 26440
imp 730 26441
all 26442
imp 102 89
imp 26443 26444
imp 26445 89
imp 26446 89
imp 235 26447
imp 26448 89
spec 26433 193 3362
mp 235 3362 24832
= 231 0
imp 26452 89
all 26453
imp 26454 89
spec 181 0 3362
imp 108 730
imp 726 26457
all 26458
spec 125 51 3362
spec 26459 1 26460
spec 26458 0 26461
mp 730 26462 3362
mp 10509 26463 3362
mp 26455 26456 26464
intro 26465
dne 26466
intro 26467
intro 26468
gen 26469
mp 26443 3362 26470
mp 102 26471 21102
intro 26472
mp 26446 26451 26473
intro 26474
mp 26449 26450 26475
intro 26476
mp 26435 26436 26477
= 8 440
imp 26479 89
all 26480
imp 26481 89
imp 26482 769
imp 730 26483
all 26484
imp 1061 89
imp 26485 26486
imp 26487 89
imp 26488 89
imp 730 26489
imp 26490 89
imp 26491 89
all 26492
imp 26493 89
* 5 168
= 231 26495
imp 26496 89
all 26497
imp 26498 89
* 17 237
= 59 26500
imp 26501 89
all 26502
imp 26503 89
imp 11444 26504
imp 730 26505
all 26506
= 113 26495
imp 26508 89
all 26509
imp 26510 89
imp 26511 89
imp 26507 26512
imp 26513 89
imp 26514 89
imp 26499 26515
imp 26516 89
spec 26492 26088 3362
= 231 168
imp 26519 89
all 26520
imp 26521 89
spec 737 1 3362
spec 736 6 26523
mp 730 26524 3362
spec 235 5 3362
mp 26522 26525 26526
mp 26499 3362 26527
= 1 168
imp 26529 89
= 70 112
imp 26531 89
all 26532
imp 26533 89
= 70 148
imp 26535 89
all 26536
imp 26537 89
imp 26534 26538
spec 750 1 3362
spec 749 5 26540
spec 26539 168 26541
imp 810 862
imp 730 26543
spec 26544 1 3362
mp 730 26545 3362
spec 752 17 9729
spec 209 168 9727
mp 11444 26548 3362
mp 26530 26549 3362
mp 241 26547 26550
mp 765 26546 26551
mp 769 26542 26552
mp 26504 3362 26553
intro 26554
= 64 26495
spec 26502 5 3362
= 16535 26500
subst 3888 1 168 3362 4022
* 1 237
= 242 26560
spec 66 168 3362
spec 26561 5 26562
subst 26558 168 1 26559 26563
mp 26556 26557 26564
intro 26565
mp 26504 3362 26566
intro 26567
mp 26530 26555 26568
intro 26569
dne 26570
intro 26571
intro 26572
gen 26573
mp 26507 3362 26574
= 8 26495
imp 26576 89
all 26577
imp 26578 89
spec 20320 1 20321
spec 21929 26088 26580
mp 121 26581 3362
spec 760 1 3362
spec 759 6 26583
mp 26522 26584 26526
mp 26579 26582 26585
mp 26511 26575 26586
intro 26587
mp 26514 26528 26588
intro 26589
mp 26517 26518 26590
intro 26591
intro 26592
mp 121 3362 3362
intro 26594
intro 26595
mp 774 3362 26596
intro 26597
dne 26598
mp 121 26593 26599
intro 26600
mp 772 3362 3362
intro 26602
intro 26603
mp 774 3362 26604
intro 26605
dne 26606
mp 772 26601 26607
intro 26608
mp 775 3362 3362
intro 26610
intro 26611
mp 777 3362 26612
intro 26613
dne 26614
mp 775 26609 26615
intro 26616
mp 777 3362 20491
intro 26618
dne 26619
mp 730 26617 26620
intro 26621
mp 778 26622 3362
mp 26494 3362 26623
intro 26624
gen 26625
mp 780 3362 26626
intro 26627
dne 26628
intro 26629
gen 26630
mp 26424 26478 26631
gen 26632
mp 783 26411 26633
intro 26634
+ 22425 1
= 26636 69
imp 26637 89
all 26638
imp 26639 89
= 25 22425
imp 26641 89
all 26642
imp 26643 89
= 113 23195
imp 26645 89
all 26646
imp 26647 89
+ 23195 1
= 26649 5
imp 26650 89
all 26651
imp 26652 89
imp 26653 121
imp 26648 26654
spec 21930 12810 21931
spec 26655 59 26656
= 5 12810
spec 21782 12810 21783
= 1 22425
refl 12810
law 26661
subst 26660 12810 5 22443 26662
mp 26658 26659 26663
mp 26644 26657 26664
= 26649 148
imp 26666 89
all 26667
imp 26668 89
imp 730 26669
imp 12124 26670
= 147 23205
imp 26672 89
all 26673
imp 26674 89
imp 108 26675
imp 12180 26676
all 26677
= 352 112
imp 26679 89
all 26680
imp 26681 89
+ 12976 1
= 26683 148
imp 26684 89
all 26685
imp 26686 89
imp 108 26687
imp 26682 26688
all 26689
all 26690
spec 157 5 3362
spec 26691 5 26692
spec 26678 51 26693
spec 26671 1 26694
mp 12542 26695 20524
mp 730 26696 3362
mp 26640 26665 26697
intro 26698
gen 26699
gen 26700
mp 761 26635 26701
intro 26702
+ 24865 1
= 26704 24863
imp 26705 89
all 26706
imp 26707 89
= 15269 18
imp 26709 89
all 26710
imp 26711 89
imp 26712 21927
all 26713
spec 166 5 3362
spec 26714 1 26715
spec 164 51 26716
= 169 24863
imp 26718 89
all 26719
imp 26720 89
= 26704 168
imp 26722 89
all 26723
imp 26724 89
+ 23338 1
= 26726 237
imp 26727 89
all 26728
imp 26729 89
= 26726 5
imp 26731 89
all 26732
imp 26733 89
imp 8276 26734
imp 26730 26735
+ 22579 1
= 26737 17
imp 26738 89
all 26739
imp 26740 89
= 26737 5
imp 26742 89
all 26743
imp 26744 89
imp 108 26745
imp 26741 26746
all 26747
spec 125 24863 3362
spec 26748 6 26749
spec 26736 24891 26750
= 24863 6
imp 24867 26734
spec 110 24863 3362
spec 26753 6 26754
refl 6
law 26756
subst 26529 6 14836 24880 26757
subst 24867 14836 6 26758 24864
mp 26752 26755 26759
mp 26725 26751 26760
= 7 24863
imp 26762 89
all 26763
imp 26764 89
= 477 168
imp 26766 89
all 26767
imp 26768 89
imp 186 8276
imp 26769 26770
spec 18429 193 18430
spec 26771 24891 26772
mp 173 26773 3362
= 193 24891
imp 24890 186
spec 110 193 3362
spec 26776 24891 26777
subst 24894 24891 231 24893 24908
subst 24890 231 24891 26779 24910
mp 26775 26778 26780
mp 26765 26774 26781
mp 26721 26761 26782
mp 26708 26717 26783
intro 26784
gen 26785
gen 26786
mp 754 26703 26787
intro 26788
= 16271 795
imp 26790 89
all 26791
imp 26792 89
* 112 64
= 26794 69
spec 26791 64 3362
* 127 12971
= 26797 1
* 739 5
* 23205 17
= 26800 16535
refl 26799
law 26802
subst 26801 739 17 3362 26803
= 1 26800
spec 16256 1 16257
spec 23240 5 26806
subst 26805 26799 26794 26807 26803
subst 26798 26799 69 26804 26808
mp 26795 26796 26809
intro 26810
mp 26793 3362 26811
intro 26812
gen 26813
mp 742 3362 26814
intro 26815
dne 26816
intro 26817
gen 26818
gen 26819
gen 26820
mp 751 26789 26821
intro 26822
+ 24428 1
= 26824 69
imp 26825 89
all 26826
imp 26827 89
= 231 24428
imp 26829 89
all 26830
imp 26831 89
= 26824 5
imp 26833 89
all 26834
imp 26835 89
imp 26836 730
imp 26832 26837
spec 26459 24428 26460
spec 26838 59 26839
= 51 24428
= 51 1
imp 26842 730
spec 110 51 3362
spec 26843 24428 26844
= 1 24428
refl 24428
law 26847
subst 26846 24428 51 24443 26848
mp 26841 26845 26849
mp 26832 26840 26850
= 26824 148
imp 26852 89
all 26853
imp 26854 89
imp 730 26855
imp 924 26856
= 21986 23205
imp 26858 89
all 26859
imp 26860 89
imp 108 26861
imp 806 26862
all 26863
spec 22001 5 22002
spec 26864 51 26865
spec 26857 1 26866
mp 726 26867 3362
mp 730 26868 3362
mp 26828 26851 26869
intro 26870
intro 26871
gen 26872
gen 26873
mp 738 26823 26874
intro 26875
= 51 366
imp 26877 89
all 26878
imp 26879 89
imp 26880 89
imp 365 26881
imp 26882 89
= 51 272
imp 26884 89
all 26885
imp 26886 89
imp 26887 89
imp 261 26888
imp 26889 89
= 51 390
imp 26891 89
all 26892
imp 26893 89
imp 26894 89
imp 388 26895
imp 26896 89
imp 26890 26897
imp 707 26898
all 26899
all 26900
imp 26883 89
imp 26901 26902
imp 26903 89
imp 26904 89
imp 26883 26905
imp 26906 89
imp 26907 89
all 26908
imp 26909 89
spec 720 51 3362
s 24428
= 361 26912
imp 26913 89
all 26914
imp 26915 89
* 1 26912
+ 26917 51
= 51 26918
imp 26919 89
all 26920
imp 26921 89
imp 26922 89
imp 26916 26923
imp 26924 89
* 168 51
s 26926
= 7 26927
imp 26928 89
all 26929
imp 26930 89
* 1 26927
+ 26932 5
= 51 26933
imp 26934 89
all 26935
imp 26936 89
imp 26937 89
imp 26931 26938
imp 26939 89
* 382 51
s 26941
= 381 26942
imp 26943 89
all 26944
imp 26945 89
* 1 26942
+ 26947 379
= 51 26948
imp 26949 89
all 26950
imp 26951 89
imp 26952 89
imp 26946 26953
imp 26954 89
imp 26940 26955
imp 707 26956
all 26957
all 26958
imp 26925 89
imp 26959 26960
imp 26961 89
imp 26962 89
imp 26925 26963
imp 26964 89
spec 26908 51 3362
+ 360 0
= 26967 26912
spec 26914 0 3362
= 26967 1
+ 51 51
= 1 26912
= 26912 1
= 1 26971
= 26971 1
+ 51 0
s 26976
= 26977 193
refl 26977
law 26979
subst 26978 26976 51 12396 26980
addS 51 0
law 26982
subst 26975 26977 360 26981 26983
refl 26971
law 26985
subst 26974 26971 360 26984 26986
= 26912 193
refl 26912
law 26989
subst 26988 24428 51 24443 26990
subst 26973 360 26971 26987 26991
subst 26972 26912 26971 26992 26990
+ 26971 0
add0 26971
law 26995
= 26967 24896
refl 26967
law 26998
subst 26997 360 26971 26987 26999
subst 26970 26994 26971 26996 27000
subst 26970 26971 26912 26993 27001
mp 26968 26969 27002
intro 27003
mp 26916 3362 27004
* 0 26912
+ 27006 51
= 51 27007
spec 26920 0 3362
= 1 27007
= 27007 1
+ 0 51
spec 3 51 3362
= 27007 24891
= 27006 1
* 0 26971
spec 49 26971 3362
= 27006 48
refl 27006
law 27019
subst 27018 26912 26971 26992 27020
subst 27015 27016 0 27017 27021
refl 27007
law 27023
subst 27014 27006 0 27022 27024
subst 27011 27012 51 27013 27025
subst 27010 27007 51 27026 27024
mp 27008 27009 27027
intro 27028
mp 26922 27005 27029
intro 27030
mp 26925 3362 27031
mp 26959 3362 20574
mp 26925 27033 27031
intro 27034
mp 26962 27032 27035
intro 27036
mp 26965 26966 27037
intro 27038
mp 26910 26911 27039
intro 27040
mp 722 26876 27041
intro 27042
intro 10545
mp 598 3362 27044
spec 18429 1 18430
spec 8278 5 27046
mp 186 27047 3362
mp 204 27048 3362
mp 12537 20560 27049
intro 27050
dne 27051
intro 27052
mp 697 27045 27053
intro 27054
intro 27055
gen 27056
gen 27057
mp 703 27043 27058
intro 27059
= 0 298
imp 27061 89
all 27062
imp 27063 89
imp 27064 89
imp 296 27065
imp 27066 89
= 0 318
imp 27068 89
all 27069
imp 27070 89
imp 27071 89
imp 315 27072
imp 27073 89
= 169 24948
imp 27075 89
all 27076
imp 27077 89
* 1 24948
+ 27079 17
= 327 27080
imp 27081 89
all 27082
imp 27083 89
imp 27084 89
imp 27078 27085
imp 27086 89
imp 11051 191
imp 1351 515
imp 27089 89
imp 27090 89
imp 11057 27091
imp 27092 89
imp 27093 89
all 27094
imp 27095 89
imp 27096 89
all 27097
imp 27098 89
imp 27099 89
all 27100
imp 27101 89
imp 27102 89
all 27103
imp 27104 89
imp 11056 27105
imp 27106 89
imp 27088 27107
imp 27108 89
imp 27109 538
imp 27110 89
imp 27111 89
imp 27087 27112
imp 27113 89
imp 27114 89
all 27115
imp 27116 89
imp 27117 89
all 27118
imp 27119 89
= 0 560
imp 27121 89
all 27122
imp 27123 89
imp 27124 89
imp 558 27125
imp 27126 89
imp 27127 89
imp 27120 27128
imp 27129 89
imp 27130 89
imp 27074 27131
imp 27132 89
imp 27133 89
all 27134
imp 27135 89
imp 27136 89
all 27137
imp 27138 89
imp 309 27139
all 27140
imp 27141 89
imp 27067 27142
imp 27143 89
imp 27144 89
imp 27067 27145
imp 27146 89
imp 27147 89
all 27148
imp 27149 89
spec 591 0 3362
* 51 0
s 27152
= 231 27153
imp 27154 89
all 27155
imp 27156 89
* 1 27153
+ 27158 0
= 0 27159
imp 27160 89
all 27161
imp 27162 89
imp 27163 89
imp 27157 27164
imp 27165 89
* 237 0
s 27167
= 169 27168
imp 27169 89
all 27170
imp 27171 89
* 1 27168
+ 27173 17
= 0 27174
imp 27175 89
all 27176
imp 27177 89
imp 27178 89
imp 27172 27179
imp 27180 89
* 552 0
s 27182
= 551 27183
imp 27184 89
all 27185
imp 27186 89
* 1 27183
+ 27188 18
= 0 27189
imp 27190 89
all 27191
imp 27192 89
imp 27193 89
imp 27187 27194
imp 27195 89
imp 27196 89
imp 2490 27197
imp 27198 89
imp 27199 89
imp 27181 27200
imp 27201 89
imp 27202 89
all 27203
imp 27204 89
imp 27205 89
all 27206
imp 27207 89
imp 309 27208
all 27209
imp 27210 89
imp 27166 27211
imp 27212 89
imp 27213 89
imp 27166 27214
imp 27215 89
spec 27148 0 3362
spec 235 27152 3362
mp 27157 3362 27218
* 0 27153
+ 27220 0
= 0 27221
spec 27161 0 3362
= 1 27221
= 27221 1
= 27221 24896
= 27220 1
* 0 51
spec 49 51 3362
= 27220 48
= 27153 193
mul0 51
law 27232
refl 27153
law 27234
subst 27231 27152 0 27233 27235
refl 27220
law 27237
subst 27230 27153 51 27236 27238
subst 27227 27228 0 27229 27239
refl 27221
law 27241
subst 27226 27220 0 27240 27242
subst 27225 5963 0 5968 27243
subst 27224 27221 0 27244 27242
mp 27222 27223 27245
intro 27246
mp 27163 27219 27247
intro 27248
mp 27166 3362 27249
mp 27210 27250 23954
intro 27251
mp 27213 27250 27252
intro 27253
mp 27216 27217 27254
intro 27255
mp 27150 27151 27256
intro 27257
gen 27258
gen 27259
gen 27260
mp 596 27060 27261
intro 27262
imp 270 89
all 27264
= 21120 17
imp 27266 89
all 27267
imp 27268 89
imp 27269 89
imp 1042 27270
imp 27271 89
imp 27272 89
all 27273
imp 27274 89
* 193 5
spec 254 27276 3362
spec 27275 17 27277
imp 1050 89
all 27279
imp 27280 89
spec 27279 1 3362
imp 21127 1050
* 827 1
+ 27284 5
= 27285 478
imp 27286 89
all 27287
imp 27288 89
imp 27289 89
imp 3223 27290
imp 27291 89
imp 27292 3232
all 27293
= 263 642
imp 27295 89
all 27296
imp 27297 89
imp 27298 89
imp 261 27299
imp 27300 89
imp 27301 10262
all 27302
all 27303
spec 283 112 3362
spec 27304 17 27305
spec 27294 5 27306
spec 27283 1 27307
mp 270 27308 3362
mp 279 27282 27309
intro 27310
mp 27281 3362 27311
intro 27312
gen 27313
mp 27265 27278 27314
intro 27315
dne 27316
gen 27317
gen 27318
gen 27319
mp 290 27263 27320
intro 27321
mp 269 3362 21243
intro 27323
dne 27324
mp 261 3362 27325
mp 267 3362 3362
intro 27327
intro 27328
mp 269 3362 27329
intro 27330
dne 27331
spec 320 1 3362
= 1 21256
subst 27334 263 127 3362 21264
subst 4185 263 272 21265 27335
mp 273 27333 27336
intro 27337
mp 322 3362 27338
intro 27339
gen 27340
mp 266 27332 27341
intro 27342
dne 27343
mp 276 27326 27344
intro 27345
intro 27346
gen 27347
gen 27348
gen 27349
gen 27350
mp 284 27322 27351
intro 27352
= 243 168
imp 27354 89
all 27355
imp 27356 89
imp 27357 89
imp 241 27358
imp 27359 89
imp 27360 89
all 27361
imp 27362 89
imp 253 27363
all 27364
= 7 168
imp 27366 89
all 27367
imp 27368 89
+ 1602 5
= 27370 0
imp 27371 89
all 27372
imp 27373 89
imp 27374 89
imp 27369 27375
imp 27376 89
imp 27377 89
all 27378
imp 27379 89
ind 253
+ 58 0
= 27382 0
imp 27383 89
all 27384
imp 27385 89
imp 27386 89
imp 235 27387
imp 27388 89
spec 27378 0 3362
* 193 0
+ 27391 0
= 27392 0
spec 27384 0 3362
* 6 0
+ 27395 0
= 27396 1
mul0 193
law 27398
add0 27391
law 27400
subst 27397 27391 0 27399 27401
mp 27393 27394 27402
intro 27403
mp 27386 26451 27404
intro 27405
mp 27389 27390 27406
intro 27407
mp 27380 27381 27408
+ 997 5
= 27410 237
imp 27411 89
all 27412
imp 27413 89
imp 27414 89
imp 12388 27415
imp 27416 89
imp 27417 89
all 27418
imp 27419 89
mp 247 3362 3362
intro 27421
intro 27422
mp 249 3362 27423
intro 27424
dne 27425
+ 13954 5
= 27427 440
imp 27428 89
all 27429
imp 27430 89
imp 27431 89
imp 2667 27432
imp 27433 89
imp 27434 89
all 27435
imp 27436 89
= 6 237
imp 27438 89
= 11376 440
imp 27440 89
all 27441
imp 27442 89
+ 997 168
= 27444 237
imp 27445 89
all 27446
imp 27447 89
imp 27448 89
imp 27443 27449
imp 27450 89
spec 27435 6 3362
imp 24862 89
imp 27453 11439
imp 8276 27454
spec 210 6 3362
spec 27455 237 27456
mp 20530 27457 3362
mp 27439 27458 3362
mp 27443 3362 27459
+ 242 6
= 27461 168
spec 27446 1 3362
+ 994 168
= 27464 1
s 243
s 21286
= 27467 193
refl 27466
law 27469
subst 27468 243 17 3362 27470
addS 242 5
law 27472
subst 27465 27466 168 27471 27473
mp 27462 27463 27474
intro 27475
mp 27448 27460 27476
intro 27477
mp 27451 27452 27478
intro 27479
mp 27437 3362 27480
intro 27481
+ 997 0
= 27483 237
imp 27484 89
all 27485
imp 27486 89
imp 27487 89
imp 13819 27488
imp 27489 89
spec 27435 0 3362
spec 235 112 3362
mp 13819 3362 27492
* 237 193
+ 27494 0
= 27495 168
spec 27485 193 3362
+ 21689 0
= 27498 1
+ 242 237
= 21534 1
+ 64 1
+ 64 168
= 27502 27503
= 1 440
subst 26529 6 237 3362 26757
refl 237
law 27507
subst 27505 237 6 27506 27508
+ 58 6
refl 27510
law 27511
subst 27504 6 237 27509 27512
subst 27501 27461 168 27474 27513
mulS 237 1
law 27515
add0 27494
law 27517
subst 27499 27494 27500 27516 27518
subst 27499 27500 168 27514 27519
mp 27496 27497 27520
intro 27521
mp 27487 27493 27522
intro 27523
mp 27490 27491 27524
intro 27525
mp 27437 3362 27526
intro 27527
mp 27439 27482 27528
intro 27529
dne 27530
mp 27437 3362 27531
intro 27532
gen 27533
mp 246 27426 27534
intro 27535
dne 27536
intro 27537
mp 249 3362 21425
intro 27539
dne 27540
mp 241 27538 27541
mp 27420 3362 27542
intro 27543
gen 27544
mp 252 3362 27545
intro 27546
dne 27547
intro 27548
gen 27549
mp 27365 27409 27550
gen 27551
mp 255 27353 27552
intro 27553
imp 97 235
spec 175 0 3362
spec 27555 1 27556
mp 97 27557 10542
gen 27558
mp 236 27554 27559
intro 27560
imp 117 89
= 221 220
* 112 193
= 220 27564
imp 27565 11484
imp 1954 27566
= 27564 221
imp 27568 5791
imp 21927 27569
all 27570
spec 226 5 3362
spec 27571 17 27572
spec 27567 1 27573
imp 26486 810
spec 206 17 3362
spec 27575 5 27576
mp 27562 27577 3362
mp 821 27574 27578
* 112 6
= 1 27580
refl 220
law 27582
subst 27581 220 221 3362 27583
mp 27563 27579 27584
subst 5103 5 17 27585 5179
mp 37 3362 27586
intro 27587
= 27564 220
imp 27589 5864
imp 132 27590
* 127 193
= 27592 221
= 127 5
imp 27593 27594
imp 20317 27595
all 27596
spec 226 17 3362
spec 27597 5 27598
spec 27591 1 27599
mp 117 27600 3362
mp 222 27601 3362
mp 37 3362 27602
intro 27603
mp 27562 27588 27604
intro 27605
dne 27606
intro 27607
gen 27608
gen 27609
gen 27610
mp 230 27561 27611
intro 27612
= 26088 0
= 127 128
= 1 12637
refl 12580
law 27617
subst 27616 12580 112 23345 27618
subst 27615 0 1 10578 27619
subst 3882 113 17 3362 27620
intro 27621
= 27502 0
= 16524 0
imp 27624 191
spec 218 64 3362
spec 27625 1 27626
+ 12971 5
= 27628 1
= 1 26495
mulS 1 5
law 27631
refl 26088
law 27633
subst 27630 26088 27502 27632 27634
subst 27629 26088 0 3362 27635
mp 27623 27627 27636
mp 191 27622 27637
intro 27638
+ 27580 26088
+ 27580 0
= 27640 27641
+ 1 26495
= 27643 24896
= 26495 0
imp 27644 27645
+ 1 26500
= 27647 13
= 26500 5
imp 27648 27649
all 27650
spec 46 26088 3362
spec 27651 0 27652
spec 27646 27580 27653
* 127 168
+ 27655 26495
= 27656 1
* 113 6
* 15268 168
= 27659 1
* 17 6
* 112 168
= 27662 1
+ 27655 0
= 1 27664
add0 27580
law 27666
refl 27641
law 27668
subst 27665 27641 27580 27667 27669
= 1 27655
refl 27580
law 27672
subst 27671 27580 27661 3362 27673
subst 27663 27580 27641 27670 27674
* 1 168
= 27659 27676
refl 27658
law 27678
subst 27677 113 17 3362 27679
subst 27660 27661 27641 27675 27680
+ 15758 112
+ 64 27682
+ 1 27683
= 1 27659
* 20327 14836
+ 5 127
* 27687 24847
= 27688 1
+ 1 64
+ 27690 27682
+ 25122 1
+ 5 16524
= 27692 27693
spec 22 64 22372
spec 27694 27682 27695
* 1 14836
* 112 14836
+ 27697 27698
* 5 24847
* 127 24847
+ 27700 27701
= 27702 1
+ 27690 27698
+ 25122 27701
= 27705 27692
= 27701 1
+ 112 15758
spec 22797 15758 22798
+ 23195 148
* 127 51
+ 27711 146
= 27712 1
+ 112 148
+ 127 146
= 27715 128
refl 27714
law 27717
subst 27716 148 15758 23715 27718
= 27712 25432
spec 53 112 3362
refl 27710
law 27722
subst 27720 23195 112 27721 27723
subst 27713 27714 27708 27719 27724
* 127 231
+ 27711 16271
= 27726 27727
spec 25200 51 25201
spec 27728 5 27729
subst 27707 27710 27708 27725 27730
subst 27707 27708 27682 27709 27731
refl 27704
law 27733
subst 27706 27698 27682 27732 27734
+ 1 27701
= 27702 27736
= 27700 1
+ 52 64
+ 12810 12971
+ 1 12971
= 27740 27741
refl 27739
law 27743
subst 27742 52 1 12813 27744
spec 22485 5 22486
subst 27738 27739 27690 27745 27746
refl 27699
law 27748
subst 27737 27697 27690 27747 27749
subst 27703 27704 27691 27735 27750
* 27687 1
+ 59 16271
= 27752 27753
spec 79 112 22496
spec 27754 14836 27755
subst 27689 27699 27691 27751 27756
subst 27689 27691 27684 27696 27757
* 20327 6
* 27687 168
= 27760 27752
refl 27759
law 27762
subst 27761 6 14836 24880 27763
spec 22797 1 22798
subst 27677 113 20327 27765 27679
subst 27660 27759 27686 27764 27766
subst 27660 27686 27684 27758 27767
subst 27685 27658 27684 27768 27679
+ 27682 27690
+ 15804 127
+ 27771 25122
= 27772 1
+ 64 112
+ 1 27774
+ 15758 27775
+ 12971 127
+ 5 27777
+ 15804 27778
= 27779 1
+ 15758 27774
+ 1 27781
+ 15804 27777
+ 5 27783
= 27784 8
+ 15804 16524
+ 12971 24306
= 27786 27787
spec 25324 64 25325
spec 27788 112 27789
refl 27782
law 27791
subst 27785 27781 27683 27790 27792
spec 25324 1 25325
spec 24308 27774 27794
subst 27780 27782 27684 27793 27795
+ 112 27690
+ 15758 27797
+ 127 25122
+ 15804 27799
= 27800 24306
= 27799 1
+ 112 64
+ 1 27803
+ 127 12971
+ 5 27805
= 27806 8
spec 22797 64 22798
refl 27804
law 27809
subst 27807 27803 27774 27808 27810
spec 22818 64 22819
subst 27802 27804 27775 27811 27812
refl 27798
law 27814
subst 27801 27797 27775 27813 27815
+ 27771 1
+ 15804 128
= 27817 27818
+ 15760 5
+ 27820 1
= 27821 25320
all 27822
spec 23 15758 3362
spec 27823 112 27824
spec 27819 27690 27825
subst 27773 27798 27776 27816 27826
subst 27773 27776 27684 27796 27827
+ 27682 26088
+ 27771 26495
= 27830 27817
= 26495 1
= 26495 59
subst 27833 6 14836 24880 27634
subst 27832 27697 27690 27747 27834
refl 27829
law 27836
subst 27831 26088 27690 27835 27837
= 27656 27643
= 27655 1
= 27655 16271
subst 27841 6 14836 24880 27673
subst 27840 27698 27682 27732 27842
refl 27640
law 27844
subst 27839 27580 27682 27843 27845
subst 27657 27829 27770 27838 27846
subst 27657 27770 27684 27828 27847
subst 27657 27684 27658 27769 27848
subst 27657 27658 27641 27681 27849
mp 27642 27654 27850
mp 27614 27639 27851
mp 5864 3362 27852
intro 27853
gen 27854
mp 116 3362 27855
intro 27856
dne 27857
intro 27858
intro 27859
gen 27860
gen 27861
gen 27862
mp 227 27613 27863
intro 27864
+ 5 193
= 27866 0
= 193 0
imp 27867 27868
imp 217 27869
all 27870
= 24896 0
imp 27872 597
ind 217
mp 27873 27874 27044
= 9 0
nz 8
law 27877
= 550 1
+ 17 6
= 1 27880
addS 5 1
law 27882
refl 27866
law 27884
subst 27881 27866 9 27883 27885
subst 27879 27866 0 3362 27886
mp 27876 27878 27887
intro 27888
dne 27889
intro 27890
intro 27891
gen 27892
mp 27871 27875 27893
gen 27894
mp 219 27865 27895
intro 27896
spec 19630 1 19631
mp 108 27898 3362
mp 187 27899 3362
mp 186 27047 27900
mp 204 27901 3362
mp 12537 20560 27902
intro 27903
dne 27904
intro 27905
intro 27906
gen 27907
gen 27908
mp 215 27897 27909
intro 27910
spec 1947 1 3362
= 11581 1
= 1 133
refl 135
law 27915
subst 27914 135 17 3362 27916
subst 4024 17 135 27917 4647
= 11581 128
+ 51 20327
+ 112 193
+ 127 6
= 1 27922
= 27922 1
+ 112 231
+ 127 14836
= 27926 1
+ 51 113
+ 51 15268
= 27929 231
refl 27928
law 27931
subst 27930 113 20327 27765 27932
+ 127 231
+ 51 128
= 27934 27935
spec 22809 51 22810
spec 27936 1 27937
subst 27927 27928 27920 27933 27938
= 27922 128
refl 27921
law 27941
subst 27940 193 231 24910 27942
subst 27924 27925 27920 27939 27943
subst 27923 27921 27920 27944 27942
+ 23150 1
+ 22558 5
= 27947 1
+ 22558 1
= 27949 27935
spec 14840 112 14841
spec 27950 1 27951
subst 27948 27928 27920 27933 27952
= 11581 13
refl 477
law 27955
subst 27954 237 23150 23355 27956
subst 27913 27946 27920 27953 27957
subst 27913 27920 27921 27945 27958
subst 27919 193 5 25642 27959
subst 27913 135 17 27918 27960
mp 1912 27912 27961
intro 27962
mp 1949 3362 27963
intro 27964
gen 27965
mp 196 10591 27966
intro 27967
dne 27968
mp 1915 3362 27969
intro 27970
= 112 113
= 1 12580
refl 12572
law 27974
subst 27973 12572 17 25270 27975
subst 27972 0 1 10578 27976
subst 5794 25 5 3362 27977
mp 37 3362 27978
intro 27979
dne 27980
mp 1915 3362 27981
intro 27982
mp 192 27971 27983
intro 27984
dne 27985
mp 1915 3362 27986
intro 27987
gen 27988
mp 107 3362 27989
intro 27990
dne 27991
intro 27992
intro 27993
gen 27994
gen 27995
mp 211 27911 27996
intro 27997
imp 1513 11385
all 27999
imp 206 28000
all 28001
imp 97 89
imp 28003 10509
all 28004
ind 206
mp 97 3362 10542
intro 28007
dne 28008
intro 28009
gen 28010
mp 28005 28006 28011
spec 175 1 3362
spec 174 17 28013
spec 27575 1 3362
= 441 6
imp 28016 89
all 28017
imp 28018 89
imp 1061 28019
spec 175 17 3362
spec 28020 1 28021
mp 121 28022 3362
subst 9658 193 5 25642 28023
mp 1915 3362 28024
intro 28025
mp 773 28015 28026
mp 765 28014 28027
subst 26482 193 5 25642 28028
mp 10397 3362 28029
intro 28030
gen 28031
mp 196 10591 28032
intro 28033
dne 28034
mp 11385 3362 28035
intro 28036
spec 97 6 3362
subst 11444 0 1 10578 28038
mp 11385 3362 28039
intro 28040
mp 192 28037 28041
intro 28042
dne 28043
intro 28044
gen 28045
intro 28046
gen 28047
mp 28002 28012 28048
mp 207 27998 28049
intro 28050
imp 27868 89
= 6 193
imp 28053 89
all 28054
imp 28055 89
imp 28052 28056
imp 198 28057
all 28058
imp 597 89
= 0 193
imp 28061 89
all 28062
imp 28063 89
imp 28060 28064
ind 198
mp 597 3362 10545
intro 28067
dne 28068
intro 28069
mp 28065 28066 28070
= 193 193
spec 28054 1 3362
refl 193
law 28074
mp 28072 28073 28075
intro 28076
intro 28077
intro 28078
gen 28079
mp 28059 28071 28080
mp 199 28051 28081
intro 28082
spec 110 1 3362
spec 109 5 28084
subst 5103 5 1 3362 5179
mp 3888 28085 28086
mp 204 27048 28087
mp 12537 20560 28088
intro 28089
intro 28090
gen 28091
gen 28092
mp 190 28083 28093
intro 28094
nz 1
law 28096
= 27866 12570
+ 1 6
= 28099 24896
= 6 0
imp 28100 28101
+ 1 168
= 28103 13
= 168 5
imp 28104 28105
all 28106
spec 46 193 3362
spec 28107 0 28108
spec 28102 5 28109
= 27880 1
= 1 12572
refl 12570
law 28113
subst 28112 12570 5 12805 28114
subst 24846 5 12570 28115 3362
+ 17 14836
= 28117 1
+ 17 231
= 28119 24856
spec 22652 51 22653
spec 28120 1 28121
subst 28118 14838 24843 24854 28122
= 27880 25
subst 28124 193 231 24910 27885
subst 28111 23809 24843 28123 28125
subst 28111 24843 7 24885 28126
subst 28111 7 12570 28116 28127
mp 28098 28110 28128
mp 27868 28097 28129
mp 89 3362 28130
intro 28131
gen 28132
mp 179 3362 28133
intro 28134
dne 28135
intro 28136
gen 28137
mp 182 28095 28138
intro 28139
spec 26767 1 3362
+ 237 5
= 28142 193
= 1 135
refl 25
law 28145
subst 28144 25 5 3362 28146
subst 5103 5 25 28147 5179
= 28142 1
+ 51 42
s 25
= 1 9541
= 9541 1
+ 42 51
+ 5 112
+ 28155 51
= 28156 1
+ 1 24847
spec 23810 17 23812
+ 1 24865
+ 5 23338
= 28161 8
refl 28160
law 28163
subst 28162 24865 24847 25265 28164
+ 28155 1
= 28166 22650
spec 22 17 22372
spec 28167 51 28168
subst 28157 28160 28158 28165 28169
subst 28157 28158 28150 28159 28170
s 42
= 1 28156
+ 42 0
s 28174
+ 28155 0
s 28176
= 28177 193
add0 42
law 28179
refl 28175
law 28181
subst 28178 28174 42 28180 28182
addS 42 0
law 28184
subst 28157 28175 28172 28183 28185
refl 28154
law 28187
subst 28173 28154 28172 28186 28188
= 9541 193
spec 20328 1 20329
refl 28151
law 28192
subst 28190 25 42 28191 28193
subst 28153 28172 28154 28189 28194
subst 28153 28154 28150 28171 28195
subst 28152 28151 28150 28196 28193
+ 23150 5
= 28198 1
+ 51 135
= 28200 231
refl 24856
law 28202
subst 28201 25 42 28191 28203
= 27946 27928
spec 14840 17 14841
spec 28205 1 28206
subst 28199 24856 28150 28204 28207
= 28142 13
refl 169
law 28210
subst 28209 168 24847 25280 28211
subst 28149 24855 28150 28208 28212
subst 28149 28150 28151 28197 28213
subst 28143 25 5 28148 28214
mp 170 28141 28215
intro 28216
mp 26769 3362 28217
intro 28218
gen 28219
mp 107 3362 28220
intro 28221
dne 28222
intro 28223
gen 28224
gen 28225
mp 176 28140 28226
intro 28227
spec 130 1 3362
+ 113 5
= 28230 18
= 15269 113
= 15268 112
imp 28232 28233
= 20023 8
= 20022 5
imp 28235 28236
all 28237
spec 40 113 3362
spec 28238 17 28239
spec 28234 5 28240
+ 15268 17
= 28242 1
+ 1 28155
+ 133 5
= 1 28245
= 28245 1
+ 17 127
+ 28248 5
= 28249 1
+ 5 20327
spec 32 112 22668
+ 17 15268
= 28253 25
refl 22650
law 28255
subst 28254 113 20327 27765 28256
+ 28248 1
+ 17 128
= 28258 28259
spec 22331 112 22332
spec 28260 1 28261
subst 28250 22650 28251 28257 28262
subst 28250 28251 28244 28252 28263
= 28245 13
spec 22797 5 22798
refl 159
law 28267
subst 28265 135 28155 28266 28268
subst 28247 28166 28244 28264 28269
subst 28246 159 28244 28270 28268
+ 20327 5
+ 27687 17
= 28273 1
+ 1 135
+ 5 133
= 28276 8
refl 28275
law 28278
subst 28277 135 28155 28266 28279
+ 27687 1
= 28281 22817
spec 22 112 22372
spec 28282 5 28283
subst 28274 28275 28244 28280 28284
= 28242 42
refl 28230
law 28287
subst 28286 113 20327 27765 28288
subst 28243 28272 28244 28285 28289
subst 28243 28244 159 28271 28290
subst 28243 159 18 3362 28291
mp 28231 28241 28292
mp 114 28229 28293
intro 28294
mp 132 3362 28295
intro 28296
gen 28297
mp 162 3362 28298
intro 28299
dne 28300
intro 28301
gen 28302
gen 28303
gen 28304
mp 167 28228 28305
intro 28306
+ 16260 1
= 28308 146
imp 28309 89
all 28310
imp 28311 89
+ 16262 1
= 28313 16260
imp 28314 89
all 28315
imp 28316 89
+ 15758 16271
+ 16260 28318
= 28319 146
spec 28315 28318 3362
+ 15804 64
+ 16262 28322
= 28323 13005
= 1 22229
refl 906
law 28326
subst 28325 906 127 3362 28327
subst 4025 127 906 28328 4644
* 22229 5
+ 15804 28330
+ 16262 28331
* 22229 1
= 28332 28333
= 1 15268
refl 113
law 28336
subst 28335 113 17 3362 28337
subst 4024 17 113 28338 4647
= 28332 1
+ 15758 15760
+ 16300 28341
+ 64 28342
* 906 113
* 22229 15268
= 1 28345
= 28345 1
+ 5 316
* 28348 20327
+ 17 478
* 28350 27687
= 28351 1
+ 64 15758
+ 16300 15760
+ 28353 28354
+ 12971 15804
+ 13659 15777
+ 28356 28357
= 28358 1
+ 15758 28354
+ 64 28360
+ 15804 28357
+ 12971 28362
= 28363 16524
+ 15804 22303
+ 13659 24306
= 28365 28366
spec 25324 16300 25325
spec 28367 15760 28368
refl 28361
law 28370
subst 28364 28360 28342 28369 28371
+ 28356 1
= 28373 27787
spec 17437 15758 17438
spec 28374 28354 28375
subst 28359 28361 28343 28372 28376
* 5 20327
* 316 20327
+ 28378 28379
* 17 27687
* 478 27687
+ 28381 28382
= 28383 1
+ 28353 28379
+ 28356 28382
= 28386 28373
= 28382 1
+ 16308 16260
+ 13667 16262
= 28390 1
+ 16300 16260
+ 13659 16262
= 28393 22303
refl 28392
law 28395
subst 28394 16260 15760 16265 28396
+ 1 16262
= 28390 28398
refl 28389
law 28400
subst 28399 16308 16300 16313 28401
subst 28391 28392 28354 28397 28402
* 478 8
+ 13667 12955
= 28404 28405
spec 16388 1 16389
spec 28406 112 28407
subst 28388 28389 28354 28403 28408
refl 28385
law 28410
subst 28387 28379 28354 28409 28411
+ 1 28382
= 28383 28413
= 28381 1
+ 59 15758
+ 69 15804
= 28417 25144
refl 28416
law 28419
subst 28418 59 64 16538 28420
spec 72 112 16958
subst 28415 28416 28353 28421 28422
refl 28380
law 28424
subst 28414 28378 28353 28423 28425
subst 28384 28385 28355 28412 28426
* 28350 1
+ 70 12955
= 28428 28429
spec 16572 316 16573
spec 28430 20327 28431
subst 28352 28380 28355 28427 28432
subst 28352 28355 28343 28377 28433
* 28348 113
* 28350 15268
= 28436 28428
refl 28435
law 28438
subst 28437 113 20327 27765 28439
* 1 15268
= 28345 28441
spec 14941 5 14942
refl 28344
law 28444
subst 28442 906 28348 28443 28445
subst 28347 28435 28349 28440 28446
subst 28347 28349 28343 28434 28447
subst 28346 28344 28343 28448 28445
+ 16300 15758
+ 64 28450
+ 15760 28451
+ 13659 15804
+ 12971 28453
+ 15777 28454
= 28455 1
+ 15760 28450
+ 64 28457
+ 15777 28453
+ 12971 28459
= 28460 16524
= 28459 1
+ 15760 15758
+ 16300 28463
+ 15777 15804
+ 13659 28465
= 28466 22303
+ 15777 1
+ 1 15777
= 28468 28469
spec 15 15760 3362
spec 28470 15758 28471
refl 28464
law 28473
subst 28467 28463 28341 28472 28474
+ 15777 22303
+ 13659 28468
= 28476 28477
+ 15798 8
+ 15798 1
+ 5 28480
= 28479 28481
all 28482
spec 34 15760 3362
spec 28483 16300 28484
spec 28478 15758 28485
subst 28462 28464 28342 28475 28486
refl 28458
law 28488
subst 28461 28457 28342 28487 28489
+ 15777 16524
+ 12971 28468
= 28491 28492
spec 28483 64 28484
spec 28493 28450 28494
subst 28456 28458 28343 28490 28495
* 906 1
+ 15758 28497
+ 15760 28498
+ 15777 28331
= 28500 28468
= 28331 1
+ 64 16300
+ 15758 28503
+ 12971 13659
+ 15804 28505
= 28506 1
+ 15758 16300
+ 64 28508
+ 15804 13659
+ 12971 28510
= 28511 16524
spec 25145 16300 25146
refl 28509
law 28514
subst 28512 28508 28450 28513 28515
spec 27788 16300 27789
subst 28507 28509 28451 28516 28517
= 28331 24306
= 28330 1
* 28348 1
* 28350 5
= 28522 1
+ 59 16308
+ 69 13667
= 28525 1
+ 64 16308
+ 12971 13667
= 28528 16524
refl 28527
law 28530
subst 28529 16308 16300 16313 28531
= 28525 16972
refl 28524
law 28534
subst 28533 59 64 16538 28535
subst 28526 28527 28503 28532 28536
spec 28430 1 28431
subst 28523 28524 28503 28537 28538
= 28330 64
refl 28497
law 28541
subst 28540 906 28348 28443 28542
subst 28520 28521 28503 28539 28543
refl 28498
law 28545
subst 28519 28497 28503 28544 28546
subst 28502 28504 28451 28518 28547
refl 28499
law 28549
subst 28501 28498 28451 28548 28550
+ 1 28331
= 28332 28552
+ 16260 28498
refl 28554
law 28555
subst 28553 16260 15760 16265 28556
subst 28340 28499 28452 28551 28557
subst 28340 28452 28343 28496 28558
subst 28340 28343 28344 28449 28559
subst 28334 113 17 28339 28560
subst 28324 906 127 28329 28561
mp 28320 28321 28562
intro 28563
mp 28317 3362 28564
intro 28565
gen 28566
mp 116 3362 28567
intro 28568
dne 28569
mp 28312 3362 28570
intro 28571
gen 28572
mp 131 3362 28573
intro 28574
dne 28575
intro 28576
intro 28577
gen 28578
gen 28579
gen 28580
gen 28581
mp 158 28307 28582
intro 28583
+ 1241 1
= 28585 133
imp 28586 89
all 28587
imp 28588 89
+ 11015 1
= 28590 1241
imp 28591 89
all 28592
imp 28593 89
+ 1241 8
= 28595 133
spec 28592 8 3362
+ 11015 18
= 28598 20327
+ 22229 1
= 28598 28600
= 28598 1
+ 112 316
+ 5 28603
+ 1 28604
+ 906 113
+ 22229 15268
= 1 28607
= 28607 1
+ 28348 20327
+ 28350 27687
= 28611 1
+ 1 28603
+ 5 28613
spec 32 28603 22668
+ 316 20327
+ 5 28616
+ 478 27687
+ 17 28618
= 28619 25
= 28618 1
+ 1 1241
+ 5 11015
= 28623 8
spec 14941 112 14942
refl 28622
law 28626
subst 28624 1241 28603 28625 28627
+ 478 8
+ 5 1309
= 28629 28630
spec 14802 1 14803
spec 28631 112 28632
subst 28621 28622 28613 28628 28633
refl 28617
law 28635
subst 28620 28616 28613 28634 28636
+ 28350 1
+ 17 1309
= 28638 28639
spec 22331 316 22332
spec 28640 20327 28641
subst 28612 28617 28614 28637 28642
subst 28612 28614 28605 28615 28643
+ 28348 113
+ 28350 15268
= 28646 28638
refl 28645
law 28648
subst 28647 113 20327 27765 28649
+ 1 15268
= 28607 28651
refl 28606
law 28653
subst 28652 906 28348 28443 28654
subst 28609 28645 28610 28650 28655
subst 28609 28610 28605 28644 28656
subst 28608 28606 28605 28657 28654
+ 28603 13
+ 127 478
+ 28660 22381
= 28661 1
+ 1 28348
+ 112 28663
+ 5 28350
+ 127 28665
= 28666 1
+ 112 28348
+ 1 28668
+ 127 28350
+ 5 28670
= 28671 8
+ 127 25
= 28673 28259
spec 22809 5 22810
spec 28674 316 28675
refl 28669
law 28677
subst 28672 28668 28604 28676 28678
spec 22818 28348 22819
subst 28667 28669 28605 28679 28680
+ 316 13
+ 112 28682
+ 478 22381
+ 127 28684
= 28685 128
= 28684 1
+ 1 906
+ 5 22229
= 28689 8
refl 28688
law 28691
subst 28690 906 28348 28443 28692
spec 28631 5 28632
subst 28687 28688 28663 28693 28694
refl 28683
law 28696
subst 28686 28682 28663 28695 28697
+ 28660 1
+ 127 1309
= 28699 28700
+ 906 1
= 28702 22806
all 28703
spec 23 112 3362
spec 28704 316 28705
spec 28701 13 28706
subst 28662 28683 28664 28698 28707
subst 28662 28664 28605 28681 28708
+ 28603 8
+ 28660 18
= 28711 28699
refl 28710
law 28713
subst 28712 8 13 22610 28714
+ 1 18
= 28598 28716
refl 28595
law 28718
subst 28717 1241 28603 28625 28719
subst 28602 28710 28659 28715 28720
subst 28602 28659 28605 28709 28721
subst 28602 28605 28606 28658 28722
subst 28601 113 17 28339 28723
subst 28599 906 127 28329 28724
mp 28596 28597 28725
intro 28726
mp 28594 3362 28727
intro 28728
gen 28729
mp 116 3362 28730
intro 28731
dne 28732
mp 28589 3362 28733
intro 28734
gen 28735
mp 131 3362 28736
intro 28737
dne 28738
intro 28739
intro 28740
gen 28741
gen 28742
gen 28743
gen 28744
mp 145 28584 28745
intro 28746
= 15270 17
spec 26680 8 3362
+ 316 18
= 28750 1
= 28750 13
= 1 20022
subst 28753 15268 112 3362 20151
subst 10899 112 15268 28754 10901
+ 1 27687
+ 20022 5
= 1 28757
= 28757 1
+ 20324 5
= 28760 1
+ 5 17904
spec 32 127 22668
+ 17 906
= 28764 25
spec 17417 1 17418
refl 22817
law 28767
subst 28765 128 17904 28766 28768
+ 20324 1
+ 17 352
= 28770 28771
spec 22331 127 22332
spec 28772 1 28773
subst 28761 22817 28762 28769 28774
subst 28761 28762 28756 28763 28775
= 28757 13
spec 17417 5 17418
refl 15269
law 28779
subst 28777 15268 27687 28778 28780
subst 28759 28281 28756 28776 28781
subst 28758 15269 28756 28782 28780
+ 127 13
+ 316 22381
= 28785 1
+ 5 20022
= 28787 8
refl 28651
law 28789
subst 28788 15268 27687 28778 28790
all 28631
spec 34 127 3362
spec 28792 1 28793
spec 22808 5 28794
subst 28786 28651 28756 28791 28795
= 28750 352
refl 15270
law 28798
subst 28797 8 13 22610 28799
subst 28751 28784 28756 28796 28800
subst 28751 28756 15269 28783 28801
subst 28752 15268 112 28755 28802
subst 28751 113 17 28339 28803
mp 28748 28749 28804
intro 28805
mp 26682 3362 28806
intro 28807
gen 28808
mp 116 3362 28809
intro 28810
dne 28811
mp 21927 3362 28812
intro 28813
gen 28814
mp 116 3362 28815
intro 28816
dne 28817
intro 28818
intro 28819
gen 28820
gen 28821
gen 28822
mp 126 28747 28823
intro 28824
= 12570 1
spec 106 0 3362
= 12572 1
subst 28828 5 1 3362 12805
mp 28826 28827 28829
intro 28830
intro 28831
gen 28832
gen 28833
mp 111 28825 28834
intro 28835
= 24891 193
spec 100 51 3362
= 1 6
subst 28839 193 231 24910 28075
subst 24895 231 193 28840 24893
mp 28837 28838 28841
intro 28842
gen 28843
mp 103 28836 28844
intro 28845
spec 95 1 3362
spec 3 1 3362
mp 3 28847 28848
intro 28849
gen 28850
mp 98 28846 28851
intro 28852
= 24896 1
spec 90 0 3362
mp 28854 28855 24900
intro 28856
gen 28857
mp 93 28853 28858
intro 28859
* 69 193
* 17 221
= 28861 28862
imp 84 28863
all 28864
* 1 0
* 5 28866
= 671 28867
ind 84
* 69 0
= 28870 1
* 5 0
* 17 0
= 28873 70
= 1 28872
mul0 1
law 28876
refl 28866
law 28878
subst 28875 28866 0 28877 28879
refl 28872
law 28881
subst 28874 0 28866 28880 28882
= 1 28873
mul0 5
law 28885
subst 28884 28872 0 28886 28882
subst 10536 28872 28867 28883 28887
mul0 59
law 28889
subst 28871 0 28867 28888 28890
mp 28868 28869 28891
* 795 6
= 28893 1
+ 82 69
* 795 5
+ 28896 795
= 28897 1
+ 83 69
+ 25565 795
= 28900 1
+ 59 5
* 17 28902
+ 69 17
* 112 28904
= 28905 739
= 1 27661
mulS 5 1
law 28908
refl 221
law 28910
subst 28907 221 28902 28909 28911
refl 28903
law 28913
subst 28906 28902 221 28912 28914
= 1 28905
+ 69 1
* 112 28917
+ 25565 739
= 28918 28919
spec 23208 59 23209
spec 28920 5 28921
subst 28916 28903 28899 28922 28914
subst 28901 28903 28862 28915 28923
= 28897 24652
refl 28895
law 28926
subst 28925 82 83 3362 28927
subst 28898 28899 28862 28924 28928
mulS 69 1
law 28930
subst 28894 28895 28862 28929 28931
intro 28932
gen 28933
mp 28865 28892 28934
gen 28935
gen 28936
mp 87 28860 28937
intro 28938
* 9150 5
= 28940 1
* 1 18
* 5 9150
= 28943 1
+ 16535 64
+ 15758 12971
= 28946 1
+ 70 64
+ 148 12971
+ 148 1
= 28949 28950
spec 66 1 3362
spec 65 5 28952
refl 28948
law 28954
subst 28951 64 59 28953 28955
= 28946 27741
spec 65 17 28952
refl 28945
law 28959
subst 28957 16535 70 28958 28960
subst 28947 28948 77 28956 28961
* 5 113
+ 15758 59
= 28963 28964
spec 73 17 22471
spec 28965 5 28966
subst 28944 28945 77 28962 28967
* 9150 1
* 1 9150
= 28969 28970
spec 66 18 3362
spec 28971 1 28972
subst 28941 28942 77 28968 28973
gen 28974
gen 28975
gen 28976
mp 81 28939 28977
intro 28978
* 17 27866
+ 69 220
= 28980 28981
imp 72 28982
all 28983
* 5 24896
+ 59 28872
= 28985 28986
ind 72
* 17 12570
= 28989 1
= 69 1
+ 59 0
+ 69 0
= 28993 28917
refl 28992
law 28995
subst 28994 0 28872 28887 28996
= 1 28993
add0 59
law 28999
subst 28998 28992 59 29000 28996
subst 28991 28992 28986 28997 29001
= 28989 70
refl 28985
law 29004
subst 29003 24896 1 24900 29005
subst 28990 59 28986 29002 29006
mp 28987 28988 29007
* 112 27880
= 29009 1
* 17 9
* 112 550
= 29012 1
+ 68 17
* 112 18
+ 29015 112
= 29016 1
+ 71 17
+ 795 148
+ 29019 112
= 29020 1
+ 70 17
+ 69 29022
+ 148 112
+ 795 29024
+ 795 1
= 29025 29026
mulS 17 1
law 29028
subst 27581 220 29022 29029 27583
refl 29023
law 29031
subst 29027 29022 220 29030 29032
+ 29019 1
+ 795 28950
= 29034 29035
+ 17611 5
+ 29037 1
+ 17611 8
= 29038 29039
all 29040
spec 23 69 3362
spec 29041 70 29042
spec 29036 17 29043
subst 29021 29023 28981 29033 29044
= 29016 20327
refl 29014
law 29047
subst 29046 68 71 3362 29048
subst 29017 29018 28981 29045 29049
mulS 17 8
law 29051
subst 29013 29014 28981 29050 29052
= 29009 739
refl 28980
law 29055
subst 29054 27866 9 27883 29056
subst 29010 29011 28981 29053 29057
intro 29058
gen 29059
mp 28984 29008 29060
gen 29061
gen 29062
mp 75 28979 29063
intro 29064
= 221 27276
imp 65 29066
all 29067
= 28866 48
ind 65
= 28872 1
* 0 5
= 1 29072
spec 49 1 3362
refl 48
law 29075
subst 29073 48 0 29074 29076
subst 29071 0 48 29077 28877
mp 29069 29070 29078
= 27661 1
= 28904 1
+ 64 5
= 1 19646
spec 62 1 3362
spec 61 5 29084
refl 27276
law 29086
subst 29083 27276 29082 29085 29087
= 28904 42
refl 28902
law 29090
subst 29089 59 64 3362 29091
subst 29081 29082 27276 29088 29092
subst 29080 28902 27276 29093 28909
intro 29094
gen 29095
mp 29068 29079 29096
gen 29097
mp 67 29065 29098
intro 29099
* 6 193
+ 221 193
= 29101 29102
imp 61 29103
all 29104
+ 28866 0
= 27391 29106
ind 61
= 27395 1
+ 28872 0
= 1 29110
add0 28866
law 29112
refl 29106
law 29114
subst 29111 29106 28866 29113 29115
subst 10536 28866 29106 29116 28880
subst 29109 0 29106 29117 27399
mp 29107 29108 29118
* 168 6
= 29120 1
+ 379 168
= 29122 1
+ 60 6
+ 69 5
+ 29125 168
= 29126 1
+ 60 5
s 29128
+ 29125 17
s 29130
= 29131 1
+ 28902 1
s 29133
+ 28904 5
s 29135
= 29136 1
+ 28902 193
+ 28904 6
= 29139 28099
refl 29138
law 29141
subst 29140 28902 221 28912 29142
= 1 29139
addS 28902 1
law 29145
subst 29144 29138 29134 29146 29142
subst 29137 29138 29102 29143 29147
= 29131 193
+ 29125 1
+ 28917 5
= 29150 29151
+ 889 1
+ 29026 5
= 29153 29154
all 29155
spec 29 59 3362
spec 29156 1 29157
spec 29152 5 29158
refl 29129
law 29160
subst 29149 29128 29133 29159 29161
subst 29132 29134 29102 29148 29162
addS 60 5
law 29164
subst 29127 29129 29102 29163 29165
= 29122 28103
subst 29167 58 60 3362 27512
subst 29123 29124 29102 29166 29168
mulS 6 1
law 29170
subst 29121 27510 29102 29169 29171
intro 29172
gen 29173
mp 29105 29119 29174
gen 29175
mp 63 29100 29176
intro 29177
* 51 193
= 29179 193
imp 56 29180
all 29181
= 27152 0
ind 56
mp 29183 29184 27233
* 51 6
= 29186 1
+ 55 51
+ 291 51
= 29189 1
+ 55 0
s 29191
+ 291 0
s 29193
= 29194 1
s 55
= 292 193
refl 29196
law 29198
subst 29197 55 1 3362 29199
= 29194 193
add0 55
law 29202
refl 29192
law 29204
subst 29201 29191 55 29203 29205
subst 29195 29196 193 29200 29206
addS 55 0
law 29208
subst 29190 29192 193 29207 29209
mulS 51 1
law 29211
subst 29187 29188 193 29210 29212
intro 29213
gen 29214
mp 29182 29185 29215
mp 57 29178 29216
intro 29217
= 12810 1
+ 28866 1
+ 28872 5
= 29221 1
= 29221 13
refl 29220
law 29224
subst 29223 28866 0 28877 29225
subst 29222 2 1 28848 29226
mulS 1 0
law 29228
subst 29219 29220 1 29227 29229
gen 29230
mp 54 29218 29231
intro 29232
* 0 193
= 29234 0
imp 49 29235
all 29236
* 0 0
= 29238 0
ind 49
mul0 0
law 29241
mp 29239 29240 29242
* 0 6
= 29244 1
+ 48 0
+ 29072 0
= 29247 1
add0 48
law 29249
subst 29248 48 0 3362 29250
mulS 0 1
law 29252
subst 29245 29246 0 29251 29253
intro 29254
gen 29255
mp 29237 29243 29256
mp 50 29233 29257
intro 29258
= 113 25
imp 29260 5864
= 128 8
imp 29262 27594
all 29263
spec 40 17 3362
spec 29264 5 29265
spec 29261 1 29266
= 135 1
= 28155 1
spec 14 5 24892
subst 29269 13 8 29270 3362
subst 29268 42 8 29271 28191
mp 36 29267 29272
intro 29273
gen 29274
gen 29275
gen 29276
mp 47 29259 29277
intro 29278
+ 17 193
= 29280 27866
imp 29281 37
imp 38 29282
all 29283
= 12570 24896
imp 29285 104
ind 38
subst 28828 24896 1 24900 3362
subst 3270 12570 1 29288 28115
intro 29289
mp 29286 29287 29290
= 28151 9
inj 25 8
law 29293
+ 112 6
= 29295 1
subst 29296 27866 9 27883 3362
= 1 29295
addS 17 1
law 29299
refl 29280
law 29301
subst 29298 29280 28151 29300 29302
subst 28153 29280 9 29297 29303
mp 29292 29294 29304
mp 36 3362 29305
intro 29306
intro 29307
gen 29308
mp 29284 29291 29309
gen 29310
gen 29311
mp 41 29279 29312
intro 29313
+ 112 18
= 29315 1
+ 9150 5
= 29317 1
+ 22381 1
+ 17 112
+ 29320 1
= 29321 23069
spec 22331 17 22332
spec 29322 1 29323
= 29317 13
spec 20328 5 20329
refl 19
law 29327
subst 29325 18 22381 29326 29328
subst 29318 29319 31 29324 29329
= 1 29317
+ 9150 1
= 29332 23068
spec 15272 5 15273
spec 29333 1 29334
subst 29331 19 20 29335 29328
subst 29316 19 31 29330 29336
gen 29337
gen 29338
gen 29339
mp 35 29314 29340
intro 29341
+ 17 13
+ 135 17
= 1 29344
spec 15272 1 15273
spec 22330 5 29346
refl 26
law 29348
subst 29345 26 29343 29347 29349
= 29315 113
refl 20
law 29352
subst 29351 8 13 22610 29353
subst 29316 29343 26 29350 29354
subst 29318 20 26 29355 29335
gen 29356
gen 29357
gen 29358
mp 30 29342 29359
intro 29360
+ 18 193
+ 17 27866
= 29362 29363
imp 21 29364
all 29365
+ 8 0
+ 5 24896
= 29367 29368
ind 21
+ 18 0
= 29371 1
= 18 25
= 1 12570
refl 24896
law 29375
subst 29374 24896 1 24900 29376
subst 29373 1 24896 29377 12400
add0 8
law 29379
subst 29372 8 29368 29378 29380
mp 29369 29370 29381
+ 9150 6
= 29383 1
s 19
s 29317
= 29386 1
s 20
s 29315
= 29389 1
+ 17 9
+ 112 550
= 29392 113
refl 29391
law 29394
subst 29393 9 27866 27886 29395
= 1 29392
addS 17 8
law 29398
subst 29397 29391 29388 29399 29395
subst 29390 29391 29363 29396 29400
= 29386 193
refl 29385
law 29403
subst 29402 19 20 3362 29404
subst 29387 29388 29363 29401 29405
addS 18 1
law 29407
subst 29384 29385 29363 29406 29408
intro 29409
gen 29410
mp 29366 29382 29411
gen 29412
gen 29413
mp 24 29361 29414
intro 29415
= 27866 24838
imp 14 29417
all 29418
= 24896 2
ind 14
= 1 18728
refl 2
law 29423
subst 29422 2 1 28848 29424
subst 28826 1 2 29425 24900
mp 29420 29421 29426
s 13
= 1 24841
spec 11 1 3362
spec 10 5 29430
subst 29429 24838 29428 29431 24912
= 550 193
refl 9
law 29434
subst 29433 8 13 3362 29435
subst 27879 29428 24838 29432 29436
subst 28111 9 24838 29437 27883
intro 29438
gen 29439
mp 29419 29427 29440
gen 29441
mp 16 29416 29442
intro 29443
+ 6 193
s 27866
= 29445 29446
imp 10 29447
all 29448
+ 193 0
= 29450 24897
ind 10
+ 6 0
= 29453 1
subst 28053 1 24896 29377 28075
add0 193
law 29456
subst 29454 193 24897 29455 29457
mp 29451 29452 29458
+ 168 6
= 29460 1
s 7
s 24844
= 29463 1
s 9
s 550
= 29466 193
refl 29465
law 29468
subst 29467 9 27866 27886 29469
= 29463 193
refl 29462
law 29472
subst 29471 7 9 3362 29473
subst 29464 29465 29446 29470 29474
addS 6 1
law 29476
subst 29461 29462 29446 29475 29477
intro 29478
gen 29479
mp 29449 29459 29480
gen 29481
mp 12 29444 29482
intro 29483
+ 0 193
= 29485 193
imp 3 29486
all 29487
= 5963 0
ind 3
mp 29489 29490 5968
+ 0 6
= 29492 1
s 2
s 18728
= 29495 193
refl 29494
law 29497
subst 29496 2 1 3362 29498
addS 0 1
law 29500
subst 29493 29494 193 29499 29501
intro 29502
gen 29503
mp 29488 29491 29504
mp 4 29484 29505"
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
noncomputable def part13 := take Peanis.Theory.pa part12.rest 2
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
    (link Peanis.Theory.pa target part12.rest 2 result13 bodyOk))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((n12 + n15) = n4) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n12) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n12) * n16))) + n13)) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n17) + n18) = n12) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n17) * n1))) → False)) → False) → (((∀ n22 : Nat, ((n0 = ((n22 * (Nat.succ ((Nat.succ n17) * n1))) + n20)) → False)) → False) → False)) → False) → ((((((((∀ n22 : Nat, ((((Nat.succ n12) + n22) = n17) → False)) → False) → (n21 = 0)) → ((((∀ n22 : Nat, (((n17 + n22) = n12) → False)) → False) → ((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((n17 + n22) = n12) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n12) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n12) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n12) * n27))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n17) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n17) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n17) * n27))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n22) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n24 * n25) * n21) = n23) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n19 = (n20 * n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ (n18 + n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 + n19))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n12) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n12) * n16))) + n14)) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n17) + n18) = n12) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n17) * n3))) → False)) → False) → (((∀ n22 : Nat, ((n2 = ((n22 * (Nat.succ ((Nat.succ n17) * n3))) + n20)) → False)) → False) → False)) → False) → ((((((((∀ n22 : Nat, ((((Nat.succ n12) + n22) = n17) → False)) → False) → (n21 = 0)) → ((((∀ n22 : Nat, (((n17 + n22) = n12) → False)) → False) → ((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((n17 + n22) = n12) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n12) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n12) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n12) * n27))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n17) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n17) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n17) * n27))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n22) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n24 * n25) * n21) = n23) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n19 = (n20 * n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ (n18 + n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 + n19))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n13 = (n14 + (n12 * n5))))))))) → ((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n4) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n7))) → False)) → False) → (((∀ n14 : Nat, ((n6 = ((n14 * (Nat.succ ((Nat.succ n12) * n7))) + n13)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n1))) → False)) → False) → (((∀ n16 : Nat, ((n0 = ((n16 * (Nat.succ ((Nat.succ n12) * n1))) + n14)) → False)) → False) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n12) * n3))) → False)) → False) → (((∀ n16 : Nat, ((n2 = ((n16 * (Nat.succ ((Nat.succ n12) * n3))) + n15)) → False)) → False) → False)) → False) → ((((((∀ n16 : Nat, ((n12 = (n16 + n16)) → False)) → False) → (n13 = n14)) → (((((∀ n16 : Nat, ((n12 = (n16 + n16)) → False)) → False) → False) → (n13 = n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n4) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n9))) → False)) → False) → (((∀ n14 : Nat, ((n8 = ((n14 * (Nat.succ ((Nat.succ n12) * n9))) + n13)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n3))) → False)) → False) → (((∀ n16 : Nat, ((n2 = ((n16 * (Nat.succ ((Nat.succ n12) * n3))) + n14)) → False)) → False) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n12) * n1))) → False)) → False) → (((∀ n16 : Nat, ((n0 = ((n16 * (Nat.succ ((Nat.succ n12) * n1))) + n15)) → False)) → False) → False)) → False) → ((((((∀ n16 : Nat, ((n12 = (n16 + n16)) → False)) → False) → (n13 = n14)) → (((((∀ n16 : Nat, ((n12 = (n16 + n16)) → False)) → False) → False) → (n13 = n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n4) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n13))) + n10)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ 0)) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n14) * n7))) → False)) → False) → (((∀ n19 : Nat, ((n6 = ((n19 * (Nat.succ ((Nat.succ n14) * n7))) + n17)) → False)) → False) → False)) → False) → ((((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = n14) → False)) → False) → (n18 = 0)) → ((((∀ n19 : Nat, (((n14 + n19) = (Nat.succ 0)) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((((n14 + n19) = (Nat.succ 0)) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ 0)) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n24))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n14) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n14) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n14) * n24))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n19) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n21 * n22) * n18) = n20) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n16 = (n17 * n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n13))) + n11)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ 0)) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n14) * n9))) → False)) → False) → (((∀ n19 : Nat, ((n8 = ((n19 * (Nat.succ ((Nat.succ n14) * n9))) + n17)) → False)) → False) → False)) → False) → ((((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = n14) → False)) → False) → (n18 = 0)) → ((((∀ n19 : Nat, (((n14 + n19) = (Nat.succ 0)) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((((n14 + n19) = (Nat.succ 0)) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ 0)) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n24))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n14) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n14) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n14) * n24))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n19) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n21 * n22) * n18) = n20) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n16 = (n17 * n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n10 = (n11 + n5)))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, ((n12 + n15) = n4)) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + 0)))) ∧ (((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n12) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n12) * n16))) + n13)))) ∧ (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n17) + n18) = n12)) → (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) ∧ ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n17) * n1)))) ∧ (∃ n22 : Nat, (n0 = ((n22 * (Nat.succ ((Nat.succ n17) * n1))) + n20)))) ∧ ((((∃ n22 : Nat, (((Nat.succ n12) + n22) = n17)) → (n21 = 0)) ∧ ((∃ n22 : Nat, ((n17 + n22) = n12)) → (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (((n17 + n22) = n12) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n12)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n12) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n12) * n27))) + n23)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n17)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n17) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n17) * n27))) + n24)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n22)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)))))))) ∧ (((n24 * n25) * n21) = n23))))))))))) ∧ (n19 = (n20 * n21)))))) ∧ ((∃ n20 : Nat, (((Nat.succ (n18 + n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 + n19))))))))))))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + 0)))) ∧ (((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n12) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n12) * n16))) + n14)))) ∧ (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n17) + n18) = n12)) → (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) ∧ ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n17) * n3)))) ∧ (∃ n22 : Nat, (n2 = ((n22 * (Nat.succ ((Nat.succ n17) * n3))) + n20)))) ∧ ((((∃ n22 : Nat, (((Nat.succ n12) + n22) = n17)) → (n21 = 0)) ∧ ((∃ n22 : Nat, ((n17 + n22) = n12)) → (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (((n17 + n22) = n12) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n12)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n12) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n12) * n27))) + n23)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n17)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n17) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n17) * n27))) + n24)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n22)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)))))))) ∧ (((n24 * n25) * n21) = n23))))))))))) ∧ (n19 = (n20 * n21)))))) ∧ ((∃ n20 : Nat, (((Nat.succ (n18 + n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 + n19))))))))))))))) → (n13 = (n14 + (n12 * n5))))))))) → ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n4)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n7)))) ∧ (∃ n14 : Nat, (n6 = ((n14 * (Nat.succ ((Nat.succ n12) * n7))) + n13)))) → (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n1)))) ∧ (∃ n16 : Nat, (n0 = ((n16 * (Nat.succ ((Nat.succ n12) * n1))) + n14)))) ∧ (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n12) * n3)))) ∧ (∃ n16 : Nat, (n2 = ((n16 * (Nat.succ ((Nat.succ n12) * n3))) + n15)))) ∧ (((∃ n16 : Nat, (n12 = (n16 + n16))) → (n13 = n14)) ∧ (((∃ n16 : Nat, (n12 = (n16 + n16))) → False) → (n13 = n15))))))))))) → ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n4)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n9)))) ∧ (∃ n14 : Nat, (n8 = ((n14 * (Nat.succ ((Nat.succ n12) * n9))) + n13)))) → (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n12) * n3)))) ∧ (∃ n16 : Nat, (n2 = ((n16 * (Nat.succ ((Nat.succ n12) * n3))) + n14)))) ∧ (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n12) * n1)))) ∧ (∃ n16 : Nat, (n0 = ((n16 * (Nat.succ ((Nat.succ n12) * n1))) + n15)))) ∧ (((∃ n16 : Nat, (n12 = (n16 + n16))) → (n13 = n14)) ∧ (((∃ n16 : Nat, (n12 = (n16 + n16))) → False) → (n13 = n15))))))))))) → ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n4)) → ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n13))) + n10)))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ 0))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n14) * n7)))) ∧ (∃ n19 : Nat, (n6 = ((n19 * (Nat.succ ((Nat.succ n14) * n7))) + n17)))) ∧ ((((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = n14)) → (n18 = 0)) ∧ ((∃ n19 : Nat, ((n14 + n19) = (Nat.succ 0))) → (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (((n14 + n19) = (Nat.succ 0)) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ 0))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n24))) + n20)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n14)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n14) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n14) * n24))) + n21)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n19)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)))))))) ∧ (((n21 * n22) * n18) = n20))))))))))) ∧ (n16 = (n17 * n18)))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))))))))))))))) → ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n13))) + n11)))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ 0))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n14) * n9)))) ∧ (∃ n19 : Nat, (n8 = ((n19 * (Nat.succ ((Nat.succ n14) * n9))) + n17)))) ∧ ((((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = n14)) → (n18 = 0)) ∧ ((∃ n19 : Nat, ((n14 + n19) = (Nat.succ 0))) → (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (((n14 + n19) = (Nat.succ 0)) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ 0))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n24))) + n20)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n14)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n14) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n14) * n24))) + n21)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n19)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)))))))) ∧ (((n21 * n22) * n18) = n20))))))))))) ∧ (n16 = (n17 * n18)))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))))))))))))))) → (n10 = (n11 + n5)))))))))))))))))))) :=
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
