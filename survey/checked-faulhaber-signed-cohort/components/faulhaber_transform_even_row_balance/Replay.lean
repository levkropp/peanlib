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
v n8
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n3
+ 10 2
v n11
= 11 12
imp 13 6
all 14
imp 15 6
z
s 17
+ 18 2
v n1
* 18 20
s 21
= 19 22
imp 23 6
all 24
imp 25 6
v n2
* 2 22
+ 28 17
= 27 29
imp 30 6
all 31
imp 32 6
imp 33 6
imp 26 34
imp 35 6
v n4
s 37
+ 38 2
v n5
s 40
* 41 20
s 42
= 39 43
imp 44 6
all 45
imp 46 6
* 2 43
+ 48 37
= 27 49
imp 50 6
all 51
imp 52 6
imp 53 6
imp 47 54
imp 55 6
s 20
+ 57 2
v n6
= 58 59
imp 60 6
all 61
imp 62 6
s 27
+ 64 2
s 10
* 66 37
s 67
= 65 68
imp 69 6
all 70
imp 71 6
* 2 68
+ 73 27
= 40 74
imp 75 6
all 76
imp 77 6
imp 78 6
imp 72 79
imp 80 6
v n21
* 41 82
s 83
= 65 84
imp 85 6
all 86
imp 87 6
v n22
* 2 84
+ 90 27
= 89 91
imp 92 6
all 93
imp 94 6
imp 95 6
imp 88 96
imp 97 6
v n10
s 99
+ 100 2
= 101 40
imp 102 6
all 103
imp 104 6
= 2 17
imp 105 106
+ 40 2
= 108 99
imp 109 6
all 110
imp 111 6
+ 4 10
v n13
= 113 114
s 18
+ 116 2
= 117 22
imp 118 6
all 119
imp 120 6
+ 28 18
= 27 122
imp 123 6
all 124
imp 125 6
imp 126 6
imp 121 127
imp 128 6
v n18
= 65 130
imp 131 6
all 132
imp 133 6
* 64 10
s 135
= 58 136
imp 137 6
all 138
imp 139 6
* 2 136
+ 141 20
= 37 142
imp 143 6
all 144
imp 145 6
imp 146 6
imp 140 147
imp 148 6
* 64 20
s 150
+ 151 2
s 64
* 153 10
s 154
= 152 155
imp 156 6
all 157
imp 158 6
* 2 155
+ 160 150
= 37 161
imp 162 6
all 163
imp 164 6
imp 165 6
imp 159 166
imp 167 6
imp 149 168
imp 134 169
all 170
all 171
+ 41 2
v n16
s 174
* 175 20
s 176
= 173 177
imp 178 6
all 179
imp 180 6
* 2 177
+ 182 40
= 27 183
imp 184 6
all 185
imp 186 6
imp 187 6
imp 181 188
imp 189 6
imp 190 6
imp 172 191
imp 192 6
imp 193 6
imp 129 194
imp 195 6
imp 196 6
all 197
imp 198 6
imp 199 6
all 200
imp 201 6
= 65 114
imp 203 6
all 204
imp 205 6
imp 206 169
all 207
all 208
s 12
* 210 20
s 211
= 39 212
imp 213 6
all 214
imp 215 6
* 2 212
+ 217 37
= 27 218
imp 219 6
all 220
imp 221 6
imp 222 6
imp 216 223
imp 224 6
imp 225 6
imp 209 226
imp 227 6
imp 228 6
imp 129 229
imp 230 6
imp 231 6
all 232
imp 233 6
imp 234 6
all 235
imp 236 6
= 65 4
imp 238 6
all 239
imp 240 6
imp 241 169
all 242
all 243
+ 66 2
s 59
* 246 20
s 247
= 245 248
imp 249 6
all 250
imp 251 6
* 2 248
+ 253 10
= 27 254
imp 255 6
all 256
imp 257 6
imp 258 6
imp 252 259
imp 260 6
imp 261 6
imp 244 262
imp 263 6
imp 264 6
imp 129 265
imp 266 6
imp 267 6
all 268
imp 269 6
imp 270 6
all 271
imp 272 6
* 20 2
* 274 37
= 275 27
imp 276 6
imp 273 277
imp 278 6
imp 279 6
imp 237 280
imp 281 6
imp 282 6
imp 202 283
imp 284 6
imp 285 6
imp 115 286
imp 287 6
imp 288 6
all 289
imp 290 6
imp 291 6
all 292
imp 293 6
imp 294 6
all 295
imp 296 6
imp 297 6
all 298
imp 299 6
imp 112 300
imp 301 6
imp 107 302
imp 303 6
= 27 274
imp 305 6
imp 304 306
imp 307 6
imp 308 6
imp 98 309
imp 310 6
imp 311 6
all 312
imp 313 6
imp 314 6
all 315
imp 316 6
+ 27 20
s 318
+ 319 2
s 66
* 321 37
s 322
= 320 323
imp 324 6
all 325
imp 326 6
* 2 323
+ 328 318
= 40 329
imp 330 6
all 331
imp 332 6
imp 333 6
imp 327 334
imp 335 6
imp 336 6
imp 317 337
imp 338 6
imp 339 6
imp 81 340
imp 341 6
imp 342 6
all 343
imp 344 6
imp 345 6
all 346
imp 347 6
imp 63 348
all 349
imp 350 6
imp 56 351
imp 352 6
imp 353 6
imp 36 354
imp 355 6
imp 356 6
all 357
imp 358 6
imp 359 6
all 360
imp 361 6
= 245 43
imp 363 6
all 364
imp 365 6
+ 48 10
= 27 367
imp 368 6
all 369
imp 370 6
imp 371 6
imp 366 372
imp 373 6
v n19
* 41 375
s 376
= 65 377
imp 378 6
all 379
imp 380 6
v n20
* 2 377
+ 383 27
= 382 384
imp 385 6
all 386
imp 387 6
imp 388 6
imp 381 389
imp 390 6
imp 391 309
imp 392 6
imp 393 6
all 394
imp 395 6
imp 396 6
all 397
imp 398 6
imp 399 337
imp 400 6
imp 401 6
imp 81 402
imp 403 6
imp 404 6
all 405
imp 406 6
imp 407 6
all 408
imp 409 6
imp 63 410
all 411
imp 412 6
imp 374 413
imp 414 6
imp 415 6
imp 36 416
imp 417 6
imp 418 6
all 419
imp 420 6
imp 421 6
all 422
imp 423 6
* 27 4
+ 2 425
= 20 426
imp 424 427
imp 362 428
imp 16 429
all 430
all 431
all 432
* 100 20
s 434
= 3 435
imp 436 6
all 437
imp 438 6
* 2 435
+ 440 0
= 27 441
imp 442 6
all 443
imp 444 6
imp 445 6
imp 439 446
imp 447 6
= 58 12
imp 449 6
all 450
imp 451 6
s 130
+ 453 2
v n17
= 454 455
imp 456 6
all 457
imp 458 6
imp 459 106
+ 455 2
= 461 130
imp 462 6
all 463
imp 464 6
+ 382 10
= 466 82
v n26
= 65 468
imp 469 6
all 470
imp 471 6
imp 472 169
all 473
all 474
v n24
s 476
* 477 20
s 478
= 173 479
imp 480 6
all 481
imp 482 6
* 2 479
+ 484 40
= 27 485
imp 486 6
all 487
imp 488 6
imp 489 6
imp 483 490
imp 491 6
imp 492 6
imp 475 493
imp 494 6
imp 495 6
imp 129 496
imp 497 6
imp 498 6
all 499
imp 500 6
imp 501 6
all 502
imp 503 6
v n25
= 65 505
imp 506 6
all 507
imp 508 6
imp 509 169
all 510
all 511
v n23
s 513
* 514 20
s 515
= 39 516
imp 517 6
all 518
imp 519 6
* 2 516
+ 521 37
= 27 522
imp 523 6
all 524
imp 525 6
imp 526 6
imp 520 527
imp 528 6
imp 529 6
imp 512 530
imp 531 6
imp 532 6
imp 129 533
imp 534 6
imp 535 6
all 536
imp 537 6
imp 538 6
all 539
imp 540 6
imp 541 280
imp 542 6
imp 543 6
imp 504 544
imp 545 6
imp 546 6
imp 467 547
imp 548 6
imp 549 6
all 550
imp 551 6
imp 552 6
all 553
imp 554 6
imp 555 6
all 556
imp 557 6
imp 558 6
all 559
imp 560 6
imp 465 561
imp 562 6
imp 460 563
imp 564 6
+ 2 2
= 455 566
imp 567 6
all 568
imp 569 6
= 27 2
imp 570 571
imp 570 6
= 27 17
imp 573 574
imp 575 6
imp 572 576
imp 577 6
imp 578 6
imp 565 579
imp 580 6
imp 581 6
all 582
imp 583 6
+ 175 2
= 585 0
imp 586 6
all 587
imp 588 6
imp 589 106
+ 0 2
= 591 174
imp 592 6
all 593
imp 594 6
+ 99 10
= 596 375
= 65 476
imp 598 6
all 599
imp 600 6
imp 601 169
all 602
all 603
s 89
* 605 20
s 606
= 173 607
imp 608 6
all 609
imp 610 6
* 2 607
+ 612 40
= 27 613
imp 614 6
all 615
imp 616 6
imp 617 6
imp 611 618
imp 619 6
imp 620 6
imp 604 621
imp 622 6
imp 623 6
imp 129 624
imp 625 6
imp 626 6
all 627
imp 628 6
imp 629 6
all 630
imp 631 6
v n15
= 65 633
imp 634 6
all 635
imp 636 6
imp 637 169
all 638
all 639
s 114
* 641 20
s 642
= 39 643
imp 644 6
all 645
imp 646 6
* 2 643
+ 648 37
= 27 649
imp 650 6
all 651
imp 652 6
imp 653 6
imp 647 654
imp 655 6
imp 656 6
imp 640 657
imp 658 6
imp 659 6
imp 129 660
imp 661 6
imp 662 6
all 663
imp 664 6
imp 665 6
all 666
imp 667 6
imp 668 280
imp 669 6
imp 670 6
imp 632 671
imp 672 6
imp 673 6
imp 597 674
imp 675 6
imp 676 6
all 677
imp 678 6
imp 679 6
all 680
imp 681 6
imp 682 6
all 683
imp 684 6
imp 685 6
all 686
imp 687 6
imp 595 688
imp 689 6
imp 590 690
imp 691 6
= 10 274
imp 693 6
imp 692 694
imp 695 6
imp 696 6
imp 584 697
imp 698 6
imp 699 6
all 700
imp 701 6
imp 702 6
all 703
imp 704 6
* 41 130
s 706
= 58 707
imp 708 6
all 709
imp 710 6
* 2 707
+ 712 20
= 375 713
imp 714 6
all 715
imp 716 6
imp 717 6
imp 711 718
imp 719 6
imp 720 306
imp 721 6
imp 722 6
imp 705 723
imp 724 6
imp 725 6
all 726
imp 727 6
imp 728 6
all 729
imp 730 6
imp 731 337
imp 732 6
imp 733 6
imp 81 734
imp 735 6
imp 736 6
all 737
imp 738 6
imp 739 6
all 740
imp 741 6
imp 452 742
all 743
imp 744 6
imp 448 745
imp 746 6
imp 747 6
imp 36 748
imp 749 6
imp 750 6
all 751
imp 752 6
imp 753 6
all 754
imp 755 6
+ 246 2
= 757 435
imp 758 6
all 759
imp 760 6
+ 440 59
= 27 762
imp 763 6
all 764
imp 765 6
imp 766 6
imp 761 767
imp 768 6
* 41 174
s 770
= 58 771
imp 772 6
all 773
imp 774 6
* 2 771
+ 776 20
= 455 777
imp 778 6
all 779
imp 780 6
imp 781 6
imp 775 782
imp 783 6
imp 784 306
imp 785 6
imp 786 6
imp 705 787
imp 788 6
imp 789 6
all 790
imp 791 6
imp 792 6
all 793
imp 794 6
imp 795 337
imp 796 6
imp 797 6
imp 81 798
imp 799 6
imp 800 6
all 801
imp 802 6
imp 803 6
all 804
imp 805 6
imp 452 806
all 807
imp 808 6
imp 769 809
imp 810 6
imp 811 6
imp 36 812
imp 813 6
imp 814 6
all 815
imp 816 6
imp 817 6
all 818
imp 819 6
+ 210 2
= 821 99
imp 822 6
all 823
imp 824 6
imp 825 106
+ 99 2
= 827 12
imp 828 6
all 829
imp 830 6
+ 114 10
v n14
= 832 833
= 65 375
imp 835 6
all 836
imp 837 6
imp 838 169
all 839
all 840
s 455
* 842 20
s 843
= 173 844
imp 845 6
all 846
imp 847 6
* 2 844
+ 849 40
= 27 850
imp 851 6
all 852
imp 853 6
imp 854 6
imp 848 855
imp 856 6
imp 857 6
imp 841 858
imp 859 6
imp 860 6
imp 129 861
imp 862 6
imp 863 6
all 864
imp 865 6
imp 866 6
all 867
imp 868 6
= 39 177
imp 870 6
all 871
imp 872 6
+ 182 37
= 27 874
imp 875 6
all 876
imp 877 6
imp 878 6
imp 873 879
imp 880 6
imp 881 6
imp 172 882
imp 883 6
imp 884 6
imp 129 885
imp 886 6
imp 887 6
all 888
imp 889 6
imp 890 6
all 891
imp 892 6
imp 893 280
imp 894 6
imp 895 6
imp 869 896
imp 897 6
imp 898 6
imp 834 899
imp 900 6
imp 901 6
all 902
imp 903 6
imp 904 6
all 905
imp 906 6
imp 907 6
all 908
imp 909 6
imp 910 6
all 911
imp 912 6
imp 831 913
imp 914 6
imp 826 915
imp 916 6
= 99 566
imp 918 6
all 919
imp 920 6
imp 921 571
imp 921 6
imp 923 574
imp 924 6
imp 922 925
imp 926 6
imp 927 6
imp 917 928
imp 929 6
imp 930 6
all 931
imp 932 6
v n9
s 934
* 935 114
s 936
= 58 937
imp 938 6
all 939
imp 940 6
* 2 937
+ 942 20
= 833 943
imp 944 6
all 945
imp 946 6
imp 947 6
imp 941 948
imp 949 6
= 37 274
imp 951 6
imp 950 952
imp 953 6
imp 954 6
imp 933 955
imp 956 6
imp 957 6
all 958
imp 959 6
imp 960 6
all 961
imp 962 6
* 935 12
s 964
= 58 965
imp 966 6
all 967
imp 968 6
v n12
* 2 965
+ 971 20
= 970 972
imp 973 6
all 974
imp 975 6
imp 976 6
imp 969 977
imp 978 6
imp 979 694
imp 980 6
imp 981 6
imp 933 982
imp 983 6
imp 984 6
all 985
imp 986 6
imp 987 6
all 988
imp 989 6
+ 935 2
= 991 18
imp 992 6
all 993
imp 994 6
imp 995 106
= 19 934
imp 997 6
all 998
imp 999 6
+ 18 10
= 1001 970
= 65 455
imp 1003 6
all 1004
imp 1005 6
imp 1006 169
all 1007
all 1008
s 633
* 1010 20
s 1011
= 173 1012
imp 1013 6
all 1014
imp 1015 6
* 2 1012
+ 1017 40
= 27 1018
imp 1019 6
all 1020
imp 1021 6
imp 1022 6
imp 1016 1023
imp 1024 6
imp 1025 6
imp 1009 1026
imp 1027 6
imp 1028 6
imp 129 1029
imp 1030 6
imp 1031 6
all 1032
imp 1033 6
imp 1034 6
all 1035
imp 1036 6
= 65 18
imp 1038 6
all 1039
imp 1040 6
imp 1041 169
all 1042
all 1043
* 116 20
s 1045
= 39 1046
imp 1047 6
all 1048
imp 1049 6
* 2 1046
+ 1051 37
= 27 1052
imp 1053 6
all 1054
imp 1055 6
imp 1056 6
imp 1050 1057
imp 1058 6
imp 1059 6
imp 1044 1060
imp 1061 6
imp 1062 6
imp 129 1063
imp 1064 6
imp 1065 6
all 1066
imp 1067 6
imp 1068 6
all 1069
imp 1070 6
imp 1071 280
imp 1072 6
imp 1073 6
imp 1037 1074
imp 1075 6
imp 1076 6
imp 1002 1077
imp 1078 6
imp 1079 6
all 1080
imp 1081 6
imp 1082 6
all 1083
imp 1084 6
imp 1085 6
all 1086
imp 1087 6
imp 1088 6
all 1089
imp 1090 6
imp 1000 1091
imp 1092 6
imp 996 1093
imp 1094 6
imp 1095 306
imp 1096 6
imp 1097 6
imp 933 1098
imp 1099 6
imp 1100 6
all 1101
imp 1102 6
imp 1103 6
all 1104
imp 1105 6
+ 37 20
+ 10 27
* 40 2
+ 1108 1109
= 1107 1110
imp 1106 1111
imp 990 1112
imp 963 1113
imp 820 1114
imp 756 1115
imp 433 1116
imp 9 1117
all 1118
all 1119
all 1120
all 1121
all 1122
all 1123
all 1124
all 1125
all 1126
all 1127
all 1128
all 1129"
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
= 456 239
imp 2065 89
all 2066
imp 2067 89
+ 244 0
= 17 2069
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
imp 2068 2074
imp 2075 89
* 296 327
s 2077
= 169 2078
imp 2079 89
all 2080
imp 2081 89
* 1 2078
+ 2083 17
= 253 2084
imp 2085 89
all 2086
imp 2087 89
imp 2088 89
imp 2082 2089
imp 2090 89
+ 299 1
= 2092 234
imp 2093 89
all 2094
imp 2095 89
imp 2096 191
+ 234 1
= 2098 298
imp 2099 89
all 2100
imp 2101 89
+ 298 112
= 2103 1035
v n16
= 169 2105
imp 2106 89
all 2107
imp 2108 89
imp 2109 292
all 2110
all 2111
s 1148
* 2113 5
s 2114
= 297 2115
imp 2116 89
all 2117
imp 2118 89
* 1 2115
+ 2120 234
= 17 2121
imp 2122 89
all 2123
imp 2124 89
imp 2125 89
imp 2119 2126
imp 2127 89
imp 2128 89
imp 2112 2129
imp 2130 89
imp 2131 89
imp 252 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
= 336 1478
imp 2141 89
all 2142
imp 2143 89
+ 1483 127
= 17 2145
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
imp 2144 2150
imp 2151 89
imp 2152 89
imp 1475 2153
imp 2154 89
imp 2155 89
imp 252 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 2164 1618
imp 2165 89
imp 2166 89
imp 2140 2167
imp 2168 89
imp 2169 89
imp 2104 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2102 2184
imp 2185 89
imp 2097 2186
imp 2187 89
= 17 59
imp 2189 89
imp 2188 2190
imp 2191 89
imp 2192 89
imp 2091 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
s 18
+ 2202 1
s 373
* 2204 127
s 2205
= 2203 2206
imp 2207 89
all 2208
imp 2209 89
* 1 2206
+ 2211 18
= 234 2212
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
imp 2210 2217
imp 2218 89
imp 2219 89
imp 2201 2220
imp 2221 89
imp 2222 89
imp 692 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 1230 2231
all 2232
imp 2233 89
imp 2076 2234
imp 2235 89
imp 2236 89
imp 2076 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
all 2245
all 2246
all 2247
* 335 375
s 2249
= 169 2250
imp 2251 89
all 2252
imp 2253 89
* 1 2250
+ 2255 17
= 337 2256
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
imp 2254 2261
imp 2262 89
imp 1460 191
imp 1538 1618
imp 2265 89
imp 2266 89
imp 1503 2267
imp 2268 89
imp 2269 89
imp 1468 2270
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
imp 2281 89
all 2282
imp 2283 89
imp 1466 2284
imp 2285 89
imp 2264 2286
imp 2287 89
imp 2288 2190
imp 2289 89
imp 2290 89
imp 2263 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
all 2302
all 2303
all 2304
all 2305
= 7 375
imp 2307 89
all 2308
imp 2309 89
* 296 1156
s 2311
= 169 2312
imp 2313 89
all 2314
imp 2315 89
* 1 2312
+ 2317 17
= 1119 2318
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
imp 2316 2323
imp 2324 89
+ 1476 1
= 2326 234
imp 2327 89
all 2328
imp 2329 89
imp 2330 191
= 2098 1035
imp 2332 89
all 2333
imp 2334 89
= 2103 1148
v n19
= 169 2337
imp 2338 89
all 2339
imp 2340 89
imp 2341 292
all 2342
all 2343
v n17
s 2345
* 2346 5
s 2347
= 297 2348
imp 2349 89
all 2350
imp 2351 89
* 1 2348
+ 2353 234
= 17 2354
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
imp 2352 2359
imp 2360 89
imp 2361 89
imp 2344 2362
imp 2363 89
imp 2364 89
imp 252 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 2167
imp 2374 89
imp 2375 89
imp 2336 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 2335 2390
imp 2391 89
imp 2331 2392
imp 2393 89
imp 2394 2190
imp 2395 89
imp 2396 89
imp 2325 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 2405 2220
imp 2406 89
imp 2407 89
imp 692 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
imp 2310 2416
all 2417
imp 2418 89
imp 1425 2419
imp 2420 89
imp 2421 89
imp 2076 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
* 296 337
s 2431
= 169 2432
imp 2433 89
all 2434
imp 2435 89
* 1 2432
+ 2437 17
= 298 2438
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
imp 2436 2443
imp 2444 89
+ 376 1
= 2446 234
imp 2447 89
all 2448
imp 2449 89
imp 2450 191
= 2098 375
imp 2452 89
all 2453
imp 2454 89
= 2103 327
= 297 1159
imp 2457 89
all 2458
imp 2459 89
+ 1164 234
= 17 2461
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
imp 2460 2466
imp 2467 89
imp 2468 89
imp 1155 2469
imp 2470 89
imp 2471 89
imp 252 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 2480 2167
imp 2481 89
imp 2482 89
imp 2456 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 2455 2497
imp 2498 89
imp 2451 2499
imp 2500 89
imp 2501 2190
imp 2502 89
imp 2503 89
imp 2445 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
s 233
+ 2513 1
* 1643 5
s 2515
= 2514 2516
imp 2517 89
all 2518
imp 2519 89
* 1 2516
+ 2521 233
= 17 2522
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
imp 2520 2527
imp 2528 89
= 7 376
imp 2530 89
all 2531
imp 2532 89
imp 2533 2416
all 2534
imp 2535 89
imp 2529 2536
imp 2537 89
imp 2538 89
imp 2076 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 2512 2547
imp 2430 2548
all 2549
all 2550
all 2551
all 2552
all 2553
all 2554
= 7 234
imp 2556 89
all 2557
imp 2558 89
* 296 1035
s 2560
= 169 2561
imp 2562 89
all 2563
imp 2564 89
* 1 2561
+ 2566 17
= 1156 2567
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
imp 2565 2572
imp 2573 89
+ 1511 1
= 2575 234
imp 2576 89
all 2577
imp 2578 89
imp 2579 191
= 2098 253
imp 2581 89
all 2582
imp 2583 89
= 2103 1119
v n18
= 169 2586
imp 2587 89
all 2588
imp 2589 89
imp 2590 292
all 2591
all 2592
s 2105
* 2594 5
s 2595
= 297 2596
imp 2597 89
all 2598
imp 2599 89
* 1 2596
+ 2601 234
= 17 2602
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
imp 2600 2607
imp 2608 89
imp 2609 89
imp 2593 2610
imp 2611 89
imp 2612 89
imp 252 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 2621 2167
imp 2622 89
imp 2623 89
imp 2585 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2584 2638
imp 2639 89
imp 2580 2640
imp 2641 89
imp 2642 2190
imp 2643 89
imp 2644 89
imp 2574 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2653 2220
imp 2654 89
imp 2655 89
imp 692 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
imp 2559 2664
all 2665
imp 2666 89
imp 896 2667
imp 2668 89
imp 2669 89
imp 2076 2670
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
all 2681
all 2682
all 2683
all 2684
+ 1120 1
= 2686 1156
imp 2687 89
all 2688
imp 2689 89
imp 2690 191
+ 1156 1
= 2692 1119
imp 2693 89
all 2694
imp 2695 89
+ 1111 112
= 2697 2105
v n21
= 169 2699
imp 2700 89
all 2701
imp 2702 89
imp 2703 292
all 2704
all 2705
s 2337
* 2707 5
s 2708
= 297 2709
imp 2710 89
all 2711
imp 2712 89
* 1 2709
+ 2714 234
= 17 2715
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
imp 2713 2720
imp 2721 89
imp 2722 89
imp 2706 2723
imp 2724 89
imp 2725 89
imp 252 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
v n20
= 169 2735
imp 2736 89
all 2737
imp 2738 89
imp 2739 292
all 2740
all 2741
s 2586
* 2743 5
s 2744
= 336 2745
imp 2746 89
all 2747
imp 2748 89
* 1 2745
+ 2750 127
= 17 2751
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
imp 2749 2756
imp 2757 89
imp 2758 89
imp 2742 2759
imp 2760 89
imp 2761 89
imp 252 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2770 1618
imp 2771 89
imp 2772 89
imp 2734 2773
imp 2774 89
imp 2775 89
imp 2698 2776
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
imp 2696 2790
imp 2791 89
imp 2691 2792
imp 2793 89
= 1156 2043
imp 2795 89
all 2796
imp 2797 89
= 17 1
imp 2798 2799
imp 2798 89
= 17 0
imp 2801 2802
imp 2803 89
imp 2800 2804
imp 2805 89
imp 2806 89
imp 2794 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
= 2326 337
imp 2813 89
all 2814
imp 2815 89
imp 2816 191
+ 337 1
= 2818 1035
imp 2819 89
all 2820
imp 2821 89
+ 253 112
= 2823 1148
= 336 1122
imp 2825 89
all 2826
imp 2827 89
+ 1127 127
= 17 2829
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
imp 2828 2834
imp 2835 89
imp 2836 89
imp 1118 2837
imp 2838 89
imp 2839 89
imp 252 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
all 2846
imp 2847 89
imp 2848 1618
imp 2849 89
imp 2850 89
imp 2373 2851
imp 2852 89
imp 2853 89
imp 2824 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2822 2868
imp 2869 89
imp 2817 2870
imp 2871 89
= 112 59
imp 2873 89
imp 2872 2874
imp 2875 89
imp 2876 89
imp 2812 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
= 7 2561
imp 2886 89
all 2887
imp 2888 89
+ 2566 5
= 1156 2890
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
imp 2889 2895
imp 2896 89
imp 2897 2190
imp 2898 89
imp 2899 89
imp 2885 2900
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
imp 2908 2220
imp 2909 89
imp 2910 89
imp 692 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 1230 2919
all 2920
imp 2921 89
imp 1329 2922
imp 2923 89
imp 2924 89
imp 2076 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 2933 191
all 2934
all 2935
all 2936
all 2937
all 2938
* 296 253
s 2940
= 169 2941
imp 2942 89
all 2943
imp 2944 89
* 1 2941
+ 2946 17
= 1035 2947
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
imp 2945 2952
imp 2953 89
+ 1043 1
= 2955 234
imp 2956 89
all 2957
imp 2958 89
imp 2959 191
= 2098 327
imp 2961 89
all 2962
imp 2963 89
= 2103 1156
= 169 2345
imp 2966 89
all 2967
imp 2968 89
imp 2969 292
all 2970
all 2971
s 1111
* 2973 5
s 2974
= 297 2975
imp 2976 89
all 2977
imp 2978 89
* 1 2975
+ 2980 234
= 17 2981
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
imp 2979 2986
imp 2987 89
imp 2988 89
imp 2972 2989
imp 2990 89
imp 2991 89
imp 252 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 3000 2167
imp 3001 89
imp 3002 89
imp 2965 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
imp 2964 3017
imp 3018 89
imp 2960 3019
imp 3020 89
imp 3021 2190
imp 3022 89
imp 3023 89
imp 2954 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 3032 2220
imp 3033 89
imp 3034 89
imp 692 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 1230 3043
all 3044
imp 3045 89
imp 1329 3046
imp 3047 89
imp 3048 89
imp 2076 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3057 191
all 3058
all 3059
all 3060
all 3061
= 7 296
imp 3063 89
all 3064
imp 3065 89
+ 2113 1
= 3067 1119
imp 3068 89
all 3069
imp 3070 89
imp 3071 191
+ 1119 1
= 3073 1148
imp 3074 89
all 3075
imp 3076 89
+ 2105 112
= 3078 2345
v n22
= 169 3080
imp 3081 89
all 3082
imp 3083 89
imp 3084 292
all 3085
all 3086
s 2735
* 3088 5
s 3089
= 297 3090
imp 3091 89
all 3092
imp 3093 89
* 1 3090
+ 3095 234
= 17 3096
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
imp 3094 3101
imp 3102 89
imp 3103 89
imp 3087 3104
imp 3105 89
imp 3106 89
imp 252 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
= 336 2709
imp 3116 89
all 3117
imp 3118 89
+ 2714 127
= 17 3120
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
imp 3119 3125
imp 3126 89
imp 3127 89
imp 2706 3128
imp 3129 89
imp 3130 89
imp 252 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 3139 1618
imp 3140 89
imp 3141 89
imp 3115 3142
imp 3143 89
imp 3144 89
imp 3079 3145
imp 3146 89
imp 3147 89
all 3148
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
imp 3077 3159
imp 3160 89
imp 3072 3161
imp 3162 89
= 1119 2043
imp 3164 89
all 3165
imp 3166 89
imp 3167 2799
imp 3167 89
imp 3169 2802
imp 3170 89
imp 3168 3171
imp 3172 89
imp 3173 89
imp 3163 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
+ 1157 1
= 3180 337
imp 3181 89
all 3182
imp 3183 89
imp 3184 191
= 2818 1156
imp 3186 89
all 3187
imp 3188 89
= 2823 1111
= 297 2745
imp 3191 89
all 3192
imp 3193 89
+ 2750 234
= 17 3195
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
imp 3194 3200
imp 3201 89
imp 3202 89
imp 2742 3203
imp 3204 89
imp 3205 89
imp 252 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3214 2851
imp 3215 89
imp 3216 89
imp 3190 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
imp 3189 3231
imp 3232 89
imp 3185 3233
imp 3234 89
imp 3235 2874
imp 3236 89
imp 3237 89
imp 3179 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
= 7 2312
imp 3247 89
all 3248
imp 3249 89
+ 2317 5
= 1119 3251
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
imp 3250 3256
imp 3257 89
imp 3258 2190
imp 3259 89
imp 3260 89
imp 3246 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 3269 2220
imp 3270 89
imp 3271 89
imp 692 3272
imp 3273 89
imp 3274 89
all 3275
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
imp 3066 3280
all 3281
imp 3282 89
imp 1356 3283
imp 3284 89
imp 3285 89
imp 2076 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
= 336 378
imp 3295 89
all 3296
imp 3297 89
+ 383 127
= 17 3299
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
imp 3298 3304
imp 3305 89
= 7 337
imp 3307 89
all 3308
imp 3309 89
+ 2594 1
= 3311 1111
imp 3312 89
all 3313
imp 3314 89
imp 3315 191
+ 1111 1
= 3317 2105
imp 3318 89
all 3319
imp 3320 89
+ 2586 112
= 3322 2337
v n24
= 169 3324
imp 3325 89
all 3326
imp 3327 89
imp 3328 292
all 3329
all 3330
s 3080
* 3332 5
s 3333
= 297 3334
imp 3335 89
all 3336
imp 3337 89
* 1 3334
+ 3339 234
= 17 3340
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
imp 3338 3345
imp 3346 89
imp 3347 89
imp 3331 3348
imp 3349 89
imp 3350 89
imp 252 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
v n23
= 169 3360
imp 3361 89
all 3362
imp 3363 89
imp 3364 292
all 3365
all 3366
s 2699
* 3368 5
s 3369
= 336 3370
imp 3371 89
all 3372
imp 3373 89
* 1 3370
+ 3375 127
= 17 3376
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
imp 3374 3381
imp 3382 89
imp 3383 89
imp 3367 3384
imp 3385 89
imp 3386 89
imp 252 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 3395 1618
imp 3396 89
imp 3397 89
imp 3359 3398
imp 3399 89
imp 3400 89
imp 3323 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 3321 3415
imp 3416 89
imp 3316 3417
imp 3418 89
= 1111 2043
imp 3420 89
all 3421
imp 3422 89
imp 3423 2799
imp 3423 89
imp 3425 2802
imp 3426 89
imp 3424 3427
imp 3428 89
imp 3429 89
imp 3419 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
= 3067 337
imp 3436 89
all 3437
imp 3438 89
imp 3439 191
= 2818 1148
imp 3441 89
all 3442
imp 3443 89
= 2823 2345
imp 3115 2851
imp 3446 89
imp 3447 89
imp 3445 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
imp 3444 3462
imp 3463 89
imp 3440 3464
imp 3465 89
imp 3466 2874
imp 3467 89
imp 3468 89
imp 3435 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
* 296 1148
s 3478
= 7 3479
imp 3480 89
all 3481
imp 3482 89
* 1 3479
+ 3484 5
= 1111 3485
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
imp 3483 3490
imp 3491 89
imp 3492 2190
imp 3493 89
imp 3494 89
imp 3477 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
imp 3503 2220
imp 3504 89
imp 3505 89
imp 692 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 3310 3514
all 3515
imp 3516 89
imp 3306 3517
imp 3518 89
imp 3519 89
imp 2076 3520
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
= 2326 253
imp 3529 89
all 3530
imp 3531 89
imp 3532 191
+ 253 1
= 3534 1035
imp 3535 89
all 3536
imp 3537 89
+ 1119 112
= 3539 1148
= 336 2596
imp 3541 89
all 3542
imp 3543 89
+ 2601 127
= 17 3545
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
imp 3544 3550
imp 3551 89
imp 3552 89
imp 2593 3553
imp 3554 89
imp 3555 89
imp 252 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 3564 1618
imp 3565 89
imp 3566 89
imp 2373 3567
imp 3568 89
imp 3569 89
imp 3540 3570
imp 3571 89
imp 3572 89
all 3573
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
imp 3538 3584
imp 3585 89
imp 3533 3586
imp 3587 89
= 253 2043
imp 3589 89
all 3590
imp 3591 89
imp 3592 2799
imp 3592 89
imp 3594 2802
imp 3595 89
imp 3593 3596
imp 3597 89
imp 3598 89
imp 3588 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
= 2955 298
imp 3605 89
all 3606
imp 3607 89
imp 3608 191
+ 298 1
= 3610 327
imp 3611 89
all 3612
imp 3613 89
+ 1035 112
= 3615 1156
= 336 2115
imp 3617 89
all 3618
imp 3619 89
+ 2120 127
= 17 3621
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
imp 3620 3626
imp 3627 89
imp 3628 89
imp 2112 3629
imp 3630 89
imp 3631 89
imp 252 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 3640 1618
imp 3641 89
imp 3642 89
imp 3000 3643
imp 3644 89
imp 3645 89
imp 3616 3646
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
imp 3657 89
all 3658
imp 3659 89
imp 3614 3660
imp 3661 89
imp 3609 3662
imp 3663 89
imp 3664 2874
imp 3665 89
imp 3666 89
imp 3604 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
* 376 327
s 3676
= 7 3677
imp 3678 89
all 3679
imp 3680 89
* 1 3677
+ 3682 5
= 253 3683
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
imp 3681 3688
imp 3689 89
imp 3690 2190
imp 3691 89
imp 3692 89
imp 3675 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
= 17 8
imp 3702 89
imp 3701 3703
imp 3704 89
imp 3705 89
imp 3528 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3294 3714
all 3715
all 3716
all 3717
all 3718
all 3719
all 3720
imp 3066 2664
all 3722
imp 3723 89
imp 1356 3724
imp 3725 89
imp 3726 89
imp 2076 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
* 296 1119
s 3736
= 169 3737
imp 3738 89
all 3739
imp 3740 89
* 1 3737
+ 3742 17
= 1148 3743
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
imp 3741 3748
imp 3749 89
= 3180 234
imp 3751 89
all 3752
imp 3753 89
imp 3754 191
= 2098 1156
imp 3756 89
all 3757
imp 3758 89
= 2103 1111
imp 3214 2167
imp 3761 89
imp 3762 89
imp 3760 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 3759 3777
imp 3778 89
imp 3755 3779
imp 3780 89
imp 3781 2190
imp 3782 89
imp 3783 89
imp 3750 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 3792 2220
imp 3793 89
imp 3794 89
imp 692 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 3310 3803
all 3804
imp 3805 89
imp 3306 3806
imp 3807 89
imp 3808 89
imp 2076 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
* 376 298
s 3818
= 169 3819
imp 3820 89
all 3821
imp 3822 89
* 1 3819
+ 3824 17
= 327 3825
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
imp 3823 3830
imp 3831 89
imp 1101 191
imp 1184 1618
imp 3834 89
imp 3835 89
imp 1147 3836
imp 3837 89
imp 3838 89
imp 1110 3839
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
imp 1108 3853
imp 3854 89
imp 3833 3855
imp 3856 89
imp 3857 2190
imp 3858 89
imp 3859 89
imp 3832 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3868 3703
imp 3869 89
imp 3870 89
imp 3817 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 3735 3879
all 3880
all 3881
all 3882
all 3883
all 3884
= 3180 1035
imp 3886 89
all 3887
imp 3888 89
imp 3889 191
+ 1035 1
= 3891 1156
imp 3892 89
all 3893
imp 3894 89
+ 1148 112
= 3896 1111
= 336 2348
imp 3898 89
all 3899
imp 3900 89
+ 2353 127
= 17 3902
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
imp 3901 3907
imp 3908 89
imp 3909 89
imp 2344 3910
imp 3911 89
imp 3912 89
imp 252 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 3921 1618
imp 3922 89
imp 3923 89
imp 3214 3924
imp 3925 89
imp 3926 89
imp 3897 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 3895 3941
imp 3942 89
imp 3890 3943
imp 3944 89
= 1035 2043
imp 3946 89
all 3947
imp 3948 89
imp 3949 2799
imp 3949 89
imp 3951 2802
imp 3952 89
imp 3950 3953
imp 3954 89
imp 3955 89
imp 3945 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
= 2575 337
imp 3962 89
all 3963
imp 3964 89
imp 3965 191
= 2818 253
imp 3967 89
all 3968
imp 3969 89
= 2823 1119
imp 2621 2851
imp 3972 89
imp 3973 89
imp 3971 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 3970 3988
imp 3989 89
imp 3966 3990
imp 3991 89
imp 3992 2874
imp 3993 89
imp 3994 89
imp 3961 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
= 7 2941
imp 4004 89
all 4005
imp 4006 89
+ 2946 5
= 1035 4008
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
imp 4007 4013
imp 4014 89
imp 4015 2874
imp 4016 89
imp 4017 89
imp 4003 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
imp 2954 2193
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
* 127 1
= 5 4035
imp 4034 4036
imp 4026 4037
imp 1911 4038
all 4039
all 4040
all 4041
imp 2310 3514
all 4043
imp 4044 89
imp 1425 4045
imp 4046 89
imp 4047 89
imp 2076 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
= 169 3479
imp 4057 89
all 4058
imp 4059 89
+ 3484 17
= 1111 4061
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
imp 4060 4066
imp 4067 89
imp 4068 3784
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 4076 2220
imp 4077 89
imp 4078 89
imp 692 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 2310 4087
all 4088
imp 4089 89
imp 1390 4090
imp 4091 89
imp 4092 89
imp 2076 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
= 5 478
imp 4101 4102
imp 4056 4103
all 4104
all 4105
imp 4042 4106
all 4107
all 4108
all 4109
all 4110
all 4111
all 4112
= 127 2043
imp 4114 89
all 4115
imp 4116 89
imp 4117 2799
imp 4117 89
imp 4119 2802
imp 4120 89
imp 4118 4121
imp 4122 89
imp 4123 89
imp 2288 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 4117 104
imp 4119 1461
imp 4131 89
imp 4130 4132
imp 4133 89
imp 4134 89
imp 2288 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 4140 104
imp 4129 4141
all 4142
all 4143
all 4144
all 4145
= 375 2043
imp 4147 89
all 4148
imp 4149 89
= 112 1
imp 4150 4151
imp 4150 89
= 112 0
imp 4153 4154
imp 4155 89
imp 4152 4156
imp 4157 89
imp 4158 89
imp 3857 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
imp 3690 2874
imp 4165 89
imp 4166 89
imp 3675 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
= 169 3677
imp 4176 89
all 4177
imp 4178 89
+ 3682 17
= 253 4180
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
imp 4179 4185
imp 4186 89
imp 4187 3860
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
= 5 70
imp 4195 4196
imp 4175 4197
imp 4164 4198
all 4199
all 4200
all 4201
all 4202
all 4203
all 4204
all 4205
all 4206
imp 3310 4087
all 4208
imp 4209 89
imp 391 4210
imp 4211 89
imp 4212 89
imp 2076 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 4221 4196
imp 3528 4222
imp 4164 4223
all 4224
all 4225
all 4226
all 4227
all 4228
all 4229
all 4230
all 4231
imp 2501 2874
imp 4233 89
imp 4234 89
imp 2445 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 2512 104
imp 4243 4244
all 4245
all 4246
all 4247
all 4248
all 4249
all 4250
imp 1390 2419
imp 4252 89
imp 4253 89
imp 2076 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 4262 104
imp 2430 4263
all 4264
all 4265
all 4266
all 4267
all 4268
all 4269
imp 2299 191
imp 1731 4271
all 4272
all 4273
all 4274
all 4275
all 4276
+ 376 234
s 4278
* 4279 5
s 4280
= 336 4281
imp 4282 89
all 4283
imp 4284 89
* 1 4281
+ 4286 127
= 17 4287
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
imp 4285 4292
imp 4293 89
+ 338 375
= 7 4295
imp 4296 89
all 4297
imp 4298 89
imp 4299 2416
all 4300
imp 4301 89
imp 4294 4302
imp 4303 89
imp 4304 89
imp 2076 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
s 376
* 4314 5
s 4315
= 374 4316
imp 4317 89
all 4318
imp 4319 89
* 1 4316
+ 4321 112
= 17 4322
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
imp 4320 4327
imp 4328 89
= 7 338
imp 4330 89
all 4331
imp 4332 89
imp 4333 2416
all 4334
imp 4335 89
imp 4329 4336
imp 4337 89
imp 4338 89
imp 2076 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
imp 4347 104
imp 4313 4348
all 4349
all 4350
all 4351
all 4352
all 4353
all 4354
= 169 17
imp 4356 89
all 4357
imp 4358 89
imp 4359 191
= 25 17
imp 4361 89
all 4362
imp 4363 89
= 1033 234
imp 326 1735
imp 4366 89
imp 4367 89
imp 4365 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 4364 4382
imp 4383 89
imp 4360 4384
imp 4385 89
imp 4386 1342
all 4387
all 4388
* 296 375
s 4390
= 169 4391
imp 4392 89
all 4393
imp 4394 89
* 1 4391
+ 4396 17
= 337 4397
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
imp 4395 4402
imp 4403 89
= 297 234
imp 4405 89
all 4406
imp 4407 89
imp 4408 191
= 2098 234
imp 4410 89
all 4411
imp 4412 89
= 2103 298
imp 1503 2167
imp 4415 89
imp 4416 89
imp 4414 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 4413 4431
imp 4432 89
imp 4409 4433
imp 4434 89
imp 4435 2874
imp 4436 89
imp 4437 89
imp 4404 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 4446 104
imp 842 4447
all 4448
all 4449
all 4450
all 4451
all 4452
= 374 4391
imp 4454 89
all 4455
imp 4456 89
+ 4396 112
= 337 4458
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
imp 4457 4463
imp 4464 89
= 374 340
imp 4466 89
all 4467
imp 4468 89
+ 345 112
= 17 4470
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
imp 4469 4475
imp 4476 89
= 7 298
imp 4478 89
all 4479
imp 4480 89
imp 4481 3803
all 4482
imp 4483 89
imp 4477 4484
imp 4485 89
imp 4486 89
imp 2076 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
= 5 42
imp 4495 4496
imp 3817 4497
imp 4465 4498
imp 1460 4499
all 4500
all 4501
all 4502
all 4503
all 4504
all 4505
all 4506
= 7 51
imp 4508 89
all 4509
imp 4510 89
imp 4511 191
+ 51 112
= 4513 127
= 169 51
imp 4515 89
all 4516
imp 4517 89
imp 4518 292
all 4519
all 4520
* 236 5
s 4522
= 336 4523
imp 4524 89
all 4525
imp 4526 89
* 1 4523
+ 4528 127
= 17 4529
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
imp 4527 4534
imp 4535 89
imp 4536 89
imp 4521 4537
imp 4538 89
imp 4539 89
imp 252 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4548 1618
imp 4549 89
imp 4550 89
imp 1258 4551
imp 4552 89
imp 4553 89
imp 4514 4554
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
imp 469 4568
imp 4569 89
imp 4512 4570
imp 4571 89
all 4572
imp 4518 191
= 4513 234
imp 326 4551
imp 4576 89
imp 4577 89
imp 4575 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 465 4592
imp 4593 89
imp 4574 4594
imp 4595 89
= 1 5
imp 4596 4597
all 4598
all 4599
= 2575 327
imp 4601 89
all 4602
imp 4603 89
imp 4604 191
+ 327 1
= 4606 253
imp 4607 89
all 4608
imp 4609 89
+ 1156 112
= 4611 1119
= 336 2975
imp 4613 89
all 4614
imp 4615 89
+ 2980 127
= 17 4617
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
imp 4616 4622
imp 4623 89
imp 4624 89
imp 2972 4625
imp 4626 89
imp 4627 89
imp 252 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 4636 1618
imp 4637 89
imp 4638 89
imp 2621 4639
imp 4640 89
imp 4641 89
imp 4612 4642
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
imp 4610 4656
imp 4657 89
imp 4605 4658
imp 4659 89
= 327 2043
imp 4661 89
all 4662
imp 4663 89
imp 4664 104
imp 4664 89
imp 4666 1461
imp 4667 89
imp 4665 4668
imp 4669 89
imp 4670 89
imp 4660 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
all 4677
= 2326 112
imp 4679 89
all 4680
imp 4681 89
imp 4682 191
= 113 1035
imp 4684 89
all 4685
imp 4686 89
= 1771 1148
imp 2373 1848
imp 4689 89
imp 4690 89
imp 4688 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
imp 4687 4705
imp 4706 89
imp 4683 4707
imp 4708 89
imp 4709 2054
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
hyp
spec 2063 337 4718
spec 4717 375 4719
+ 234 17
* 375 5
+ 233 4722
= 4721 4723
* 1043 1119
s 4725
= 7 4726
imp 4727 89
all 4728
imp 4729 89
* 1 4726
+ 4731 5
= 1148 4732
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
imp 4730 4737
imp 4738 89
imp 4739 89
all 4740
* 168 1148
s 4742
= 7 4743
imp 4744 89
all 4745
imp 4746 89
* 1 4743
+ 4748 5
= 1111 4749
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
imp 4747 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
= 2105 265
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
imp 263 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
all 4769
spec 559 1156 4718
spec 4770 1035 4771
spec 4759 337 4772
* 337 17
+ 1686 4774
= 1771 4775
* 1511 1156
s 4777
= 7 4778
imp 4779 89
all 4780
imp 4781 89
* 1 4778
+ 4783 5
= 1119 4784
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
imp 4782 4789
imp 4790 89
imp 4791 89
all 4792
* 168 1119
s 4794
= 7 4795
imp 4796 89
all 4797
imp 4798 89
* 1 4795
+ 4800 5
= 1148 4801
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
imp 4799 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
= 1111 265
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
imp 263 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
all 4821
spec 559 1035 4718
spec 4822 253 4823
spec 4811 298 4824
+ 337 127
+ 375 234
* 298 112
+ 4827 4828
= 4826 4829
= 374 1122
imp 4831 89
all 4832
imp 4833 89
+ 1127 112
= 17 4835
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
imp 4834 4840
imp 4841 89
= 7 1148
imp 4843 89
all 4844
imp 4845 89
* 296 3080
s 4847
= 169 4848
imp 4849 89
all 4850
imp 4851 89
* 1 4848
+ 4853 17
= 3360 4854
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
imp 4852 4859
imp 4860 89
+ 2743 1
= 4862 234
imp 4863 89
all 4864
imp 4865 89
imp 4866 191
= 2098 2586
imp 4868 89
all 4869
imp 4870 89
= 2103 2699
v n26
= 169 4873
imp 4874 89
all 4875
imp 4876 89
imp 4877 292
all 4878
all 4879
s 3324
* 4881 5
s 4882
= 297 4883
imp 4884 89
all 4885
imp 4886 89
* 1 4883
+ 4888 234
= 17 4889
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
imp 4887 4894
imp 4895 89
imp 4896 89
imp 4880 4897
imp 4898 89
imp 4899 89
imp 252 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
imp 4908 2167
imp 4909 89
imp 4910 89
imp 4872 4911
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
imp 4922 89
all 4923
imp 4924 89
imp 4871 4925
imp 4926 89
imp 4867 4927
imp 4928 89
imp 4929 2190
imp 4930 89
imp 4931 89
imp 4861 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
imp 4940 2220
imp 4941 89
imp 4942 89
imp 692 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
imp 4846 4951
all 4952
imp 4953 89
imp 4842 4954
imp 4955 89
imp 4956 89
imp 2076 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
all 4966
* 296 3360
s 4968
= 169 4969
imp 4970 89
all 4971
imp 4972 89
* 1 4969
+ 4974 17
= 3324 4975
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
imp 4973 4980
imp 4981 89
+ 2707 1
= 4983 234
imp 4984 89
all 4985
imp 4986 89
imp 4987 191
= 2098 2337
imp 4989 89
all 4990
imp 4991 89
= 2103 3080
v n27
= 169 4994
imp 4995 89
all 4996
imp 4997 89
imp 4998 292
all 4999
all 5000
v n25
s 5002
* 5003 5
s 5004
= 297 5005
imp 5006 89
all 5007
imp 5008 89
* 1 5005
+ 5010 234
= 17 5011
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
imp 5009 5016
imp 5017 89
imp 5018 89
imp 5001 5019
imp 5020 89
imp 5021 89
imp 252 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
imp 5030 2167
imp 5031 89
imp 5032 89
imp 4993 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 4992 5047
imp 5048 89
imp 4988 5049
imp 5050 89
imp 5051 2190
imp 5052 89
imp 5053 89
imp 4982 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 5062 2220
imp 5063 89
imp 5064 89
imp 692 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 2559 5073
all 5074
imp 5075 89
imp 896 5076
imp 5077 89
imp 5078 89
imp 2076 5079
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
* 296 3324
s 5091
= 169 5092
imp 5093 89
all 5094
imp 5095 89
* 1 5092
+ 5097 17
= 5002 5098
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
imp 5096 5103
imp 5104 89
imp 5105 2645
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
imp 5113 2220
imp 5114 89
imp 5115 89
imp 692 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
imp 2559 5124
all 5125
imp 5126 89
imp 896 5127
imp 5128 89
imp 5129 89
imp 2076 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
all 5141
= 4873 2567
imp 5143 89
all 5144
imp 5145 89
imp 5146 89
imp 2565 5147
imp 5148 89
imp 5149 2645
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 5157 2220
imp 5158 89
imp 5159 89
imp 692 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
imp 2559 5168
all 5169
imp 5170 89
imp 896 5171
imp 5172 89
imp 5173 89
imp 2076 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
all 5185
all 5186
spec 2684 1148 4718
spec 5187 1119 5188
spec 5142 327 5189
spec 5090 327 5190
+ 298 234
+ 337 375
* 327 127
+ 5193 5194
= 5192 5195
= 374 2115
imp 5197 89
all 5198
imp 5199 89
+ 2120 112
= 17 5201
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
imp 5200 5206
imp 5207 89
= 7 1111
imp 5209 89
all 5210
imp 5211 89
* 296 2699
s 5213
= 169 5214
imp 5215 89
all 5216
imp 5217 89
* 1 5214
+ 5219 17
= 3080 5220
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
imp 5218 5225
imp 5226 89
imp 5227 5054
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 5235 2220
imp 5236 89
imp 5237 89
imp 692 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 5212 5246
all 5247
imp 5248 89
imp 5208 5249
imp 5250 89
imp 5251 89
imp 2076 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
all 5261
+ 3088 1
= 5263 234
imp 5264 89
all 5265
imp 5266 89
imp 5267 191
= 2098 2735
imp 5269 89
all 5270
imp 5271 89
= 2103 3360
v n28
= 169 5274
imp 5275 89
all 5276
imp 5277 89
imp 5278 292
all 5279
all 5280
s 4873
* 5282 5
s 5283
= 297 5284
imp 5285 89
all 5286
imp 5287 89
* 1 5284
+ 5289 234
= 17 5290
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
imp 5288 5295
imp 5296 89
imp 5297 89
imp 5281 5298
imp 5299 89
imp 5300 89
imp 252 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
imp 5309 2167
imp 5310 89
imp 5311 89
imp 5273 5312
imp 5313 89
imp 5314 89
all 5315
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
imp 5272 5326
imp 5327 89
imp 5268 5328
imp 5329 89
imp 5330 2190
imp 5331 89
imp 5332 89
imp 4861 5333
imp 5334 89
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
imp 5341 2220
imp 5342 89
imp 5343 89
imp 692 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
all 5350
imp 5351 89
imp 2559 5352
all 5353
imp 5354 89
imp 896 5355
imp 5356 89
imp 5357 89
imp 2076 5358
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 4982 2645
imp 5370 89
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
all 5375
imp 5376 89
imp 5377 2220
imp 5378 89
imp 5379 89
imp 692 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
imp 2559 5388
all 5389
imp 5390 89
imp 896 5391
imp 5392 89
imp 5393 89
imp 2076 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
all 5405
= 5002 2567
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
imp 2565 5411
imp 5412 89
imp 5413 2645
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
imp 5421 2220
imp 5422 89
imp 5423 89
imp 692 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 2559 5432
all 5433
imp 5434 89
imp 896 5435
imp 5436 89
imp 5437 89
imp 2076 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
all 5449
all 5450
spec 2684 1119 4718
spec 5451 1156 5452
spec 5406 253 5453
spec 5369 253 5454
+ 327 375
+ 298 337
* 253 234
+ 5457 5458
= 5456 5459
= 374 2596
imp 5461 89
all 5462
imp 5463 89
+ 2601 112
= 17 5465
imp 5466 89
all 5467
imp 5468 89
imp 5469 89
imp 5464 5470
imp 5471 89
= 7 2345
imp 5473 89
all 5474
imp 5475 89
imp 5105 5333
imp 5477 89
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
imp 5484 2220
imp 5485 89
imp 5486 89
imp 692 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
imp 5476 5495
all 5496
imp 5497 89
imp 5472 5498
imp 5499 89
imp 5500 89
imp 2076 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
all 5510
* 296 5002
s 5512
= 169 5513
imp 5514 89
all 5515
imp 5516 89
* 1 5513
+ 5518 17
= 4873 5519
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
imp 5517 5524
imp 5525 89
+ 3368 1
= 5527 234
imp 5528 89
all 5529
imp 5530 89
imp 5531 191
= 2098 2699
imp 5533 89
all 5534
imp 5535 89
= 2103 3324
v n29
= 169 5538
imp 5539 89
all 5540
imp 5541 89
imp 5542 292
all 5543
all 5544
s 4994
* 5546 5
s 5547
= 297 5548
imp 5549 89
all 5550
imp 5551 89
* 1 5548
+ 5553 234
= 17 5554
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
imp 5552 5559
imp 5560 89
imp 5561 89
imp 5545 5562
imp 5563 89
imp 5564 89
imp 252 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
all 5571
imp 5572 89
imp 5573 2167
imp 5574 89
imp 5575 89
imp 5537 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
imp 5536 5590
imp 5591 89
imp 5532 5592
imp 5593 89
imp 5594 2190
imp 5595 89
imp 5596 89
imp 5526 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
imp 5605 2220
imp 5606 89
imp 5607 89
imp 692 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
imp 2559 5616
all 5617
imp 5618 89
imp 896 5619
imp 5620 89
imp 5621 89
imp 2076 5622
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
* 296 4873
s 5634
= 169 5635
imp 5636 89
all 5637
imp 5638 89
* 1 5635
+ 5640 17
= 4994 5641
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
imp 5639 5646
imp 5647 89
imp 5648 2645
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
imp 5656 2220
imp 5657 89
imp 5658 89
imp 692 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
imp 2559 5667
all 5668
imp 5669 89
imp 896 5670
imp 5671 89
imp 5672 89
imp 2076 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
all 5684
= 5274 2567
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
imp 2565 5690
imp 5691 89
imp 5692 2645
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
imp 5700 2220
imp 5701 89
imp 5702 89
imp 692 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
all 5709
imp 5710 89
imp 2559 5711
all 5712
imp 5713 89
imp 896 5714
imp 5715 89
imp 5716 89
imp 2076 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
all 5726
imp 5727 89
all 5728
all 5729
spec 2684 2105 4718
spec 5730 1111 5731
spec 5685 1035 5732
spec 5633 1156 5733
+ 253 337
+ 327 298
* 1035 375
+ 5736 5737
= 5735 5738
= 374 2348
imp 5740 89
all 5741
imp 5742 89
+ 2353 112
= 17 5744
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
imp 5743 5749
imp 5750 89
= 7 2586
imp 5752 89
all 5753
imp 5754 89
imp 4982 5597
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 2220
imp 5764 89
imp 5765 89
imp 692 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 5755 5774
all 5775
imp 5776 89
imp 5751 5777
imp 5778 89
imp 5779 89
imp 2076 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
all 5789
+ 3332 1
= 5791 234
imp 5792 89
all 5793
imp 5794 89
imp 5795 191
= 2098 3080
imp 5797 89
all 5798
imp 5799 89
= 2103 5002
v n30
= 169 5802
imp 5803 89
all 5804
imp 5805 89
imp 5806 292
all 5807
all 5808
s 5274
* 5810 5
s 5811
= 297 5812
imp 5813 89
all 5814
imp 5815 89
* 1 5812
+ 5817 234
= 17 5818
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
imp 5816 5823
imp 5824 89
imp 5825 89
imp 5809 5826
imp 5827 89
imp 5828 89
imp 252 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
imp 5834 89
all 5835
imp 5836 89
imp 5837 2167
imp 5838 89
imp 5839 89
imp 5801 5840
imp 5841 89
imp 5842 89
all 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
all 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
imp 5800 5854
imp 5855 89
imp 5796 5856
imp 5857 89
imp 5858 2190
imp 5859 89
imp 5860 89
imp 5105 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
all 5867
imp 5868 89
imp 5869 2220
imp 5870 89
imp 5871 89
imp 692 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
imp 2559 5880
all 5881
imp 5882 89
imp 896 5883
imp 5884 89
imp 5885 89
imp 2076 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
imp 5526 2645
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
imp 5905 2220
imp 5906 89
imp 5907 89
imp 692 5908
imp 5909 89
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 2559 5916
all 5917
imp 5918 89
imp 896 5919
imp 5920 89
imp 5921 89
imp 2076 5922
imp 5923 89
imp 5924 89
all 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
all 5933
= 4994 2567
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
imp 2565 5939
imp 5940 89
imp 5941 2645
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
imp 5949 2220
imp 5950 89
imp 5951 89
imp 692 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
imp 2559 5960
all 5961
imp 5962 89
imp 896 5963
imp 5964 89
imp 5965 89
imp 2076 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
all 5977
all 5978
spec 2684 1111 4718
spec 5979 1148 5980
spec 5934 1156 5981
spec 5897 1119 5982
+ 1035 298
+ 253 327
* 1156 337
+ 5985 5986
= 5984 5987
+ 1156 327
= 5989 1
* 375 127
+ 4722 5991
* 337 234
+ 4774 5993
= 5994 1
+ 112 234
* 375 5996
+ 5997 5991
+ 127 375
* 337 5999
+ 6000 5993
= 6001 1
* 1119 1156
+ 17 6003
+ 6004 234
* 375 6005
+ 6006 5991
* 1148 1119
+ 112 6008
+ 6009 375
* 337 6010
+ 6011 5993
= 6012 1
+ 17 127
* 375 6014
* 375 234
+ 6015 6016
* 375 1119
* 1156 6018
+ 6017 6019
* 337 5996
* 337 375
+ 6021 6022
* 337 1148
* 1119 6024
+ 6023 6025
= 6026 1
* 375 1
+ 6028 6016
+ 6029 6019
+ 1 6022
+ 6031 6025
+ 1035 253
* 1119 298
+ 6033 6034
= 6032 6035
* 337 5
= 1 6037
= 1 1035
= 2686 2348
imp 6040 89
all 6041
imp 6042 89
+ 2353 1119
= 17 6044
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
imp 6043 6049
imp 6050 89
+ 5003 1
= 6052 3324
imp 6053 89
all 6054
imp 6055 89
imp 6056 191
+ 3324 1
= 6058 5002
imp 6059 89
all 6060
imp 6061 89
+ 4994 112
= 6063 5274
v n33
= 169 6065
imp 6066 89
all 6067
imp 6068 89
imp 6069 292
all 6070
all 6071
v n31
s 6073
* 6074 5
s 6075
= 297 6076
imp 6077 89
all 6078
imp 6079 89
* 1 6076
+ 6081 234
= 17 6082
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
imp 6080 6087
imp 6088 89
imp 6089 89
imp 6072 6090
imp 6091 89
imp 6092 89
imp 252 6093
imp 6094 89
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
v n32
= 169 6102
imp 6103 89
all 6104
imp 6105 89
imp 6106 292
all 6107
all 6108
s 5802
* 6110 5
s 6111
= 336 6112
imp 6113 89
all 6114
imp 6115 89
* 1 6112
+ 6117 127
= 17 6118
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
imp 6116 6123
imp 6124 89
imp 6125 89
imp 6109 6126
imp 6127 89
imp 6128 89
imp 252 6129
imp 6130 89
imp 6131 89
all 6132
imp 6133 89
imp 6134 89
all 6135
imp 6136 89
imp 6137 1618
imp 6138 89
imp 6139 89
imp 6101 6140
imp 6141 89
imp 6142 89
imp 6064 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
imp 6062 6157
imp 6158 89
imp 6057 6159
imp 6160 89
= 3324 2043
imp 6162 89
all 6163
imp 6164 89
imp 6165 2799
imp 6165 89
imp 6167 2802
imp 6168 89
imp 6166 6169
imp 6170 89
imp 6171 89
imp 6161 6172
imp 6173 89
imp 6174 89
all 6175
imp 6176 89
s 3360
+ 6178 1
= 6179 337
imp 6180 89
all 6181
imp 6182 89
imp 6183 191
= 2818 3360
imp 6185 89
all 6186
imp 6187 89
= 2823 4873
= 169 6073
imp 6190 89
all 6191
imp 6192 89
imp 6193 292
all 6194
all 6195
s 5538
* 6197 5
s 6198
= 297 6199
imp 6200 89
all 6201
imp 6202 89
* 1 6199
+ 6204 234
= 17 6205
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
imp 6203 6210
imp 6211 89
imp 6212 89
imp 6196 6213
imp 6214 89
imp 6215 89
imp 252 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
imp 6224 2851
imp 6225 89
imp 6226 89
imp 6189 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
all 6239
imp 6240 89
imp 6188 6241
imp 6242 89
imp 6184 6243
imp 6244 89
imp 6245 2874
imp 6246 89
imp 6247 89
imp 6177 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
= 7 4969
imp 6257 89
all 6258
imp 6259 89
+ 4974 5
= 3324 6261
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
imp 6260 6266
imp 6267 89
imp 6268 2190
imp 6269 89
imp 6270 89
imp 6256 6271
imp 6272 89
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
all 6277
imp 6278 89
imp 6279 2220
imp 6280 89
imp 6281 89
imp 692 6282
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
imp 5755 6290
all 6291
imp 6292 89
imp 6051 6293
imp 6294 89
imp 6295 89
imp 2076 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
= 337 1
imp 3423 6305
= 337 0
imp 3425 6307
imp 6308 89
imp 6306 6309
imp 6310 89
imp 6311 89
imp 3419 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
+ 2346 1
= 6318 2105
imp 6319 89
all 6320
imp 6321 89
imp 6322 191
+ 2105 1
= 6324 2345
imp 6325 89
all 6326
imp 6327 89
+ 2337 112
= 6329 2735
= 169 5002
imp 6331 89
all 6332
imp 6333 89
imp 6334 292
all 6335
all 6336
* 6178 5
s 6338
= 297 6339
imp 6340 89
all 6341
imp 6342 89
* 1 6339
+ 6344 234
= 17 6345
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
imp 6343 6350
imp 6351 89
imp 6352 89
imp 6337 6353
imp 6354 89
imp 6355 89
imp 252 6356
imp 6357 89
imp 6358 89
all 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
= 336 3334
imp 6365 89
all 6366
imp 6367 89
+ 3339 127
= 17 6369
imp 6370 89
all 6371
imp 6372 89
imp 6373 89
imp 6368 6374
imp 6375 89
imp 6376 89
imp 3331 6377
imp 6378 89
imp 6379 89
imp 252 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
all 6386
imp 6387 89
imp 6388 1618
imp 6389 89
imp 6390 89
imp 6364 6391
imp 6392 89
imp 6393 89
imp 6330 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
imp 6405 89
all 6406
imp 6407 89
imp 6328 6408
imp 6409 89
imp 6323 6410
imp 6411 89
= 2105 2043
imp 6413 89
all 6414
imp 6415 89
= 298 1
imp 6416 6417
imp 6416 89
= 298 0
imp 6419 6420
imp 6421 89
imp 6418 6422
imp 6423 89
imp 6424 89
imp 6412 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
= 3067 2745
imp 6431 89
all 6432
imp 6433 89
+ 2750 1148
= 17 6435
imp 6436 89
all 6437
imp 6438 89
imp 6439 89
imp 6434 6440
imp 6441 89
= 7 2337
imp 6443 89
all 6444
imp 6445 89
+ 5282 1
= 6447 5002
imp 6448 89
all 6449
imp 6450 89
imp 6451 191
+ 5002 1
= 6453 4873
imp 6454 89
all 6455
imp 6456 89
+ 5274 112
= 6458 5538
v n34
= 169 6460
imp 6461 89
all 6462
imp 6463 89
imp 6464 292
all 6465
all 6466
s 6102
* 6468 5
s 6469
= 297 6470
imp 6471 89
all 6472
imp 6473 89
* 1 6470
+ 6475 234
= 17 6476
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
imp 6474 6481
imp 6482 89
imp 6483 89
imp 6467 6484
imp 6485 89
imp 6486 89
imp 252 6487
imp 6488 89
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
all 6493
imp 6494 89
= 336 6076
imp 6496 89
all 6497
imp 6498 89
+ 6081 127
= 17 6500
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
imp 6499 6505
imp 6506 89
imp 6507 89
imp 6072 6508
imp 6509 89
imp 6510 89
imp 252 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
imp 6519 1618
imp 6520 89
imp 6521 89
imp 6495 6522
imp 6523 89
imp 6524 89
imp 6459 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
all 6537
imp 6538 89
imp 6457 6539
imp 6540 89
imp 6452 6541
imp 6542 89
= 5002 2043
imp 6544 89
all 6545
imp 6546 89
imp 6547 2799
imp 6547 89
imp 6549 2802
imp 6550 89
imp 6548 6551
imp 6552 89
imp 6553 89
imp 6543 6554
imp 6555 89
imp 6556 89
all 6557
imp 6558 89
+ 4881 1
= 6560 337
imp 6561 89
all 6562
imp 6563 89
imp 6564 191
= 2818 3324
imp 6566 89
all 6567
imp 6568 89
= 2823 4994
= 297 6112
imp 6571 89
all 6572
imp 6573 89
+ 6117 234
= 17 6575
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
imp 6574 6580
imp 6581 89
imp 6582 89
imp 6109 6583
imp 6584 89
imp 6585 89
imp 252 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
imp 6594 2851
imp 6595 89
imp 6596 89
imp 6570 6597
imp 6598 89
imp 6599 89
all 6600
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
imp 6569 6611
imp 6612 89
imp 6565 6613
imp 6614 89
imp 6615 2874
imp 6616 89
imp 6617 89
imp 6559 6618
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
imp 6623 89
all 6624
imp 6625 89
= 7 5092
imp 6627 89
all 6628
imp 6629 89
+ 5097 5
= 5002 6631
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
imp 6630 6636
imp 6637 89
imp 6638 2190
imp 6639 89
imp 6640 89
imp 6626 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
imp 6649 2220
imp 6650 89
imp 6651 89
imp 692 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
imp 6446 6660
all 6661
imp 6662 89
imp 6442 6663
imp 6664 89
imp 6665 89
imp 2076 6666
imp 6667 89
imp 6668 89
all 6669
imp 6670 89
imp 6671 89
all 6672
imp 6673 89
= 374 2745
imp 6675 89
all 6676
imp 6677 89
+ 2750 112
= 17 6679
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
imp 6678 6684
imp 6685 89
imp 6446 5880
all 6687
imp 6688 89
imp 6686 6689
imp 6690 89
imp 6691 89
imp 2076 6692
imp 6693 89
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
all 6698
imp 6699 89
* 337 1
= 1035 6701
imp 6700 6702
imp 6674 6703
imp 6430 6704
= 4862 2345
imp 6706 89
all 6707
imp 6708 89
imp 6709 191
+ 2345 1
= 6711 2586
imp 6712 89
all 6713
imp 6714 89
+ 2735 112
= 6716 2699
= 336 6339
imp 6718 89
all 6719
imp 6720 89
+ 6344 127
= 17 6722
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
imp 6721 6727
imp 6728 89
imp 6729 89
imp 6337 6730
imp 6731 89
imp 6732 89
imp 252 6733
imp 6734 89
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 6741 1618
imp 6742 89
imp 6743 89
imp 4908 6744
imp 6745 89
imp 6746 89
imp 6717 6747
imp 6748 89
imp 6749 89
all 6750
imp 6751 89
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
imp 6715 6761
imp 6762 89
imp 6710 6763
imp 6764 89
= 2345 2043
imp 6766 89
all 6767
imp 6768 89
= 327 1
imp 6769 6770
imp 6769 89
= 327 0
imp 6772 6773
imp 6774 89
imp 6771 6775
imp 6776 89
imp 6777 89
imp 6765 6778
imp 6779 89
imp 6780 89
all 6781
imp 6782 89
= 7 2735
imp 6784 89
all 6785
imp 6786 89
+ 5546 1
= 6788 4873
imp 6789 89
all 6790
imp 6791 89
imp 6792 191
+ 4873 1
= 6794 4994
imp 6795 89
all 6796
imp 6797 89
+ 5538 112
= 6799 5802
v n35
= 169 6801
imp 6802 89
all 6803
imp 6804 89
imp 6805 292
all 6806
all 6807
s 6065
* 6809 5
s 6810
= 297 6811
imp 6812 89
all 6813
imp 6814 89
* 1 6811
+ 6816 234
= 17 6817
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
imp 6815 6822
imp 6823 89
imp 6824 89
imp 6808 6825
imp 6826 89
imp 6827 89
imp 252 6828
imp 6829 89
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
= 336 6470
imp 6837 89
all 6838
imp 6839 89
+ 6475 127
= 17 6841
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
imp 6840 6846
imp 6847 89
imp 6848 89
imp 6467 6849
imp 6850 89
imp 6851 89
imp 252 6852
imp 6853 89
imp 6854 89
all 6855
imp 6856 89
imp 6857 89
all 6858
imp 6859 89
imp 6860 1618
imp 6861 89
imp 6862 89
imp 6836 6863
imp 6864 89
imp 6865 89
imp 6800 6866
imp 6867 89
imp 6868 89
all 6869
imp 6870 89
imp 6871 89
all 6872
imp 6873 89
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
all 6878
imp 6879 89
imp 6798 6880
imp 6881 89
imp 6793 6882
imp 6883 89
= 4873 2043
imp 6885 89
all 6886
imp 6887 89
imp 6888 2799
imp 6888 89
imp 6890 2802
imp 6891 89
imp 6889 6892
imp 6893 89
imp 6894 89
imp 6884 6895
imp 6896 89
imp 6897 89
all 6898
imp 6899 89
= 6052 337
imp 6901 89
all 6902
imp 6903 89
imp 6904 191
= 2818 5002
imp 6906 89
all 6907
imp 6908 89
= 2823 5274
imp 6101 2851
imp 6911 89
imp 6912 89
imp 6910 6913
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
imp 6924 89
all 6925
imp 6926 89
imp 6909 6927
imp 6928 89
imp 6905 6929
imp 6930 89
imp 6931 2874
imp 6932 89
imp 6933 89
imp 6900 6934
imp 6935 89
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
= 7 5513
imp 6943 89
all 6944
imp 6945 89
+ 5518 5
= 4873 6947
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
imp 6946 6952
imp 6953 89
imp 6954 2190
imp 6955 89
imp 6956 89
imp 6942 6957
imp 6958 89
imp 6959 89
all 6960
imp 6961 89
imp 6962 89
all 6963
imp 6964 89
imp 6965 2220
imp 6966 89
imp 6967 89
imp 692 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 6787 6976
all 6977
imp 6978 89
imp 3127 6979
imp 6980 89
imp 6981 89
imp 2076 6982
imp 6983 89
imp 6984 89
all 6985
imp 6986 89
imp 6987 89
all 6988
imp 6989 89
= 374 2709
imp 6991 89
all 6992
imp 6993 89
+ 2714 112
= 17 6995
imp 6996 89
all 6997
imp 6998 89
imp 6999 89
imp 6994 7000
imp 7001 89
= 6179 234
imp 7003 89
all 7004
imp 7005 89
imp 7006 191
= 2098 3360
imp 7008 89
all 7009
imp 7010 89
= 2103 4873
imp 6224 2167
imp 7013 89
imp 7014 89
imp 7012 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
all 7024
imp 7025 89
imp 7026 89
all 7027
imp 7028 89
imp 7011 7029
imp 7030 89
imp 7007 7031
imp 7032 89
imp 7033 2190
imp 7034 89
imp 7035 89
imp 5526 7036
imp 7037 89
imp 7038 89
all 7039
imp 7040 89
imp 7041 89
all 7042
imp 7043 89
imp 7044 2220
imp 7045 89
imp 7046 89
imp 692 7047
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
imp 6787 7055
all 7056
imp 7057 89
imp 7002 7058
imp 7059 89
imp 7060 89
imp 2076 7061
imp 7062 89
imp 7063 89
all 7064
imp 7065 89
imp 7066 89
all 7067
imp 7068 89
* 298 1
= 5 7070
imp 7069 7071
imp 6990 7072
imp 6783 7073
all 7074
= 4983 2586
imp 7076 89
all 7077
imp 7078 89
imp 7079 191
+ 2586 1
= 7081 2337
imp 7082 89
all 7083
imp 7084 89
+ 2699 112
= 7086 3080
= 336 4883
imp 7088 89
all 7089
imp 7090 89
+ 4888 127
= 17 7092
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
imp 7091 7097
imp 7098 89
imp 7099 89
imp 4880 7100
imp 7101 89
imp 7102 89
imp 252 7103
imp 7104 89
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
all 7109
imp 7110 89
imp 7111 1618
imp 7112 89
imp 7113 89
imp 5030 7114
imp 7115 89
imp 7116 89
imp 7087 7117
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
all 7129
imp 7130 89
imp 7085 7131
imp 7132 89
imp 7080 7133
imp 7134 89
= 2586 2043
imp 7136 89
all 7137
imp 7138 89
imp 7139 4151
imp 7139 89
imp 7141 4154
imp 7142 89
imp 7140 7143
imp 7144 89
imp 7145 89
imp 7135 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
= 336 3090
imp 7152 89
all 7153
imp 7154 89
+ 3095 127
= 17 7156
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
imp 7155 7161
imp 7162 89
= 7 2699
imp 7164 89
all 7165
imp 7166 89
+ 5810 1
= 7168 4994
imp 7169 89
all 7170
imp 7171 89
imp 7172 191
+ 4994 1
= 7174 5274
imp 7175 89
all 7176
imp 7177 89
+ 5802 112
= 7179 6073
v n36
= 169 7181
imp 7182 89
all 7183
imp 7184 89
imp 7185 292
all 7186
all 7187
s 6460
* 7189 5
s 7190
= 297 7191
imp 7192 89
all 7193
imp 7194 89
* 1 7191
+ 7196 234
= 17 7197
imp 7198 89
all 7199
imp 7200 89
imp 7201 89
imp 7195 7202
imp 7203 89
imp 7204 89
imp 7188 7205
imp 7206 89
imp 7207 89
imp 252 7208
imp 7209 89
imp 7210 89
all 7211
imp 7212 89
imp 7213 89
all 7214
imp 7215 89
= 336 6811
imp 7217 89
all 7218
imp 7219 89
+ 6816 127
= 17 7221
imp 7222 89
all 7223
imp 7224 89
imp 7225 89
imp 7220 7226
imp 7227 89
imp 7228 89
imp 6808 7229
imp 7230 89
imp 7231 89
imp 252 7232
imp 7233 89
imp 7234 89
all 7235
imp 7236 89
imp 7237 89
all 7238
imp 7239 89
imp 7240 1618
imp 7241 89
imp 7242 89
imp 7216 7243
imp 7244 89
imp 7245 89
imp 7180 7246
imp 7247 89
imp 7248 89
all 7249
imp 7250 89
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
all 7258
imp 7259 89
imp 7178 7260
imp 7261 89
imp 7173 7262
imp 7263 89
= 4994 2043
imp 7265 89
all 7266
imp 7267 89
imp 7268 2799
imp 7268 89
imp 7270 2802
imp 7271 89
imp 7269 7272
imp 7273 89
imp 7274 89
imp 7264 7275
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
= 6447 337
imp 7281 89
all 7282
imp 7283 89
imp 7284 191
= 2818 4873
imp 7286 89
all 7287
imp 7288 89
= 2823 5538
imp 6495 2851
imp 7291 89
imp 7292 89
imp 7290 7293
imp 7294 89
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
all 7299
imp 7300 89
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
all 7305
imp 7306 89
imp 7289 7307
imp 7308 89
imp 7285 7309
imp 7310 89
imp 7311 2874
imp 7312 89
imp 7313 89
imp 7280 7314
imp 7315 89
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
= 7 5635
imp 7323 89
all 7324
imp 7325 89
+ 5640 5
= 4994 7327
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
imp 7326 7332
imp 7333 89
imp 7334 2190
imp 7335 89
imp 7336 89
imp 7322 7337
imp 7338 89
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
imp 7345 2220
imp 7346 89
imp 7347 89
imp 692 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
all 7354
imp 7355 89
imp 7167 7356
all 7357
imp 7358 89
imp 7163 7359
imp 7360 89
imp 7361 89
imp 2076 7362
imp 7363 89
imp 7364 89
all 7365
imp 7366 89
imp 7367 89
all 7368
imp 7369 89
= 374 3090
imp 7371 89
all 7372
imp 7373 89
+ 3095 112
= 17 7375
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
imp 7374 7380
imp 7381 89
= 6560 234
imp 7383 89
all 7384
imp 7385 89
imp 7386 191
= 2098 3324
imp 7388 89
all 7389
imp 7390 89
= 2103 4994
imp 6594 2167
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
imp 7413 2190
imp 7414 89
imp 7415 89
imp 5648 7416
imp 7417 89
imp 7418 89
all 7419
imp 7420 89
imp 7421 89
all 7422
imp 7423 89
imp 7424 2220
imp 7425 89
imp 7426 89
imp 692 7427
imp 7428 89
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
all 7433
imp 7434 89
imp 7167 7435
all 7436
imp 7437 89
imp 7382 7438
imp 7439 89
imp 7440 89
imp 2076 7441
imp 7442 89
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
all 7447
imp 7448 89
imp 7449 4196
imp 7370 7450
imp 7151 7451
all 7452
all 7453
= 5263 2337
imp 7455 89
all 7456
imp 7457 89
imp 7458 191
+ 2337 1
= 7460 2735
imp 7461 89
all 7462
imp 7463 89
+ 3080 112
= 7465 3360
= 336 5005
imp 7467 89
all 7468
imp 7469 89
+ 5010 127
= 17 7471
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
imp 7470 7476
imp 7477 89
imp 7478 89
imp 5001 7479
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
imp 7490 1618
imp 7491 89
imp 7492 89
imp 5309 7493
imp 7494 89
imp 7495 89
imp 7466 7496
imp 7497 89
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
all 7508
imp 7509 89
imp 7464 7510
imp 7511 89
imp 7459 7512
imp 7513 89
= 2337 2043
imp 7515 89
all 7516
imp 7517 89
imp 7518 4151
imp 7518 89
imp 7520 4154
imp 7521 89
imp 7519 7522
imp 7523 89
imp 7524 89
imp 7514 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
+ 6197 1
= 7531 5274
imp 7532 89
all 7533
imp 7534 89
imp 7535 191
+ 5274 1
= 7537 5538
imp 7538 89
all 7539
imp 7540 89
+ 6073 112
= 7542 6102
v n37
= 169 7544
imp 7545 89
all 7546
imp 7547 89
imp 7548 292
all 7549
all 7550
s 6801
* 7552 5
s 7553
= 297 7554
imp 7555 89
all 7556
imp 7557 89
* 1 7554
+ 7559 234
= 17 7560
imp 7561 89
all 7562
imp 7563 89
imp 7564 89
imp 7558 7565
imp 7566 89
imp 7567 89
imp 7551 7568
imp 7569 89
imp 7570 89
imp 252 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
all 7577
imp 7578 89
= 336 7191
imp 7580 89
all 7581
imp 7582 89
+ 7196 127
= 17 7584
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
imp 7583 7589
imp 7590 89
imp 7591 89
imp 7188 7592
imp 7593 89
imp 7594 89
imp 252 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
imp 7600 89
all 7601
imp 7602 89
imp 7603 1618
imp 7604 89
imp 7605 89
imp 7579 7606
imp 7607 89
imp 7608 89
imp 7543 7609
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
imp 7620 89
all 7621
imp 7622 89
imp 7541 7623
imp 7624 89
imp 7536 7625
imp 7626 89
= 5274 2043
imp 7628 89
all 7629
imp 7630 89
imp 7631 2799
imp 7631 89
imp 7633 2802
imp 7634 89
imp 7632 7635
imp 7636 89
imp 7637 89
imp 7627 7638
imp 7639 89
imp 7640 89
all 7641
imp 7642 89
= 6788 337
imp 7644 89
all 7645
imp 7646 89
imp 7647 191
= 2818 4994
imp 7649 89
all 7650
imp 7651 89
= 2823 5802
imp 6836 2851
imp 7654 89
imp 7655 89
imp 7653 7656
imp 7657 89
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
all 7662
imp 7663 89
imp 7664 89
all 7665
imp 7666 89
imp 7667 89
all 7668
imp 7669 89
imp 7652 7670
imp 7671 89
imp 7648 7672
imp 7673 89
imp 7674 2874
imp 7675 89
imp 7676 89
imp 7643 7677
imp 7678 89
imp 7679 89
all 7680
imp 7681 89
imp 7682 89
all 7683
imp 7684 89
* 296 4994
s 7686
= 7 7687
imp 7688 89
all 7689
imp 7690 89
* 1 7687
+ 7692 5
= 5274 7693
imp 7694 89
all 7695
imp 7696 89
imp 7697 89
imp 7691 7698
imp 7699 89
imp 7700 2190
imp 7701 89
imp 7702 89
imp 7685 7703
imp 7704 89
imp 7705 89
all 7706
imp 7707 89
imp 7708 89
all 7709
imp 7710 89
imp 7711 2220
imp 7712 89
imp 7713 89
imp 692 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
all 7720
imp 7721 89
imp 3310 7722
all 7723
imp 7724 89
imp 3306 7725
imp 7726 89
imp 7727 89
imp 2076 7728
imp 7729 89
imp 7730 89
all 7731
imp 7732 89
imp 7733 89
all 7734
imp 7735 89
= 169 7687
imp 7737 89
all 7738
imp 7739 89
+ 7692 17
= 5274 7741
imp 7742 89
all 7743
imp 7744 89
imp 7745 89
imp 7740 7746
imp 7747 89
= 6052 234
imp 7749 89
all 7750
imp 7751 89
imp 7752 191
= 2098 5002
imp 7754 89
all 7755
imp 7756 89
= 2103 5274
imp 6101 2167
imp 7759 89
imp 7760 89
imp 7758 7761
imp 7762 89
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
all 7773
imp 7774 89
imp 7757 7775
imp 7776 89
imp 7753 7777
imp 7778 89
imp 7779 2190
imp 7780 89
imp 7781 89
imp 7748 7782
imp 7783 89
imp 7784 89
all 7785
imp 7786 89
imp 7787 89
all 7788
imp 7789 89
imp 7790 2220
imp 7791 89
imp 7792 89
imp 692 7793
imp 7794 89
imp 7795 89
all 7796
imp 7797 89
imp 7798 89
all 7799
imp 7800 89
imp 3310 7801
all 7802
imp 7803 89
imp 391 7804
imp 7805 89
imp 7806 89
imp 2076 7807
imp 7808 89
imp 7809 89
all 7810
imp 7811 89
imp 7812 89
all 7813
imp 7814 89
imp 7815 4196
imp 7736 7816
imp 7530 7817
all 7818
all 7819
all 7820
= 5527 375
imp 7822 89
all 7823
imp 7824 89
imp 7825 191
= 1104 2699
imp 7827 89
all 7828
imp 7829 89
= 1109 3324
imp 5573 3836
imp 7832 89
imp 7833 89
imp 7831 7834
imp 7835 89
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
all 7840
imp 7841 89
imp 7842 89
all 7843
imp 7844 89
imp 7845 89
all 7846
imp 7847 89
imp 7830 7848
imp 7849 89
imp 7826 7850
imp 7851 89
imp 7852 4159
imp 7853 89
imp 7854 89
all 7855
imp 7856 89
+ 6110 1
= 7858 1111
imp 7859 89
all 7860
imp 7861 89
imp 7862 191
= 3317 5802
imp 7864 89
all 7865
imp 7866 89
= 3322 6065
v n38
= 169 7869
imp 7870 89
all 7871
imp 7872 89
imp 7873 292
all 7874
all 7875
s 7181
* 7877 5
s 7878
= 297 7879
imp 7880 89
all 7881
imp 7882 89
* 1 7879
+ 7884 234
= 17 7885
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
imp 7883 7890
imp 7891 89
imp 7892 89
imp 7876 7893
imp 7894 89
imp 7895 89
imp 252 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
all 7902
imp 7903 89
imp 7904 3398
imp 7905 89
imp 7906 89
imp 7868 7907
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
imp 7867 7921
imp 7922 89
imp 7863 7923
imp 7924 89
imp 7925 3430
imp 7926 89
imp 7927 89
all 7928
imp 7929 89
imp 7930 3469
imp 7931 89
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
all 7936
imp 7937 89
* 296 5274
s 7939
= 7 7940
imp 7941 89
all 7942
imp 7943 89
* 1 7940
+ 7945 5
= 5538 7946
imp 7947 89
all 7948
imp 7949 89
imp 7950 89
imp 7944 7951
imp 7952 89
imp 7953 2190
imp 7954 89
imp 7955 89
imp 7938 7956
imp 7957 89
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
imp 7964 2220
imp 7965 89
imp 7966 89
imp 692 7967
imp 7968 89
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
all 7973
imp 7974 89
imp 3310 7975
all 7976
imp 7977 89
imp 3306 7978
imp 7979 89
imp 7980 89
imp 2076 7981
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
= 169 7940
imp 7990 89
all 7991
imp 7992 89
+ 7945 17
= 5538 7994
imp 7995 89
all 7996
imp 7997 89
imp 7998 89
imp 7993 7999
imp 8000 89
imp 8001 3784
imp 8002 89
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
all 8007
imp 8008 89
imp 8009 2220
imp 8010 89
imp 8011 89
imp 692 8012
imp 8013 89
imp 8014 89
all 8015
imp 8016 89
imp 8017 89
all 8018
imp 8019 89
imp 3310 8020
all 8021
imp 8022 89
imp 391 8023
imp 8024 89
imp 8025 89
imp 2076 8026
imp 8027 89
imp 8028 89
all 8029
imp 8030 89
imp 8031 89
all 8032
imp 8033 89
imp 8034 4196
imp 7989 8035
imp 7857 8036
all 8037
all 8038
all 8039
all 8040
* 296 5538
s 8042
= 7 8043
imp 8044 89
all 8045
imp 8046 89
* 1 8043
+ 8048 5
= 5802 8049
imp 8050 89
all 8051
imp 8052 89
imp 8053 89
imp 8047 8054
imp 8055 89
imp 8056 2190
imp 8057 89
imp 8058 89
imp 3477 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
all 8065
imp 8066 89
imp 8067 2220
imp 8068 89
imp 8069 89
imp 692 8070
imp 8071 89
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
all 8076
imp 8077 89
imp 3310 8078
all 8079
imp 8080 89
imp 3306 8081
imp 8082 89
imp 8083 89
imp 2076 8084
imp 8085 89
imp 8086 89
all 8087
imp 8088 89
imp 8089 89
all 8090
imp 8091 89
= 169 8043
imp 8093 89
all 8094
imp 8095 89
+ 8048 17
= 5802 8097
imp 8098 89
all 8099
imp 8100 89
imp 8101 89
imp 8096 8102
imp 8103 89
imp 8104 3784
imp 8105 89
imp 8106 89
all 8107
imp 8108 89
imp 8109 89
all 8110
imp 8111 89
imp 8112 2220
imp 8113 89
imp 8114 89
imp 692 8115
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
imp 8120 89
all 8121
imp 8122 89
imp 3310 8123
all 8124
imp 8125 89
imp 391 8126
imp 8127 89
imp 8128 89
imp 2076 8129
imp 8130 89
imp 8131 89
all 8132
imp 8133 89
imp 8134 89
all 8135
imp 8136 89
imp 8137 4196
imp 8092 8138
imp 4164 8139
all 8140
all 8141
all 8142
all 8143
all 8144
= 6073 3485
imp 8146 89
all 8147
imp 8148 89
imp 8149 89
imp 3483 8150
imp 8151 89
imp 8152 2190
imp 8153 89
imp 8154 89
imp 3477 8155
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
imp 8160 89
all 8161
imp 8162 89
imp 8163 2220
imp 8164 89
imp 8165 89
imp 692 8166
imp 8167 89
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
all 8172
imp 8173 89
imp 3310 8174
all 8175
imp 8176 89
imp 3306 8177
imp 8178 89
imp 8179 89
imp 2076 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
all 8186
imp 8187 89
= 6073 4061
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
imp 4060 8193
imp 8194 89
imp 8195 3784
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
all 8201
imp 8202 89
imp 8203 2220
imp 8204 89
imp 8205 89
imp 692 8206
imp 8207 89
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
all 8212
imp 8213 89
imp 3310 8214
all 8215
imp 8216 89
imp 391 8217
imp 8218 89
imp 8219 89
imp 2076 8220
imp 8221 89
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
all 8226
imp 8227 89
imp 8228 4196
imp 8188 8229
imp 4164 8230
all 8231
all 8232
all 8233
all 8234
all 8235
all 8236
spec 4231 2105 4718
spec 8237 1111 8238
spec 8145 1148 8239
spec 8041 1119 8240
spec 7821 1148 8241
spec 7454 375 8242
spec 7075 253 8243
spec 6705 1 8244
mp 6317 8245 4718
mp 6304 8246 4718
mp 5788 8247 4718
refl 253
law 8249
subst 6039 253 6028 8248 8250
refl 6028
law 8252
subst 6038 6028 253 8251 8253
+ 3891 6025
= 8255 6035
= 1 6022
= 1 253
imp 6769 2799
imp 6772 2802
imp 8260 89
imp 8259 8261
imp 8262 89
imp 8263 89
imp 6765 8264
imp 8265 89
imp 8266 89
all 8267
imp 8268 89
* 2594 2735
s 8270
= 7 8271
imp 8272 89
all 8273
imp 8274 89
* 1 8271
+ 8276 5
= 2699 8277
imp 8278 89
all 8279
imp 8280 89
imp 8281 89
imp 8275 8282
imp 8283 89
= 1035 59
imp 8285 89
imp 8284 8286
imp 8287 89
imp 8288 89
imp 8269 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
all 8295
= 253 6022
* 298 337
= 1035 8298
= 1156 1
* 327 298
= 64 8301
= 1 17
imp 7139 104
imp 7141 1461
imp 8305 89
imp 8304 8306
imp 8307 89
imp 8308 89
imp 7135 8309
imp 8310 89
imp 8311 89
all 8312
imp 8313 89
imp 8314 2799
imp 7151 8315
imp 7518 2799
imp 7520 2802
imp 8318 89
imp 8317 8319
imp 8320 89
imp 8321 89
imp 7514 8322
imp 8323 89
imp 8324 89
all 8325
imp 8326 89
imp 7518 104
imp 7520 1461
imp 8329 89
imp 8328 8330
imp 8331 89
imp 8332 89
imp 7514 8333
imp 8334 89
imp 8335 89
all 8336
imp 8337 89
imp 8338 104
imp 8327 8339
all 8340
= 5527 127
imp 8342 89
all 8343
imp 8344 89
imp 8345 191
= 128 2699
imp 8347 89
all 8348
imp 8349 89
= 1467 3324
imp 5573 2267
imp 8352 89
imp 8353 89
imp 8351 8354
imp 8355 89
imp 8356 89
all 8357
imp 8358 89
imp 8359 89
all 8360
imp 8361 89
imp 8362 89
all 8363
imp 8364 89
imp 8365 89
all 8366
imp 8367 89
imp 8350 8368
imp 8369 89
imp 8346 8370
imp 8371 89
imp 8372 4124
imp 8373 89
imp 8374 89
all 8375
imp 8376 89
imp 8372 4135
imp 8378 89
imp 8379 89
all 8380
imp 8381 89
imp 8382 104
imp 8377 8383
all 8384
all 8385
spec 4145 2105 4718
spec 8386 1111 8387
spec 8341 5 8388
spec 8316 298 8389
mp 8269 8390 4718
mp 6783 8391 4718
refl 5
law 8393
subst 8303 5 298 8392 8394
* 327 1
= 8396 8301
= 2092 8271
imp 8398 89
all 8399
imp 8400 89
+ 8276 298
= 2699 8402
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
imp 8401 8407
imp 8408 89
* 2346 2699
s 8410
= 169 8411
imp 8412 89
all 8413
imp 8414 89
* 1 8411
+ 8416 17
= 3080 8417
imp 8418 89
all 8419
imp 8420 89
imp 8421 89
imp 8415 8422
imp 8423 89
= 7 8411
imp 8425 89
all 8426
imp 8427 89
+ 8416 5
= 3080 8429
imp 8430 89
all 8431
imp 8432 89
imp 8433 89
imp 8428 8434
imp 8435 89
imp 8436 104
imp 8424 8437
* 2743 3080
s 8439
= 169 8440
imp 8441 89
all 8442
imp 8443 89
* 1 8440
+ 8445 17
= 3360 8446
imp 8447 89
all 8448
imp 8449 89
imp 8450 89
imp 8444 8451
imp 8452 89
= 7 8440
imp 8454 89
all 8455
imp 8456 89
+ 8445 5
= 3360 8458
imp 8459 89
all 8460
imp 8461 89
imp 8462 89
imp 8457 8463
imp 8464 89
imp 8465 104
imp 8453 8466
all 8467
* 373 3360
s 8469
= 169 8470
imp 8471 89
all 8472
imp 8473 89
* 1 8470
+ 8475 17
= 3324 8476
imp 8477 89
all 8478
imp 8479 89
imp 8480 89
imp 8474 8481
imp 8482 89
= 7 8470
imp 8484 89
all 8485
imp 8486 89
+ 8475 5
= 3324 8488
imp 8489 89
all 8490
imp 8491 89
imp 8492 89
imp 8487 8493
imp 8494 89
imp 8495 104
imp 8483 8496
all 8497
all 8498
= 5002 685
imp 8500 89
all 8501
imp 8502 89
imp 8503 89
imp 683 8504
imp 8505 89
= 5002 835
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
imp 834 8511
imp 8512 89
imp 8513 104
imp 8506 8514
all 8515
all 8516
all 8517
spec 848 2735 4718
spec 8518 2337 8519
spec 8499 1111 8520
spec 8468 1 8521
spec 8438 337 8522
mp 8284 8523 4718
mp 8409 8524 4718
refl 1
law 8526
subst 4597 1 337 8525 8527
refl 8298
law 8529
subst 8397 337 1 8528 8530
subst 8302 298 5 8395 8531
subst 8300 59 8298 8532 4718
intro 8533
mp 8285 4718 4718
intro 8535
intro 8536
mp 8287 4718 8537
intro 8538
dne 8539
mp 8285 8534 8540
intro 8541
mp 8284 4718 4718
intro 8543
intro 8544
mp 8287 4718 8545
intro 8546
dne 8547
mp 8284 8542 8548
intro 8549
mp 8288 4718 4718
intro 8551
intro 8552
mp 8290 4718 8553
intro 8554
dne 8555
mp 8288 8550 8556
intro 8557
mp 8269 4718 4718
intro 8559
intro 8560
mp 8290 4718 8561
intro 8562
dne 8563
mp 8269 8558 8564
intro 8565
mp 8291 8566 4718
mp 8299 4718 8567
intro 8568
gen 8569
mp 8293 4718 8570
intro 8571
dne 8572
mp 8297 4718 8573
intro 8574
gen 8575
mp 8296 4718 8576
intro 8577
dne 8578
refl 327
law 8580
subst 8258 327 6016 8579 8581
refl 6016
law 8583
subst 8257 6016 327 8582 8584
* 1119 1
+ 6033 8586
= 8587 6035
= 1 6024
= 1 298
= 3311 51
imp 8591 89
all 8592
imp 8593 89
imp 8594 191
= 456 2105
imp 8596 89
all 8597
imp 8598 89
= 4513 2337
imp 3359 4551
imp 8601 89
imp 8602 89
imp 8600 8603
imp 8604 89
imp 8605 89
all 8606
imp 8607 89
imp 8608 89
all 8609
imp 8610 89
imp 8611 89
all 8612
imp 8613 89
imp 8614 89
all 8615
imp 8616 89
imp 8599 8617
imp 8618 89
imp 8595 8619
imp 8620 89
= 327 59
imp 8622 89
imp 8621 8623
imp 8624 89
imp 8625 89
imp 8269 8626
imp 8627 89
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
all 8632
= 298 6024
* 298 1111
= 327 8635
= 253 1
* 327 2105
= 64 8638
= 8396 8638
= 6318 51
imp 8641 89
all 8642
imp 8643 89
imp 8644 191
= 456 2345
imp 8646 89
all 8647
imp 8648 89
= 4513 2735
imp 6364 4551
imp 8651 89
imp 8652 89
imp 8650 8653
imp 8654 89
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
all 8659
imp 8660 89
imp 8661 89
all 8662
imp 8663 89
imp 8664 89
all 8665
imp 8666 89
imp 8649 8667
imp 8668 89
imp 8645 8669
imp 8670 89
= 1 2105
imp 8671 8672
spec 4599 1111 4718
spec 8673 1 8674
mp 8621 8675 4718
subst 4597 1 1111 8676 8527
refl 8635
law 8678
subst 8640 1111 1 8677 8679
subst 8639 298 5 8395 8680
subst 8637 59 8635 8681 4718
intro 8682
mp 8622 4718 4718
intro 8684
intro 8685
mp 8624 4718 8686
intro 8687
dne 8688
mp 8622 8683 8689
intro 8690
mp 8621 4718 4718
intro 8692
intro 8693
mp 8624 4718 8694
intro 8695
dne 8696
mp 8621 8691 8697
intro 8698
mp 8625 4718 4718
intro 8700
intro 8701
mp 8627 4718 8702
intro 8703
dne 8704
mp 8625 8699 8705
intro 8706
mp 8627 4718 8561
intro 8708
dne 8709
mp 8269 8707 8710
intro 8711
mp 8628 8712 4718
mp 8636 4718 8713
intro 8714
gen 8715
mp 8630 4718 8716
intro 8717
dne 8718
mp 8634 4718 8719
intro 8720
gen 8721
mp 8633 4718 8722
intro 8723
dne 8724
refl 337
law 8726
subst 8590 337 6018 8725 8727
refl 6018
law 8729
subst 8589 6018 337 8728 8730
refl 5987
law 8732
subst 8588 337 6018 8731 8733
subst 8256 327 6016 8585 8734
subst 6036 253 6028 8254 8735
+ 6701 6022
+ 8737 6025
+ 6037 6022
+ 8739 6025
= 8738 8740
= 1 5996
imp 5476 5774
all 8743
imp 8744 89
imp 2609 8745
imp 8746 89
imp 8747 89
imp 2076 8748
imp 8749 89
imp 8750 89
all 8751
imp 8752 89
imp 8753 89
all 8754
imp 8755 89
* 2113 2105
s 8757
= 297 8758
imp 8759 89
all 8760
imp 8761 89
* 1 8758
+ 8763 234
= 2345 8764
imp 8765 89
all 8766
imp 8767 89
imp 8768 89
imp 8762 8769
imp 8770 89
= 3067 1111
imp 8772 89
all 8773
imp 8774 89
+ 2973 1
= 8776 2105
imp 8777 89
all 8778
imp 8779 89
* 2973 2345
s 8781
= 2446 8782
imp 8783 89
all 8784
imp 8785 89
* 1 8782
+ 8787 375
= 2586 8788
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
imp 8786 8793
imp 8794 89
imp 2758 6689
imp 8796 89
imp 8797 89
imp 2076 8798
imp 8799 89
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
all 8804
imp 8805 89
imp 5755 5880
all 8807
imp 8808 89
imp 5751 8809
imp 8810 89
imp 8811 89
imp 2076 8812
imp 8813 89
imp 8814 89
all 8815
imp 8816 89
imp 8817 89
all 8818
imp 8819 89
+ 1 234
= 5 8821
imp 8820 8822
imp 8806 8823
imp 8795 8824
imp 8780 8825
= 3311 2345
imp 8827 89
all 8828
imp 8829 89
* 2594 2586
s 8831
= 1097 8832
imp 8833 89
all 8834
imp 8835 89
* 1 8832
+ 8837 337
= 2337 8838
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
imp 8836 8843
imp 8844 89
imp 3127 7058
imp 8846 89
imp 8847 89
imp 2076 8848
imp 8849 89
imp 8850 89
all 8851
imp 8852 89
imp 8853 89
all 8854
imp 8855 89
imp 6446 7055
all 8857
imp 8858 89
imp 6686 8859
imp 8860 89
imp 8861 89
imp 2076 8862
imp 8863 89
imp 8864 89
all 8865
imp 8866 89
imp 8867 89
all 8868
imp 8869 89
+ 1 375
= 5 8871
imp 8870 8872
imp 8856 8873
imp 8845 8874
imp 8830 8875
all 8876
= 6318 2586
imp 8878 89
all 8879
imp 8880 89
* 2346 2337
s 8882
= 374 8883
imp 8884 89
all 8885
imp 8886 89
* 1 8883
+ 8888 112
= 2735 8889
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
imp 8887 8894
imp 8895 89
imp 7163 7438
imp 8897 89
imp 8898 89
imp 2076 8899
imp 8900 89
imp 8901 89
all 8902
imp 8903 89
imp 8904 89
all 8905
imp 8906 89
imp 6787 7435
all 8908
imp 8909 89
imp 7002 8910
imp 8911 89
imp 8912 89
imp 2076 8913
imp 8914 89
imp 8915 89
all 8916
imp 8917 89
imp 8918 89
all 8919
imp 8920 89
imp 8921 4496
imp 8907 8922
imp 8896 8923
imp 8881 8924
all 8925
all 8926
= 4862 127
imp 8928 89
all 8929
imp 8930 89
* 2743 2735
s 8932
= 374 8933
imp 8934 89
all 8935
imp 8936 89
* 1 8933
+ 8938 112
= 2699 8939
imp 8940 89
all 8941
imp 8942 89
imp 8943 89
imp 8937 8944
imp 8945 89
imp 3306 7804
imp 8947 89
imp 8948 89
imp 2076 8949
imp 8950 89
imp 8951 89
all 8952
imp 8953 89
imp 8954 89
all 8955
imp 8956 89
imp 7167 7801
all 8958
imp 8959 89
imp 7382 8960
imp 8961 89
imp 8962 89
imp 2076 8963
imp 8964 89
imp 8965 89
all 8966
imp 8967 89
imp 8968 89
all 8969
imp 8970 89
imp 8971 4496
imp 8957 8972
imp 8946 8973
imp 8931 8974
all 8975
all 8976
all 8977
= 374 5214
imp 8979 89
all 8980
imp 8981 89
+ 5219 112
= 3080 8983
imp 8984 89
all 8985
imp 8986 89
imp 8987 89
imp 8982 8988
imp 8989 89
imp 3306 8023
imp 8991 89
imp 8992 89
imp 2076 8993
imp 8994 89
imp 8995 89
all 8996
imp 8997 89
imp 8998 89
all 8999
imp 9000 89
imp 4481 8020
all 9002
imp 9003 89
imp 4477 9004
imp 9005 89
imp 9006 89
imp 2076 9007
imp 9008 89
imp 9009 89
all 9010
imp 9011 89
imp 9012 89
all 9013
imp 9014 89
imp 9015 4496
imp 9001 9016
imp 8990 9017
imp 1460 9018
all 9019
all 9020
all 9021
all 9022
= 3360 4458
imp 9024 89
all 9025
imp 9026 89
imp 9027 89
imp 4457 9028
imp 9029 89
= 5802 3743
imp 9031 89
all 9032
imp 9033 89
imp 9034 89
imp 3741 9035
imp 9036 89
imp 9037 3784
imp 9038 89
imp 9039 89
all 9040
imp 9041 89
imp 9042 89
all 9043
imp 9044 89
imp 9045 2220
imp 9046 89
imp 9047 89
imp 692 9048
imp 9049 89
imp 9050 89
all 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
imp 3310 9056
all 9057
imp 9058 89
imp 3306 9059
imp 9060 89
imp 9061 89
imp 2076 9062
imp 9063 89
imp 9064 89
all 9065
imp 9066 89
imp 9067 89
all 9068
imp 9069 89
imp 4481 9056
all 9071
imp 9072 89
imp 4477 9073
imp 9074 89
imp 9075 89
imp 2076 9076
imp 9077 89
imp 9078 89
all 9079
imp 9080 89
imp 9081 89
all 9082
imp 9083 89
imp 9084 4496
imp 9070 9085
imp 9030 9086
imp 1460 9087
all 9088
all 9089
all 9090
all 9091
all 9092
spec 4506 2105 4718
spec 9093 1111 9094
spec 9023 1119 9095
spec 8978 1148 9096
spec 8927 127 9097
spec 8877 1 9098
spec 8826 17 9099
mp 8775 9100 4718
mp 8771 9101 4718
mp 5788 9102 4718
mp 8756 9103 4718
subst 4597 1 6014 9104 8527
refl 6014
law 9106
subst 8742 6014 1 9105 9107
refl 6030
law 9109
subst 8741 1 6014 9108 9110
subst 6027 6030 5987 8736 9111
* 17 375
* 127 375
* 234 375
* 1156 1119
* 375 9116
+ 9115 9117
+ 9114 9118
+ 9113 9119
= 1 6026
+ 9114 9115
+ 9113 9122
+ 9123 9117
* 112 337
* 234 337
* 375 337
+ 9126 9127
+ 9125 9128
* 1119 1148
* 337 9130
+ 9129 9131
= 9132 1
+ 9122 9117
+ 9113 9134
+ 9128 9131
+ 9125 9136
+ 9125 1
= 9137 9138
+ 9128 1
+ 9127 1
+ 9126 9141
= 9140 9142
* 375 298
+ 9144 5
+ 9145 1
+ 9144 8
= 9146 9147
all 9148
spec 23 9114 4718
spec 9149 9115 9150
spec 9143 9117 9151
refl 9135
law 9153
subst 9139 9134 9119 9152 9154
+ 9129 1
+ 9125 9140
= 9156 9157
* 127 298
+ 9159 5
+ 9160 1
+ 9159 8
= 9161 9162
all 9163
spec 23 9113 4718
spec 9164 9122 9165
spec 9158 9117 9166
subst 9133 9135 9120 9155 9167
+ 9123 6019
+ 9129 6025
= 9170 9156
= 6025 1
* 375 1156
* 9173 1119
* 337 1119
* 9175 1
* 337 8586
= 9176 9177
* 298 5
* 9179 1
* 298 59
= 9180 9181
all 9182
spec 86 375 4718
spec 9183 1156 9184
spec 9178 1119 9185
* 1156 375
* 9187 1119
* 1119 337
* 9189 1148
* 1 1148
= 9190 9191
* 1 1119
= 8586 9193
spec 66 1156 4718
spec 9194 375 9195
refl 9188
law 9197
subst 9192 9187 9173 9196 9198
= 1 9190
* 9189 1
* 1119 6701
= 9201 9202
* 1148 5
* 9204 1
* 1148 59
= 9205 9206
all 9207
spec 86 1156 4718
spec 9208 375 9209
spec 9203 1119 9210
subst 9200 9188 6019 9211 9198
subst 9172 9188 9174 9199 9212
subst 9172 9174 9117 9186 9213
refl 9169
law 9215
subst 9171 6019 9117 9214 9216
+ 1 6025
= 6026 9218
= 6023 1
+ 9113 9114
+ 9221 9115
+ 9125 9126
+ 9223 1
+ 9126 1
+ 9125 9225
= 9224 9226
spec 9164 9114 9165
spec 9227 9115 9228
+ 9221 6016
+ 9223 6022
= 9231 9224
* 1 337
= 6701 9233
spec 66 375 4718
spec 9234 234 9235
refl 9230
law 9237
subst 9232 6016 9115 9236 9238
= 6023 6031
= 6021 1
* 375 17
+ 9242 5991
* 337 112
+ 9244 5993
= 9245 1
+ 9113 5991
+ 9125 5993
= 9248 9138
spec 9234 127 9235
refl 9247
law 9251
subst 9249 5991 9114 9250 9252
+ 1 5993
= 9245 9254
spec 9234 17 9235
refl 9243
law 9257
subst 9255 9242 9113 9256 9258
subst 9246 9247 9221 9253 9259
* 337 113
+ 9244 6701
= 9261 9262
* 298 8
+ 9179 7070
= 9264 9265
all 9266
spec 74 375 4718
spec 9267 17 9268
spec 9263 127 9269
subst 9241 9243 9221 9260 9270
refl 6017
law 9272
subst 9240 6015 9221 9271 9273
subst 9220 9230 9222 9239 9274
subst 9220 9222 9123 9229 9275
refl 6020
law 9277
subst 9219 6017 9123 9276 9278
subst 6027 9169 9124 9217 9279
subst 6027 9124 9120 9168 9280
subst 9121 6020 9120 9281 9278
+ 9113 9118
+ 9283 9114
+ 9127 9131
+ 9125 9285
+ 9286 9126
= 9287 1
+ 9118 9114
+ 9113 9289
+ 9285 9126
+ 9125 9291
= 9292 9138
= 9291 1
+ 9114 9117
+ 9115 9295
+ 9127 9225
= 9297 9142
* 337 298
+ 9299 8
+ 9299 1
+ 5 9301
= 9300 9302
all 9303
spec 34 9115 4718
spec 9304 9114 9305
spec 9298 9117 9306
+ 9117 9114
+ 9115 9308
+ 9131 9126
+ 9127 9310
= 9311 9141
+ 9131 1
+ 1 9131
= 9313 9314
spec 15 9117 4718
spec 9315 9114 9316
refl 9309
law 9318
subst 9312 9308 9295 9317 9319
+ 9285 1
+ 9127 9313
= 9321 9322
+ 9299 5
+ 9324 1
= 9325 9300
all 9326
spec 23 9115 4718
spec 9327 9117 9328
spec 9323 9114 9329
subst 9294 9309 9296 9320 9330
subst 9294 9296 9119 9307 9331
refl 9290
law 9333
subst 9293 9289 9119 9332 9334
+ 9286 1
+ 9125 9321
= 9336 9337
spec 9164 9118 9165
spec 9338 9114 9339
subst 9288 9290 9120 9335 9340
+ 9283 5991
+ 9286 5993
= 9343 9336
refl 9342
law 9345
subst 9344 5991 9114 9250 9346
= 6012 9254
= 6011 1
+ 234 9116
+ 17 9350
* 375 9351
+ 375 9130
+ 112 9353
* 337 9354
= 9355 1
* 375 9350
+ 9242 9357
* 337 9353
+ 9244 9359
= 9360 1
+ 9113 9357
+ 9125 9359
= 9363 9138
= 9359 1
+ 6016 9117
+ 6022 9131
= 9367 9314
refl 9366
law 9369
subst 9368 6016 9115 9236 9370
* 337 1104
+ 6022 6701
= 9372 9373
spec 9267 234 9268
spec 9374 9116 9375
subst 9365 9366 9118 9371 9376
refl 9362
law 9378
subst 9364 9357 9118 9377 9379
+ 1 9359
= 9360 9381
refl 9358
law 9383
subst 9382 9242 9113 9256 9384
subst 9361 9362 9283 9380 9385
spec 9263 9350 9269
subst 9356 9358 9283 9386 9387
= 6011 6701
= 6010 1
+ 17 9116
+ 9391 234
+ 112 9130
+ 9393 375
= 9394 1
+ 9116 234
+ 17 9396
+ 9130 375
+ 112 9398
= 9399 113
+ 9130 1
+ 1 9130
= 9401 9402
spec 15 9116 4718
spec 9403 234 9404
refl 9397
law 9406
subst 9400 9396 9350 9405 9407
+ 9393 1
+ 112 9401
= 9409 9410
+ 127 5
+ 9412 1
+ 127 8
= 9413 9414
all 9415
spec 23 17 4718
spec 9416 9116 9417
spec 9411 234 9418
subst 9395 9397 9351 9408 9419
= 6010 8871
= 6009 113
* 1148 1
= 9423 9191
spec 66 1119 4718
spec 9424 1156 9425
refl 6004
law 9427
subst 9422 6003 9116 9426 9428
refl 6005
law 9430
subst 9421 6004 9391 9429 9431
subst 9390 9392 9351 9420 9432
refl 6006
law 9434
subst 9389 6005 9351 9433 9435
subst 9349 9352 9283 9388 9436
refl 6007
law 9438
subst 9348 6006 9283 9437 9439
subst 6013 9342 9284 9347 9440
subst 6013 9284 9120 9341 9441
subst 6013 9120 6020 9282 9442
subst 6013 6020 5987 9112 9443
* 337 8871
+ 9445 5993
= 9446 6012
= 1 127
= 2446 2596
imp 9449 89
all 9450
imp 9451 89
+ 2601 375
= 17 9453
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
imp 9452 9458
imp 9459 89
imp 5476 5616
all 9461
imp 9462 89
imp 9460 9463
imp 9464 89
imp 9465 89
imp 2076 9466
imp 9467 89
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
all 9472
imp 9473 89
+ 1148 1
= 9475 1111
imp 9476 89
all 9477
imp 9478 89
= 1097 2348
imp 9480 89
all 9481
imp 9482 89
+ 2353 337
= 17 9484
imp 9485 89
all 9486
imp 9487 89
imp 9488 89
imp 9483 9489
imp 9490 89
imp 5648 5861
imp 9492 89
imp 9493 89
all 9494
imp 9495 89
imp 9496 89
all 9497
imp 9498 89
imp 9499 2220
imp 9500 89
imp 9501 89
imp 692 9502
imp 9503 89
imp 9504 89
all 9505
imp 9506 89
imp 9507 89
all 9508
imp 9509 89
imp 5755 9510
all 9511
imp 9512 89
imp 9491 9513
imp 9514 89
imp 9515 89
imp 2076 9516
imp 9517 89
imp 9518 89
all 9519
imp 9520 89
imp 9521 89
all 9522
imp 9523 89
+ 1 6008
= 127 9525
imp 8820 9526
imp 9524 9527
imp 3321 9528
imp 7748 7036
imp 9530 89
imp 9531 89
all 9532
imp 9533 89
imp 9534 89
all 9535
imp 9536 89
imp 9537 2220
imp 9538 89
imp 9539 89
imp 692 9540
imp 9541 89
imp 9542 89
all 9543
imp 9544 89
imp 9545 89
all 9546
imp 9547 89
imp 6446 9548
all 9549
imp 9550 89
imp 2758 9551
imp 9552 89
imp 9553 89
imp 2076 9554
imp 9555 89
imp 9556 89
all 9557
imp 9558 89
imp 9559 89
all 9560
imp 9561 89
* 1111 1148
+ 1 9563
= 5 9564
imp 8870 9565
imp 9562 9566
imp 6328 9567
all 9568
= 113 2586
imp 9570 89
all 9571
imp 9572 89
imp 8001 2645
imp 9574 89
imp 9575 89
all 9576
imp 9577 89
imp 9578 89
all 9579
imp 9580 89
imp 9581 2220
imp 9582 89
imp 9583 89
imp 692 9584
imp 9585 89
imp 9586 89
all 9587
imp 9588 89
imp 9589 89
all 9590
imp 9591 89
imp 2310 9592
all 9593
imp 9594 89
imp 1425 9595
imp 9596 89
imp 9597 89
imp 2076 9598
imp 9599 89
imp 9600 89
all 9601
imp 9602 89
imp 9603 89
all 9604
imp 9605 89
imp 2310 5667
all 9607
imp 9608 89
imp 1390 9609
imp 9610 89
imp 9611 89
imp 2076 9612
imp 9613 89
imp 9614 89
all 9615
imp 9616 89
imp 9617 89
all 9618
imp 9619 89
* 17 1111
+ 1 9621
= 5 9622
imp 9620 9623
imp 9606 9624
imp 9573 9625
all 9626
all 9627
spec 9628 1119 4718
spec 9569 112 9629
spec 9529 17 9630
= 9475 2113
imp 9632 89
all 9633
imp 9634 89
= 3317 2973
imp 9636 89
all 9637
imp 9638 89
= 8776 5
imp 9640 89
all 9641
imp 9642 89
= 3317 5
imp 9644 89
all 9645
imp 9646 89
imp 9643 9647
imp 9639 9648
= 6324 17
imp 9650 89
all 9651
imp 9652 89
= 6324 5
imp 9654 89
all 9655
imp 9656 89
imp 108 9657
imp 9653 9658
all 9659
spec 125 1119 4718
spec 9660 1120 9661
spec 9649 1148 9662
spec 102 1119 4718
mp 9635 9663 9664
mp 8775 9665 4718
mp 9479 9631 9666
mp 9474 9667 4718
mp 8756 9668 4718
refl 112
law 9670
subst 9448 112 6004 9669 9671
subst 9447 6004 112 9672 9439
subst 6002 6007 5987 9444 9673
+ 6701 5993
= 9675 6001
imp 5755 5616
all 9677
imp 9678 89
imp 3909 9679
imp 9680 89
imp 9681 89
imp 2076 9682
imp 9683 89
imp 9684 89
all 9685
imp 9686 89
imp 9687 89
all 9688
imp 9689 89
* 2113 2586
s 9691
= 2446 9692
imp 9693 89
all 9694
imp 9695 89
* 1 9692
+ 9697 375
= 2337 9698
imp 9699 89
all 9700
imp 9701 89
imp 9702 89
imp 9696 9703
imp 9704 89
* 2973 2337
s 9706
= 1097 9707
imp 9708 89
all 9709
imp 9710 89
* 1 9707
+ 9712 337
= 2735 9713
imp 9714 89
all 9715
imp 9716 89
imp 9717 89
imp 9711 9718
imp 9719 89
imp 6446 9510
all 9721
imp 9722 89
imp 3202 9723
imp 9724 89
imp 9725 89
imp 2076 9726
imp 9727 89
imp 9728 89
all 9729
imp 9730 89
imp 9731 89
all 9732
imp 9733 89
imp 5751 9513
imp 9735 89
imp 9736 89
imp 2076 9737
imp 9738 89
imp 9739 89
all 9740
imp 9741 89
imp 9742 89
all 9743
imp 9744 89
= 17 8871
imp 9745 9746
imp 9734 9747
imp 9720 9748
imp 8780 9749
imp 6787 9548
all 9751
imp 9752 89
imp 3127 9753
imp 9754 89
imp 9755 89
imp 2076 9756
imp 9757 89
imp 9758 89
all 9759
imp 9760 89
imp 9761 89
all 9762
imp 9763 89
imp 6686 9551
imp 9765 89
imp 9766 89
imp 2076 9767
imp 9768 89
imp 9769 89
all 9770
imp 9771 89
imp 9772 89
all 9773
imp 9774 89
+ 1 337
= 5 9776
imp 9775 9777
imp 9764 9778
imp 8409 9779
imp 8830 9780
all 9781
= 374 8411
imp 9783 89
all 9784
imp 9785 89
+ 8416 112
= 3080 9787
imp 9788 89
all 9789
imp 9790 89
imp 9791 89
imp 9786 9792
imp 9793 89
imp 8001 7416
imp 9795 89
imp 9796 89
all 9797
imp 9798 89
imp 9799 89
all 9800
imp 9801 89
imp 9802 2220
imp 9803 89
imp 9804 89
imp 692 9805
imp 9806 89
imp 9807 89
all 9808
imp 9809 89
imp 9810 89
all 9811
imp 9812 89
imp 7167 9813
all 9814
imp 9815 89
imp 7163 9816
imp 9817 89
imp 9818 89
imp 2076 9819
imp 9820 89
imp 9821 89
all 9822
imp 9823 89
imp 9824 89
all 9825
imp 9826 89
imp 6787 9813
all 9828
imp 9829 89
imp 7002 9830
imp 9831 89
imp 9832 89
imp 2076 9833
imp 9834 89
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
all 9839
imp 9840 89
imp 9841 4496
imp 9827 9842
imp 9794 9843
imp 8881 9844
all 9845
all 9846
= 374 8440
imp 9848 89
all 9849
imp 9850 89
+ 8445 112
= 3360 9852
imp 9853 89
all 9854
imp 9855 89
imp 9856 89
imp 9851 9857
imp 9858 89
imp 8104 7782
imp 9860 89
imp 9861 89
all 9862
imp 9863 89
imp 9864 89
all 9865
imp 9866 89
imp 9867 2220
imp 9868 89
imp 9869 89
imp 692 9870
imp 9871 89
imp 9872 89
all 9873
imp 9874 89
imp 9875 89
all 9876
imp 9877 89
imp 3310 9878
all 9879
imp 9880 89
imp 3306 9881
imp 9882 89
imp 9883 89
imp 2076 9884
imp 9885 89
imp 9886 89
all 9887
imp 9888 89
imp 9889 89
all 9890
imp 9891 89
imp 7167 9878
all 9893
imp 9894 89
imp 7382 9895
imp 9896 89
imp 9897 89
imp 2076 9898
imp 9899 89
imp 9900 89
all 9901
imp 9902 89
imp 9903 89
all 9904
imp 9905 89
imp 9906 4496
imp 9892 9907
imp 9859 9908
imp 8931 9909
all 9910
all 9911
all 9912
= 374 4969
imp 9914 89
all 9915
imp 9916 89
+ 4974 112
= 3324 9918
imp 9919 89
all 9920
imp 9921 89
imp 9922 89
imp 9917 9923
imp 9924 89
* 296 5802
s 9926
= 169 9927
imp 9928 89
all 9929
imp 9930 89
* 1 9927
+ 9932 17
= 6073 9933
imp 9934 89
all 9935
imp 9936 89
imp 9937 89
imp 9931 9938
imp 9939 89
imp 9940 3784
imp 9941 89
imp 9942 89
all 9943
imp 9944 89
imp 9945 89
all 9946
imp 9947 89
imp 9948 2220
imp 9949 89
imp 9950 89
imp 692 9951
imp 9952 89
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
all 9957
imp 9958 89
imp 3310 9959
all 9960
imp 9961 89
imp 3306 9962
imp 9963 89
imp 9964 89
imp 2076 9965
imp 9966 89
imp 9967 89
all 9968
imp 9969 89
imp 9970 89
all 9971
imp 9972 89
imp 4481 9959
all 9974
imp 9975 89
imp 4477 9976
imp 9977 89
imp 9978 89
imp 2076 9979
imp 9980 89
imp 9981 89
all 9982
imp 9983 89
imp 9984 89
all 9985
imp 9986 89
imp 9987 4496
imp 9973 9988
imp 9925 9989
imp 1460 9990
all 9991
all 9992
all 9993
all 9994
= 5002 4458
imp 9996 89
all 9997
imp 9998 89
imp 9999 89
imp 4457 10000
imp 10001 89
= 6102 3743
imp 10003 89
all 10004
imp 10005 89
imp 10006 89
imp 3741 10007
imp 10008 89
imp 10009 3784
imp 10010 89
imp 10011 89
all 10012
imp 10013 89
imp 10014 89
all 10015
imp 10016 89
imp 10017 2220
imp 10018 89
imp 10019 89
imp 692 10020
imp 10021 89
imp 10022 89
all 10023
imp 10024 89
imp 10025 89
all 10026
imp 10027 89
imp 3310 10028
all 10029
imp 10030 89
imp 3306 10031
imp 10032 89
imp 10033 89
imp 2076 10034
imp 10035 89
imp 10036 89
all 10037
imp 10038 89
imp 10039 89
all 10040
imp 10041 89
imp 4481 10028
all 10043
imp 10044 89
imp 4477 10045
imp 10046 89
imp 10047 89
imp 2076 10048
imp 10049 89
imp 10050 89
all 10051
imp 10052 89
imp 10053 89
all 10054
imp 10055 89
imp 10056 4496
imp 10042 10057
imp 10002 10058
imp 1460 10059
all 10060
all 10061
all 10062
all 10063
all 10064
spec 4506 2586 4718
spec 10065 2345 10066
spec 9995 1119 10067
spec 9913 1148 10068
spec 9847 234 10069
spec 9782 5 10070
spec 9750 112 10071
mp 8775 10072 4718
mp 9705 10073 4718
mp 9690 10074 4718
mp 9474 10075 4718
subst 8303 5 5996 10076 8394
refl 5998
law 10078
subst 9676 5996 5 10077 10079
subst 5995 5998 5987 9674 10080
+ 1 327
= 10082 5994
= 1 1156
= 3067 2348
imp 10085 89
all 10086
imp 10087 89
+ 2353 1148
= 17 10089
imp 10090 89
all 10091
imp 10092 89
imp 10093 89
imp 10088 10094
imp 10095 89
imp 6256 6957
imp 10097 89
imp 10098 89
all 10099
imp 10100 89
imp 10101 89
all 10102
imp 10103 89
imp 10104 2220
imp 10105 89
imp 10106 89
imp 692 10107
imp 10108 89
imp 10109 89
all 10110
imp 10111 89
imp 10112 89
all 10113
imp 10114 89
imp 5755 10115
all 10116
imp 10117 89
imp 10096 10118
imp 10119 89
imp 10120 89
imp 2076 10121
imp 10122 89
imp 10123 89
all 10124
imp 10125 89
imp 10126 89
all 10127
imp 10128 89
= 8776 2745
imp 10130 89
all 10131
imp 10132 89
+ 2750 1111
= 17 10134
imp 10135 89
all 10136
imp 10137 89
imp 10138 89
imp 10133 10139
imp 10140 89
imp 6626 7337
imp 10142 89
imp 10143 89
all 10144
imp 10145 89
imp 10146 89
all 10147
imp 10148 89
imp 10149 2220
imp 10150 89
imp 10151 89
imp 692 10152
imp 10153 89
imp 10154 89
all 10155
imp 10156 89
imp 10157 89
all 10158
imp 10159 89
imp 6446 10160
all 10161
imp 10162 89
imp 10141 10163
imp 10164 89
imp 10165 89
imp 2076 10166
imp 10167 89
imp 10168 89
all 10169
imp 10170 89
imp 10171 89
all 10172
imp 10173 89
imp 6686 9723
imp 10175 89
imp 10176 89
imp 2076 10177
imp 10178 89
imp 10179 89
all 10180
imp 10181 89
imp 10182 89
all 10183
imp 10184 89
= 1156 6701
imp 10185 10186
imp 10174 10187
imp 6430 10188
imp 6942 7703
imp 10190 89
imp 10191 89
all 10192
imp 10193 89
imp 10194 89
all 10195
imp 10196 89
imp 10197 2220
imp 10198 89
imp 10199 89
imp 692 10200
imp 10201 89
imp 10202 89
all 10203
imp 10204 89
imp 10205 89
all 10206
imp 10207 89
imp 6787 10208
all 10209
imp 10210 89
imp 3127 10211
imp 10212 89
imp 10213 89
imp 2076 10214
imp 10215 89
imp 10216 89
all 10217
imp 10218 89
imp 10219 89
all 10220
imp 10221 89
imp 7002 9753
imp 10223 89
imp 10224 89
imp 2076 10225
imp 10226 89
imp 10227 89
all 10228
imp 10229 89
imp 10230 89
all 10231
imp 10232 89
imp 10233 7071
imp 10222 10234
imp 6783 10235
all 10236
imp 7322 7956
imp 10238 89
imp 10239 89
all 10240
imp 10241 89
imp 10242 89
all 10243
imp 10244 89
imp 10245 2220
imp 10246 89
imp 10247 89
imp 692 10248
imp 10249 89
imp 10250 89
all 10251
imp 10252 89
imp 10253 89
all 10254
imp 10255 89
imp 7167 10256
all 10257
imp 10258 89
imp 7163 10259
imp 10260 89
imp 10261 89
imp 2076 10262
imp 10263 89
imp 10264 89
all 10265
imp 10266 89
imp 10267 89
all 10268
imp 10269 89
imp 7382 9816
imp 10271 89
imp 10272 89
imp 2076 10273
imp 10274 89
imp 10275 89
all 10276
imp 10277 89
imp 10278 89
all 10279
imp 10280 89
imp 10281 4196
imp 10270 10282
imp 7151 10283
all 10284
all 10285
imp 7685 8059
imp 10287 89
imp 10288 89
all 10289
imp 10290 89
imp 10291 89
all 10292
imp 10293 89
imp 10294 2220
imp 10295 89
imp 10296 89
imp 692 10297
imp 10298 89
imp 10299 89
all 10300
imp 10301 89
imp 10302 89
all 10303
imp 10304 89
imp 3310 10305
all 10306
imp 10307 89
imp 3306 10308
imp 10309 89
imp 10310 89
imp 2076 10311
imp 10312 89
imp 10313 89
all 10314
imp 10315 89
imp 10316 89
all 10317
imp 10318 89
imp 391 9881
imp 10320 89
imp 10321 89
imp 2076 10322
imp 10323 89
imp 10324 89
all 10325
imp 10326 89
imp 10327 89
all 10328
imp 10329 89
imp 10330 4196
imp 10319 10331
imp 7530 10332
all 10333
all 10334
all 10335
= 7 9927
imp 10337 89
all 10338
imp 10339 89
+ 9932 5
= 6073 10341
imp 10342 89
all 10343
imp 10344 89
imp 10345 89
imp 10340 10346
imp 10347 89
imp 10348 2190
imp 10349 89
imp 10350 89
imp 7938 10351
imp 10352 89
imp 10353 89
all 10354
imp 10355 89
imp 10356 89
all 10357
imp 10358 89
imp 10359 2220
imp 10360 89
imp 10361 89
imp 692 10362
imp 10363 89
imp 10364 89
all 10365
imp 10366 89
imp 10367 89
all 10368
imp 10369 89
imp 3310 10370
all 10371
imp 10372 89
imp 3306 10373
imp 10374 89
imp 10375 89
imp 2076 10376
imp 10377 89
imp 10378 89
all 10379
imp 10380 89
imp 10381 89
all 10382
imp 10383 89
imp 391 9962
imp 10385 89
imp 10386 89
imp 2076 10387
imp 10388 89
imp 10389 89
all 10390
imp 10391 89
imp 10392 89
all 10393
imp 10394 89
imp 10395 4196
imp 10384 10396
imp 7857 10397
all 10398
all 10399
all 10400
all 10401
* 296 6073
s 10403
= 7 10404
imp 10405 89
all 10406
imp 10407 89
* 1 10404
+ 10409 5
= 6102 10410
imp 10411 89
all 10412
imp 10413 89
imp 10414 89
imp 10408 10415
imp 10416 89
imp 10417 2190
imp 10418 89
imp 10419 89
imp 3477 10420
imp 10421 89
imp 10422 89
all 10423
imp 10424 89
imp 10425 89
all 10426
imp 10427 89
imp 10428 2220
imp 10429 89
imp 10430 89
imp 692 10431
imp 10432 89
imp 10433 89
all 10434
imp 10435 89
imp 10436 89
all 10437
imp 10438 89
imp 3310 10439
all 10440
imp 10441 89
imp 3306 10442
imp 10443 89
imp 10444 89
imp 2076 10445
imp 10446 89
imp 10447 89
all 10448
imp 10449 89
imp 10450 89
all 10451
imp 10452 89
= 169 10404
imp 10454 89
all 10455
imp 10456 89
+ 10409 17
= 6102 10458
imp 10459 89
all 10460
imp 10461 89
imp 10462 89
imp 10457 10463
imp 10464 89
imp 10465 3784
imp 10466 89
imp 10467 89
all 10468
imp 10469 89
imp 10470 89
all 10471
imp 10472 89
imp 10473 2220
imp 10474 89
imp 10475 89
imp 692 10476
imp 10477 89
imp 10478 89
all 10479
imp 10480 89
imp 10481 89
all 10482
imp 10483 89
imp 3310 10484
all 10485
imp 10486 89
imp 391 10487
imp 10488 89
imp 10489 89
imp 2076 10490
imp 10491 89
imp 10492 89
all 10493
imp 10494 89
imp 10495 89
all 10496
imp 10497 89
imp 10498 4196
imp 10453 10499
imp 4164 10500
all 10501
all 10502
all 10503
all 10504
all 10505
= 6065 3485
imp 10507 89
all 10508
imp 10509 89
imp 10510 89
imp 3483 10511
imp 10512 89
imp 10513 2190
imp 10514 89
imp 10515 89
imp 3477 10516
imp 10517 89
imp 10518 89
all 10519
imp 10520 89
imp 10521 89
all 10522
imp 10523 89
imp 10524 2220
imp 10525 89
imp 10526 89
imp 692 10527
imp 10528 89
imp 10529 89
all 10530
imp 10531 89
imp 10532 89
all 10533
imp 10534 89
imp 3310 10535
all 10536
imp 10537 89
imp 3306 10538
imp 10539 89
imp 10540 89
imp 2076 10541
imp 10542 89
imp 10543 89
all 10544
imp 10545 89
imp 10546 89
all 10547
imp 10548 89
= 6065 4061
imp 10550 89
all 10551
imp 10552 89
imp 10553 89
imp 4060 10554
imp 10555 89
imp 10556 3784
imp 10557 89
imp 10558 89
all 10559
imp 10560 89
imp 10561 89
all 10562
imp 10563 89
imp 10564 2220
imp 10565 89
imp 10566 89
imp 692 10567
imp 10568 89
imp 10569 89
all 10570
imp 10571 89
imp 10572 89
all 10573
imp 10574 89
imp 3310 10575
all 10576
imp 10577 89
imp 391 10578
imp 10579 89
imp 10580 89
imp 2076 10581
imp 10582 89
imp 10583 89
all 10584
imp 10585 89
imp 10586 89
all 10587
imp 10588 89
imp 10589 4196
imp 10549 10590
imp 4164 10591
all 10592
all 10593
all 10594
all 10595
all 10596
all 10597
spec 4231 2586 4718
spec 10598 2345 10599
spec 10506 1148 10600
spec 10402 1119 10601
spec 10336 1148 10602
spec 10286 375 10603
spec 10237 1035 10604
spec 10189 5 10605
mp 6317 10606 4718
mp 10129 10607 4718
mp 9690 10608 4718
refl 1035
law 10610
subst 10084 1035 4722 10609 10611
+ 4774 1
= 10613 5994
= 1 327
= 7 8832
imp 10616 89
all 10617
imp 10618 89
+ 8837 5
= 2337 10620
imp 10621 89
all 10622
imp 10623 89
imp 10624 89
imp 10619 10625
imp 10626 89
= 253 59
imp 10628 89
imp 10627 10629
imp 10630 89
imp 10631 89
imp 8269 10632
imp 10633 89
imp 10634 89
all 10635
imp 10636 89
imp 10637 89
all 10638
= 327 5993
* 298 375
= 253 10641
= 1035 1
* 327 337
= 64 10644
= 8396 10644
= 169 8883
imp 10647 89
all 10648
imp 10649 89
+ 8888 17
= 2735 10651
imp 10652 89
all 10653
imp 10654 89
imp 10655 89
imp 10650 10656
imp 10657 89
= 7 8883
imp 10659 89
all 10660
imp 10661 89
+ 8888 5
= 2735 10663
imp 10664 89
all 10665
imp 10666 89
imp 10667 89
imp 10662 10668
imp 10669 89
imp 10670 104
imp 10658 10671
= 169 8933
imp 10673 89
all 10674
imp 10675 89
+ 8938 17
= 2699 10677
imp 10678 89
all 10679
imp 10680 89
imp 10681 89
imp 10676 10682
imp 10683 89
= 7 8933
imp 10685 89
all 10686
imp 10687 89
+ 8938 5
= 2699 10689
imp 10690 89
all 10691
imp 10692 89
imp 10693 89
imp 10688 10694
imp 10695 89
imp 10696 104
imp 10684 10697
all 10698
* 373 2699
s 10700
= 169 10701
imp 10702 89
all 10703
imp 10704 89
* 1 10701
+ 10706 17
= 3080 10707
imp 10708 89
all 10709
imp 10710 89
imp 10711 89
imp 10705 10712
imp 10713 89
= 7 10701
imp 10715 89
all 10716
imp 10717 89
+ 10706 5
= 3080 10719
imp 10720 89
all 10721
imp 10722 89
imp 10723 89
imp 10718 10724
imp 10725 89
imp 10726 104
imp 10714 10727
all 10728
all 10729
= 3360 685
imp 10731 89
all 10732
imp 10733 89
imp 10734 89
imp 683 10735
imp 10736 89
= 3360 835
imp 10738 89
all 10739
imp 10740 89
imp 10741 89
imp 834 10742
imp 10743 89
imp 10744 104
imp 10737 10745
all 10746
all 10747
all 10748
spec 848 2586 4718
spec 10749 2345 10750
spec 10730 1111 10751
spec 10699 1 10752
spec 10672 375 10753
mp 10627 10754 4718
mp 8845 10755 4718
subst 4597 1 375 10756 8527
refl 10641
law 10758
subst 10646 375 1 10757 10759
subst 10645 298 5 8395 10760
subst 10643 59 10641 10761 4718
intro 10762
mp 10628 4718 4718
intro 10764
intro 10765
mp 10630 4718 10766
intro 10767
dne 10768
mp 10628 10763 10769
intro 10770
mp 10627 4718 4718
intro 10772
intro 10773
mp 10630 4718 10774
intro 10775
dne 10776
mp 10627 10771 10777
intro 10778
mp 10631 4718 4718
intro 10780
intro 10781
mp 10633 4718 10782
intro 10783
dne 10784
mp 10631 10779 10785
intro 10786
mp 10633 4718 8561
intro 10788
dne 10789
mp 8269 10787 10790
intro 10791
mp 10634 10792 4718
mp 10642 4718 10793
intro 10794
gen 10795
mp 10636 4718 10796
intro 10797
dne 10798
mp 10640 4718 10799
intro 10800
gen 10801
mp 10639 4718 10802
intro 10803
dne 10804
refl 298
law 10806
subst 10615 298 5991 10805 10807
refl 5992
law 10809
subst 10614 5991 298 10808 10810
subst 10083 4722 1035 10612 10811
subst 5990 5992 5987 10081 10812
mp 5988 4718 10813
intro 10814
gen 10815
mp 5790 5983 10816
intro 10817
dne 10818
mp 5739 4718 10819
intro 10820
gen 10821
mp 5511 5734 10822
intro 10823
dne 10824
mp 5460 4718 10825
intro 10826
gen 10827
mp 5262 5455 10828
intro 10829
dne 10830
mp 5196 4718 10831
intro 10832
gen 10833
mp 4967 5191 10834
intro 10835
dne 10836
mp 4830 4718 10837
intro 10838
gen 10839
mp 4793 4825 10840
intro 10841
dne 10842
mp 4776 4718 10843
intro 10844
gen 10845
mp 4741 4773 10846
intro 10847
dne 10848
mp 4724 4718 10849
intro 10850
gen 10851
mp 4678 4720 10852
intro 10853
dne 10854
intro 10855
intro 10856
intro 10857
intro 10858
intro 10859
intro 10860
intro 10861
gen 10862
gen 10863
gen 10864
gen 10865
gen 10866
gen 10867
gen 10868
gen 10869
gen 10870
gen 10871
gen 10872
gen 10873
intro 10874
imp 4518 1461
imp 4548 1544
imp 10877 89
imp 10878 89
imp 326 10879
imp 10880 89
imp 10881 89
imp 4575 10882
imp 10883 89
imp 10884 89
all 10885
imp 10886 89
imp 10887 89
all 10888
imp 10889 89
imp 10890 89
all 10891
imp 10892 89
imp 10893 89
all 10894
imp 10895 89
imp 465 10896
imp 10897 89
imp 10876 10898
imp 10899 89
= 374 51
imp 10901 89
all 10902
imp 10903 89
imp 10904 1461
= 4513 375
imp 1070 10879
imp 10907 89
imp 10908 89
imp 10906 10909
imp 10910 89
imp 10911 89
all 10912
imp 10913 89
imp 10914 89
all 10915
imp 10916 89
imp 10917 89
all 10918
imp 10919 89
imp 10920 89
all 10921
imp 10922 89
imp 716 10923
imp 10924 89
imp 10905 10925
imp 10926 89
imp 10904 191
imp 1070 4551
imp 10929 89
imp 10930 89
imp 10906 10931
imp 10932 89
imp 10933 89
all 10934
imp 10935 89
imp 10936 89
all 10937
imp 10938 89
imp 10939 89
all 10940
imp 10941 89
imp 10942 89
all 10943
imp 10944 89
imp 716 10945
imp 10946 89
imp 10928 10947
imp 10948 89
imp 10949 104
imp 10927 10950
= 336 51
imp 10952 89
all 10953
imp 10954 89
imp 10955 1461
= 4513 337
imp 1796 10879
imp 10958 89
imp 10959 89
imp 10957 10960
imp 10961 89
imp 10962 89
all 10963
imp 10964 89
imp 10965 89
all 10966
imp 10967 89
imp 10968 89
all 10969
imp 10970 89
imp 10971 89
all 10972
imp 10973 89
imp 583 10974
imp 10975 89
imp 10956 10976
imp 10977 89
imp 10955 191
imp 1796 4551
imp 10980 89
imp 10981 89
imp 10957 10982
imp 10983 89
imp 10984 89
all 10985
imp 10986 89
imp 10987 89
all 10988
imp 10989 89
imp 10990 89
all 10991
imp 10992 89
imp 10993 89
all 10994
imp 10995 89
imp 583 10996
imp 10997 89
imp 10979 10998
imp 10999 89
imp 11000 104
imp 10978 11001
all 11002
= 297 112
imp 11004 89
all 11005
imp 11006 89
imp 11007 1461
= 113 234
imp 11009 89
all 11010
imp 11011 89
= 1771 298
imp 1503 1823
imp 11014 89
imp 11015 89
imp 11013 11016
imp 11017 89
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
all 11022
imp 11023 89
imp 11024 89
all 11025
imp 11026 89
imp 11027 89
all 11028
imp 11029 89
imp 11012 11030
imp 11031 89
imp 11008 11032
imp 11033 89
imp 11007 191
imp 1503 1848
imp 11036 89
imp 11037 89
imp 11013 11038
imp 11039 89
imp 11040 89
all 11041
imp 11042 89
imp 11043 89
all 11044
imp 11045 89
imp 11046 89
all 11047
imp 11048 89
imp 11049 89
all 11050
imp 11051 89
imp 11012 11052
imp 11053 89
imp 11035 11054
imp 11055 89
imp 11056 104
imp 11034 11057
all 11058
all 11059
spec 1874 5 4718
spec 11060 51 11061
spec 11003 1 11062
spec 10951 5 11063
mp 4596 11064 4718
spec 4572 5 4718
mp 10900 11065 11066
intro 11067
gen 11068
gen 11069
mp 4600 10875 11070
intro 11071
s 6
+ 11073 1
= 11074 51
imp 11075 89
all 11076
imp 11077 89
= 193 0
imp 11078 11079
= 4513 335
= 169 1043
imp 11082 89
all 11083
imp 11084 89
imp 11085 292
all 11086
all 11087
s 338
* 11089 5
s 11090
= 297 11091
imp 11092 89
all 11093
imp 11094 89
* 1 11091
+ 11096 234
= 17 11097
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
imp 11095 11102
imp 11103 89
imp 11104 89
imp 11088 11105
imp 11106 89
imp 11107 89
imp 252 11108
imp 11109 89
imp 11110 89
all 11111
imp 11112 89
imp 11113 89
all 11114
imp 11115 89
* 59 335
= 11117 17
imp 11118 89
imp 403 11119
imp 11120 89
imp 11121 89
imp 4548 11122
imp 11123 89
imp 11124 89
imp 11116 11125
imp 11126 89
imp 11127 89
imp 11081 11128
imp 11129 89
imp 11130 89
all 11131
imp 11132 89
imp 11133 89
all 11134
imp 11135 89
imp 11136 89
all 11137
imp 11138 89
imp 11139 89
all 11140
imp 11141 89
imp 460 11142
imp 11143 89
imp 11080 11144
imp 11145 89
imp 4572 11146
all 11147
= 456 51
imp 11149 89
all 11150
imp 11151 89
imp 11152 231
= 456 0
imp 11154 89
all 11155
imp 11156 89
= 4513 0
= 297 239
imp 11159 89
all 11160
imp 11161 89
+ 244 234
= 17 11163
imp 11164 89
all 11165
imp 11166 89
imp 11167 89
imp 11162 11168
imp 11169 89
imp 11170 89
imp 443 11171
imp 11172 89
imp 11173 89
imp 252 11174
imp 11175 89
imp 11176 89
all 11177
imp 11178 89
imp 11179 89
all 11180
imp 11181 89
imp 4548 409
imp 11183 89
imp 11184 89
imp 11182 11185
imp 11186 89
imp 11187 89
imp 11158 11188
imp 11189 89
imp 11190 89
all 11191
imp 11192 89
imp 11193 89
all 11194
imp 11195 89
imp 11196 89
all 11197
imp 11198 89
imp 11199 89
all 11200
imp 11201 89
imp 11157 11202
imp 11203 89
imp 11153 11204
imp 11205 89
ind 4572
imp 469 231
imp 216 89
all 11209
imp 11210 89
= 233 0
imp 11182 412
imp 11213 89
imp 11214 89
imp 11212 11215
imp 11216 89
imp 11217 89
all 11218
imp 11219 89
imp 11220 89
all 11221
imp 11222 89
imp 11223 89
all 11224
imp 11225 89
imp 11226 89
all 11227
imp 11228 89
imp 11211 11229
imp 11230 89
imp 11208 11231
imp 11232 89
imp 469 11233
spec 435 0 4718
spec 11234 51 11235
spec 92 51 4718
mp 11152 11236 11237
mp 11206 11207 11238
+ 276 1
= 11240 51
imp 11241 89
all 11242
imp 11243 89
imp 11244 191
= 456 168
imp 11246 89
all 11247
imp 11248 89
= 4513 296
= 169 1511
imp 11251 89
all 11252
imp 11253 89
imp 11254 292
all 11255
all 11256
s 299
* 11258 5
s 11259
= 297 11260
imp 11261 89
all 11262
imp 11263 89
* 1 11260
+ 11265 234
= 17 11266
imp 11267 89
all 11268
imp 11269 89
imp 11270 89
imp 11264 11271
imp 11272 89
imp 11273 89
imp 11257 11274
imp 11275 89
imp 11276 89
imp 252 11277
imp 11278 89
imp 11279 89
all 11280
imp 11281 89
imp 11282 89
all 11283
imp 11284 89
imp 11285 4551
imp 11286 89
imp 11287 89
imp 11250 11288
imp 11289 89
imp 11290 89
all 11291
imp 11292 89
imp 11293 89
all 11294
imp 11295 89
imp 11296 89
all 11297
imp 11298 89
imp 11299 89
all 11300
imp 11301 89
imp 11249 11302
imp 11303 89
imp 11245 11304
imp 11305 89
= 1 6
= 6 1
+ 1 51
spec 15 1 4718
spec 14 51 11310
+ 5 51
= 1 11312
= 11312 1
+ 1 0
s 11315
+ 5 0
s 11317
= 11318 193
add0 1
law 11320
refl 11316
law 11322
subst 11319 11315 1 11321 11323
addS 1 0
law 11325
subst 11314 11316 193 11324 11326
refl 11309
law 11328
subst 11313 11309 193 11327 11329
subst 11308 11309 456 11311 11330
refl 193
law 11332
subst 11307 193 456 11331 11333
imp 440 1231
= 2 17
imp 11336 89
all 11337
imp 11338 89
= 1233 234
imp 326 1291
imp 11341 89
imp 11342 89
imp 11340 11343
imp 11344 89
imp 11345 89
all 11346
imp 11347 89
imp 11348 89
all 11349
imp 11350 89
imp 11351 89
all 11352
imp 11353 89
imp 11354 89
all 11355
imp 11356 89
imp 11339 11357
imp 11358 89
imp 11335 11359
imp 11360 89
imp 11244 11154
+ 51 127
* 59 11363
= 11364 17
imp 11365 89
imp 403 11366
imp 11367 89
imp 11368 89
imp 4548 11369
imp 11370 89
imp 11371 89
imp 11285 11372
imp 11373 89
imp 11374 89
imp 11250 11375
imp 11376 89
imp 11377 89
all 11378
imp 11379 89
imp 11380 89
all 11381
imp 11382 89
imp 11383 89
all 11384
imp 11385 89
imp 11386 89
all 11387
imp 11388 89
imp 11249 11389
imp 11390 89
imp 11362 11391
imp 11392 89
imp 4596 11393
imp 11361 11394
= 374 0
imp 11396 89
all 11397
imp 11398 89
imp 11399 1461
= 2 112
imp 11401 89
all 11402
imp 11403 89
= 1233 375
imp 1282 1544
imp 11406 89
imp 11407 89
imp 1070 11408
imp 11409 89
imp 11410 89
imp 11405 11411
imp 11412 89
imp 11413 89
all 11414
imp 11415 89
imp 11416 89
all 11417
imp 11418 89
imp 11419 89
all 11420
imp 11421 89
imp 11422 89
all 11423
imp 11424 89
imp 11404 11425
imp 11426 89
imp 11400 11427
imp 11428 89
+ 2204 1
= 11430 51
imp 11431 89
all 11432
imp 11433 89
imp 11434 216
= 456 373
imp 11436 89
all 11437
imp 11438 89
= 4513 376
= 297 1923
imp 11441 89
all 11442
imp 11443 89
+ 1928 234
= 17 11445
imp 11446 89
all 11447
imp 11448 89
imp 11449 89
imp 11444 11450
imp 11451 89
imp 11452 89
imp 1920 11453
imp 11454 89
imp 11455 89
imp 252 11456
imp 11457 89
imp 11458 89
all 11459
imp 11460 89
imp 11461 89
all 11462
imp 11463 89
imp 4548 1692
imp 11465 89
imp 11466 89
imp 11464 11467
imp 11468 89
imp 11469 89
imp 11440 11470
imp 11471 89
imp 11472 89
all 11473
imp 11474 89
imp 11475 89
all 11476
imp 11477 89
imp 11478 89
all 11479
imp 11480 89
imp 11481 89
all 11482
imp 11483 89
imp 11439 11484
imp 11485 89
imp 11435 11486
imp 11487 89
imp 10949 11488
imp 11429 11489
all 11490
spec 2036 1 4718
spec 2035 0 11492
spec 11491 51 11493
spec 11395 1 11494
spec 1312 1 4718
mp 1312 11495 11496
mp 4572 11497 4718
subst 11306 456 193 11334 11498
intro 11499
gen 11500
mp 11148 11239 11501
mp 4573 11072 11502
intro 11503
+ 5 112
= 17 11505
= 374 1923
imp 11507 89
all 11508
imp 11509 89
+ 1928 112
= 17 11511
imp 11512 89
all 11513
imp 11514 89
imp 11515 89
imp 11510 11516
imp 11517 89
= 7 1511
imp 11519 89
all 11520
imp 11521 89
* 296 1111
s 11523
= 169 11524
imp 11525 89
all 11526
imp 11527 89
* 1 11524
+ 11529 17
= 2105 11530
imp 11531 89
all 11532
imp 11533 89
imp 11534 89
imp 11528 11535
imp 11536 89
= 3067 234
imp 11538 89
all 11539
imp 11540 89
imp 11541 191
= 2098 1148
imp 11543 89
all 11544
imp 11545 89
= 2103 2345
imp 3115 2167
imp 11548 89
imp 11549 89
imp 11547 11550
imp 11551 89
imp 11552 89
all 11553
imp 11554 89
imp 11555 89
all 11556
imp 11557 89
imp 11558 89
all 11559
imp 11560 89
imp 11561 89
all 11562
imp 11563 89
imp 11546 11564
imp 11565 89
imp 11542 11566
imp 11567 89
imp 11568 2190
imp 11569 89
imp 11570 89
imp 11537 11571
imp 11572 89
imp 11573 89
all 11574
imp 11575 89
imp 11576 89
all 11577
imp 11578 89
imp 11579 2220
imp 11580 89
imp 11581 89
imp 692 11582
imp 11583 89
imp 11584 89
all 11585
imp 11586 89
imp 11587 89
all 11588
imp 11589 89
imp 11522 11590
all 11591
imp 11592 89
imp 11518 11593
imp 11594 89
imp 11595 89
imp 2076 11596
imp 11597 89
imp 11598 89
all 11599
imp 11600 89
imp 11601 89
all 11602
imp 11603 89
imp 11604 89
all 11605
* 296 2105
s 11607
= 169 11608
imp 11609 89
all 11610
imp 11611 89
* 1 11608
+ 11613 17
= 2345 11614
imp 11615 89
all 11616
imp 11617 89
imp 11618 89
imp 11612 11619
imp 11620 89
= 8776 234
imp 11622 89
all 11623
imp 11624 89
imp 11625 191
= 2098 1111
imp 11627 89
all 11628
imp 11629 89
= 2103 2586
= 297 3370
imp 11632 89
all 11633
imp 11634 89
+ 3375 234
= 17 11636
imp 11637 89
all 11638
imp 11639 89
imp 11640 89
imp 11635 11641
imp 11642 89
imp 11643 89
imp 3367 11644
imp 11645 89
imp 11646 89
imp 252 11647
imp 11648 89
imp 11649 89
all 11650
imp 11651 89
imp 11652 89
all 11653
imp 11654 89
imp 11655 2167
imp 11656 89
imp 11657 89
imp 11631 11658
imp 11659 89
imp 11660 89
all 11661
imp 11662 89
imp 11663 89
all 11664
imp 11665 89
imp 11666 89
all 11667
imp 11668 89
imp 11669 89
all 11670
imp 11671 89
imp 11630 11672
imp 11673 89
imp 11626 11674
imp 11675 89
imp 11676 2190
imp 11677 89
imp 11678 89
imp 11621 11679
imp 11680 89
imp 11681 89
all 11682
imp 11683 89
imp 11684 89
all 11685
imp 11686 89
imp 11687 2220
imp 11688 89
imp 11689 89
imp 692 11690
imp 11691 89
imp 11692 89
all 11693
imp 11694 89
imp 11695 89
all 11696
imp 11697 89
imp 2559 11698
all 11699
imp 11700 89
imp 896 11701
imp 11702 89
imp 11703 89
imp 2076 11704
imp 11705 89
imp 11706 89
all 11707
imp 11708 89
imp 11709 89
all 11710
imp 11711 89
imp 11712 89
all 11713
imp 11714 89
* 296 2345
s 11716
= 169 11717
imp 11718 89
all 11719
imp 11720 89
* 1 11717
+ 11722 17
= 2586 11723
imp 11724 89
all 11725
imp 11726 89
imp 11727 89
imp 11721 11728
imp 11729 89
imp 11730 2645
imp 11731 89
imp 11732 89
all 11733
imp 11734 89
imp 11735 89
all 11736
imp 11737 89
imp 11738 2220
imp 11739 89
imp 11740 89
imp 692 11741
imp 11742 89
imp 11743 89
all 11744
imp 11745 89
imp 11746 89
all 11747
imp 11748 89
imp 2559 11749
all 11750
imp 11751 89
imp 896 11752
imp 11753 89
imp 11754 89
imp 2076 11755
imp 11756 89
imp 11757 89
all 11758
imp 11759 89
imp 11760 89
all 11761
imp 11762 89
imp 11763 89
all 11764
imp 11765 89
all 11766
= 2337 2567
imp 11768 89
all 11769
imp 11770 89
imp 11771 89
imp 2565 11772
imp 11773 89
imp 11774 2645
imp 11775 89
imp 11776 89
all 11777
imp 11778 89
imp 11779 89
all 11780
imp 11781 89
imp 11782 2220
imp 11783 89
imp 11784 89
imp 692 11785
imp 11786 89
imp 11787 89
all 11788
imp 11789 89
imp 11790 89
all 11791
imp 11792 89
imp 2559 11793
all 11794
imp 11795 89
imp 896 11796
imp 11797 89
imp 11798 89
imp 2076 11799
imp 11800 89
imp 11801 89
all 11802
imp 11803 89
imp 11804 89
all 11805
imp 11806 89
imp 11807 89
all 11808
imp 11809 89
all 11810
all 11811
spec 2684 337 4718
spec 11812 375 11813
spec 11767 234 11814
spec 11715 296 11815
= 112 6014
= 7 1156
imp 11818 89
all 11819
imp 11820 89
= 3311 234
imp 11822 89
all 11823
imp 11824 89
imp 11825 191
= 2098 2105
imp 11827 89
all 11828
imp 11829 89
= 2103 2337
imp 3359 2167
imp 11832 89
imp 11833 89
imp 11831 11834
imp 11835 89
imp 11836 89
all 11837
imp 11838 89
imp 11839 89
all 11840
imp 11841 89
imp 11842 89
all 11843
imp 11844 89
imp 11845 89
all 11846
imp 11847 89
imp 11830 11848
imp 11849 89
imp 11826 11850
imp 11851 89
imp 11852 2190
imp 11853 89
imp 11854 89
imp 11730 11855
imp 11856 89
imp 11857 89
all 11858
imp 11859 89
imp 11860 89
all 11861
imp 11862 89
imp 11863 2220
imp 11864 89
imp 11865 89
imp 692 11866
imp 11867 89
imp 11868 89
all 11869
imp 11870 89
imp 11871 89
all 11872
imp 11873 89
imp 11821 11874
all 11875
imp 11876 89
imp 2152 11877
imp 11878 89
imp 11879 89
imp 2076 11880
imp 11881 89
imp 11882 89
all 11883
imp 11884 89
imp 11885 89
all 11886
imp 11887 89
* 1476 1156
s 11889
= 169 11890
imp 11891 89
all 11892
imp 11893 89
* 1 11890
+ 11895 17
= 1119 11896
imp 11897 89
all 11898
imp 11899 89
imp 11900 89
imp 11894 11901
imp 11902 89
= 2326 1035
imp 11904 89
all 11905
imp 11906 89
imp 11907 191
= 3891 1035
imp 11909 89
all 11910
imp 11911 89
= 3896 1148
imp 2373 3924
imp 11914 89
imp 11915 89
imp 11913 11916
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
imp 11912 11930
imp 11931 89
imp 11908 11932
imp 11933 89
imp 11934 2190
imp 11935 89
imp 11936 89
imp 11903 11937
imp 11938 89
imp 11939 89
all 11940
imp 11941 89
imp 11942 89
all 11943
imp 11944 89
imp 11945 3703
imp 11946 89
imp 11947 89
imp 11888 11948
imp 11949 89
imp 11950 89
all 11951
imp 11952 89
imp 11953 89
all 11954
= 374 1589
imp 11956 89
all 11957
imp 11958 89
+ 1594 112
= 17 11960
imp 11961 89
all 11962
imp 11963 89
imp 11964 89
imp 11959 11965
imp 11966 89
= 7 1476
imp 11968 89
all 11969
imp 11970 89
imp 11971 11698
all 11972
imp 11973 89
imp 11967 11974
imp 11975 89
imp 11976 89
imp 2076 11977
imp 11978 89
imp 11979 89
all 11980
imp 11981 89
imp 11982 89
all 11983
imp 11984 89
= 7 1119
imp 11986 89
all 11987
imp 11988 89
* 296 2586
s 11990
= 169 11991
imp 11992 89
all 11993
imp 11994 89
* 1 11991
+ 11996 17
= 2337 11997
imp 11998 89
all 11999
imp 12000 89
imp 12001 89
imp 11995 12002
imp 12003 89
= 6318 234
imp 12005 89
all 12006
imp 12007 89
imp 12008 191
= 2098 2345
imp 12010 89
all 12011
imp 12012 89
= 2103 2735
imp 6364 2167
imp 12015 89
imp 12016 89
imp 12014 12017
imp 12018 89
imp 12019 89
all 12020
imp 12021 89
imp 12022 89
all 12023
imp 12024 89
imp 12025 89
all 12026
imp 12027 89
imp 12028 89
all 12029
imp 12030 89
imp 12013 12031
imp 12032 89
imp 12009 12033
imp 12034 89
imp 12035 2190
imp 12036 89
imp 12037 89
imp 12004 12038
imp 12039 89
imp 12040 89
all 12041
imp 12042 89
imp 12043 89
all 12044
imp 12045 89
imp 12046 2220
imp 12047 89
imp 12048 89
imp 692 12049
imp 12050 89
imp 12051 89
all 12052
imp 12053 89
imp 12054 89
all 12055
imp 12056 89
imp 11989 12057
all 12058
imp 12059 89
imp 1172 12060
imp 12061 89
imp 12062 89
imp 2076 12063
imp 12064 89
imp 12065 89
all 12066
imp 12067 89
imp 12068 89
all 12069
imp 12070 89
* 1157 1119
s 12072
= 169 12073
imp 12074 89
all 12075
imp 12076 89
* 1 12073
+ 12078 17
= 1148 12079
imp 12080 89
all 12081
imp 12082 89
imp 12083 89
imp 12077 12084
imp 12085 89
= 3180 1156
imp 12087 89
all 12088
imp 12089 89
imp 12090 191
= 2692 1156
imp 12092 89
all 12093
imp 12094 89
= 2697 1111
imp 3214 2773
imp 12097 89
imp 12098 89
imp 12096 12099
imp 12100 89
imp 12101 89
all 12102
imp 12103 89
imp 12104 89
all 12105
imp 12106 89
imp 12107 89
all 12108
imp 12109 89
imp 12110 89
all 12111
imp 12112 89
imp 12095 12113
imp 12114 89
imp 12091 12115
imp 12116 89
imp 12117 2190
imp 12118 89
imp 12119 89
imp 12086 12120
imp 12121 89
imp 12122 89
all 12123
imp 12124 89
imp 12125 89
all 12126
imp 12127 89
imp 12128 3703
imp 12129 89
imp 12130 89
imp 12071 12131
imp 12132 89
imp 12133 89
all 12134
imp 12135 89
imp 12136 89
all 12137
imp 12138 89
imp 11985 12139
imp 3066 11874
all 12141
imp 12142 89
imp 1356 12143
imp 12144 89
imp 12145 89
imp 2076 12146
imp 12147 89
imp 12148 89
all 12149
imp 12150 89
imp 12151 89
all 12152
imp 12153 89
* 296 2337
s 12155
= 169 12156
imp 12157 89
all 12158
imp 12159 89
* 1 12156
+ 12161 17
= 2735 12162
imp 12163 89
all 12164
imp 12165 89
imp 12166 89
imp 12160 12167
imp 12168 89
imp 12169 4932
imp 12170 89
imp 12171 89
all 12172
imp 12173 89
imp 12174 89
all 12175
imp 12176 89
imp 12177 2220
imp 12178 89
imp 12179 89
imp 692 12180
imp 12181 89
imp 12182 89
all 12183
imp 12184 89
imp 12185 89
all 12186
imp 12187 89
imp 3310 12188
all 12189
imp 12190 89
imp 3306 12191
imp 12192 89
imp 12193 89
imp 2076 12194
imp 12195 89
imp 12196 89
all 12197
imp 12198 89
imp 12199 89
all 12200
imp 12201 89
* 376 1148
s 12203
= 169 12204
imp 12205 89
all 12206
imp 12207 89
* 1 12204
+ 12209 17
= 1111 12210
imp 12211 89
all 12212
imp 12213 89
imp 12214 89
imp 12208 12215
imp 12216 89
= 2686 375
imp 12218 89
all 12219
imp 12220 89
imp 12221 191
= 1104 1119
imp 12223 89
all 12224
imp 12225 89
= 1109 2105
imp 2734 3836
imp 12228 89
imp 12229 89
imp 12227 12230
imp 12231 89
imp 12232 89
all 12233
imp 12234 89
imp 12235 89
all 12236
imp 12237 89
imp 12238 89
all 12239
imp 12240 89
imp 12241 89
all 12242
imp 12243 89
imp 12226 12244
imp 12245 89
imp 12222 12246
imp 12247 89
imp 12248 2190
imp 12249 89
imp 12250 89
imp 12217 12251
imp 12252 89
imp 12253 89
all 12254
imp 12255 89
imp 12256 89
all 12257
imp 12258 89
imp 12259 3703
imp 12260 89
imp 12261 89
imp 12202 12262
imp 12263 89
imp 12264 89
all 12265
imp 12266 89
imp 12267 89
all 12268
imp 12269 89
imp 12154 12270
all 12271
imp 12004 2645
imp 12273 89
imp 12274 89
all 12275
imp 12276 89
imp 12277 89
all 12278
imp 12279 89
imp 12280 2220
imp 12281 89
imp 12282 89
imp 692 12283
imp 12284 89
imp 12285 89
all 12286
imp 12287 89
imp 12288 89
all 12289
imp 12290 89
imp 3066 12291
all 12292
imp 12293 89
imp 1356 12294
imp 12295 89
imp 12296 89
imp 2076 12297
imp 12298 89
imp 12299 89
all 12300
imp 12301 89
imp 12302 89
all 12303
imp 12304 89
* 296 2735
s 12306
= 169 12307
imp 12308 89
all 12309
imp 12310 89
* 1 12307
+ 12312 17
= 2699 12313
imp 12314 89
all 12315
imp 12316 89
imp 12317 89
imp 12311 12318
imp 12319 89
imp 12320 3784
imp 12321 89
imp 12322 89
all 12323
imp 12324 89
imp 12325 89
all 12326
imp 12327 89
imp 12328 2220
imp 12329 89
imp 12330 89
imp 692 12331
imp 12332 89
imp 12333 89
all 12334
imp 12335 89
imp 12336 89
all 12337
imp 12338 89
imp 3310 12339
all 12340
imp 12341 89
imp 3306 12342
imp 12343 89
imp 12344 89
imp 2076 12345
imp 12346 89
imp 12347 89
all 12348
imp 12349 89
imp 12350 89
all 12351
imp 12352 89
* 376 1111
s 12354
= 169 12355
imp 12356 89
all 12357
imp 12358 89
* 1 12355
+ 12360 17
= 2105 12361
imp 12362 89
all 12363
imp 12364 89
imp 12365 89
imp 12359 12366
imp 12367 89
imp 12368 3860
imp 12369 89
imp 12370 89
all 12371
imp 12372 89
imp 12373 89
all 12374
imp 12375 89
imp 12376 3703
imp 12377 89
imp 12378 89
imp 12353 12379
imp 12380 89
imp 12381 89
all 12382
imp 12383 89
imp 12384 89
all 12385
imp 12386 89
imp 12305 12387
all 12388
all 12389
= 2735 2567
imp 12391 89
all 12392
imp 12393 89
imp 12394 89
imp 2565 12395
imp 12396 89
imp 12397 2645
imp 12398 89
imp 12399 89
all 12400
imp 12401 89
imp 12402 89
all 12403
imp 12404 89
imp 12405 2220
imp 12406 89
imp 12407 89
imp 692 12408
imp 12409 89
imp 12410 89
all 12411
imp 12412 89
imp 12413 89
all 12414
imp 12415 89
imp 3066 12416
all 12417
imp 12418 89
imp 1356 12419
imp 12420 89
imp 12421 89
imp 2076 12422
imp 12423 89
imp 12424 89
all 12425
imp 12426 89
imp 12427 89
all 12428
imp 12429 89
= 3080 3743
imp 12431 89
all 12432
imp 12433 89
imp 12434 89
imp 3741 12435
imp 12436 89
imp 12437 3784
imp 12438 89
imp 12439 89
all 12440
imp 12441 89
imp 12442 89
all 12443
imp 12444 89
imp 12445 2220
imp 12446 89
imp 12447 89
imp 692 12448
imp 12449 89
imp 12450 89
all 12451
imp 12452 89
imp 12453 89
all 12454
imp 12455 89
imp 3310 12456
all 12457
imp 12458 89
imp 3306 12459
imp 12460 89
imp 12461 89
imp 2076 12462
imp 12463 89
imp 12464 89
all 12465
imp 12466 89
imp 12467 89
all 12468
imp 12469 89
= 2345 3825
imp 12471 89
all 12472
imp 12473 89
imp 12474 89
imp 3823 12475
imp 12476 89
imp 12477 3860
imp 12478 89
imp 12479 89
all 12480
imp 12481 89
imp 12482 89
all 12483
imp 12484 89
imp 12485 3703
imp 12486 89
imp 12487 89
imp 12470 12488
imp 12489 89
imp 12490 89
all 12491
imp 12492 89
imp 12493 89
all 12494
imp 12495 89
imp 12430 12496
all 12497
all 12498
all 12499
spec 3884 298 4718
spec 12500 337 12501
spec 12390 375 12502
spec 12272 375 12503
spec 12140 1 12504
mp 11604 12505 4718
= 127 5996
= 234 5999
= 375 1
+ 234 337
= 13 12510
= 1097 1478
imp 12512 89
all 12513
imp 12514 89
+ 1483 337
= 17 12516
imp 12517 89
all 12518
imp 12519 89
imp 12520 89
imp 12515 12521
imp 12522 89
imp 12523 11877
imp 12524 89
imp 12525 89
imp 2076 12526
imp 12527 89
imp 12528 89
all 12529
imp 12530 89
imp 12531 89
all 12532
imp 12533 89
imp 2468 12060
imp 12535 89
imp 12536 89
imp 2076 12537
imp 12538 89
imp 12539 89
all 12540
imp 12541 89
imp 12542 89
all 12543
imp 12544 89
= 374 1159
imp 12546 89
all 12547
imp 12548 89
+ 1164 112
= 17 12550
imp 12551 89
all 12552
imp 12553 89
imp 12554 89
imp 12549 12555
imp 12556 89
imp 12557 12060
imp 12558 89
imp 12559 89
imp 2076 12560
imp 12561 89
imp 12562 89
all 12563
imp 12564 89
imp 12565 89
all 12566
imp 12567 89
imp 12568 2799
imp 12545 12569
imp 4846 12188
all 12571
imp 12572 89
imp 2836 12573
imp 12574 89
imp 12575 89
imp 2076 12576
imp 12577 89
imp 12578 89
all 12579
imp 12580 89
imp 12581 89
all 12582
imp 12583 89
imp 4842 12573
imp 12585 89
imp 12586 89
imp 2076 12587
imp 12588 89
imp 12589 89
all 12590
imp 12591 89
imp 12592 89
all 12593
imp 12594 89
imp 12595 104
imp 12584 12596
all 12597
imp 12320 5054
imp 12599 89
imp 12600 89
all 12601
imp 12602 89
imp 12603 89
all 12604
imp 12605 89
imp 12606 2220
imp 12607 89
imp 12608 89
imp 692 12609
imp 12610 89
imp 12611 89
all 12612
imp 12613 89
imp 12614 89
all 12615
imp 12616 89
imp 2310 12617
all 12618
imp 12619 89
imp 1425 12620
imp 12621 89
imp 12622 89
imp 2076 12623
imp 12624 89
imp 12625 89
all 12626
imp 12627 89
imp 12628 89
all 12629
imp 12630 89
imp 1390 12620
imp 12632 89
imp 12633 89
imp 2076 12634
imp 12635 89
imp 12636 89
all 12637
imp 12638 89
imp 12639 89
all 12640
imp 12641 89
imp 12642 104
imp 12631 12643
all 12644
all 12645
imp 5227 2397
imp 12647 89
imp 12648 89
all 12649
imp 12650 89
imp 12651 89
all 12652
imp 12653 89
imp 12654 2220
imp 12655 89
imp 12656 89
imp 692 12657
imp 12658 89
imp 12659 89
all 12660
imp 12661 89
imp 12662 89
all 12663
imp 12664 89
imp 2310 12665
all 12666
imp 12667 89
imp 1425 12668
imp 12669 89
imp 12670 89
imp 2076 12671
imp 12672 89
imp 12673 89
all 12674
imp 12675 89
imp 12676 89
all 12677
imp 12678 89
imp 1390 12668
imp 12680 89
imp 12681 89
imp 2076 12682
imp 12683 89
imp 12684 89
all 12685
imp 12686 89
imp 12687 89
all 12688
imp 12689 89
imp 12690 104
imp 12679 12691
all 12692
all 12693
all 12694
= 3360 2318
imp 12696 89
all 12697
imp 12698 89
imp 12699 89
imp 2316 12700
imp 12701 89
imp 12702 2397
imp 12703 89
imp 12704 89
all 12705
imp 12706 89
imp 12707 89
all 12708
imp 12709 89
imp 12710 2220
imp 12711 89
imp 12712 89
imp 692 12713
imp 12714 89
imp 12715 89
all 12716
imp 12717 89
imp 12718 89
all 12719
imp 12720 89
imp 2310 12721
all 12722
imp 12723 89
imp 1425 12724
imp 12725 89
imp 12726 89
imp 2076 12727
imp 12728 89
imp 12729 89
all 12730
imp 12731 89
imp 12732 89
all 12733
imp 12734 89
imp 1390 12724
imp 12736 89
imp 12737 89
imp 2076 12738
imp 12739 89
imp 12740 89
all 12741
imp 12742 89
imp 12743 89
all 12744
imp 12745 89
imp 12746 104
imp 12735 12747
all 12748
all 12749
all 12750
all 12751
spec 4269 253 4718
spec 12752 327 12753
spec 12695 298 12754
spec 12646 298 12755
spec 12598 5 12756
spec 12570 127 12757
mp 11888 12758 4718
mp 12534 12759 4718
subst 8303 5 127 12760 8394
= 2098 12510
* 1043 253
s 12763
= 1097 12764
imp 12765 89
all 12766
imp 12767 89
* 1 12764
+ 12769 337
= 1035 12770
imp 12771 89
all 12772
imp 12773 89
imp 12774 89
imp 12768 12775
imp 12776 89
* 1511 1035
s 12778
= 7 12779
imp 12780 89
all 12781
imp 12782 89
* 1 12779
+ 12784 5
= 1156 12785
imp 12786 89
all 12787
imp 12788 89
imp 12789 89
imp 12783 12790
imp 12791 89
imp 12117 2874
imp 12793 89
imp 12794 89
imp 12086 12795
imp 12796 89
imp 12797 89
all 12798
imp 12799 89
imp 12800 89
all 12801
imp 12802 89
imp 12803 104
imp 12792 12804
= 7 11890
imp 12806 89
all 12807
imp 12808 89
+ 11895 5
= 1119 12810
imp 12811 89
all 12812
imp 12813 89
imp 12814 89
imp 12809 12815
imp 12816 89
* 1120 1148
s 12818
= 169 12819
imp 12820 89
all 12821
imp 12822 89
* 1 12819
+ 12824 17
= 1111 12825
imp 12826 89
all 12827
imp 12828 89
imp 12829 89
imp 12823 12830
imp 12831 89
= 2686 1119
imp 12833 89
all 12834
imp 12835 89
imp 12836 191
= 3073 1119
imp 12838 89
all 12839
imp 12840 89
= 3078 2105
imp 2734 3142
imp 12843 89
imp 12844 89
imp 12842 12845
imp 12846 89
imp 12847 89
all 12848
imp 12849 89
imp 12850 89
all 12851
imp 12852 89
imp 12853 89
all 12854
imp 12855 89
imp 12856 89
all 12857
imp 12858 89
imp 12841 12859
imp 12860 89
imp 12837 12861
imp 12862 89
imp 12863 2874
imp 12864 89
imp 12865 89
imp 12832 12866
imp 12867 89
imp 12868 89
all 12869
imp 12870 89
imp 12871 89
all 12872
imp 12873 89
imp 12874 104
imp 12817 12875
all 12876
* 373 1119
s 12878
= 7 12879
imp 12880 89
all 12881
imp 12882 89
* 1 12879
+ 12884 5
= 1148 12885
imp 12886 89
all 12887
imp 12888 89
imp 12889 89
imp 12883 12890
imp 12891 89
imp 11537 4438
imp 12893 89
imp 12894 89
all 12895
imp 12896 89
imp 12897 89
all 12898
imp 12899 89
imp 12900 104
imp 12892 12901
all 12902
all 12903
= 1111 835
imp 12905 89
all 12906
imp 12907 89
imp 12908 89
imp 834 12909
imp 12910 89
= 2345 4397
imp 12912 89
all 12913
imp 12914 89
imp 12915 89
imp 4395 12916
imp 12917 89
imp 12918 4438
imp 12919 89
imp 12920 89
all 12921
imp 12922 89
imp 12923 89
all 12924
imp 12925 89
imp 12926 104
imp 12911 12927
all 12928
all 12929
all 12930
spec 4452 253 4718
spec 12931 327 12932
spec 12904 298 12933
spec 12877 1 12934
spec 12805 375 12935
mp 12777 12936 4718
mp 11945 12937 4718
subst 4597 1 375 12938 8527
refl 5999
law 12940
subst 12762 375 1 12939 12941
subst 12511 127 5 12761 12942
subst 4151 8 5999 12943 4718
= 7 1157
imp 12945 89
all 12946
imp 12947 89
imp 12948 11874
all 12949
imp 12950 89
imp 1673 12951
imp 12952 89
imp 12953 89
imp 2076 12954
imp 12955 89
imp 12956 89
all 12957
imp 12958 89
imp 12959 89
all 12960
imp 12961 89
+ 1476 375
s 12963
* 12964 5
s 12965
= 2092 12966
imp 12967 89
all 12968
imp 12969 89
* 1 12966
+ 12971 298
= 17 12972
imp 12973 89
all 12974
imp 12975 89
imp 12976 89
imp 12970 12977
imp 12978 89
+ 1157 337
= 7 12980
imp 12981 89
all 12982
imp 12983 89
imp 12984 11874
all 12985
imp 12986 89
imp 12979 12987
imp 12988 89
imp 12989 89
imp 2076 12990
imp 12991 89
imp 12992 89
all 12993
imp 12994 89
imp 12995 89
all 12996
imp 12997 89
s 12980
* 12999 5
s 13000
= 2955 13001
imp 13002 89
all 13003
imp 13004 89
* 1 13001
+ 13006 327
= 17 13007
imp 13008 89
all 13009
imp 13010 89
imp 13011 89
imp 13005 13012
imp 13013 89
+ 1120 298
= 7 13015
imp 13016 89
all 13017
imp 13018 89
imp 13019 12057
all 13020
imp 13021 89
imp 13014 13022
imp 13023 89
imp 13024 89
imp 2076 13025
imp 13026 89
imp 13027 89
all 13028
imp 13029 89
imp 13030 89
all 13031
imp 13032 89
s 1157
* 13034 5
s 13035
= 374 13036
imp 13037 89
all 13038
imp 13039 89
* 1 13036
+ 13041 112
= 17 13042
imp 13043 89
all 13044
imp 13045 89
imp 13046 89
imp 13040 13047
imp 13048 89
= 7 1120
imp 13050 89
all 13051
imp 13052 89
imp 13053 12057
all 13054
imp 13055 89
imp 13049 13056
imp 13057 89
imp 13058 89
imp 2076 13059
imp 13060 89
imp 13061 89
all 13062
imp 13063 89
imp 13064 89
all 13065
imp 13066 89
imp 13067 12509
imp 13033 13068
s 13015
* 13070 5
s 13071
= 336 13072
imp 13073 89
all 13074
imp 13075 89
* 1 13072
+ 13077 127
= 17 13078
imp 13079 89
all 13080
imp 13081 89
imp 13082 89
imp 13076 13083
imp 13084 89
+ 2113 327
= 7 13086
imp 13087 89
all 13088
imp 13089 89
imp 13090 12188
all 13091
imp 13092 89
imp 13085 13093
imp 13094 89
imp 13095 89
imp 2076 13096
imp 13097 89
imp 13098 89
all 13099
imp 13100 89
imp 13101 89
all 13102
imp 13103 89
s 1120
* 13105 5
s 13106
= 374 13107
imp 13108 89
all 13109
imp 13110 89
* 1 13107
+ 13112 112
= 17 13113
imp 13114 89
all 13115
imp 13116 89
imp 13117 89
imp 13111 13118
imp 13119 89
= 7 2113
imp 13121 89
all 13122
imp 13123 89
imp 13124 12188
all 13125
imp 13126 89
imp 13120 13127
imp 13128 89
imp 13129 89
imp 2076 13130
imp 13131 89
imp 13132 89
all 13133
imp 13134 89
imp 13135 89
all 13136
imp 13137 89
imp 13138 104
imp 13104 13139
all 13140
+ 2113 234
s 13142
* 13143 5
s 13144
= 336 13145
imp 13146 89
all 13147
imp 13148 89
* 1 13145
+ 13150 127
= 17 13151
imp 13152 89
all 13153
imp 13154 89
imp 13155 89
imp 13149 13156
imp 13157 89
+ 2973 375
= 7 13159
imp 13160 89
all 13161
imp 13162 89
imp 13163 12617
all 13164
imp 13165 89
imp 13158 13166
imp 13167 89
imp 13168 89
imp 2076 13169
imp 13170 89
imp 13171 89
all 13172
imp 13173 89
imp 13174 89
all 13175
imp 13176 89
s 2113
* 13178 5
s 13179
= 374 13180
imp 13181 89
all 13182
imp 13183 89
* 1 13180
+ 13185 112
= 17 13186
imp 13187 89
all 13188
imp 13189 89
imp 13190 89
imp 13184 13191
imp 13192 89
= 7 2973
imp 13194 89
all 13195
imp 13196 89
imp 13197 12617
all 13198
imp 13199 89
imp 13193 13200
imp 13201 89
imp 13202 89
imp 2076 13203
imp 13204 89
imp 13205 89
all 13206
imp 13207 89
imp 13208 89
all 13209
imp 13210 89
imp 13211 104
imp 13177 13212
all 13213
all 13214
imp 4299 12665
all 13216
imp 13217 89
imp 4294 13218
imp 13219 89
imp 13220 89
imp 2076 13221
imp 13222 89
imp 13223 89
all 13224
imp 13225 89
imp 13226 89
all 13227
imp 13228 89
imp 4333 12665
all 13230
imp 13231 89
imp 4329 13232
imp 13233 89
imp 13234 89
imp 2076 13235
imp 13236 89
imp 13237 89
all 13238
imp 13239 89
imp 13240 89
all 13241
imp 13242 89
imp 13243 104
imp 13229 13244
all 13245
all 13246
all 13247
imp 4299 12721
all 13249
imp 13250 89
imp 4294 13251
imp 13252 89
imp 13253 89
imp 2076 13254
imp 13255 89
imp 13256 89
all 13257
imp 13258 89
imp 13259 89
all 13260
imp 13261 89
imp 4333 12721
all 13263
imp 13264 89
imp 4329 13265
imp 13266 89
imp 13267 89
imp 2076 13268
imp 13269 89
imp 13270 89
all 13271
imp 13272 89
imp 13273 89
all 13274
imp 13275 89
imp 13276 104
imp 13262 13277
all 13278
all 13279
all 13280
all 13281
spec 4354 253 4718
spec 13282 327 13283
spec 13248 298 13284
spec 13215 112 13285
spec 13141 234 13286
spec 13069 17 13287
* 373 5
s 13289
= 2955 13290
imp 13291 89
all 13292
imp 13293 89
* 1 13290
+ 13295 327
= 17 13296
imp 13297 89
all 13298
imp 13299 89
imp 13300 89
imp 13294 13301
imp 13302 89
= 7 127
imp 13304 89
all 13305
imp 13306 89
imp 13307 12057
all 13308
imp 13309 89
imp 13303 13310
imp 13311 89
imp 13312 89
imp 2076 13313
imp 13314 89
imp 13315 89
all 13316
imp 13317 89
imp 13318 89
all 13319
imp 13320 89
+ 299 112
+ 1043 127
= 1 13323
refl 13322
law 13325
subst 13324 13322 337 4718 13326
subst 13321 337 13322 13327 4718
mp 12998 13288 13328
mp 12962 13329 4718
subst 12509 17 5999 12944 13330
intro 13331
mp 3702 4718 4718
intro 13333
intro 13334
mp 11946 4718 13335
intro 13336
dne 13337
mp 3702 13332 13338
intro 13339
mp 11945 4718 4718
intro 13341
intro 13342
mp 11946 4718 13343
intro 13344
dne 13345
mp 11945 13340 13346
intro 13347
mp 11947 4718 4718
intro 13349
intro 13350
mp 11949 4718 13351
intro 13352
dne 13353
mp 11947 13348 13354
intro 13355
mp 11888 4718 4718
intro 13357
intro 13358
mp 11949 4718 13359
intro 13360
dne 13361
mp 11888 13356 13362
intro 13363
mp 11950 13364 4718
mp 12508 4718 13365
intro 13366
gen 13367
mp 11952 4718 13368
intro 13369
dne 13370
mp 12507 4718 13371
intro 13372
gen 13373
mp 11955 12506 13374
intro 13375
dne 13376
mp 11817 4718 13377
intro 13378
gen 13379
mp 11606 11816 13380
intro 13381
dne 13382
mp 11506 4718 13383
intro 13384
gen 13385
mp 1459 4718 13386
intro 13387
dne 13388
intro 13389
intro 13390
intro 13391
intro 13392
gen 13393
gen 13394
gen 13395
gen 13396
gen 13397
gen 13398
gen 13399
mp 4507 11504 13400
intro 13401
= 112 17
= 127 1
= 64 112
* 376 337
s 13406
= 374 13407
imp 13408 89
all 13409
imp 13410 89
* 1 13407
+ 13412 112
= 298 13413
imp 13414 89
all 13415
imp 13416 89
imp 13417 89
imp 13411 13418
imp 13419 89
= 7 13407
imp 13421 89
all 13422
imp 13423 89
+ 13412 5
= 298 13425
imp 13426 89
all 13427
imp 13428 89
imp 13429 89
imp 13424 13430
imp 13431 89
imp 13432 2799
imp 13420 13433
* 338 298
s 13435
= 169 13436
imp 13437 89
all 13438
imp 13439 89
* 1 13436
+ 13441 17
= 327 13442
imp 13443 89
all 13444
imp 13445 89
imp 13446 89
imp 13440 13447
imp 13448 89
= 7 13436
imp 13450 89
all 13451
imp 13452 89
+ 13441 5
= 327 13454
imp 13455 89
all 13456
imp 13457 89
imp 13458 89
imp 13453 13459
imp 13460 89
imp 13461 104
imp 13449 13462
all 13463
* 373 327
s 13465
= 169 13466
imp 13467 89
all 13468
imp 13469 89
* 1 13466
+ 13471 17
= 253 13472
imp 13473 89
all 13474
imp 13475 89
imp 13476 89
imp 13470 13477
imp 13478 89
= 7 13466
imp 13480 89
all 13481
imp 13482 89
+ 13471 5
= 253 13484
imp 13485 89
all 13486
imp 13487 89
imp 13488 89
imp 13483 13489
imp 13490 89
imp 13491 104
imp 13479 13492
all 13493
all 13494
= 1035 685
imp 13496 89
all 13497
imp 13498 89
imp 13499 89
imp 683 13500
imp 13501 89
= 1035 835
imp 13503 89
all 13504
imp 13505 89
imp 13506 89
imp 834 13507
imp 13508 89
imp 13509 104
imp 13502 13510
all 13511
all 13512
all 13513
spec 848 375 4718
spec 13514 234 13515
spec 13495 127 13516
spec 13464 5 13517
spec 13434 17 13518
mp 4404 13519 4718
mp 4465 13520 4718
subst 8303 5 17 13521 8394
= 478 112
= 2446 375
imp 13524 89
all 13525
imp 13526 89
imp 13527 191
= 1104 375
imp 13529 89
all 13530
imp 13531 89
= 1109 327
imp 2480 3836
imp 13534 89
imp 13535 89
imp 13533 13536
imp 13537 89
imp 13538 89
all 13539
imp 13540 89
imp 13541 89
all 13542
imp 13543 89
imp 13544 89
all 13545
imp 13546 89
imp 13547 89
all 13548
imp 13549 89
imp 13532 13550
imp 13551 89
imp 13528 13552
imp 13553 89
imp 13554 1342
spec 4388 127 4718
spec 13555 1 13556
mp 4435 13557 4718
subst 4597 1 51 13558 8527
spec 53 17 4718
subst 13523 51 1 13559 13560
subst 13405 17 5 13522 13561
subst 13404 59 17 13562 4718
intro 13563
mp 2873 4718 4718
intro 13565
intro 13566
mp 4436 4718 13567
intro 13568
dne 13569
mp 2873 13564 13570
intro 13571
mp 4435 4718 4718
intro 13573
intro 13574
mp 4436 4718 13575
intro 13576
dne 13577
mp 4435 13572 13578
intro 13579
mp 4437 4718 4718
intro 13581
intro 13582
mp 4439 4718 13583
intro 13584
dne 13585
mp 4437 13580 13586
intro 13587
mp 4404 4718 4718
intro 13589
intro 13590
mp 4439 4718 13591
intro 13592
dne 13593
mp 4404 13588 13594
intro 13595
mp 4440 13596 4718
mp 13403 4718 13597
intro 13598
gen 13599
mp 4442 4718 13600
intro 13601
dne 13602
mp 37 4718 13603
intro 13604
gen 13605
mp 4445 4718 13606
intro 13607
dne 13608
intro 13609
intro 13610
gen 13611
gen 13612
gen 13613
gen 13614
gen 13615
mp 4453 13402 13616
intro 13617
imp 4359 1231
imp 1094 1288
imp 13620 89
imp 13621 89
imp 326 13622
imp 13623 89
imp 13624 89
imp 4365 13625
imp 13626 89
imp 13627 89
all 13628
imp 13629 89
imp 13630 89
all 13631
imp 13632 89
imp 13633 89
all 13634
imp 13635 89
imp 13636 89
all 13637
imp 13638 89
imp 4364 13639
imp 13640 89
imp 13619 13641
imp 13642 89
= 374 112
imp 13644 89
all 13645
imp 13646 89
imp 13647 1461
= 113 112
imp 13649 89
all 13650
imp 13651 89
= 1771 375
imp 1070 1823
imp 13654 89
imp 13655 89
imp 13653 13656
imp 13657 89
imp 13658 89
all 13659
imp 13660 89
imp 13661 89
all 13662
imp 13663 89
imp 13664 89
all 13665
imp 13666 89
imp 13667 89
all 13668
imp 13669 89
imp 13652 13670
imp 13671 89
imp 13648 13672
imp 13673 89
imp 13647 191
imp 1070 1848
imp 13676 89
imp 13677 89
imp 13653 13678
imp 13679 89
imp 13680 89
all 13681
imp 13682 89
imp 13683 89
all 13684
imp 13685 89
imp 13686 89
all 13687
imp 13688 89
imp 13689 89
all 13690
imp 13691 89
imp 13652 13692
imp 13693 89
imp 13675 13694
imp 13695 89
imp 13696 104
imp 13674 13697
= 336 127
imp 13699 89
all 13700
imp 13701 89
imp 13702 1461
= 128 127
imp 13704 89
all 13705
imp 13706 89
= 1467 337
imp 1796 1547
imp 13709 89
imp 13710 89
imp 13708 13711
imp 13712 89
imp 13713 89
all 13714
imp 13715 89
imp 13716 89
all 13717
imp 13718 89
imp 13719 89
all 13720
imp 13721 89
imp 13722 89
all 13723
imp 13724 89
imp 13707 13725
imp 13726 89
imp 13703 13727
imp 13728 89
imp 13702 191
imp 1796 2267
imp 13731 89
imp 13732 89
imp 13708 13733
imp 13734 89
imp 13735 89
all 13736
imp 13737 89
imp 13738 89
all 13739
imp 13740 89
imp 13741 89
all 13742
imp 13743 89
imp 13744 89
all 13745
imp 13746 89
imp 13707 13747
imp 13748 89
imp 13730 13749
imp 13750 89
imp 13751 104
imp 13729 13752
all 13753
spec 11060 5 11061
spec 13754 1 13755
spec 13698 51 13756
mp 4386 13757 4718
spec 1901 5 4718
mp 13643 13758 13759
intro 13760
gen 13761
gen 13762
mp 4389 13618 13763
intro 13764
+ 376 296
s 13766
* 13767 5
s 13768
= 336 13769
imp 13770 89
all 13771
imp 13772 89
* 1 13769
+ 13774 127
= 17 13775
imp 13776 89
all 13777
imp 13778 89
imp 13779 89
imp 13773 13780
imp 13781 89
+ 338 376
= 7 13783
imp 13784 89
all 13785
imp 13786 89
imp 13787 2416
all 13788
imp 13789 89
imp 13782 13790
imp 13791 89
imp 13792 89
imp 2076 13793
imp 13794 89
imp 13795 89
all 13796
imp 13797 89
imp 13798 89
all 13799
imp 13800 89
imp 13801 4348
all 13802
all 13803
imp 4351 13804
all 13805
+ 296 0
s 13807
* 13808 5
s 13809
= 336 13810
imp 13811 89
all 13812
imp 13813 89
* 1 13810
+ 13815 127
= 17 13816
imp 13817 89
all 13818
imp 13819 89
imp 13820 89
imp 13814 13821
imp 13822 89
+ 376 0
= 7 13824
imp 13825 89
all 13826
imp 13827 89
imp 13828 2664
all 13829
imp 13830 89
imp 13823 13831
imp 13832 89
imp 13833 89
imp 2076 13834
imp 13835 89
imp 13836 89
all 13837
imp 13838 89
imp 13839 89
all 13840
imp 13841 89
= 374 2516
imp 13843 89
all 13844
imp 13845 89
+ 2521 112
= 17 13847
imp 13848 89
all 13849
imp 13850 89
imp 13851 89
imp 13846 13852
imp 13853 89
imp 2533 2664
all 13855
imp 13856 89
imp 13854 13857
imp 13858 89
imp 13859 89
imp 2076 13860
imp 13861 89
imp 13862 89
all 13863
imp 13864 89
imp 13865 89
all 13866
imp 13867 89
imp 13868 104
imp 13842 13869
all 13870
all 13871
ind 4351
= 336 2516
imp 13874 89
all 13875
imp 13876 89
+ 2521 127
= 17 13878
imp 13879 89
all 13880
imp 13881 89
imp 13882 89
imp 13877 13883
imp 13884 89
imp 13885 13857
imp 13886 89
imp 13887 89
imp 2076 13888
imp 13889 89
imp 13890 89
all 13891
imp 13892 89
imp 13893 89
all 13894
imp 13895 89
= 297 4316
imp 13897 89
all 13898
imp 13899 89
+ 4321 234
= 17 13901
imp 13902 89
all 13903
imp 13904 89
imp 13905 89
imp 13900 13906
imp 13907 89
imp 13908 4336
imp 13909 89
imp 13910 89
imp 2076 13911
imp 13912 89
imp 13913 89
all 13914
imp 13915 89
imp 13916 89
all 13917
imp 13918 89
imp 4347 2799
imp 13919 13920
= 336 11091
imp 13922 89
all 13923
imp 13924 89
+ 11096 127
= 17 13926
imp 13927 89
all 13928
imp 13929 89
imp 13930 89
imp 13925 13931
imp 13932 89
= 7 299
imp 13934 89
all 13935
imp 13936 89
imp 13937 3803
all 13938
imp 13939 89
imp 13933 13940
imp 13941 89
imp 13942 89
imp 2076 13943
imp 13944 89
imp 13945 89
all 13946
imp 13947 89
imp 13948 89
all 13949
imp 13950 89
= 374 11091
imp 13952 89
all 13953
imp 13954 89
+ 11096 112
= 17 13956
imp 13957 89
all 13958
imp 13959 89
imp 13960 89
imp 13955 13961
imp 13962 89
imp 13963 13940
imp 13964 89
imp 13965 89
imp 2076 13966
imp 13967 89
imp 13968 89
all 13969
imp 13970 89
imp 13971 89
all 13972
imp 13973 89
imp 13974 104
imp 13951 13975
all 13976
= 2686 234
imp 13978 89
all 13979
imp 13980 89
imp 13981 191
= 2098 1119
imp 13983 89
all 13984
imp 13985 89
= 2103 2105
imp 2734 2167
imp 13988 89
imp 13989 89
imp 13987 13990
imp 13991 89
imp 13992 89
all 13993
imp 13994 89
imp 13995 89
all 13996
imp 13997 89
imp 13998 89
all 13999
imp 14000 89
imp 14001 89
all 14002
imp 14003 89
imp 13986 14004
imp 14005 89
imp 13982 14006
imp 14007 89
imp 14008 2190
imp 14009 89
imp 14010 89
imp 4068 14011
imp 14012 89
imp 14013 89
all 14014
imp 14015 89
imp 14016 89
all 14017
imp 14018 89
imp 14019 2220
imp 14020 89
imp 14021 89
imp 692 14022
imp 14023 89
imp 14024 89
all 14025
imp 14026 89
imp 14027 89
all 14028
imp 14029 89
imp 2310 14030
all 14031
imp 14032 89
imp 1425 14033
imp 14034 89
imp 14035 89
imp 2076 14036
imp 14037 89
imp 14038 89
all 14039
imp 14040 89
imp 14041 89
all 14042
imp 14043 89
imp 1390 14033
imp 14045 89
imp 14046 89
imp 2076 14047
imp 14048 89
imp 14049 89
all 14050
imp 14051 89
imp 14052 89
all 14053
imp 14054 89
imp 14055 104
imp 14044 14056
all 14057
all 14058
imp 11537 2397
imp 14060 89
imp 14061 89
all 14062
imp 14063 89
imp 14064 89
all 14065
imp 14066 89
imp 14067 2220
imp 14068 89
imp 14069 89
imp 692 14070
imp 14071 89
imp 14072 89
all 14073
imp 14074 89
imp 14075 89
all 14076
imp 14077 89
imp 2310 14078
all 14079
imp 14080 89
imp 1425 14081
imp 14082 89
imp 14083 89
imp 2076 14084
imp 14085 89
imp 14086 89
all 14087
imp 14088 89
imp 14089 89
all 14090
imp 14091 89
imp 1390 14081
imp 14093 89
imp 14094 89
imp 2076 14095
imp 14096 89
imp 14097 89
all 14098
imp 14099 89
imp 14100 89
all 14101
imp 14102 89
imp 14103 104
imp 14092 14104
all 14105
all 14106
all 14107
= 2345 2318
imp 14109 89
all 14110
imp 14111 89
imp 14112 89
imp 2316 14113
imp 14114 89
imp 14115 2397
imp 14116 89
imp 14117 89
all 14118
imp 14119 89
imp 14120 89
all 14121
imp 14122 89
imp 14123 2220
imp 14124 89
imp 14125 89
imp 692 14126
imp 14127 89
imp 14128 89
all 14129
imp 14130 89
imp 14131 89
all 14132
imp 14133 89
imp 2310 14134
all 14135
imp 14136 89
imp 1425 14137
imp 14138 89
imp 14139 89
imp 2076 14140
imp 14141 89
imp 14142 89
all 14143
imp 14144 89
imp 14145 89
all 14146
imp 14147 89
imp 1390 14137
imp 14149 89
imp 14150 89
imp 2076 14151
imp 14152 89
imp 14153 89
all 14154
imp 14155 89
imp 14156 89
all 14157
imp 14158 89
imp 14159 104
imp 14148 14160
all 14161
all 14162
all 14163
all 14164
spec 4269 127 4718
spec 14165 112 14166
spec 14108 17 14167
spec 14059 168 14168
spec 13977 5 14169
spec 13921 1 14170
= 297 13290
imp 14172 89
all 14173
imp 14174 89
+ 13295 234
= 17 14176
imp 14177 89
all 14178
imp 14179 89
imp 14180 89
imp 14175 14181
imp 14182 89
imp 13307 2416
all 14184
imp 14185 89
imp 14183 14186
imp 14187 89
imp 14188 89
imp 2076 14189
imp 14190 89
imp 14191 89
all 14192
imp 14193 89
imp 14194 89
all 14195
imp 14196 89
+ 168 0
+ 373 0
= 14199 1
+ 51 17
= 1 373
= 373 1
+ 17 51
+ 1 112
= 113 14205
spec 15 17 4718
spec 14206 51 14207
+ 112 51
= 1 14209
= 14209 1
+ 17 0
s 14212
+ 112 0
s 14214
= 14215 193
add0 17
law 14217
refl 14213
law 14219
subst 14216 14212 17 14218 14220
addS 17 0
law 14222
subst 14211 14213 168 14221 14223
refl 14204
law 14225
subst 14210 14204 168 14224 14226
subst 14203 14204 14201 14208 14227
refl 168
law 14229
subst 14202 168 14201 14228 14230
+ 14201 0
add0 14201
law 14233
= 14199 11315
refl 14198
law 14236
subst 14235 168 14201 14228 14237
subst 14200 14232 14201 14234 14238
subst 14200 14201 168 14231 14239
subst 14197 14198 168 14240 4718
mp 13896 14171 14241
mp 13868 14242 4718
intro 14243
intro 14244
gen 14245
gen 14246
mp 13872 13873 14247
+ 299 337
s 14249
* 14250 5
s 14251
= 336 14252
imp 14253 89
all 14254
imp 14255 89
* 1 14252
+ 14257 127
= 17 14258
imp 14259 89
all 14260
imp 14261 89
imp 14262 89
imp 14256 14263
imp 14264 89
+ 1043 298
= 7 14266
imp 14267 89
all 14268
imp 14269 89
imp 14270 14030
all 14271
imp 14272 89
imp 14265 14273
imp 14274 89
imp 14275 89
imp 2076 14276
imp 14277 89
imp 14278 89
all 14279
imp 14280 89
imp 14281 89
all 14282
imp 14283 89
* 14250 327
s 14285
= 169 14286
imp 14287 89
all 14288
imp 14289 89
* 1 14286
+ 14291 17
= 253 14292
imp 14293 89
all 14294
imp 14295 89
imp 14296 89
imp 14290 14297
imp 14298 89
= 2092 14249
imp 14300 89
all 14301
imp 14302 89
imp 14303 191
+ 14249 1
= 14305 298
imp 14306 89
all 14307
imp 14308 89
+ 1476 253
+ 14310 112
= 14311 1035
+ 2594 1111
= 169 14313
imp 14314 89
all 14315
imp 14316 89
imp 14317 292
all 14318
all 14319
+ 2113 1119
s 14321
* 14322 5
s 14323
= 336 14324
imp 14325 89
all 14326
imp 14327 89
* 1 14324
+ 14329 127
= 17 14330
imp 14331 89
all 14332
imp 14333 89
imp 14334 89
imp 14328 14335
imp 14336 89
imp 14337 89
imp 14320 14338
imp 14339 89
imp 14340 89
imp 252 14341
imp 14342 89
imp 14343 89
all 14344
imp 14345 89
imp 14346 89
all 14347
imp 14348 89
imp 14349 1618
imp 14350 89
imp 14351 89
imp 2140 14352
imp 14353 89
imp 14354 89
imp 14312 14355
imp 14356 89
imp 14357 89
all 14358
imp 14359 89
imp 14360 89
all 14361
imp 14362 89
imp 14363 89
all 14364
imp 14365 89
imp 14366 89
all 14367
imp 14368 89
imp 14309 14369
imp 14370 89
imp 14304 14371
imp 14372 89
imp 14373 2190
imp 14374 89
imp 14375 89
imp 14299 14376
imp 14377 89
imp 14378 89
all 14379
imp 14380 89
imp 14381 89
all 14382
imp 14383 89
= 112 8
imp 14385 89
imp 14384 14386
imp 14387 89
imp 14388 89
imp 14284 14389
imp 14390 89
imp 14391 89
all 14392
imp 14393 89
imp 14394 89
all 14395
s 4279
* 14397 5
s 14398
= 336 14399
imp 14400 89
all 14401
imp 14402 89
* 1 14399
+ 14404 127
= 17 14405
imp 14406 89
all 14407
imp 14408 89
imp 14409 89
imp 14403 14410
imp 14411 89
s 4295
= 7 14413
imp 14414 89
all 14415
imp 14416 89
imp 14417 2416
all 14418
imp 14419 89
imp 14412 14420
imp 14421 89
imp 14422 89
imp 2076 14423
imp 14424 89
imp 14425 89
all 14426
imp 14427 89
imp 14428 89
all 14429
imp 14430 89
s 14413
* 14432 5
s 14433
= 374 14434
imp 14435 89
all 14436
imp 14437 89
* 1 14434
+ 14439 112
= 17 14440
imp 14441 89
all 14442
imp 14443 89
imp 14444 89
imp 14438 14445
imp 14446 89
= 7 14250
imp 14448 89
all 14449
imp 14450 89
imp 14451 3803
all 14452
imp 14453 89
imp 14447 14454
imp 14455 89
imp 14456 89
imp 2076 14457
imp 14458 89
imp 14459 89
all 14460
imp 14461 89
imp 14462 89
all 14463
imp 14464 89
s 14266
* 14466 5
s 14467
= 336 14468
imp 14469 89
all 14470
imp 14471 89
* 1 14468
+ 14473 127
= 17 14474
imp 14475 89
all 14476
imp 14477 89
imp 14478 89
imp 14472 14479
imp 14480 89
+ 1511 327
= 7 14482
imp 14483 89
all 14484
imp 14485 89
imp 14486 11590
all 14487
imp 14488 89
imp 14481 14489
imp 14490 89
imp 14491 89
imp 2076 14492
imp 14493 89
imp 14494 89
all 14495
imp 14496 89
imp 14497 89
all 14498
imp 14499 89
* 14466 253
s 14501
= 169 14502
imp 14503 89
all 14504
imp 14505 89
* 1 14502
+ 14507 17
= 1035 14508
imp 14509 89
all 14510
imp 14511 89
imp 14512 89
imp 14506 14513
imp 14514 89
= 2955 14266
imp 14516 89
all 14517
imp 14518 89
imp 14519 191
+ 14266 1
= 14521 327
imp 14522 89
all 14523
imp 14524 89
+ 1157 1035
+ 14526 112
= 14527 1156
+ 2346 2105
= 169 14529
imp 14530 89
all 14531
imp 14532 89
imp 14533 292
all 14534
all 14535
+ 2973 1148
s 14537
* 14538 5
s 14539
= 336 14540
imp 14541 89
all 14542
imp 14543 89
* 1 14540
+ 14545 127
= 17 14546
imp 14547 89
all 14548
imp 14549 89
imp 14550 89
imp 14544 14551
imp 14552 89
imp 14553 89
imp 14536 14554
imp 14555 89
imp 14556 89
imp 252 14557
imp 14558 89
imp 14559 89
all 14560
imp 14561 89
imp 14562 89
all 14563
imp 14564 89
imp 14565 1618
imp 14566 89
imp 14567 89
imp 3000 14568
imp 14569 89
imp 14570 89
imp 14528 14571
imp 14572 89
imp 14573 89
all 14574
imp 14575 89
imp 14576 89
all 14577
imp 14578 89
imp 14579 89
all 14580
imp 14581 89
imp 14582 89
all 14583
imp 14584 89
imp 14525 14585
imp 14586 89
imp 14520 14587
imp 14588 89
imp 14589 2190
imp 14590 89
imp 14591 89
imp 14515 14592
imp 14593 89
imp 14594 89
all 14595
imp 14596 89
imp 14597 89
all 14598
imp 14599 89
imp 14600 3703
imp 14601 89
imp 14602 89
imp 14500 14603
imp 14604 89
imp 14605 89
all 14606
imp 14607 89
imp 14608 89
all 14609
imp 14610 89
imp 14465 14611
imp 3066 14030
all 14613
imp 14614 89
imp 1356 14615
imp 14616 89
imp 14617 89
imp 2076 14618
imp 14619 89
imp 14620 89
all 14621
imp 14622 89
imp 14623 89
all 14624
imp 14625 89
imp 3310 11698
all 14627
imp 14628 89
imp 3306 14629
imp 14630 89
imp 14631 89
imp 2076 14632
imp 14633 89
imp 14634 89
all 14635
imp 14636 89
imp 14637 89
all 14638
imp 14639 89
* 376 1035
s 14641
= 169 14642
imp 14643 89
all 14644
imp 14645 89
* 1 14642
+ 14647 17
= 1156 14648
imp 14649 89
all 14650
imp 14651 89
imp 14652 89
imp 14646 14653
imp 14654 89
= 2575 375
imp 14656 89
all 14657
imp 14658 89
imp 14659 191
= 1104 253
imp 14661 89
all 14662
imp 14663 89
= 1109 1119
imp 2621 3836
imp 14666 89
imp 14667 89
imp 14665 14668
imp 14669 89
imp 14670 89
all 14671
imp 14672 89
imp 14673 89
all 14674
imp 14675 89
imp 14676 89
all 14677
imp 14678 89
imp 14679 89
all 14680
imp 14681 89
imp 14664 14682
imp 14683 89
imp 14660 14684
imp 14685 89
imp 14686 2190
imp 14687 89
imp 14688 89
imp 14655 14689
imp 14690 89
imp 14691 89
all 14692
imp 14693 89
imp 14694 89
all 14695
imp 14696 89
imp 14697 3703
imp 14698 89
imp 14699 89
imp 14640 14700
imp 14701 89
imp 14702 89
all 14703
imp 14704 89
imp 14705 89
all 14706
imp 14707 89
imp 14626 14708
all 14709
imp 11537 2645
imp 14711 89
imp 14712 89
all 14713
imp 14714 89
imp 14715 89
all 14716
imp 14717 89
imp 14718 2220
imp 14719 89
imp 14720 89
imp 692 14721
imp 14722 89
imp 14723 89
all 14724
imp 14725 89
imp 14726 89
all 14727
imp 14728 89
imp 3066 14729
all 14730
imp 14731 89
imp 1356 14732
imp 14733 89
imp 14734 89
imp 2076 14735
imp 14736 89
imp 14737 89
all 14738
imp 14739 89
imp 14740 89
all 14741
imp 14742 89
imp 11730 3784
imp 14744 89
imp 14745 89
all 14746
imp 14747 89
imp 14748 89
all 14749
imp 14750 89
imp 14751 2220
imp 14752 89
imp 14753 89
imp 692 14754
imp 14755 89
imp 14756 89
all 14757
imp 14758 89
imp 14759 89
all 14760
imp 14761 89
imp 3310 14762
all 14763
imp 14764 89
imp 3306 14765
imp 14766 89
imp 14767 89
imp 2076 14768
imp 14769 89
imp 14770 89
all 14771
imp 14772 89
imp 14773 89
all 14774
imp 14775 89
* 376 1156
s 14777
= 169 14778
imp 14779 89
all 14780
imp 14781 89
* 1 14778
+ 14783 17
= 1119 14784
imp 14785 89
all 14786
imp 14787 89
imp 14788 89
imp 14782 14789
imp 14790 89
imp 14791 3860
imp 14792 89
imp 14793 89
all 14794
imp 14795 89
imp 14796 89
all 14797
imp 14798 89
imp 14799 3703
imp 14800 89
imp 14801 89
imp 14776 14802
imp 14803 89
imp 14804 89
all 14805
imp 14806 89
imp 14807 89
all 14808
imp 14809 89
imp 14743 14810
all 14811
all 14812
= 2345 2567
imp 14814 89
all 14815
imp 14816 89
imp 14817 89
imp 2565 14818
imp 14819 89
imp 14820 2645
imp 14821 89
imp 14822 89
all 14823
imp 14824 89
imp 14825 89
all 14826
imp 14827 89
imp 14828 2220
imp 14829 89
imp 14830 89
imp 692 14831
imp 14832 89
imp 14833 89
all 14834
imp 14835 89
imp 14836 89
all 14837
imp 14838 89
imp 3066 14839
all 14840
imp 14841 89
imp 1356 14842
imp 14843 89
imp 14844 89
imp 2076 14845
imp 14846 89
imp 14847 89
all 14848
imp 14849 89
imp 14850 89
all 14851
imp 14852 89
= 2337 3743
imp 14854 89
all 14855
imp 14856 89
imp 14857 89
imp 3741 14858
imp 14859 89
imp 14860 3784
imp 14861 89
imp 14862 89
all 14863
imp 14864 89
imp 14865 89
all 14866
imp 14867 89
imp 14868 2220
imp 14869 89
imp 14870 89
imp 692 14871
imp 14872 89
imp 14873 89
all 14874
imp 14875 89
imp 14876 89
all 14877
imp 14878 89
imp 3310 14879
all 14880
imp 14881 89
imp 3306 14882
imp 14883 89
imp 14884 89
imp 2076 14885
imp 14886 89
imp 14887 89
all 14888
imp 14889 89
imp 14890 89
all 14891
imp 14892 89
= 1148 3825
imp 14894 89
all 14895
imp 14896 89
imp 14897 89
imp 3823 14898
imp 14899 89
imp 14900 3860
imp 14901 89
imp 14902 89
all 14903
imp 14904 89
imp 14905 89
all 14906
imp 14907 89
imp 14908 3703
imp 14909 89
imp 14910 89
imp 14893 14911
imp 14912 89
imp 14913 89
all 14914
imp 14915 89
imp 14916 89
all 14917
imp 14918 89
imp 14853 14919
all 14920
all 14921
all 14922
spec 3884 234 4718
spec 14923 127 14924
spec 14813 112 14925
spec 14710 1455 14926
spec 14612 5 14927
imp 13307 3803
all 14929
imp 14930 89
imp 14183 14931
imp 14932 89
imp 14933 89
imp 2076 14934
imp 14935 89
imp 14936 89
all 14937
imp 14938 89
imp 14939 89
all 14940
imp 14941 89
+ 373 168
s 1455
+ 335 373
= 14945 1
+ 17 112
+ 51 14947
+ 51 14948
+ 335 112
s 14950
= 1 14951
= 14951 1
+ 14948 51
+ 112 127
+ 51 14955
+ 14956 51
= 14957 1
+ 14947 51
+ 51 14959
+ 14955 51
+ 51 14961
= 14962 456
= 14961 1
+ 17 4513
+ 112 456
+ 51 113
= 14966 14967
+ 5 128
= 9414 14969
all 14970
spec 34 17 4718
spec 14971 51 14972
spec 14968 112 14973
+ 17 14209
+ 127 51
+ 112 14976
= 14977 113
+ 1 127
= 128 14979
spec 15 112 4718
spec 14980 51 14981
refl 14975
law 14983
subst 14978 14209 4513 14982 14984
+ 14955 1
+ 112 128
= 14986 14987
spec 9416 112 9417
spec 14988 51 14989
subst 14964 14975 14965 14985 14990
subst 14964 14965 14948 14974 14991
refl 14960
law 14993
subst 14963 14959 14948 14992 14994
+ 14956 1
+ 51 14986
= 14996 14997
+ 51 5
+ 14999 1
+ 51 8
= 15000 15001
all 15002
spec 23 51 4718
spec 15003 14947 15004
spec 14998 51 15005
subst 14958 14960 14949 14995 15006
s 14948
= 1 14957
+ 14948 0
s 15010
+ 14956 0
s 15012
= 15013 193
add0 14948
law 15015
refl 15011
law 15017
subst 15014 15010 14948 15016 15018
addS 14948 0
law 15020
subst 14958 15011 15008 15019 15021
refl 14954
law 15023
subst 15009 14954 15008 15022 15024
= 14951 193
= 14950 1
+ 4513 17
+ 11363 112
= 15029 1
+ 112 17
+ 51 15031
+ 51 233
= 15033 456
spec 14980 17 14981
refl 15032
law 15036
subst 15034 15031 14947 15035 15037
+ 11363 1
+ 51 128
= 15039 15040
spec 15003 112 15004
spec 15041 17 15042
subst 15030 15032 14948 15038 15043
= 14950 14205
= 335 1
= 1 14976
= 14976 1
+ 127 0
s 15049
= 15050 193
add0 112
law 15052
refl 14215
law 15054
subst 15051 14214 112 15053 15055
addS 112 0
law 15057
subst 15048 14215 373 15056 15058
refl 14209
law 15060
subst 15047 14209 373 15059 15061
subst 15046 14209 4513 14982 15062
refl 1455
law 15064
subst 15045 373 4513 15063 15065
subst 15027 15028 14948 15044 15066
refl 14944
law 15068
subst 15026 1455 14948 15067 15069
subst 14953 15008 14954 15025 15070
subst 14953 14954 14949 15007 15071
subst 14952 14944 14949 15072 15069
+ 4513 14201
+ 11363 4513
= 15075 1
+ 112 14201
+ 51 15077
+ 127 4513
+ 51 15079
= 15080 456
= 15079 1
+ 127 456
= 15083 15040
+ 234 8
+ 5 2098
= 15085 15086
all 15087
spec 34 112 4718
spec 15088 51 15089
spec 15084 17 15090
subst 15082 15032 14948 15038 15091
refl 15078
law 15093
subst 15081 15077 14948 15092 15094
spec 15041 14201 15042
subst 15076 15078 14949 15095 15096
+ 4513 168
+ 11363 373
= 15099 15039
refl 15098
law 15101
subst 15100 168 14201 14228 15102
+ 1 373
= 14945 15104
refl 14943
law 15106
subst 15105 373 4513 15063 15107
subst 14946 15098 15074 15103 15108
subst 14946 15074 14949 15097 15109
subst 14946 14949 14944 15073 15110
subst 14942 14943 14944 15111 4718
mp 14431 14928 15112
= 13 112
= 7 1043
imp 15115 89
all 15116
imp 15117 89
imp 15118 14030
all 15119
imp 15120 89
imp 11273 15121
imp 15122 89
imp 15123 89
imp 2076 15124
imp 15125 89
imp 15126 89
all 15127
imp 15128 89
imp 15129 89
all 15130
imp 15131 89
= 297 14468
imp 15133 89
all 15134
imp 15135 89
+ 14473 234
= 17 15137
imp 15138 89
all 15139
imp 15140 89
imp 15141 89
imp 15136 15142
imp 15143 89
imp 15144 14489
imp 15145 89
imp 15146 89
imp 2076 15147
imp 15148 89
imp 15149 89
all 15150
imp 15151 89
imp 15152 89
all 15153
imp 15154 89
imp 11604 2799
imp 15155 15156
s 14482
* 15158 5
s 15159
= 336 15160
imp 15161 89
all 15162
imp 15163 89
* 1 15160
+ 15165 127
= 17 15166
imp 15167 89
all 15168
imp 15169 89
imp 15170 89
imp 15164 15171
imp 15172 89
= 7 14310
imp 15174 89
all 15175
imp 15176 89
imp 15177 11698
all 15178
imp 15179 89
imp 15173 15180
imp 15181 89
imp 15182 89
imp 2076 15183
imp 15184 89
imp 15185 89
all 15186
imp 15187 89
imp 15188 89
all 15189
imp 15190 89
imp 11985 104
imp 15191 15192
all 15193
spec 15194 5 4718
spec 15157 17 15195
mp 14284 15196 4718
mp 15132 15197 4718
subst 8303 5 17 15198 8394
= 2446 4278
imp 15200 89
all 15201
imp 15202 89
= 1097 4295
imp 15204 89
all 15205
imp 15206 89
imp 14600 191
imp 15207 15208
= 2092 17
imp 15210 89
all 15211
imp 15212 89
* 335 1035
s 15214
= 169 15215
imp 15216 89
all 15217
imp 15218 89
* 1 15215
+ 15220 17
= 1156 15221
imp 15222 89
all 15223
imp 15224 89
imp 15225 89
imp 15219 15226
imp 15227 89
= 2575 127
imp 15229 89
all 15230
imp 15231 89
imp 15232 191
= 128 253
imp 15234 89
all 15235
imp 15236 89
= 1467 1119
imp 2621 2267
imp 15239 89
imp 15240 89
imp 15238 15241
imp 15242 89
imp 15243 89
all 15244
imp 15245 89
imp 15246 89
all 15247
imp 15248 89
imp 15249 89
all 15250
imp 15251 89
imp 15252 89
all 15253
imp 15254 89
imp 15237 15255
imp 15256 89
imp 15233 15257
imp 15258 89
imp 15259 2190
imp 15260 89
imp 15261 89
imp 15228 15262
imp 15263 89
imp 15264 89
all 15265
imp 15266 89
imp 15267 89
all 15268
imp 15269 89
imp 15270 191
imp 15213 15271
all 15272
+ 296 127
* 335 1156
s 15275
= 169 15276
imp 15277 89
all 15278
imp 15279 89
* 1 15276
+ 15281 17
= 1119 15282
imp 15283 89
all 15284
imp 15285 89
imp 15286 89
imp 15280 15287
imp 15288 89
imp 15289 2291
imp 15290 89
imp 15291 89
all 15292
imp 15293 89
imp 15294 89
all 15295
imp 15296 89
imp 15297 191
imp 1731 15298
all 15299
all 15300
= 1148 2256
imp 15302 89
all 15303
imp 15304 89
imp 15305 89
imp 2254 15306
imp 15307 89
imp 15308 2291
imp 15309 89
imp 15310 89
all 15311
imp 15312 89
imp 15313 89
all 15314
imp 15315 89
imp 15316 191
imp 1731 15317
all 15318
all 15319
all 15320
spec 4276 337 4718
spec 15321 375 15322
spec 15301 234 15323
spec 15273 15274 15324
spec 15209 1 15325
= 2446 376
imp 15327 89
all 15328
imp 15329 89
= 1097 338
imp 15331 89
all 15332
imp 15333 89
= 1097 5
imp 15335 89
all 15336
imp 15337 89
imp 15338 15338
imp 15334 15339
= 2092 5
imp 15341 89
all 15342
imp 15343 89
imp 108 15344
imp 15213 15345
all 15346
spec 125 296 4718
spec 15347 296 15348
spec 15340 15274 15349
spec 92 296 4718
mp 15330 15350 15351
= 15274 15274
spec 15201 127 4718
refl 15274
law 15355
mp 15353 15354 15356
intro 15357
mp 15203 15352 15358
mp 15203 15326 15359
mp 14384 15360 4718
subst 4597 1 0 15361 8527
subst 13649 0 1 15362 14218
subst 15114 17 5 15199 15363
subst 13404 8 17 15364 4718
intro 15365
mp 14385 4718 4718
intro 15367
intro 15368
mp 14387 4718 15369
intro 15370
dne 15371
mp 14385 15366 15372
intro 15373
mp 14384 4718 4718
intro 15375
intro 15376
mp 14387 4718 15377
intro 15378
dne 15379
mp 14384 15374 15380
intro 15381
mp 14388 4718 4718
intro 15383
intro 15384
mp 14390 4718 15385
intro 15386
dne 15387
mp 14388 15382 15388
intro 15389
mp 14284 4718 4718
intro 15391
intro 15392
mp 14390 4718 15393
intro 15394
dne 15395
mp 14284 15390 15396
intro 15397
mp 14391 15398 4718
mp 13403 4718 15399
intro 15400
gen 15401
mp 14393 4718 15402
intro 15403
dne 15404
mp 37 4718 15405
intro 15406
gen 15407
mp 14396 15113 15408
intro 15409
dne 15410
intro 15411
intro 15412
gen 15413
gen 15414
intro 15415
gen 15416
mp 13806 14248 15417
gen 15418
gen 15419
gen 15420
mp 4355 13765 15421
intro 15422
= 70 0
imp 2501 191
imp 2450 15425
= 1097 17
imp 15427 89
all 15428
imp 15429 89
imp 15430 191
= 25 337
imp 15432 89
all 15433
imp 15434 89
= 1033 253
imp 1147 1735
imp 15437 89
imp 15438 89
imp 15436 15439
imp 15440 89
imp 15441 89
all 15442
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
imp 15435 15453
imp 15454 89
imp 15431 15455
imp 15456 89
imp 15457 191
imp 15430 15458
all 15459
spec 1760 127 4718
spec 15460 112 15461
spec 15426 1 15462
mp 1460 15463 4718
mp 2288 15464 4718
subst 4597 1 0 15465 8527
mul0 5
law 15467
subst 15424 0 1 15466 15468
subst 4151 59 0 15469 4718
intro 15470
mp 2189 4718 4718
intro 15472
intro 15473
mp 2289 4718 15474
intro 15475
dne 15476
mp 2189 15471 15477
intro 15478
mp 2288 4718 4718
intro 15480
intro 15481
mp 2289 4718 15482
intro 15483
dne 15484
mp 2288 15479 15485
intro 15486
mp 2290 4718 4718
intro 15488
intro 15489
mp 2292 4718 15490
intro 15491
dne 15492
mp 2290 15487 15493
intro 15494
mp 2263 4718 4718
intro 15496
intro 15497
mp 2292 4718 15498
intro 15499
dne 15500
mp 2263 15495 15501
intro 15502
mp 2293 15503 4718
mp 2802 4718 15504
intro 15505
gen 15506
mp 2295 4718 15507
intro 15508
dne 15509
mp 1461 4718 15510
intro 15511
gen 15512
mp 2298 4718 15513
intro 15514
dne 15515
intro 15516
intro 15517
gen 15518
gen 15519
gen 15520
gen 15521
gen 15522
mp 4277 15423 15523
intro 15524
imp 13885 2536
imp 15526 89
imp 15527 89
imp 2076 15528
imp 15529 89
imp 15530 89
all 15531
imp 15532 89
imp 15533 89
all 15534
imp 15535 89
imp 13854 2536
imp 15537 89
imp 15538 89
imp 2076 15539
imp 15540 89
imp 15541 89
all 15542
imp 15543 89
imp 15544 89
all 15545
imp 15546 89
imp 15547 104
imp 15536 15548
all 15549
all 15550
imp 4266 15551
all 15552
imp 1230 2664
all 15554
imp 15555 89
imp 1270 15556
imp 15557 89
imp 15558 89
imp 2076 15559
imp 15560 89
imp 15561 89
all 15562
imp 15563 89
imp 15564 89
all 15565
imp 15566 89
imp 1329 15556
imp 15568 89
imp 15569 89
imp 2076 15570
imp 15571 89
imp 15572 89
all 15573
imp 15574 89
imp 15575 89
all 15576
imp 15577 89
imp 15578 104
imp 15567 15579
all 15580
all 15581
ind 4266
imp 1230 2416
all 15584
imp 15585 89
imp 1329 15586
imp 15587 89
imp 15588 89
imp 2076 15589
imp 15590 89
imp 15591 89
all 15592
imp 15593 89
imp 15594 89
all 15595
imp 15596 89
imp 15597 191
imp 3750 3024
imp 15599 89
imp 15600 89
all 15601
imp 15602 89
imp 15603 89
all 15604
imp 15605 89
imp 15606 2220
imp 15607 89
imp 15608 89
imp 692 15609
imp 15610 89
imp 15611 89
all 15612
imp 15613 89
imp 15614 89
all 15615
imp 15616 89
imp 1230 15617
all 15618
imp 15619 89
imp 1329 15620
imp 15621 89
imp 15622 89
imp 2076 15623
imp 15624 89
imp 15625 89
all 15626
imp 15627 89
imp 15628 89
all 15629
imp 15630 89
imp 15631 191
all 15632
= 1111 2947
imp 15634 89
all 15635
imp 15636 89
imp 15637 89
imp 2945 15638
imp 15639 89
imp 15640 3024
imp 15641 89
imp 15642 89
all 15643
imp 15644 89
imp 15645 89
all 15646
imp 15647 89
imp 15648 2220
imp 15649 89
imp 15650 89
imp 692 15651
imp 15652 89
imp 15653 89
all 15654
imp 15655 89
imp 15656 89
all 15657
imp 15658 89
imp 1230 15659
all 15660
imp 15661 89
imp 1329 15662
imp 15663 89
imp 15664 89
imp 2076 15665
imp 15666 89
imp 15667 89
all 15668
imp 15669 89
imp 15670 89
all 15671
imp 15672 89
imp 15673 191
all 15674
all 15675
spec 3061 127 4718
spec 15676 112 15677
spec 15633 17 15678
spec 15598 1 15679
mp 15578 15680 4718
subst 4597 1 0 15681 8527
spec 15598 5 15679
mp 15567 15683 4718
subst 2799 0 1 15682 15684
intro 15685
intro 15686
gen 15687
gen 15688
mp 15582 15583 15689
imp 4481 14030
all 15691
imp 15692 89
imp 353 15693
imp 15694 89
imp 15695 89
imp 2076 15696
imp 15697 89
imp 15698 89
all 15699
imp 15700 89
imp 15701 89
all 15702
imp 15703 89
* 338 327
s 15705
= 169 15706
imp 15707 89
all 15708
imp 15709 89
* 1 15706
+ 15711 17
= 253 15712
imp 15713 89
all 15714
imp 15715 89
imp 15716 89
imp 15710 15717
imp 15718 89
= 2092 337
imp 15720 89
all 15721
imp 15722 89
imp 15723 191
= 2818 298
imp 15725 89
all 15726
imp 15727 89
= 2823 1035
imp 2140 2851
imp 15730 89
imp 15731 89
imp 15729 15732
imp 15733 89
imp 15734 89
all 15735
imp 15736 89
imp 15737 89
all 15738
imp 15739 89
imp 15740 89
all 15741
imp 15742 89
imp 15743 89
all 15744
imp 15745 89
imp 15728 15746
imp 15747 89
imp 15724 15748
imp 15749 89
imp 15750 2190
imp 15751 89
imp 15752 89
imp 15719 15753
imp 15754 89
imp 15755 89
all 15756
imp 15757 89
imp 15758 89
all 15759
imp 15760 89
imp 15761 14386
imp 15762 89
imp 15763 89
imp 15704 15764
imp 15765 89
imp 15766 89
all 15767
imp 15768 89
imp 15769 89
all 15770
imp 4333 3803
all 15772
imp 15773 89
imp 4329 15774
imp 15775 89
imp 15776 89
imp 2076 15777
imp 15778 89
imp 15779 89
all 15780
imp 15781 89
imp 15782 89
all 15783
imp 15784 89
= 7 327
imp 15786 89
all 15787
imp 15788 89
imp 15789 11590
all 15790
imp 15791 89
imp 1082 15792
imp 15793 89
imp 15794 89
imp 2076 15795
imp 15796 89
imp 15797 89
all 15798
imp 15799 89
imp 15800 89
all 15801
imp 15802 89
* 299 253
s 15804
= 169 15805
imp 15806 89
all 15807
imp 15808 89
* 1 15805
+ 15810 17
= 1035 15811
imp 15812 89
all 15813
imp 15814 89
imp 15815 89
imp 15809 15816
imp 15817 89
imp 3664 2190
imp 15819 89
imp 15820 89
imp 15818 15821
imp 15822 89
imp 15823 89
all 15824
imp 15825 89
imp 15826 89
all 15827
imp 15828 89
imp 15829 3703
imp 15830 89
imp 15831 89
imp 15803 15832
imp 15833 89
imp 15834 89
all 15835
imp 15836 89
imp 15837 89
all 15838
imp 15839 89
imp 15785 15840
spec 14710 17 14926
spec 15841 5 15842
mp 15536 15843 4718
= 7 253
imp 15845 89
all 15846
imp 15847 89
imp 15848 11698
all 15849
imp 15850 89
imp 1808 15851
imp 15852 89
imp 15853 89
imp 2076 15854
imp 15855 89
imp 15856 89
all 15857
imp 15858 89
imp 15859 89
all 15860
imp 15861 89
* 1043 1035
s 15863
= 169 15864
imp 15865 89
all 15866
imp 15867 89
* 1 15864
+ 15869 17
= 1156 15870
imp 15871 89
all 15872
imp 15873 89
imp 15874 89
imp 15868 15875
imp 15876 89
imp 4660 2190
imp 15878 89
imp 15879 89
imp 15877 15880
imp 15881 89
imp 15882 89
all 15883
imp 15884 89
imp 15885 89
all 15886
imp 15887 89
= 127 8
imp 15889 89
imp 15888 15890
imp 15891 89
imp 15892 89
imp 15862 15893
imp 15894 89
imp 15895 89
all 15896
imp 15897 89
imp 15898 89
all 15899
imp 13937 14030
all 15901
imp 15902 89
imp 11104 15903
imp 15904 89
imp 15905 89
imp 2076 15906
imp 15907 89
imp 15908 89
all 15909
imp 15910 89
imp 15911 89
all 15912
imp 15913 89
= 374 11260
imp 15915 89
all 15916
imp 15917 89
+ 11265 112
= 17 15919
imp 15920 89
all 15921
imp 15922 89
imp 15923 89
imp 15918 15924
imp 15925 89
imp 15118 11590
all 15927
imp 15928 89
imp 15926 15929
imp 15930 89
imp 15931 89
imp 2076 15932
imp 15933 89
imp 15934 89
all 15935
imp 15936 89
imp 15937 89
all 15938
imp 15939 89
= 7 1035
imp 15941 89
all 15942
imp 15943 89
imp 15944 11874
all 15945
imp 15946 89
imp 1526 15947
imp 15948 89
imp 15949 89
imp 2076 15950
imp 15951 89
imp 15952 89
all 15953
imp 15954 89
imp 15955 89
all 15956
imp 15957 89
= 169 4778
imp 15959 89
all 15960
imp 15961 89
+ 4783 17
= 1119 15963
imp 15964 89
all 15965
imp 15966 89
imp 15967 89
imp 15962 15968
imp 15969 89
imp 3588 2190
imp 15971 89
imp 15972 89
imp 15970 15973
imp 15974 89
imp 15975 89
all 15976
imp 15977 89
imp 15978 89
all 15979
imp 15980 89
imp 15981 3703
imp 15982 89
imp 15983 89
imp 15958 15984
imp 15985 89
imp 15986 89
all 15987
imp 15988 89
imp 15989 89
all 15990
imp 15991 89
imp 15940 15992
imp 3066 11698
all 15994
imp 15995 89
imp 1356 15996
imp 15997 89
imp 15998 89
imp 2076 15999
imp 16000 89
imp 16001 89
all 16002
imp 16003 89
imp 16004 89
all 16005
imp 16006 89
imp 3310 12057
all 16008
imp 16009 89
imp 3306 16010
imp 16011 89
imp 16012 89
imp 2076 16013
imp 16014 89
imp 16015 89
all 16016
imp 16017 89
imp 16018 89
all 16019
imp 16020 89
* 376 1119
s 16022
= 169 16023
imp 16024 89
all 16025
imp 16026 89
* 1 16023
+ 16028 17
= 1148 16029
imp 16030 89
all 16031
imp 16032 89
imp 16033 89
imp 16027 16034
imp 16035 89
= 3180 375
imp 16037 89
all 16038
imp 16039 89
imp 16040 191
= 1104 1156
imp 16042 89
all 16043
imp 16044 89
= 1109 1111
imp 3214 3836
imp 16047 89
imp 16048 89
imp 16046 16049
imp 16050 89
imp 16051 89
all 16052
imp 16053 89
imp 16054 89
all 16055
imp 16056 89
imp 16057 89
all 16058
imp 16059 89
imp 16060 89
all 16061
imp 16062 89
imp 16045 16063
imp 16064 89
imp 16041 16065
imp 16066 89
imp 16067 2190
imp 16068 89
imp 16069 89
imp 16036 16070
imp 16071 89
imp 16072 89
all 16073
imp 16074 89
imp 16075 89
all 16076
imp 16077 89
imp 16078 3703
imp 16079 89
imp 16080 89
imp 16021 16081
imp 16082 89
imp 16083 89
all 16084
imp 16085 89
imp 16086 89
all 16087
imp 16088 89
imp 16007 16089
all 16090
imp 3066 11749
all 16092
imp 16093 89
imp 1356 16094
imp 16095 89
imp 16096 89
imp 2076 16097
imp 16098 89
imp 16099 89
all 16100
imp 16101 89
imp 16102 89
all 16103
imp 16104 89
imp 12169 3784
imp 16106 89
imp 16107 89
all 16108
imp 16109 89
imp 16110 89
all 16111
imp 16112 89
imp 16113 2220
imp 16114 89
imp 16115 89
imp 692 16116
imp 16117 89
imp 16118 89
all 16119
imp 16120 89
imp 16121 89
all 16122
imp 16123 89
imp 3310 16124
all 16125
imp 16126 89
imp 3306 16127
imp 16128 89
imp 16129 89
imp 2076 16130
imp 16131 89
imp 16132 89
all 16133
imp 16134 89
imp 16135 89
all 16136
imp 16137 89
imp 12217 3860
imp 16139 89
imp 16140 89
all 16141
imp 16142 89
imp 16143 89
all 16144
imp 16145 89
imp 16146 3703
imp 16147 89
imp 16148 89
imp 16138 16149
imp 16150 89
imp 16151 89
all 16152
imp 16153 89
imp 16154 89
all 16155
imp 16156 89
imp 16105 16157
all 16158
all 16159
imp 3066 11793
all 16161
imp 16162 89
imp 1356 16163
imp 16164 89
imp 16165 89
imp 2076 16166
imp 16167 89
imp 16168 89
all 16169
imp 16170 89
imp 16171 89
all 16172
imp 16173 89
= 2699 3743
imp 16175 89
all 16176
imp 16177 89
imp 16178 89
imp 3741 16179
imp 16180 89
imp 16181 3784
imp 16182 89
imp 16183 89
all 16184
imp 16185 89
imp 16186 89
all 16187
imp 16188 89
imp 16189 2220
imp 16190 89
imp 16191 89
imp 692 16192
imp 16193 89
imp 16194 89
all 16195
imp 16196 89
imp 16197 89
all 16198
imp 16199 89
imp 3310 16200
all 16201
imp 16202 89
imp 3306 16203
imp 16204 89
imp 16205 89
imp 2076 16206
imp 16207 89
imp 16208 89
all 16209
imp 16210 89
imp 16211 89
all 16212
imp 16213 89
= 2105 3825
imp 16215 89
all 16216
imp 16217 89
imp 16218 89
imp 3823 16219
imp 16220 89
imp 16221 3860
imp 16222 89
imp 16223 89
all 16224
imp 16225 89
imp 16226 89
all 16227
imp 16228 89
imp 16229 3703
imp 16230 89
imp 16231 89
imp 16214 16232
imp 16233 89
imp 16234 89
all 16235
imp 16236 89
imp 16237 89
all 16238
imp 16239 89
imp 16174 16240
all 16241
all 16242
all 16243
spec 3884 337 4718
spec 16244 375 16245
spec 16160 234 16246
spec 16091 127 16247
spec 15993 17 16248
mp 15914 16249 4718
= 127 112
= 234 127
= 233 1
= 1 234
refl 127
law 16255
subst 16254 127 8 4718 16256
= 14205 18
= 2446 1045
imp 16259 89
all 16260
imp 16261 89
+ 1050 375
= 17 16263
imp 16264 89
all 16265
imp 16266 89
imp 16267 89
imp 16262 16268
imp 16269 89
imp 16270 15851
imp 16271 89
imp 16272 89
imp 2076 16273
imp 16274 89
imp 16275 89
all 16276
imp 16277 89
imp 16278 89
all 16279
imp 16280 89
= 1097 1513
imp 16282 89
all 16283
imp 16284 89
+ 1518 337
= 17 16286
imp 16287 89
all 16288
imp 16289 89
imp 16290 89
imp 16285 16291
imp 16292 89
imp 16293 15947
imp 16294 89
imp 16295 89
imp 2076 16296
imp 16297 89
imp 16298 89
all 16299
imp 16300 89
imp 16301 89
all 16302
imp 16303 89
= 374 1513
imp 16305 89
all 16306
imp 16307 89
+ 1518 112
= 17 16309
imp 16310 89
all 16311
imp 16312 89
imp 16313 89
imp 16308 16314
imp 16315 89
imp 16316 15947
imp 16317 89
imp 16318 89
imp 2076 16319
imp 16320 89
imp 16321 89
all 16322
imp 16323 89
imp 16324 89
all 16325
imp 16326 89
imp 16327 13404
imp 16304 16328
imp 11821 12057
all 16330
imp 16331 89
imp 2152 16332
imp 16333 89
imp 16334 89
imp 2076 16335
imp 16336 89
imp 16337 89
all 16338
imp 16339 89
imp 16340 89
all 16341
imp 16342 89
= 374 1478
imp 16344 89
all 16345
imp 16346 89
+ 1483 112
= 17 16348
imp 16349 89
all 16350
imp 16351 89
imp 16352 89
imp 16347 16353
imp 16354 89
imp 16355 16332
imp 16356 89
imp 16357 89
imp 2076 16358
imp 16359 89
imp 16360 89
all 16361
imp 16362 89
imp 16363 89
all 16364
imp 16365 89
imp 16366 104
imp 16343 16367
all 16368
spec 16369 112 4718
spec 16329 5 16370
mp 16281 16371 4718
mp 15862 16372 4718
subst 9448 112 5 16373 9671
= 25 18
= 1 112
= 127 59
imp 16377 89
imp 4660 16378
imp 16379 89
imp 16380 89
imp 15877 16381
imp 16382 89
imp 16383 89
all 16384
imp 16385 89
imp 16386 89
all 16387
imp 16388 89
= 234 59
imp 16390 89
imp 3588 16391
imp 16392 89
imp 16393 89
imp 15970 16394
imp 16395 89
imp 16396 89
all 16397
imp 16398 89
imp 16399 89
all 16400
imp 16401 89
imp 15981 4151
imp 16402 16403
* 1476 1119
s 16405
= 169 16406
imp 16407 89
all 16408
imp 16409 89
* 1 16406
+ 16411 17
= 1148 16412
imp 16413 89
all 16414
imp 16415 89
imp 16416 89
imp 16410 16417
imp 16418 89
imp 3945 2874
imp 16420 89
imp 16421 89
imp 16419 16422
imp 16423 89
imp 16424 89
all 16425
imp 16426 89
imp 16427 89
all 16428
imp 16429 89
imp 3945 2190
imp 16431 89
imp 16432 89
imp 16419 16433
imp 16434 89
imp 16435 89
all 16436
imp 16437 89
imp 16438 89
all 16439
imp 16440 89
imp 16441 104
imp 16430 16442
all 16443
imp 14008 2874
imp 16445 89
imp 16446 89
imp 4068 16447
imp 16448 89
imp 16449 89
all 16450
imp 16451 89
imp 16452 89
all 16453
imp 16454 89
imp 14019 104
imp 16455 16456
all 16457
all 16458
imp 11537 4235
imp 16460 89
imp 16461 89
all 16462
imp 16463 89
imp 16464 89
all 16465
imp 16466 89
imp 11537 2504
imp 16468 89
imp 16469 89
all 16470
imp 16471 89
imp 16472 89
all 16473
imp 16474 89
imp 16475 104
imp 16467 16476
all 16477
all 16478
all 16479
= 2345 2438
imp 16481 89
all 16482
imp 16483 89
imp 16484 89
imp 2436 16485
imp 16486 89
imp 16487 4235
imp 16488 89
imp 16489 89
all 16490
imp 16491 89
imp 16492 89
all 16493
imp 16494 89
imp 16487 2504
imp 16496 89
imp 16497 89
all 16498
imp 16499 89
imp 16500 89
all 16501
imp 16502 89
imp 16503 104
imp 16495 16504
all 16505
all 16506
all 16507
all 16508
spec 4250 327 4718
spec 16509 298 16510
spec 16480 337 16511
spec 16459 375 16512
spec 16444 17 16513
spec 16404 1 16514
mp 16389 16515 4718
mp 15888 16516 4718
refl 17
law 16518
subst 16376 17 1 16517 16519
refl 8
law 16521
subst 16375 1 17 16520 16522
subst 16258 5 112 16374 16523
subst 16253 8 127 16257 16524
subst 12509 15031 127 16525 4718
intro 16526
mp 15889 4718 4718
intro 16528
intro 16529
mp 15891 4718 16530
intro 16531
dne 16532
mp 15889 16527 16533
intro 16534
mp 15888 4718 4718
intro 16536
intro 16537
mp 15891 4718 16538
intro 16539
dne 16540
mp 15888 16535 16541
intro 16542
mp 15892 4718 4718
intro 16544
intro 16545
mp 15894 4718 16546
intro 16547
dne 16548
mp 15892 16543 16549
intro 16550
mp 15862 4718 4718
intro 16552
intro 16553
mp 15894 4718 16554
intro 16555
dne 16556
mp 15862 16551 16557
intro 16558
mp 15895 16559 4718
mp 16252 4718 16560
intro 16561
gen 16562
mp 15897 4718 16563
intro 16564
dne 16565
mp 16251 4718 16566
intro 16567
gen 16568
mp 15900 16250 16569
intro 16570
dne 16571
intro 16572
mp 15762 4718 15369
intro 16574
dne 16575
mp 14385 16573 16576
intro 16577
mp 15761 4718 4718
intro 16579
intro 16580
mp 15762 4718 16581
intro 16582
dne 16583
mp 15761 16578 16584
intro 16585
mp 15763 4718 4718
intro 16587
intro 16588
mp 15765 4718 16589
intro 16590
dne 16591
mp 15763 16586 16592
intro 16593
mp 15704 4718 4718
intro 16595
intro 16596
mp 15765 4718 16597
intro 16598
dne 16599
mp 15704 16594 16600
intro 16601
mp 15766 16602 4718
mp 13403 4718 16603
intro 16604
gen 16605
mp 15768 4718 16606
intro 16607
dne 16608
mp 37 4718 16609
intro 16610
gen 16611
mp 15771 15844 16612
intro 16613
dne 16614
intro 16615
intro 16616
gen 16617
gen 16618
intro 16619
gen 16620
mp 15553 15690 16621
gen 16622
gen 16623
gen 16624
mp 4270 15525 16625
intro 16626
imp 15750 16378
imp 16628 89
imp 16629 89
imp 15719 16630
imp 16631 89
imp 16632 89
all 16633
imp 16634 89
imp 16635 89
all 16636
* 127 112
= 16638 1
subst 16254 127 59 4718 16256
* 1 112
= 16641 69
= 336 15706
imp 16643 89
all 16644
imp 16645 89
+ 15711 127
= 253 16647
imp 16648 89
all 16649
imp 16650 89
imp 16651 89
imp 16646 16652
imp 16653 89
= 297 15805
imp 16655 89
all 16656
imp 16657 89
+ 15810 234
= 1035 16659
imp 16660 89
all 16661
imp 16662 89
imp 16663 89
imp 16658 16664
imp 16665 89
= 7 15805
imp 16667 89
all 16668
imp 16669 89
+ 15810 5
= 1035 16671
imp 16672 89
all 16673
imp 16674 89
imp 16675 89
imp 16670 16676
imp 16677 89
imp 16678 13404
imp 16666 16679
= 7 15864
imp 16681 89
all 16682
imp 16683 89
+ 15869 5
= 1156 16685
imp 16686 89
all 16687
imp 16688 89
imp 16689 89
imp 16684 16690
imp 16691 89
imp 16692 104
imp 15877 16693
all 16694
* 373 1156
s 16696
= 169 16697
imp 16698 89
all 16699
imp 16700 89
* 1 16697
+ 16702 17
= 1119 16703
imp 16704 89
all 16705
imp 16706 89
imp 16707 89
imp 16701 16708
imp 16709 89
= 7 16697
imp 16711 89
all 16712
imp 16713 89
+ 16702 5
= 1119 16715
imp 16716 89
all 16717
imp 16718 89
imp 16719 89
imp 16714 16720
imp 16721 89
imp 16722 104
imp 16710 16723
all 16724
all 16725
= 1148 685
imp 16727 89
all 16728
imp 16729 89
imp 16730 89
imp 683 16731
imp 16732 89
= 1148 835
imp 16734 89
all 16735
imp 16736 89
imp 16737 89
imp 834 16738
imp 16739 89
imp 16740 104
imp 16733 16741
all 16742
all 16743
all 16744
spec 848 327 4718
spec 16745 298 16746
spec 16726 375 16747
spec 16695 112 16748
spec 16680 5 16749
mp 16654 16750 4718
mp 15719 16751 4718
subst 9448 112 5 16752 9671
= 70 69
imp 15723 2802
* 59 375
= 16756 17
imp 16757 89
imp 403 16758
imp 16759 89
imp 16760 89
imp 2848 16761
imp 16762 89
imp 16763 89
imp 2140 16764
imp 16765 89
imp 16766 89
imp 15729 16767
imp 16768 89
imp 16769 89
all 16770
imp 16771 89
imp 16772 89
all 16773
imp 16774 89
imp 16775 89
all 16776
imp 16777 89
imp 16778 89
all 16779
imp 16780 89
imp 15728 16781
imp 16782 89
imp 16755 16783
imp 16784 89
imp 3608 4154
* 59 337
= 16787 17
imp 16788 89
imp 403 16789
imp 16790 89
imp 16791 89
imp 3640 16792
imp 16793 89
imp 16794 89
imp 3000 16795
imp 16796 89
imp 16797 89
imp 3616 16798
imp 16799 89
imp 16800 89
all 16801
imp 16802 89
imp 16803 89
all 16804
imp 16805 89
imp 16806 89
all 16807
imp 16808 89
imp 16809 89
all 16810
imp 16811 89
imp 3614 16812
imp 16813 89
imp 16786 16814
imp 16815 89
imp 3664 4151
imp 16816 16817
imp 4604 1461
imp 4636 1544
imp 16820 89
imp 16821 89
imp 2621 16822
imp 16823 89
imp 16824 89
imp 4612 16825
imp 16826 89
imp 16827 89
all 16828
imp 16829 89
imp 16830 89
all 16831
imp 16832 89
imp 16833 89
all 16834
imp 16835 89
imp 16836 89
all 16837
imp 16838 89
imp 4610 16839
imp 16840 89
imp 16819 16841
imp 16842 89
imp 4660 104
imp 16843 16844
all 16845
imp 4682 1461
imp 2373 1823
imp 16848 89
imp 16849 89
imp 4688 16850
imp 16851 89
imp 16852 89
all 16853
imp 16854 89
imp 16855 89
all 16856
imp 16857 89
imp 16858 89
all 16859
imp 16860 89
imp 16861 89
all 16862
imp 16863 89
imp 4687 16864
imp 16865 89
imp 16847 16866
imp 16867 89
imp 4709 104
imp 16868 16869
all 16870
all 16871
spec 1874 337 4718
spec 16872 375 16873
spec 16846 17 16874
spec 16818 1 16875
mp 16785 16876 4718
mp 15750 16877 4718
subst 16376 17 1 16878 16519
refl 59
law 16880
subst 16754 1 17 16879 16881
subst 16642 5 112 16753 16882
subst 16639 59 127 16640 16883
subst 12509 572 127 16884 4718
intro 16885
mp 16377 4718 4718
intro 16887
intro 16888
mp 16628 4718 16889
intro 16890
dne 16891
mp 16377 16886 16892
intro 16893
mp 15750 4718 4718
intro 16895
intro 16896
mp 16628 4718 16897
intro 16898
dne 16899
mp 15750 16894 16900
intro 16901
mp 16629 4718 4718
intro 16903
intro 16904
mp 16631 4718 16905
intro 16906
dne 16907
mp 16629 16902 16908
intro 16909
mp 15719 4718 4718
intro 16911
intro 16912
mp 16631 4718 16913
intro 16914
dne 16915
mp 15719 16910 16916
intro 16917
mp 16632 16918 4718
mp 16252 4718 16919
intro 16920
gen 16921
mp 16634 4718 16922
intro 16923
dne 16924
mp 16251 4718 16925
intro 16926
gen 16927
mp 16637 4718 16928
intro 16929
dne 16930
intro 16931
mp 4233 4718 13567
intro 16933
dne 16934
mp 2873 16932 16935
intro 16936
mp 2501 4718 4718
intro 16938
intro 16939
mp 4233 4718 16940
intro 16941
dne 16942
mp 2501 16937 16943
intro 16944
mp 4234 4718 4718
intro 16946
intro 16947
mp 4236 4718 16948
intro 16949
dne 16950
mp 4234 16945 16951
intro 16952
mp 2445 4718 4718
intro 16954
intro 16955
mp 4236 4718 16956
intro 16957
dne 16958
mp 2445 16953 16959
intro 16960
mp 4237 16961 4718
mp 13403 4718 16962
intro 16963
gen 16964
mp 4239 4718 16965
intro 16966
dne 16967
mp 37 4718 16968
intro 16969
gen 16970
mp 4242 4718 16971
intro 16972
dne 16973
intro 16974
intro 16975
gen 16976
gen 16977
gen 16978
gen 16979
gen 16980
gen 16981
mp 4251 16627 16982
intro 16983
imp 6416 2799
imp 6419 2802
imp 16986 89
imp 16985 16987
imp 16988 89
imp 16989 89
imp 6412 16990
imp 16991 89
imp 16992 89
all 16993
imp 16994 89
= 8776 337
imp 16996 89
all 16997
imp 16998 89
imp 16999 191
= 2818 1111
imp 17001 89
all 17002
imp 17003 89
= 2823 2586
imp 11655 2851
imp 17006 89
imp 17007 89
imp 17005 17008
imp 17009 89
imp 17010 89
all 17011
imp 17012 89
imp 17013 89
all 17014
imp 17015 89
imp 17016 89
all 17017
imp 17018 89
imp 17019 89
all 17020
imp 17021 89
imp 17004 17022
imp 17023 89
imp 17000 17024
imp 17025 89
imp 17026 2874
imp 17027 89
imp 17028 89
imp 16995 17029
imp 17030 89
imp 17031 89
all 17032
imp 17033 89
imp 17034 89
all 17035
imp 17036 89
= 7 11524
imp 17038 89
all 17039
imp 17040 89
+ 11529 5
= 2105 17042
imp 17043 89
all 17044
imp 17045 89
imp 17046 89
imp 17041 17047
imp 17048 89
imp 17049 2190
imp 17050 89
imp 17051 89
imp 17037 17052
imp 17053 89
imp 17054 89
all 17055
imp 17056 89
imp 17057 89
all 17058
imp 17059 89
imp 17060 2220
imp 17061 89
imp 17062 89
imp 692 17063
imp 17064 89
imp 17065 89
all 17066
imp 17067 89
imp 17068 89
all 17069
imp 17070 89
imp 4481 17071
all 17072
imp 17073 89
imp 1246 17074
imp 17075 89
imp 17076 89
imp 2076 17077
imp 17078 89
imp 17079 89
all 17080
imp 17081 89
imp 17082 89
all 17083
imp 17084 89
imp 11537 14011
imp 17086 89
imp 17087 89
all 17088
imp 17089 89
imp 17090 89
all 17091
imp 17092 89
imp 17093 2220
imp 17094 89
imp 17095 89
imp 692 17096
imp 17097 89
imp 17098 89
all 17099
imp 17100 89
imp 17101 89
all 17102
imp 17103 89
imp 4481 17104
all 17105
imp 17106 89
imp 4477 17107
imp 17108 89
imp 17109 89
imp 2076 17110
imp 17111 89
imp 17112 89
all 17113
imp 17114 89
imp 17115 89
all 17116
imp 17117 89
= 17 478
imp 17118 17119
imp 17085 17120
= 3311 337
imp 17122 89
all 17123
imp 17124 89
imp 17125 191
= 2818 2105
imp 17127 89
all 17128
imp 17129 89
= 2823 2337
imp 3359 2851
imp 17132 89
imp 17133 89
imp 17131 17134
imp 17135 89
imp 17136 89
all 17137
imp 17138 89
imp 17139 89
all 17140
imp 17141 89
imp 17142 89
all 17143
imp 17144 89
imp 17145 89
all 17146
imp 17147 89
imp 17130 17148
imp 17149 89
imp 17126 17150
imp 17151 89
imp 17152 2874
imp 17153 89
imp 17154 89
imp 8269 17155
imp 17156 89
imp 17157 89
all 17158
imp 17159 89
imp 17160 89
all 17161
imp 17162 89
= 7 11608
imp 17164 89
all 17165
imp 17166 89
+ 11613 5
= 2345 17168
imp 17169 89
all 17170
imp 17171 89
imp 17172 89
imp 17167 17173
imp 17174 89
imp 17175 2190
imp 17176 89
imp 17177 89
imp 17163 17178
imp 17179 89
imp 17180 89
all 17181
imp 17182 89
imp 17183 89
all 17184
imp 17185 89
imp 17186 2220
imp 17187 89
imp 17188 89
imp 692 17189
imp 17190 89
imp 17191 89
all 17192
imp 17193 89
imp 17194 89
all 17195
imp 17196 89
imp 15789 17197
all 17198
imp 17199 89
imp 1082 17200
imp 17201 89
imp 17202 89
imp 2076 17203
imp 17204 89
imp 17205 89
all 17206
imp 17207 89
imp 17208 89
all 17209
imp 17210 89
= 374 301
imp 17212 89
all 17213
imp 17214 89
+ 306 112
= 17 17216
imp 17217 89
all 17218
imp 17219 89
imp 17220 89
imp 17215 17221
imp 17222 89
imp 11621 11571
imp 17224 89
imp 17225 89
all 17226
imp 17227 89
imp 17228 89
all 17229
imp 17230 89
imp 17231 2220
imp 17232 89
imp 17233 89
imp 692 17234
imp 17235 89
imp 17236 89
all 17237
imp 17238 89
imp 17239 89
all 17240
imp 17241 89
imp 15789 17242
all 17243
imp 17244 89
imp 17223 17245
imp 17246 89
imp 17247 89
imp 2076 17248
imp 17249 89
imp 17250 89
all 17251
imp 17252 89
imp 17253 89
all 17254
imp 17255 89
imp 17256 4036
imp 17211 17257
all 17258
= 374 337
imp 17260 89
all 17261
imp 17262 89
imp 3258 2874
imp 17264 89
imp 17265 89
imp 3246 17266
imp 17267 89
imp 17268 89
all 17269
imp 17270 89
imp 17271 89
all 17272
imp 17273 89
imp 2325 2645
imp 17275 89
imp 17276 89
all 17277
imp 17278 89
imp 17279 89
all 17280
imp 17281 89
* 234 1
= 5 17283
imp 17282 17284
imp 17274 17285
imp 17263 17286
all 17287
all 17288
all 17289
= 8776 1148
imp 17291 89
all 17292
imp 17293 89
imp 17294 191
+ 2345 112
= 17296 2586
imp 7163 89
imp 3087 17298
imp 17299 89
imp 17300 89
imp 252 17301
imp 17302 89
imp 17303 89
all 17304
imp 17305 89
imp 17306 89
all 17307
imp 17308 89
imp 17309 1618
imp 17310 89
imp 17311 89
imp 11655 17312
imp 17313 89
imp 17314 89
imp 17297 17315
imp 17316 89
imp 17317 89
all 17318
imp 17319 89
imp 17320 89
all 17321
imp 17322 89
imp 17323 89
all 17324
imp 17325 89
imp 17326 89
all 17327
imp 17328 89
imp 9479 17329
imp 17330 89
imp 17295 17331
imp 17332 89
= 1148 2043
imp 17334 89
all 17335
imp 17336 89
imp 17337 2799
imp 17337 89
imp 17339 2802
imp 17340 89
imp 17338 17341
imp 17342 89
imp 17343 89
imp 17333 17344
imp 17345 89
imp 17346 89
all 17347
imp 17348 89
= 2686 337
imp 17350 89
all 17351
imp 17352 89
imp 17353 191
= 2818 1119
imp 17355 89
all 17356
imp 17357 89
= 2823 2105
imp 2734 2851
imp 17360 89
imp 17361 89
imp 17359 17362
imp 17363 89
imp 17364 89
all 17365
imp 17366 89
imp 17367 89
all 17368
imp 17369 89
imp 17370 89
all 17371
imp 17372 89
imp 17373 89
all 17374
imp 17375 89
imp 17358 17376
imp 17377 89
imp 17354 17378
imp 17379 89
imp 17380 2874
imp 17381 89
imp 17382 89
imp 17349 17383
imp 17384 89
imp 17385 89
all 17386
imp 17387 89
imp 17388 89
all 17389
imp 17390 89
= 7 3737
imp 17392 89
all 17393
imp 17394 89
+ 3742 5
= 1148 17396
imp 17397 89
all 17398
imp 17399 89
imp 17400 89
imp 17395 17401
imp 17402 89
imp 17403 2874
imp 17404 89
imp 17405 89
imp 17391 17406
imp 17407 89
imp 17408 89
all 17409
imp 17410 89
imp 17411 89
all 17412
imp 17413 89
imp 3750 2397
imp 17415 89
imp 17416 89
all 17417
imp 17418 89
imp 17419 89
all 17420
imp 17421 89
= 5 6028
imp 17422 17423
imp 17414 17424
imp 1911 17425
all 17426
all 17427
all 17428
imp 7139 2799
imp 7141 2802
imp 17431 89
imp 17430 17432
imp 17433 89
imp 17434 89
imp 7135 17435
imp 17436 89
imp 17437 89
all 17438
imp 17439 89
= 6318 337
imp 17441 89
all 17442
imp 17443 89
imp 17444 191
= 2818 2345
imp 17446 89
all 17447
imp 17448 89
= 2823 2735
imp 6364 2851
imp 17451 89
imp 17452 89
imp 17450 17453
imp 17454 89
imp 17455 89
all 17456
imp 17457 89
imp 17458 89
all 17459
imp 17460 89
imp 17461 89
all 17462
imp 17463 89
imp 17464 89
all 17465
imp 17466 89
imp 17449 17467
imp 17468 89
imp 17445 17469
imp 17470 89
imp 17471 2874
imp 17472 89
imp 17473 89
imp 17440 17474
imp 17475 89
imp 17476 89
all 17477
imp 17478 89
imp 17479 89
all 17480
imp 17481 89
= 7 11717
imp 17483 89
all 17484
imp 17485 89
+ 11722 5
= 2586 17487
imp 17488 89
all 17489
imp 17490 89
imp 17491 89
imp 17486 17492
imp 17493 89
imp 17494 2190
imp 17495 89
imp 17496 89
imp 17482 17497
imp 17498 89
imp 17499 89
all 17500
imp 17501 89
imp 17502 89
all 17503
imp 17504 89
imp 17505 2220
imp 17506 89
imp 17507 89
imp 692 17508
imp 17509 89
imp 17510 89
all 17511
imp 17512 89
imp 17513 89
all 17514
imp 17515 89
imp 2310 17516
all 17517
imp 17518 89
imp 1425 17519
imp 17520 89
imp 17521 89
imp 2076 17522
imp 17523 89
imp 17524 89
all 17525
imp 17526 89
imp 17527 89
all 17528
imp 17529 89
imp 11730 11679
imp 17531 89
imp 17532 89
all 17533
imp 17534 89
imp 17535 89
all 17536
imp 17537 89
imp 17538 2220
imp 17539 89
imp 17540 89
imp 692 17541
imp 17542 89
imp 17543 89
all 17544
imp 17545 89
imp 17546 89
all 17547
imp 17548 89
imp 2310 17549
all 17550
imp 17551 89
imp 1390 17552
imp 17553 89
imp 17554 89
imp 2076 17555
imp 17556 89
imp 17557 89
all 17558
imp 17559 89
imp 17560 89
all 17561
imp 17562 89
imp 17563 17284
imp 17530 17564
all 17565
all 17566
imp 17429 17567
imp 3492 2874
imp 17569 89
imp 17570 89
imp 3477 17571
imp 17572 89
imp 17573 89
all 17574
imp 17575 89
imp 17576 89
all 17577
imp 17578 89
imp 4076 4036
imp 17579 17580
imp 1911 17581
all 17582
all 17583
all 17584
= 4862 337
imp 17586 89
all 17587
imp 17588 89
imp 17589 191
= 2818 2586
imp 17591 89
all 17592
imp 17593 89
= 2823 2699
imp 4908 2851
imp 17596 89
imp 17597 89
imp 17595 17598
imp 17599 89
imp 17600 89
all 17601
imp 17602 89
imp 17603 89
all 17604
imp 17605 89
imp 17606 89
all 17607
imp 17608 89
imp 17609 89
all 17610
imp 17611 89
imp 17594 17612
imp 17613 89
imp 17590 17614
imp 17615 89
imp 17616 2874
imp 17617 89
imp 17618 89
imp 8327 17619
imp 17620 89
imp 17621 89
all 17622
imp 17623 89
imp 17624 89
all 17625
imp 17626 89
= 7 11991
imp 17628 89
all 17629
imp 17630 89
+ 11996 5
= 2337 17632
imp 17633 89
all 17634
imp 17635 89
imp 17636 89
imp 17631 17637
imp 17638 89
imp 17639 2190
imp 17640 89
imp 17641 89
imp 17627 17642
imp 17643 89
imp 17644 89
all 17645
imp 17646 89
imp 17647 89
all 17648
imp 17649 89
imp 17650 2220
imp 17651 89
imp 17652 89
imp 692 17653
imp 17654 89
imp 17655 89
all 17656
imp 17657 89
imp 17658 89
all 17659
imp 17660 89
imp 2310 17661
all 17662
imp 17663 89
imp 1425 17664
imp 17665 89
imp 17666 89
imp 2076 17667
imp 17668 89
imp 17669 89
all 17670
imp 17671 89
imp 17672 89
all 17673
imp 17674 89
imp 12004 11855
imp 17676 89
imp 17677 89
all 17678
imp 17679 89
imp 17680 89
all 17681
imp 17682 89
imp 17683 2220
imp 17684 89
imp 17685 89
imp 692 17686
imp 17687 89
imp 17688 89
all 17689
imp 17690 89
imp 17691 89
all 17692
imp 17693 89
imp 2310 17694
all 17695
imp 17696 89
imp 1390 17697
imp 17698 89
imp 17699 89
imp 2076 17700
imp 17701 89
imp 17702 89
all 17703
imp 17704 89
imp 17705 89
all 17706
imp 17707 89
imp 17708 4102
imp 17675 17709
all 17710
all 17711
imp 17585 17712
all 17713
= 6318 1035
imp 17715 89
all 17716
imp 17717 89
imp 17718 191
= 3891 2345
imp 17720 89
all 17721
imp 17722 89
= 3896 2735
imp 6364 3924
imp 17725 89
imp 17726 89
imp 17724 17727
imp 17728 89
imp 17729 89
all 17730
imp 17731 89
imp 17732 89
all 17733
imp 17734 89
imp 17735 89
all 17736
imp 17737 89
imp 17738 89
all 17739
imp 17740 89
imp 17723 17741
imp 17742 89
imp 17719 17743
imp 17744 89
imp 17745 3956
imp 17746 89
imp 17747 89
all 17748
imp 17749 89
imp 17750 3995
imp 17751 89
imp 17752 89
all 17753
imp 17754 89
imp 17755 89
all 17756
imp 17757 89
imp 17049 2874
imp 17759 89
imp 17760 89
imp 17758 17761
imp 17762 89
imp 17763 89
all 17764
imp 17765 89
imp 17766 89
all 17767
imp 17768 89
imp 11537 2193
imp 17770 89
imp 17771 89
all 17772
imp 17773 89
imp 17774 89
all 17775
imp 17776 89
imp 17777 4036
imp 17769 17778
imp 1911 17779
all 17780
all 17781
all 17782
= 5527 1111
imp 17784 89
all 17785
imp 17786 89
imp 17787 191
= 3317 2699
imp 17789 89
all 17790
imp 17791 89
= 3322 3324
imp 5573 3398
imp 17794 89
imp 17795 89
imp 17793 17796
imp 17797 89
imp 17798 89
all 17799
imp 17800 89
imp 17801 89
all 17802
imp 17803 89
imp 17804 89
all 17805
imp 17806 89
imp 17807 89
all 17808
imp 17809 89
imp 17792 17810
imp 17811 89
imp 17788 17812
imp 17813 89
imp 17814 3430
imp 17815 89
imp 17816 89
all 17817
imp 17818 89
imp 17819 3469
imp 17820 89
imp 17821 89
all 17822
imp 17823 89
imp 17824 89
all 17825
imp 17826 89
= 7 12156
imp 17828 89
all 17829
imp 17830 89
+ 12161 5
= 2735 17832
imp 17833 89
all 17834
imp 17835 89
imp 17836 89
imp 17831 17837
imp 17838 89
imp 17839 2190
imp 17840 89
imp 17841 89
imp 17827 17842
imp 17843 89
imp 17844 89
all 17845
imp 17846 89
imp 17847 89
all 17848
imp 17849 89
imp 17850 2220
imp 17851 89
imp 17852 89
imp 692 17853
imp 17854 89
imp 17855 89
all 17856
imp 17857 89
imp 17858 89
all 17859
imp 17860 89
imp 2310 17861
all 17862
imp 17863 89
imp 1425 17864
imp 17865 89
imp 17866 89
imp 2076 17867
imp 17868 89
imp 17869 89
all 17870
imp 17871 89
imp 17872 89
all 17873
imp 17874 89
imp 2310 16124
all 17876
imp 17877 89
imp 1390 17878
imp 17879 89
imp 17880 89
imp 2076 17881
imp 17882 89
imp 17883 89
all 17884
imp 17885 89
imp 17886 89
all 17887
imp 17888 89
imp 17889 4102
imp 17875 17890
all 17891
all 17892
imp 17783 17893
all 17894
all 17895
imp 17175 2874
imp 17897 89
imp 17898 89
imp 4003 17899
imp 17900 89
imp 17901 89
all 17902
imp 17903 89
imp 17904 89
all 17905
imp 17906 89
imp 11621 2193
imp 17908 89
imp 17909 89
all 17910
imp 17911 89
imp 17912 89
all 17913
imp 17914 89
imp 17915 4036
imp 17907 17916
imp 1911 17917
all 17918
all 17919
all 17920
= 7 12307
imp 17922 89
all 17923
imp 17924 89
+ 12312 5
= 2699 17926
imp 17927 89
all 17928
imp 17929 89
imp 17930 89
imp 17925 17931
imp 17932 89
imp 17933 2190
imp 17934 89
imp 17935 89
imp 3477 17936
imp 17937 89
imp 17938 89
all 17939
imp 17940 89
imp 17941 89
all 17942
imp 17943 89
imp 17944 2220
imp 17945 89
imp 17946 89
imp 692 17947
imp 17948 89
imp 17949 89
all 17950
imp 17951 89
imp 17952 89
all 17953
imp 17954 89
imp 2310 17955
all 17956
imp 17957 89
imp 1425 17958
imp 17959 89
imp 17960 89
imp 2076 17961
imp 17962 89
imp 17963 89
all 17964
imp 17965 89
imp 17966 89
all 17967
imp 17968 89
imp 2310 12339
all 17970
imp 17971 89
imp 1390 17972
imp 17973 89
imp 17974 89
imp 2076 17975
imp 17976 89
imp 17977 89
all 17978
imp 17979 89
imp 17980 89
all 17981
imp 17982 89
imp 17983 4102
imp 17969 17984
all 17985
all 17986
imp 17921 17987
all 17988
all 17989
all 17990
= 2586 4008
imp 17992 89
all 17993
imp 17994 89
imp 17995 89
imp 4007 17996
imp 17997 89
imp 17998 2874
imp 17999 89
imp 18000 89
imp 4003 18001
imp 18002 89
imp 18003 89
all 18004
imp 18005 89
imp 18006 89
all 18007
imp 18008 89
= 2586 2947
imp 18010 89
all 18011
imp 18012 89
imp 18013 89
imp 2945 18014
imp 18015 89
imp 18016 2193
imp 18017 89
imp 18018 89
all 18019
imp 18020 89
imp 18021 89
all 18022
imp 18023 89
imp 18024 4036
imp 18009 18025
imp 1911 18026
all 18027
all 18028
all 18029
= 3080 3485
imp 18031 89
all 18032
imp 18033 89
imp 18034 89
imp 3483 18035
imp 18036 89
imp 18037 2190
imp 18038 89
imp 18039 89
imp 3477 18040
imp 18041 89
imp 18042 89
all 18043
imp 18044 89
imp 18045 89
all 18046
imp 18047 89
imp 18048 2220
imp 18049 89
imp 18050 89
imp 692 18051
imp 18052 89
imp 18053 89
all 18054
imp 18055 89
imp 18056 89
all 18057
imp 18058 89
imp 2310 18059
all 18060
imp 18061 89
imp 1425 18062
imp 18063 89
imp 18064 89
imp 2076 18065
imp 18066 89
imp 18067 89
all 18068
imp 18069 89
imp 18070 89
all 18071
imp 18072 89
= 3080 4061
imp 18074 89
all 18075
imp 18076 89
imp 18077 89
imp 4060 18078
imp 18079 89
imp 18080 3784
imp 18081 89
imp 18082 89
all 18083
imp 18084 89
imp 18085 89
all 18086
imp 18087 89
imp 18088 2220
imp 18089 89
imp 18090 89
imp 692 18091
imp 18092 89
imp 18093 89
all 18094
imp 18095 89
imp 18096 89
all 18097
imp 18098 89
imp 2310 18099
all 18100
imp 18101 89
imp 1390 18102
imp 18103 89
imp 18104 89
imp 2076 18105
imp 18106 89
imp 18107 89
all 18108
imp 18109 89
imp 18110 89
all 18111
imp 18112 89
imp 18113 4102
imp 18073 18114
all 18115
all 18116
imp 18030 18117
all 18118
all 18119
all 18120
all 18121
spec 4112 337 4718
spec 18122 375 18123
spec 17991 234 18124
spec 17896 127 18125
spec 17714 17 18126
spec 17568 112 18127
imp 4664 12509
= 375 0
imp 4666 18130
imp 18131 89
imp 18129 18132
imp 18133 89
imp 18134 89
imp 4660 18135
imp 18136 89
imp 18137 89
all 18138
imp 18139 89
imp 3592 6305
imp 3594 6307
imp 18142 89
imp 18141 18143
imp 18144 89
imp 18145 89
imp 3588 18146
imp 18147 89
imp 18148 89
all 18149
imp 18150 89
= 2686 298
imp 18152 89
all 18153
imp 18154 89
imp 18155 191
= 3610 1119
imp 18157 89
all 18158
imp 18159 89
= 3615 2105
imp 2734 3643
imp 18162 89
imp 18163 89
imp 18161 18164
imp 18165 89
imp 18166 89
all 18167
imp 18168 89
imp 18169 89
all 18170
imp 18171 89
imp 18172 89
all 18173
imp 18174 89
imp 18175 89
all 18176
imp 18177 89
imp 18160 18178
imp 18179 89
imp 18156 18180
imp 18181 89
imp 18182 2874
imp 18183 89
imp 18184 89
imp 17349 18185
imp 18186 89
imp 18187 89
all 18188
imp 18189 89
imp 18190 89
all 18191
imp 18192 89
= 7 16023
imp 18194 89
all 18195
imp 18196 89
+ 16028 5
= 1148 18198
imp 18199 89
all 18200
imp 18201 89
imp 18202 89
imp 18197 18203
imp 18204 89
imp 18205 16378
imp 18206 89
imp 18207 89
imp 18193 18208
imp 18209 89
imp 18210 89
all 18211
imp 18212 89
imp 18213 89
all 18214
imp 18215 89
= 2326 375
imp 18217 89
all 18218
imp 18219 89
imp 18220 191
= 1104 1035
imp 18222 89
all 18223
imp 18224 89
= 1109 1148
imp 2373 3836
imp 18227 89
imp 18228 89
imp 18226 18229
imp 18230 89
imp 18231 89
all 18232
imp 18233 89
imp 18234 89
all 18235
imp 18236 89
imp 18237 89
all 18238
imp 18239 89
imp 18240 89
all 18241
imp 18242 89
imp 18225 18243
imp 18244 89
imp 18221 18245
imp 18246 89
imp 18247 2190
imp 18248 89
imp 18249 89
imp 16036 18250
imp 18251 89
imp 18252 89
all 18253
imp 18254 89
imp 18255 89
all 18256
imp 18257 89
= 17 6028
imp 18258 18259
imp 18216 18260
imp 18151 18261
imp 3949 6417
imp 3951 6420
imp 18264 89
imp 18263 18265
imp 18266 89
imp 18267 89
imp 3945 18268
imp 18269 89
imp 18270 89
all 18271
imp 18272 89
= 3067 327
imp 18274 89
all 18275
imp 18276 89
imp 18277 191
= 4606 1148
imp 18279 89
all 18280
imp 18281 89
= 4611 2345
imp 3115 4639
imp 18284 89
imp 18285 89
imp 18283 18286
imp 18287 89
imp 18288 89
all 18289
imp 18290 89
imp 18291 89
all 18292
imp 18293 89
imp 18294 89
all 18295
imp 18296 89
imp 18297 89
all 18298
imp 18299 89
imp 18282 18300
imp 18301 89
imp 18278 18302
imp 18303 89
imp 18304 2874
imp 18305 89
imp 18306 89
imp 3435 18307
imp 18308 89
imp 18309 89
all 18310
imp 18311 89
imp 18312 89
all 18313
imp 18314 89
* 338 1148
s 18316
= 7 18317
imp 18318 89
all 18319
imp 18320 89
* 1 18317
+ 18322 5
= 1111 18323
imp 18324 89
all 18325
imp 18326 89
imp 18327 89
imp 18321 18328
imp 18329 89
imp 18330 2874
imp 18331 89
imp 18332 89
imp 18315 18333
imp 18334 89
imp 18335 89
all 18336
imp 18337 89
imp 18338 89
all 18339
imp 18340 89
= 169 18317
imp 18342 89
all 18343
imp 18344 89
+ 18322 17
= 1111 18346
imp 18347 89
all 18348
imp 18349 89
imp 18350 89
imp 18345 18351
imp 18352 89
imp 3235 2190
imp 18354 89
imp 18355 89
imp 18353 18356
imp 18357 89
imp 18358 89
all 18359
imp 18360 89
imp 18361 89
all 18362
imp 18363 89
= 5 6701
imp 18364 18365
imp 18341 18366
imp 18273 18367
all 18368
imp 2798 4151
imp 2801 4154
imp 18371 89
imp 18370 18372
imp 18373 89
imp 18374 89
imp 2794 18375
imp 18376 89
imp 18377 89
all 18378
imp 18379 89
= 8776 253
imp 18381 89
all 18382
imp 18383 89
imp 18384 191
= 3534 1111
imp 18386 89
all 18387
imp 18388 89
= 3539 2586
imp 11655 3567
imp 18391 89
imp 18392 89
imp 18390 18393
imp 18394 89
imp 18395 89
all 18396
imp 18397 89
imp 18398 89
all 18399
imp 18400 89
imp 18401 89
all 18402
imp 18403 89
imp 18404 89
all 18405
imp 18406 89
imp 18389 18407
imp 18408 89
imp 18385 18409
imp 18410 89
imp 18411 2874
imp 18412 89
imp 18413 89
imp 16995 18414
imp 18415 89
imp 18416 89
all 18417
imp 18418 89
imp 18419 89
all 18420
imp 18421 89
* 299 1111
s 18423
= 7 18424
imp 18425 89
all 18426
imp 18427 89
* 1 18424
+ 18429 5
= 2105 18430
imp 18431 89
all 18432
imp 18433 89
imp 18434 89
imp 18428 18435
imp 18436 89
imp 18437 2874
imp 18438 89
imp 18439 89
imp 18422 18440
imp 18441 89
imp 18442 89
all 18443
imp 18444 89
imp 18445 89
all 18446
imp 18447 89
= 169 18424
imp 18449 89
all 18450
imp 18451 89
+ 18429 17
= 2105 18453
imp 18454 89
all 18455
imp 18456 89
imp 18457 89
imp 18452 18458
imp 18459 89
imp 18182 2190
imp 18461 89
imp 18462 89
imp 18460 18463
imp 18464 89
imp 18465 89
all 18466
imp 18467 89
imp 18468 89
all 18469
imp 18470 89
imp 18471 4196
imp 18448 18472
imp 18380 18473
all 18474
all 18475
imp 3167 4151
imp 3169 4154
imp 18478 89
imp 18477 18479
imp 18480 89
imp 18481 89
imp 3163 18482
imp 18483 89
imp 18484 89
all 18485
imp 18486 89
= 3311 298
imp 18488 89
all 18489
imp 18490 89
imp 18491 191
= 3610 2105
imp 18493 89
all 18494
imp 18495 89
= 3615 2337
imp 3359 3643
imp 18498 89
imp 18499 89
imp 18497 18500
imp 18501 89
imp 18502 89
all 18503
imp 18504 89
imp 18505 89
all 18506
imp 18507 89
imp 18508 89
all 18509
imp 18510 89
imp 18511 89
all 18512
imp 18513 89
imp 18496 18514
imp 18515 89
imp 18492 18516
imp 18517 89
imp 18518 2874
imp 18519 89
imp 18520 89
imp 8269 18521
imp 18522 89
imp 18523 89
all 18524
imp 18525 89
imp 18526 89
all 18527
imp 18528 89
* 376 2105
s 18530
= 7 18531
imp 18532 89
all 18533
imp 18534 89
* 1 18531
+ 18536 5
= 2345 18537
imp 18538 89
all 18539
imp 18540 89
imp 18541 89
imp 18535 18542
imp 18543 89
imp 18544 2874
imp 18545 89
imp 18546 89
imp 18529 18547
imp 18548 89
imp 18549 89
all 18550
imp 18551 89
imp 18552 89
all 18553
imp 18554 89
= 169 18531
imp 18556 89
all 18557
imp 18558 89
+ 18536 17
= 2345 18560
imp 18561 89
all 18562
imp 18563 89
imp 18564 89
imp 18559 18565
imp 18566 89
= 3067 375
imp 18568 89
all 18569
imp 18570 89
imp 18571 191
= 1104 1148
imp 18573 89
all 18574
imp 18575 89
= 1109 2345
imp 3115 3836
imp 18578 89
imp 18579 89
imp 18577 18580
imp 18581 89
imp 18582 89
all 18583
imp 18584 89
imp 18585 89
all 18586
imp 18587 89
imp 18588 89
all 18589
imp 18590 89
imp 18591 89
all 18592
imp 18593 89
imp 18576 18594
imp 18595 89
imp 18572 18596
imp 18597 89
imp 18598 2190
imp 18599 89
imp 18600 89
imp 18567 18601
imp 18602 89
imp 18603 89
all 18604
imp 18605 89
imp 18606 89
all 18607
imp 18608 89
imp 18609 4196
imp 18555 18610
imp 18487 18611
all 18612
all 18613
all 18614
= 8776 375
imp 18616 89
all 18617
imp 18618 89
imp 18619 191
= 1104 1111
imp 18621 89
all 18622
imp 18623 89
= 1109 2586
imp 11655 3836
imp 18626 89
imp 18627 89
imp 18625 18628
imp 18629 89
imp 18630 89
all 18631
imp 18632 89
imp 18633 89
all 18634
imp 18635 89
imp 18636 89
all 18637
imp 18638 89
imp 18639 89
all 18640
imp 18641 89
imp 18624 18642
imp 18643 89
imp 18620 18644
imp 18645 89
imp 18646 4159
imp 18647 89
imp 18648 89
all 18649
imp 18650 89
= 4983 253
imp 18652 89
all 18653
imp 18654 89
imp 18655 191
= 3534 2337
imp 18657 89
all 18658
imp 18659 89
= 3539 3080
imp 5030 3567
imp 18662 89
imp 18663 89
imp 18661 18664
imp 18665 89
imp 18666 89
all 18667
imp 18668 89
imp 18669 89
all 18670
imp 18671 89
imp 18672 89
all 18673
imp 18674 89
imp 18675 89
all 18676
imp 18677 89
imp 18660 18678
imp 18679 89
imp 18656 18680
imp 18681 89
imp 18682 3599
imp 18683 89
imp 18684 89
all 18685
imp 18686 89
imp 18687 3667
imp 18688 89
imp 18689 89
all 18690
imp 18691 89
imp 18692 89
all 18693
imp 18694 89
* 376 2345
s 18696
= 7 18697
imp 18698 89
all 18699
imp 18700 89
* 1 18697
+ 18702 5
= 2586 18703
imp 18704 89
all 18705
imp 18706 89
imp 18707 89
imp 18701 18708
imp 18709 89
imp 18710 2874
imp 18711 89
imp 18712 89
imp 18695 18713
imp 18714 89
imp 18715 89
all 18716
imp 18717 89
imp 18718 89
all 18719
imp 18720 89
= 169 18697
imp 18722 89
all 18723
imp 18724 89
+ 18702 17
= 2586 18726
imp 18727 89
all 18728
imp 18729 89
imp 18730 89
imp 18725 18731
imp 18732 89
imp 18733 3860
imp 18734 89
imp 18735 89
all 18736
imp 18737 89
imp 18738 89
all 18739
imp 18740 89
imp 18741 4196
imp 18721 18742
imp 18651 18743
all 18744
all 18745
all 18746
all 18747
* 376 2586
s 18749
= 7 18750
imp 18751 89
all 18752
imp 18753 89
* 1 18750
+ 18755 5
= 2337 18756
imp 18757 89
all 18758
imp 18759 89
imp 18760 89
imp 18754 18761
imp 18762 89
imp 18763 2874
imp 18764 89
imp 18765 89
imp 3675 18766
imp 18767 89
imp 18768 89
all 18769
imp 18770 89
imp 18771 89
all 18772
imp 18773 89
= 169 18750
imp 18775 89
all 18776
imp 18777 89
+ 18755 17
= 2337 18779
imp 18780 89
all 18781
imp 18782 89
imp 18783 89
imp 18778 18784
imp 18785 89
imp 18786 3860
imp 18787 89
imp 18788 89
all 18789
imp 18790 89
imp 18791 89
all 18792
imp 18793 89
imp 18794 4196
imp 18774 18795
imp 4164 18796
all 18797
all 18798
all 18799
all 18800
all 18801
= 2735 3683
imp 18803 89
all 18804
imp 18805 89
imp 18806 89
imp 3681 18807
imp 18808 89
imp 18809 2874
imp 18810 89
imp 18811 89
imp 3675 18812
imp 18813 89
imp 18814 89
all 18815
imp 18816 89
imp 18817 89
all 18818
imp 18819 89
= 2735 4180
imp 18821 89
all 18822
imp 18823 89
imp 18824 89
imp 4179 18825
imp 18826 89
imp 18827 3860
imp 18828 89
imp 18829 89
all 18830
imp 18831 89
imp 18832 89
all 18833
imp 18834 89
imp 18835 4196
imp 18820 18836
imp 4164 18837
all 18838
all 18839
all 18840
all 18841
all 18842
all 18843
spec 4206 253 4718
spec 18844 327 18845
spec 18802 298 18846
spec 18748 337 18847
spec 18615 17 18848
spec 18476 234 18849
spec 18369 5 18850
spec 18262 1 18851
mp 18140 18852 4718
mp 17274 18853 4718
mp 17282 18854 4718
intro 18855
intro 18856
intro 18857
gen 18858
gen 18859
gen 18860
mp 17290 18128 18861
spec 17259 5 18862
spec 17121 1 18863
mp 3528 18864 4718
mp 4221 18865 4718
intro 18866
intro 18867
intro 18868
gen 18869
gen 18870
gen 18871
gen 18872
gen 18873
gen 18874
gen 18875
gen 18876
mp 4232 16984 18877
intro 18878
= 17 148
= 112 146
* 234 112
= 127 18882
= 234 5991
* 1511 1119
s 18885
= 169 18886
imp 18887 89
all 18888
imp 18889 89
* 1 18886
+ 18891 17
= 1148 18892
imp 18893 89
all 18894
imp 18895 89
imp 18896 89
imp 18890 18897
imp 18898 89
= 375 59
imp 18900 89
imp 3588 18901
imp 18902 89
imp 18903 89
imp 18899 18904
imp 18905 89
imp 18906 89
all 18907
imp 18908 89
imp 18909 89
all 18910
= 375 5993
= 337 10641
* 234 127
= 6016 1
* 572 127
* 16638 234
= 18917 1
* 7070 5
* 327 5
* 18920 17
= 18921 1
= 1 69
= 1 337
refl 375
law 18925
subst 18924 375 59 4718 18926
subst 18923 59 375 18927 16881
subst 10646 375 59 18928 10759
* 5 298
* 1 18930
* 327 69
= 1 18932
= 18932 1
* 298 64
* 5 17
* 327 18936
= 18937 1
* 1 9179
* 327 17
* 5 18940
= 18941 59
* 1 327
= 8396 18943
spec 66 298 4718
spec 18944 5 18945
refl 18939
law 18947
subst 18942 9179 18930 18946 18948
* 1 298
* 18950 5
* 5 327
* 18952 1
* 5 8396
= 18953 18954
spec 86 1 4718
spec 85 298 18956
spec 18955 5 18957
* 1 17
= 18921 18959
spec 18944 1 18945
refl 18919
law 18962
subst 18960 7070 18950 18961 18963
= 1 18921
* 18920 1
* 327 59
= 18966 18967
* 253 5
* 18969 1
* 253 59
= 18970 18971
all 18972
spec 86 298 4718
spec 18973 1 18974
spec 18968 5 18975
subst 18965 18919 18935 18976 18963
subst 18938 18919 18951 18964 18977
subst 18938 18951 18939 18958 18978
subst 18938 18939 18931 18949 18979
= 18932 8396
= 70 18959
spec 66 5 4718
spec 18982 1 18983
refl 9181
law 18985
subst 18981 59 64 18984 18986
subst 18934 18935 18931 18980 18987
subst 18933 9181 18931 18988 18986
* 18952 17
= 18990 1
subst 18991 18939 18931 18949 18958
subst 18922 18951 18931 18992 18964
subst 18922 18931 9181 18989 18993
subst 18922 9181 10641 18929 18994
* 16641 234
= 18996 18921
imp 2798 6770
imp 2801 6773
imp 18999 89
imp 18998 19000
imp 19001 89
imp 19002 89
imp 2794 19003
imp 19004 89
imp 19005 89
all 19006
imp 19007 89
imp 2798 13404
imp 2801 1102
imp 19010 89
imp 19009 19011
imp 19012 89
imp 19013 89
imp 2794 19014
imp 19015 89
imp 19016 89
all 19017
imp 19018 89
= 234 1
imp 3167 19020
= 234 0
imp 3169 19022
imp 19023 89
imp 19021 19024
imp 19025 89
imp 19026 89
imp 3163 19027
imp 19028 89
imp 19029 89
all 19030
imp 19031 89
imp 3167 104
imp 3169 1461
imp 19034 89
imp 19033 19035
imp 19036 89
imp 19037 89
imp 3163 19038
imp 19039 89
imp 19040 89
all 19041
imp 19042 89
imp 19043 13404
imp 19032 19044
imp 17337 104
imp 17339 1461
imp 19047 89
imp 19046 19048
imp 19049 89
imp 19050 89
imp 17333 19051
imp 19052 89
imp 19053 89
all 19054
imp 19055 89
imp 19056 104
imp 17349 19057
all 19058
= 3311 127
imp 19060 89
all 19061
imp 19062 89
imp 19063 191
= 128 2105
imp 19065 89
all 19066
imp 19067 89
= 1467 2337
imp 3359 2267
imp 19070 89
imp 19071 89
imp 19069 19072
imp 19073 89
imp 19074 89
all 19075
imp 19076 89
imp 19077 89
all 19078
imp 19079 89
imp 19080 89
all 19081
imp 19082 89
imp 19083 89
all 19084
imp 19085 89
imp 19068 19086
imp 19087 89
imp 19064 19088
imp 19089 89
imp 19090 4124
imp 19091 89
imp 19092 89
all 19093
imp 19094 89
imp 19090 4135
imp 19096 89
imp 19097 89
all 19098
imp 19099 89
imp 19100 104
imp 19095 19101
all 19102
all 19103
spec 4145 1035 4718
spec 19104 253 19105
spec 19059 112 19106
spec 19045 298 19107
mp 19019 19108 4718
mp 19008 19109 4718
subst 9448 112 298 19110 9671
* 8396 234
= 19112 18921
imp 3532 2802
imp 3564 16761
imp 19115 89
imp 19116 89
imp 2373 19117
imp 19118 89
imp 19119 89
imp 3540 19120
imp 19121 89
imp 19122 89
all 19123
imp 19124 89
imp 19125 89
all 19126
imp 19127 89
imp 19128 89
all 19129
imp 19130 89
imp 19131 89
all 19132
imp 19133 89
imp 3538 19134
imp 19135 89
imp 19114 19136
imp 19137 89
imp 3889 4154
imp 3921 16792
imp 19140 89
imp 19141 89
imp 3214 19142
imp 19143 89
imp 19144 89
imp 3897 19145
imp 19146 89
imp 19147 89
all 19148
imp 19149 89
imp 19150 89
all 19151
imp 19152 89
imp 19153 89
all 19154
imp 19155 89
imp 19156 89
all 19157
imp 19158 89
imp 3895 19159
imp 19160 89
imp 19139 19161
imp 19162 89
imp 3945 4151
imp 19163 19164
imp 2690 1461
imp 2770 1544
imp 19167 89
imp 19168 89
imp 2734 19169
imp 19170 89
imp 19171 89
imp 2698 19172
imp 19173 89
imp 19174 89
all 19175
imp 19176 89
imp 19177 89
all 19178
imp 19179 89
imp 19180 89
all 19181
imp 19182 89
imp 19183 89
all 19184
imp 19185 89
imp 2696 19186
imp 19187 89
imp 19166 19188
imp 19189 89
imp 2794 104
imp 19190 19191
all 19192
= 3067 112
imp 19194 89
all 19195
imp 19196 89
imp 19197 1461
= 113 1148
imp 19199 89
all 19200
imp 19201 89
= 1771 2345
imp 3115 1823
imp 19204 89
imp 19205 89
imp 19203 19206
imp 19207 89
imp 19208 89
all 19209
imp 19210 89
imp 19211 89
all 19212
imp 19213 89
imp 19214 89
all 19215
imp 19216 89
imp 19217 89
all 19218
imp 19219 89
imp 19202 19220
imp 19221 89
imp 19198 19222
imp 19223 89
imp 19197 191
imp 3115 1848
imp 19226 89
imp 19227 89
imp 19203 19228
imp 19229 89
imp 19230 89
all 19231
imp 19232 89
imp 19233 89
all 19234
imp 19235 89
imp 19236 89
all 19237
imp 19238 89
imp 19239 89
all 19240
imp 19241 89
imp 19202 19242
imp 19243 89
imp 19225 19244
imp 19245 89
imp 19246 104
imp 19224 19247
all 19248
all 19249
spec 1874 253 4718
spec 19250 327 19251
spec 19193 17 19252
spec 19165 1 19253
mp 19138 19254 4718
mp 3588 19255 4718
subst 16376 17 1 19256 16519
= 18966 18921
= 297 18886
imp 19259 89
all 19260
imp 19261 89
+ 18891 234
= 1148 19263
imp 19264 89
all 19265
imp 19266 89
imp 19267 89
imp 19262 19268
imp 19269 89
* 1476 1148
s 19271
= 2446 19272
imp 19273 89
all 19274
imp 19275 89
* 1 19272
+ 19277 375
= 1111 19278
imp 19279 89
all 19280
imp 19281 89
imp 19282 89
imp 19276 19283
imp 19284 89
= 7 19272
imp 19286 89
all 19287
imp 19288 89
+ 19277 5
= 1111 19290
imp 19291 89
all 19292
imp 19293 89
imp 19294 89
imp 19289 19295
imp 19296 89
imp 19297 19020
imp 19285 19298
* 1157 1111
s 19300
= 169 19301
imp 19302 89
all 19303
imp 19304 89
* 1 19301
+ 19306 17
= 2105 19307
imp 19308 89
all 19309
imp 19310 89
imp 19311 89
imp 19305 19312
imp 19313 89
= 7 19301
imp 19315 89
all 19316
imp 19317 89
+ 19306 5
= 2105 19319
imp 19320 89
all 19321
imp 19322 89
imp 19323 89
imp 19318 19324
imp 19325 89
imp 19326 104
imp 19314 19327
all 19328
* 373 2105
s 19330
= 169 19331
imp 19332 89
all 19333
imp 19334 89
* 1 19331
+ 19336 17
= 2345 19337
imp 19338 89
all 19339
imp 19340 89
imp 19341 89
imp 19335 19342
imp 19343 89
= 7 19331
imp 19345 89
all 19346
imp 19347 89
+ 19336 5
= 2345 19349
imp 19350 89
all 19351
imp 19352 89
imp 19353 89
imp 19348 19354
imp 19355 89
imp 19356 104
imp 19344 19357
all 19358
all 19359
= 2586 685
imp 19361 89
all 19362
imp 19363 89
imp 19364 89
imp 683 19365
imp 19366 89
= 2586 835
imp 19368 89
all 19369
imp 19370 89
imp 19371 89
imp 834 19372
imp 19373 89
imp 19374 104
imp 19367 19375
all 19376
all 19377
all 19378
spec 848 1119 4718
spec 19379 1156 19380
spec 19360 327 19381
spec 19329 127 19382
spec 19299 5 19383
mp 19270 19384 4718
mp 18899 19385 4718
subst 16254 127 5 19386 16256
subst 19258 5 127 19387 18963
subst 19113 1 17 19257 19388
subst 18997 298 112 19111 19389
subst 18918 18919 10641 18995 19390
* 1 234
= 19392 18917
= 1 375
refl 234
law 19395
subst 19394 234 572 4718 19396
refl 18916
law 19398
subst 19393 572 234 19397 19399
subst 18915 18916 10641 19391 19400
subst 6417 18914 10641 19401 4718
intro 19402
mp 18900 4718 4718
intro 19404
intro 19405
mp 18902 4718 19406
intro 19407
dne 19408
mp 18900 19403 19409
intro 19410
mp 3588 4718 4718
intro 19412
intro 19413
mp 18902 4718 19414
intro 19415
dne 19416
mp 3588 19411 19417
intro 19418
mp 18903 4718 4718
intro 19420
intro 19421
mp 18905 4718 19422
intro 19423
dne 19424
mp 18903 19419 19425
intro 19426
mp 18899 4718 4718
intro 19428
intro 19429
mp 18905 4718 19430
intro 19431
dne 19432
mp 18899 19427 19433
intro 19434
mp 18906 19435 4718
mp 18913 4718 19436
intro 19437
gen 19438
mp 18908 4718 19439
intro 19440
dne 19441
mp 18912 4718 19442
intro 19443
gen 19444
mp 18911 4718 19445
intro 19446
dne 19447
intro 19448
mp 3665 4718 13567
intro 19450
dne 19451
mp 2873 19449 19452
intro 19453
mp 3664 4718 4718
intro 19455
intro 19456
mp 3665 4718 19457
intro 19458
dne 19459
mp 3664 19454 19460
intro 19461
mp 3666 4718 4718
intro 19463
intro 19464
mp 3668 4718 19465
intro 19466
dne 19467
mp 3666 19462 19468
intro 19469
mp 3604 4718 4718
intro 19471
intro 19472
mp 3668 4718 19473
intro 19474
dne 19475
mp 3604 19470 19476
intro 19477
mp 3669 19478 4718
mp 18884 4718 19479
intro 19480
gen 19481
mp 3671 4718 19482
intro 19483
dne 19484
mp 18883 4718 19485
intro 19486
gen 19487
mp 3674 4718 19488
intro 19489
dne 19490
intro 19491
mp 4165 4718 13567
intro 19493
dne 19494
mp 2873 19492 19495
intro 19496
mp 3690 4718 4718
intro 19498
intro 19499
mp 4165 4718 19500
intro 19501
dne 19502
mp 3690 19497 19503
intro 19504
mp 4166 4718 4718
intro 19506
intro 19507
mp 4168 4718 19508
intro 19509
dne 19510
mp 4166 19505 19511
intro 19512
mp 3675 4718 4718
intro 19514
intro 19515
mp 4168 4718 19516
intro 19517
dne 19518
mp 3675 19513 19519
intro 19520
mp 4169 19521 4718
mp 18881 4718 19522
intro 19523
gen 19524
mp 4171 4718 19525
intro 19526
dne 19527
mp 18880 4718 19528
intro 19529
gen 19530
mp 4174 4718 19531
intro 19532
dne 19533
intro 19534
intro 19535
intro 19536
gen 19537
gen 19538
gen 19539
gen 19540
gen 19541
gen 19542
gen 19543
gen 19544
mp 4207 18879 19545
intro 19546
= 234 2043
imp 19548 89
all 19549
imp 19550 89
imp 19551 2799
imp 19551 89
imp 19553 2802
imp 19554 89
imp 19552 19555
imp 19556 89
imp 19557 89
imp 2501 19558
imp 19559 89
imp 19560 89
all 19561
mp 19553 4718 4718
subst 16376 17 0 19563 16519
subst 13404 0 17 19564 19563
mp 13403 4718 19565
intro 19566
mp 19551 4718 4718
subst 16376 17 1 19568 16519
imp 2450 1461
imp 2164 1544
imp 19571 89
imp 19572 89
imp 2480 19573
imp 19574 89
imp 19575 89
imp 2456 19576
imp 19577 89
imp 19578 89
all 19579
imp 19580 89
imp 19581 89
all 19582
imp 19583 89
imp 19584 89
all 19585
imp 19586 89
imp 19587 89
all 19588
imp 19589 89
imp 2455 19590
imp 19591 89
imp 19570 19592
imp 19593 89
imp 1101 2802
imp 1184 16761
imp 19596 89
imp 19597 89
imp 1147 19598
imp 19599 89
imp 19600 89
imp 1110 19601
imp 19602 89
imp 19603 89
all 19604
imp 19605 89
imp 19606 89
all 19607
imp 19608 89
imp 19609 89
all 19610
imp 19611 89
imp 19612 89
all 19613
imp 19614 89
imp 1108 19615
imp 19616 89
imp 19595 19617
imp 19618 89
imp 3857 2799
imp 19619 19620
imp 15723 1461
imp 2848 1544
imp 19623 89
imp 19624 89
imp 2140 19625
imp 19626 89
imp 19627 89
imp 15729 19628
imp 19629 89
imp 19630 89
all 19631
imp 19632 89
imp 19633 89
all 19634
imp 19635 89
imp 19636 89
all 19637
imp 19638 89
imp 19639 89
all 19640
imp 19641 89
imp 15728 19642
imp 19643 89
imp 19622 19644
imp 19645 89
imp 15750 104
imp 19646 19647
all 19648
= 2955 112
imp 19650 89
all 19651
imp 19652 89
imp 19653 1461
= 113 327
imp 19655 89
all 19656
imp 19657 89
= 1771 1156
imp 3000 1823
imp 19660 89
imp 19661 89
imp 19659 19662
imp 19663 89
imp 19664 89
all 19665
imp 19666 89
imp 19667 89
all 19668
imp 19669 89
imp 19670 89
all 19671
imp 19672 89
imp 19673 89
all 19674
imp 19675 89
imp 19658 19676
imp 19677 89
imp 19654 19678
imp 19679 89
imp 19653 191
imp 3000 1848
imp 19682 89
imp 19683 89
imp 19659 19684
imp 19685 89
imp 19686 89
all 19687
imp 19688 89
imp 19689 89
all 19690
imp 19691 89
imp 19692 89
all 19693
imp 19694 89
imp 19695 89
all 19696
imp 19697 89
imp 19658 19698
imp 19699 89
imp 19681 19700
imp 19701 89
imp 19702 104
imp 19680 19703
all 19704
all 19705
spec 1874 234 4718
spec 19706 127 19707
spec 19649 5 19708
spec 19621 1 19709
mp 19594 19710 4718
mp 2501 19711 4718
subst 2799 1 17 19569 19712
subst 13404 5 17 19713 19568
mp 13403 4718 19714
intro 19715
mp 19553 19567 19716
intro 19717
dne 19718
intro 19719
mp 19554 4718 4718
intro 19721
intro 19722
mp 19556 4718 19723
intro 19724
dne 19725
mp 19554 19720 19726
intro 19727
mp 19552 4718 4718
intro 19729
intro 19730
mp 19556 4718 19731
intro 19732
dne 19733
mp 19552 19728 19734
intro 19735
mp 19557 4718 4718
intro 19737
intro 19738
mp 19559 4718 19739
intro 19740
dne 19741
mp 19557 19736 19742
intro 19743
mp 19559 4718 16940
intro 19745
dne 19746
mp 2501 19744 19747
intro 19748
mp 19560 19749 4718
mp 13403 4718 19750
intro 19751
gen 19752
mp 19562 4718 19753
intro 19754
dne 19755
intro 19756
mp 4120 4718 4718
intro 19758
intro 19759
mp 4122 4718 19760
intro 19761
dne 19762
mp 4120 19757 19763
intro 19764
mp 4118 4718 4718
intro 19766
intro 19767
mp 4122 4718 19768
intro 19769
dne 19770
mp 4118 19765 19771
intro 19772
mp 4123 4718 4718
intro 19774
intro 19775
mp 4125 4718 19776
intro 19777
dne 19778
mp 4123 19773 19779
intro 19780
mp 4125 4718 15482
intro 19782
dne 19783
mp 2288 19781 19784
intro 19785
mp 4126 19786 4718
mp 37 4718 19787
intro 19788
gen 19789
mp 4128 4718 19790
intro 19791
dne 19792
intro 19793
intro 19794
gen 19795
gen 19796
gen 19797
gen 19798
mp 4146 19547 19799
intro 19800
imp 1982 4038
all 19802
all 19803
all 19804
imp 2533 3514
all 19806
imp 19807 89
imp 13885 19808
imp 19809 89
imp 19810 89
imp 2076 19811
imp 19812 89
imp 19813 89
all 19814
imp 19815 89
imp 19816 89
all 19817
imp 19818 89
imp 2533 4087
all 19820
imp 19821 89
imp 13854 19822
imp 19823 89
imp 19824 89
imp 2076 19825
imp 19826 89
imp 19827 89
all 19828
imp 19829 89
imp 19830 89
all 19831
imp 19832 89
imp 19833 4102
imp 19819 19834
all 19835
all 19836
imp 19805 19837
imp 4107 19838
all 19839
= 2955 337
imp 19841 89
all 19842
imp 19843 89
imp 19844 191
= 2818 327
imp 19846 89
all 19847
imp 19848 89
= 2823 1156
imp 3000 2851
imp 19851 89
imp 19852 89
imp 19850 19853
imp 19854 89
imp 19855 89
all 19856
imp 19857 89
imp 19858 89
all 19859
imp 19860 89
imp 19861 89
all 19862
imp 19863 89
imp 19864 89
all 19865
imp 19866 89
imp 19849 19867
imp 19868 89
imp 19845 19869
imp 19870 89
imp 19871 2874
imp 19872 89
imp 19873 89
imp 3604 19874
imp 19875 89
imp 19876 89
all 19877
imp 19878 89
imp 19879 89
all 19880
imp 19881 89
= 7 2078
imp 19883 89
all 19884
imp 19885 89
+ 2083 5
= 253 19887
imp 19888 89
all 19889
imp 19890 89
imp 19891 89
imp 19886 19892
imp 19893 89
imp 19894 2874
imp 19895 89
imp 19896 89
imp 19882 19897
imp 19898 89
imp 19899 89
all 19900
imp 19901 89
imp 19902 89
all 19903
imp 19904 89
= 1097 234
imp 19906 89
all 19907
imp 19908 89
imp 19909 191
= 2098 337
imp 19911 89
all 19912
imp 19913 89
= 2103 253
imp 1147 2167
imp 19916 89
imp 19917 89
imp 19915 19918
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
imp 19914 19932
imp 19933 89
imp 19910 19934
imp 19935 89
imp 19936 2190
imp 19937 89
imp 19938 89
imp 2091 19939
imp 19940 89
imp 19941 89
all 19942
imp 19943 89
imp 19944 89
all 19945
imp 19946 89
imp 19947 4102
imp 19905 19948
imp 11399 19949
all 19950
all 19951
all 19952
imp 17403 2190
imp 19954 89
imp 19955 89
imp 17391 19956
imp 19957 89
imp 19958 89
all 19959
imp 19960 89
imp 19961 89
all 19962
imp 19963 89
imp 19964 2220
imp 19965 89
imp 19966 89
imp 692 19967
imp 19968 89
imp 19969 89
all 19970
imp 19971 89
imp 19972 89
all 19973
imp 19974 89
imp 1230 19975
all 19976
imp 19977 89
imp 1270 19978
imp 19979 89
imp 19980 89
imp 2076 19981
imp 19982 89
imp 19983 89
all 19984
imp 19985 89
imp 19986 89
all 19987
imp 19988 89
imp 17422 2220
imp 19990 89
imp 19991 89
imp 692 19992
imp 19993 89
imp 19994 89
all 19995
imp 19996 89
imp 19997 89
all 19998
imp 19999 89
imp 1230 20000
all 20001
imp 20002 89
imp 1329 20003
imp 20004 89
imp 20005 89
imp 2076 20006
imp 20007 89
imp 20008 89
all 20009
imp 20010 89
imp 20011 89
all 20012
imp 20013 89
imp 20014 4196
imp 19989 20015
all 20016
all 20017
imp 19953 20018
ind 4107
= 1 148
imp 1230 3514
all 20022
imp 20023 89
imp 1329 20024
imp 20025 89
imp 20026 89
imp 2076 20027
imp 20028 89
imp 20029 89
all 20030
imp 20031 89
imp 20032 89
all 20033
imp 20034 89
imp 20035 191
= 6318 1156
imp 20037 89
all 20038
imp 20039 89
imp 20040 191
= 2692 2345
imp 20042 89
all 20043
imp 20044 89
= 2697 2735
imp 6364 2773
imp 20047 89
imp 20048 89
imp 20046 20049
imp 20050 89
imp 20051 89
all 20052
imp 20053 89
imp 20054 89
all 20055
imp 20056 89
imp 20057 89
all 20058
imp 20059 89
imp 20060 89
all 20061
imp 20062 89
imp 20045 20063
imp 20064 89
imp 20041 20065
imp 20066 89
imp 20067 2807
imp 20068 89
imp 20069 89
all 20070
imp 20071 89
imp 20072 2877
imp 20073 89
imp 20074 89
all 20075
imp 20076 89
imp 20077 89
all 20078
imp 20079 89
imp 20080 17052
imp 20081 89
imp 20082 89
all 20083
imp 20084 89
imp 20085 89
all 20086
imp 20087 89
imp 20088 2220
imp 20089 89
imp 20090 89
imp 692 20091
imp 20092 89
imp 20093 89
all 20094
imp 20095 89
imp 20096 89
all 20097
imp 20098 89
imp 1230 20099
all 20100
imp 20101 89
imp 1329 20102
imp 20103 89
imp 20104 89
imp 2076 20105
imp 20106 89
imp 20107 89
all 20108
imp 20109 89
imp 20110 89
all 20111
imp 20112 89
imp 20113 191
all 20114
imp 2885 17178
imp 20116 89
imp 20117 89
all 20118
imp 20119 89
imp 20120 89
all 20121
imp 20122 89
imp 20123 2220
imp 20124 89
imp 20125 89
imp 692 20126
imp 20127 89
imp 20128 89
all 20129
imp 20130 89
imp 20131 89
all 20132
imp 20133 89
imp 1230 20134
all 20135
imp 20136 89
imp 1329 20137
imp 20138 89
imp 20139 89
imp 2076 20140
imp 20141 89
imp 20142 89
all 20143
imp 20144 89
imp 20145 89
all 20146
imp 20147 89
imp 20148 191
all 20149
all 20150
= 2586 2890
imp 20152 89
all 20153
imp 20154 89
imp 20155 89
imp 2889 20156
imp 20157 89
imp 20158 2190
imp 20159 89
imp 20160 89
imp 2885 20161
imp 20162 89
imp 20163 89
all 20164
imp 20165 89
imp 20166 89
all 20167
imp 20168 89
imp 20169 2220
imp 20170 89
imp 20171 89
imp 692 20172
imp 20173 89
imp 20174 89
all 20175
imp 20176 89
imp 20177 89
all 20178
imp 20179 89
imp 1230 20180
all 20181
imp 20182 89
imp 1329 20183
imp 20184 89
imp 20185 89
imp 2076 20186
imp 20187 89
imp 20188 89
all 20189
imp 20190 89
imp 20191 89
all 20192
imp 20193 89
imp 20194 191
all 20195
all 20196
all 20197
spec 2938 375 4718
spec 20198 234 20199
spec 20151 127 20200
spec 20115 112 20201
spec 20036 5 20202
mp 19989 20203 4718
subst 8303 5 0 20204 8394
= 0 478
imp 1230 4087
all 20207
imp 20208 89
imp 1329 20209
imp 20210 89
imp 20211 89
imp 2076 20212
imp 20213 89
imp 20214 89
all 20215
imp 20216 89
imp 20217 89
all 20218
imp 20219 89
imp 20220 191
imp 11537 3024
imp 20222 89
imp 20223 89
all 20224
imp 20225 89
imp 20226 89
all 20227
imp 20228 89
imp 20229 2220
imp 20230 89
imp 20231 89
imp 692 20232
imp 20233 89
imp 20234 89
all 20235
imp 20236 89
imp 20237 89
all 20238
imp 20239 89
imp 1230 20240
all 20241
imp 20242 89
imp 1329 20243
imp 20244 89
imp 20245 89
imp 2076 20246
imp 20247 89
imp 20248 89
all 20249
imp 20250 89
imp 20251 89
all 20252
imp 20253 89
imp 20254 191
all 20255
= 2345 2947
imp 20257 89
all 20258
imp 20259 89
imp 20260 89
imp 2945 20261
imp 20262 89
imp 20263 3024
imp 20264 89
imp 20265 89
all 20266
imp 20267 89
imp 20268 89
all 20269
imp 20270 89
imp 20271 2220
imp 20272 89
imp 20273 89
imp 692 20274
imp 20275 89
imp 20276 89
all 20277
imp 20278 89
imp 20279 89
all 20280
imp 20281 89
imp 1230 20282
all 20283
imp 20284 89
imp 1329 20285
imp 20286 89
imp 20287 89
imp 2076 20288
imp 20289 89
imp 20290 89
all 20291
imp 20292 89
imp 20293 89
all 20294
imp 20295 89
imp 20296 191
all 20297
all 20298
spec 3061 375 4718
spec 20299 234 20300
spec 20256 112 20301
spec 20221 1 20302
mp 20014 20303 4718
subst 4597 1 0 20304 8527
* 112 0
= 1 20306
* 17 0
mul0 17
law 20309
refl 20308
law 20311
subst 20307 20308 0 20310 20312
subst 20206 0 1 20305 20313
subst 20021 0 5 20205 20314
intro 20315
intro 20316
gen 20317
gen 20318
intro 20319
mp 20019 20020 20320
imp 4481 17197
all 20322
imp 20323 89
imp 353 20324
imp 20325 89
imp 20326 89
imp 2076 20327
imp 20328 89
imp 20329 89
all 20330
imp 20331 89
imp 20332 89
all 20333
imp 20334 89
= 2326 327
imp 20336 89
all 20337
imp 20338 89
imp 20339 191
= 4606 1035
imp 20341 89
all 20342
imp 20343 89
= 4611 1148
imp 2373 4639
imp 20346 89
imp 20347 89
imp 20345 20348
imp 20349 89
imp 20350 89
all 20351
imp 20352 89
imp 20353 89
all 20354
imp 20355 89
imp 20356 89
all 20357
imp 20358 89
imp 20359 89
all 20360
imp 20361 89
imp 20344 20362
imp 20363 89
imp 20340 20364
imp 20365 89
imp 20366 2874
imp 20367 89
imp 20368 89
imp 2812 20369
imp 20370 89
imp 20371 89
all 20372
imp 20373 89
imp 20374 89
all 20375
imp 20376 89
* 338 1035
s 20378
= 7 20379
imp 20380 89
all 20381
imp 20382 89
* 1 20379
+ 20384 5
= 1156 20385
imp 20386 89
all 20387
imp 20388 89
imp 20389 89
imp 20383 20390
imp 20391 89
imp 20392 2190
imp 20393 89
imp 20394 89
imp 20377 20395
imp 20396 89
imp 20397 89
all 20398
imp 20399 89
imp 20400 89
all 20401
imp 20402 89
imp 20403 14386
imp 20404 89
imp 20405 89
imp 20335 20406
imp 20407 89
imp 20408 89
all 20409
imp 20410 89
imp 20411 89
all 20412
imp 4333 17071
all 20414
imp 20415 89
imp 4329 20416
imp 20417 89
imp 20418 89
imp 2076 20419
imp 20420 89
imp 20421 89
all 20422
imp 20423 89
imp 20424 89
all 20425
imp 20426 89
imp 15789 17516
all 20428
imp 20429 89
imp 1082 20430
imp 20431 89
imp 20432 89
imp 2076 20433
imp 20434 89
imp 20435 89
all 20436
imp 20437 89
imp 20438 89
all 20439
imp 20440 89
= 3180 253
imp 20442 89
all 20443
imp 20444 89
imp 20445 191
= 3534 1156
imp 20447 89
all 20448
imp 20449 89
= 3539 1111
imp 3214 3567
imp 20452 89
imp 20453 89
imp 20451 20454
imp 20455 89
imp 20456 89
all 20457
imp 20458 89
imp 20459 89
all 20460
imp 20461 89
imp 20462 89
all 20463
imp 20464 89
imp 20465 89
all 20466
imp 20467 89
imp 20450 20468
imp 20469 89
imp 20446 20470
imp 20471 89
imp 20472 2874
imp 20473 89
imp 20474 89
imp 3179 20475
imp 20476 89
imp 20477 89
all 20478
imp 20479 89
imp 20480 89
all 20481
imp 20482 89
* 299 1156
s 20484
= 7 20485
imp 20486 89
all 20487
imp 20488 89
* 1 20485
+ 20490 5
= 1119 20491
imp 20492 89
all 20493
imp 20494 89
imp 20495 89
imp 20489 20496
imp 20497 89
imp 20498 2190
imp 20499 89
imp 20500 89
imp 20483 20501
imp 20502 89
imp 20503 89
all 20504
imp 20505 89
imp 20506 89
all 20507
imp 20508 89
imp 20509 3703
imp 20510 89
imp 20511 89
imp 20441 20512
imp 20513 89
imp 20514 89
all 20515
imp 20516 89
imp 20517 89
all 20518
imp 20519 89
imp 20427 20520
imp 3066 17197
all 20522
imp 20523 89
imp 1356 20524
imp 20525 89
imp 20526 89
imp 2076 20527
imp 20528 89
imp 20529 89
all 20530
imp 20531 89
imp 20532 89
all 20533
imp 20534 89
imp 3310 17661
all 20536
imp 20537 89
imp 3306 20538
imp 20539 89
imp 20540 89
imp 2076 20541
imp 20542 89
imp 20543 89
all 20544
imp 20545 89
imp 20546 89
all 20547
imp 20548 89
imp 18205 2190
imp 20550 89
imp 20551 89
imp 18193 20552
imp 20553 89
imp 20554 89
all 20555
imp 20556 89
imp 20557 89
all 20558
imp 20559 89
imp 20560 3703
imp 20561 89
imp 20562 89
imp 20549 20563
imp 20564 89
imp 20565 89
all 20566
imp 20567 89
imp 20568 89
all 20569
imp 20570 89
imp 20535 20571
all 20572
= 4983 1119
imp 20574 89
all 20575
imp 20576 89
imp 20577 191
= 3073 2337
imp 20579 89
all 20580
imp 20581 89
= 3078 3080
imp 5030 3142
imp 20584 89
imp 20585 89
imp 20583 20586
imp 20587 89
imp 20588 89
all 20589
imp 20590 89
imp 20591 89
all 20592
imp 20593 89
imp 20594 89
all 20595
imp 20596 89
imp 20597 89
all 20598
imp 20599 89
imp 20582 20600
imp 20601 89
imp 20578 20602
imp 20603 89
imp 20604 3174
imp 20605 89
imp 20606 89
all 20607
imp 20608 89
imp 20609 3238
imp 20610 89
imp 20611 89
all 20612
imp 20613 89
imp 20614 89
all 20615
imp 20616 89
imp 20617 17497
imp 20618 89
imp 20619 89
all 20620
imp 20621 89
imp 20622 89
all 20623
imp 20624 89
imp 20625 2220
imp 20626 89
imp 20627 89
imp 692 20628
imp 20629 89
imp 20630 89
all 20631
imp 20632 89
imp 20633 89
all 20634
imp 20635 89
imp 3066 20636
all 20637
imp 20638 89
imp 1356 20639
imp 20640 89
imp 20641 89
imp 2076 20642
imp 20643 89
imp 20644 89
all 20645
imp 20646 89
imp 20647 89
all 20648
imp 20649 89
imp 3310 17861
all 20651
imp 20652 89
imp 3306 20653
imp 20654 89
imp 20655 89
imp 2076 20656
imp 20657 89
imp 20658 89
all 20659
imp 20660 89
imp 20661 89
all 20662
imp 20663 89
= 3311 253
imp 20665 89
all 20666
imp 20667 89
imp 20668 191
= 3534 2105
imp 20670 89
all 20671
imp 20672 89
= 3539 2337
imp 3359 3567
imp 20675 89
imp 20676 89
imp 20674 20677
imp 20678 89
imp 20679 89
all 20680
imp 20681 89
imp 20682 89
all 20683
imp 20684 89
imp 20685 89
all 20686
imp 20687 89
imp 20688 89
all 20689
imp 20690 89
imp 20673 20691
imp 20692 89
imp 20669 20693
imp 20694 89
imp 20695 3599
imp 20696 89
imp 20697 89
all 20698
imp 20699 89
imp 20700 3667
imp 20701 89
imp 20702 89
all 20703
imp 20704 89
imp 20705 89
all 20706
imp 20707 89
= 7 12204
imp 20709 89
all 20710
imp 20711 89
+ 12209 5
= 1111 20713
imp 20714 89
all 20715
imp 20716 89
imp 20717 89
imp 20712 20718
imp 20719 89
imp 20720 2190
imp 20721 89
imp 20722 89
imp 20708 20723
imp 20724 89
imp 20725 89
all 20726
imp 20727 89
imp 20728 89
all 20729
imp 20730 89
imp 20731 3703
imp 20732 89
imp 20733 89
imp 20664 20734
imp 20735 89
imp 20736 89
all 20737
imp 20738 89
imp 20739 89
all 20740
imp 20741 89
imp 20650 20742
all 20743
all 20744
imp 3246 17642
imp 20746 89
imp 20747 89
all 20748
imp 20749 89
imp 20750 89
all 20751
imp 20752 89
imp 20753 2220
imp 20754 89
imp 20755 89
imp 692 20756
imp 20757 89
imp 20758 89
all 20759
imp 20760 89
imp 20761 89
all 20762
imp 20763 89
imp 3066 20764
all 20765
imp 20766 89
imp 1356 20767
imp 20768 89
imp 20769 89
imp 2076 20770
imp 20771 89
imp 20772 89
all 20773
imp 20774 89
imp 20775 89
all 20776
imp 20777 89
imp 3310 17955
all 20779
imp 20780 89
imp 3306 20781
imp 20782 89
imp 20783 89
imp 2076 20784
imp 20785 89
imp 20786 89
all 20787
imp 20788 89
imp 20789 89
all 20790
imp 20791 89
= 7 12355
imp 20793 89
all 20794
imp 20795 89
+ 12360 5
= 2105 20797
imp 20798 89
all 20799
imp 20800 89
imp 20801 89
imp 20796 20802
imp 20803 89
imp 20804 2190
imp 20805 89
imp 20806 89
imp 3675 20807
imp 20808 89
imp 20809 89
all 20810
imp 20811 89
imp 20812 89
all 20813
imp 20814 89
imp 20815 3703
imp 20816 89
imp 20817 89
imp 20792 20818
imp 20819 89
imp 20820 89
all 20821
imp 20822 89
imp 20823 89
all 20824
imp 20825 89
imp 20778 20826
all 20827
all 20828
all 20829
= 2735 3251
imp 20831 89
all 20832
imp 20833 89
imp 20834 89
imp 3250 20835
imp 20836 89
imp 20837 2190
imp 20838 89
imp 20839 89
imp 3246 20840
imp 20841 89
imp 20842 89
all 20843
imp 20844 89
imp 20845 89
all 20846
imp 20847 89
imp 20848 2220
imp 20849 89
imp 20850 89
imp 692 20851
imp 20852 89
imp 20853 89
all 20854
imp 20855 89
imp 20856 89
all 20857
imp 20858 89
imp 3066 20859
all 20860
imp 20861 89
imp 1356 20862
imp 20863 89
imp 20864 89
imp 2076 20865
imp 20866 89
imp 20867 89
all 20868
imp 20869 89
imp 20870 89
all 20871
imp 20872 89
imp 3310 18059
all 20874
imp 20875 89
imp 3306 20876
imp 20877 89
imp 20878 89
imp 2076 20879
imp 20880 89
imp 20881 89
all 20882
imp 20883 89
imp 20884 89
all 20885
imp 20886 89
= 2345 3683
imp 20888 89
all 20889
imp 20890 89
imp 20891 89
imp 3681 20892
imp 20893 89
imp 20894 2190
imp 20895 89
imp 20896 89
imp 3675 20897
imp 20898 89
imp 20899 89
all 20900
imp 20901 89
imp 20902 89
all 20903
imp 20904 89
imp 20905 3703
imp 20906 89
imp 20907 89
imp 20887 20908
imp 20909 89
imp 20910 89
all 20911
imp 20912 89
imp 20913 89
all 20914
imp 20915 89
imp 20873 20916
all 20917
all 20918
all 20919
all 20920
spec 3720 337 4718
spec 20921 375 20922
spec 20830 234 20923
spec 20745 127 20924
spec 20573 17 20925
spec 20521 5 20926
mp 19819 20927 4718
* 127 5
= 17 20929
* 234 17
= 112 20931
imp 15848 17694
all 20933
imp 20934 89
imp 1808 20935
imp 20936 89
imp 20937 89
imp 2076 20938
imp 20939 89
imp 20940 89
all 20941
imp 20942 89
imp 20943 89
all 20944
imp 20945 89
= 169 4726
imp 20947 89
all 20948
imp 20949 89
+ 4731 17
= 1148 20951
imp 20952 89
all 20953
imp 20954 89
imp 20955 89
imp 20950 20956
imp 20957 89
imp 20366 2190
imp 20959 89
imp 20960 89
imp 20958 20961
imp 20962 89
imp 20963 89
all 20964
imp 20965 89
imp 20966 89
all 20967
imp 20968 89
imp 20969 15890
imp 20970 89
imp 20971 89
imp 20946 20972
imp 20973 89
imp 20974 89
all 20975
imp 20976 89
imp 20977 89
all 20978
imp 13937 17242
all 20980
imp 20981 89
imp 11104 20982
imp 20983 89
imp 20984 89
imp 2076 20985
imp 20986 89
imp 20987 89
all 20988
imp 20989 89
imp 20990 89
all 20991
imp 20992 89
imp 15118 17549
all 20994
imp 20995 89
imp 15926 20996
imp 20997 89
imp 20998 89
imp 2076 20999
imp 21000 89
imp 21001 89
all 21002
imp 21003 89
imp 21004 89
all 21005
imp 21006 89
imp 12169 12038
imp 21008 89
imp 21009 89
all 21010
imp 21011 89
imp 21012 89
all 21013
imp 21014 89
imp 21015 2220
imp 21016 89
imp 21017 89
imp 692 21018
imp 21019 89
imp 21020 89
all 21021
imp 21022 89
imp 21023 89
all 21024
imp 21025 89
imp 15944 21026
all 21027
imp 21028 89
imp 1526 21029
imp 21030 89
imp 21031 89
imp 2076 21032
imp 21033 89
imp 21034 89
all 21035
imp 21036 89
imp 21037 89
all 21038
imp 21039 89
* 1511 1148
s 21041
= 169 21042
imp 21043 89
all 21044
imp 21045 89
* 1 21042
+ 21047 17
= 1111 21048
imp 21049 89
all 21050
imp 21051 89
imp 21052 89
imp 21046 21053
imp 21054 89
imp 20472 2190
imp 21056 89
imp 21057 89
imp 21055 21058
imp 21059 89
imp 21060 89
all 21061
imp 21062 89
imp 21063 89
all 21064
imp 21065 89
imp 21066 3703
imp 21067 89
imp 21068 89
imp 21040 21069
imp 21070 89
imp 21071 89
all 21072
imp 21073 89
imp 21074 89
all 21075
imp 21076 89
imp 21007 21077
imp 3066 17694
all 21079
imp 21080 89
imp 1356 21081
imp 21082 89
imp 21083 89
imp 2076 21084
imp 21085 89
imp 21086 89
all 21087
imp 21088 89
imp 21089 89
all 21090
imp 21091 89
imp 12320 4932
imp 21093 89
imp 21094 89
all 21095
imp 21096 89
imp 21097 89
all 21098
imp 21099 89
imp 21100 2220
imp 21101 89
imp 21102 89
imp 692 21103
imp 21104 89
imp 21105 89
all 21106
imp 21107 89
imp 21108 89
all 21109
imp 21110 89
imp 3310 21111
all 21112
imp 21113 89
imp 3306 21114
imp 21115 89
imp 21116 89
imp 2076 21117
imp 21118 89
imp 21119 89
all 21120
imp 21121 89
imp 21122 89
all 21123
imp 21124 89
imp 12368 12251
imp 21126 89
imp 21127 89
all 21128
imp 21129 89
imp 21130 89
all 21131
imp 21132 89
imp 21133 3703
imp 21134 89
imp 21135 89
imp 21125 21136
imp 21137 89
imp 21138 89
all 21139
imp 21140 89
imp 21141 89
all 21142
imp 21143 89
imp 21092 21144
all 21145
imp 12169 2645
imp 21147 89
imp 21148 89
all 21149
imp 21150 89
imp 21151 89
all 21152
imp 21153 89
imp 21154 2220
imp 21155 89
imp 21156 89
imp 692 21157
imp 21158 89
imp 21159 89
all 21160
imp 21161 89
imp 21162 89
all 21163
imp 21164 89
imp 3066 21165
all 21166
imp 21167 89
imp 1356 21168
imp 21169 89
imp 21170 89
imp 2076 21171
imp 21172 89
imp 21173 89
all 21174
imp 21175 89
imp 21176 89
all 21177
imp 21178 89
imp 5227 3784
imp 21180 89
imp 21181 89
all 21182
imp 21183 89
imp 21184 89
all 21185
imp 21186 89
imp 21187 2220
imp 21188 89
imp 21189 89
imp 692 21190
imp 21191 89
imp 21192 89
all 21193
imp 21194 89
imp 21195 89
all 21196
imp 21197 89
imp 3310 21198
all 21199
imp 21200 89
imp 3306 21201
imp 21202 89
imp 21203 89
imp 2076 21204
imp 21205 89
imp 21206 89
all 21207
imp 21208 89
imp 21209 89
all 21210
imp 21211 89
imp 18567 3860
imp 21213 89
imp 21214 89
all 21215
imp 21216 89
imp 21217 89
all 21218
imp 21219 89
imp 21220 3703
imp 21221 89
imp 21222 89
imp 21212 21223
imp 21224 89
imp 21225 89
all 21226
imp 21227 89
imp 21228 89
all 21229
imp 21230 89
imp 21179 21231
all 21232
all 21233
= 2699 2567
imp 21235 89
all 21236
imp 21237 89
imp 21238 89
imp 2565 21239
imp 21240 89
imp 21241 2645
imp 21242 89
imp 21243 89
all 21244
imp 21245 89
imp 21246 89
all 21247
imp 21248 89
imp 21249 2220
imp 21250 89
imp 21251 89
imp 692 21252
imp 21253 89
imp 21254 89
all 21255
imp 21256 89
imp 21257 89
all 21258
imp 21259 89
imp 3066 21260
all 21261
imp 21262 89
imp 1356 21263
imp 21264 89
imp 21265 89
imp 2076 21266
imp 21267 89
imp 21268 89
all 21269
imp 21270 89
imp 21271 89
all 21272
imp 21273 89
= 3360 3743
imp 21275 89
all 21276
imp 21277 89
imp 21278 89
imp 3741 21279
imp 21280 89
imp 21281 3784
imp 21282 89
imp 21283 89
all 21284
imp 21285 89
imp 21286 89
all 21287
imp 21288 89
imp 21289 2220
imp 21290 89
imp 21291 89
imp 692 21292
imp 21293 89
imp 21294 89
all 21295
imp 21296 89
imp 21297 89
all 21298
imp 21299 89
imp 3310 21300
all 21301
imp 21302 89
imp 3306 21303
imp 21304 89
imp 21305 89
imp 2076 21306
imp 21307 89
imp 21308 89
all 21309
imp 21310 89
imp 21311 89
all 21312
imp 21313 89
= 2586 3825
imp 21315 89
all 21316
imp 21317 89
imp 21318 89
imp 3823 21319
imp 21320 89
imp 21321 3860
imp 21322 89
imp 21323 89
all 21324
imp 21325 89
imp 21326 89
all 21327
imp 21328 89
imp 21329 3703
imp 21330 89
imp 21331 89
imp 21314 21332
imp 21333 89
imp 21334 89
all 21335
imp 21336 89
imp 21337 89
all 21338
imp 21339 89
imp 21274 21340
all 21341
all 21342
all 21343
spec 3884 327 4718
spec 21344 298 21345
spec 21234 375 21346
spec 21146 127 21347
spec 21078 17 21348
mp 20993 21349 4718
* 375 112
= 127 21351
* 337 127
= 234 21353
= 112 6037
= 17 6701
* 298 234
= 1 21357
subst 19394 234 15031 4718 19396
= 233 7070
* 337 8
+ 6037 6701
* 298 17
+ 21363 9179
= 21364 1
* 5 337
+ 9233 21366
* 298 18
= 1 21368
= 21368 1
* 337 13
+ 5 17
* 298 21372
= 21373 1
+ 6701 6037
+ 9179 21363
= 21376 1
+ 9233 6037
+ 18930 21363
+ 18930 1
= 21379 21380
= 7070 18950
spec 66 337 4718
spec 21382 5 21383
refl 21378
law 21385
subst 21381 6037 21366 21384 21386
+ 1 21363
= 21376 21388
spec 21382 1 21383
refl 21375
law 21391
subst 21389 6701 9233 21390 21392
subst 21377 21378 21367 21387 21393
* 327 8
+ 18920 8396
= 21395 21396
all 21397
spec 74 337 4718
spec 21398 1 21399
spec 9266 5 21400
subst 21374 21375 21367 21394 21401
= 21368 7070
= 25 42
spec 15 5 4718
spec 21404 1 21405
refl 21361
law 21407
subst 21403 8 13 21406 21408
subst 21370 21371 21367 21402 21409
subst 21369 21361 21367 21410 21408
+ 21366 9233
* 17 298
+ 21413 1
+ 1 21413
= 21414 21415
spec 15 21366 4718
spec 21416 9233 21417
+ 21366 6701
+ 21413 9179
= 21420 21414
refl 21419
law 21422
subst 21421 6701 9233 21390 21423
+ 1 9179
= 21364 21425
refl 21362
law 21427
subst 21426 6037 21366 21384 21428
subst 21365 21419 21412 21424 21429
subst 21365 21412 21367 21418 21430
subst 21365 21367 21361 21411 21431
= 14205 21364
subst 9448 112 6037 4718 9671
+ 21363 1
= 21435 21364
subst 16376 17 6701 4718 16519
subst 21436 6701 17 21437 21428
subst 21433 6037 112 21434 21438
subst 16253 21362 21361 21432 21439
refl 15031
law 21441
subst 16253 15031 21361 21440 21442
subst 21360 8 127 16257 21443
subst 21358 15031 234 21359 21444
intro 21445
= 2686 1035
imp 21447 89
all 21448
imp 21449 89
imp 21450 191
= 3891 1119
imp 21452 89
all 21453
imp 21454 89
= 3896 2105
imp 2734 3924
imp 21457 89
imp 21458 89
imp 21456 21459
imp 21460 89
imp 21461 89
all 21462
imp 21463 89
imp 21464 89
all 21465
imp 21466 89
imp 21467 89
all 21468
imp 21469 89
imp 21470 89
all 21471
imp 21472 89
imp 21455 21473
imp 21474 89
imp 21451 21475
imp 21476 89
imp 21477 2874
imp 21478 89
imp 21479 89
imp 17349 21480
imp 21481 89
imp 21482 89
all 21483
imp 21484 89
imp 21485 89
all 21486
imp 21487 89
imp 4739 16378
imp 21489 89
imp 21490 89
imp 21488 21491
imp 21492 89
imp 21493 89
all 21494
imp 21495 89
imp 21496 89
all 21497
imp 21498 89
= 2092 299
imp 21500 89
all 21501
imp 21502 89
= 3067 1156
imp 21504 89
all 21505
imp 21506 89
imp 21507 191
= 2692 1148
imp 21509 89
all 21510
imp 21511 89
= 2697 2345
imp 3115 2773
imp 21514 89
imp 21515 89
imp 21513 21516
imp 21517 89
imp 21518 89
all 21519
imp 21520 89
imp 21521 89
all 21522
imp 21523 89
imp 21524 89
all 21525
imp 21526 89
imp 21527 89
all 21528
imp 21529 89
imp 21512 21530
imp 21531 89
imp 21508 21532
imp 21533 89
imp 21534 2874
imp 21535 89
imp 21536 89
imp 3435 21537
imp 21538 89
imp 21539 89
all 21540
imp 21541 89
imp 21542 89
all 21543
imp 21544 89
= 7 21042
imp 21546 89
all 21547
imp 21548 89
+ 21047 5
= 1111 21550
imp 21551 89
all 21552
imp 21553 89
imp 21554 89
imp 21549 21555
imp 21556 89
imp 21557 16391
imp 21558 89
imp 21559 89
imp 21545 21560
imp 21561 89
imp 21562 89
all 21563
imp 21564 89
imp 21565 89
all 21566
imp 21567 89
= 112 7070
imp 21066 21569
imp 21568 21570
imp 21503 21571
= 2955 1043
imp 21573 89
all 21574
imp 21575 89
= 8776 1119
imp 21577 89
all 21578
imp 21579 89
imp 21580 191
= 3073 1111
imp 21582 89
all 21583
imp 21584 89
= 3078 2586
imp 11655 3142
imp 21587 89
imp 21588 89
imp 21586 21589
imp 21590 89
imp 21591 89
all 21592
imp 21593 89
imp 21594 89
all 21595
imp 21596 89
imp 21597 89
all 21598
imp 21599 89
imp 21600 89
all 21601
imp 21602 89
imp 21585 21603
imp 21604 89
imp 21581 21605
imp 21606 89
imp 21607 2874
imp 21608 89
imp 21609 89
imp 16995 21610
imp 21611 89
imp 21612 89
all 21613
imp 21614 89
imp 21615 89
all 21616
imp 21617 89
* 1476 1111
s 21619
= 7 21620
imp 21621 89
all 21622
imp 21623 89
* 1 21620
+ 21625 5
= 2105 21626
imp 21627 89
all 21628
imp 21629 89
imp 21630 89
imp 21624 21631
imp 21632 89
imp 21633 2874
imp 21634 89
imp 21635 89
imp 21618 21636
imp 21637 89
imp 21638 89
all 21639
imp 21640 89
imp 21641 89
all 21642
imp 21643 89
= 169 21620
imp 21645 89
all 21646
imp 21647 89
+ 21625 17
= 2105 21649
imp 21650 89
all 21651
imp 21652 89
imp 21653 89
imp 21648 21654
imp 21655 89
imp 21477 2190
imp 21657 89
imp 21658 89
imp 21656 21659
imp 21660 89
imp 21661 89
all 21662
imp 21663 89
imp 21664 89
all 21665
imp 21666 89
= 5 8396
imp 21667 21668
imp 21644 21669
imp 21576 21670
all 21671
= 374 1511
imp 21673 89
all 21674
imp 21675 89
imp 17163 17899
imp 21677 89
imp 21678 89
all 21679
imp 21680 89
imp 21681 89
all 21682
imp 21683 89
* 253 1
= 5 21685
imp 17231 21686
imp 21684 21687
imp 21676 21688
all 21689
all 21690
spec 21691 375 4718
spec 21672 17 21692
spec 21572 1 21693
spec 92 376 4718
mp 15334 21694 21695
mp 21499 21696 4718
mp 20969 21697 4718
mp 21356 21446 21698
intro 21699
imp 15848 17661
all 21701
imp 21702 89
imp 16270 21703
imp 21704 89
imp 21705 89
imp 2076 21706
imp 21707 89
imp 21708 89
all 21709
imp 21710 89
imp 21711 89
all 21712
imp 21713 89
= 5527 2735
imp 21715 89
all 21716
imp 21717 89
imp 21718 191
+ 2735 1
= 21720 2699
imp 21721 89
all 21722
imp 21723 89
+ 3360 112
= 21725 3324
= 336 5284
imp 21727 89
all 21728
imp 21729 89
+ 5289 127
= 17 21731
imp 21732 89
all 21733
imp 21734 89
imp 21735 89
imp 21730 21736
imp 21737 89
imp 21738 89
imp 5281 21739
imp 21740 89
imp 21741 89
imp 252 21742
imp 21743 89
imp 21744 89
all 21745
imp 21746 89
imp 21747 89
all 21748
imp 21749 89
imp 21750 1618
imp 21751 89
imp 21752 89
imp 5573 21753
imp 21754 89
imp 21755 89
imp 21726 21756
imp 21757 89
imp 21758 89
all 21759
imp 21760 89
imp 21761 89
all 21762
imp 21763 89
imp 21764 89
all 21765
imp 21766 89
imp 21767 89
all 21768
imp 21769 89
imp 21724 21770
imp 21771 89
imp 21719 21772
imp 21773 89
= 2735 2043
imp 21775 89
all 21776
imp 21777 89
imp 21778 2799
imp 21778 89
imp 21780 2802
imp 21781 89
imp 21779 21782
imp 21783 89
imp 21784 89
imp 21774 21785
imp 21786 89
imp 21787 89
all 21788
imp 21789 89
= 4983 337
imp 21791 89
all 21792
imp 21793 89
imp 21794 191
= 2818 2337
imp 21796 89
all 21797
imp 21798 89
= 2823 3080
imp 5030 2851
imp 21801 89
imp 21802 89
imp 21800 21803
imp 21804 89
imp 21805 89
all 21806
imp 21807 89
imp 21808 89
all 21809
imp 21810 89
imp 21811 89
all 21812
imp 21813 89
imp 21814 89
all 21815
imp 21816 89
imp 21799 21817
imp 21818 89
imp 21795 21819
imp 21820 89
imp 21821 2874
imp 21822 89
imp 21823 89
imp 21790 21824
imp 21825 89
imp 21826 89
all 21827
imp 21828 89
imp 21829 89
all 21830
imp 21831 89
imp 21832 17842
imp 21833 89
imp 21834 89
all 21835
imp 21836 89
imp 21837 89
all 21838
imp 21839 89
imp 21840 2220
imp 21841 89
imp 21842 89
imp 692 21843
imp 21844 89
imp 21845 89
all 21846
imp 21847 89
imp 21848 89
all 21849
imp 21850 89
imp 15944 21851
all 21852
imp 21853 89
imp 16293 21854
imp 21855 89
imp 21856 89
imp 2076 21857
imp 21858 89
imp 21859 89
all 21860
imp 21861 89
imp 21862 89
all 21863
imp 21864 89
imp 16316 21029
imp 21866 89
imp 21867 89
imp 2076 21868
imp 21869 89
imp 21870 89
all 21871
imp 21872 89
imp 21873 89
all 21874
imp 21875 89
= 127 7070
imp 21876 21877
imp 21865 21878
= 5791 2699
imp 21880 89
all 21881
imp 21882 89
imp 21883 191
+ 2699 1
= 21885 3080
imp 21886 89
all 21887
imp 21888 89
+ 3324 112
= 21890 5002
= 336 5548
imp 21892 89
all 21893
imp 21894 89
+ 5553 127
= 17 21896
imp 21897 89
all 21898
imp 21899 89
imp 21900 89
imp 21895 21901
imp 21902 89
imp 21903 89
imp 5545 21904
imp 21905 89
imp 21906 89
imp 252 21907
imp 21908 89
imp 21909 89
all 21910
imp 21911 89
imp 21912 89
all 21913
imp 21914 89
imp 21915 1618
imp 21916 89
imp 21917 89
imp 5837 21918
imp 21919 89
imp 21920 89
imp 21891 21921
imp 21922 89
imp 21923 89
all 21924
imp 21925 89
imp 21926 89
all 21927
imp 21928 89
imp 21929 89
all 21930
imp 21931 89
imp 21932 89
all 21933
imp 21934 89
imp 21889 21935
imp 21936 89
imp 21884 21937
imp 21938 89
= 2699 2043
imp 21940 89
all 21941
imp 21942 89
imp 21943 2799
imp 21943 89
imp 21945 2802
imp 21946 89
imp 21944 21947
imp 21948 89
imp 21949 89
imp 21939 21950
imp 21951 89
imp 21952 89
all 21953
imp 21954 89
= 5263 337
imp 21956 89
all 21957
imp 21958 89
imp 21959 191
= 2818 2735
imp 21961 89
all 21962
imp 21963 89
= 2823 3360
imp 5309 2851
imp 21966 89
imp 21967 89
imp 21965 21968
imp 21969 89
imp 21970 89
all 21971
imp 21972 89
imp 21973 89
all 21974
imp 21975 89
imp 21976 89
all 21977
imp 21978 89
imp 21979 89
all 21980
imp 21981 89
imp 21964 21982
imp 21983 89
imp 21960 21984
imp 21985 89
imp 21986 2874
imp 21987 89
imp 21988 89
imp 21955 21989
imp 21990 89
imp 21991 89
all 21992
imp 21993 89
imp 21994 89
all 21995
imp 21996 89
imp 21997 17936
imp 21998 89
imp 21999 89
all 22000
imp 22001 89
imp 22002 89
all 22003
imp 22004 89
imp 22005 2220
imp 22006 89
imp 22007 89
imp 692 22008
imp 22009 89
imp 22010 89
all 22011
imp 22012 89
imp 22013 89
all 22014
imp 22015 89
imp 11821 22016
all 22017
imp 22018 89
imp 2152 22019
imp 22020 89
imp 22021 89
imp 2076 22022
imp 22023 89
imp 22024 89
all 22025
imp 22026 89
imp 22027 89
all 22028
imp 22029 89
imp 11821 21111
all 22031
imp 22032 89
imp 16355 22033
imp 22034 89
imp 22035 89
imp 2076 22036
imp 22037 89
imp 22038 89
all 22039
imp 22040 89
imp 22041 89
all 22042
imp 22043 89
imp 22044 21668
imp 22030 22045
all 22046
= 374 253
imp 22048 89
all 22049
imp 22050 89
imp 22051 21688
all 22052
all 22053
all 22054
= 336 1476
imp 22056 89
all 22057
imp 22058 89
= 6318 298
imp 22060 89
all 22061
imp 22062 89
imp 22063 191
= 3610 2345
imp 22065 89
all 22066
imp 22067 89
= 3615 2735
imp 6364 3643
imp 22070 89
imp 22071 89
imp 22069 22072
imp 22073 89
imp 22074 89
all 22075
imp 22076 89
imp 22077 89
all 22078
imp 22079 89
imp 22080 89
all 22081
imp 22082 89
imp 22083 89
all 22084
imp 22085 89
imp 22068 22086
imp 22087 89
imp 22064 22088
imp 22089 89
imp 22090 2874
imp 22091 89
imp 22092 89
imp 17440 22093
imp 22094 89
imp 22095 89
all 22096
imp 22097 89
imp 22098 89
all 22099
imp 22100 89
imp 18710 16378
imp 22102 89
imp 22103 89
imp 22101 22104
imp 22105 89
imp 22106 89
all 22107
imp 22108 89
imp 22109 89
all 22110
imp 22111 89
imp 18646 2190
imp 22113 89
imp 22114 89
imp 18733 22115
imp 22116 89
imp 22117 89
all 22118
imp 22119 89
imp 22120 89
all 22121
imp 22122 89
* 1035 1
= 17 22124
imp 22123 22125
imp 22112 22126
imp 22059 22127
= 297 1157
imp 22129 89
all 22130
imp 22131 89
= 4862 327
imp 22133 89
all 22134
imp 22135 89
imp 22136 191
= 4606 2586
imp 22138 89
all 22139
imp 22140 89
= 4611 2699
imp 4908 4639
imp 22143 89
imp 22144 89
imp 22142 22145
imp 22146 89
imp 22147 89
all 22148
imp 22149 89
imp 22150 89
all 22151
imp 22152 89
imp 22153 89
all 22154
imp 22155 89
imp 22156 89
all 22157
imp 22158 89
imp 22141 22159
imp 22160 89
imp 22137 22161
imp 22162 89
imp 22163 2874
imp 22164 89
imp 22165 89
imp 8327 22166
imp 22167 89
imp 22168 89
all 22169
imp 22170 89
imp 22171 89
all 22172
imp 22173 89
* 338 2586
s 22175
= 7 22176
imp 22177 89
all 22178
imp 22179 89
* 1 22176
+ 22181 5
= 2337 22182
imp 22183 89
all 22184
imp 22185 89
imp 22186 89
imp 22180 22187
imp 22188 89
imp 22189 2874
imp 22190 89
imp 22191 89
imp 22174 22192
imp 22193 89
imp 22194 89
all 22195
imp 22196 89
imp 22197 89
all 22198
imp 22199 89
= 169 22176
imp 22201 89
all 22202
imp 22203 89
+ 22181 17
= 2337 22205
imp 22206 89
all 22207
imp 22208 89
imp 22209 89
imp 22204 22210
imp 22211 89
imp 17152 2190
imp 22213 89
imp 22214 89
imp 22212 22215
imp 22216 89
imp 22217 89
all 22218
imp 22219 89
imp 22220 89
all 22221
imp 22222 89
* 1156 1
= 5 22224
imp 22223 22225
imp 22200 22226
imp 22132 22227
all 22228
= 374 1120
imp 22230 89
all 22231
imp 22232 89
imp 17839 2874
imp 22234 89
imp 22235 89
imp 21832 22236
imp 22237 89
imp 22238 89
all 22239
imp 22240 89
imp 22241 89
all 22242
imp 22243 89
= 5 8586
imp 21015 22245
imp 22244 22246
imp 22233 22247
all 22248
all 22249
spec 22250 17 4718
spec 22229 5 22251
spec 22128 1 22252
= 3534 1511
imp 22254 89
all 22255
imp 22256 89
= 336 1035
imp 22258 89
all 22259
imp 22260 89
= 3891 5
imp 22262 89
all 22263
imp 22264 89
= 336 5
imp 22266 89
all 22267
imp 22268 89
imp 22265 22269
imp 22261 22270
= 297 17
imp 22272 89
all 22273
imp 22274 89
= 297 5
imp 22276 89
all 22277
imp 22278 89
imp 108 22279
imp 22275 22280
all 22281
spec 125 168 4718
spec 22282 327 22283
spec 22271 1043 22284
mp 22051 22285 4718
spec 102 327 4718
mp 22257 22286 22287
mp 21676 22253 22288
mp 21684 22289 4718
mp 17231 22290 4718
intro 22291
intro 22292
intro 22293
gen 22294
gen 22295
gen 22296
mp 22055 4718 22297
spec 22047 112 22298
spec 21879 5 22299
mp 21714 22300 4718
mp 20946 22301 4718
mp 21355 21700 22302
intro 22303
mp 20970 4718 16530
intro 22305
dne 22306
mp 15889 22304 22307
intro 22308
mp 20969 4718 4718
intro 22310
intro 22311
mp 20970 4718 22312
intro 22313
dne 22314
mp 20969 22309 22315
intro 22316
mp 20971 4718 4718
intro 22318
intro 22319
mp 20973 4718 22320
intro 22321
dne 22322
mp 20971 22317 22323
intro 22324
mp 20946 4718 4718
intro 22326
intro 22327
mp 20973 4718 22328
intro 22329
dne 22330
mp 20946 22325 22331
intro 22332
mp 20974 22333 4718
mp 21354 4718 22334
intro 22335
gen 22336
mp 20976 4718 22337
intro 22338
dne 22339
mp 21352 4718 22340
intro 22341
gen 22342
mp 20979 21350 22343
intro 22344
dne 22345
intro 22346
mp 20404 4718 15369
intro 22348
dne 22349
mp 14385 22347 22350
intro 22351
mp 20403 4718 4718
intro 22353
intro 22354
mp 20404 4718 22355
intro 22356
dne 22357
mp 20403 22352 22358
intro 22359
mp 20405 4718 4718
intro 22361
intro 22362
mp 20407 4718 22363
intro 22364
dne 22365
mp 20405 22360 22366
intro 22367
mp 20335 4718 4718
intro 22369
intro 22370
mp 20407 4718 22371
intro 22372
dne 22373
mp 20335 22368 22374
intro 22375
mp 20408 22376 4718
mp 20932 4718 22377
intro 22378
gen 22379
mp 20410 4718 22380
intro 22381
dne 22382
mp 20930 4718 22383
intro 22384
gen 22385
mp 20413 20928 22386
intro 22387
dne 22388
intro 22389
intro 22390
gen 22391
gen 22392
intro 22393
intro 22394
gen 22395
mp 19840 20321 22396
gen 22397
gen 22398
gen 22399
gen 22400
gen 22401
mp 4113 19801 22402
intro 22403
imp 15771 89
imp 15829 15890
imp 22406 89
imp 22407 89
imp 15803 22408
imp 22409 89
imp 22410 89
all 22411
imp 22412 89
imp 22413 89
all 22414
imp 22415 89
* 376 112
s 22417
= 169 22418
imp 22419 89
all 22420
imp 22421 89
* 1 22418
+ 22423 17
= 127 22424
imp 22425 89
all 22426
imp 22427 89
imp 22428 89
imp 22422 22429
imp 22430 89
* 4314 112
s 22432
= 2203 22433
imp 22434 89
all 22435
imp 22436 89
* 1 22433
+ 22438 18
= 127 22439
imp 22440 89
all 22441
imp 22442 89
imp 22443 89
imp 22437 22444
imp 22445 89
imp 22446 89
imp 15829 22447
imp 22448 89
imp 22449 89
imp 22431 22450
imp 22451 89
imp 22452 89
all 22453
imp 22454 89
imp 22455 89
all 22456
= 336 335
imp 22458 89
all 22459
imp 22460 89
spec 3722 112 4718
spec 92 373 4718
mp 22461 22462 22463
= 234 8
imp 22465 89
imp 15888 22466
imp 22467 89
imp 22468 89
imp 15862 22469
imp 22470 89
imp 22471 89
all 22472
imp 22473 89
imp 22474 89
all 22475
imp 22476 89
= 375 8
imp 22478 89
imp 15981 22479
imp 22480 89
imp 22481 89
imp 15958 22482
imp 22483 89
imp 22484 89
all 22485
imp 22486 89
imp 22487 89
all 22488
imp 22489 89
imp 1058 15851
imp 22491 89
imp 22492 89
imp 2076 22493
imp 22494 89
imp 22495 89
all 22496
imp 22497 89
imp 22498 89
all 22499
imp 22500 89
= 234 25
imp 22502 89
imp 15888 22503
imp 22504 89
imp 22505 89
imp 22501 22506
imp 22507 89
imp 22508 89
all 22509
imp 22510 89
spec 22488 5 4718
spec 22509 1 4718
= 234 2069
imp 22514 89
all 22515
imp 22516 89
imp 22517 89
imp 2068 22518
imp 22519 89
= 234 4470
imp 22521 89
all 22522
imp 22523 89
imp 22524 89
imp 4469 22525
imp 22526 89
= 298 685
imp 22528 89
all 22529
imp 22530 89
imp 22531 89
imp 683 22532
imp 22533 89
= 298 2212
imp 22535 89
all 22536
imp 22537 89
imp 22538 89
imp 2210 22539
imp 22540 89
imp 22541 89
imp 14019 22542
imp 22543 89
imp 22544 89
imp 22534 22545
imp 22546 89
imp 22547 89
all 22548
imp 22549 89
imp 22550 89
all 22551
imp 22552 89
imp 4481 22553
all 22554
imp 22555 89
imp 22527 22556
imp 22557 89
imp 22558 89
imp 22520 22559
imp 22560 89
imp 22561 89
all 22562
imp 22563 89
spec 15801 112 4718
* 51 112
s 22566
= 456 22567
imp 22568 89
all 22569
imp 22570 89
* 1 22567
+ 22572 0
= 127 22573
imp 22574 89
all 22575
imp 22576 89
imp 22577 89
imp 22571 22578
imp 22579 89
* 373 375
s 22581
= 169 22582
imp 22583 89
all 22584
imp 22585 89
* 1 22582
+ 22587 17
= 337 22588
imp 22589 89
all 22590
imp 22591 89
imp 22592 89
imp 22586 22593
imp 22594 89
* 2204 375
s 22596
= 2203 22597
imp 22598 89
all 22599
imp 22600 89
* 1 22597
+ 22602 18
= 337 22603
imp 22604 89
all 22605
imp 22606 89
imp 22607 89
imp 22601 22608
imp 22609 89
imp 22610 89
imp 3792 22611
imp 22612 89
imp 22613 89
imp 22595 22614
imp 22615 89
imp 22616 89
all 22617
imp 22618 89
imp 22619 89
all 22620
imp 22621 89
imp 3310 22622
all 22623
imp 22624 89
imp 22431 22625
imp 22626 89
imp 22627 89
imp 22580 22628
imp 22629 89
spec 22562 17 4718
mp 22580 4718 4718
mp 22431 4718 4718
* 373 337
s 22634
= 169 22635
imp 22636 89
all 22637
imp 22638 89
* 1 22635
+ 22640 17
= 298 22641
imp 22642 89
all 22643
imp 22644 89
imp 22645 89
imp 22639 22646
imp 22647 89
* 2204 337
s 22649
= 2203 22650
imp 22651 89
all 22652
imp 22653 89
* 1 22650
+ 22655 18
= 298 22656
imp 22657 89
all 22658
imp 22659 89
imp 22660 89
imp 22654 22661
imp 22662 89
imp 22663 89
imp 14019 22664
imp 22665 89
imp 22666 89
imp 22648 22667
imp 22668 89
imp 22669 89
all 22670
imp 22671 89
imp 22672 89
all 22673
imp 22674 89
imp 13937 22675
spec 22676 1 4718
= 2818 338
imp 22678 89
all 22679
imp 22680 89
= 3610 5
imp 22682 89
all 22683
imp 22684 89
imp 22685 186
imp 369 22686
= 374 5
imp 22688 89
all 22689
imp 22690 89
imp 108 22691
imp 1731 22692
all 22693
spec 125 193 4718
spec 22694 375 22695
spec 22687 376 22696
mp 3310 22697 4718
spec 102 375 4718
mp 22681 22698 22699
mp 4333 22677 22700
intro 22701
gen 22702
mp 22624 22633 22703
intro 22704
mp 22627 22632 22705
intro 22706
mp 22630 22631 22707
intro 22708
mp 22564 22565 22709
intro 22710
mp 15803 4718 22711
mp 15829 4718 4718
= 297 22433
imp 22714 89
all 22715
imp 22716 89
+ 22438 234
= 127 22718
imp 22719 89
all 22720
imp 22721 89
imp 22722 89
imp 22717 22723
imp 22724 89
* 11089 127
s 22726
= 2446 22727
imp 22728 89
all 22729
imp 22730 89
* 1 22727
+ 22732 375
= 234 22733
imp 22734 89
all 22735
imp 22736 89
imp 22737 89
imp 22731 22738
imp 22739 89
= 7 22727
imp 22741 89
all 22742
imp 22743 89
+ 22732 5
= 234 22745
imp 22746 89
all 22747
imp 22748 89
imp 22749 89
imp 22744 22750
imp 22751 89
imp 22752 19020
imp 22740 22753
* 11258 234
s 22755
= 169 22756
imp 22757 89
all 22758
imp 22759 89
* 1 22756
+ 22761 17
= 375 22762
imp 22763 89
all 22764
imp 22765 89
imp 22766 89
imp 22760 22767
imp 22768 89
= 7 22756
imp 22770 89
all 22771
imp 22772 89
+ 22761 5
= 375 22774
imp 22775 89
all 22776
imp 22777 89
imp 22778 89
imp 22773 22779
imp 22780 89
imp 22781 104
imp 22769 22782
all 22783
= 7 22582
imp 22785 89
all 22786
imp 22787 89
+ 22587 5
= 337 22789
imp 22790 89
all 22791
imp 22792 89
imp 22793 89
imp 22788 22794
imp 22795 89
imp 22796 104
imp 22595 22797
all 22798
all 22799
= 298 835
imp 22801 89
all 22802
imp 22803 89
imp 22804 89
imp 834 22805
imp 22806 89
imp 22807 104
imp 22534 22808
all 22809
all 22810
all 22811
spec 848 112 4718
spec 22812 17 22813
spec 22800 296 22814
spec 22784 127 22815
spec 22754 8 22816
mp 22725 22817 4718
mp 22446 22818 4718
mp 15889 22713 22819
intro 22820
mp 22407 22712 22821
intro 22822
mp 22410 22513 22823
intro 22824
mp 22511 22512 22825
intro 22826
intro 22827
mp 22446 4718 4718
intro 22829
intro 22830
mp 22448 4718 22831
intro 22832
dne 22833
mp 22446 22828 22834
intro 22835
intro 22713
intro 22837
mp 22448 4718 22838
intro 22839
dne 22840
mp 15829 22836 22841
intro 22842
mp 22449 4718 4718
intro 22844
intro 22845
mp 22451 4718 22846
intro 22847
dne 22848
mp 22449 22843 22849
intro 22850
intro 22633
intro 22852
mp 22451 4718 22853
intro 22854
dne 22855
mp 22431 22851 22856
intro 22857
mp 22452 22858 4718
mp 22490 4718 22859
intro 22860
gen 22861
mp 22454 4718 22862
intro 22863
dne 22864
mp 22477 4718 22865
intro 22866
gen 22867
mp 22457 22464 22868
intro 22869
dne 22870
intro 22871
mp 3723 4718 4718
intro 22873
intro 22874
mp 3725 4718 22875
intro 22876
dne 22877
mp 3723 22872 22878
intro 22879
mp 1356 4718 4718
intro 22881
intro 22882
mp 3725 4718 22883
intro 22884
dne 22885
mp 1356 22880 22886
intro 22887
mp 3726 4718 4718
intro 22889
intro 22890
mp 3728 4718 22891
intro 22892
dne 22893
mp 3726 22888 22894
intro 22895
mp 2076 4718 4718
intro 22897
intro 22898
mp 3728 4718 22899
intro 22900
dne 22901
mp 2076 22896 22902
intro 22903
mp 3729 22904 4718
mp 22416 4718 22905
intro 22906
gen 22907
mp 3731 4718 22908
intro 22909
dne 22910
mp 22405 4718 22911
intro 22912
gen 22913
mp 3734 4718 22914
intro 22915
dne 22916
intro 22917
gen 22918
gen 22919
gen 22920
gen 22921
gen 22922
mp 3885 22404 22923
intro 22924
imp 353 17074
imp 22926 89
imp 22927 89
imp 2076 22928
imp 22929 89
imp 22930 89
all 22931
imp 22932 89
imp 22933 89
all 22934
imp 22935 89
imp 4660 2874
imp 22937 89
imp 22938 89
imp 3961 22939
imp 22940 89
imp 22941 89
all 22942
imp 22943 89
imp 22944 89
all 22945
imp 22946 89
* 338 253
s 22948
= 7 22949
imp 22950 89
all 22951
imp 22952 89
* 1 22949
+ 22954 5
= 1035 22955
imp 22956 89
all 22957
imp 22958 89
imp 22959 89
imp 22953 22960
imp 22961 89
imp 22962 2190
imp 22963 89
imp 22964 89
imp 22947 22965
imp 22966 89
imp 22967 89
all 22968
imp 22969 89
imp 22970 89
all 22971
imp 22972 89
imp 22973 14386
imp 22974 89
imp 22975 89
imp 22936 22976
imp 22977 89
imp 22978 89
all 22979
imp 22980 89
imp 22981 89
all 22982
imp 22983 89
imp 3588 2874
imp 22985 89
imp 22986 89
imp 2812 22987
imp 22988 89
imp 22989 89
all 22990
imp 22991 89
imp 22992 89
all 22993
imp 22994 89
* 299 1035
s 22996
= 7 22997
imp 22998 89
all 22999
imp 23000 89
* 1 22997
+ 23002 5
= 1156 23003
imp 23004 89
all 23005
imp 23006 89
imp 23007 89
imp 23001 23008
imp 23009 89
imp 23010 2190
imp 23011 89
imp 23012 89
imp 22995 23013
imp 23014 89
imp 23015 89
all 23016
imp 23017 89
imp 23018 89
all 23019
imp 23020 89
imp 23021 15890
imp 23022 89
imp 23023 89
imp 17211 23024
imp 23025 89
imp 23026 89
all 23027
imp 23028 89
imp 23029 89
all 23030
imp 23031 89
imp 23021 22447
imp 23033 89
imp 23034 89
imp 22431 23035
imp 23036 89
imp 23037 89
all 23038
imp 23039 89
imp 23040 89
all 23041
spec 3281 112 4718
mp 22461 23043 22463
imp 15848 17516
all 23045
imp 23046 89
imp 1808 23047
imp 23048 89
imp 23049 89
imp 2076 23050
imp 23051 89
imp 23052 89
all 23053
imp 23054 89
imp 23055 89
all 23056
imp 23057 89
imp 3179 16422
imp 23059 89
imp 23060 89
all 23061
imp 23062 89
imp 23063 89
all 23064
imp 23065 89
* 1043 1156
s 23067
= 7 23068
imp 23069 89
all 23070
imp 23071 89
* 1 23068
+ 23073 5
= 1119 23074
imp 23075 89
all 23076
imp 23077 89
imp 23078 89
imp 23072 23079
imp 23080 89
imp 23081 2190
imp 23082 89
imp 23083 89
imp 23066 23084
imp 23085 89
imp 23086 89
all 23087
imp 23088 89
imp 23089 89
all 23090
imp 23091 89
imp 23092 22466
imp 23093 89
imp 23094 89
imp 23058 23095
imp 23096 89
imp 23097 89
all 23098
imp 23099 89
imp 23100 89
all 23101
imp 23102 89
imp 15944 17661
all 23104
imp 23105 89
imp 1526 23106
imp 23107 89
imp 23108 89
imp 2076 23109
imp 23110 89
imp 23111 89
all 23112
imp 23113 89
imp 23114 89
all 23115
imp 23116 89
imp 2794 2874
imp 23118 89
imp 23119 89
imp 17349 23120
imp 23121 89
imp 23122 89
all 23123
imp 23124 89
imp 23125 89
all 23126
imp 23127 89
= 7 18886
imp 23129 89
all 23130
imp 23131 89
+ 18891 5
= 1148 23133
imp 23134 89
all 23135
imp 23136 89
imp 23137 89
imp 23132 23138
imp 23139 89
imp 23140 2190
imp 23141 89
imp 23142 89
imp 23128 23143
imp 23144 89
imp 23145 89
all 23146
imp 23147 89
imp 23148 89
all 23149
imp 23150 89
imp 23151 22479
imp 23152 89
imp 23153 89
imp 23117 23154
imp 23155 89
imp 23156 89
all 23157
imp 23158 89
imp 23159 89
all 23160
imp 23161 89
imp 1058 23047
imp 23163 89
imp 23164 89
imp 2076 23165
imp 23166 89
imp 23167 89
all 23168
imp 23169 89
imp 23170 89
all 23171
imp 23172 89
imp 23092 22503
imp 23174 89
imp 23175 89
imp 23173 23176
imp 23177 89
imp 23178 89
all 23179
imp 23180 89
spec 23160 5 4718
spec 23179 1 4718
imp 17060 22542
imp 23184 89
imp 23185 89
imp 22534 23186
imp 23187 89
imp 23188 89
all 23189
imp 23190 89
imp 23191 89
all 23192
imp 23193 89
imp 4481 23194
all 23195
imp 23196 89
imp 22527 23197
imp 23198 89
imp 23199 89
imp 22520 23200
imp 23201 89
imp 23202 89
all 23203
imp 23204 89
spec 17209 112 4718
imp 3503 22611
imp 23207 89
imp 23208 89
imp 22595 23209
imp 23210 89
imp 23211 89
all 23212
imp 23213 89
imp 23214 89
all 23215
imp 23216 89
imp 3310 23217
all 23218
imp 23219 89
imp 22431 23220
imp 23221 89
imp 23222 89
imp 22580 23223
imp 23224 89
spec 23203 17 4718
imp 17060 22664
imp 23227 89
imp 23228 89
imp 22648 23229
imp 23230 89
imp 23231 89
all 23232
imp 23233 89
imp 23234 89
all 23235
imp 23236 89
imp 13937 23237
spec 23238 1 4718
mp 4333 23239 22700
intro 23240
gen 23241
mp 23219 22633 23242
intro 23243
mp 23222 22632 23244
intro 23245
mp 23225 23226 23246
intro 23247
mp 23205 23206 23248
intro 23249
mp 17211 4718 23250
mp 23021 4718 4718
mp 15889 23252 22819
intro 23253
mp 23023 23251 23254
intro 23255
mp 23026 23183 23256
intro 23257
mp 23181 23182 23258
intro 23259
intro 23260
mp 23033 4718 22831
intro 23262
dne 23263
mp 22446 23261 23264
intro 23265
intro 23252
intro 23267
mp 23033 4718 23268
intro 23269
dne 23270
mp 23021 23266 23271
intro 23272
mp 23034 4718 4718
intro 23274
intro 23275
mp 23036 4718 23276
intro 23277
dne 23278
mp 23034 23273 23279
intro 23280
mp 23036 4718 22853
intro 23282
dne 23283
mp 22431 23281 23284
intro 23285
mp 23037 23286 4718
mp 23162 4718 23287
intro 23288
gen 23289
mp 23039 4718 23290
intro 23291
dne 23292
mp 23103 4718 23293
intro 23294
gen 23295
mp 23042 23044 23296
intro 23297
dne 23298
intro 23299
mp 3282 4718 4718
intro 23301
intro 23302
mp 3284 4718 23303
intro 23304
dne 23305
mp 3282 23300 23306
intro 23307
mp 3284 4718 22883
intro 23309
dne 23310
mp 1356 23308 23311
intro 23312
mp 3285 4718 4718
intro 23314
intro 23315
mp 3287 4718 23316
intro 23317
dne 23318
mp 3285 23313 23319
intro 23320
mp 3287 4718 22899
intro 23322
dne 23323
mp 2076 23321 23324
intro 23325
mp 3288 23326 4718
mp 23032 4718 23327
intro 23328
gen 23329
mp 3290 4718 23330
intro 23331
dne 23332
mp 22984 4718 23333
intro 23334
gen 23335
mp 3293 4718 23336
intro 23337
dne 23338
intro 23339
gen 23340
gen 23341
gen 23342
gen 23343
gen 23344
gen 23345
mp 3721 22925 23346
intro 23347
* 51 17
s 23349
= 336 23350
imp 23351 89
all 23352
imp 23353 89
* 1 23350
+ 23355 127
= 112 23356
imp 23357 89
all 23358
imp 23359 89
imp 23360 89
imp 23354 23361
imp 23362 89
= 7 23350
imp 23364 89
all 23365
imp 23366 89
+ 23355 5
= 112 23368
imp 23369 89
all 23370
imp 23371 89
imp 23372 89
imp 23367 23373
imp 23374 89
imp 23375 4151
imp 23363 23376
= 169 22567
imp 23378 89
all 23379
imp 23380 89
+ 22572 17
= 127 23382
imp 23383 89
all 23384
imp 23385 89
imp 23386 89
imp 23381 23387
imp 23388 89
= 7 22567
imp 23390 89
all 23391
imp 23392 89
+ 22572 5
= 127 23394
imp 23395 89
all 23396
imp 23397 89
imp 23398 89
imp 23393 23399
imp 23400 89
imp 23401 104
imp 23389 23402
all 23403
= 375 685
imp 23405 89
all 23406
imp 23407 89
imp 23408 89
imp 683 23409
imp 23410 89
= 375 835
imp 23412 89
all 23413
imp 23414 89
imp 23415 89
imp 834 23416
imp 23417 89
imp 23418 104
imp 23411 23419
all 23420
all 23421
all 23422
spec 848 5 4718
spec 23423 1 23424
spec 846 0 23425
spec 23404 17 23426
spec 23377 0 23427
mp 1329 23428 4718
mp 2076 23429 4718
intro 23430
mp 3045 4718 4718
intro 23432
intro 23433
mp 3047 4718 23434
intro 23435
dne 23436
mp 3045 23431 23437
intro 23438
mp 1329 4718 4718
intro 23440
intro 23441
mp 3047 4718 23442
intro 23443
dne 23444
mp 1329 23439 23445
intro 23446
mp 3048 4718 4718
intro 23448
intro 23449
mp 3050 4718 23450
intro 23451
dne 23452
mp 3048 23447 23453
intro 23454
mp 3050 4718 22899
intro 23456
dne 23457
mp 2076 23455 23458
intro 23459
mp 3051 23460 4718
mp 2802 4718 23461
intro 23462
gen 23463
mp 3053 4718 23464
intro 23465
dne 23466
mp 1461 4718 23467
intro 23468
gen 23469
mp 3056 4718 23470
intro 23471
dne 23472
intro 23473
gen 23474
gen 23475
gen 23476
gen 23477
mp 3062 23348 23478
intro 23479
mp 2921 4718 4718
intro 23481
intro 23482
mp 2923 4718 23483
intro 23484
dne 23485
mp 2921 23431 23486
intro 23487
mp 2923 4718 23442
intro 23489
dne 23490
mp 1329 23488 23491
intro 23492
mp 2924 4718 4718
intro 23494
intro 23495
mp 2926 4718 23496
intro 23497
dne 23498
mp 2924 23493 23499
intro 23500
mp 2926 4718 22899
intro 23502
dne 23503
mp 2076 23501 23504
intro 23505
mp 2927 23506 4718
mp 2802 4718 23507
intro 23508
gen 23509
mp 2929 4718 23510
intro 23511
dne 23512
mp 1461 4718 23513
intro 23514
gen 23515
mp 2932 4718 23516
intro 23517
dne 23518
intro 23519
gen 23520
gen 23521
gen 23522
gen 23523
gen 23524
mp 2939 23480 23525
intro 23526
imp 3735 89
all 23528
imp 23529 89
imp 2681 23530
all 23531
imp 3057 89
all 23533
imp 23534 89
ind 2681
spec 23533 0 4718
imp 4034 2220
imp 23538 89
imp 23539 89
imp 692 23540
imp 23541 89
imp 23542 89
all 23543
imp 23544 89
imp 23545 89
all 23546
imp 23547 89
imp 1230 23548
all 23549
imp 23550 89
imp 2076 23551
imp 23552 89
imp 23553 89
imp 2076 23554
imp 23555 89
imp 23556 89
all 23557
imp 23558 89
imp 23559 89
all 23560
imp 23561 89
= 1156 2084
imp 23563 89
all 23564
imp 23565 89
imp 23566 89
imp 2082 23567
imp 23568 89
imp 23569 2193
imp 23570 89
imp 23571 89
all 23572
imp 23573 89
imp 23574 89
all 23575
imp 23576 89
imp 23577 2220
imp 23578 89
imp 23579 89
imp 692 23580
imp 23581 89
imp 23582 89
all 23583
imp 23584 89
imp 23585 89
all 23586
imp 23587 89
imp 1230 23588
all 23589
imp 23590 89
imp 2076 23591
imp 23592 89
imp 23593 89
imp 2076 23594
imp 23595 89
imp 23596 89
all 23597
imp 23598 89
imp 23599 89
all 23600
imp 23601 89
all 23602
spec 2247 17 4718
spec 23603 5 23604
spec 23562 1 23605
mp 2245 23537 23606
intro 23607
mp 23535 23536 23608
imp 15547 89
all 23610
imp 23611 89
imp 2512 89
all 23613
* 335 298
s 23615
= 169 23616
imp 23617 89
all 23618
imp 23619 89
* 1 23616
+ 23621 17
= 327 23622
imp 23623 89
all 23624
imp 23625 89
imp 23626 89
imp 23620 23627
imp 23628 89
= 1097 127
imp 23630 89
all 23631
imp 23632 89
imp 23633 191
= 128 337
imp 23635 89
all 23636
imp 23637 89
= 1467 253
imp 1147 2267
imp 23640 89
imp 23641 89
imp 23639 23642
imp 23643 89
imp 23644 89
all 23645
imp 23646 89
imp 23647 89
all 23648
imp 23649 89
imp 23650 89
all 23651
imp 23652 89
imp 23653 89
all 23654
imp 23655 89
imp 23638 23656
imp 23657 89
imp 23634 23658
imp 23659 89
imp 23660 2190
imp 23661 89
imp 23662 89
imp 23629 23663
imp 23664 89
imp 23665 89
all 23666
imp 23667 89
imp 23668 89
all 23669
imp 23670 89
imp 23671 89
all 23672
imp 23673 89
* 335 327
s 23675
= 169 23676
imp 23677 89
all 23678
imp 23679 89
* 1 23676
+ 23681 17
= 253 23682
imp 23683 89
all 23684
imp 23685 89
imp 23686 89
imp 23680 23687
imp 23688 89
imp 23689 2291
imp 23690 89
imp 23691 89
all 23692
imp 23693 89
imp 23694 89
all 23695
imp 23696 89
imp 23697 89
all 23698
imp 23699 89
all 23700
= 1035 2256
imp 23702 89
all 23703
imp 23704 89
imp 23705 89
imp 2254 23706
imp 23707 89
imp 23708 2291
imp 23709 89
imp 23710 89
all 23711
imp 23712 89
imp 23713 89
all 23714
imp 23715 89
imp 23716 89
all 23717
imp 23718 89
all 23719
all 23720
spec 2305 127 4718
spec 23721 112 23722
spec 23701 17 23723
spec 23674 5 23724
imp 15785 89
all 23726
imp 23727 89
spec 23726 8 4718
= 297 378
imp 23730 89
all 23731
imp 23732 89
+ 383 234
= 17 23734
imp 23735 89
all 23736
imp 23737 89
imp 23738 89
imp 23733 23739
imp 23740 89
imp 23741 3806
imp 23742 89
imp 23743 89
imp 2076 23744
imp 23745 89
imp 23746 89
all 23747
imp 23748 89
imp 23749 89
all 23750
imp 23751 89
s 1033
+ 23753 1
= 23754 4316
imp 23755 89
all 23756
imp 23757 89
+ 4321 1033
= 17 23759
imp 23760 89
all 23761
imp 23762 89
imp 23763 89
imp 23758 23764
imp 23765 89
imp 23766 15774
imp 23767 89
imp 23768 89
imp 2076 23769
imp 23770 89
imp 23771 89
all 23772
imp 23773 89
imp 23774 89
all 23775
imp 23776 89
imp 3868 23777
imp 23752 23778
= 2514 11091
imp 23780 89
all 23781
imp 23782 89
+ 11096 233
= 17 23784
imp 23785 89
all 23786
imp 23787 89
imp 23788 89
imp 23783 23789
imp 23790 89
imp 23791 15903
imp 23792 89
imp 23793 89
imp 2076 23794
imp 23795 89
imp 23796 89
all 23797
imp 23798 89
imp 23799 89
all 23800
imp 23801 89
imp 15761 23802
imp 15704 23803
all 23804
imp 2310 11590
all 23806
imp 23807 89
imp 1425 23808
imp 23809 89
imp 23810 89
imp 2076 23811
imp 23812 89
imp 23813 89
all 23814
imp 23815 89
imp 23816 89
all 23817
imp 23818 89
imp 2533 11590
all 23820
imp 23821 89
imp 2529 23822
imp 23823 89
imp 23824 89
imp 2076 23825
imp 23826 89
imp 23827 89
all 23828
imp 23829 89
imp 23830 89
all 23831
imp 23832 89
imp 3032 23833
imp 23819 23834
all 23835
all 23836
imp 11621 2397
imp 23838 89
imp 23839 89
all 23840
imp 23841 89
imp 23842 89
all 23843
imp 23844 89
imp 23845 2220
imp 23846 89
imp 23847 89
imp 692 23848
imp 23849 89
imp 23850 89
all 23851
imp 23852 89
imp 23853 89
all 23854
imp 23855 89
imp 2310 23856
all 23857
imp 23858 89
imp 1425 23859
imp 23860 89
imp 23861 89
imp 2076 23862
imp 23863 89
imp 23864 89
all 23865
imp 23866 89
imp 23867 89
all 23868
imp 23869 89
imp 2574 2504
imp 23871 89
imp 23872 89
all 23873
imp 23874 89
imp 23875 89
all 23876
imp 23877 89
imp 2533 23856
all 23879
imp 23880 89
imp 2529 23881
imp 23882 89
imp 23883 89
imp 2076 23884
imp 23885 89
imp 23886 89
all 23887
imp 23888 89
imp 23889 89
all 23890
imp 23891 89
imp 23878 23892
imp 23870 23893
all 23894
all 23895
all 23896
= 2586 2318
imp 23898 89
all 23899
imp 23900 89
imp 23901 89
imp 2316 23902
imp 23903 89
imp 23904 2397
imp 23905 89
imp 23906 89
all 23907
imp 23908 89
imp 23909 89
all 23910
imp 23911 89
imp 23912 2220
imp 23913 89
imp 23914 89
imp 692 23915
imp 23916 89
imp 23917 89
all 23918
imp 23919 89
imp 23920 89
all 23921
imp 23922 89
imp 2310 23923
all 23924
imp 23925 89
imp 1425 23926
imp 23927 89
imp 23928 89
imp 2076 23929
imp 23930 89
imp 23931 89
all 23932
imp 23933 89
imp 23934 89
all 23935
imp 23936 89
= 1119 2438
imp 23938 89
all 23939
imp 23940 89
imp 23941 89
imp 2436 23942
imp 23943 89
imp 23944 2504
imp 23945 89
imp 23946 89
all 23947
imp 23948 89
imp 23949 89
all 23950
imp 23951 89
imp 2533 23923
all 23953
imp 23954 89
imp 2529 23955
imp 23956 89
imp 23957 89
imp 2076 23958
imp 23959 89
imp 23960 89
all 23961
imp 23962 89
imp 23963 89
all 23964
imp 23965 89
imp 23952 23966
imp 23937 23967
all 23968
all 23969
all 23970
all 23971
spec 2554 234 4718
spec 23972 127 23973
spec 23897 112 23974
spec 23837 17 23975
spec 23805 5 23976
spec 23779 1 23977
mp 2430 23978 4718
mp 2512 23979 4718
mp 2547 23729 23980
intro 23981
mp 23728 4718 23982
intro 23983
gen 23984
mp 23614 23725 23985
intro 23986
dne 23987
mp 23612 4718 23988
intro 23989
gen 23990
mp 2680 4718 23991
intro 23992
dne 23993
intro 23994
gen 23995
mp 23532 23609 23996
gen 23997
gen 23998
gen 23999
mp 2685 23527 24000
intro 24001
s 1686
+ 24003 1
= 24004 4316
imp 24005 89
all 24006
imp 24007 89
+ 4321 1686
= 17 24009
imp 24010 89
all 24011
imp 24012 89
imp 24013 89
imp 24008 24014
imp 24015 89
imp 24016 15774
imp 24017 89
imp 24018 89
imp 2076 24019
imp 24020 89
imp 24021 89
all 24022
imp 24023 89
imp 24024 89
all 24025
imp 24026 89
s 4827
+ 24028 1
= 24029 11091
imp 24030 89
all 24031
imp 24032 89
+ 11096 4827
= 17 24034
imp 24035 89
all 24036
imp 24037 89
imp 24038 89
imp 24033 24039
imp 24040 89
imp 24041 15903
imp 24042 89
imp 24043 89
imp 2076 24044
imp 24045 89
imp 24046 89
all 24047
imp 24048 89
imp 24049 89
all 24050
imp 24051 89
= 7 604
imp 24053 89
all 24054
imp 24055 89
* 1 604
+ 24057 5
= 375 24058
imp 24059 89
all 24060
imp 24061 89
imp 24062 89
imp 24056 24063
imp 24064 89
imp 24065 272
imp 11085 24066
all 24067
all 24068
imp 24069 89
imp 24041 24070
imp 24071 89
imp 24072 89
all 24073
imp 24074 89
imp 24075 89
all 24076
imp 749 272
imp 11254 24078
all 24079
all 24080
imp 24081 89
imp 15926 24082
imp 24083 89
imp 24084 89
all 24085
imp 24086 89
imp 24087 89
all 24088
imp 24089 89
= 327 908
imp 24091 89
all 24092
imp 24093 89
imp 24094 89
imp 906 24095
imp 24096 89
imp 24097 272
imp 900 24098
all 24099
all 24100
imp 24101 89
imp 896 24102
imp 24103 89
imp 24104 89
all 24105
imp 24106 89
imp 24107 89
all 24108
imp 24109 89
all 24110
all 24111
spec 931 5 4718
spec 24112 1 24113
spec 929 335 24114
spec 24090 15031 24115
s 5193
+ 24117 1
= 24118 11260
imp 24119 89
all 24120
imp 24121 89
+ 11265 5193
= 17 24123
imp 24124 89
all 24125
imp 24126 89
imp 24127 89
imp 24122 24128
imp 24129 89
imp 24130 15929
imp 24131 89
imp 24132 89
imp 2076 24133
imp 24134 89
imp 24135 89
all 24136
imp 24137 89
imp 24138 89
all 24139
imp 24140 89
s 5457
+ 24142 1
= 24143 1923
imp 24144 89
all 24145
imp 24146 89
+ 1928 5457
= 17 24148
imp 24149 89
all 24150
imp 24151 89
imp 24152 89
imp 24147 24153
imp 24154 89
imp 11522 11698
all 24156
imp 24157 89
imp 24155 24158
imp 24159 89
imp 24160 89
imp 2076 24161
imp 24162 89
imp 24163 89
all 24164
imp 24165 89
imp 24166 89
all 24167
imp 24168 89
= 112 2069
imp 24170 89
all 24171
imp 24172 89
imp 24173 89
imp 2068 24174
imp 24175 89
= 112 24123
imp 24177 89
all 24178
imp 24179 89
imp 24180 89
imp 24122 24181
imp 24182 89
= 375 2212
imp 24184 89
all 24185
imp 24186 89
imp 24187 89
imp 2210 24188
imp 24189 89
imp 24190 89
imp 11579 24191
imp 24192 89
imp 24193 89
imp 23411 24194
imp 24195 89
imp 24196 89
all 24197
imp 24198 89
imp 24199 89
all 24200
imp 24201 89
imp 15118 24202
all 24203
imp 24204 89
imp 24183 24205
imp 24206 89
imp 24207 89
imp 24176 24208
imp 24209 89
imp 24210 89
all 24211
imp 24212 89
spec 24167 5 4718
spec 24211 1 4718
= 456 338
imp 24216 89
all 24217
imp 24218 89
= 456 299
imp 24220 89
all 24221
imp 24222 89
* 51 127
s 24224
= 7 24225
imp 24226 89
all 24227
imp 24228 89
* 1 24225
+ 24230 5
= 234 24231
imp 24232 89
all 24233
imp 24234 89
imp 24235 89
imp 24229 24236
imp 24237 89
imp 24238 23375
imp 24223 24239
spec 24068 0 4718
spec 24240 0 24241
spec 460 375 4718
mp 24219 24242 24243
mp 22580 24244 4718
mp 2076 4718 24245
mp 24041 4718 4718
imp 18924 89
imp 14019 22611
imp 24249 89
imp 24250 89
imp 22595 24251
imp 24252 89
imp 24253 89
all 24254
imp 24255 89
imp 24256 89
all 24257
imp 11579 22664
imp 24259 89
imp 24260 89
imp 22648 24261
imp 24262 89
imp 24263 89
all 24264
imp 24265 89
imp 24266 89
all 24267
imp 24268 89
imp 15789 24269
spec 24270 1 4718
mp 4481 24271 4718
* 335 234
s 24273
= 169 24274
imp 24275 89
all 24276
imp 24277 89
* 1 24274
+ 24279 17
= 375 24280
imp 24281 89
all 24282
imp 24283 89
imp 24284 89
imp 24278 24285
imp 24286 89
imp 12368 18601
imp 24288 89
imp 24289 89
all 24290
imp 24291 89
imp 24292 89
all 24293
imp 24294 89
* 998 234
s 24296
= 2203 24297
imp 24298 89
all 24299
imp 24300 89
* 1 24297
+ 24302 18
= 375 24303
imp 24304 89
all 24305
imp 24306 89
imp 24307 89
imp 24301 24308
imp 24309 89
imp 24310 89
imp 24295 24311
imp 24312 89
imp 24313 89
imp 24287 24314
imp 24315 89
imp 24316 89
all 24317
imp 24318 89
imp 24319 89
all 24320
imp 24321 89
* 338 2105
s 24323
= 169 24324
imp 24325 89
all 24326
imp 24327 89
* 1 24324
+ 24329 17
= 2345 24330
imp 24331 89
all 24332
imp 24333 89
imp 24334 89
imp 24328 24335
imp 24336 89
imp 17026 2190
imp 24338 89
imp 24339 89
imp 24337 24340
imp 24341 89
imp 24342 89
all 24343
imp 24344 89
imp 24345 89
all 24346
imp 24347 89
* 1643 375
s 24349
= 2203 24350
imp 24351 89
all 24352
imp 24353 89
* 1 24350
+ 24355 18
= 337 24356
imp 24357 89
all 24358
imp 24359 89
imp 24360 89
imp 24354 24361
imp 24362 89
imp 24363 89
imp 24348 24364
imp 24365 89
imp 24366 89
imp 4404 24367
imp 24368 89
imp 24369 89
all 24370
imp 24371 89
imp 24372 89
all 24373
imp 24374 89
= 374 24274
imp 24376 89
all 24377
imp 24378 89
+ 24279 112
= 375 24380
imp 24381 89
all 24382
imp 24383 89
imp 24384 89
imp 24379 24385
imp 24386 89
s 135
+ 24388 1
= 24389 24297
imp 24390 89
all 24391
imp 24392 89
+ 24302 135
= 375 24394
imp 24395 89
all 24396
imp 24397 89
imp 24398 89
imp 24393 24399
imp 24400 89
imp 24401 89
imp 24295 24402
imp 24403 89
imp 24404 89
imp 24387 24405
imp 24406 89
imp 24407 89
all 24408
imp 24409 89
spec 24373 5 4718
spec 24408 1 4718
* 335 337
s 24413
= 7 24414
imp 24415 89
all 24416
imp 24417 89
* 1 24414
+ 24419 5
= 298 24420
imp 24421 89
all 24422
imp 24423 89
imp 24424 89
imp 24418 24425
imp 24426 89
= 7 24274
imp 24428 89
all 24429
imp 24430 89
+ 24279 5
= 375 24432
imp 24433 89
all 24434
imp 24435 89
imp 24436 89
imp 24431 24437
imp 24438 89
imp 24427 24439
imp 22059 24440
imp 1583 948
all 24442
spec 24443 17 4718
spec 24441 5 24444
mp 21676 24445 4718
mp 22595 24446 4718
mp 692 4718 24447
mp 14019 4718 4718
= 11430 1511
imp 24450 89
all 24451
imp 24452 89
= 1973 1476
imp 24454 89
all 24455
imp 24456 89
* 998 337
s 24458
= 7 24459
imp 24460 89
all 24461
imp 24462 89
* 1 24459
+ 24464 5
= 298 24465
imp 24466 89
all 24467
imp 24468 89
imp 24469 89
imp 24463 24470
imp 24471 89
= 7 24297
imp 24473 89
all 24474
imp 24475 89
+ 24302 5
= 375 24477
imp 24478 89
all 24479
imp 24480 89
imp 24481 89
imp 24476 24482
imp 24483 89
imp 24472 24484
imp 24457 24485
spec 24443 168 4718
spec 24486 8 24487
= 1973 6
imp 24489 89
all 24490
imp 24491 89
imp 22269 24492
spec 175 168 4718
spec 24493 327 24494
mp 22051 24495 4718
mp 24453 24488 24496
mp 22610 24497 4718
mp 2219 24449 24498
intro 24499
mp 14021 24448 24500
intro 24501
mp 14024 24412 24502
intro 24503
mp 24410 24411 24504
intro 24505
intro 24506
mp 22610 4718 4718
intro 24508
intro 24509
mp 24249 4718 24510
intro 24511
dne 24512
mp 22610 24507 24513
intro 24514
intro 24449
intro 24516
mp 24249 4718 24517
intro 24518
dne 24519
mp 14019 24515 24520
intro 24521
mp 24250 4718 4718
intro 24523
intro 24524
mp 24252 4718 24525
intro 24526
dne 24527
mp 24250 24522 24528
intro 24529
mp 22595 4718 4718
intro 24531
intro 24532
mp 24252 4718 24533
intro 24534
dne 24535
mp 22595 24530 24536
intro 24537
mp 24253 24538 4718
mp 24375 4718 24539
intro 24540
gen 24541
mp 24255 4718 24542
intro 24543
dne 24544
mp 24322 4718 24545
intro 24546
gen 24547
mp 24258 24272 24548
intro 24549
dne 24550
intro 24551
= 8 298
imp 24553 89
all 24554
imp 24555 89
spec 210 1 4718
spec 209 337 24557
spec 492 1 4718
spec 491 337 24559
mp 13937 24560 4718
mp 24556 24558 24561
mp 24248 24562 4718
mp 4481 24552 24563
mp 14030 4718 24564
intro 24565
= 169 607
imp 24567 89
all 24568
imp 24569 89
* 1 607
+ 24571 17
= 375 24572
imp 24573 89
all 24574
imp 24575 89
imp 24576 89
imp 24570 24577
imp 24578 89
* 2204 234
s 24580
= 2203 24581
imp 24582 89
all 24583
imp 24584 89
* 1 24581
+ 24586 18
= 375 24587
imp 24588 89
all 24589
imp 24590 89
imp 24591 89
imp 24585 24592
imp 24593 89
imp 24594 89
imp 11579 24595
imp 24596 89
imp 24597 89
imp 24579 24598
imp 24599 89
imp 24600 89
all 24601
imp 24602 89
imp 24603 89
all 24604
imp 24605 89
subst 4597 1 337 4718 8527
* 1043 112
s 24608
= 2092 24609
imp 24610 89
all 24611
imp 24612 89
* 1 24609
+ 24614 298
= 127 24615
imp 24616 89
all 24617
imp 24618 89
imp 24619 89
imp 24613 24620
imp 24621 89
+ 298 5
s 24623
+ 24624 1
* 1921 112
s 24626
= 24625 24627
imp 24628 89
all 24629
imp 24630 89
* 1 24627
+ 24632 24623
= 127 24633
imp 24634 89
all 24635
imp 24636 89
imp 24637 89
imp 24631 24638
imp 24639 89
imp 24640 89
imp 16441 24641
imp 24642 89
imp 24643 89
imp 24622 24644
imp 24645 89
imp 24646 89
all 24647
imp 24648 89
* 1511 127
s 24650
= 169 24651
imp 24652 89
all 24653
imp 24654 89
* 1 24651
+ 24656 17
= 234 24657
imp 24658 89
all 24659
imp 24660 89
imp 24661 89
imp 24655 24662
imp 24663 89
* 1157 1148
s 24665
= 169 24666
imp 24667 89
all 24668
imp 24669 89
* 1 24666
+ 24671 17
= 1111 24672
imp 24673 89
all 24674
imp 24675 89
imp 24676 89
imp 24670 24677
imp 24678 89
imp 2794 2190
imp 24680 89
imp 24681 89
imp 24679 24682
imp 24683 89
imp 24684 89
all 24685
imp 24686 89
imp 24687 89
all 24688
imp 24689 89
* 1587 127
s 24691
= 2203 24692
imp 24693 89
all 24694
imp 24695 89
* 1 24692
+ 24697 18
= 234 24698
imp 24699 89
all 24700
imp 24701 89
imp 24702 89
imp 24696 24703
imp 24704 89
imp 24705 89
imp 24690 24706
imp 24707 89
imp 24708 89
imp 24664 24709
imp 24710 89
imp 24711 89
all 24712
imp 24713 89
imp 24714 89
spec 24715 375 4718
* 299 17
s 24717
= 1097 24718
imp 24719 89
all 24720
imp 24721 89
* 1 24718
+ 24723 337
= 112 24724
imp 24725 89
all 24726
imp 24727 89
imp 24728 89
imp 24722 24729
imp 24730 89
= 337 59
imp 24732 89
imp 3588 24733
imp 24734 89
imp 24735 89
imp 15970 24736
imp 24737 89
imp 24738 89
all 24739
imp 24740 89
imp 24741 89
all 24742
imp 24743 89
* 11258 17
s 24745
= 24118 24746
imp 24747 89
all 24748
imp 24749 89
* 1 24746
+ 24751 5193
= 112 24752
imp 24753 89
all 24754
imp 24755 89
imp 24756 89
imp 24750 24757
imp 24758 89
imp 24759 89
imp 24744 24760
imp 24761 89
imp 24762 89
imp 24731 24763
imp 24764 89
spec 24647 234 4718
* 299 127
s 24767
= 1097 24768
imp 24769 89
all 24770
imp 24771 89
* 1 24768
+ 24773 337
= 234 24774
imp 24775 89
all 24776
imp 24777 89
imp 24778 89
imp 24772 24779
imp 24780 89
* 1043 234
s 24782
= 7 24783
imp 24784 89
all 24785
imp 24786 89
* 1 24783
+ 24788 5
= 375 24789
imp 24790 89
all 24791
imp 24792 89
imp 24793 89
imp 24787 24794
imp 24795 89
= 7 24609
imp 24797 89
all 24798
imp 24799 89
+ 24614 5
= 127 24801
imp 24802 89
all 24803
imp 24804 89
imp 24805 89
imp 24800 24806
imp 24807 89
imp 24796 24808
imp 21576 24809
imp 749 962
imp 11254 24811
all 24812
spec 24813 337 4718
spec 24810 375 24814
spec 92 338 4718
mp 21503 24815 24816
mp 24781 24817 4718
mp 24731 4718 24818
mp 24744 4718 4718
mp 24759 24820 4718
intro 24821
mp 24762 24819 24822
intro 24823
mp 24765 24766 24824
intro 24825
mp 24649 24716 24826
intro 24827
subst 24606 337 1 24607 24828
mp 14030 4718 24829
intro 24830
mp 24248 24566 24831
intro 24832
dne 24833
intro 24834
gen 24835
mp 15902 24247 24836
intro 24837
mp 24043 24246 24838
intro 24839
mp 24046 24215 24840
intro 24841
mp 24213 24214 24842
intro 24843
intro 24844
mp 24069 4718 4718
intro 24846
intro 24847
mp 24071 4718 24848
intro 24849
dne 24850
mp 24069 24845 24851
intro 24852
intro 24247
intro 24854
mp 24071 4718 24855
intro 24856
dne 24857
mp 24041 24853 24858
intro 24859
mp 24072 24860 4718
mp 24169 4718 24861
intro 24862
gen 24863
mp 24074 4718 24864
intro 24865
dne 24866
mp 24141 4718 24867
intro 24868
gen 24869
mp 24077 24116 24870
intro 24871
dne 24872
intro 24873
mp 2418 4718 4718
intro 24875
intro 24876
mp 2420 4718 24877
intro 24878
dne 24879
mp 2418 24874 24880
intro 24881
mp 1425 4718 4718
intro 24883
intro 24884
mp 2420 4718 24885
intro 24886
dne 24887
mp 1425 24882 24888
intro 24889
mp 2421 4718 4718
intro 24891
intro 24892
mp 2423 4718 24893
intro 24894
dne 24895
mp 2421 24890 24896
intro 24897
mp 2423 4718 22899
intro 24899
dne 24900
mp 2076 24898 24901
intro 24902
mp 2424 24903 4718
mp 24052 4718 24904
intro 24905
gen 24906
mp 2426 4718 24907
intro 24908
dne 24909
mp 24027 4718 24910
intro 24911
gen 24912
mp 2429 4718 24913
intro 24914
dne 24915
intro 24916
intro 24917
gen 24918
gen 24919
gen 24920
gen 24921
gen 24922
gen 24923
mp 2555 24002 24924
intro 24925
imp 962 89
all 24927
imp 24065 89
all 24929
imp 24930 89
= 337 265
imp 24932 89
all 24933
imp 24934 89
imp 24935 89
imp 263 24936
imp 24937 89
imp 24938 89
all 24939
imp 24940 89
all 24941
spec 559 112 4718
spec 24942 17 24943
spec 24931 1 24944
imp 23614 89
imp 1869 89
all 24947
imp 22275 191
= 25 234
imp 24950 89
all 24951
imp 24952 89
= 1033 298
imp 1503 1735
imp 24955 89
imp 24956 89
imp 24954 24957
imp 24958 89
imp 24959 89
all 24960
imp 24961 89
imp 24962 89
all 24963
imp 24964 89
imp 24965 89
all 24966
imp 24967 89
imp 24968 89
all 24969
imp 24970 89
imp 24953 24971
imp 24972 89
imp 24949 24973
imp 24974 89
imp 24975 89
all 24976
imp 24977 89
spec 2041 17 4718
spec 24978 5 24979
imp 3868 89
all 24981
imp 24982 89
= 572 59
imp 24984 89
imp 2501 24985
imp 24986 89
imp 24987 89
imp 2445 24988
imp 24989 89
imp 24990 89
all 24991
imp 24992 89
imp 24993 89
all 24994
imp 24995 89
spec 24981 59 4718
= 374 2250
imp 24998 89
all 24999
imp 25000 89
+ 2255 112
= 337 25002
imp 25003 89
all 25004
imp 25005 89
imp 25006 89
imp 25001 25007
imp 25008 89
= 69 70
imp 25010 89
imp 2288 25011
imp 25012 89
imp 25013 89
imp 25009 25014
imp 25015 89
imp 25016 89
all 25017
imp 25018 89
spec 24994 5 4718
= 59 59
imp 25021 89
imp 1869 25022
imp 25023 89
imp 25024 89
imp 24579 25025
imp 25026 89
spec 25017 1 4718
mp 24579 4718 4718
mp 1869 4718 4718
mp 25021 25030 16881
intro 25031
mp 25024 25029 25032
intro 25033
mp 25027 25028 25034
intro 25035
mp 25019 25020 25036
intro 25037
mp 24996 24997 25038
intro 25039
mp 24983 4718 25040
intro 25041
gen 25042
mp 24948 24980 25043
intro 25044
dne 25045
mp 24946 4718 25046
intro 25047
gen 25048
mp 24928 24945 25049
intro 25050
dne 25051
gen 25052
gen 25053
gen 25054
gen 25055
mp 2306 24926 25056
intro 25057
= 0 2069
imp 25059 89
all 25060
imp 25061 89
imp 25062 89
imp 2068 25063
imp 25064 89
= 0 685
imp 25066 89
all 25067
imp 25068 89
imp 25069 89
imp 683 25070
imp 25071 89
* 296 298
s 25073
= 169 25074
imp 25075 89
all 25076
imp 25077 89
* 1 25074
+ 25079 17
= 327 25080
imp 25081 89
all 25082
imp 25083 89
imp 25084 89
imp 25078 25085
imp 25086 89
imp 25087 19939
imp 25088 89
imp 25089 89
all 25090
imp 25091 89
imp 25092 89
all 25093
imp 25094 89
= 0 2212
imp 25096 89
all 25097
imp 25098 89
imp 25099 89
imp 2210 25100
imp 25101 89
imp 25102 89
imp 25095 25103
imp 25104 89
imp 25105 89
imp 25072 25106
imp 25107 89
imp 25108 89
all 25109
imp 25110 89
imp 25111 89
all 25112
imp 25113 89
imp 1230 25114
all 25115
imp 25116 89
imp 25065 25117
imp 25118 89
imp 25119 89
imp 25065 25120
imp 25121 89
imp 25122 89
all 25123
imp 25124 89
spec 2243 0 4718
* 51 0
s 25127
= 456 25128
imp 25129 89
all 25130
imp 25131 89
* 1 25128
+ 25133 0
= 0 25134
imp 25135 89
all 25136
imp 25137 89
imp 25138 89
imp 25132 25139
imp 25140 89
* 373 0
s 25142
= 169 25143
imp 25144 89
all 25145
imp 25146 89
* 1 25143
+ 25148 17
= 0 25149
imp 25150 89
all 25151
imp 25152 89
imp 25153 89
imp 25147 25154
imp 25155 89
* 2204 0
s 25157
= 2203 25158
imp 25159 89
all 25160
imp 25161 89
* 1 25158
+ 25163 18
= 0 25164
imp 25165 89
all 25166
imp 25167 89
imp 25168 89
imp 25162 25169
imp 25170 89
imp 25171 89
imp 2512 25172
imp 25173 89
imp 25174 89
imp 25156 25175
imp 25176 89
imp 25177 89
all 25178
imp 25179 89
imp 25180 89
all 25181
imp 25182 89
imp 1230 25183
all 25184
imp 25185 89
imp 25141 25186
imp 25187 89
imp 25188 89
imp 25141 25189
imp 25190 89
spec 25123 0 4718
spec 460 25127 4718
mp 25132 4718 25193
* 0 25128
+ 25195 0
= 0 25196
spec 25136 0 4718
= 1 25196
= 25196 1
+ 0 0
add0 0
law 25202
= 25196 11315
= 25195 1
* 0 51
spec 49 51 4718
= 25195 48
= 25128 193
mul0 51
law 25210
refl 25128
law 25212
subst 25209 25127 0 25211 25213
refl 25195
law 25215
subst 25208 25128 51 25214 25216
subst 25205 25206 0 25207 25217
refl 25196
law 25219
subst 25204 25195 0 25218 25220
subst 25200 25201 0 25203 25221
subst 25199 25196 0 25222 25220
mp 25197 25198 25223
intro 25224
mp 25138 25194 25225
intro 25226
mp 25141 4718 25227
spec 181 1 4718
imp 97 186
imp 440 25230
spec 22694 0 22695
spec 25231 1 25232
mp 1230 25233 4718
spec 97 1 4718
mp 97 25234 25235
mp 180 25229 25236
intro 25237
dne 25238
intro 25239
gen 25240
mp 25185 25228 25241
intro 25242
mp 25188 25228 25243
intro 25244
mp 25191 25192 25245
intro 25246
mp 25125 25126 25247
intro 25248
gen 25249
gen 25250
gen 25251
mp 2248 25058 25252
intro 25253
= 336 17
imp 25255 89
all 25256
imp 25257 89
imp 25258 191
= 25 127
imp 25260 89
all 25261
imp 25262 89
= 1033 337
imp 1796 1735
imp 25265 89
imp 25266 89
imp 25264 25267
imp 25268 89
imp 25269 89
all 25270
imp 25271 89
imp 25272 89
all 25273
imp 25274 89
imp 25275 89
all 25276
imp 25277 89
imp 25278 89
all 25279
imp 25280 89
imp 25263 25281
imp 25282 89
imp 25259 25283
imp 25284 89
imp 25285 89
all 25286
imp 25287 89
spec 2041 5 4718
spec 25288 1 25289
imp 4140 89
all 25291
imp 25292 89
= 17 2043
imp 25294 89
all 25295
imp 25296 89
imp 25297 89
= 0 1
imp 2047 25299
imp 2049 231
imp 25301 89
imp 25300 25302
imp 25303 89
imp 25304 89
imp 1869 25305
imp 25306 89
imp 25307 89
all 25308
imp 25309 89
spec 25291 0 4718
imp 25297 25299
imp 25298 231
imp 25313 89
imp 25312 25314
imp 25315 89
imp 25316 89
imp 1756 25317
imp 25318 89
spec 25308 1 4718
mp 1756 4718 4718
mp 25297 4718 4718
intro 25322
dne 25323
intro 25324
mp 25312 4718 25325
refl 0
law 25327
intro 25328
mp 25313 25326 25329
intro 25330
mp 25316 25321 25331
intro 25332
mp 25319 25320 25333
intro 25334
mp 25310 25311 25335
intro 25336
mp 25293 4718 25337
intro 25338
spec 25291 1 4718
= 1 1
imp 25297 25341
imp 25298 191
imp 25343 89
imp 25342 25344
imp 25345 89
imp 25346 89
imp 1756 25347
imp 25348 89
spec 2057 1 4718
intro 8527
mp 25342 4718 25351
mp 25343 25352 25325
intro 25353
mp 25346 25321 25354
intro 25355
mp 25349 25350 25356
intro 25357
mp 2059 25340 25358
intro 25359
mp 25293 4718 25360
intro 25361
mp 25298 25339 25362
intro 25363
dne 25364
mp 25293 4718 25365
intro 25366
gen 25367
mp 2039 25290 25368
intro 25369
dne 25370
gen 25371
gen 25372
mp 2064 25254 25373
intro 25374
= 11430 17
imp 25376 89
all 25377
imp 25378 89
imp 25379 191
= 25 373
imp 25381 89
all 25382
imp 25383 89
= 1033 376
imp 11464 1735
imp 25386 89
imp 25387 89
imp 25385 25388
imp 25389 89
imp 25390 89
all 25391
imp 25392 89
imp 25393 89
all 25394
imp 25395 89
imp 25396 89
all 25397
imp 25398 89
imp 25399 89
all 25400
imp 25401 89
imp 25384 25402
imp 25403 89
imp 25380 25404
imp 25405 89
imp 25406 89
all 25407
imp 25408 89
all 25409
imp 2041 25410
all 25411
imp 465 191
= 25 0
imp 25414 89
all 25415
imp 25416 89
= 1033 0
imp 11182 1735
imp 25419 89
imp 25420 89
imp 25418 25421
imp 25422 89
imp 25423 89
all 25424
imp 25425 89
imp 25426 89
all 25427
imp 25428 89
imp 25429 89
all 25430
imp 25431 89
imp 25432 89
all 25433
imp 25434 89
imp 25417 25435
imp 25436 89
imp 25413 25437
imp 25438 89
imp 25439 89
all 25440
imp 25441 89
all 25442
ind 2041
spec 25440 0 4718
spec 11234 1 11235
imp 25299 89
imp 25447 469
imp 97 25448
spec 210 0 4718
spec 25449 1 25450
mp 97 25451 25235
subst 191 0 1 4718 25328
mp 191 4718 25453
intro 25454
mp 25447 25452 25455
mp 469 25446 25456
mp 11233 25445 25457
intro 25458
mp 25442 4718 25459
intro 25460
imp 469 1231
imp 11182 1880
imp 25463 89
imp 25464 89
imp 11212 25465
imp 25466 89
imp 25467 89
all 25468
imp 25469 89
imp 25470 89
all 25471
imp 25472 89
imp 25473 89
all 25474
imp 25475 89
imp 25476 89
all 25477
imp 25478 89
imp 11211 25479
imp 25480 89
imp 25462 25481
imp 25482 89
spec 25440 51 4718
subst 4597 1 0 4718 8527
spec 1312 0 4718
subst 25483 0 1 25485 25486
mp 25483 25484 25487
intro 25488
mp 25442 4718 25489
intro 25490
mp 192 25461 25491
intro 25492
dne 25493
gen 25494
mp 25443 25444 25495
spec 198 1 4718
mp 192 25497 4718
= 1973 112
imp 25499 89
all 25500
imp 25501 89
imp 25502 191
= 113 335
imp 25504 89
all 25505
imp 25506 89
= 1771 338
imp 2007 1848
imp 25509 89
imp 25510 89
imp 25508 25511
imp 25512 89
imp 25513 89
all 25514
imp 25515 89
imp 25516 89
all 25517
imp 25518 89
imp 25519 89
all 25520
imp 25521 89
imp 25522 89
all 25523
imp 25524 89
imp 25507 25525
imp 25526 89
imp 25503 25527
imp 25528 89
imp 25529 89
all 25530
imp 25531 89
spec 24978 1 4718
= 1644 127
imp 25534 89
all 25535
imp 25536 89
imp 25537 191
= 128 296
imp 25539 89
all 25540
imp 25541 89
= 1467 299
imp 1685 2267
imp 25544 89
imp 25545 89
imp 25543 25546
imp 25547 89
imp 25548 89
all 25549
imp 25550 89
imp 25551 89
all 25552
imp 25553 89
imp 25554 89
all 25555
imp 25556 89
imp 25557 89
all 25558
imp 25559 89
imp 25542 25560
imp 25561 89
imp 25538 25562
imp 25563 89
imp 25564 89
all 25565
imp 25566 89
= 297 373
imp 25568 89
all 25569
imp 25570 89
imp 25571 191
= 374 234
imp 25573 89
all 25574
imp 25575 89
= 1912 298
imp 1503 1951
imp 25578 89
imp 25579 89
imp 25577 25580
imp 25581 89
imp 25582 89
all 25583
imp 25584 89
imp 25585 89
all 25586
imp 25587 89
imp 25588 89
all 25589
imp 25590 89
imp 25591 89
all 25592
imp 25593 89
imp 25576 25594
imp 25595 89
imp 25572 25596
imp 25597 89
imp 25598 89
all 25599
= 2446 17
imp 25601 89
all 25602
imp 25603 89
imp 25604 191
= 25 375
imp 25606 89
all 25607
imp 25608 89
= 1033 327
imp 2480 1735
imp 25611 89
imp 25612 89
imp 25610 25613
imp 25614 89
imp 25615 89
all 25616
imp 25617 89
imp 25618 89
all 25619
imp 25620 89
imp 25621 89
all 25622
imp 25623 89
imp 25624 89
all 25625
imp 25626 89
imp 25609 25627
imp 25628 89
imp 25605 25629
imp 25630 89
imp 25631 89
all 25632
imp 25633 89
spec 25634 6 4718
+ 4314 1
= 25636 234
imp 25637 89
all 25638
imp 25639 89
imp 25640 191
= 2098 376
imp 25642 89
all 25643
imp 25644 89
= 2103 1043
= 169 2113
imp 25647 89
all 25648
imp 25649 89
imp 25650 292
all 25651
all 25652
= 297 13036
imp 25654 89
all 25655
imp 25656 89
+ 13041 234
= 17 25658
imp 25659 89
all 25660
imp 25661 89
imp 25662 89
imp 25657 25663
imp 25664 89
imp 25665 89
imp 25653 25666
imp 25667 89
imp 25668 89
imp 252 25669
imp 25670 89
imp 25671 89
all 25672
imp 25673 89
imp 25674 89
all 25675
imp 25676 89
imp 25677 2167
imp 25678 89
imp 25679 89
imp 25646 25680
imp 25681 89
imp 25682 89
all 25683
imp 25684 89
imp 25685 89
all 25686
imp 25687 89
imp 25688 89
all 25689
imp 25690 89
imp 25691 89
all 25692
imp 25693 89
imp 25645 25694
imp 25695 89
imp 25641 25696
imp 25697 89
imp 25698 89
all 25699
imp 25700 89
imp 25537 216
imp 1538 1692
imp 25703 89
imp 25704 89
imp 1685 25705
imp 25706 89
imp 25707 89
imp 25543 25708
imp 25709 89
imp 25710 89
all 25711
imp 25712 89
imp 25713 89
all 25714
imp 25715 89
imp 25716 89
all 25717
imp 25718 89
imp 25719 89
all 25720
imp 25721 89
imp 25542 25722
imp 25723 89
imp 25702 25724
imp 25725 89
spec 25699 8 4718
= 25636 5
imp 25728 89
all 25729
imp 25730 89
= 18 0
imp 25731 25732
= 8 376
imp 25734 89
all 25735
imp 25736 89
= 233 1043
* 59 4827
= 25739 17
imp 25740 89
imp 403 25741
imp 25742 89
imp 25743 89
imp 365 25744
imp 25745 89
imp 25746 89
imp 25677 25747
imp 25748 89
imp 25749 89
imp 25738 25750
imp 25751 89
imp 25752 89
all 25753
imp 25754 89
imp 25755 89
all 25756
imp 25757 89
imp 25758 89
all 25759
imp 25760 89
imp 25761 89
all 25762
imp 25763 89
imp 25737 25764
imp 25765 89
imp 25733 25766
imp 25767 89
subst 9448 112 168 4718 9671
= 2446 127
imp 25770 89
all 25771
imp 25772 89
imp 25773 2802
= 128 375
imp 25775 89
all 25776
imp 25777 89
= 1467 327
imp 1538 16761
imp 25780 89
imp 25781 89
imp 2480 25782
imp 25783 89
imp 25784 89
imp 25779 25785
imp 25786 89
imp 25787 89
all 25788
imp 25789 89
imp 25790 89
all 25791
imp 25792 89
imp 25793 89
all 25794
imp 25795 89
imp 25796 89
all 25797
imp 25798 89
imp 25778 25799
imp 25800 89
imp 25774 25801
imp 25802 89
= 2446 335
imp 25804 89
all 25805
imp 25806 89
imp 25807 191
= 336 375
imp 25809 89
all 25810
imp 25811 89
= 1578 327
imp 2480 1621
imp 25814 89
imp 25815 89
imp 25813 25816
imp 25817 89
imp 25818 89
all 25819
imp 25820 89
imp 25821 89
all 25822
imp 25823 89
imp 25824 89
all 25825
imp 25826 89
imp 25827 89
all 25828
imp 25829 89
imp 25812 25830
imp 25831 89
imp 25808 25832
imp 25833 89
= 25636 335
imp 25835 89
all 25836
imp 25837 89
imp 25838 25414
= 336 376
imp 25840 89
all 25841
imp 25842 89
= 1578 1043
+ 375 127
* 59 25845
= 25846 17
imp 25847 89
imp 403 25848
imp 25849 89
imp 25850 89
imp 1614 25851
imp 25852 89
imp 25853 89
imp 25677 25854
imp 25855 89
imp 25856 89
imp 25844 25857
imp 25858 89
imp 25859 89
all 25860
imp 25861 89
imp 25862 89
all 25863
imp 25864 89
imp 25865 89
all 25866
imp 25867 89
imp 25868 89
all 25869
imp 25870 89
imp 25843 25871
imp 25872 89
imp 25839 25873
imp 25874 89
imp 25834 25875
imp 25803 25876
imp 19909 1461
imp 1147 19573
imp 25879 89
imp 25880 89
imp 19915 25881
imp 25882 89
imp 25883 89
all 25884
imp 25885 89
imp 25886 89
all 25887
imp 25888 89
imp 25889 89
all 25890
imp 25891 89
imp 25892 89
all 25893
imp 25894 89
imp 19914 25895
imp 25896 89
imp 25878 25897
imp 25898 89
= 1097 296
imp 25900 89
all 25901
imp 25902 89
imp 25903 191
= 297 337
imp 25905 89
all 25906
imp 25907 89
= 13322 253
= 336 1660
imp 25910 89
all 25911
imp 25912 89
+ 1665 127
= 17 25914
imp 25915 89
all 25916
imp 25917 89
imp 25918 89
imp 25913 25919
imp 25920 89
imp 25921 89
imp 1657 25922
imp 25923 89
imp 25924 89
imp 252 25925
imp 25926 89
imp 25927 89
all 25928
imp 25929 89
imp 25930 89
all 25931
imp 25932 89
imp 25933 1618
imp 25934 89
imp 25935 89
imp 1147 25936
imp 25937 89
imp 25938 89
imp 25909 25939
imp 25940 89
imp 25941 89
all 25942
imp 25943 89
imp 25944 89
all 25945
imp 25946 89
imp 25947 89
all 25948
imp 25949 89
imp 25950 89
all 25951
imp 25952 89
imp 25908 25953
imp 25954 89
imp 25904 25955
imp 25956 89
+ 11089 1
= 25958 296
imp 25959 89
all 25960
imp 25961 89
imp 25962 216
= 297 338
imp 25964 89
all 25965
imp 25966 89
= 13322 1511
= 169 2973
imp 25969 89
all 25970
imp 25971 89
imp 25972 292
all 25973
all 25974
= 297 13107
imp 25976 89
all 25977
imp 25978 89
+ 13112 234
= 17 25980
imp 25981 89
all 25982
imp 25983 89
imp 25984 89
imp 25979 25985
imp 25986 89
imp 25987 89
imp 25975 25988
imp 25989 89
imp 25990 89
imp 252 25991
imp 25992 89
imp 25993 89
all 25994
imp 25995 89
imp 25996 89
all 25997
imp 25998 89
imp 25933 1692
imp 26000 89
imp 26001 89
imp 25999 26002
imp 26003 89
imp 26004 89
imp 25968 26005
imp 26006 89
imp 26007 89
all 26008
imp 26009 89
imp 26010 89
all 26011
imp 26012 89
imp 26013 89
all 26014
imp 26015 89
imp 26016 89
all 26017
imp 26018 89
imp 25967 26019
imp 26020 89
imp 25963 26021
imp 26022 89
imp 25957 26023
imp 25899 26024
all 26025
= 2092 112
imp 26027 89
all 26028
imp 26029 89
imp 26030 1461
= 113 298
imp 26032 89
all 26033
imp 26034 89
= 1771 1035
imp 2140 1823
imp 26037 89
imp 26038 89
imp 26036 26039
imp 26040 89
imp 26041 89
all 26042
imp 26043 89
imp 26044 89
all 26045
imp 26046 89
imp 26047 89
all 26048
imp 26049 89
imp 26050 89
all 26051
imp 26052 89
imp 26035 26053
imp 26054 89
imp 26031 26055
imp 26056 89
= 2092 373
imp 26058 89
all 26059
imp 26060 89
imp 26061 191
= 374 298
imp 26063 89
all 26064
imp 26065 89
= 1912 1035
imp 2140 1951
imp 26068 89
imp 26069 89
imp 26067 26070
imp 26071 89
imp 26072 89
all 26073
imp 26074 89
imp 26075 89
all 26076
imp 26077 89
imp 26078 89
all 26079
imp 26080 89
imp 26081 89
all 26082
imp 26083 89
imp 26066 26084
imp 26085 89
imp 26062 26086
imp 26087 89
+ 11258 1
= 26089 373
imp 26090 89
all 26091
imp 26092 89
imp 26093 216
= 374 299
imp 26095 89
all 26096
imp 26097 89
= 1912 1476
= 169 2594
imp 26100 89
all 26101
imp 26102 89
imp 26103 292
all 26104
all 26105
= 297 13180
imp 26107 89
all 26108
imp 26109 89
+ 13185 234
= 17 26111
imp 26112 89
all 26113
imp 26114 89
imp 26115 89
imp 26110 26116
imp 26117 89
imp 26118 89
imp 26106 26119
imp 26120 89
imp 26121 89
imp 252 26122
imp 26123 89
imp 26124 89
all 26125
imp 26126 89
imp 26127 89
all 26128
imp 26129 89
imp 26130 2010
imp 26131 89
imp 26132 89
imp 26099 26133
imp 26134 89
imp 26135 89
all 26136
imp 26137 89
imp 26138 89
all 26139
imp 26140 89
imp 26141 89
all 26142
imp 26143 89
imp 26144 89
all 26145
imp 26146 89
imp 26098 26147
imp 26148 89
imp 26094 26149
imp 26150 89
imp 26088 26151
imp 26057 26152
all 26153
all 26154
spec 2036 127 4718
spec 26155 17 26156
spec 26026 5 26157
spec 25877 1 26158
mp 11034 26159 4718
mp 25598 26160 4718
subst 25768 168 112 25769 26161
mp 25726 25727 26162
intro 26163
mp 25701 4718 26164
intro 26165
gen 26166
mp 25600 25635 26167
intro 26168
dne 26169
mp 25567 4718 26170
intro 26171
gen 26172
mp 25287 25533 26173
intro 26174
dne 26175
mp 25532 4718 26176
intro 26177
gen 26178
mp 196 25498 26179
intro 26180
dne 26181
mp 25409 4718 26182
intro 26183
= 11240 5
imp 26185 89
all 26186
imp 26187 89
imp 26188 1231
= 8 168
imp 26190 89
all 26191
imp 26192 89
= 233 296
imp 11285 1880
imp 26195 89
imp 26196 89
imp 26194 26197
imp 26198 89
imp 26199 89
all 26200
imp 26201 89
imp 26202 89
all 26203
imp 26204 89
imp 26205 89
all 26206
imp 26207 89
imp 26208 89
all 26209
imp 26210 89
imp 26193 26211
imp 26212 89
imp 26189 26213
imp 26214 89
spec 25407 51 4718
= 11430 5
imp 26217 89
all 26218
imp 26219 89
imp 26220 1231
= 8 373
imp 26222 89
all 26223
imp 26224 89
= 233 376
imp 11464 1880
imp 26227 89
imp 26228 89
imp 26226 26229
imp 26230 89
imp 26231 89
all 26232
imp 26233 89
imp 26234 89
all 26235
imp 26236 89
imp 26237 89
all 26238
imp 26239 89
imp 26240 89
all 26241
imp 26242 89
imp 26225 26243
imp 26244 89
imp 26221 26245
imp 26246 89
spec 1312 6 4718
subst 26247 0 1 25485 26248
mp 26215 26216 26249
intro 26250
mp 25409 4718 26251
intro 26252
mp 192 26184 26253
intro 26254
dne 26255
gen 26256
intro 26257
gen 26258
mp 25412 25496 26259
mp 2042 25375 26260
intro 26261
imp 1765 89
imp 13403 89
= 17 112
imp 26265 89
imp 4151 89
imp 26267 22269
imp 853 26268
spec 210 17 4718
spec 26269 112 26270
imp 22279 89
= 8 234
imp 26273 89
all 26274
imp 26275 89
imp 26272 26276
spec 1316 112 4718
spec 26277 17 26278
mp 26263 26279 4718
mp 1770 26271 26280
subst 16376 17 112 4718 16519
mp 13403 4718 26282
intro 26283
mp 26266 26281 26284
imp 1648 25732
imp 1614 25744
imp 26287 89
imp 26288 89
imp 1685 26289
imp 26290 89
imp 26291 89
imp 1650 26292
imp 26293 89
imp 26294 89
all 26295
imp 26296 89
imp 26297 89
all 26298
imp 26299 89
imp 26300 89
all 26301
imp 26302 89
imp 26303 89
all 26304
imp 26305 89
imp 785 26306
imp 26307 89
imp 26286 26308
imp 26309 89
imp 1572 1461
imp 1614 1544
imp 26312 89
imp 26313 89
imp 1503 26314
imp 26315 89
imp 26316 89
imp 1579 26317
imp 26318 89
imp 26319 89
all 26320
imp 26321 89
imp 26322 89
all 26323
imp 26324 89
imp 26325 89
all 26326
imp 26327 89
imp 26328 89
all 26329
imp 26330 89
imp 1577 26331
imp 26332 89
imp 26311 26333
imp 26334 89
imp 1460 2802
imp 1503 25782
imp 26337 89
imp 26338 89
imp 1468 26339
imp 26340 89
imp 26341 89
all 26342
imp 26343 89
imp 26344 89
all 26345
imp 26346 89
imp 26347 89
all 26348
imp 26349 89
imp 26350 89
all 26351
imp 26352 89
imp 1466 26353
imp 26354 89
imp 26336 26355
imp 26356 89
+ 335 5
= 26358 234
imp 2450 4154
imp 2164 16792
imp 26361 89
imp 26362 89
imp 2480 26363
imp 26364 89
imp 26365 89
imp 2456 26366
imp 26367 89
imp 26368 89
all 26369
imp 26370 89
imp 26371 89
all 26372
imp 26373 89
imp 26374 89
all 26375
imp 26376 89
imp 26377 89
all 26378
imp 26379 89
imp 2455 26380
imp 26381 89
imp 26360 26382
imp 26383 89
= 2446 296
imp 26385 89
all 26386
imp 26387 89
imp 26388 191
= 297 375
imp 26390 89
all 26391
imp 26392 89
= 13322 327
imp 2480 25936
imp 26395 89
imp 26396 89
imp 26394 26397
imp 26398 89
imp 26399 89
all 26400
imp 26401 89
imp 26402 89
all 26403
imp 26404 89
imp 26405 89
all 26406
imp 26407 89
imp 26408 89
all 26409
imp 26410 89
imp 26393 26411
imp 26412 89
imp 26389 26413
imp 26414 89
= 25636 296
imp 26416 89
all 26417
imp 26418 89
= 113 0
imp 26419 26420
= 297 376
imp 26422 89
all 26423
imp 26424 89
= 13322 1043
* 59 4826
= 26427 17
imp 26428 89
imp 403 26429
imp 26430 89
imp 26431 89
imp 25933 26432
imp 26433 89
imp 26434 89
imp 25677 26435
imp 26436 89
imp 26437 89
imp 26426 26438
imp 26439 89
imp 26440 89
all 26441
imp 26442 89
imp 26443 89
all 26444
imp 26445 89
imp 26446 89
all 26447
imp 26448 89
imp 26449 89
all 26450
imp 26451 89
imp 26425 26452
imp 26453 89
imp 26421 26454
imp 26455 89
imp 26415 26456
imp 26384 26457
imp 26359 26458
+ 296 17
= 26460 375
imp 1101 1461
imp 1184 1544
imp 26463 89
imp 26464 89
imp 1147 26465
imp 26466 89
imp 26467 89
imp 1110 26468
imp 26469 89
imp 26470 89
all 26471
imp 26472 89
imp 26473 89
all 26474
imp 26475 89
imp 26476 89
all 26477
imp 26478 89
imp 26479 89
all 26480
imp 26481 89
imp 1108 26482
imp 26483 89
imp 26462 26484
imp 26485 89
= 1097 376
imp 26487 89
all 26488
imp 26489 89
imp 26490 191
= 2446 337
imp 26492 89
all 26493
imp 26494 89
+ 1043 112
= 26496 253
= 336 13036
imp 26498 89
all 26499
imp 26500 89
+ 13041 127
= 17 26502
imp 26503 89
all 26504
imp 26505 89
imp 26506 89
imp 26501 26507
imp 26508 89
imp 26509 89
imp 25653 26510
imp 26511 89
imp 26512 89
imp 252 26513
imp 26514 89
imp 26515 89
all 26516
imp 26517 89
imp 26518 89
all 26519
imp 26520 89
imp 26521 1618
imp 26522 89
imp 26523 89
imp 1147 26524
imp 26525 89
imp 26526 89
imp 26497 26527
imp 26528 89
imp 26529 89
all 26530
imp 26531 89
imp 26532 89
all 26533
imp 26534 89
imp 26535 89
all 26536
imp 26537 89
imp 26538 89
all 26539
imp 26540 89
imp 26495 26541
imp 26542 89
imp 26491 26543
imp 26544 89
= 25958 376
imp 26546 89
all 26547
imp 26548 89
imp 26549 216
= 2446 338
imp 26551 89
all 26552
imp 26553 89
= 26496 1511
imp 26521 1692
imp 26556 89
imp 26557 89
imp 25999 26558
imp 26559 89
imp 26560 89
imp 26555 26561
imp 26562 89
imp 26563 89
all 26564
imp 26565 89
imp 26566 89
all 26567
imp 26568 89
imp 26569 89
all 26570
imp 26571 89
imp 26572 89
all 26573
imp 26574 89
imp 26554 26575
imp 26576 89
imp 26550 26577
imp 26578 89
imp 26545 26579
imp 26486 26580
imp 26461 26581
all 26582
+ 376 17
= 26584 337
= 2092 338
imp 26586 89
all 26587
imp 26588 89
imp 26589 191
= 1097 298
imp 26591 89
all 26592
imp 26593 89
+ 1511 112
= 26595 1035
= 336 13107
imp 26597 89
all 26598
imp 26599 89
+ 13112 127
= 17 26601
imp 26602 89
all 26603
imp 26604 89
imp 26605 89
imp 26600 26606
imp 26607 89
imp 26608 89
imp 25975 26609
imp 26610 89
imp 26611 89
imp 252 26612
imp 26613 89
imp 26614 89
all 26615
imp 26616 89
imp 26617 89
all 26618
imp 26619 89
imp 26620 1618
imp 26621 89
imp 26622 89
imp 2140 26623
imp 26624 89
imp 26625 89
imp 26596 26626
imp 26627 89
imp 26628 89
all 26629
imp 26630 89
imp 26631 89
all 26632
imp 26633 89
imp 26634 89
all 26635
imp 26636 89
imp 26637 89
all 26638
imp 26639 89
imp 26594 26640
imp 26641 89
imp 26590 26642
imp 26643 89
= 26089 338
imp 26645 89
all 26646
imp 26647 89
imp 26648 216
= 1097 299
imp 26650 89
all 26651
imp 26652 89
= 26595 1476
imp 26620 1692
imp 26655 89
imp 26656 89
imp 26130 26657
imp 26658 89
imp 26659 89
imp 26654 26660
imp 26661 89
imp 26662 89
all 26663
imp 26664 89
imp 26665 89
all 26666
imp 26667 89
imp 26668 89
all 26669
imp 26670 89
imp 26671 89
all 26672
imp 26673 89
imp 26653 26674
imp 26675 89
imp 26649 26676
imp 26677 89
imp 26644 26678
imp 19646 26679
imp 26585 26680
all 26681
all 26682
= 1455 298
= 2955 127
imp 26685 89
all 26686
imp 26687 89
imp 26688 1461
= 128 327
imp 26690 89
all 26691
imp 26692 89
= 1467 1156
imp 3000 1547
imp 26695 89
imp 26696 89
imp 26694 26697
imp 26698 89
imp 26699 89
all 26700
imp 26701 89
imp 26702 89
all 26703
imp 26704 89
imp 26705 89
all 26706
imp 26707 89
imp 26708 89
all 26709
imp 26710 89
imp 26693 26711
imp 26712 89
imp 26689 26713
imp 26714 89
= 2955 335
imp 26716 89
all 26717
imp 26718 89
imp 26719 191
= 336 327
imp 26721 89
all 26722
imp 26723 89
= 1578 1156
imp 3000 1621
imp 26726 89
imp 26727 89
imp 26725 26728
imp 26729 89
imp 26730 89
all 26731
imp 26732 89
imp 26733 89
all 26734
imp 26735 89
imp 26736 89
all 26737
imp 26738 89
imp 26739 89
all 26740
imp 26741 89
imp 26724 26742
imp 26743 89
imp 26720 26744
imp 26745 89
+ 1921 1
= 26747 335
imp 26748 89
all 26749
imp 26750 89
imp 26751 216
= 336 1043
imp 26753 89
all 26754
imp 26755 89
= 1578 1157
= 169 2346
imp 26758 89
all 26759
imp 26760 89
imp 26761 292
all 26762
all 26763
s 2973
* 26765 5
s 26766
= 297 26767
imp 26768 89
all 26769
imp 26770 89
* 1 26767
+ 26772 234
= 17 26773
imp 26774 89
all 26775
imp 26776 89
imp 26777 89
imp 26771 26778
imp 26779 89
imp 26780 89
imp 26764 26781
imp 26782 89
imp 26783 89
imp 252 26784
imp 26785 89
imp 26786 89
all 26787
imp 26788 89
imp 26789 89
all 26790
imp 26791 89
imp 26792 1695
imp 26793 89
imp 26794 89
imp 26757 26795
imp 26796 89
imp 26797 89
all 26798
imp 26799 89
imp 26800 89
all 26801
imp 26802 89
imp 26803 89
all 26804
imp 26805 89
imp 26806 89
all 26807
imp 26808 89
imp 26756 26809
imp 26810 89
imp 26752 26811
imp 26812 89
imp 26746 26813
imp 26715 26814
imp 26684 26815
all 26816
all 26817
all 26818
spec 1723 127 4718
spec 26819 112 26820
spec 26683 1 26821
spec 26583 17 26822
spec 26459 5 26823
mp 1908 26824 4718
mp 26357 26825 4718
mp 26335 26826 4718
mp 26310 4718 26827
intro 26828
gen 26829
mp 1910 26285 26830
intro 26831
dne 26832
mp 2031 4718 26833
intro 26834
imp 1648 191
imp 1685 1621
imp 26837 89
imp 26838 89
imp 1650 26839
imp 26840 89
imp 26841 89
all 26842
imp 26843 89
imp 26844 89
all 26845
imp 26846 89
imp 26847 89
all 26848
imp 26849 89
imp 26850 89
all 26851
imp 26852 89
imp 785 26853
imp 26854 89
imp 26836 26855
imp 26856 89
= 1 18
= 13 51
imp 13647 1231
imp 1820 1288
imp 26861 89
imp 26862 89
imp 1070 26863
imp 26864 89
imp 26865 89
imp 13653 26866
imp 26867 89
imp 26868 89
all 26869
imp 26870 89
imp 26871 89
all 26872
imp 26873 89
imp 26874 89
all 26875
imp 26876 89
imp 26877 89
all 26878
imp 26879 89
imp 13652 26880
imp 26881 89
imp 26860 26882
imp 26883 89
imp 13702 2802
imp 1796 25782
imp 26886 89
imp 26887 89
imp 13708 26888
imp 26889 89
imp 26890 89
all 26891
imp 26892 89
imp 26893 89
all 26894
imp 26895 89
imp 26896 89
all 26897
imp 26898 89
imp 26899 89
all 26900
imp 26901 89
imp 13707 26902
imp 26903 89
imp 26885 26904
imp 26905 89
imp 13751 2799
imp 26906 26907
imp 4408 1461
imp 1503 19573
imp 26910 89
imp 26911 89
imp 4414 26912
imp 26913 89
imp 26914 89
all 26915
imp 26916 89
imp 26917 89
all 26918
imp 26919 89
imp 26920 89
all 26921
imp 26922 89
imp 26923 89
all 26924
imp 26925 89
imp 4413 26926
imp 26927 89
imp 26909 26928
imp 26929 89
imp 4435 104
imp 26930 26931
all 26932
= 2446 112
imp 26934 89
all 26935
imp 26936 89
imp 26937 1461
= 113 375
imp 26939 89
all 26940
imp 26941 89
= 1771 327
imp 2480 1823
imp 26944 89
imp 26945 89
imp 26943 26946
imp 26947 89
imp 26948 89
all 26949
imp 26950 89
imp 26951 89
all 26952
imp 26953 89
imp 26954 89
all 26955
imp 26956 89
imp 26957 89
all 26958
imp 26959 89
imp 26942 26960
imp 26961 89
imp 26938 26962
imp 26963 89
imp 26937 191
imp 2480 1848
imp 26966 89
imp 26967 89
imp 26943 26968
imp 26969 89
imp 26970 89
all 26971
imp 26972 89
imp 26973 89
all 26974
imp 26975 89
imp 26976 89
all 26977
imp 26978 89
imp 26979 89
all 26980
imp 26981 89
imp 26942 26982
imp 26983 89
imp 26965 26984
imp 26985 89
imp 26986 104
imp 26964 26987
all 26988
all 26989
spec 1874 17 4718
spec 26990 17 26991
spec 26933 5 26992
spec 26908 51 26993
imp 13307 2802
= 1467 127
imp 1258 25782
imp 26997 89
imp 26998 89
imp 26996 26999
imp 27000 89
imp 27001 89
all 27002
imp 27003 89
imp 27004 89
all 27005
imp 27006 89
imp 27007 89
all 27008
imp 27009 89
imp 27010 89
all 27011
imp 27012 89
imp 853 27013
imp 27014 89
imp 26995 27015
imp 27016 89
subst 27017 112 17 4718 4718
mp 13674 26994 27018
spec 1901 17 4718
mp 26884 27019 27020
subst 8303 5 51 27021 8394
imp 1642 191
imp 1572 27023
imp 25631 191
imp 25604 27025
all 27026
spec 1760 112 4718
spec 27027 168 27028
spec 27024 1 27029
= 7 335
imp 27031 89
all 27032
imp 27033 89
subst 9448 112 17 4718 9671
spec 92 168 4718
subst 27034 17 112 27035 27036
mp 1906 27030 27037
mp 1972 27038 4718
subst 4597 1 0 27039 8527
add0 51
law 27041
subst 11149 0 1 27040 27042
subst 26859 51 5 27022 27043
subst 26858 8 51 27044 16522
imp 27034 1231
= 1578 127
imp 1614 1288
imp 27048 89
imp 27049 89
imp 1258 27050
imp 27051 89
imp 27052 89
imp 27047 27053
imp 27054 89
imp 27055 89
all 27056
imp 27057 89
imp 27058 89
all 27059
imp 27060 89
imp 27061 89
all 27062
imp 27063 89
imp 27064 89
all 27065
imp 27066 89
imp 22269 27067
imp 27068 89
imp 27046 27069
imp 27070 89
= 373 193
subst 27072 17 112 27035 14230
spec 1901 168 4718
subst 27071 168 373 27073 27074
subst 26857 51 8 27045 27075
mp 2031 4718 27076
intro 27077
mp 26264 26835 27078
intro 27079
dne 27080
mp 2031 4718 27081
intro 27082
= 13 0
imp 2288 191
imp 1460 27085
spec 27027 17 27028
spec 27086 5 27087
mp 1765 27088 4718
mp 1844 27089 4718
subst 8303 5 0 27090 8394
= 2 0
= 113 373
imp 27093 89
all 27094
imp 27095 89
imp 853 22279
imp 1460 27097
= 2446 5
imp 27099 89
all 27100
imp 27101 89
imp 108 27102
imp 25604 27103
all 27104
spec 125 373 4718
spec 27105 17 27106
spec 27098 168 27107
mp 1765 27108 4718
spec 102 17 4718
mp 27096 27109 27110
mp 1906 27030 27111
mp 1972 27112 4718
subst 4597 1 0 27113 8527
subst 27092 0 1 27114 25203
subst 27084 0 5 27091 27115
subst 26858 8 0 27116 16522
= 1644 5
imp 27118 89
all 27119
imp 27120 89
imp 27121 231
= 8 296
imp 27123 89
all 27124
imp 27125 89
= 233 299
imp 1685 412
imp 27128 89
imp 27129 89
imp 27127 27130
imp 27131 89
imp 27132 89
all 27133
imp 27134 89
imp 27135 89
all 27136
imp 27137 89
imp 27138 89
all 27139
imp 27140 89
imp 27141 89
all 27142
imp 27143 89
imp 27126 27144
imp 27145 89
imp 27122 27146
imp 27147 89
imp 27121 27148
spec 435 373 4718
spec 27149 168 27150
= 1644 6
imp 27152 89
all 27153
imp 27154 89
imp 22279 27155
spec 175 373 4718
spec 27156 17 27157
mp 1765 27158 4718
mp 1977 27151 27159
subst 26857 0 8 27117 27160
mp 2031 4718 27161
intro 27162
mp 26263 27083 27163
intro 27164
dne 27165
intro 27166
intro 27167
gen 27168
gen 27169
gen 27170
gen 27171
mp 2037 26262 27172
intro 27173
spec 1031 1 4718
* 52 51
= 27176 1
= 11317 5
= 14212 17
= 1283 5
imp 27180 26884
imp 1341 27181
imp 1437 27182
imp 1437 27183
imp 27179 27184
= 14214 112
imp 23741 89
imp 372 27187
imp 27188 89
imp 27189 89
imp 252 27190
imp 27191 89
imp 27192 89
all 27193
imp 27194 89
imp 27195 89
all 27196
imp 27197 89
imp 3306 89
imp 372 27199
imp 27200 89
imp 27201 89
imp 252 27202
imp 27203 89
imp 27204 89
all 27205
imp 27206 89
imp 27207 89
all 27208
imp 27209 89
imp 13702 1231
imp 1538 1288
imp 27212 89
imp 27213 89
imp 1796 27214
imp 27215 89
imp 27216 89
imp 13708 27217
imp 27218 89
imp 27219 89
all 27220
imp 27221 89
imp 27222 89
all 27223
imp 27224 89
imp 27225 89
all 27226
imp 27227 89
imp 27228 89
all 27229
imp 27230 89
imp 13707 27231
imp 27232 89
imp 27211 27233
imp 27234 89
imp 1284 27235
imp 1341 27236
imp 27210 27237
imp 27198 27238
imp 27186 27239
all 27240
= 15049 127
imp 4408 1231
imp 2164 1288
imp 27244 89
imp 27245 89
imp 1503 27246
imp 27247 89
imp 27248 89
imp 4414 27249
imp 27250 89
imp 27251 89
all 27252
imp 27253 89
imp 27254 89
all 27255
imp 27256 89
imp 27257 89
all 27258
imp 27259 89
imp 27260 89
all 27261
imp 27262 89
imp 4413 27263
imp 27264 89
imp 27243 27265
imp 27266 89
imp 1284 27267
imp 1341 27268
imp 365 27269
imp 1258 27270
imp 27242 27271
all 27272
all 27273
imp 13527 1231
imp 1184 1288
imp 27276 89
imp 27277 89
imp 2480 27278
imp 27279 89
imp 27280 89
imp 13533 27281
imp 27282 89
imp 27283 89
all 27284
imp 27285 89
imp 27286 89
all 27287
imp 27288 89
imp 27289 89
all 27290
imp 27291 89
imp 27292 89
all 27293
imp 27294 89
imp 13532 27295
imp 27296 89
imp 27275 27297
imp 27298 89
imp 1284 27299
imp 403 27300
imp 1094 27301
imp 326 27302
imp 4365 27303
all 27304
all 27305
all 27306
= 1097 337
imp 27308 89
all 27309
imp 27310 89
imp 27311 1102
= 2818 337
imp 27313 89
all 27314
imp 27315 89
= 2823 253
imp 2848 1190
imp 27318 89
imp 27319 89
imp 1147 27320
imp 27321 89
imp 27322 89
imp 27317 27323
imp 27324 89
imp 27325 89
all 27326
imp 27327 89
imp 27328 89
all 27329
imp 27330 89
imp 27331 89
all 27332
imp 27333 89
imp 27334 89
all 27335
imp 27336 89
imp 27316 27337
imp 27338 89
imp 27312 27339
imp 27340 89
imp 1096 27341
imp 403 27342
imp 1820 27343
imp 1070 27344
imp 13653 27345
all 27346
all 27347
all 27348
all 27349
= 2092 375
imp 27351 89
all 27352
imp 27353 89
imp 27354 1102
= 1104 298
imp 27356 89
all 27357
imp 27358 89
= 1109 1035
imp 2140 1193
imp 27361 89
imp 27362 89
imp 27360 27363
imp 27364 89
imp 27365 89
all 27366
imp 27367 89
imp 27368 89
all 27369
imp 27370 89
imp 27371 89
all 27372
imp 27373 89
imp 27374 89
all 27375
imp 27376 89
imp 27359 27377
imp 27378 89
imp 27355 27379
imp 27380 89
imp 1096 27381
imp 403 27382
imp 1094 27383
imp 1796 27384
imp 25264 27385
all 27386
all 27387
all 27388
all 27389
all 27390
spec 1225 5 4718
spec 27391 5 27392
spec 27350 51 27393
spec 27307 0 27394
spec 27274 1 27395
spec 27241 1 27396
spec 27185 51 27397
add0 5
law 27399
mp 27178 27398 27400
mp 987 27401 4718
mp 987 27402 4718
mp 455 27403 4718
* 5 51
* 27405 51
= 27406 1
spec 53 1 4718
= 27406 52
refl 27176
law 27410
subst 27409 52 1 27408 27411
subst 27407 52 1 27408 27412
mp 27177 27404 27413
mp 13643 4718 27414
intro 27415
gen 27416
mp 1030 27175 27417
intro 27418
dne 27419
gen 27420
mp 1902 27174 27421
intro 27422
imp 17223 89
imp 295 27424
imp 27425 89
imp 27426 89
imp 252 27427
imp 27428 89
imp 27429 89
all 27430
imp 27431 89
imp 27432 89
all 27433
imp 27434 89
imp 27435 89
all 27436
spec 1031 127 4718
imp 403 89
all 27439
spec 1031 17 4718
= 69 193
imp 27442 89
all 27443
= 59 0
imp 27445 89
spec 198 59 4718
= 0 59
imp 469 25447
spec 189 0 4718
spec 27449 59 27450
= 456 148
imp 27452 89
all 27453
imp 27454 89
imp 469 27455
imp 716 27456
spec 476 5 4718
spec 27457 1 27458
imp 16316 89
imp 1510 27460
imp 27461 89
imp 27462 89
imp 252 27463
imp 27464 89
imp 27465 89
all 27466
imp 27467 89
imp 27468 89
all 27469
imp 27470 89
imp 27471 469
spec 1726 375 4718
spec 27472 5 27473
mp 1820 27474 4718
mp 465 27459 27475
imp 4477 89
imp 334 27477
imp 27478 89
imp 27479 89
imp 252 27480
imp 27481 89
imp 27482 89
all 27483
imp 27484 89
imp 27485 89
all 27486
imp 27487 89
imp 27488 469
spec 1726 112 4718
spec 27489 1 27490
mp 403 27491 4718
mp 469 27476 27492
mp 473 27451 27493
subst 18923 59 0 4718 16881
mp 27448 27494 27495
intro 27496
mp 27446 27447 27497
= 375 234
* 375 193
* 234 193
= 27500 27501
* 337 193
= 27503 27500
= 337 375
imp 27504 27505
* 298 193
= 27507 221
= 298 5
imp 27508 27509
all 27510
spec 229 375 4718
spec 27511 234 27512
spec 27506 1 27513
= 6701 6028
* 337 572
= 27516 1
* 69 375
* 234 69
* 572 337
= 27520 1
* 69 234
* 572 375
= 27523 1
* 17 234
* 5 27525
* 375 572
= 1 27527
= 27527 1
* 234 18936
* 17 112
* 375 27531
= 27532 1
* 5 20931
* 17 21351
= 27535 70
* 1 375
= 6028 27537
spec 66 234 4718
spec 27538 17 27539
refl 27534
law 27541
subst 27536 20931 27525 27540 27542
* 5 234
* 27544 17
* 9113 1
* 17 6028
= 27546 27547
* 148 1
* 112 59
= 27549 27550
all 27551
spec 86 5 4718
spec 27552 234 27553
spec 27548 17 27554
* 234 5
* 27556 17
* 9242 112
= 27558 16641
spec 27538 5 27539
refl 27557
law 27561
subst 27559 27556 27544 27560 27562
= 1 27558
* 9242 1
* 375 70
= 27565 27566
* 6037 1
* 337 59
= 27568 27569
all 27570
spec 86 234 4718
spec 27571 5 27572
spec 27567 17 27573
subst 27564 27557 27530 27574 27562
subst 27533 27557 27545 27563 27575
subst 27533 27545 27534 27555 27576
subst 27533 27534 27526 27543 27577
= 27527 6028
= 478 16641
spec 66 17 4718
spec 27580 5 27581
refl 27519
law 27583
subst 27579 69 18936 27582 27584
subst 27529 27530 27526 27578 27585
subst 27528 27519 27526 27586 27584
* 18936 234
* 27531 1
* 17 478
= 27589 27590
spec 27552 17 27553
spec 27591 234 27592
= 27523 27537
refl 27522
law 27595
subst 27594 69 18936 27582 27596
subst 27524 27588 27526 27593 27597
subst 27524 27526 27519 27587 27598
= 1 27523
= 2446 1478
imp 27601 89
all 27602
imp 27603 89
+ 1483 375
= 17 27605
imp 27606 89
all 27607
imp 27608 89
imp 27609 89
imp 27604 27610
imp 27611 89
imp 27612 89
imp 1475 27613
imp 27614 89
imp 27615 89
imp 252 27616
imp 27617 89
imp 27618 89
all 27619
imp 27620 89
imp 27621 89
all 27622
imp 27623 89
= 4826 298
imp 3608 19022
* 59 327
= 27627 17
imp 27628 89
imp 403 27629
imp 27630 89
imp 27631 89
imp 3640 27632
imp 27633 89
imp 27634 89
imp 3000 27635
imp 27636 89
imp 27637 89
imp 3616 27638
imp 27639 89
imp 27640 89
all 27641
imp 27642 89
imp 27643 89
all 27644
imp 27645 89
imp 27646 89
all 27647
imp 27648 89
imp 27649 89
all 27650
imp 27651 89
imp 3614 27652
imp 27653 89
imp 27626 27654
imp 27655 89
imp 4604 18130
* 59 253
= 27658 17
imp 27659 89
imp 403 27660
imp 27661 89
imp 27662 89
imp 4636 27663
imp 27664 89
imp 27665 89
imp 2621 27666
imp 27667 89
imp 27668 89
imp 4612 27669
imp 27670 89
imp 27671 89
all 27672
imp 27673 89
imp 27674 89
all 27675
imp 27676 89
imp 27677 89
all 27678
imp 27679 89
imp 27680 89
all 27681
imp 27682 89
imp 4610 27683
imp 27684 89
imp 27657 27685
imp 27686 89
= 5192 327
= 1097 1159
imp 27689 89
all 27690
imp 27691 89
+ 1164 337
= 17 27693
imp 27694 89
all 27695
imp 27696 89
imp 27697 89
imp 27692 27698
imp 27699 89
imp 27700 89
imp 1155 27701
imp 27702 89
imp 27703 89
imp 252 27704
imp 27705 89
imp 27706 89
all 27707
imp 27708 89
imp 27709 89
all 27710
imp 27711 89
* 478 375
= 27713 127
imp 27435 27714
imp 27624 27715
imp 27712 27716
imp 27688 27717
imp 27687 27718
imp 3532 6307
* 59 1035
= 27721 17
imp 27722 89
imp 403 27723
imp 27724 89
imp 27725 89
imp 3564 27726
imp 27727 89
imp 27728 89
imp 2373 27729
imp 27730 89
imp 27731 89
imp 3540 27732
imp 27733 89
imp 27734 89
all 27735
imp 27736 89
imp 27737 89
all 27738
imp 27739 89
imp 27740 89
all 27741
imp 27742 89
imp 27743 89
all 27744
imp 27745 89
imp 3538 27746
imp 27747 89
imp 27720 27748
imp 27749 89
= 5456 253
= 2092 1122
imp 27752 89
all 27753
imp 27754 89
+ 1127 298
= 17 27756
imp 27757 89
all 27758
imp 27759 89
imp 27760 89
imp 27755 27761
imp 27762 89
imp 27763 89
imp 1118 27764
imp 27765 89
imp 27766 89
imp 252 27767
imp 27768 89
imp 27769 89
all 27770
imp 27771 89
imp 27772 89
all 27773
imp 27774 89
= 374 1045
imp 27776 89
all 27777
imp 27778 89
+ 1050 112
= 17 27780
imp 27781 89
all 27782
imp 27783 89
imp 27784 89
imp 27779 27785
imp 27786 89
imp 27787 89
imp 1042 27788
imp 27789 89
imp 27790 89
imp 252 27791
imp 27792 89
imp 27793 89
all 27794
imp 27795 89
imp 27796 89
all 27797
imp 27798 89
= 16787 234
imp 27799 27800
imp 1184 27801
imp 27775 27802
imp 27751 27803
imp 27750 27804
all 27805
imp 3889 6420
* 59 1156
= 27808 17
imp 27809 89
imp 403 27810
imp 27811 89
imp 27812 89
imp 3921 27813
imp 27814 89
imp 27815 89
imp 3214 27816
imp 27817 89
imp 27818 89
imp 3897 27819
imp 27820 89
imp 27821 89
all 27822
imp 27823 89
imp 27824 89
all 27825
imp 27826 89
imp 27827 89
all 27828
imp 27829 89
imp 27830 89
all 27831
imp 27832 89
imp 3895 27833
imp 27834 89
imp 27807 27835
imp 27836 89
= 5735 1035
imp 27471 1186
imp 2848 27839
imp 2140 27840
imp 27838 27841
imp 27837 27842
all 27843
all 27844
imp 2690 6773
* 59 1119
= 27847 17
imp 27848 89
imp 403 27849
imp 27850 89
imp 27851 89
imp 2770 27852
imp 27853 89
imp 27854 89
imp 2734 27855
imp 27856 89
imp 27857 89
imp 2698 27858
imp 27859 89
imp 27860 89
all 27861
imp 27862 89
imp 27863 89
all 27864
imp 27865 89
imp 27866 89
all 27867
imp 27868 89
imp 27869 89
all 27870
imp 27871 89
imp 2696 27872
imp 27873 89
imp 27846 27874
imp 27875 89
imp 403 27628
imp 3640 27877
imp 3000 27878
imp 3616 27879
imp 27876 27880
all 27881
all 27882
all 27883
imp 3071 1102
imp 3139 1190
imp 27886 89
imp 27887 89
imp 3115 27888
imp 27889 89
imp 27890 89
imp 3079 27891
imp 27892 89
imp 27893 89
all 27894
imp 27895 89
imp 27896 89
all 27897
imp 27898 89
imp 27899 89
all 27900
imp 27901 89
imp 27902 89
all 27903
imp 27904 89
imp 3077 27905
imp 27906 89
imp 27885 27907
imp 27908 89
imp 4636 1443
imp 2621 27910
imp 4612 27911
imp 27909 27912
all 27913
all 27914
all 27915
all 27916
imp 18619 1102
imp 11655 1193
imp 27919 89
imp 27920 89
imp 18625 27921
imp 27922 89
imp 27923 89
all 27924
imp 27925 89
imp 27926 89
all 27927
imp 27928 89
imp 27929 89
all 27930
imp 27931 89
imp 27932 89
all 27933
imp 27934 89
imp 18624 27935
imp 27936 89
imp 27918 27937
imp 27938 89
= 1033 1148
imp 2373 1444
imp 27940 27941
imp 27939 27942
all 27943
all 27944
all 27945
all 27946
all 27947
spec 1453 298 4718
spec 27948 337 27949
spec 27917 234 27950
spec 27884 127 27951
spec 27845 112 27952
spec 27806 17 27953
spec 27719 5 27954
mp 27656 27955 4718
mp 27625 27956 4718
mp 27624 27957 4718
mp 1796 27958 4718
mp 365 27959 4718
subst 27600 27522 112 27960 27596
subst 13404 27522 27519 27599 27961
imp 3608 18130
imp 3640 27663
imp 27964 89
imp 27965 89
imp 3000 27966
imp 27967 89
imp 27968 89
imp 3616 27969
imp 27970 89
imp 27971 89
all 27972
imp 27973 89
imp 27974 89
all 27975
imp 27976 89
imp 27977 89
all 27978
imp 27979 89
imp 27980 89
all 27981
imp 27982 89
imp 3614 27983
imp 27984 89
imp 27963 27985
imp 27986 89
imp 4604 6307
imp 4636 27726
imp 27989 89
imp 27990 89
imp 2621 27991
imp 27992 89
imp 27993 89
imp 4612 27994
imp 27995 89
imp 27996 89
all 27997
imp 27998 89
imp 27999 89
all 28000
imp 28001 89
imp 28002 89
all 28003
imp 28004 89
imp 28005 89
all 28006
imp 28007 89
imp 4610 28008
imp 28009 89
imp 27988 28010
imp 28011 89
* 478 337
= 28013 127
imp 27435 28014
imp 27624 28015
imp 27712 28016
imp 27688 28017
imp 28012 28018
imp 3532 6420
imp 3564 27813
imp 28021 89
imp 28022 89
imp 2373 28023
imp 28024 89
imp 28025 89
imp 3540 28026
imp 28027 89
imp 28028 89
all 28029
imp 28030 89
imp 28031 89
all 28032
imp 28033 89
imp 28034 89
all 28035
imp 28036 89
imp 28037 89
all 28038
imp 28039 89
imp 3538 28040
imp 28041 89
imp 28020 28042
imp 28043 89
= 1185 234
imp 27799 28045
imp 1184 28046
imp 27775 28047
imp 27751 28048
imp 28044 28049
all 28050
imp 3889 6773
imp 3921 27852
imp 28053 89
imp 28054 89
imp 3214 28055
imp 28056 89
imp 28057 89
imp 3897 28058
imp 28059 89
imp 28060 89
all 28061
imp 28062 89
imp 28063 89
all 28064
imp 28065 89
imp 28066 89
all 28067
imp 28068 89
imp 28069 89
all 28070
imp 28071 89
imp 3895 28072
imp 28073 89
imp 28052 28074
imp 28075 89
imp 27471 27628
imp 2848 28077
imp 2140 28078
imp 27838 28079
imp 28076 28080
all 28081
all 28082
= 253 0
imp 2690 28084
* 59 1148
= 28086 17
imp 28087 89
imp 403 28088
imp 28089 89
imp 28090 89
imp 2770 28091
imp 28092 89
imp 28093 89
imp 2734 28094
imp 28095 89
imp 28096 89
imp 2698 28097
imp 28098 89
imp 28099 89
all 28100
imp 28101 89
imp 28102 89
all 28103
imp 28104 89
imp 28105 89
all 28106
imp 28107 89
imp 28108 89
all 28109
imp 28110 89
imp 2696 28111
imp 28112 89
imp 28085 28113
imp 28114 89
imp 403 27659
imp 3640 28116
imp 3000 28117
imp 3616 28118
imp 28115 28119
all 28120
all 28121
all 28122
spec 27917 375 27950
spec 28123 127 28124
spec 28083 112 28125
spec 28051 17 28126
spec 28019 5 28127
mp 27987 28128 4718
mp 27625 28129 4718
mp 27624 28130 4718
mp 1796 28131 4718
mp 365 28132 4718
subst 27521 112 27519 27962 28133
* 5 9113
= 1 27520
* 18936 375
spec 27591 375 27592
= 27520 9233
refl 27518
law 28140
subst 28139 69 18936 27582 28141
subst 27521 28137 28135 28138 28142
subst 28136 27518 28135 28143 28141
* 375 18936
* 337 27531
= 28146 1
* 5 9242
* 17 9244
= 28149 70
refl 28148
law 28151
subst 28150 9242 9113 9256 28152
* 5 375
* 28154 17
* 17 337
* 28156 1
* 17 6701
= 28157 28158
spec 27552 375 27553
spec 28159 17 28160
* 4722 17
* 4774 112
= 28163 16641
spec 9234 5 9235
refl 28162
law 28166
subst 28164 4722 28154 28165 28167
= 1 28163
* 4774 1
* 337 70
= 28170 28171
spec 9183 5 9184
spec 28172 17 28173
subst 28169 28162 28145 28174 28167
subst 28147 28162 28155 28168 28175
subst 28147 28155 28148 28161 28176
subst 28147 28148 28135 28153 28177
= 27516 6701
* 375 69
refl 28180
law 28181
subst 28179 69 18936 27582 28182
subst 27517 28145 28135 28178 28183
subst 27517 28135 27518 28144 28184
subst 27517 27518 27519 28134 28185
subst 27515 69 193 4718 28186
mp 27502 27514 28187
mp 27499 4718 28188
intro 28189
gen 28190
mp 27444 27498 28191
intro 28192
dne 28193
mp 16252 4718 28194
intro 28195
gen 28196
mp 27440 27441 28197
intro 28198
dne 28199
mp 16251 4718 28200
intro 28201
gen 28202
mp 27437 27438 28203
intro 28204
dne 28205
mp 13403 4718 28206
intro 28207
gen 28208
mp 27437 27438 28209
intro 28210
dne 28211
mp 37 4718 28212
intro 28213
gen 28214
mp 1769 26280 28215
intro 28216
dne 28217
mp 104 4718 28218
intro 28219
spec 27086 1 27087
mp 1765 28221 4718
mp 1869 28222 4718
subst 4597 1 0 28223 8527
subst 2799 0 1 28224 27090
mp 104 4718 28225
intro 28226
mp 26263 28220 28227
intro 28228
dne 28229
intro 28230
intro 28231
gen 28232
gen 28233
gen 28234
gen 28235
mp 1875 27423 28236
intro 28237
mp 1732 4718 4718
intro 28239
intro 28240
mp 1755 4718 28241
intro 28242
dne 28243
mp 1731 28244 4718
intro 28245
intro 28246
gen 28247
gen 28248
gen 28249
mp 1761 28238 28250
intro 28251
imp 1368 469
all 28253
imp 1726 28254
all 28255
imp 1341 469
all 28257
ind 1726
spec 1343 1 4718
mp 1341 28260 4718
subst 4597 1 51 28261 8527
spec 460 0 4718
subst 469 51 1 28262 28263
intro 28264
gen 28265
mp 28258 28259 28266
= 169 338
imp 28268 89
all 28269
imp 28270 89
imp 28271 292
all 28272
all 28273
imp 13854 89
imp 28274 28275
imp 28276 89
imp 28277 89
imp 252 28278
imp 28279 89
imp 28280 89
all 28281
imp 28282 89
imp 28283 89
all 28284
imp 28285 89
= 5 527
imp 28287 89
imp 403 28288
imp 28289 89
imp 28290 89
all 28291
imp 28292 89
imp 28286 28293
spec 1412 5 4718
spec 28294 1 28295
mp 1368 28296 4718
subst 8303 5 1403 4718 8394
= 456 335
imp 28299 89
all 28300
imp 28301 89
= 456 786
imp 28303 89
all 28304
imp 28305 89
imp 469 28306
imp 28302 28307
spec 476 168 4718
spec 28308 1 28309
spec 460 17 4718
mp 11439 28310 28311
imp 403 469
spec 28313 1 4718
mp 1402 28314 4718
mp 469 28312 28315
subst 469 1403 5 28298 28316
intro 28317
mp 1404 4718 4718
intro 28319
intro 28320
mp 1406 4718 28321
intro 28322
dne 28323
mp 1404 28318 28324
intro 28325
mp 1402 4718 4718
intro 28327
intro 28328
mp 1406 4718 28329
intro 28330
dne 28331
mp 1402 28326 28332
intro 28333
mp 1407 28334 4718
mp 465 4718 28335
intro 28336
gen 28337
mp 1409 28297 28338
intro 28339
dne 28340
intro 28341
gen 28342
intro 28343
gen 28344
mp 28256 28267 28345
mp 1727 28252 28346
intro 28347
imp 26419 25732
imp 25933 25744
imp 28350 89
imp 28351 89
imp 25677 28352
imp 28353 89
imp 28354 89
imp 26426 28355
imp 28356 89
imp 28357 89
all 28358
imp 28359 89
imp 28360 89
all 28361
imp 28362 89
imp 28363 89
all 28364
imp 28365 89
imp 28366 89
all 28367
imp 28368 89
imp 26425 28369
imp 28370 89
imp 28349 28371
imp 28372 89
= 15031 0
imp 26549 28374
* 59 5193
= 28376 17
imp 28377 89
imp 403 28378
imp 28379 89
imp 28380 89
imp 26521 28381
imp 28382 89
imp 28383 89
imp 25999 28384
imp 28385 89
imp 28386 89
imp 26555 28387
imp 28388 89
imp 28389 89
all 28390
imp 28391 89
imp 28392 89
all 28393
imp 28394 89
imp 28395 89
all 28396
imp 28397 89
imp 28398 89
all 28399
imp 28400 89
imp 26554 28401
imp 28402 89
imp 28375 28403
imp 28404 89
imp 26648 11212
* 59 5457
= 28407 17
imp 28408 89
imp 403 28409
imp 28410 89
imp 28411 89
imp 26620 28412
imp 28413 89
imp 28414 89
imp 26130 28415
imp 28416 89
imp 28417 89
imp 26654 28418
imp 28419 89
imp 28420 89
all 28421
imp 28422 89
imp 28423 89
all 28424
imp 28425 89
imp 28426 89
all 28427
imp 28428 89
imp 28429 89
all 28430
imp 28431 89
imp 26653 28432
imp 28433 89
imp 28406 28434
imp 28435 89
* 296 1
* 377 28437
* 28438 233
* 338 17
= 28439 28440
* 299 112
s 28442
+ 28443 1
= 28444 11260
imp 28445 89
all 28446
imp 28447 89
+ 11265 28442
= 17 28449
imp 28450 89
all 28451
imp 28452 89
imp 28453 89
imp 28448 28454
imp 28455 89
imp 28456 89
imp 11257 28457
imp 28458 89
imp 28459 89
imp 252 28460
imp 28461 89
imp 28462 89
all 28463
imp 28464 89
imp 28465 89
all 28466
imp 28467 89
* 1043 127
s 28469
+ 28470 1
= 28471 1923
imp 28472 89
all 28473
imp 28474 89
+ 1928 28469
= 17 28476
imp 28477 89
all 28478
imp 28479 89
imp 28480 89
imp 28475 28481
imp 28482 89
imp 28483 89
imp 1920 28484
imp 28485 89
imp 28486 89
imp 252 28487
imp 28488 89
imp 28489 89
all 28490
imp 28491 89
imp 28492 89
all 28493
imp 28494 89
* 1511 234
s 28496
+ 28497 1
= 28498 1589
imp 28499 89
all 28500
imp 28501 89
+ 1594 28496
= 17 28503
imp 28504 89
all 28505
imp 28506 89
imp 28507 89
imp 28502 28508
imp 28509 89
imp 28510 89
imp 1586 28511
imp 28512 89
imp 28513 89
imp 252 28514
imp 28515 89
imp 28516 89
all 28517
imp 28518 89
imp 28519 89
all 28520
imp 28521 89
= 13766 338
= 13783 299
* 1476 375
s 28525
+ 28526 1
= 28527 1660
imp 28528 89
all 28529
imp 28530 89
+ 1665 28525
= 17 28532
imp 28533 89
all 28534
imp 28535 89
imp 28536 89
imp 28531 28537
imp 28538 89
imp 28539 89
imp 1657 28540
imp 28541 89
imp 28542 89
imp 252 28543
imp 28544 89
imp 28545 89
all 28546
imp 28547 89
imp 28548 89
all 28549
imp 28550 89
imp 11518 89
imp 1920 28552
imp 28553 89
imp 28554 89
imp 252 28555
imp 28556 89
imp 28557 89
all 28558
imp 28559 89
imp 28560 89
all 28561
imp 28562 89
* 28440 1
* 28564 1686
= 28565 28442
= 26747 299
imp 28567 89
all 28568
imp 28569 89
= 1686 0
imp 28570 28571
= 2092 1043
imp 28573 89
all 28574
imp 28575 89
+ 1476 112
= 28577 1157
= 336 13180
imp 28579 89
all 28580
imp 28581 89
+ 13185 127
= 17 28583
imp 28584 89
all 28585
imp 28586 89
imp 28587 89
imp 28582 28588
imp 28589 89
imp 28590 89
imp 26106 28591
imp 28592 89
imp 28593 89
imp 252 28594
imp 28595 89
imp 28596 89
all 28597
imp 28598 89
imp 28599 89
all 28600
imp 28601 89
* 59 5736
= 28603 17
imp 28604 89
imp 403 28605
imp 28606 89
imp 28607 89
imp 28602 28608
imp 28609 89
imp 28610 89
imp 26792 28611
imp 28612 89
imp 28613 89
imp 28578 28614
imp 28615 89
imp 28616 89
all 28617
imp 28618 89
imp 28619 89
all 28620
imp 28621 89
imp 28622 89
all 28623
imp 28624 89
imp 28625 89
all 28626
imp 28627 89
imp 28576 28628
imp 28629 89
imp 28572 28630
imp 28631 89
imp 28566 28632
imp 28563 28633
imp 28522 28634
imp 28551 28635
imp 28524 28636
+ 299 338
= 28638 1043
* 1157 337
s 28640
+ 28641 1
= 28642 13036
imp 28643 89
all 28644
imp 28645 89
+ 13041 28640
= 17 28647
imp 28648 89
all 28649
imp 28650 89
imp 28651 89
imp 28646 28652
imp 28653 89
imp 28654 89
imp 25653 28655
imp 28656 89
imp 28657 89
imp 252 28658
imp 28659 89
imp 28660 89
all 28661
imp 28662 89
imp 28663 89
all 28664
imp 28665 89
imp 11967 89
imp 1586 28667
imp 28668 89
imp 28669 89
imp 252 28670
imp 28671 89
imp 28672 89
all 28673
imp 28674 89
imp 28675 89
all 28676
imp 28677 89
= 25739 28469
+ 1587 1
= 28680 1043
imp 28681 89
all 28682
imp 28683 89
= 4827 0
imp 28684 28685
= 2955 1511
imp 28687 89
all 28688
imp 28689 89
+ 1157 112
= 28691 1120
= 169 2743
imp 28693 89
all 28694
imp 28695 89
imp 28696 292
all 28697
all 28698
s 2594
* 28700 5
s 28701
= 297 28702
imp 28703 89
all 28704
imp 28705 89
* 1 28702
+ 28707 234
= 17 28708
imp 28709 89
all 28710
imp 28711 89
imp 28712 89
imp 28706 28713
imp 28714 89
imp 28715 89
imp 28699 28716
imp 28717 89
imp 28718 89
imp 252 28719
imp 28720 89
imp 28721 89
all 28722
imp 28723 89
imp 28724 89
all 28725
imp 28726 89
= 336 26767
imp 28728 89
all 28729
imp 28730 89
+ 26772 127
= 17 28732
imp 28733 89
all 28734
imp 28735 89
imp 28736 89
imp 28731 28737
imp 28738 89
imp 28739 89
imp 26764 28740
imp 28741 89
imp 28742 89
imp 252 28743
imp 28744 89
imp 28745 89
all 28746
imp 28747 89
imp 28748 89
all 28749
imp 28750 89
* 59 5985
= 28752 17
imp 28753 89
imp 403 28754
imp 28755 89
imp 28756 89
imp 28751 28757
imp 28758 89
imp 28759 89
imp 28727 28760
imp 28761 89
imp 28762 89
imp 28692 28763
imp 28764 89
imp 28765 89
all 28766
imp 28767 89
imp 28768 89
all 28769
imp 28770 89
imp 28771 89
all 28772
imp 28773 89
imp 28774 89
all 28775
imp 28776 89
imp 28690 28777
imp 28778 89
imp 28686 28779
imp 28780 89
imp 28679 28781
imp 28678 28782
imp 25933 28783
imp 28666 28784
imp 28639 28785
all 28786
+ 1043 299
= 28788 1511
= 374 1660
imp 28790 89
all 28791
imp 28792 89
+ 1665 112
= 17 28794
imp 28795 89
all 28796
imp 28797 89
imp 28798 89
imp 28793 28799
imp 28800 89
imp 28801 89
imp 1657 28802
imp 28803 89
imp 28804 89
imp 252 28805
imp 28806 89
imp 28807 89
all 28808
imp 28809 89
imp 28810 89
all 28811
imp 28812 89
+ 1658 1
= 28814 1511
imp 28815 89
all 28816
imp 28817 89
= 5193 0
imp 28818 28819
= 2575 1476
imp 28821 89
all 28822
imp 28823 89
+ 1120 112
= 28825 2113
= 169 2707
imp 28827 89
all 28828
imp 28829 89
imp 28830 292
all 28831
all 28832
s 2346
* 28834 5
s 28835
= 297 28836
imp 28837 89
all 28838
imp 28839 89
* 1 28836
+ 28841 234
= 17 28842
imp 28843 89
all 28844
imp 28845 89
imp 28846 89
imp 28840 28847
imp 28848 89
imp 28849 89
imp 28833 28850
imp 28851 89
imp 28852 89
imp 252 28853
imp 28854 89
imp 28855 89
all 28856
imp 28857 89
imp 28858 89
all 28859
imp 28860 89
= 336 28702
imp 28862 89
all 28863
imp 28864 89
+ 28707 127
= 17 28866
imp 28867 89
all 28868
imp 28869 89
imp 28870 89
imp 28865 28871
imp 28872 89
imp 28873 89
imp 28699 28874
imp 28875 89
imp 28876 89
imp 252 28877
imp 28878 89
imp 28879 89
all 28880
imp 28881 89
imp 28882 89
all 28883
imp 28884 89
* 59 6033
= 28886 17
imp 28887 89
imp 403 28888
imp 28889 89
imp 28890 89
imp 28885 28891
imp 28892 89
imp 28893 89
imp 28861 28894
imp 28895 89
imp 28896 89
imp 28826 28897
imp 28898 89
imp 28899 89
all 28900
imp 28901 89
imp 28902 89
all 28903
imp 28904 89
imp 28905 89
all 28906
imp 28907 89
imp 28908 89
all 28909
imp 28910 89
imp 28824 28911
imp 28912 89
imp 28820 28913
imp 28914 89
imp 28377 28915
imp 28813 28916
imp 26521 28917
imp 25999 28918
imp 28789 28919
all 28920
all 28921
+ 13034 1
= 28923 1476
imp 28924 89
all 28925
imp 28926 89
= 5457 0
imp 28927 28928
= 2326 1157
imp 28930 89
all 28931
imp 28932 89
+ 2113 112
= 28934 2973
= 169 3088
imp 28936 89
all 28937
imp 28938 89
imp 28939 292
all 28940
all 28941
s 2743
* 28943 5
s 28944
= 297 28945
imp 28946 89
all 28947
imp 28948 89
* 1 28945
+ 28950 234
= 17 28951
imp 28952 89
all 28953
imp 28954 89
imp 28955 89
imp 28949 28956
imp 28957 89
imp 28958 89
imp 28942 28959
imp 28960 89
imp 28961 89
imp 252 28962
imp 28963 89
imp 28964 89
all 28965
imp 28966 89
imp 28967 89
all 28968
imp 28969 89
= 336 28836
imp 28971 89
all 28972
imp 28973 89
+ 28841 127
= 17 28975
imp 28976 89
all 28977
imp 28978 89
imp 28979 89
imp 28974 28980
imp 28981 89
imp 28982 89
imp 28833 28983
imp 28984 89
imp 28985 89
imp 252 28986
imp 28987 89
imp 28988 89
all 28989
imp 28990 89
imp 28991 89
all 28992
imp 28993 89
+ 1156 1035
* 59 28995
= 28996 17
imp 28997 89
imp 403 28998
imp 28999 89
imp 29000 89
imp 28994 29001
imp 29002 89
imp 29003 89
imp 28970 29004
imp 29005 89
imp 29006 89
imp 28935 29007
imp 29008 89
imp 29009 89
all 29010
imp 29011 89
imp 29012 89
all 29013
imp 29014 89
imp 29015 89
all 29016
imp 29017 89
imp 29018 89
all 29019
imp 29020 89
imp 28933 29021
imp 29022 89
imp 28929 29023
imp 29024 89
imp 28408 29025
imp 403 29026
imp 26620 29027
imp 26130 29028
imp 26654 29029
all 29030
all 29031
all 29032
+ 13105 1
= 29034 1157
imp 29035 89
all 29036
imp 29037 89
imp 29038 1102
= 3180 1120
imp 29040 89
all 29041
imp 29042 89
+ 2973 112
= 29044 2594
= 169 3368
imp 29046 89
all 29047
imp 29048 89
imp 29049 292
all 29050
all 29051
s 2707
* 29053 5
s 29054
= 297 29055
imp 29056 89
all 29057
imp 29058 89
* 1 29055
+ 29060 234
= 17 29061
imp 29062 89
all 29063
imp 29064 89
imp 29065 89
imp 29059 29066
imp 29067 89
imp 29068 89
imp 29052 29069
imp 29070 89
imp 29071 89
imp 252 29072
imp 29073 89
imp 29074 89
all 29075
imp 29076 89
imp 29077 89
all 29078
imp 29079 89
= 336 28945
imp 29081 89
all 29082
imp 29083 89
+ 28950 127
= 17 29085
imp 29086 89
all 29087
imp 29088 89
imp 29089 89
imp 29084 29090
imp 29091 89
imp 29092 89
imp 28942 29093
imp 29094 89
imp 29095 89
imp 252 29096
imp 29097 89
imp 29098 89
all 29099
imp 29100 89
imp 29101 89
all 29102
imp 29103 89
imp 29104 1190
imp 29105 89
imp 29106 89
imp 29080 29107
imp 29108 89
imp 29109 89
imp 29045 29110
imp 29111 89
imp 29112 89
all 29113
imp 29114 89
imp 29115 89
all 29116
imp 29117 89
imp 29118 89
all 29119
imp 29120 89
imp 29121 89
all 29122
imp 29123 89
imp 29043 29124
imp 29125 89
imp 29039 29126
imp 29127 89
imp 1096 29128
imp 403 29129
imp 28602 29130
imp 26792 29131
imp 28578 29132
all 29133
all 29134
all 29135
all 29136
= 1033 1120
+ 13178 1
= 29139 375
imp 29140 89
all 29141
imp 29142 89
imp 29143 1102
= 1104 2113
imp 29145 89
all 29146
imp 29147 89
= 1109 2346
= 169 3332
imp 29150 89
all 29151
imp 29152 89
imp 29153 292
all 29154
all 29155
s 3088
* 29157 5
s 29158
= 297 29159
imp 29160 89
all 29161
imp 29162 89
* 1 29159
+ 29164 234
= 17 29165
imp 29166 89
all 29167
imp 29168 89
imp 29169 89
imp 29163 29170
imp 29171 89
imp 29172 89
imp 29156 29173
imp 29174 89
imp 29175 89
imp 252 29176
imp 29177 89
imp 29178 89
all 29179
imp 29180 89
imp 29181 89
all 29182
imp 29183 89
imp 29184 1193
imp 29185 89
imp 29186 89
imp 29149 29187
imp 29188 89
imp 29189 89
all 29190
imp 29191 89
imp 29192 89
all 29193
imp 29194 89
imp 29195 89
all 29196
imp 29197 89
imp 29198 89
all 29199
imp 29200 89
imp 29148 29201
imp 29202 89
imp 29144 29203
imp 29204 89
imp 1096 29205
imp 403 29206
imp 1094 29207
imp 28727 29208
imp 29138 29209
all 29210
all 29211
all 29212
all 29213
all 29214
spec 1225 338 4718
spec 29215 376 29216
spec 29137 233 29217
spec 29033 296 29218
spec 28922 28440 29219
spec 28787 377 29220
spec 28637 28437 29221
= 13783 1
= 14413 193
refl 4279
law 29225
subst 29224 4278 337 4718 29226
+ 234 375
+ 51 29228
+ 51 29229
= 1 14413
= 14413 1
+ 29229 51
+ 375 337
+ 51 29234
+ 29235 51
= 29236 1
+ 29228 51
+ 51 29238
+ 29234 51
+ 51 29240
= 29241 456
= 29240 1
+ 51 375
+ 234 29244
+ 375 456
+ 51 1104
= 29246 29247
+ 337 8
+ 5 2818
= 29249 29250
all 29251
spec 34 234 4718
spec 29252 51 29253
spec 29248 375 29254
+ 375 51
+ 234 29256
+ 337 51
+ 375 29258
= 29259 1104
= 2818 9776
spec 15 375 4718
spec 29261 51 29262
refl 29257
law 29264
subst 29260 29256 29244 29263 29265
+ 29234 1
+ 375 2818
= 29267 29268
+ 337 5
+ 29270 1
= 29271 29249
all 29272
spec 23 234 4718
spec 29273 375 29274
spec 29269 51 29275
subst 29243 29257 29245 29266 29276
subst 29243 29245 29229 29255 29277
refl 29239
law 29279
subst 29242 29238 29229 29278 29280
+ 29235 1
+ 51 29267
= 29282 29283
spec 15003 29228 15004
spec 29284 51 29285
subst 29237 29239 29230 29281 29286
s 29229
= 1 29236
+ 29229 0
s 29290
+ 29235 0
s 29292
= 29293 193
add0 29229
law 29295
refl 29291
law 29297
subst 29294 29290 29229 29296 29298
addS 29229 0
law 29300
subst 29237 29291 29288 29299 29301
refl 29233
law 29303
subst 29289 29233 29288 29302 29304
= 4295 1
+ 29244 234
+ 51 337
+ 29308 375
= 29309 1
+ 51 4827
+ 51 5193
= 29312 456
spec 29261 234 29262
refl 29311
law 29315
subst 29313 4827 29228 29314 29316
+ 29308 1
+ 51 2818
= 29318 29319
spec 15003 375 15004
spec 29320 234 29321
subst 29310 29311 29229 29317 29322
= 4295 8871
= 338 1
= 1 29258
= 29258 1
+ 375 0
s 29328
+ 337 0
s 29330
= 29331 193
add0 375
law 29333
refl 29329
law 29335
subst 29332 29328 375 29334 29336
addS 375 0
law 29338
subst 29327 29329 376 29337 29339
refl 29256
law 29341
subst 29326 29256 376 29340 29342
subst 29325 29256 29244 29263 29343
refl 4278
law 29345
subst 29324 376 29244 29344 29346
subst 29306 29307 29229 29323 29347
subst 29224 4278 29229 29348 29226
subst 29232 29288 29233 29305 29349
subst 29232 29233 29230 29287 29350
subst 29231 4279 29230 29351 29226
+ 51 234
+ 29244 29353
+ 29308 29244
= 29355 1
+ 375 29353
+ 51 29357
+ 337 29244
+ 51 29359
= 29360 456
= 29359 1
+ 337 456
= 29363 29319
+ 298 8
+ 5 3610
= 29365 29366
all 29367
spec 34 375 4718
spec 29368 51 29369
spec 29364 234 29370
subst 29362 29311 29229 29317 29371
refl 29358
law 29373
subst 29361 29357 29229 29372 29374
spec 29320 29353 29321
subst 29356 29358 29230 29375 29376
+ 29244 296
+ 29308 376
= 29379 29318
= 376 1
+ 234 51
= 1104 8871
spec 15 234 4718
spec 29383 51 29384
= 1 29256
= 29256 1
+ 234 0
s 29388
= 29329 193
add0 234
law 29391
refl 29389
law 29393
subst 29390 29388 234 29392 29394
addS 234 0
law 29396
subst 29387 29389 296 29395 29397
refl 29382
law 29399
subst 29386 29382 296 29398 29400
subst 29381 29382 29353 29385 29401
refl 29378
law 29403
subst 29380 296 29353 29402 29404
+ 1 376
= 13783 29406
refl 13766
law 29408
subst 29407 376 29244 29344 29409
subst 29223 29378 29354 29405 29410
subst 29223 29354 29230 29377 29411
subst 29223 29230 4279 29352 29412
subst 29223 4279 338 29227 29413
mp 28523 29222 29414
imp 16355 89
imp 1475 29416
imp 29417 89
imp 29418 89
imp 252 29419
imp 29420 89
imp 29421 89
all 29422
imp 29423 89
imp 29424 89
all 29425
imp 29426 89
* 1476 112
s 29428
+ 29429 1
= 29430 1660
imp 29431 89
all 29432
imp 29433 89
+ 1665 29428
= 17 29435
imp 29436 89
all 29437
imp 29438 89
imp 29439 89
imp 29434 29440
imp 29441 89
imp 29442 89
imp 1657 29443
imp 29444 89
imp 29445 89
imp 252 29446
imp 29447 89
imp 29448 89
all 29449
imp 29450 89
imp 29451 89
all 29452
imp 29453 89
imp 29427 29454
spec 1027 337 4718
spec 29455 17 29456
mp 1796 29457 4718
mp 28522 29415 29458
* 1511 112
s 29460
+ 29461 1
= 29462 1589
imp 29463 89
all 29464
imp 29465 89
+ 1594 29460
= 17 29467
imp 29468 89
all 29469
imp 29470 89
imp 29471 89
imp 29466 29472
imp 29473 89
imp 29474 89
imp 1586 29475
imp 29476 89
imp 29477 89
imp 252 29478
imp 29479 89
imp 29480 89
all 29481
imp 29482 89
imp 29483 89
all 29484
imp 29485 89
imp 27471 29486
spec 1027 375 4718
spec 29487 5 29488
mp 1820 29489 4718
mp 28495 29459 29490
+ 24609 1
= 29492 1923
imp 29493 89
all 29494
imp 29495 89
+ 1928 24608
= 17 29497
imp 29498 89
all 29499
imp 29500 89
imp 29501 89
imp 29496 29502
imp 29503 89
imp 29504 89
imp 1920 29505
imp 29506 89
imp 29507 89
imp 252 29508
imp 29509 89
imp 29510 89
all 29511
imp 29512 89
imp 29513 89
all 29514
imp 29515 89
imp 27799 29516
spec 1027 234 4718
spec 29517 1 29518
mp 27435 29519 4718
mp 28468 29491 29520
* 28440 377
* 29522 1686
= 29523 1
* 5 28437
* 29525 127
* 376 29526
* 377 1
* 29528 112
* 296 29529
+ 29527 29530
* 17 377
* 29532 234
* 338 29533
* 28440 5
* 29535 127
* 376 29536
+ 29534 29537
= 29538 1
* 376 17
* 296 17
+ 29540 29541
* 338 112
+ 29543 22417
* 193 112
= 29544 29545
= 1 4295
subst 29547 4278 337 4718 29346
subst 8590 337 4278 29548 8727
= 29544 1
+ 27525 9113
+ 17 29551
+ 17 29552
* 4279 17
* 14413 112
= 1 29555
= 29555 1
* 29230 17
+ 51 29235
* 29559 112
= 29560 1
* 29229 17
+ 23349 29562
* 29235 112
+ 22566 29564
= 29565 1
+ 17 29562
+ 112 29564
= 29568 113
= 29564 1
* 29228 17
+ 23349 29571
* 29234 112
+ 22566 29573
= 29574 1
+ 17 29571
+ 112 29573
= 29577 113
= 29573 1
+ 20931 9242
+ 21351 9244
= 29581 1
+ 27525 9242
* 112 375
+ 29584 9244
+ 29584 1
= 29585 29586
refl 29583
law 29588
subst 29587 9242 9113 9256 29589
+ 1 9244
= 29581 29591
refl 29580
law 29593
subst 29592 20931 27525 27540 29594
subst 29582 29583 29551 29590 29595
* 29234 1
+ 6028 6701
= 29597 29598
* 29270 1
+ 6701 59
= 29600 29601
all 29602
spec 80 234 4718
spec 29603 375 29604
spec 29599 17 29605
subst 29579 29580 29551 29596 29606
refl 29576
law 29608
subst 29578 29571 29551 29607 29609
+ 1 29573
= 29574 29611
spec 56 17 4718
refl 29572
law 29614
subst 29612 23349 17 29613 29615
subst 29575 29576 29552 29610 29616
* 29235 1
+ 55 29597
= 29618 29619
* 14999 1
+ 55 59
= 29621 29622
all 29623
spec 80 51 4718
spec 29624 29228 29625
spec 29620 17 29626
subst 29570 29572 29552 29617 29627
refl 29567
law 29629
subst 29569 29562 29552 29628 29630
+ 1 29564
= 29565 29632
refl 29563
law 29634
subst 29633 23349 17 29613 29635
subst 29566 29567 29553 29631 29636
* 29559 1
+ 55 29618
= 29638 29639
spec 29624 29229 29625
spec 29640 17 29641
subst 29561 29563 29553 29637 29642
= 29555 16641
refl 29554
law 29645
subst 29644 4279 29230 29351 29646
subst 29557 29558 29553 29643 29647
subst 29556 29554 29553 29648 29646
+ 17 9113
+ 17 27525
+ 29650 29651
+ 112 9125
+ 112 29584
+ 29653 29654
= 29655 1
+ 9113 29651
+ 17 29657
+ 9125 29654
+ 112 29659
= 29660 113
= 29659 1
+ 9113 27525
+ 17 29663
+ 9125 29584
+ 112 29665
= 29666 113
+ 1 9125
= 9138 29668
spec 15 9113 4718
spec 29669 27525 29670
refl 29664
law 29672
subst 29667 29663 29551 29671 29673
+ 9125 113
+ 112 9138
= 29675 29676
+ 9159 1
+ 5 29678
= 9162 29679
all 29680
spec 34 9113 4718
spec 29681 17 29682
spec 29677 27525 29683
subst 29662 29664 29552 29674 29684
refl 29658
law 29686
subst 29661 29657 29552 29685 29687
+ 29653 1
= 29689 29676
spec 9416 9113 9417
spec 29690 29651 29691
subst 29656 29658 29553 29688 29692
+ 29650 29541
+ 29653 22417
= 29695 29689
= 22417 1
* 29353 17
* 29244 112
= 29699 1
+ 23349 20931
+ 22566 21351
= 29702 1
+ 17 20931
+ 112 21351
= 29705 113
refl 29704
law 29707
subst 29706 20931 27525 27540 29708
+ 1 21351
= 29702 29710
refl 29701
law 29712
subst 29711 23349 17 29613 29713
subst 29703 29704 29651 29709 29714
* 29244 1
+ 55 6028
= 29716 29717
spec 29624 234 29625
spec 29718 17 29719
subst 29700 29701 29651 29715 29720
= 22417 16641
refl 29541
law 29723
subst 29722 296 29353 29402 29724
subst 29697 29698 29651 29721 29725
refl 29694
law 29727
subst 29696 29541 29651 29726 29728
+ 1 22417
= 29544 29730
= 29543 1
* 29244 17
* 29308 112
= 29734 1
+ 23349 9242
+ 22566 9244
= 29737 1
+ 17 9242
+ 112 9244
= 29740 113
refl 29739
law 29742
subst 29741 9242 9113 9256 29743
= 29737 29591
refl 29736
law 29746
subst 29745 23349 17 29613 29747
subst 29738 29739 29650 29744 29748
* 29308 1
+ 55 6701
= 29750 29751
spec 29624 375 29625
spec 29752 17 29753
subst 29735 29736 29650 29749 29754
= 29543 16641
refl 29540
law 29757
subst 29756 376 29244 29344 29758
subst 29732 29733 29650 29755 29759
refl 29542
law 29761
subst 29731 29540 29650 29760 29762
subst 29550 29694 29652 29729 29763
subst 29550 29652 29553 29693 29764
subst 29550 29553 29554 29649 29765
subst 29546 4278 337 29549 29766
* 338 1
+ 29768 29537
= 29769 29544
= 1 29533
+ 375 296
= 29772 337
imp 15723 1102
imp 2140 27320
imp 29775 89
imp 29776 89
imp 15729 29777
imp 29778 89
imp 29779 89
all 29780
imp 29781 89
imp 29782 89
all 29783
imp 29784 89
imp 29785 89
all 29786
imp 29787 89
imp 29788 89
all 29789
imp 29790 89
imp 15728 29791
imp 29792 89
imp 29774 29793
imp 29794 89
+ 337 376
= 29796 298
* 70 234
= 29798 112
imp 28563 29799
imp 1796 29800
imp 27624 29801
imp 29797 29802
imp 27656 29803
+ 298 338
= 29805 327
= 16756 127
imp 28678 29807
imp 2164 29808
imp 27712 29809
imp 29806 29810
imp 27687 29811
all 29812
+ 327 299
= 29814 253
imp 28813 16788
imp 1184 29816
imp 1147 29817
imp 29815 29818
imp 27750 29819
all 29820
all 29821
imp 403 1186
imp 2848 29823
imp 2140 29824
imp 15729 29825
imp 27837 29826
all 29827
all 29828
all 29829
imp 2690 1102
imp 2770 1190
imp 29832 89
imp 29833 89
imp 2734 29834
imp 29835 89
imp 29836 89
imp 2698 29837
imp 29838 89
imp 29839 89
all 29840
imp 29841 89
imp 29842 89
all 29843
imp 29844 89
imp 29845 89
all 29846
imp 29847 89
imp 29848 89
all 29849
imp 29850 89
imp 2696 29851
imp 29852 89
imp 29831 29853
imp 29854 89
imp 3640 1443
imp 3000 29856
imp 3616 29857
imp 29855 29858
all 29859
all 29860
all 29861
all 29862
imp 18571 1102
imp 3115 1193
imp 29865 89
imp 29866 89
imp 18577 29867
imp 29868 89
imp 29869 89
all 29870
imp 29871 89
imp 29872 89
all 29873
imp 29874 89
imp 29875 89
all 29876
imp 29877 89
imp 29878 89
all 29879
imp 29880 89
imp 18576 29881
imp 29882 89
imp 29864 29883
imp 29884 89
= 1033 1119
imp 2621 1444
imp 29886 29887
imp 29885 29888
all 29889
all 29890
all 29891
all 29892
all 29893
spec 1453 337 4718
spec 29894 375 29895
spec 29863 127 29896
spec 29830 296 29897
spec 29822 17 29898
spec 29813 5 29899
spec 29804 28437 29900
mp 29795 29901 4718
= 29796 1
subst 29547 4278 29229 29348 29346
= 29796 2818
refl 29772
law 29906
subst 29905 296 29353 29402 29907
subst 29903 29357 29229 29372 29908
subst 29903 29229 4278 29904 29909
subst 29903 4278 337 4718 29910
mp 29773 29902 29911
mp 1796 29912 4718
mp 1820 29913 4718
mp 28468 29914 29520
refl 29526
law 29916
subst 29771 29526 17 29915 29917
* 376 1
+ 29543 29919
= 29920 29544
= 1 29536
= 4278 337
imp 26589 4154
imp 26620 16792
imp 29925 89
imp 29926 89
imp 2140 29927
imp 29928 89
imp 29929 89
imp 26596 29930
imp 29931 89
imp 29932 89
all 29933
imp 29934 89
imp 29935 89
all 29936
imp 29937 89
imp 29938 89
all 29939
imp 29940 89
imp 29941 89
all 29942
imp 29943 89
imp 26594 29944
imp 29945 89
imp 29924 29946
imp 29947 89
= 2955 299
imp 29949 89
all 29950
imp 29951 89
imp 29952 1102
= 2092 327
imp 29954 89
all 29955
imp 29956 89
= 28577 1156
imp 28602 1190
imp 29959 89
imp 29960 89
imp 3000 29961
imp 29962 89
imp 29963 89
imp 29958 29964
imp 29965 89
imp 29966 89
all 29967
imp 29968 89
imp 29969 89
all 29970
imp 29971 89
imp 29972 89
all 29973
imp 29974 89
imp 29975 89
all 29976
imp 29977 89
imp 29957 29978
imp 29979 89
imp 29953 29980
imp 29981 89
= 4295 298
* 28564 127
= 29984 112
imp 27799 29985
imp 28522 29986
imp 27624 29987
imp 29983 29988
imp 29982 29989
= 2575 1043
imp 29991 89
all 29992
imp 29993 89
imp 29994 19022
= 2955 253
imp 29996 89
all 29997
imp 29998 89
= 28691 1119
imp 28751 27632
imp 30001 89
imp 30002 89
imp 2621 30003
imp 30004 89
imp 30005 89
imp 30000 30006
imp 30007 89
imp 30008 89
all 30009
imp 30010 89
imp 30011 89
all 30012
imp 30013 89
imp 30014 89
all 30015
imp 30016 89
imp 30017 89
all 30018
imp 30019 89
imp 29999 30020
imp 30021 89
imp 29995 30022
imp 30023 89
= 14249 327
= 1539 127
imp 27471 30026
imp 25933 30027
imp 27712 30028
imp 30025 30029
imp 30024 30030
all 30031
= 2326 1511
imp 30033 89
all 30034
imp 30035 89
imp 30036 18130
= 2575 1035
imp 30038 89
all 30039
imp 30040 89
= 28825 1148
imp 28885 27663
imp 30043 89
imp 30044 89
imp 2373 30045
imp 30046 89
imp 30047 89
imp 30042 30048
imp 30049 89
imp 30050 89
all 30051
imp 30052 89
imp 30053 89
all 30054
imp 30055 89
imp 30056 89
all 30057
imp 30058 89
imp 30059 89
all 30060
imp 30061 89
imp 30041 30062
imp 30063 89
imp 30037 30064
imp 30065 89
= 14266 253
imp 29427 16757
imp 26521 30068
imp 1147 30069
imp 30067 30070
imp 30066 30071
all 30072
all 30073
= 3180 1476
imp 30075 89
all 30076
imp 30077 89
imp 30078 6307
= 2326 1156
imp 30080 89
all 30081
imp 30082 89
= 28934 1111
imp 28994 27726
imp 30085 89
imp 30086 89
imp 3214 30087
imp 30088 89
imp 30089 89
imp 30084 30090
imp 30091 89
imp 30092 89
all 30093
imp 30094 89
imp 30095 89
all 30096
imp 30097 89
imp 30098 89
all 30099
imp 30100 89
imp 30101 89
all 30102
imp 30103 89
imp 30083 30104
imp 30105 89
imp 30079 30106
imp 30107 89
imp 403 16788
imp 26620 30109
imp 2140 30110
imp 26596 30111
imp 30108 30112
all 30113
all 30114
all 30115
= 2686 1157
imp 30117 89
all 30118
imp 30119 89
imp 30120 1102
= 3180 1119
imp 30122 89
all 30123
imp 30124 89
= 29044 2105
imp 2734 29107
imp 30127 89
imp 30128 89
imp 30126 30129
imp 30130 89
imp 30131 89
all 30132
imp 30133 89
imp 30134 89
all 30135
imp 30136 89
imp 30137 89
all 30138
imp 30139 89
imp 30140 89
all 30141
imp 30142 89
imp 30125 30143
imp 30144 89
imp 30121 30145
imp 30146 89
imp 28602 1443
imp 3000 30148
imp 29958 30149
imp 30147 30150
all 30151
all 30152
all 30153
all 30154
spec 29894 376 29895
spec 30155 112 30156
spec 30116 234 30157
spec 30074 17 30158
spec 30032 377 30159
spec 29990 1 30160
mp 29948 30161 4718
mp 29923 30162 4718
mp 1796 30163 4718
mp 28495 30164 29490
mp 27435 30165 4718
refl 29529
law 30167
subst 29922 29529 17 30166 30168
subst 29921 17 29529 30169 29762
subst 29770 17 29526 29918 30170
subst 29539 29542 28440 29767 30171
* 5 112
* 1 30173
* 112 234
* 5 30175
* 1 30176
* 112 9115
* 5 30178
* 1 30179
* 5 29584
* 1 30181
* 5 127
* 1 30183
* 127 234
* 5 30185
* 1 30186
* 127 9115
* 5 30188
* 1 30189
* 5 9114
* 1 30191
+ 30190 30192
+ 30187 30193
+ 30184 30194
+ 30182 30195
+ 30180 30196
+ 30177 30197
+ 30174 30198
= 1 29538
+ 30180 30182
+ 30177 30201
+ 30174 30202
+ 30195 30203
* 17 9115
* 5 30205
* 234 9127
* 17 30207
* 5 30208
* 17 9126
* 5 30210
+ 30209 30211
+ 30206 30212
+ 27526 30213
* 17 127
* 5 30215
* 17 9114
* 5 30217
* 127 9127
* 17 30219
* 5 30220
* 127 337
* 17 30222
* 5 30223
+ 30221 30224
+ 30218 30225
+ 30216 30226
+ 30214 30227
= 30228 1
+ 30182 30194
+ 30180 30230
+ 30177 30231
+ 30174 30232
+ 30184 30233
+ 30224 30213
+ 30221 30235
+ 30218 30236
+ 30216 30237
+ 27526 30238
= 30239 1
+ 30184 30232
+ 30174 30241
+ 27526 30237
+ 30216 30243
+ 30216 1
= 30244 30245
= 30243 1
+ 30184 30231
+ 30177 30248
+ 27526 30236
+ 30218 30250
+ 30218 1
= 30251 30252
= 30250 1
+ 30184 30230
+ 30180 30255
+ 27526 30235
+ 30221 30257
+ 30221 1
= 30258 30259
+ 30224 1
+ 27526 30261
+ 27526 1
+ 30224 30263
= 30262 30264
* 17 29584
+ 30266 8
+ 30266 1
+ 5 30268
= 30267 30269
all 30270
spec 34 30184 4718
spec 30271 30182 30272
spec 30265 30194 30273
refl 30256
law 30275
subst 30260 30255 30196 30274 30276
+ 27526 30259
+ 30221 30263
= 30278 30279
spec 30271 30180 30272
spec 30280 30230 30281
subst 30254 30256 30197 30277 30282
refl 30249
law 30284
subst 30253 30248 30197 30283 30285
+ 27526 30252
+ 30218 30263
= 30287 30288
spec 30271 30177 30272
spec 30289 30231 30290
subst 30247 30249 30198 30286 30291
refl 30242
law 30293
subst 30246 30241 30198 30292 30294
+ 27526 30245
+ 30216 30263
= 30296 30297
spec 30271 30174 30272
spec 30298 30232 30299
subst 30240 30242 30199 30295 30300
+ 30194 30203
+ 30184 30302
+ 30213 30227
+ 27526 30304
= 30305 30263
= 30304 1
+ 30182 30193
+ 30180 30308
+ 30177 30309
+ 30174 30310
+ 30187 30311
+ 30224 30212
+ 30221 30313
+ 30218 30314
+ 30216 30315
+ 30206 30316
= 30317 1
+ 30187 30310
+ 30174 30319
+ 30206 30315
+ 30216 30321
= 30322 30245
= 30321 1
+ 30187 30309
+ 30177 30325
+ 30206 30314
+ 30218 30327
= 30328 30252
= 30327 1
+ 30187 30308
+ 30180 30331
+ 30206 30313
+ 30221 30333
= 30334 30259
+ 30206 30261
+ 30206 1
+ 30224 30337
= 30336 30338
* 112 9127
* 17 30340
+ 30341 8
+ 30341 1
+ 5 30343
= 30342 30344
all 30345
spec 34 30187 4718
spec 30346 30182 30347
spec 30339 30193 30348
refl 30332
law 30350
subst 30335 30331 30230 30349 30351
+ 30206 30259
+ 30221 30337
= 30353 30354
spec 30346 30180 30347
spec 30355 30308 30356
subst 30330 30332 30231 30352 30357
refl 30326
law 30359
subst 30329 30325 30231 30358 30360
+ 30206 30252
+ 30218 30337
= 30362 30363
spec 30346 30177 30347
spec 30364 30309 30365
subst 30324 30326 30232 30361 30366
refl 30320
law 30368
subst 30323 30319 30232 30367 30369
+ 30206 30245
+ 30216 30337
= 30371 30372
spec 30346 30174 30347
spec 30373 30310 30374
subst 30318 30320 30233 30370 30375
+ 30193 30203
+ 30187 30377
+ 30212 30227
+ 30206 30379
= 30380 30337
= 30379 1
+ 30182 30192
+ 30180 30383
+ 30177 30384
+ 30174 30385
+ 30190 30386
+ 30224 30211
+ 30221 30388
+ 30218 30389
+ 30216 30390
+ 30209 30391
= 30392 1
+ 30190 30385
+ 30174 30394
+ 30209 30390
+ 30216 30396
= 30397 30245
= 30396 1
+ 30190 30384
+ 30177 30400
+ 30209 30389
+ 30218 30402
= 30403 30252
= 30402 1
+ 30190 30383
+ 30180 30406
+ 30209 30388
+ 30221 30408
= 30409 30259
+ 30209 30261
+ 30209 1
+ 30224 30412
= 30411 30413
* 375 9299
* 112 30415
* 17 30416
+ 30417 8
+ 30417 1
+ 5 30419
= 30418 30420
all 30421
spec 34 30190 4718
spec 30422 30182 30423
spec 30414 30192 30424
refl 30407
law 30426
subst 30410 30406 30308 30425 30427
+ 30209 30259
+ 30221 30412
= 30429 30430
spec 30422 30180 30423
spec 30431 30383 30432
subst 30405 30407 30309 30428 30433
refl 30401
law 30435
subst 30404 30400 30309 30434 30436
+ 30209 30252
+ 30218 30412
= 30438 30439
spec 30422 30177 30423
spec 30440 30384 30441
subst 30399 30401 30310 30437 30442
refl 30395
law 30444
subst 30398 30394 30310 30443 30445
+ 30209 30245
+ 30216 30412
= 30447 30448
spec 30422 30174 30423
spec 30449 30385 30450
subst 30393 30395 30311 30446 30451
+ 30192 30203
+ 30190 30453
+ 30211 30227
+ 30209 30455
= 30456 30412
= 30455 1
+ 30192 30202
+ 30174 30459
+ 30211 30226
+ 30216 30461
= 30462 30245
= 30461 1
+ 30192 30201
+ 30177 30465
+ 30211 30225
+ 30218 30467
= 30468 30252
= 30467 1
+ 30192 30182
+ 30180 30471
+ 30211 30224
+ 30221 30473
= 30474 30259
+ 30211 1
+ 1 30211
= 30476 30477
spec 15 30192 4718
spec 30478 30182 30479
refl 30472
law 30481
subst 30475 30471 30383 30480 30482
+ 30211 30259
+ 30221 30476
= 30484 30485
* 112 9144
* 17 30487
+ 30488 8
+ 30488 1
+ 5 30490
= 30489 30491
all 30492
spec 34 30192 4718
spec 30493 30180 30494
spec 30486 30182 30495
subst 30470 30472 30384 30483 30496
refl 30466
law 30498
subst 30469 30465 30384 30497 30499
+ 30211 30252
+ 30218 30476
= 30501 30502
spec 30493 30177 30494
spec 30503 30201 30504
subst 30464 30466 30385 30500 30505
refl 30460
law 30507
subst 30463 30459 30385 30506 30508
+ 30211 30245
+ 30216 30476
= 30510 30511
spec 30493 30174 30494
spec 30512 30202 30513
subst 30458 30460 30386 30509 30514
refl 30454
law 30516
subst 30457 30453 30386 30515 30517
+ 30212 1
+ 30209 30476
= 30519 30520
+ 30417 5
+ 30522 1
= 30523 30418
all 30524
spec 23 30190 4718
spec 30525 30192 30526
spec 30521 30203 30527
subst 30382 30454 30387 30518 30528
subst 30382 30387 30311 30452 30529
refl 30378
law 30531
subst 30381 30377 30311 30530 30532
+ 30213 1
+ 30206 30519
= 30534 30535
+ 30341 5
+ 30537 1
= 30538 30342
all 30539
spec 23 30187 4718
spec 30540 30193 30541
spec 30536 30203 30542
subst 30307 30378 30312 30533 30543
subst 30307 30312 30233 30376 30544
refl 30303
law 30546
subst 30306 30302 30233 30545 30547
+ 30214 1
+ 27526 30534
= 30549 30550
+ 30266 5
+ 30552 1
= 30553 30267
all 30554
spec 23 30184 4718
spec 30555 30194 30556
spec 30551 30203 30557
subst 30229 30303 30234 30548 30558
subst 30229 30234 30199 30301 30559
+ 30195 29530
+ 30214 29537
= 30562 30549
= 29537 1
+ 30174 30182
* 29353 30565
+ 30216 30224
* 29244 30567
= 30568 1
+ 30177 30180
+ 30565 30570
+ 30218 30221
+ 30567 30572
= 30573 1
+ 30182 30570
+ 30174 30575
+ 30224 30572
+ 30216 30577
= 30578 30245
= 30577 1
+ 30182 30180
+ 30177 30581
+ 30224 30221
+ 30218 30583
= 30584 30252
+ 1 30224
= 30261 30586
spec 15 30182 4718
spec 30587 30180 30588
refl 30582
law 30590
subst 30585 30581 30201 30589 30591
+ 30224 30252
+ 30218 30261
= 30593 30594
* 234 298
* 112 30596
* 17 30597
+ 30598 8
+ 30598 1
+ 5 30600
= 30599 30601
all 30602
spec 34 30182 4718
spec 30603 30177 30604
spec 30595 30180 30605
subst 30580 30582 30202 30592 30606
refl 30576
law 30608
subst 30579 30575 30202 30607 30609
+ 30567 1
+ 30216 30261
= 30611 30612
* 17 30175
+ 30614 5
+ 30615 1
+ 30614 8
= 30616 30617
all 30618
spec 23 30174 4718
spec 30619 30182 30620
spec 30613 30570 30621
subst 30574 30576 30203 30610 30622
* 51 30565
* 234 30565
+ 30624 30625
* 51 30567
* 375 30567
+ 30627 30628
= 30629 1
+ 30565 30625
+ 30567 30628
= 30632 30611
= 30628 1
* 234 30174
* 234 30182
+ 30635 30636
* 375 30216
* 375 30224
+ 30638 30639
= 30640 1
+ 30177 30636
+ 30218 30639
= 30643 30252
= 30639 1
* 234 30181
* 1 30646
* 375 30223
* 5 30648
= 30649 59
= 30648 1
* 234 29584
* 5 30652
* 375 30222
* 17 30654
= 30655 70
= 30654 1
* 30175 375
* 9114 1
* 127 6028
= 30659 30660
* 27556 1
* 234 59
= 30662 30663
all 30664
spec 86 112 4718
spec 30665 234 30666
spec 30661 375 30667
* 18882 375
* 5991 337
= 30670 9233
spec 27538 112 27539
refl 30669
law 30673
subst 30671 18882 30175 30672 30674
= 1 30670
* 5991 1
* 375 4035
= 30677 30678
spec 27571 112 27572
spec 30679 375 30680
subst 30676 30669 30652 30681 30674
subst 30657 30669 30658 30675 30682
subst 30657 30658 30178 30668 30683
refl 30653
law 30685
subst 30656 30652 30178 30684 30686
* 27544 29584
spec 27548 29584 27554
* 27556 29584
* 9242 30222
* 1 30222
= 30691 30692
refl 30690
law 30694
subst 30693 27556 27544 27560 30695
= 1 30691
spec 27567 29584 27573
subst 30697 30690 30646 30698 30695
subst 30651 30690 30688 30696 30699
subst 30651 30688 30653 30689 30700
subst 30651 30653 30179 30687 30701
refl 30647
law 30703
subst 30650 30646 30179 30702 30704
* 19392 30181
* 28154 1
* 5 6028
= 30707 30708
spec 85 234 18956
spec 30709 30181 30710
* 17283 30181
* 4722 30223
* 1 30223
= 30713 30714
spec 27538 1 27539
refl 30712
law 30717
subst 30715 17283 19392 30716 30718
= 1 30713
* 4722 1
* 375 59
= 30721 30722
spec 27571 1 27572
spec 30723 30181 30724
subst 30720 30712 30636 30725 30718
subst 30645 30712 30706 30719 30726
subst 30645 30706 30647 30711 30727
subst 30645 30647 30180 30705 30728
refl 30642
law 30730
subst 30644 30636 30180 30729 30731
+ 1 30639
= 30640 30733
= 30638 1
* 234 30173
* 1 30736
* 375 30215
* 5 30738
= 30739 59
= 30738 1
* 5 18882
* 17 5991
= 30743 70
refl 30742
law 30745
subst 30744 18882 30175 30672 30746
* 27544 112
spec 27548 112 27554
* 27556 112
* 9242 127
* 1 127
= 30751 30752
refl 30750
law 30754
subst 30753 27556 27544 27560 30755
= 1 30751
spec 27567 112 27573
subst 30757 30750 30736 30758 30755
subst 30741 30750 30748 30756 30759
subst 30741 30748 30742 30749 30760
subst 30741 30742 30176 30747 30761
refl 30737
law 30763
subst 30740 30736 30176 30762 30764
* 19392 30173
spec 30709 30173 30710
* 17283 30173
* 4722 30215
* 1 30215
= 30769 30770
refl 30768
law 30772
subst 30771 17283 19392 30716 30773
= 1 30769
spec 30723 30173 30724
subst 30775 30768 30635 30776 30773
subst 30735 30768 30766 30774 30777
subst 30735 30766 30737 30767 30778
subst 30735 30737 30177 30765 30779
refl 30637
law 30781
subst 30734 30635 30177 30780 30782
subst 30641 30642 30570 30732 30783
* 375 30245
+ 30638 6028
= 30785 30786
= 21361 21362
all 30788
spec 74 234 4718
spec 30789 30174 30790
spec 30787 30182 30791
subst 30634 30637 30570 30784 30792
refl 30631
law 30794
subst 30633 30625 30570 30793 30795
+ 1 30628
= 30629 30797
= 30627 1
* 51 30174
* 51 30182
+ 30800 30801
* 51 30216
* 51 30224
+ 30803 30804
= 30805 1
+ 30174 30801
+ 30216 30804
= 30808 30245
spec 56 30182 4718
refl 30807
law 30811
subst 30809 30801 30182 30810 30812
+ 1 30804
= 30805 30814
spec 56 30174 4718
refl 30802
law 30817
subst 30815 30800 30174 30816 30818
subst 30806 30807 30565 30813 30819
* 51 30245
+ 30803 55
= 30821 30822
* 51 8
+ 238 55
= 30824 30825
all 30826
spec 74 51 4718
spec 30827 30174 30828
spec 30823 30182 30829
subst 30799 30802 30565 30820 30830
refl 30626
law 30832
subst 30798 30624 30565 30831 30833
subst 30630 30631 30571 30796 30834
spec 29718 30565 29719
subst 30569 30626 30571 30835 30836
subst 30569 30571 30203 30623 30837
* 29353 29529
* 29244 29536
= 30840 29716
= 29536 1
* 1 28154
+ 64 30843
* 30844 112
* 5 28156
+ 18936 30846
* 30847 127
= 30848 1
* 64 112
* 30843 112
+ 30850 30851
* 18936 127
* 30846 127
+ 30853 30854
= 30855 1
+ 30174 30851
+ 30216 30854
= 30858 30245
= 30854 1
* 28154 112
* 1 30861
* 28156 127
* 5 30863
= 30864 59
= 30863 1
* 5 21351
* 17 21353
= 30868 70
spec 9234 112 9235
refl 30867
law 30871
subst 30869 21351 29584 30870 30872
spec 28159 112 28160
subst 30866 30867 30181 30873 30874
refl 30862
law 30876
subst 30865 30861 30181 30875 30877
* 30846 1
* 5 28157
= 30879 30880
spec 85 28154 18956
spec 30881 112 30882
subst 30860 30862 30182 30878 30883
refl 30857
law 30885
subst 30859 30851 30182 30884 30886
+ 1 30854
= 30855 30888
* 18936 1
* 5 70
= 30890 30891
spec 85 5 18956
spec 30892 112 30893
refl 30852
law 30895
subst 30889 30850 30174 30894 30896
subst 30856 30857 30565 30887 30897
* 30847 1
+ 30890 30879
= 30899 30900
+ 27531 5
* 30902 1
+ 27589 59
= 30903 30904
all 30905
spec 80 64 4718
spec 30906 30843 30907
spec 30901 112 30908
subst 30849 30852 30565 30898 30909
= 29536 30752
= 29535 1
+ 5 28154
* 30913 1
+ 17 28156
* 30915 5
= 30916 1
+ 59 30707
* 28156 5
+ 69 30919
= 30920 1
+ 64 30707
+ 18936 30919
+ 18936 1
= 30923 30924
= 30919 1
* 5 27537
* 17 21366
= 30928 1
* 64 375
spec 30892 375 30893
* 69 337
= 30932 9233
refl 16756
law 30934
subst 30933 59 64 18984 30935
= 1 30932
spec 27552 1 27553
spec 84 375 30938
subst 30937 16756 30927 30939 30935
subst 30929 16756 30930 30936 30940
subst 30929 30930 30843 30931 30941
* 17 6037
= 30943 70
spec 9234 1 9235
refl 30708
law 30946
subst 30944 6028 27537 30945 30947
spec 28159 1 28160
subst 30926 30708 30927 30948 30949
subst 30926 30927 30843 30942 30950
refl 30922
law 30952
subst 30925 30707 30843 30951 30953
+ 1 30919
= 30920 30955
refl 30918
law 30957
subst 30956 59 64 18984 30958
subst 30921 30922 30844 30954 30959
* 30915 1
+ 70 28157
= 30961 30962
* 135 1
+ 478 59
= 30964 30965
all 30966
spec 80 5 4718
spec 30967 28154 30968
spec 30963 1 30969
subst 30917 30918 30844 30960 30970
= 29535 64
= 28440 1
* 29244 5
* 29308 17
= 30975 1
+ 238 4722
+ 23349 4774
= 30978 1
+ 5 4722
+ 17 4774
= 30981 25
refl 30980
law 30983
subst 30982 4722 28154 28165 30984
+ 1 4774
= 30978 30986
spec 56 5 4718
refl 30977
law 30989
subst 30987 238 5 30988 30990
subst 30979 30980 30913 30985 30991
spec 29752 5 29753
subst 30976 30977 30913 30992 30993
= 28440 18959
refl 377
law 30996
subst 30995 376 29244 29344 30997
subst 30973 30974 30913 30994 30998
refl 29528
law 31000
subst 30972 377 30913 30999 31001
subst 30912 30914 30844 30971 31002
subst 30911 29528 30844 31003 30168
subst 30842 30845 30565 30910 31004
refl 30839
law 31006
subst 30841 29529 30565 31005 31007
* 1 29536
= 29537 31009
refl 29530
law 31011
subst 31010 296 29353 29402 31012
subst 30564 30839 30566 31008 31013
subst 30564 30566 30203 30838 31014
refl 30561
law 31016
subst 30563 29530 30203 31015 31017
+ 1 29537
= 29538 31019
= 29534 1
+ 30184 30187
* 29244 31022
+ 27526 30206
* 29308 31024
= 31025 1
+ 31022 30193
+ 31024 1
+ 27526 30337
= 31028 31029
spec 30555 30187 30556
spec 31030 30193 31031
* 51 31022
* 375 31022
+ 31033 31034
* 51 31024
* 337 31024
+ 31036 31037
= 31038 1
+ 31022 31034
+ 31024 31037
= 31041 31028
= 31037 1
+ 30192 30190
spec 30478 30190 30479
* 375 30184
* 375 30187
+ 31046 31047
* 337 27526
* 337 30206
+ 31049 31050
= 31051 1
+ 30192 31047
+ 30211 31050
= 31054 30476
= 31050 1
* 375 30186
* 1 31057
* 337 30205
* 5 31059
= 31060 59
= 31059 1
* 375 30185
* 5 31063
* 337 9115
* 17 31065
= 31066 70
= 31065 1
* 127 6016
* 234 6022
= 31070 17283
refl 31069
law 31072
subst 31071 6016 9115 9236 31073
* 9114 234
* 9126 1
* 234 6701
= 31076 31077
all 30723
spec 86 127 4718
spec 31079 375 31080
spec 31078 234 31081
* 5991 234
* 5993 375
= 31084 27537
refl 31083
law 31086
subst 31085 5991 9114 9250 31087
= 1 31084
* 5993 1
* 337 17283
= 31090 31091
spec 9183 127 9184
spec 31092 234 31093
subst 31089 31083 31063 31094 31087
subst 31068 31083 31075 31088 31095
subst 31068 31075 31069 31082 31096
subst 31068 31069 30188 31074 31097
refl 31064
law 31099
subst 31067 31063 30188 31098 31100
* 28154 30185
spec 28159 30185 28160
* 4722 30185
* 4774 9115
* 1 9115
= 31105 31106
refl 31104
law 31108
subst 31107 4722 28154 28165 31109
= 1 31105
spec 28172 30185 28173
subst 31111 31104 31057 31112 31109
subst 31062 31104 31102 31110 31113
subst 31062 31102 31064 31103 31114
subst 31062 31064 30189 31101 31115
refl 31058
law 31117
subst 31061 31057 30189 31116 31118
* 27537 30186
* 21366 1
* 5 6701
= 31121 31122
spec 85 375 18956
spec 31123 30186 31124
* 6028 30186
* 6037 30205
* 1 30205
= 31127 31128
refl 31126
law 31130
subst 31129 6028 27537 30945 31131
= 1 31127
spec 9183 1 9184
spec 27570 30186 31134
subst 31133 31126 31047 31135 31131
subst 31056 31126 31120 31132 31136
subst 31056 31120 31058 31125 31137
subst 31056 31058 30190 31119 31138
refl 31053
law 31140
subst 31055 31047 30190 31139 31141
+ 1 31050
= 31051 31143
= 31049 1
* 375 30183
* 1 31146
* 337 27525
* 5 31148
= 31149 59
= 31148 1
* 5 5991
* 17 5993
= 31153 70
refl 31152
law 31155
subst 31154 5991 9114 9250 31156
* 28154 127
spec 28159 127 28160
* 4722 127
* 4774 234
= 31161 19392
refl 31160
law 31163
subst 31162 4722 28154 28165 31164
= 1 31161
spec 28172 127 28173
subst 31166 31160 31146 31167 31164
subst 31151 31160 31158 31165 31168
subst 31151 31158 31152 31159 31169
subst 31151 31152 30191 31157 31170
refl 31147
law 31172
subst 31150 31146 30191 31171 31173
* 27537 30183
spec 31123 30183 31124
* 6028 30183
* 6037 27525
* 1 27525
= 31178 31179
refl 31177
law 31181
subst 31180 6028 27537 30945 31182
= 1 31178
spec 27570 30183 31134
subst 31184 31177 31046 31185 31182
subst 31145 31177 31175 31183 31186
subst 31145 31175 31147 31176 31187
subst 31145 31147 30192 31174 31188
refl 31048
law 31190
subst 31144 31046 30192 31189 31191
subst 31052 31053 31044 31142 31192
* 337 30263
+ 31049 6701
= 31194 31195
spec 9267 30184 9268
spec 31196 30187 31197
subst 31043 31048 31044 31193 31198
subst 31043 31044 30193 31045 31199
refl 31040
law 31201
subst 31042 31034 30193 31200 31202
+ 1 31037
= 31038 31204
= 31036 1
* 51 30184
* 51 30187
+ 31207 31208
* 51 27526
* 51 30206
+ 31210 31211
= 31212 1
+ 30184 31208
+ 27526 31211
= 31215 30263
spec 56 30187 4718
refl 31214
law 31218
subst 31216 31208 30187 31217 31219
+ 1 31211
= 31212 31221
spec 56 30184 4718
refl 31209
law 31224
subst 31222 31207 30184 31223 31225
subst 31213 31214 31022 31220 31226
* 51 30263
+ 31210 55
= 31228 31229
spec 30827 30184 30828
spec 31230 30187 31231
subst 31206 31209 31022 31227 31232
refl 31035
law 31234
subst 31205 31033 31022 31233 31235
subst 31039 31040 31027 31203 31236
spec 29752 31022 29753
subst 31026 31035 31027 31237 31238
subst 31026 31027 30195 31032 31239
* 29244 29526
* 29308 29533
= 31242 29750
= 29533 1
* 1 27544
+ 64 31245
* 31246 127
+ 18936 28135
* 31248 234
= 31249 1
* 64 127
* 31245 127
+ 31251 31252
* 28135 234
+ 27588 31254
= 31255 1
+ 30184 31252
+ 27526 31254
= 31258 30263
= 31254 1
* 27544 127
* 1 31261
* 9113 234
* 5 31263
= 31264 59
= 31263 1
* 5 18914
* 17 6016
= 31268 70
spec 27538 127 27539
refl 31267
law 31271
subst 31269 18914 30185 31270 31272
spec 27548 127 27554
subst 31266 31267 30186 31273 31274
refl 31262
law 31276
subst 31265 31261 30186 31275 31277
* 28135 1
* 5 27546
= 31279 31280
spec 85 27544 18956
spec 31281 127 31282
subst 31260 31262 30187 31278 31283
refl 31257
law 31285
subst 31259 31252 30187 31284 31286
+ 1 31254
= 31255 31288
spec 30892 127 30893
refl 31253
law 31291
subst 31289 31251 30184 31290 31292
subst 31256 31257 31022 31287 31293
* 31248 1
+ 30890 31279
= 31295 31296
spec 30906 31245 30907
spec 31297 127 31298
subst 31250 31253 31022 31294 31299
= 29533 19392
= 29532 1
+ 1 19392
* 5 31303
* 17 30913
= 31305 1
* 5 19392
+ 59 31307
* 17 28154
+ 69 31309
= 31310 1
+ 64 31307
+ 18936 31309
= 31313 30924
= 31309 1
* 64 234
spec 30892 234 30893
= 27518 27537
refl 1539
law 31319
subst 31318 59 64 18984 31320
= 1 27518
spec 84 234 30938
subst 31322 1539 31307 31323 31320
subst 31315 1539 31316 31321 31324
subst 31315 31316 31245 31317 31325
refl 31312
law 31327
subst 31314 31307 31245 31326 31328
+ 1 31309
= 31310 31330
refl 31308
law 31332
subst 31331 59 64 18984 31333
subst 31311 31312 31246 31329 31334
* 112 8
+ 148 478
= 31336 31337
all 31338
spec 74 5 4718
spec 31339 1 31340
spec 72 19392 31341
subst 31306 31308 31246 31335 31342
= 29532 70
= 377 1
* 29353 1
= 30974 1
+ 55 17283
= 30977 1
+ 1 17283
= 30980 8
refl 31350
law 31352
subst 31351 17283 19392 30716 31353
+ 1 4722
= 30977 31355
spec 56 1 4718
refl 31348
law 31358
subst 31356 55 1 31357 31359
subst 31349 31350 31303 31354 31360
spec 29718 1 29719
subst 31347 31348 31303 31361 31362
= 377 64
refl 28437
law 31365
subst 31364 296 29353 29402 31366
subst 31345 31346 31303 31363 31367
refl 29525
law 31369
subst 31344 28437 31303 31368 31370
subst 31302 31304 31246 31343 31371
subst 31301 29525 31246 31372 29917
subst 31244 31247 31022 31300 31373
refl 31241
law 31375
subst 31243 29526 31022 31374 31376
* 1 29533
= 29534 31378
refl 29527
law 31380
subst 31379 376 29244 29344 31381
subst 31021 31241 31023 31377 31382
subst 31021 31023 30195 31240 31383
refl 29531
law 31385
subst 31020 29527 30195 31384 31386
subst 29539 30561 30204 31018 31387
subst 29539 30204 30199 30560 31388
subst 30200 29531 30199 31389 31386
* 5 9115
* 1 31391
+ 31392 30843
+ 31245 31393
+ 64 31394
* 31395 14955
* 17 9127
* 5 31397
+ 31398 30846
+ 28135 31399
+ 18936 31400
+ 127 234
* 31401 31402
= 31403 1
+ 30174 30184
+ 31405 30232
+ 30216 27526
+ 31407 30237
= 31408 1
+ 31407 1
= 31410 30297
spec 30619 30184 30620
spec 31411 30232 31412
subst 31409 30242 30199 30295 31413
* 64 14955
* 31394 14955
+ 31415 31416
* 18936 31402
* 31400 31402
+ 31418 31419
= 31420 1
+ 31405 31416
+ 31407 31419
= 31423 31410
= 31419 1
+ 30177 30187
+ 31426 30309
+ 30218 30206
+ 31428 30314
= 31429 1
+ 31428 1
= 31431 30363
* 112 9126
* 17 31433
+ 31434 5
+ 31435 1
+ 31434 8
= 31436 31437
all 31438
spec 23 30177 4718
spec 31439 30187 31440
spec 31432 30309 31441
subst 31430 30326 30232 30361 31442
* 31245 14955
* 31393 14955
+ 31444 31445
* 28135 31402
* 31399 31402
+ 31447 31448
= 31449 1
+ 31426 31445
+ 31428 31448
= 31452 31431
= 31448 1
+ 30180 30190
+ 31455 30383
+ 30221 30209
+ 31457 30388
= 31458 1
+ 31457 1
= 31460 30430
* 234 9299
* 112 31462
* 17 31463
+ 31464 5
+ 31465 1
+ 31464 8
= 31466 31467
all 31468
spec 23 30180 4718
spec 31469 30190 31470
spec 31461 30383 31471
subst 31459 30407 30309 30428 31472
* 31392 14955
* 30843 14955
+ 31474 31475
* 31398 31402
* 30846 31402
+ 31477 31478
= 31479 1
+ 31455 31475
+ 31457 31478
= 31482 31460
= 31478 1
* 30843 127
+ 30851 31485
* 30846 234
+ 30854 31487
= 31488 1
+ 30182 31485
+ 30224 31487
= 31491 30261
= 31487 1
* 1 31158
* 28156 234
* 5 31495
= 31496 59
= 31495 1
subst 31498 31152 30191 31157 31159
refl 31494
law 31500
subst 31497 31158 30191 31499 31501
spec 30881 127 30882
subst 31493 31494 30192 31502 31503
refl 31490
law 31505
subst 31492 31485 30192 31504 31506
+ 1 31487
= 31488 31508
refl 31486
law 31510
subst 31509 30851 30182 30884 31511
subst 31489 31490 30383 31507 31512
* 30846 128
+ 30854 30879
= 31514 31515
* 112 298
* 17 31517
* 31518 8
* 31518 5
* 31518 1
+ 31520 31521
= 31519 31522
all 31523
spec 74 30843 4718
spec 31524 112 31525
spec 31516 127 31526
subst 31484 31486 30383 31513 31527
refl 31481
law 31529
subst 31483 31475 30383 31528 31530
+ 1 31478
= 31479 31532
= 31477 1
* 31392 112
* 31392 127
+ 31535 31536
* 31398 127
* 31398 234
+ 31538 31539
= 31540 1
+ 30180 31536
+ 30221 31539
= 31543 30259
= 31539 1
* 31391 127
* 1 31546
* 31397 234
* 5 31548
= 31549 59
= 31548 1
* 9115 127
* 5 31552
* 9127 234
* 17 31554
= 31555 70
= 31554 1
* 234 9114
* 375 9126
= 31559 1
* 30185 375
* 9115 1
* 234 6028
= 31562 31563
spec 31079 234 31080
spec 31564 375 31565
* 18914 375
* 6016 337
= 31568 9233
refl 31567
law 31570
subst 31569 18914 30185 31270 31571
= 1 31568
* 6016 1
* 375 17283
= 31574 31575
spec 27571 127 27572
spec 31576 375 31577
subst 31573 31567 31558 31578 31571
subst 31560 31567 31561 31572 31579
subst 31560 31561 30188 31566 31580
* 234 5991
* 375 5993
= 31583 6028
refl 31582
law 31585
subst 31584 5991 9114 9250 31586
* 9127 1
* 375 6701
= 31588 31589
spec 27571 375 27572
spec 31590 127 31591
subst 31557 31582 31558 31587 31592
subst 31557 31558 30188 31581 31593
refl 31553
law 31595
subst 31556 31552 30188 31594 31596
* 31397 1
* 17 31588
= 31598 31599
spec 27552 9115 27553
spec 31600 127 31601
subst 31551 31553 30189 31597 31602
refl 31547
law 31604
subst 31550 31546 30189 31603 31605
* 31398 1
* 5 31598
= 31607 31608
spec 85 31391 18956
spec 31609 127 31610
subst 31545 31547 30190 31606 31611
refl 31542
law 31613
subst 31544 31536 30190 31612 31614
+ 1 31539
= 31540 31616
= 31538 1
* 31391 112
* 1 31619
* 31397 127
* 5 31621
= 31622 59
= 31621 1
* 9115 112
* 5 31625
* 9127 127
* 17 31627
= 31628 70
= 31627 1
* 234 21351
* 375 21353
= 31632 6028
refl 31631
law 31634
subst 31633 21351 29584 30870 31635
spec 31590 112 31591
subst 31630 31631 30652 31636 31637
subst 31630 30652 30178 30684 31638
refl 31626
law 31640
subst 31629 31625 30178 31639 31641
spec 31600 112 31601
subst 31624 31626 30179 31642 31643
refl 31620
law 31645
subst 31623 31619 30179 31644 31646
spec 31609 112 31610
subst 31618 31620 30180 31647 31648
refl 31537
law 31650
subst 31617 31535 30180 31649 31651
subst 31541 31542 31455 31615 31652
* 31398 128
+ 31538 31607
= 31654 31655
* 112 9299
* 17 31657
* 31658 8
* 31658 5
* 31658 1
+ 31660 31661
= 31659 31662
all 31663
spec 74 31392 4718
spec 31664 112 31665
spec 31656 127 31666
subst 31534 31537 31455 31653 31667
refl 31476
law 31669
subst 31533 31474 31455 31668 31670
subst 31480 31481 31456 31531 31671
* 31399 1
+ 31607 30879
= 31673 31674
+ 31658 5
* 31676 1
+ 31661 59
= 31677 31678
all 31679
spec 80 31392 4718
spec 31680 30843 31681
spec 31675 14955 31682
subst 31454 31476 31456 31672 31683
subst 31454 31456 30309 31473 31684
refl 31451
law 31686
subst 31453 31445 30309 31685 31687
+ 1 31448
= 31449 31689
= 31447 1
* 31245 112
+ 31692 31252
* 28135 127
+ 31694 31254
= 31695 1
+ 30177 31252
+ 30218 31254
= 31698 30252
refl 31697
law 31700
subst 31699 31252 30187 31284 31701
= 31695 31288
= 31694 1
* 1 30748
* 9113 127
* 5 31706
= 31707 59
= 31706 1
subst 31709 30742 30176 30747 30749
refl 31705
law 31711
subst 31708 30748 30176 31710 31712
spec 31281 112 31282
subst 31704 31705 30177 31713 31714
refl 31693
law 31716
subst 31703 31692 30177 31715 31717
subst 31696 31697 31426 31702 31718
* 28135 128
+ 31694 31279
= 31720 31721
* 17 9125
* 31723 8
* 31723 5
* 31723 1
+ 31725 31726
= 31724 31727
all 31728
spec 74 31245 4718
spec 31729 112 31730
spec 31722 127 31731
subst 31691 31693 31426 31719 31732
refl 31446
law 31734
subst 31690 31444 31426 31733 31735
subst 31450 31451 31427 31688 31736
* 31400 1
+ 31279 31673
= 31738 31739
+ 31723 5
* 31741 1
+ 31726 59
= 31742 31743
all 31744
spec 80 31245 4718
spec 31745 31393 31746
spec 31740 14955 31747
subst 31425 31446 31427 31737 31748
subst 31425 31427 30232 31443 31749
refl 31422
law 31751
subst 31424 31416 30232 31750 31752
+ 1 31419
= 31420 31754
= 31418 1
+ 30850 31251
+ 30853 27588
= 31758 1
+ 30174 31251
+ 30216 27588
= 31761 30245
refl 31760
law 31763
subst 31762 31251 30184 31290 31764
+ 1 27588
= 31758 31766
refl 31757
law 31768
subst 31767 30850 30174 30894 31769
subst 31759 31760 31405 31765 31770
* 18936 128
+ 30853 30890
= 31772 31773
* 27531 8
* 27531 5
+ 31776 27589
= 31775 31777
all 31778
spec 74 64 4718
spec 31779 112 31780
spec 31774 127 31781
subst 31756 31757 31405 31771 31782
refl 31417
law 31784
subst 31755 31415 31405 31783 31785
subst 31421 31422 31406 31753 31786
* 31401 1
+ 30890 31738
= 31788 31789
spec 30906 31394 30907
spec 31790 14955 31791
subst 31404 31417 31406 31787 31792
subst 31404 31406 30199 31414 31793
* 31395 233
* 31401 1686
= 31796 31788
= 2098 8821
spec 15 127 4718
spec 31798 112 31799
refl 31795
law 31801
subst 31797 233 14955 31800 31802
* 1 1686
= 29523 31804
= 29522 1
* 30913 31303
* 30915 30913
= 31808 1
+ 31246 31393
+ 31248 1
+ 28135 1
+ 18936 31812
= 31811 31813
+ 30902 1
+ 27531 8
= 31815 31816
all 31817
spec 23 64 4718
spec 31818 31245 31819
spec 31814 31393 31820
* 28154 31303
+ 31304 31822
* 28156 30913
+ 31305 31824
= 31825 1
+ 31246 31822
+ 31248 31824
= 31828 31811
= 31824 1
+ 30843 31392
+ 30846 1
+ 1 30846
= 31832 31833
spec 15 30843 4718
spec 31834 31392 31835
* 28154 19392
+ 30707 31837
* 28156 28154
+ 30919 31839
= 31840 1
+ 30843 31837
+ 30846 31839
= 31843 31832
= 31839 1
* 5 31106
* 5 9127
* 17 31847
= 31848 1
* 64 9115
spec 30892 9115 30893
* 59 9115
* 69 9127
* 1 9127
= 31853 31854
refl 31852
law 31856
subst 31855 59 64 18984 31857
= 1 31853
spec 84 9115 30938
subst 31859 31852 31846 31860 31857
subst 31849 31852 31850 31858 31861
subst 31849 31850 31392 31851 31862
* 375 19392
* 5 31864
* 337 28154
* 17 31866
= 31867 70
= 31866 1
* 1 6016
* 5 6022
= 31871 59
refl 31870
law 31873
subst 31872 6016 9115 9236 31874
* 27537 234
spec 31123 234 31124
* 6028 234
* 6037 375
= 31879 27537
refl 31878
law 31881
subst 31880 6028 27537 30945 31882
= 1 31879
spec 27570 234 31134
subst 31884 31878 31864 31885 31882
subst 31869 31878 31876 31883 31886
subst 31869 31876 31870 31877 31887
subst 31869 31870 31106 31875 31888
refl 31865
law 31890
subst 31868 31864 31106 31889 31891
spec 28159 19392 28160
subst 31845 31865 31846 31892 31893
subst 31845 31846 31392 31863 31894
refl 31842
law 31896
subst 31844 31837 31392 31895 31897
+ 1 31839
= 31840 31899
refl 31838
law 31901
subst 31900 30707 30843 30951 31902
subst 31841 31842 31831 31898 31903
* 28156 8
+ 30919 28157
= 31905 31906
* 31517 8
* 31517 5
* 31517 1
+ 31909 31910
= 31908 31911
all 31912
spec 74 28154 4718
spec 31913 1 31914
spec 31907 19392 31915
subst 31830 31838 31831 31904 31916
subst 31830 31831 31393 31836 31917
refl 31827
law 31919
subst 31829 31822 31393 31918 31920
+ 1 31824
= 31825 31922
refl 31823
law 31924
subst 31923 31304 31246 31343 31925
subst 31826 31827 31810 31921 31926
spec 30963 31303 30969
subst 31809 31823 31810 31927 31928
subst 31809 31810 31395 31821 31929
* 30913 28437
* 30915 377
= 31932 30961
refl 31931
law 31934
subst 31933 28437 31303 31368 31935
* 1 377
= 29522 31937
refl 28438
law 31939
subst 31938 377 30913 30999 31940
subst 31806 31931 31807 31936 31941
subst 31806 31807 31395 31930 31942
refl 28439
law 31944
subst 31805 28438 31395 31943 31945
subst 29524 31795 31396 31803 31946
subst 29524 31396 30199 31794 31947
subst 29524 30199 29531 31390 31948
subst 29524 29531 28440 30172 31949
mp 28441 29521 31950
mp 28436 4718 31951
intro 31952
gen 31953
mp 27437 27438 31954
intro 31955
dne 31956
mp 28405 4718 31957
intro 31958
gen 31959
mp 27437 27438 31960
intro 31961
dne 31962
mp 28373 4718 31963
intro 31964
gen 31965
mp 27437 27438 31966
intro 31967
dne 31968
intro 31969
intro 31970
intro 31971
gen 31972
gen 31973
gen 31974
gen 31975
gen 31976
mp 1724 28348 31977
intro 31978
mp 1211 4718 4718
intro 31980
intro 31981
mp 1213 4718 31982
intro 31983
dne 31984
spec 1106 112 4718
mp 1034 31986 4718
intro 31987
mp 1108 31985 31988
= 27522 112
= 27523 127
* 16638 337
= 31992 234
* 18914 298
= 31994 375
* 6016 327
= 31996 1
= 2955 1122
imp 31998 89
all 31999
imp 32000 89
+ 1127 327
= 17 32002
imp 32003 89
all 32004
imp 32005 89
imp 32006 89
imp 32001 32007
imp 32008 89
imp 32009 89
imp 1118 32010
imp 32011 89
imp 32012 89
imp 252 32013
imp 32014 89
imp 32015 89
all 32016
imp 32017 89
imp 32018 89
all 32019
imp 32020 89
= 2575 2115
imp 32022 89
all 32023
imp 32024 89
+ 2120 253
= 17 32026
imp 32027 89
all 32028
imp 32029 89
imp 32030 89
imp 32025 32031
imp 32032 89
imp 32033 89
imp 2112 32034
imp 32035 89
imp 32036 89
imp 252 32037
imp 32038 89
imp 32039 89
all 32040
imp 32041 89
imp 32042 89
all 32043
imp 32044 89
imp 5208 89
imp 2112 32046
imp 32047 89
imp 32048 89
imp 252 32049
imp 32050 89
imp 32051 89
all 32052
imp 32053 89
imp 32054 89
all 32055
imp 32056 89
imp 32057 6305
imp 32045 32058
= 374 2975
imp 32060 89
all 32061
imp 32062 89
+ 2980 112
= 17 32064
imp 32065 89
all 32066
imp 32067 89
imp 32068 89
imp 32063 32069
imp 32070 89
imp 32071 89
imp 2972 32072
imp 32073 89
imp 32074 89
imp 252 32075
imp 32076 89
imp 32077 89
all 32078
imp 32079 89
imp 32080 89
all 32081
imp 32082 89
imp 32083 104
imp 4636 32084
all 32085
spec 1441 253 4718
spec 32086 375 32087
spec 32059 17 32088
mp 32021 32089 4718
mp 1147 32090 4718
subst 18924 375 17 32091 18926
* 19392 327
= 32093 112
= 2092 1159
imp 32095 89
all 32096
imp 32097 89
+ 1164 298
= 17 32099
imp 32100 89
all 32101
imp 32102 89
imp 32103 89
imp 32098 32104
imp 32105 89
imp 32106 89
imp 1155 32107
imp 32108 89
imp 32109 89
imp 252 32110
imp 32111 89
imp 32112 89
all 32113
imp 32114 89
imp 32115 89
all 32116
imp 32117 89
imp 4842 89
imp 1118 32119
imp 32120 89
imp 32121 89
imp 252 32122
imp 32123 89
imp 32124 89
all 32125
imp 32126 89
imp 32127 89
all 32128
imp 32129 89
imp 32130 12509
imp 32021 32131
imp 32057 104
imp 3640 32133
all 32134
spec 1441 327 4718
spec 32135 234 32136
spec 32132 5 32137
mp 32118 32138 4718
mp 1184 32139 4718
subst 19394 234 5 32140 19396
* 70 327
= 32142 112
imp 16293 89
imp 1510 32144
imp 32145 89
imp 32146 89
imp 252 32147
imp 32148 89
imp 32149 89
all 32150
imp 32151 89
imp 32152 89
all 32153
imp 32154 89
= 2092 1478
imp 32156 89
all 32157
imp 32158 89
+ 1483 298
= 17 32160
imp 32161 89
all 32162
imp 32163 89
imp 32164 89
imp 32159 32165
imp 32166 89
imp 32167 89
imp 1475 32168
imp 32169 89
imp 32170 89
imp 252 32171
imp 32172 89
imp 32173 89
all 32174
imp 32175 89
imp 32176 89
all 32177
imp 32178 89
imp 29427 19020
imp 32179 32180
imp 12557 89
imp 1155 32182
imp 32183 89
imp 32184 89
imp 252 32185
imp 32186 89
imp 32187 89
all 32188
imp 32189 89
imp 32190 89
all 32191
imp 32192 89
imp 32193 104
imp 1184 32194
all 32195
spec 1441 337 4718
spec 32196 127 32197
spec 32181 1 32198
mp 32155 32199 4718
imp 734 292
all 32201
all 32202
= 336 13290
imp 32204 89
all 32205
imp 32206 89
+ 13295 127
= 17 32208
imp 32209 89
all 32210
imp 32211 89
imp 32212 89
imp 32207 32213
imp 32214 89
imp 32215 89
imp 32203 32216
imp 32217 89
imp 32218 89
imp 252 32219
imp 32220 89
imp 32221 89
all 32222
imp 32223 89
imp 32224 89
all 32225
imp 32226 89
+ 327 337
= 1109 32228
+ 1 298
= 14979 32230
= 127 298
imp 32231 32232
= 8821 13
= 234 5
imp 32234 32235
all 32236
spec 46 112 4718
spec 32237 337 32238
spec 32233 327 32239
+ 253 127
= 32241 1
+ 253 298
= 1 32243
refl 32228
law 32245
subst 32244 32228 253 4718 32246
subst 32242 253 32228 32247 4718
mp 32229 32240 32248
subst 32227 112 337 32249 4718
mp 27471 32200 32250
subst 16254 127 1 32251 16256
subst 32143 1 127 32252 4718
subst 32094 5 234 32141 32253
subst 31997 17 375 32092 32254
intro 32255
mp 1186 4718 4718
intro 32257
intro 32258
mp 1188 4718 32259
intro 32260
dne 32261
mp 1186 32256 32262
intro 32263
mp 403 4718 4718
intro 32265
intro 32266
mp 1188 4718 32267
intro 32268
dne 32269
mp 403 32264 32270
intro 32271
mp 1189 4718 4718
intro 32273
intro 32274
mp 1191 4718 32275
intro 32276
dne 32277
mp 1189 32272 32278
intro 32279
mp 1184 4718 4718
intro 32281
intro 32282
mp 1191 4718 32283
intro 32284
dne 32285
mp 1184 32280 32286
intro 32287
mp 1192 4718 4718
intro 32289
intro 32290
mp 1194 4718 32291
intro 32292
dne 32293
mp 1192 32288 32294
intro 32295
mp 1147 4718 4718
intro 32297
intro 32298
mp 1194 4718 32299
intro 32300
dne 32301
mp 1147 32296 32302
intro 32303
mp 1195 4718 4718
intro 32305
intro 32306
mp 1197 4718 32307
intro 32308
dne 32309
mp 1195 32304 32310
intro 32311
mp 1110 4718 4718
intro 32313
intro 32314
mp 1197 4718 32315
intro 32316
dne 32317
mp 1110 32312 32318
intro 32319
mp 1198 32320 4718
mp 31995 4718 32321
intro 32322
gen 32323
mp 1200 4718 32324
intro 32325
dne 32326
mp 31993 4718 32327
intro 32328
gen 32329
mp 1203 4718 32330
intro 32331
dne 32332
mp 31991 4718 32333
intro 32334
gen 32335
mp 1206 4718 32336
intro 32337
dne 32338
mp 31990 4718 32339
intro 32340
gen 32341
mp 1209 31989 32342
intro 32343
dne 32344
intro 32345
intro 32346
intro 32347
intro 32348
intro 32349
gen 32350
gen 32351
gen 32352
gen 32353
gen 32354
gen 32355
gen 32356
mp 1454 31979 32357
intro 32358
imp 13885 89
imp 28274 32360
imp 32361 89
imp 32362 89
imp 252 32363
imp 32364 89
imp 32365 89
all 32366
imp 32367 89
imp 32368 89
all 32369
imp 32370 89
imp 28286 104
imp 32371 32372
all 32373
all 32374
imp 1441 32375
all 32376
imp 1341 104
imp 1282 32378
all 32379
all 32380
ind 1441
spec 1343 5 4718
mp 1282 32383 4718
subst 2799 51 1 28262 32384
intro 32385
intro 32386
gen 32387
gen 32388
mp 32381 32382 32389
= 17 527
imp 32391 89
imp 403 32392
imp 32393 89
imp 32394 89
all 32395
= 169 299
imp 32397 89
all 32398
imp 32399 89
imp 32400 292
all 32401
all 32402
imp 4329 89
imp 32403 32404
imp 32405 89
imp 32406 89
imp 252 32407
imp 32408 89
imp 32409 89
all 32410
imp 32411 89
imp 32412 89
all 32413
imp 32414 89
= 5 789
imp 32416 89
imp 27488 32417
imp 32418 89
imp 32419 89
all 32420
imp 32421 89
imp 32415 32422
spec 1412 17 4718
spec 32423 5 32424
mp 32371 32425 4718
= 17 789
imp 32427 89
imp 27488 32428
imp 32429 89
imp 32430 89
all 32431
= 336 4316
imp 32433 89
all 32434
imp 32435 89
+ 4321 127
= 17 32437
imp 32438 89
all 32439
imp 32440 89
imp 32441 89
imp 32436 32442
imp 32443 89
imp 32444 89
imp 32403 32445
imp 32446 89
imp 32447 89
imp 252 32448
imp 32449 89
imp 32450 89
all 32451
imp 32452 89
imp 32453 89
all 32454
imp 32455 89
imp 13963 89
imp 11088 32457
imp 32458 89
imp 32459 89
imp 252 32460
imp 32461 89
imp 32462 89
all 32463
imp 32464 89
imp 32465 89
all 32466
imp 32467 89
= 5 28437
imp 32469 89
imp 27435 32470
imp 32471 89
imp 32472 89
all 32473
imp 32474 89
imp 32468 32475
spec 1412 112 4718
spec 32476 5 32477
mp 32456 32478 4718
= 29541 1
mp 32427 4718 4718
intro 32481
intro 32482
mp 32429 4718 32483
intro 32484
dne 32485
subst 16376 17 789 32486 16519
= 29541 28437
imp 27435 2799
imp 326 32489
imp 27799 104
imp 1820 32491
all 32492
spec 32493 5 4718
spec 32490 1 32494
= 112 786
imp 32496 89
imp 365 32497
mp 365 4718 4718
intro 32499
intro 32500
mp 32498 4718 32501
intro 32502
dne 32503
mp 365 32495 32504
mp 27488 4718 4718
intro 32506
intro 32507
mp 32429 4718 32508
intro 32509
dne 32510
mp 27488 32505 32511
refl 786
law 32513
subst 32488 5 1 32512 32514
subst 32480 789 17 32487 32515
mp 32496 4718 4718
intro 32517
intro 32518
mp 32498 4718 32519
intro 32520
dne 32521
subst 13404 786 17 32516 32522
mp 13403 4718 32523
intro 32524
gen 32525
mp 32432 32479 32526
intro 32527
dne 32528
mp 37 4718 32529
intro 32530
gen 32531
mp 32396 32426 32532
intro 32533
dne 32534
intro 32535
intro 32536
gen 32537
gen 32538
intro 32539
gen 32540
mp 32377 32390 32541
mp 1442 32359 32542
intro 32543
imp 32396 89
= 112 789
imp 32546 89
imp 27488 32547
imp 32548 89
imp 32549 89
all 32550
imp 32551 89
s 29541
= 7 32553
imp 32554 89
all 32555
imp 32556 89
* 1 32553
+ 32558 5
= 112 32559
imp 32560 89
all 32561
imp 32562 89
imp 32563 89
imp 32557 32564
imp 32565 89
imp 32566 89
all 32567
= 234 265
imp 32569 89
all 32570
imp 32571 89
imp 32572 89
imp 263 32573
imp 32574 89
imp 32575 89
all 32576
imp 32577 89
all 32578
spec 559 5 4718
spec 32579 1 32580
spec 557 112 32581
= 127 28437
imp 32583 89
imp 27435 32584
imp 32585 89
imp 32586 89
all 32587
imp 32588 89
spec 32587 1 4718
= 127 245
imp 32591 89
all 32592
imp 32593 89
imp 32594 89
imp 243 32595
imp 32596 89
= 375 265
imp 32598 89
all 32599
imp 32600 89
imp 32601 89
imp 263 32602
imp 32603 89
= 375 284
imp 32605 89
all 32606
imp 32607 89
imp 32608 89
imp 282 32609
imp 32610 89
imp 32604 32611
imp 369 32612
all 32613
all 32614
= 169 378
imp 32616 89
all 32617
imp 32618 89
+ 383 17
= 127 32620
imp 32621 89
all 32622
imp 32623 89
imp 32624 89
imp 32619 32625
imp 32626 89
imp 32627 89
imp 32615 32628
imp 32629 89
imp 32630 89
imp 32597 32631
imp 32632 89
imp 32633 89
all 32634
imp 32635 89
spec 27486 17 4718
= 237 23350
imp 32638 89
all 32639
imp 32640 89
+ 23355 51
= 112 32642
imp 32643 89
all 32644
imp 32645 89
imp 32646 89
imp 32641 32647
imp 32648 89
* 276 127
s 32650
= 275 32651
imp 32652 89
all 32653
imp 32654 89
* 1 32651
+ 32656 273
= 234 32657
imp 32658 89
all 32659
imp 32660 89
imp 32661 89
imp 32655 32662
imp 32663 89
imp 962 32664
imp 1372 32665
all 32666
all 32667
imp 32668 32567
imp 32669 89
imp 32670 89
imp 32649 32671
imp 32672 89
spec 32634 5 4718
mp 32649 4718 4718
= 7 607
imp 32676 89
all 32677
imp 32678 89
+ 24571 5
= 375 32680
imp 32681 89
all 32682
imp 32683 89
imp 32684 89
imp 32679 32685
imp 32686 89
+ 13290 1
= 32688 24581
imp 32689 89
all 32690
imp 32691 89
+ 24586 13289
= 375 32693
imp 32694 89
all 32695
imp 32696 89
imp 32697 89
imp 32692 32698
imp 32699 89
imp 32687 32700
imp 26098 32701
* 276 375
s 32703
= 275 32704
imp 32705 89
all 32706
imp 32707 89
* 1 32704
+ 32709 273
= 337 32710
imp 32711 89
all 32712
imp 32713 89
imp 32714 89
imp 32708 32715
imp 32716 89
imp 749 32717
imp 11085 32718
all 32719
spec 32720 5 4718
spec 32702 1 32721
imp 22685 22691
imp 26066 32723
imp 108 22269
imp 25258 32725
all 32726
spec 125 6 4718
spec 32727 375 32728
spec 32724 376 32729
mp 1372 32730 4718
mp 22681 32731 22699
mp 28271 32722 32732
mp 962 32733 4718
intro 32734
intro 32735
gen 32736
gen 32737
mp 32668 4718 32738
mp 32566 32739 4718
intro 32740
mp 32670 32675 32741
intro 32742
mp 32673 32674 32743
intro 32744
mp 32636 32637 32745
intro 32746
mp 27488 4718 32747
+ 1377 1
* 1643 17
s 32750
= 32749 32751
imp 32752 89
all 32753
imp 32754 89
* 1 32751
+ 32756 1376
= 112 32757
imp 32758 89
all 32759
imp 32760 89
imp 32761 89
imp 32755 32762
imp 32763 89
= 336 32751
imp 32765 89
all 32766
imp 32767 89
+ 32756 127
= 112 32769
imp 32770 89
all 32771
imp 32772 89
imp 32773 89
imp 32768 32774
imp 32775 89
= 7 22433
imp 32777 89
all 32778
imp 32779 89
+ 22438 5
= 127 32781
imp 32782 89
all 32783
imp 32784 89
imp 32785 89
imp 32780 32786
imp 32787 89
imp 32788 13404
imp 22725 32789
= 169 22727
imp 32791 89
all 32792
imp 32793 89
+ 22732 17
= 234 32795
imp 32796 89
all 32797
imp 32798 89
imp 32799 89
imp 32794 32800
imp 32801 89
imp 22752 104
imp 32802 32803
all 32804
imp 32687 104
imp 24579 32806
all 32807
all 32808
= 337 685
imp 32810 89
all 32811
imp 32812 89
imp 32813 89
imp 683 32814
imp 32815 89
= 337 835
imp 32817 89
all 32818
imp 32819 89
imp 32820 89
imp 834 32821
imp 32822 89
imp 32823 104
imp 32816 32824
all 32825
all 32826
all 32827
spec 848 17 4718
spec 32828 5 32829
spec 32809 335 32830
spec 32805 112 32831
spec 32790 789 32832
mp 32776 32833 4718
= 297 296
imp 32835 89
all 32836
imp 32837 89
= 7 22418
imp 32839 89
all 32840
imp 32841 89
+ 22423 5
= 127 32843
imp 32844 89
all 32845
imp 32846 89
imp 32847 89
imp 32842 32848
imp 32849 89
+ 378 1
= 32851 22433
imp 32852 89
all 32853
imp 32854 89
+ 22438 377
= 127 32856
imp 32857 89
all 32858
imp 32859 89
imp 32860 89
imp 32855 32861
imp 32862 89
imp 32850 32863
imp 15330 32864
imp 28271 32665
all 32866
spec 32867 127 4718
spec 32865 1 32868
spec 92 335 4718
mp 32838 32869 32870
mp 32566 32871 4718
mp 32764 32834 32872
mp 32546 32748 32873
intro 32874
mp 32549 32590 32875
intro 32876
mp 32589 4718 32877
intro 32878
gen 32879
mp 32568 32582 32880
intro 32881
dne 32882
intro 32883
mp 1358 4718 22883
intro 32885
dne 32886
mp 1356 32884 32887
intro 32888
mp 994 4718 4718
intro 32890
intro 32891
mp 1358 4718 32892
intro 32893
dne 32894
mp 994 32889 32895
intro 32896
mp 1359 4718 4718
intro 32898
intro 32899
mp 1361 4718 32900
intro 32901
dne 32902
mp 1359 32897 32903
intro 32904
mp 252 4718 4718
intro 32906
intro 32907
mp 1361 4718 32908
intro 32909
dne 32910
mp 252 32905 32911
intro 32912
mp 1362 32913 4718
mp 32552 4718 32914
intro 32915
gen 32916
mp 1364 4718 32917
intro 32918
dne 32919
mp 32545 4718 32920
intro 32921
gen 32922
mp 1367 4718 32923
intro 32924
dne 32925
intro 32926
gen 32927
gen 32928
mp 1413 32544 32929
intro 32930
= 5 51
= 17 51
spec 23377 51 23427
mp 1329 32934 4718
mp 252 32935 4718
intro 32936
mp 1331 4718 23442
intro 32938
dne 32939
mp 1329 32937 32940
intro 32941
mp 443 4718 4718
intro 32943
intro 32944
mp 1331 4718 32945
intro 32946
dne 32947
mp 443 32942 32948
intro 32949
mp 1332 4718 4718
intro 32951
intro 32952
mp 1334 4718 32953
intro 32954
dne 32955
mp 1332 32950 32956
intro 32957
mp 1334 4718 32908
intro 32959
dne 32960
mp 252 32958 32961
intro 32962
mp 1335 32963 4718
mp 32933 4718 32964
intro 32965
gen 32966
mp 1337 4718 32967
intro 32968
dne 32969
mp 32932 4718 32970
intro 32971
gen 32972
mp 1340 4718 32973
intro 32974
dne 32975
intro 32976
gen 32977
mp 1344 32931 32978
intro 32979
imp 204 89
spec 780 1 4718
spec 779 5 32982
mp 32981 32983 4718
mp 186 4718 32984
intro 32985
dne 32986
intro 32987
gen 32988
gen 32989
mp 1317 32980 32990
intro 32991
* 55 51
= 32993 1
+ 0 5
= 32995 5
+ 0 17
= 32997 17
= 32993 5
imp 11399 1231
imp 1070 1291
imp 33001 89
imp 33002 89
imp 11405 33003
imp 33004 89
imp 33005 89
all 33006
imp 33007 89
imp 33008 89
all 33009
imp 33010 89
imp 33011 89
all 33012
imp 33013 89
imp 33014 89
all 33015
imp 33016 89
imp 11404 33017
imp 33018 89
imp 33000 33019
imp 33020 89
imp 32999 33021
imp 1402 33022
imp 455 33023
imp 1437 33024
imp 32998 33025
= 1233 112
= 336 0
imp 33028 89
all 33029
imp 33030 89
imp 33031 1231
= 2 127
imp 33033 89
all 33034
imp 33035 89
= 1233 337
imp 1796 1291
imp 33038 89
imp 33039 89
imp 33037 33040
imp 33041 89
imp 33042 89
all 33043
imp 33044 89
imp 33045 89
all 33046
imp 33047 89
imp 33048 89
all 33049
imp 33050 89
imp 33051 89
all 33052
imp 33053 89
imp 33036 33054
imp 33055 89
imp 33032 33056
imp 33057 89
imp 1284 33058
imp 403 33059
imp 1282 33060
imp 27198 33061
imp 33027 33062
all 33063
+ 0 127
= 33065 127
= 297 0
imp 33067 89
all 33068
imp 33069 89
imp 33070 1231
= 2 234
imp 33072 89
all 33073
imp 33074 89
= 1233 298
imp 1503 1291
imp 33077 89
imp 33078 89
imp 33076 33079
imp 33080 89
imp 33081 89
all 33082
imp 33083 89
imp 33084 89
all 33085
imp 33086 89
imp 33087 89
all 33088
imp 33089 89
imp 33090 89
all 33091
imp 33092 89
imp 33075 33093
imp 33094 89
imp 33071 33095
imp 33096 89
imp 1284 33097
imp 27488 33098
imp 1282 33099
imp 1258 33100
imp 33066 33101
all 33102
all 33103
= 2446 0
imp 33105 89
all 33106
imp 33107 89
imp 33108 1231
= 2 375
imp 33110 89
all 33111
imp 33112 89
= 1233 327
imp 2480 1291
imp 33115 89
imp 33116 89
imp 33114 33117
imp 33118 89
imp 33119 89
all 33120
imp 33121 89
imp 33122 89
all 33123
imp 33124 89
imp 33125 89
all 33126
imp 33127 89
imp 33128 89
all 33129
imp 33130 89
imp 33113 33131
imp 33132 89
imp 33109 33133
imp 33134 89
imp 1284 33135
imp 403 33136
imp 1282 33137
imp 326 33138
imp 11340 33139
all 33140
all 33141
all 33142
= 1097 0
imp 33144 89
all 33145
imp 33146 89
imp 33147 1102
= 2 337
imp 33149 89
all 33150
imp 33151 89
= 1233 253
imp 1282 1190
imp 33154 89
imp 33155 89
imp 1147 33156
imp 33157 89
imp 33158 89
imp 33153 33159
imp 33160 89
imp 33161 89
all 33162
imp 33163 89
imp 33164 89
all 33165
imp 33166 89
imp 33167 89
all 33168
imp 33169 89
imp 33170 89
all 33171
imp 33172 89
imp 33152 33173
imp 33174 89
imp 33148 33175
imp 33176 89
imp 1096 33177
imp 403 33178
imp 1282 33179
imp 1070 33180
imp 11405 33181
all 33182
all 33183
all 33184
all 33185
spec 27391 0 27392
spec 33186 51 33187
spec 33143 5 33188
spec 33104 1 33189
spec 33064 51 33190
spec 33026 1 33191
spec 3 5 4718
mp 32996 33192 33193
mp 987 33194 4718
mp 455 33195 4718
mp 987 33196 4718
* 238 51
= 33198 1
= 33198 52
refl 32993
law 33201
subst 33200 55 1 31357 33202
subst 33199 52 1 27408 33203
mp 32994 33197 33204
mp 11361 4718 33205
intro 33206
gen 33207
mp 1030 27175 33208
intro 33209
dne 33210
gen 33211
mp 1313 32992 33212
intro 33213
spec 181 375 4718
= 2818 5
imp 33216 89
all 33217
imp 33218 89
imp 33219 15344
imp 15723 33220
= 2955 17
imp 33222 89
all 33223
imp 33224 89
= 2955 5
imp 33226 89
all 33227
imp 33228 89
imp 108 33229
imp 33225 33230
all 33231
spec 125 376 4718
spec 33232 234 33233
spec 33221 375 33234
mp 1101 33235 4718
mp 1108 33236 31988
mp 27311 33215 33237
intro 33238
dne 33239
intro 33240
mp 1103 4718 33241
+ 298 375
= 33243 327
imp 27799 16789
imp 33245 89
imp 33246 89
imp 2164 33247
imp 33248 89
imp 33249 89
imp 2480 33250
imp 33251 89
imp 33252 89
imp 33244 33253
imp 33254 89
imp 33255 89
all 33256
imp 33257 89
imp 33258 89
all 33259
imp 33260 89
imp 33261 89
all 33262
imp 33263 89
spec 1208 112 4718
+ 337 234
= 33266 298
imp 12523 89
imp 1475 33268
imp 33269 89
imp 33270 89
imp 252 33271
imp 33272 89
imp 33273 89
all 33274
imp 33275 89
imp 33276 89
all 33277
imp 33278 89
imp 29807 89
imp 27435 33280
imp 33281 89
imp 33282 89
imp 1538 33283
imp 33284 89
imp 33285 89
imp 33279 33286
imp 33287 89
imp 33288 89
imp 33267 33289
imp 33290 89
imp 33291 89
all 33292
imp 33293 89
imp 33294 89
all 33295
imp 33296 89
spec 33262 17 4718
= 25845 337
= 2446 1513
imp 33300 89
all 33301
imp 33302 89
+ 1518 375
= 17 33304
imp 33305 89
all 33306
imp 33307 89
imp 33308 89
imp 33303 33309
imp 33310 89
imp 33311 89
imp 1510 33312
imp 33313 89
imp 33314 89
imp 252 33315
imp 33316 89
imp 33317 89
all 33318
imp 33319 89
imp 33320 89
all 33321
imp 33322 89
imp 29799 89
imp 27488 33324
imp 33325 89
imp 33326 89
imp 1070 33327
imp 33328 89
imp 33329 89
imp 33323 33330
imp 33331 89
imp 33332 89
imp 33299 33333
imp 33334 89
imp 33335 89
all 33336
imp 33337 89
spec 33295 5 4718
spec 33336 1 4718
mp 1034 4718 4718
mp 1070 4718 4718
mp 1094 4718 4718
mp 1096 32265 4718
intro 33344
mp 1617 33343 33345
intro 33346
mp 1734 33342 33347
intro 33348
mp 1737 33341 33349
intro 33350
mp 1740 33340 33351
intro 33352
mp 33338 33339 33353
intro 33354
mp 33297 33298 33355
intro 33356
mp 33264 33265 33357
intro 33358
intro 33359
mp 1211 33242 33360
intro 33361
intro 33362
intro 33363
intro 33364
intro 33365
intro 33366
gen 33367
gen 33368
gen 33369
gen 33370
gen 33371
gen 33372
gen 33373
mp 1226 33214 33374
intro 33375
imp 1368 89
all 33377
imp 33378 89
imp 1031 33379
all 33380
imp 1341 89
all 33382
imp 33383 89
ind 1031
spec 33382 51 4718
mp 455 33386 4718
intro 33387
mp 33384 33385 33388
imp 28286 89
all 33390
imp 33391 89
spec 33390 58 4718
* 296 112
s 33394
+ 33395 1
= 33396 2516
imp 33397 89
all 33398
imp 33399 89
+ 2521 33394
= 17 33401
imp 33402 89
all 33403
imp 33404 89
imp 33405 89
imp 33400 33406
imp 33407 89
imp 33408 89
imp 28274 33409
imp 33410 89
imp 33411 89
imp 252 33412
imp 33413 89
imp 33414 89
all 33415
imp 33416 89
imp 33417 89
all 33418
imp 33419 89
imp 1402 33420
spec 1027 5 4718
spec 33421 1 33422
mp 987 33423 4718
mp 1025 33393 33424
intro 33425
mp 33392 4718 33426
intro 33427
gen 33428
mp 1030 4718 33429
intro 33430
dne 33431
intro 33432
gen 33433
mp 33381 33389 33434
mp 1032 33376 33435
intro 33436
* 296 127
s 33438
+ 33439 1
= 33440 2516
imp 33441 89
all 33442
imp 33443 89
+ 2521 33438
= 17 33445
imp 33446 89
all 33447
imp 33448 89
imp 33449 89
imp 33444 33450
imp 33451 89
imp 33452 89
imp 28274 33453
imp 33454 89
imp 33455 89
imp 252 33456
imp 33457 89
imp 33458 89
all 33459
imp 33460 89
imp 33461 89
all 33462
imp 33463 89
* 376 234
s 33465
+ 33466 1
= 33467 4316
imp 33468 89
all 33469
imp 33470 89
+ 4321 33465
= 17 33472
imp 33473 89
all 33474
imp 33475 89
imp 33476 89
imp 33471 33477
imp 33478 89
imp 33479 89
imp 32403 33480
imp 33481 89
imp 33482 89
imp 252 33483
imp 33484 89
imp 33485 89
all 33486
imp 33487 89
imp 33488 89
all 33489
imp 33490 89
imp 32400 24066
all 33492
all 33493
imp 33494 89
imp 33479 33495
imp 33496 89
imp 33497 89
all 33498
imp 33499 89
imp 33500 89
all 33501
imp 11085 24078
all 33503
all 33504
imp 33505 89
imp 13963 33506
imp 33507 89
imp 33508 89
all 33509
imp 33510 89
imp 33511 89
all 33512
imp 33513 89
* 373 17
spec 929 373 24114
spec 33514 33515 33516
* 338 375
s 33518
+ 33519 1
= 33520 11091
imp 33521 89
all 33522
imp 33523 89
+ 11096 33518
= 17 33525
imp 33526 89
all 33527
imp 33528 89
imp 33529 89
imp 33524 33530
imp 33531 89
imp 33532 89
imp 11088 33533
imp 33534 89
imp 33535 89
imp 252 33536
imp 33537 89
imp 33538 89
all 33539
imp 33540 89
imp 33541 89
all 33542
imp 33543 89
* 299 337
s 33545
+ 33546 1
= 33547 11260
imp 33548 89
all 33549
imp 33550 89
+ 11265 33545
= 17 33552
imp 33553 89
all 33554
imp 33555 89
imp 33556 89
imp 33551 33557
imp 33558 89
imp 33559 89
imp 11257 33560
imp 33561 89
imp 33562 89
imp 252 33563
imp 33564 89
imp 33565 89
all 33566
imp 33567 89
imp 33568 89
all 33569
imp 33570 89
= 112 245
imp 33572 89
all 33573
imp 33574 89
imp 33575 89
imp 243 33576
imp 33577 89
= 234 284
imp 33579 89
all 33580
imp 33581 89
imp 33582 89
imp 282 33583
imp 33584 89
imp 32575 33585
imp 11085 33586
all 33587
all 33588
= 112 33525
imp 33590 89
all 33591
imp 33592 89
imp 33593 89
imp 33524 33594
imp 33595 89
imp 33596 89
imp 33589 33597
imp 33598 89
imp 33599 89
imp 33578 33600
imp 33601 89
imp 33602 89
all 33603
imp 33604 89
spec 33569 5 4718
spec 33603 1 4718
= 237 22567
imp 33608 89
all 33609
imp 33610 89
+ 22572 51
= 127 33612
imp 33613 89
all 33614
imp 33615 89
imp 33616 89
imp 33611 33617
imp 33618 89
= 456 376
imp 33620 89
all 33621
imp 33622 89
imp 24219 24239
spec 33493 0 4718
spec 33624 51 33625
spec 460 234 4718
mp 33623 33626 33627
mp 33619 33628 4718
mp 252 4718 33629
= 5 337
imp 33631 89
* 276 234
s 33633
= 275 33634
imp 33635 89
all 33636
imp 33637 89
* 1 33634
+ 33639 273
= 375 33640
imp 33641 89
all 33642
imp 33643 89
imp 33644 89
imp 33638 33645
imp 33646 89
= 11240 299
imp 33648 89
all 33649
imp 33650 89
= 11430 1043
imp 33652 89
all 33653
imp 33654 89
= 7 22597
imp 33656 89
all 33657
imp 33658 89
+ 22602 5
= 337 33660
imp 33661 89
all 33662
imp 33663 89
imp 33664 89
imp 33659 33665
imp 33666 89
= 7 2206
imp 33668 89
all 33669
imp 33670 89
+ 2211 5
= 234 33672
imp 33673 89
all 33674
imp 33675 89
imp 33676 89
imp 33671 33677
imp 33678 89
imp 33667 33679
imp 33655 33680
imp 915 24065
imp 11254 33682
all 33683
spec 33684 6 4718
spec 33681 58 33685
= 11430 6
imp 33687 89
all 33688
imp 33689 89
imp 22691 33690
spec 175 6 4718
spec 33691 337 33692
mp 369 33693 4718
mp 33651 33686 33694
= 374 327
imp 33696 89
all 33697
imp 33698 89
= 32688 22597
imp 33700 89
all 33701
imp 33702 89
+ 22602 13289
= 337 33704
imp 33705 89
all 33706
imp 33707 89
imp 33708 89
imp 33703 33709
imp 33710 89
imp 22796 33711
imp 33699 33712
* 276 337
s 33714
= 275 33715
imp 33716 89
all 33717
imp 33718 89
* 1 33715
+ 33720 273
= 298 33721
imp 33722 89
all 33723
imp 33724 89
imp 33725 89
imp 33719 33726
imp 33727 89
imp 915 33728
imp 257 33729
all 33730
spec 33731 5 4718
spec 33713 1 33732
mp 369 33733 4718
all 33684
imp 1917 948
all 33736
all 33737
= 374 1043
imp 33739 89
all 33740
imp 33741 89
imp 842 22796
imp 33742 33743
imp 33738 33744
* 168 327
s 33746
= 7 33747
imp 33748 89
all 33749
imp 33750 89
* 1 33747
+ 33752 5
= 253 33753
imp 33754 89
all 33755
imp 33756 89
imp 33757 89
imp 33751 33758
imp 33759 89
imp 33760 915
imp 1583 33761
all 33762
all 33763
imp 24065 915
imp 11254 33765
imp 33764 33766
all 33767
* 168 253
s 33769
= 7 33770
imp 33771 89
all 33772
imp 33773 89
* 1 33770
+ 33775 5
= 1035 33776
imp 33777 89
all 33778
imp 33779 89
imp 33780 89
imp 33774 33781
imp 33782 89
imp 33783 947
imp 734 33784
all 33785
all 33786
imp 749 947
imp 955 33788
imp 33787 33789
all 33790
all 33791
* 168 1035
s 33793
= 7 33794
imp 33795 89
all 33796
imp 33797 89
* 1 33794
+ 33799 5
= 1156 33800
imp 33801 89
all 33802
imp 33803 89
imp 33804 89
imp 33798 33805
imp 33806 89
= 253 742
imp 33808 89
all 33809
imp 33810 89
imp 33811 89
imp 740 33812
imp 33813 89
imp 33807 33814
imp 734 33815
all 33816
all 33817
= 298 861
imp 33819 89
all 33820
imp 33821 89
imp 33822 89
imp 859 33823
imp 33824 89
imp 33825 33760
imp 955 33826
imp 33818 33827
all 33828
all 33829
all 33830
* 168 1156
s 33832
= 7 33833
imp 33834 89
all 33835
imp 33836 89
* 1 33833
+ 33838 5
= 1119 33839
imp 33840 89
all 33841
imp 33842 89
imp 33843 89
imp 33837 33844
imp 33845 89
imp 33846 749
imp 734 33847
all 33848
all 33849
imp 962 33783
imp 955 33851
imp 33850 33852
all 33853
all 33854
all 33855
all 33856
= 1148 940
imp 33858 89
all 33859
imp 33860 89
imp 33861 89
imp 938 33862
imp 33863 89
imp 33864 749
imp 734 33865
all 33866
all 33867
= 1156 742
imp 33869 89
all 33870
imp 33871 89
imp 33872 89
imp 740 33873
imp 33874 89
imp 962 33875
imp 955 33876
imp 33868 33877
all 33878
all 33879
all 33880
all 33881
all 33882
spec 971 234 4718
spec 33883 127 33884
spec 33857 112 33885
spec 33831 17 33886
spec 33792 338 33887
spec 33768 5 33888
spec 33745 1 33889
mp 33735 33890 4718
mp 32400 33891 4718
mp 272 33892 4718
mp 24065 33734 33893
mp 33647 33695 33894
intro 33895
= 25 298
imp 33897 89
all 33898
imp 33899 89
imp 2799 89
imp 33901 22691
imp 121 33902
spec 210 5 4718
spec 33903 337 33904
= 374 6
imp 33906 89
all 33907
imp 33908 89
imp 33909 121
spec 492 5 4718
spec 33910 337 33911
mp 32400 33912 4718
mp 33900 33905 33913
mp 33632 33914 4718
mp 369 33896 33915
mp 291 4718 33916
intro 33917
* 6 17
s 33919
+ 33920 1
* 11073 127
s 33922
= 33921 33923
imp 33924 89
all 33925
imp 33926 89
* 1 33923
+ 33928 33919
= 234 33929
imp 33930 89
all 33931
imp 33932 89
imp 33933 89
imp 33927 33934
imp 33935 89
subst 8303 5 337 4718 8394
+ 1045 1
* 1921 127
s 33939
= 33938 33940
imp 33941 89
all 33942
imp 33943 89
* 1 33940
+ 33945 1044
= 234 33946
imp 33947 89
all 33948
imp 33949 89
imp 33950 89
imp 33944 33951
imp 33952 89
= 7 28443
imp 33954 89
all 33955
imp 33956 89
* 1 28443
+ 33958 5
= 127 33959
imp 33960 89
all 33961
imp 33962 89
imp 33963 89
imp 33957 33964
imp 33965 89
= 1097 28443
imp 33967 89
all 33968
imp 33969 89
+ 33958 337
= 127 33971
imp 33972 89
all 33973
imp 33974 89
imp 33975 89
imp 33970 33976
imp 33977 89
= 2092 28470
imp 33979 89
all 33980
imp 33981 89
* 1 28470
+ 33983 298
= 234 33984
imp 33985 89
all 33986
imp 33987 89
imp 33988 89
imp 33982 33989
imp 33990 89
= 7 28470
imp 33992 89
all 33993
imp 33994 89
+ 33983 5
= 234 33996
imp 33997 89
all 33998
imp 33999 89
imp 34000 89
imp 33995 34001
imp 34002 89
imp 34003 6305
imp 33991 34004
= 169 28497
imp 34006 89
all 34007
imp 34008 89
* 1 28497
+ 34010 17
= 375 34011
imp 34012 89
all 34013
imp 34014 89
imp 34015 89
imp 34009 34016
imp 34017 89
= 7 28497
imp 34019 89
all 34020
imp 34021 89
+ 34010 5
= 375 34023
imp 34024 89
all 34025
imp 34026 89
imp 34027 89
imp 34022 34028
imp 34029 89
imp 34030 104
imp 34018 34031
all 34032
spec 22800 337 22814
spec 34033 375 34034
spec 34005 1 34035
* 299 234
s 34037
= 1097 34038
imp 34039 89
all 34040
imp 34041 89
* 1 34038
+ 34043 337
= 375 34044
imp 34045 89
all 34046
imp 34047 89
imp 34048 89
imp 34042 34049
imp 34050 89
* 1043 375
s 34052
= 7 34053
imp 34054 89
all 34055
imp 34056 89
* 1 34053
+ 34058 5
= 337 34059
imp 34060 89
all 34061
imp 34062 89
imp 34063 89
imp 34057 34064
imp 34065 89
imp 34066 34003
imp 21576 34067
spec 33684 337 4718
spec 34068 375 34069
mp 21503 34070 24816
mp 34051 34071 4718
mp 33978 34036 34072
= 169 648
imp 34074 89
all 34075
imp 34076 89
* 1 648
+ 34078 17
= 234 34079
imp 34080 89
all 34081
imp 34082 89
imp 34083 89
imp 34077 34084
imp 34085 89
subst 34086 5 337 4718 4718
mp 33966 34073 34087
subst 33953 375 1 34088 4718
subst 33936 337 5 33937 34089
mp 291 4718 34090
intro 34091
mp 33632 33918 34092
intro 34093
dne 34094
intro 34095
intro 34096
gen 34097
gen 34098
mp 32403 4718 34099
mp 33479 34100 4718
intro 34101
mp 33482 33630 34102
intro 34103
mp 33485 33607 34104
intro 34105
mp 33605 33606 34106
intro 34107
intro 34108
mp 33494 4718 4718
intro 34110
intro 34111
mp 33496 4718 34112
intro 34113
dne 34114
mp 33494 34109 34115
intro 34116
mp 33479 4718 4718
intro 34118
intro 34119
mp 33496 4718 34120
intro 34121
dne 34122
mp 33479 34117 34123
intro 34124
mp 33497 34125 4718
mp 33571 4718 34126
intro 34127
gen 34128
mp 33499 4718 34129
intro 34130
dne 34131
mp 33544 4718 34132
intro 34133
gen 34134
mp 33502 33517 34135
intro 34136
dne 34137
intro 34138
mp 896 4718 4718
intro 34140
intro 34141
mp 977 4718 34142
intro 34143
dne 34144
mp 896 34139 34145
intro 34146
mp 975 4718 4718
intro 34148
intro 34149
mp 977 4718 34150
intro 34151
dne 34152
mp 975 34147 34153
intro 34154
mp 978 4718 4718
intro 34156
intro 34157
mp 980 4718 34158
intro 34159
dne 34160
mp 978 34155 34161
intro 34162
mp 980 4718 32908
intro 34164
dne 34165
mp 252 34163 34166
intro 34167
mp 981 34168 4718
mp 33491 4718 34169
intro 34170
gen 34171
mp 983 4718 34172
intro 34173
dne 34174
mp 33464 4718 34175
intro 34176
gen 34177
mp 986 4718 34178
intro 34179
dne 34180
intro 34181
gen 34182
gen 34183
mp 1028 33437 34184
intro 34185
= 7 22635
imp 34187 89
all 34188
imp 34189 89
+ 22640 5
= 298 34191
imp 34192 89
all 34193
imp 34194 89
imp 34195 89
imp 34190 34196
imp 34197 89
imp 34198 89
all 34199
imp 947 89
all 34201
imp 34202 89
= 253 265
imp 34204 89
all 34205
imp 34206 89
imp 34207 89
imp 263 34208
imp 34209 89
imp 34210 89
all 34211
imp 34212 89
all 34213
spec 559 375 4718
spec 34214 234 34215
spec 34203 5 34216
= 7 23616
imp 34218 89
all 34219
imp 34220 89
+ 23621 5
= 327 34222
imp 34223 89
all 34224
imp 34225 89
imp 34226 89
imp 34221 34227
imp 34228 89
= 7 2250
imp 34230 89
all 34231
imp 34232 89
+ 2255 5
= 337 34234
imp 34235 89
all 34236
imp 34237 89
imp 34238 89
imp 34233 34239
imp 34240 89
imp 34241 104
imp 2263 34242
= 7 2432
imp 34244 89
all 34245
imp 34246 89
+ 2437 5
= 298 34248
imp 34249 89
all 34250
imp 34251 89
imp 34252 89
imp 34247 34253
imp 34254 89
imp 34255 104
imp 2445 34256
all 34257
* 373 298
s 34259
= 169 34260
imp 34261 89
all 34262
imp 34263 89
* 1 34260
+ 34265 17
= 327 34266
imp 34267 89
all 34268
imp 34269 89
imp 34270 89
imp 34264 34271
imp 34272 89
= 7 34260
imp 34274 89
all 34275
imp 34276 89
+ 34265 5
= 327 34278
imp 34279 89
all 34280
imp 34281 89
imp 34282 89
imp 34277 34283
imp 34284 89
imp 34285 104
imp 34273 34286
all 34287
all 34288
= 253 685
imp 34290 89
all 34291
imp 34292 89
imp 34293 89
imp 683 34294
imp 34295 89
= 253 835
imp 34297 89
all 34298
imp 34299 89
imp 34300 89
imp 834 34301
imp 34302 89
imp 34303 104
imp 34296 34304
all 34305
all 34306
all 34307
spec 848 234 4718
spec 34308 127 34309
spec 34289 17 34310
spec 34258 1 34311
spec 34243 5 34312
imp 34229 34241
imp 1577 34314
imp 900 33761
all 34316
spec 34317 17 4718
spec 34315 1 34318
mp 1911 34319 4718
mp 34198 34320 4718
mp 32687 34313 34321
mp 24579 34322 4718
subst 34229 1 5 34323 4718
mp 22648 4718 34324
intro 34325
gen 34326
mp 34200 34217 34327
intro 34328
dne 34329
intro 34330
intro 34331
intro 34332
gen 34333
gen 34334
gen 34335
gen 34336
gen 34337
gen 34338
gen 34339
mp 972 34186 34340
intro 34341
imp 587 508
imp 469 34343
all 34344
+ 4721 1
= 34346 5
imp 34347 89
all 34348
imp 34349 89
imp 34350 89
imp 34345 34351
imp 34352 89
imp 34353 89
imp 469 34354
imp 34355 89
imp 34356 89
all 34357
+ 1771 1
= 34359 5
imp 34360 89
all 34361
imp 34362 89
imp 34363 89
imp 511 34364
imp 34365 89
imp 34366 89
imp 469 34367
imp 34368 89
imp 34369 89
all 34370
imp 34371 89
spec 521 113 4718
spec 34372 5 34373
imp 947 272
imp 1372 34375
all 34376
all 34377
imp 34378 89
imp 1425 34379
imp 34380 89
imp 34381 89
all 34382
imp 34383 89
imp 34384 89
all 34385
imp 34386 89
imp 915 868
imp 900 34388
all 34389
all 34390
imp 34391 89
all 34392
= 2098 5
imp 34394 89
all 34395
imp 34396 89
imp 26276 508
imp 469 34398
all 34399
= 1104 5
imp 34401 89
all 34402
imp 34403 89
imp 947 868
imp 1372 34405
all 34406
all 34407
imp 34408 89
all 34409
imp 34410 89
imp 34404 34411
imp 34400 34412
imp 469 34413
imp 33760 868
imp 734 34415
all 34416
all 34417
imp 34418 89
all 34419
imp 34420 89
imp 33219 34421
imp 511 34422
imp 469 34423
all 34424
= 1035 742
imp 34426 89
all 34427
imp 34428 89
imp 34429 89
imp 740 34430
imp 34431 89
imp 34432 868
imp 734 34433
all 34434
all 34435
imp 34436 89
all 34437
imp 34438 89
imp 22685 34439
imp 511 34440
imp 469 34441
all 34442
all 34443
spec 881 127 4718
spec 34444 112 34445
spec 34425 17 34446
spec 34414 1 34447
mp 469 34448 4718
mp 34345 34449 4718
= 2098 4721
imp 34451 89
all 34452
imp 34453 89
= 1104 1771
imp 34455 89
all 34456
imp 34457 89
imp 34363 34404
imp 34458 34459
= 2818 17
imp 34461 89
all 34462
imp 34463 89
imp 108 33219
imp 34464 34465
all 34466
spec 125 127 4718
spec 34467 9412 34468
spec 34460 1 34469
= 9412 9412
spec 34452 5 4718
refl 9412
law 34473
mp 34471 34472 34474
intro 34475
mp 34454 34470 34476
mp 34350 34477 4718
mp 34397 34450 34478
imp 33760 272
imp 369 34480
all 34481
all 34482
imp 34483 89
imp 23741 34484
imp 34485 89
imp 34486 89
all 34487
imp 34488 89
imp 34489 89
all 34490
imp 34491 89
= 336 33395
imp 34493 89
all 34494
imp 34495 89
* 1 33395
+ 34497 127
= 5 34498
imp 34499 89
all 34500
imp 34501 89
imp 34502 89
imp 34496 34503
imp 34504 89
= 127 24058
imp 34506 89
all 34507
imp 34508 89
imp 34509 89
imp 24056 34510
imp 34511 89
= 112 24058
imp 34513 89
all 34514
imp 34515 89
imp 34516 89
imp 24056 34517
imp 34518 89
imp 34512 34519
imp 1372 34520
all 34521
all 34522
imp 34523 89
imp 34505 34524
imp 34525 89
imp 34526 89
all 34527
imp 26276 639
imp 469 34529
all 34530
= 8 375
imp 34532 89
all 34533
imp 34534 89
imp 34535 720
imp 469 34536
all 34537
* 376 127
s 34539
= 169 34540
imp 34541 89
all 34542
imp 34543 89
* 1 34540
+ 34545 17
= 5 34546
imp 34547 89
all 34548
imp 34549 89
imp 34550 89
imp 34544 34551
imp 34552 89
= 234 742
imp 34554 89
all 34555
imp 34556 89
imp 34557 89
imp 740 34558
imp 34559 89
imp 34560 756
imp 369 34561
all 34562
all 34563
imp 34564 89
imp 34553 34565
imp 34566 89
imp 34567 89
all 34568
imp 34569 89
imp 504 34570
imp 34538 34571
imp 716 34572
imp 504 591
imp 469 34574
all 34575
= 5 24572
imp 34577 89
all 34578
imp 34579 89
imp 34580 89
imp 24570 34581
imp 34582 89
= 375 908
imp 34584 89
all 34585
imp 34586 89
imp 34587 89
imp 906 34588
imp 34589 89
= 112 908
imp 34591 89
all 34592
imp 34593 89
imp 34594 89
imp 906 34595
imp 34596 89
imp 34590 34597
imp 734 34598
all 34599
all 34600
imp 34601 89
imp 34583 34602
imp 34603 89
imp 34604 89
all 34605
imp 34606 89
imp 587 34607
imp 34576 34608
imp 583 34609
all 34610
spec 772 1 4718
spec 771 5 34612
spec 34611 112 34613
spec 34573 17 34614
mp 465 34615 4718
mp 34531 34616 4718
= 34359 17
imp 34618 89
all 34619
imp 34620 89
= 113 1771
imp 34622 89
all 34623
imp 34624 89
= 128 4826
imp 34626 89
all 34627
imp 34628 89
+ 4826 1
= 34630 5
imp 34631 89
all 34632
imp 34633 89
imp 34634 853
imp 34629 34635
= 2098 17
imp 34637 89
all 34638
imp 34639 89
imp 108 34397
imp 34640 34641
all 34642
spec 125 17 4718
spec 34643 4721 34644
spec 34636 5 34645
+ 17 234
= 34647 4721
spec 34623 234 4718
spec 14206 234 14207
mp 34648 34649 34650
intro 34651
mp 34625 34646 34652
mp 34621 34653 4718
mp 117 34617 34654
= 2446 340
imp 34656 89
all 34657
imp 34658 89
+ 345 375
= 17 34660
imp 34661 89
all 34662
imp 34663 89
imp 34664 89
imp 34659 34665
imp 34666 89
imp 33783 272
imp 331 34668
all 34669
all 34670
imp 34671 89
imp 34667 34672
imp 34673 89
imp 34674 89
all 34675
imp 34676 89
imp 34677 89
all 34678
imp 34679 89
spec 34678 1 4718
imp 947 34519
imp 1372 34682
all 34683
all 34684
imp 34685 89
imp 34505 34686
imp 34687 89
spec 34487 17 4718
mp 34505 4718 4718
= 234 22789
imp 34691 89
all 34692
imp 34693 89
imp 34694 89
imp 22788 34695
imp 34696 89
= 127 22789
imp 34698 89
all 34699
imp 34700 89
imp 34701 89
imp 22788 34702
imp 34703 89
imp 34697 34704
imp 26066 34705
= 234 908
imp 34707 89
all 34708
imp 34709 89
imp 34710 89
imp 906 34711
imp 34712 89
imp 34590 34713
imp 331 34714
all 34715
spec 34716 5 4718
spec 34706 1 34717
mp 1372 34718 4718
imp 13491 34697
imp 26066 34720
imp 33783 34590
imp 331 34722
all 34723
spec 34724 5 4718
spec 34721 1 34725
mp 1372 34726 4718
mp 947 34727 4718
mp 34512 34719 34728
intro 34729
intro 34730
gen 34731
gen 34732
mp 34685 34690 34733
intro 34734
mp 34688 34689 34735
intro 34736
mp 34489 34681 34737
intro 34738
intro 34739
mp 34523 4718 4718
intro 34741
intro 34742
mp 34525 4718 34743
intro 34744
dne 34745
mp 34523 34740 34746
intro 34747
intro 34690
intro 34749
mp 34525 4718 34750
intro 34751
dne 34752
mp 34505 34748 34753
intro 34754
mp 34526 34755 4718
mp 34680 4718 34756
intro 34757
gen 34758
mp 34528 34655 34759
intro 34760
dne 34761
mp 34492 4718 34762
intro 34763
gen 34764
mp 34393 34479 34765
intro 34766
dne 34767
intro 34768
mp 34350 4718 4718
intro 34770
intro 34771
mp 34352 4718 34772
intro 34773
dne 34774
mp 34350 34769 34775
intro 34776
mp 34345 4718 4718
intro 34778
intro 34779
mp 34352 4718 34780
intro 34781
dne 34782
mp 34345 34777 34783
intro 34784
mp 34353 4718 4718
intro 34786
intro 34787
mp 34355 4718 34788
intro 34789
dne 34790
mp 34353 34785 34791
intro 34792
mp 469 4718 4718
intro 34794
intro 34795
mp 34355 4718 34796
intro 34797
dne 34798
mp 469 34793 34799
intro 34800
mp 34356 34801 4718
mp 34387 4718 34802
intro 34803
gen 34804
mp 34358 34374 34805
intro 34806
dne 34807
gen 34808
gen 34809
gen 34810
gen 34811
mp 932 34342 34812
intro 34813
= 169 127
imp 34815 89
all 34816
imp 34817 89
imp 915 34519
imp 34818 34819
all 34820
all 34821
imp 34822 89
all 34823
imp 34824 89
imp 504 34825
all 34826
spec 34826 5 4718
spec 92 5 4718
mp 4364 34828 34829
intro 34830
= 169 335
imp 34832 89
all 34833
imp 34834 89
imp 34835 34819
all 34836
all 34837
imp 34838 89
all 34839
imp 34840 89
imp 646 34841
imp 34826 34842
all 34843
imp 440 869
all 34845
all 34846
imp 34847 89
all 34848
imp 34849 89
imp 11339 34850
ind 34826
= 0 265
imp 34853 89
all 34854
imp 34855 89
imp 34856 89
imp 263 34857
imp 34858 89
imp 24065 34859
imp 440 34860
all 34861
all 34862
spec 34848 0 4718
spec 181 5 4718
imp 97 22691
imp 11399 34866
spec 32727 0 32728
spec 34867 5 34868
mp 440 34869 4718
spec 97 5 4718
mp 11339 34870 34871
mp 4359 34865 34872
intro 34873
dne 34874
intro 34875
intro 34876
gen 34877
gen 34878
mp 34863 34864 34879
intro 34880
intro 34881
mp 34851 34852 34882
mp 504 4718 4718
= 169 296
imp 34885 89
all 34886
imp 34887 89
imp 947 756
imp 34888 34889
all 34890
all 34891
imp 34892 89
all 34893
imp 34894 89
imp 22796 89
all 34896
imp 915 89
all 34898
imp 34899 89
= 327 265
imp 34901 89
all 34902
imp 34903 89
imp 34904 89
imp 263 34905
imp 34906 89
imp 34907 89
all 34908
imp 34909 89
all 34910
spec 559 234 4718
spec 34911 127 34912
spec 34900 5 34913
imp 33760 34597
imp 991 34915
all 34916
all 34917
imp 34918 89
all 34919
imp 34920 89
= 5 24280
imp 34922 89
all 34923
imp 34924 89
imp 34925 89
imp 24278 34926
imp 34927 89
imp 34713 34597
imp 900 34929
all 34930
all 34931
imp 34932 89
imp 34928 34933
imp 34934 89
imp 34935 89
all 34936
= 456 234
imp 34938 89
all 34939
imp 34940 89
= 59 375
imp 34942 89
all 34943
imp 34944 89
imp 26276 34945
imp 469 34946
all 34947
= 5 4397
imp 34949 89
all 34950
imp 34951 89
imp 34952 89
imp 4395 34953
imp 34954 89
= 375 940
imp 34956 89
all 34957
imp 34958 89
imp 34959 89
imp 938 34960
imp 34961 89
= 112 940
imp 34963 89
all 34964
imp 34965 89
imp 34966 89
imp 938 34967
imp 34968 89
imp 34962 34969
imp 1372 34970
all 34971
all 34972
imp 34973 89
imp 34955 34974
imp 34975 89
imp 34976 89
all 34977
imp 34978 89
imp 26276 34979
imp 34948 34980
imp 34941 34981
= 456 375
imp 34983 89
all 34984
imp 34985 89
= 59 337
imp 34987 89
all 34988
imp 34989 89
imp 504 34990
imp 469 34991
all 34992
= 5 22641
imp 34994 89
all 34995
imp 34996 89
imp 34997 89
imp 22639 34998
imp 34999 89
= 337 33753
imp 35001 89
all 35002
imp 35003 89
imp 35004 89
imp 33751 35005
imp 35006 89
= 112 33753
imp 35008 89
all 35009
imp 35010 89
imp 35011 89
imp 33751 35012
imp 35013 89
imp 35007 35014
imp 734 35015
all 35016
all 35017
imp 35018 89
imp 35000 35019
imp 35020 89
imp 35021 89
all 35022
imp 35023 89
imp 34535 35024
imp 34993 35025
imp 34986 35026
all 35027
= 298 742
imp 35029 89
all 35030
imp 35031 89
imp 35032 89
imp 740 35033
imp 35034 89
imp 35035 756
imp 734 35036
all 35037
all 35038
imp 35039 89
imp 730 35040
imp 35041 89
imp 35042 89
all 35043
imp 35044 89
imp 504 35045
imp 723 35046
imp 716 35047
all 35048
all 35049
spec 772 5 4718
spec 35050 112 35051
spec 35028 17 35052
spec 34982 1 35053
mp 583 35054 4718
= 8 337
imp 35056 89
all 35057
imp 35058 89
imp 35059 34945
imp 469 35060
spec 35061 1 4718
mp 469 35062 4718
imp 34397 108
imp 24953 35064
spec 125 1 4718
spec 124 112 35066
spec 35065 234 35067
mp 587 35068 4718
mp 25778 35069 4718
mp 34535 35063 35070
intro 35071
intro 35072
gen 35073
mp 594 35055 35074
= 2818 127
imp 35076 89
all 35077
imp 35078 89
imp 22685 108
imp 33900 35080
spec 124 375 35066
spec 35081 112 35082
imp 24427 24556
= 8 327
imp 35085 89
all 35086
imp 35087 89
imp 947 35088
all 35089
= 8 253
imp 35091 89
all 35092
imp 35093 89
imp 34210 35094
all 35095
all 35096
spec 777 375 4718
spec 35097 234 35098
spec 35090 17 35099
spec 35084 1 35100
mp 22796 35101 4718
mp 35059 35083 35102
mp 35079 35103 4718
mp 587 35075 35104
imp 33783 34969
imp 28271 35106
all 35107
all 35108
imp 35109 89
all 35110
imp 35111 89
spec 35110 1 4718
= 5 234
imp 35114 89
= 375 34278
imp 35116 89
all 35117
imp 35118 89
imp 35119 89
imp 34277 35120
imp 35121 89
= 127 34278
imp 35123 89
all 35124
imp 35125 89
imp 35126 89
imp 34277 35127
imp 35128 89
imp 35122 35129
imp 17263 35130
= 234 33753
imp 35132 89
all 35133
imp 35134 89
imp 35135 89
imp 33751 35136
imp 35137 89
imp 35007 35138
imp 369 35139
all 35140
spec 35141 5 4718
spec 35131 1 35142
mp 900 35143 4718
* 373 253
s 35145
= 7 35146
imp 35147 89
all 35148
imp 35149 89
* 1 35146
+ 35151 5
= 1035 35152
imp 35153 89
all 35154
imp 35155 89
imp 35156 89
imp 35150 35157
imp 35158 89
imp 35159 35122
imp 17263 35160
imp 33807 35007
imp 369 35162
all 35163
spec 35164 5 4718
spec 35161 1 35165
mp 900 35166 4718
mp 33760 35167 4718
mp 34713 35144 35168
intro 35169
spec 33903 234 33904
spec 33910 234 33911
mp 991 35172 4718
mp 25609 35171 35173
mp 35115 35174 4718
mp 900 35170 35175
mp 34597 4718 35176
intro 35177
* 6 298
s 35179
= 169 35180
imp 35181 89
all 35182
imp 35183 89
* 1 35180
+ 35185 17
= 127 35186
imp 35187 89
all 35188
imp 35189 89
imp 35190 89
imp 35184 35191
imp 35192 89
subst 8303 5 234 4718 8394
= 127 13454
imp 35195 89
all 35196
imp 35197 89
imp 35198 89
imp 13453 35199
imp 35200 89
= 336 3677
imp 35202 89
all 35203
imp 35204 89
+ 3682 127
= 253 35206
imp 35207 89
all 35208
imp 35209 89
imp 35210 89
imp 35205 35211
imp 35212 89
= 297 22949
imp 35214 89
all 35215
imp 35216 89
+ 22954 234
= 1035 35218
imp 35219 89
all 35220
imp 35221 89
imp 35222 89
imp 35217 35223
imp 35224 89
imp 22962 13404
imp 35225 35226
= 169 22997
imp 35228 89
all 35229
imp 35230 89
+ 23002 17
= 1156 35232
imp 35233 89
all 35234
imp 35235 89
imp 35236 89
imp 35231 35237
imp 35238 89
imp 23010 104
imp 35239 35240
all 35241
spec 16726 234 16747
spec 35242 112 35243
spec 35227 1 35244
mp 35213 35245 4718
mp 3690 35246 4718
subst 35201 112 1 35247 4718
intro 35248
* 6 253
s 35250
= 169 35251
imp 35252 89
all 35253
imp 35254 89
* 1 35251
+ 35256 17
= 1035 35257
imp 35258 89
all 35259
imp 35260 89
imp 35261 89
imp 35255 35262
imp 35263 89
subst 19394 234 5 35194 19396
subst 35264 5 234 35265 4718
mp 3690 35249 35266
subst 35193 234 5 35194 35267
mp 34597 4718 35268
intro 35269
mp 35115 35178 35270
intro 35271
dne 35272
intro 35273
intro 35274
gen 35275
gen 35276
mp 34918 35113 35277
intro 35278
intro 35279
mp 34932 4718 4718
intro 35281
intro 35282
mp 34934 4718 35283
intro 35284
dne 35285
mp 34932 35280 35286
intro 35287
mp 34928 4718 4718
intro 35289
intro 35290
mp 34934 4718 35291
intro 35292
dne 35293
mp 34928 35288 35294
intro 35295
mp 34935 35296 4718
mp 35112 4718 35297
intro 35298
gen 35299
mp 34937 35105 35300
intro 35301
dne 35302
mp 34921 4718 35303
intro 35304
gen 35305
mp 34897 34914 35306
intro 35307
dne 35308
mp 34895 4718 35309
intro 35310
gen 35311
mp 34824 34884 35312
intro 35313
dne 35314
intro 35315
= 25 168
imp 35317 89
all 35318
imp 35319 89
imp 186 108
imp 35320 35321
spec 124 193 35066
spec 35322 17 35323
spec 102 1 4718
mp 102 35324 35325
mp 646 35326 4718
mp 504 35316 35327
intro 35328
intro 35329
gen 35330
mp 34844 34883 35331
mp 34827 34831 35332
intro 35333
intro 35334
intro 35335
gen 35336
gen 35337
gen 35338
gen 35339
mp 882 34814 35340
intro 35341
+ 693 5
= 35343 234
imp 35344 89
all 35345
imp 35346 89
imp 35347 89
imp 834 35348
imp 35349 89
+ 693 17
= 35351 234
imp 35352 89
all 35353
imp 35354 89
imp 35355 89
imp 683 35356
imp 35357 89
* 24274 1
+ 35359 112
= 35360 375
imp 35361 89
all 35362
imp 35363 89
imp 35364 89
imp 24379 35365
imp 35366 89
+ 35359 5
= 35368 375
imp 35369 89
all 35370
imp 35371 89
imp 35372 89
imp 24431 35373
imp 35374 89
imp 35375 2799
imp 35367 35376
* 4391 1
+ 35378 17
= 35379 337
imp 35380 89
all 35381
imp 35382 89
imp 35383 89
imp 4395 35384
imp 35385 89
= 7 4391
imp 35387 89
all 35388
imp 35389 89
+ 35378 5
= 35391 337
imp 35392 89
all 35393
imp 35394 89
imp 35395 89
imp 35390 35396
imp 35397 89
imp 35398 104
imp 35386 35399
all 35400
= 805 298
imp 35402 89
all 35403
imp 35404 89
imp 35405 89
imp 804 35406
imp 35407 89
= 528 298
imp 35409 89
all 35410
imp 35411 89
imp 35412 89
imp 526 35413
imp 35414 89
imp 35415 104
imp 35408 35416
all 35417
all 35418
spec 824 127 4718
spec 35419 258 35420
spec 35401 5 35421
spec 35377 1 35422
imp 24439 35375
* 736 1
+ 35425 5
= 35426 337
imp 35427 89
all 35428
imp 35429 89
imp 35430 89
imp 740 35431
imp 35432 89
imp 749 35433
all 35434
= 298 265
imp 35436 89
all 35437
imp 35438 89
imp 35439 89
imp 263 35440
imp 35441 89
= 542 298
imp 35443 89
all 35444
imp 35445 89
imp 35446 89
imp 263 35447
imp 35448 89
imp 35442 35449
all 35450
all 35451
spec 829 127 4718
spec 35452 112 35453
spec 35435 17 35454
spec 35424 5 35455
mp 692 35456 4718
mp 35358 35423 35457
spec 35424 1 35455
mp 842 35459 4718
mp 35350 35458 35460
intro 35461
intro 35462
gen 35463
gen 35464
gen 35465
gen 35466
gen 35467
mp 849 35342 35468
intro 35469
mp 263 4718 4718
intro 35471
intro 35472
mp 271 4718 35473
intro 35474
dne 35475
mp 263 4718 35476
mp 269 4718 4718
intro 35478
intro 35479
mp 271 4718 35480
intro 35481
dne 35482
spec 35353 1 4718
* 651 5
+ 35485 17
= 35486 1
subst 16254 127 265 4718 16256
= 35486 42
= 693 684
spec 66 259 4718
spec 35490 1 35491
refl 542
law 35493
subst 35489 541 264 35492 35494
subst 35487 265 127 35488 35495
mp 543 35484 35496
intro 35497
mp 35355 4718 35498
intro 35499
gen 35500
mp 268 35483 35501
intro 35502
dne 35503
mp 546 35477 35504
intro 35505
intro 35506
gen 35507
gen 35508
gen 35509
gen 35510
mp 830 35470 35511
intro 35512
imp 791 89
all 35514
+ 786 17
= 787 35516
= 14979 14205
imp 35518 16251
spec 32237 17 32238
spec 35519 786 35520
+ 29541 127
= 35522 1
+ 28437 112
+ 29541 112
= 35524 35525
imp 504 2799
imp 121 35527
spec 214 5 4718
spec 35528 1 35529
= 374 296
imp 35531 89
all 35532
imp 35533 89
+ 1376 112
= 35535 375
+ 28437 127
= 35537 375
imp 35538 204
imp 35536 35539
imp 25843 35540
+ 377 127
= 35542 337
+ 29919 234
= 35544 337
imp 35545 204
imp 35543 35546
imp 25967 35547
all 35548
= 2446 299
imp 35550 89
all 35551
imp 35552 89
+ 339 234
= 35554 298
+ 29768 17
= 35556 298
imp 35557 204
imp 35555 35558
imp 35553 35559
all 35560
all 35561
+ 300 112
= 35563 327
* 299 1
+ 35565 17
= 35566 327
imp 35567 204
imp 35564 35568
imp 26756 35569
all 35570
all 35571
all 35572
= 787 253
= 790 253
imp 35575 204
imp 35574 35576
imp 785 35577
all 35578
all 35579
all 35580
all 35581
spec 799 234 4718
spec 35582 127 35583
spec 35573 17 35584
spec 35562 112 35585
spec 35549 1 35586
spec 35541 5 35587
mp 35534 35588 4718
mp 791 35589 4718
mp 788 35590 4718
mp 108 35530 35591
= 35522 375
= 35524 375
imp 35594 504
imp 35593 35595
imp 26425 35596
+ 377 234
= 35598 337
+ 29919 127
= 35600 337
imp 35601 204
imp 35599 35602
imp 26554 35603
all 35604
+ 339 375
= 35606 298
imp 35607 35558
imp 26653 35608
all 35609
all 35610
spec 35573 112 35584
spec 35611 17 35612
spec 35605 5 35613
spec 35597 1 35614
mp 785 35615 4718
mp 788 35616 4718
mp 791 35617 4718
mp 204 35592 35618
subst 8303 5 1 35619 8394
subst 4597 1 5 35620 8527
refl 35516
law 35622
subst 35526 5 1 35621 35623
= 1 35535
refl 790
law 35626
subst 35625 790 234 4718 35627
subst 12509 790 35516 35624 35628
subst 35523 234 35516 35629 4718
mp 35517 35521 35630
mp 13403 4718 35631
intro 35632
gen 35633
mp 35515 4718 35634
intro 35635
dne 35636
mp 37 4718 35637
intro 35638
gen 35639
mp 808 4718 35640
intro 35641
dne 35642
intro 35643
mp 816 4718 4718
intro 35645
intro 35646
mp 818 4718 35647
intro 35648
dne 35649
mp 816 35644 35650
intro 35651
mp 526 4718 4718
intro 35653
intro 35654
mp 818 4718 35655
intro 35656
dne 35657
mp 526 35652 35658
intro 35659
mp 819 35660 4718
intro 35661
mp 809 4718 4718
intro 35663
intro 35664
mp 811 4718 35665
intro 35666
dne 35667
mp 809 35662 35668
intro 35669
mp 804 4718 4718
intro 35671
intro 35672
mp 811 4718 35673
intro 35674
dne 35675
mp 804 35670 35676
intro 35677
mp 812 35678 4718
intro 35679
intro 35680
gen 35681
gen 35682
gen 35683
gen 35684
mp 825 35513 35685
intro 35686
s 35522
+ 35688 1
= 35689 35522
imp 35690 89
all 35691
imp 35692 89
spec 181 787 4718
+ 35535 1
= 35695 35522
imp 35696 89
all 35697
imp 35698 89
= 35689 35535
imp 35700 89
all 35701
imp 35702 89
+ 22417 234
s 35704
+ 35705 1
+ 29540 127
= 35706 35707
imp 35708 89
all 35709
imp 35710 89
+ 35707 1
= 35712 5
imp 35713 89
all 35714
imp 35715 89
= 35706 5
imp 35717 89
all 35718
imp 35719 89
imp 35716 35720
imp 35711 35721
* 338 127
+ 35723 375
s 35724
+ 35725 1
= 35726 17
imp 35727 89
all 35728
imp 35729 89
= 35726 5
imp 35731 89
all 35732
imp 35733 89
imp 108 35734
imp 35730 35735
all 35736
s 787
spec 125 35738 4718
spec 35737 790 35739
spec 35722 787 35740
+ 29541 296
+ 35742 1
= 35743 35535
imp 35744 89
all 35745
imp 35746 89
= 35689 35742
imp 35748 89
all 35749
imp 35750 89
+ 22417 376
= 35706 35752
imp 35753 89
all 35754
imp 35755 89
+ 35752 1
= 35757 5
imp 35758 89
all 35759
imp 35760 89
imp 35761 35720
imp 35756 35762
+ 786 335
spec 35737 35764 35739
spec 35763 790 35765
+ 29541 335
+ 35767 1
= 35768 35742
imp 35769 89
all 35770
imp 35771 89
= 35689 35767
imp 35773 89
all 35774
imp 35775 89
+ 22417 296
= 35706 35777
imp 35778 89
all 35779
imp 35780 89
+ 35777 1
= 35782 5
imp 35783 89
all 35784
imp 35785 89
imp 35786 35720
imp 35781 35787
+ 786 373
spec 35737 35789 35739
spec 35788 35764 35790
= 35738 35789
= 35688 1
imp 35793 35720
spec 110 35738 4718
spec 35794 35789 35795
= 1 35767
addS 786 112
law 35798
refl 35789
law 35800
subst 35797 35789 35738 35799 35801
mp 35792 35796 35802
mp 35776 35791 35803
+ 29541 1
= 35805 29541
imp 35806 89
all 35807
imp 35808 89
+ 22417 1
= 35810 22417
imp 35811 89
all 35812
imp 35813 89
+ 22417 5
= 35782 35815
imp 35816 89
all 35817
imp 35818 89
imp 22279 35819
imp 35814 35820
+ 35723 1
= 35822 35723
imp 35823 89
all 35824
imp 35825 89
+ 35723 17
+ 35827 1
+ 35723 5
= 35828 35829
imp 35830 89
all 35831
imp 35832 89
imp 108 35833
imp 35826 35834
all 35835
+ 34037 1
= 35837 112
imp 35838 89
all 35839
imp 35840 89
+ 34037 17
+ 35842 1
= 35843 135
imp 35844 89
all 35845
imp 35846 89
imp 108 35847
imp 35841 35848
all 35849
all 35850
spec 144 786 4718
spec 35851 786 35852
spec 35836 373 35853
spec 35821 335 35854
spec 92 786 4718
mp 35809 35855 35856
mp 785 35857 4718
mp 35772 35804 35858
mp 35751 35766 35859
+ 1376 1
= 35861 35535
imp 35862 89
all 35863
imp 35864 89
= 35743 1376
imp 35866 89
all 35867
imp 35868 89
= 35757 29540
imp 35870 89
all 35871
imp 35872 89
+ 29540 1
= 35874 5
imp 35875 89
all 35876
imp 35877 89
imp 35878 35761
imp 35873 35879
+ 35723 338
+ 35881 1
= 35882 17
imp 35883 89
all 35884
imp 35885 89
= 35882 5
imp 35887 89
all 35888
imp 35889 89
imp 108 35890
imp 35886 35891
all 35892
spec 125 35764 4718
spec 35893 789 35894
spec 35880 790 35895
* 296 168
+ 35897 1
= 35898 1376
imp 35899 89
all 35900
imp 35901 89
= 35743 35897
imp 35903 89
all 35904
imp 35905 89
* 376 373
= 35757 35907
imp 35908 89
all 35909
imp 35910 89
+ 35907 1
= 35912 5
imp 35913 89
all 35914
imp 35915 89
imp 35916 35761
imp 35911 35917
* 335 6
spec 35893 35919 35894
spec 35918 789 35920
= 35764 35919
= 35742 1
imp 35923 35761
spec 110 35764 4718
spec 35924 35919 35925
= 1 35897
mulS 335 5
law 35928
refl 35919
law 35930
subst 35927 35919 35764 35929 35931
mp 35922 35926 35932
mp 35906 35921 35933
= 35912 377
imp 35935 89
all 35936
imp 35937 89
imp 22691 35938
imp 15330 35939
+ 28440 1
= 35941 339
imp 35942 89
all 35943
imp 35944 89
imp 108 35945
imp 15334 35946
all 35947
+ 24717 1
= 35949 148
imp 35950 89
all 35951
imp 35952 89
imp 108 35953
imp 26030 35954
all 35955
all 35956
spec 157 335 4718
spec 35957 335 35958
spec 35948 6 35959
spec 35940 1 35960
mp 32838 35961 32870
mp 186 35962 4718
mp 35902 35934 35963
mp 35869 35896 35964
= 790 790
spec 35863 17 4718
mp 35966 35967 35627
intro 35968
mp 35865 35965 35969
mp 35747 35860 35970
mp 35703 35741 35971
= 790 787
= 35535 1
imp 35974 35716
spec 110 790 4718
spec 35975 787 35976
= 1 35522
refl 787
law 35979
subst 35978 787 234 4718 35980
subst 35974 234 787 35981 4718
mp 35973 35977 35982
mp 35699 35972 35983
mp 35693 35694 35984
intro 35985
mp 186 35986 32984
intro 35987
dne 35988
intro 35989
intro 35990
intro 35991
gen 35992
gen 35993
gen 35994
gen 35995
gen 35996
gen 35997
mp 800 35687 35998
intro 35999
imp 4597 89
spec 209 5 24557
imp 512 504
spec 206 5 4718
spec 36003 1 36004
mp 200 36005 4718
mp 204 36002 36006
imp 2799 121
spec 110 5 4718
spec 36008 1 36009
subst 4597 1 5 4718 8527
mp 104 36010 36011
mp 108 4718 36012
intro 36013
mp 36001 36007 36014
intro 36015
gen 36016
gen 36017
mp 781 36000 36018
intro 36019
+ 5 264
= 36021 127
spec 24951 264 4718
* 5 651
+ 17 36024
= 36025 1
spec 21404 264 21405
subst 36026 265 127 35488 36027
mp 36022 36023 36028
intro 36029
mp 24953 4718 36030
intro 36031
gen 36032
mp 268 35483 36033
intro 36034
dne 36035
intro 36036
gen 36037
gen 36038
gen 36039
gen 36040
mp 778 36020 36041
intro 36042
* 6 234
s 36044
* 36045 1
* 24274 17
s 36047
= 36046 36048
imp 36049 89
all 36050
imp 36051 89
imp 13307 36052
all 36053
imp 36054 89
all 36055
imp 204 591
imp 469 36057
all 36058
* 6 375
s 36060
* 36061 1
* 22582 17
s 36063
= 36062 36064
imp 36065 89
all 36066
imp 36067 89
imp 646 36068
all 36069
imp 36070 89
all 36071
imp 36072 89
imp 36059 36073
imp 583 36074
spec 665 17 4718
spec 36075 5 36076
mp 716 36077 4718
mp 723 36078 4718
= 5 24380
imp 36080 89
all 36081
imp 36082 89
imp 36083 89
imp 24379 36084
imp 36085 89
imp 915 34597
imp 900 36087
all 36088
all 36089
imp 36090 89
imp 36086 36091
imp 36092 89
imp 36093 89
all 36094
imp 36095 89
s 35485
* 650 234
+ 36098 17
* 36097 36099
+ 234 36100
= 36101 685
imp 36102 89
all 36103
imp 36104 89
imp 36105 89
imp 683 36106
imp 36107 89
* 4391 112
s 36109
* 4390 337
+ 36111 127
* 36110 36112
+ 337 36113
= 36114 742
imp 36115 89
all 36116
imp 36117 89
imp 36118 89
imp 740 36119
imp 36120 89
imp 749 36121
imp 734 36122
all 36123
all 36124
imp 36125 89
imp 36108 36126
imp 36127 89
s 541
* 258 127
+ 36130 5
* 36129 36131
+ 127 36132
spec 36094 36133 4718
= 25 650
imp 36135 89
all 36136
imp 36137 89
imp 121 33909
spec 175 5 4718
spec 36139 258 36140
= 128 650
imp 36142 89
all 36143
imp 36144 89
imp 34397 121
imp 11012 36146
= 128 17
imp 36148 89
all 36149
imp 36150 89
imp 108 853
imp 36151 36152
all 36153
spec 125 5 4718
spec 36154 112 36155
spec 36147 258 36156
mp 25263 36157 4718
+ 24224 1
= 36159 650
imp 36160 89
all 36161
imp 36162 89
= 128 24224
imp 36164 89
all 36165
imp 36166 89
* 51 234
= 2098 36168
imp 36169 89
all 36170
imp 36171 89
+ 36168 1
= 36173 5
imp 36174 89
all 36175
imp 36176 89
imp 36177 34397
imp 36172 36178
= 1104 17
imp 36180 89
all 36181
imp 36182 89
imp 108 34404
imp 36183 36184
all 36185
spec 125 112 4718
spec 36186 22566 36187
spec 36179 258 36188
= 112 22566
imp 13404 34397
spec 110 112 4718
spec 36191 22566 36192
= 1 24224
spec 56 112 4718
refl 22566
law 36196
subst 36194 22566 112 36195 36197
mp 36190 36193 36198
mp 36167 36189 36199
= 36173 786
imp 36201 89
all 36202
imp 36203 89
imp 34397 36204
imp 28302 36205
= 456 296
imp 36207 89
all 36208
imp 36209 89
+ 23349 1
= 36211 1376
imp 36212 89
all 36213
imp 36214 89
imp 108 36215
imp 36210 36216
all 36217
= 36211 148
imp 36219 89
all 36220
imp 36221 89
imp 108 36222
imp 716 36223
all 36224
all 36225
spec 157 51 4718
spec 36226 168 36227
spec 36218 112 36228
spec 36206 112 36229
mp 11439 36230 28311
spec 92 112 4718
mp 13707 36231 36232
mp 36163 36200 36233
mp 36145 36158 36234
mp 36138 36141 36235
mp 683 4718 36236
* 1 36131
+ 36238 127
* 36239 259
+ 36240 5
= 36133 36241
spec 36103 36239 4718
s 693
* 36244 36099
+ 234 36245
* 1 36099
+ 36247 234
* 36248 651
+ 36249 17
= 36246 36250
s 35359
* 24273 375
+ 36253 5
* 36252 36254
+ 375 36255
* 1 36254
+ 36257 375
* 36258 24274
+ 36259 5
= 36256 36260
all 36261
s 35378
* 4390 17
+ 36264 5
* 36263 36265
+ 17 36266
* 1 36265
+ 36268 17
* 36269 4391
+ 36270 5
= 36267 36271
all 36272
all 36273
spec 678 258 4718
spec 36274 127 36275
spec 36262 5 36276
spec 36251 1 36277
mp 36242 36243 36278
intro 36279
mp 36105 36237 36280
intro 36281
mp 36108 4718 36282
= 35425 36113
imp 36284 89
all 36285
imp 36286 89
* 22635 1
= 36288 5
imp 36289 89
all 36290
imp 36291 89
= 24623 22641
imp 36293 89
all 36294
imp 36295 89
imp 36296 89
imp 22639 36297
imp 36298 89
imp 36292 36299
imp 22648 36300
+ 36253 112
* 36048 36302
* 23616 1
= 36304 5
imp 36305 89
all 36306
imp 36307 89
+ 327 5
= 36309 23622
imp 36310 89
all 36311
imp 36312 89
imp 36313 89
imp 23620 36314
imp 36315 89
imp 36308 36316
imp 23629 36317
all 36318
* 13466 1
= 36320 5
imp 36321 89
all 36322
imp 36323 89
+ 253 5
= 36325 13472
imp 36326 89
all 36327
imp 36328 89
imp 36329 89
imp 13470 36330
imp 36331 89
imp 36324 36332
imp 13479 36333
all 36334
all 36335
+ 1035 5
= 36337 685
imp 36338 89
all 36339
imp 36340 89
imp 36341 89
imp 683 36342
imp 36343 89
imp 697 36344
imp 13502 36345
all 36346
all 36347
all 36348
spec 711 375 4718
spec 36349 234 36350
spec 36336 5 36351
spec 36319 1 36352
spec 36301 36303 36353
mp 749 36354 4718
= 35425 36110
imp 36356 89
all 36357
imp 36358 89
* 13407 127
s 36360
= 36288 36361
imp 36362 89
all 36363
imp 36364 89
* 36361 5
= 36288 36366
imp 36367 89
all 36368
imp 36369 89
imp 36365 36370
= 36304 17
imp 36372 89
all 36373
imp 36374 89
= 36304 69
imp 36376 89
all 36377
imp 36378 89
imp 36375 36379
all 36380
spec 489 36045 4718
spec 36381 36048 36382
spec 36371 36302 36383
* 6 337
s 36385
* 36386 1
= 36387 36361
imp 36388 89
all 36389
imp 36390 89
imp 2310 36391
spec 36392 5 4718
mp 734 36393 4718
mp 36359 36384 36394
mp 36287 36355 36395
intro 36396
intro 36397
gen 36398
gen 36399
mp 36125 36283 36400
intro 36401
mp 36128 36134 36402
intro 36403
mp 36096 4718 36404
intro 36405
gen 36406
mp 36056 36079 36407
intro 36408
dne 36409
intro 36410
intro 36411
intro 36412
gen 36413
gen 36414
gen 36415
gen 36416
mp 773 36043 36417
intro 36418
mp 683 4718 4718
intro 36420
intro 36421
mp 691 4718 36422
intro 36423
dne 36424
mp 683 4718 36425
mp 689 4718 4718
intro 36427
intro 36428
mp 691 4718 36429
intro 36430
dne 36431
+ 375 17
= 36433 24380
imp 36434 89
all 36435
imp 36436 89
= 35359 17
imp 36438 89
all 36439
+ 4396 127
= 1467 36441
imp 36442 89
all 36443
imp 36444 89
* 8 24274
+ 36446 112
= 36433 36447
spec 36443 8 4718
* 18 4391
+ 36450 127
= 14205 36451
* 5 24274
+ 36453 112
subst 18924 375 36454 4718 18926
* 17 4391
+ 36456 127
+ 36457 1
= 36458 36451
* 4391 5
= 1 36460
refl 35359
law 36462
subst 36461 35359 17 4718 36463
subst 16376 17 35359 36464 16519
+ 36457 36460
= 36466 1
* 1 30185
+ 27544 112
+ 30186 36469
+ 5 36470
+ 19392 36471
+ 36468 36472
+ 1 36473
= 1 36451
= 36451 1
+ 30186 27544
+ 5 36477
+ 19392 36478
+ 36468 36479
+ 1 36480
+ 36481 112
+ 30205 9113
+ 17 36483
+ 28154 36484
+ 31391 36485
+ 5 36486
+ 36487 127
= 36488 1
+ 36480 112
+ 1 36490
+ 36486 127
+ 5 36492
= 36493 8
= 36492 1
+ 36479 112
+ 36468 36496
+ 36485 127
+ 31391 36498
+ 31391 1
= 36499 36500
= 36498 1
+ 36478 112
+ 19392 36503
+ 36484 127
+ 28154 36505
+ 28154 1
= 36506 36507
= 36505 1
+ 36477 112
+ 5 36510
+ 36483 127
+ 17 36512
= 36513 25
+ 36483 1
+ 9113 1
+ 30205 36516
= 36515 36517
+ 30340 5
+ 36519 1
+ 30340 8
= 36520 36521
all 36522
spec 23 30186 4718
spec 36523 27544 36524
spec 36518 112 36525
refl 36511
law 36527
subst 36514 36510 36470 36526 36528
+ 36484 1
+ 17 36515
= 36530 36531
+ 112 8
= 159 36533
all 36534
spec 23 5 4718
spec 36535 36477 36536
spec 36532 112 36537
subst 36509 36511 36471 36529 36538
refl 36504
law 36540
subst 36508 36503 36471 36539 36541
+ 36485 1
+ 28154 36530
= 36543 36544
+ 28156 5
+ 36546 1
+ 28156 8
= 36547 36548
all 36549
spec 23 19392 4718
spec 36550 36478 36551
spec 36545 112 36552
subst 36502 36504 36472 36542 36553
refl 36497
law 36555
subst 36501 36496 36472 36554 36556
+ 36486 1
+ 31391 36543
= 36558 36559
+ 31397 5
+ 36561 1
+ 31397 8
= 36562 36563
all 36564
spec 23 36468 4718
spec 36565 36479 36566
spec 36560 112 36567
subst 36495 36497 36473 36557 36568
refl 36491
law 36570
subst 36494 36490 36473 36569 36571
+ 36487 1
+ 5 36558
= 36573 36574
spec 23 1 4718
spec 22 36480 36576
spec 36575 112 36577
subst 36489 36491 36474 36572 36578
= 36451 14979
= 36450 1
+ 30185 234
+ 51 36582
* 13 36583
+ 9115 375
+ 51 36585
* 21372 36586
= 36587 1
+ 36468 19392
+ 1 36589
+ 36590 36478
+ 31391 28154
+ 5 36592
+ 36593 36484
= 36594 1
+ 36589 36478
+ 1 36596
+ 36592 36484
+ 5 36598
= 36599 8
+ 36592 1
+ 31391 36507
= 36601 36602
spec 36565 19392 36566
spec 36603 36478 36604
refl 36597
law 36606
subst 36600 36596 36480 36605 36607
+ 36593 1
+ 5 36601
= 36609 36610
spec 22 36589 36576
spec 36611 36478 36612
subst 36595 36597 36481 36608 36613
* 1 36583
* 5 36583
+ 36615 36616
* 5 36586
* 17 36586
+ 36618 36619
= 36620 1
+ 36590 36616
+ 36593 36619
= 36623 36609
= 36619 1
* 5 36582
+ 27405 36626
* 17 51
* 17 36585
+ 36628 36629
= 36630 1
+ 5 36626
+ 17 36629
= 36633 25
+ 9115 1
* 17 36635
+ 30205 70
= 36636 36637
spec 31339 30185 31340
spec 36638 234 36639
refl 36632
law 36641
subst 36634 36626 36477 36640 36642
+ 1 36629
= 36630 36644
spec 53 5 4718
refl 36627
law 36647
subst 36645 27405 5 36646 36648
subst 36631 36632 36478 36643 36649
* 17 456
+ 36628 70
= 36651 36652
spec 31339 51 31340
spec 36653 36582 36654
subst 36625 36627 36478 36650 36655
refl 36622
law 36657
subst 36624 36616 36478 36656 36658
+ 1 36619
= 36620 36660
= 36618 1
* 1 36582
+ 52 36663
* 5 36585
+ 27405 36665
= 36666 1
+ 1 36663
+ 5 36665
= 36669 8
* 5 36635
+ 31391 59
= 36671 36672
spec 74 1 4718
spec 73 30185 36674
spec 36673 234 36675
refl 36668
law 36677
subst 36670 36663 36589 36676 36678
+ 1 36665
= 36666 36680
refl 36664
law 36682
subst 36681 52 1 27408 36683
subst 36667 36668 36590 36679 36684
* 5 456
+ 27405 59
= 36686 36687
spec 73 51 36674
spec 36688 36582 36689
subst 36662 36664 36590 36685 36690
refl 36617
law 36692
subst 36661 36615 36590 36691 36693
subst 36621 36622 36591 36659 36694
* 21372 1
+ 59 70
= 36696 36697
spec 80 1 4718
spec 79 5 36699
spec 36698 36583 36700
subst 36588 36617 36591 36695 36701
subst 36588 36591 36481 36614 36702
* 13 24274
* 21372 4391
= 36705 36696
= 4391 1
+ 36582 51
+ 36585 51
= 36709 1
+ 30185 29353
+ 9115 456
+ 51 36635
= 36712 36713
+ 9127 8
+ 5 9141
= 36715 36716
all 36717
spec 34 30185 4718
spec 36718 51 36719
spec 36714 234 36720
+ 30185 29382
+ 9115 29256
= 36723 36635
refl 36722
law 36725
subst 36724 29382 29353 29385 36726
+ 36585 1
+ 9115 1104
= 36728 36729
+ 9127 5
+ 36731 1
= 36732 36715
all 36733
spec 23 30185 4718
spec 36734 234 36735
spec 36730 51 36736
subst 36710 36722 36711 36727 36737
subst 36710 36711 36583 36721 36738
s 36582
= 1 36709
+ 36582 0
s 36742
+ 36585 0
s 36744
= 36745 193
add0 36582
law 36747
refl 36743
law 36749
subst 36746 36742 36582 36748 36750
addS 36582 0
law 36752
subst 36710 36743 36740 36751 36753
refl 36708
law 36755
subst 36741 36708 36740 36754 36756
= 4391 193
= 4390 1
* 11363 234
* 29353 375
= 36761 1
+ 234 30185
spec 29383 30185 29384
+ 36168 30185
* 51 375
+ 36766 9115
+ 1 9115
= 36767 36768
spec 56 234 4718
refl 36765
law 36771
subst 36769 36168 234 36770 36772
= 31346 31348
spec 29624 127 29625
spec 36774 234 36775
subst 36762 36765 36763 36773 36776
subst 36762 36763 36582 36764 36777
= 4390 27537
= 296 1
spec 31798 51 31799
= 1 29382
= 29382 1
= 29389 193
add0 127
law 36785
refl 15050
law 36787
subst 36784 15049 127 36786 36788
addS 127 0
law 36790
subst 36783 15050 335 36789 36791
refl 14976
law 36793
subst 36782 14976 335 36792 36794
subst 36780 14976 11363 36781 36795
refl 24273
law 36797
subst 36779 335 11363 36796 36798
subst 36759 36760 36582 36778 36799
refl 24274
law 36801
subst 36758 24273 36582 36800 36802
subst 36707 36740 36708 36757 36803
subst 36707 36708 36583 36739 36804
refl 36704
law 36806
subst 36706 24274 36583 36805 36807
= 36450 4396
refl 36446
law 36810
subst 36809 8 13 21406 36811
subst 36581 36704 36584 36808 36812
subst 36581 36584 36481 36703 36813
refl 36447
law 36815
subst 36580 36446 36481 36814 36816
subst 36476 36482 36474 36579 36817
subst 36475 36447 36474 36818 36816
+ 36471 36590
+ 9113 127
+ 30205 36821
+ 17 36822
+ 36823 36593
= 36824 1
+ 19392 36470
+ 36468 36826
+ 1 36827
+ 5 36828
+ 28154 36822
+ 31391 36830
+ 5 36831
+ 17 36832
= 36833 1
+ 5 36827
+ 1 36835
+ 17 36831
+ 5 36837
= 36838 8
= 36837 1
+ 5 36826
+ 36468 36841
+ 17 36830
+ 31391 36843
= 36844 36500
+ 17 36507
+ 28154 25
= 36846 36847
+ 5 113
= 36533 36849
all 36850
spec 34 5 4718
spec 36851 19392 36852
spec 36848 36470 36853
refl 36842
law 36855
subst 36845 36841 36472 36854 36856
+ 17 36500
+ 31391 25
= 36858 36859
spec 36851 36468 36852
spec 36860 36826 36861
subst 36840 36842 36473 36857 36862
refl 36836
law 36864
subst 36839 36835 36473 36863 36865
spec 36851 1 36852
spec 32 36827 36867
subst 36834 36836 36474 36866 36868
+ 36470 36590
+ 5 36870
+ 36822 36593
+ 17 36872
= 36873 25
= 36872 1
+ 19392 36469
+ 36468 36876
+ 1 36877
+ 30186 36878
+ 28154 36821
+ 31391 36880
+ 5 36881
+ 30205 36882
= 36883 1
+ 30186 36877
+ 1 36885
+ 30205 36881
+ 5 36887
= 36888 8
= 36887 1
+ 30186 36876
+ 36468 36891
+ 30205 36880
+ 31391 36893
= 36894 36500
+ 30205 36507
+ 30205 1
+ 28154 36897
= 36896 36898
+ 30340 1
+ 5 36900
= 36521 36901
all 36902
spec 34 30186 4718
spec 36903 19392 36904
spec 36899 36469 36905
refl 36892
law 36907
subst 36895 36891 36826 36906 36908
+ 30205 36500
+ 31391 36897
= 36910 36911
spec 36903 36468 36904
spec 36912 36876 36913
subst 36890 36892 36827 36909 36914
refl 36886
law 36916
subst 36889 36885 36827 36915 36917
+ 30205 8
+ 5 36897
= 36919 36920
spec 36903 1 36904
spec 36921 36877 36922
subst 36884 36886 36828 36918 36923
+ 36469 36590
+ 30186 36925
+ 36821 36593
+ 30205 36927
= 36928 36897
= 36927 1
+ 19392 112
+ 36468 36931
+ 1 36932
+ 27544 36933
+ 28154 127
+ 31391 36935
+ 5 36936
+ 9113 36937
= 36938 1
+ 27544 36932
+ 1 36940
+ 9113 36936
+ 5 36942
= 36943 8
= 36942 1
+ 27544 36931
+ 36468 36946
+ 9113 36935
+ 31391 36948
= 36949 36500
+ 9113 36507
+ 28154 36516
= 36951 36952
+ 9125 8
+ 5 9138
= 36954 36955
all 36956
spec 34 27544 4718
spec 36957 19392 36958
spec 36953 112 36959
refl 36947
law 36961
subst 36950 36946 36876 36960 36962
+ 9113 36500
+ 31391 36516
= 36964 36965
spec 36957 36468 36958
spec 36966 36931 36967
subst 36945 36947 36877 36963 36968
refl 36941
law 36970
subst 36944 36940 36877 36969 36971
+ 9113 8
+ 5 36516
= 36973 36974
spec 36957 1 36958
spec 36975 36932 36976
subst 36939 36941 36878 36972 36977
+ 112 36590
+ 27544 36979
+ 127 36593
+ 9113 36981
= 36982 36516
= 36981 1
+ 112 36589
+ 1 36985
+ 127 36592
+ 5 36987
= 36988 8
= 36987 1
+ 112 19392
+ 36468 36991
+ 127 28154
+ 31391 36993
= 36994 36500
spec 14980 19392 14981
refl 36992
law 36997
subst 36995 36991 36931 36996 36998
+ 127 36500
+ 31391 128
= 37000 37001
spec 15088 36468 15089
spec 37002 19392 37003
subst 36990 36992 36932 36999 37004
refl 36986
law 37006
subst 36989 36985 36932 37005 37007
spec 15088 1 15089
spec 14970 36589 37009
subst 36984 36986 36933 37008 37010
refl 36980
law 37012
subst 36983 36979 36933 37011 37013
+ 36821 1
+ 9113 128
= 37015 37016
+ 9125 5
+ 37018 1
= 37019 36954
all 37020
spec 23 27544 4718
spec 37021 112 37022
spec 37017 36590 37023
subst 36930 36980 36934 37014 37024
subst 36930 36934 36878 36978 37025
refl 36926
law 37027
subst 36929 36925 36878 37026 37028
+ 36822 1
+ 30205 37015
= 37030 37031
spec 36523 36469 36524
spec 37032 36590 37033
subst 36875 36926 36879 37029 37034
subst 36875 36879 36828 36924 37035
refl 36871
law 37037
subst 36874 36870 36828 37036 37038
+ 36823 1
+ 17 37030
= 37040 37041
spec 36535 36470 36536
spec 37042 36590 37043
subst 36825 36871 36829 37039 37044
subst 36825 36829 36474 36869 37045
+ 36471 35359
+ 36823 36460
= 37048 37040
= 36460 1
* 36583 1
* 36586 5
= 37052 1
* 36582 1
+ 55 37054
* 36585 5
+ 238 37056
= 37057 1
+ 1 37054
+ 5 37056
= 37060 8
= 37056 1
* 30185 1
+ 37063 17283
* 9115 5
+ 37065 4722
= 37066 1
+ 36468 17283
+ 31391 4722
= 37069 36500
refl 37068
law 37071
subst 37070 17283 19392 30716 37072
= 37066 31355
= 37065 1
* 127 19392
* 234 28154
= 37077 1
* 30752 234
* 27544 1
* 5 17283
= 37080 37081
spec 85 127 18956
spec 37082 234 37083
* 4035 234
* 27556 375
= 37086 27537
= 17283 19392
spec 66 127 4718
spec 37088 1 37089
refl 37085
law 37091
subst 37087 4035 30752 37090 37092
= 1 37086
spec 31079 1 31080
spec 30664 234 37095
subst 37094 37085 37076 37096 37092
subst 37078 37085 37079 37093 37097
subst 37078 37079 36468 37084 37098
* 127 17283
* 234 4722
= 37101 17283
refl 37100
law 37103
subst 37102 17283 19392 30716 37104
spec 31564 1 31565
subst 37075 37100 37076 37105 37106
subst 37075 37076 36468 37099 37107
refl 37064
law 37109
subst 37074 37063 36468 37108 37110
subst 37067 37068 36589 37073 37111
* 36585 1
+ 31562 6028
= 37113 37114
* 36731 1
+ 31588 59
= 37116 37117
all 37118
spec 80 30185 4718
spec 37119 234 37120
spec 37115 1 37121
subst 37062 37064 36589 37112 37122
refl 37059
law 37124
subst 37061 37054 36589 37123 37125
+ 1 37056
= 37057 37127
refl 37055
law 37129
subst 37128 55 1 31357 37130
subst 37058 37059 36590 37126 37131
* 36586 1
+ 55 37113
= 37133 37134
spec 29624 36582 29625
spec 37135 1 37136
subst 37053 37055 36590 37132 37137
= 36460 64
subst 37139 24274 36583 36805 36463
subst 37050 37051 36590 37138 37140
refl 37047
law 37142
subst 37049 35359 36590 37141 37143
+ 1 36460
= 36466 37145
= 36457 1
= 36457 14979
= 36456 1
= 36456 70
refl 36453
law 37151
subst 37150 24274 36583 36805 37152
subst 37149 36616 36478 36656 37153
refl 36454
law 37155
subst 37148 36453 36478 37154 37156
subst 37147 36503 36471 36539 37157
+ 36454 35359
refl 37159
law 37160
subst 37146 36454 36471 37158 37161
subst 36467 37047 36820 37144 37162
subst 36467 36820 36474 37046 37163
subst 36467 36474 36447 36819 37164
subst 36459 35359 17 36465 37165
subst 36452 36454 375 36455 37166
mp 36448 36449 37167
intro 37168
mp 36445 4718 37169
intro 37170
gen 37171
mp 36440 4718 37172
intro 37173
dne 37174
mp 36437 4718 37175
intro 37176
gen 37177
mp 688 36432 37178
intro 37179
dne 37180
mp 702 36426 37181
intro 37182
intro 37183
intro 37184
gen 37185
gen 37186
gen 37187
gen 37188
gen 37189
mp 712 36419 37190
intro 37191
+ 16638 17
* 883 37193
+ 112 37194
= 37195 1
* 1 27531
* 112 112
* 17 37198
* 1 37199
+ 17 27531
+ 5 37201
+ 37200 37202
+ 37197 37203
+ 30174 37204
+ 64 37205
* 5 37193
+ 37207 112
* 37208 335
+ 37209 17
= 1 37210
= 37210 1
+ 37200 37201
+ 37197 37213
+ 30174 37214
+ 64 37215
+ 37216 5
* 112 127
* 5 37218
* 127 127
* 112 37220
* 5 37221
+ 112 37218
+ 37222 37223
+ 37219 37224
+ 30216 37225
+ 18936 37226
+ 37227 17
= 37228 1
+ 37215 5
+ 64 37230
+ 37226 17
+ 18936 37232
= 37233 30924
= 37232 1
+ 37214 5
+ 30174 37236
+ 37225 17
+ 30216 37238
= 37239 30245
= 37238 1
+ 37213 5
+ 37197 37242
+ 37224 17
+ 37219 37244
+ 37219 1
= 37245 37246
= 37244 1
+ 37201 5
+ 37200 37249
+ 37223 17
+ 37222 37251
+ 37222 1
= 37252 37253
= 37251 1
+ 5 27531
+ 17 37256
+ 112 25
+ 17 113
= 37258 37259
spec 14971 5 14972
spec 37260 27531 37261
+ 17 30902
+ 37218 17
+ 112 37264
= 37265 113
+ 37218 1
+ 1 37218
= 37267 37268
spec 15 27531 4718
spec 37269 5 37270
refl 37263
law 37272
subst 37266 30902 37256 37271 37273
+ 37223 1
+ 112 37267
= 37275 37276
spec 9416 27531 9417
spec 37277 5 37278
subst 37255 37263 37257 37274 37279
subst 37255 37257 37202 37262 37280
refl 37250
law 37282
subst 37254 37249 37202 37281 37283
+ 37224 1
+ 37222 37275
= 37285 37286
* 234 234
* 127 37288
* 17 37289
+ 37290 5
+ 37291 1
+ 37290 8
= 37292 37293
all 37294
spec 23 37200 4718
spec 37295 37201 37296
spec 37287 5 37297
subst 37248 37250 37203 37284 37298
refl 37243
law 37300
subst 37247 37242 37203 37299 37301
+ 37225 1
+ 37219 37285
= 37303 37304
* 17 30185
+ 37306 5
+ 37307 1
+ 37306 8
= 37308 37309
all 37310
spec 23 37197 4718
spec 37311 37213 37312
spec 37305 5 37313
subst 37241 37243 37204 37302 37314
refl 37237
law 37316
subst 37240 37236 37204 37315 37317
+ 37226 1
+ 30216 37303
= 37319 37320
spec 30619 37214 30620
spec 37321 5 37322
subst 37235 37237 37205 37318 37323
refl 37231
law 37325
subst 37234 37230 37205 37324 37326
+ 37227 1
+ 18936 37319
= 37328 37329
spec 31818 37215 31819
spec 37330 5 37331
subst 37229 37231 37206 37327 37332
= 37210 42
= 37209 1
+ 37197 17
+ 64 37336
* 37337 4513
+ 37219 112
+ 18936 37339
* 37340 11363
= 37341 1
+ 64 30174
+ 37343 37214
+ 18936 30216
+ 37345 1
+ 18936 30245
= 37346 37347
spec 31818 30174 31819
spec 37348 37214 37349
* 64 4513
* 37336 4513
+ 37351 37352
* 18936 11363
* 37339 11363
+ 37354 37355
= 37356 1
+ 37343 37352
+ 37345 37355
= 37359 37346
= 37355 1
+ 37197 37200
+ 37362 37201
+ 37219 37222
+ 37364 1
+ 37219 37253
= 37365 37366
spec 37311 37200 37312
spec 37367 37201 37368
* 37197 4513
* 17 4513
+ 37370 37371
* 37219 11363
* 112 11363
+ 37373 37374
= 37375 1
+ 37362 37371
+ 37364 37374
= 37378 37365
= 37374 1
+ 36628 27531
* 112 51
+ 37382 37218
= 37383 37268
refl 37381
law 37385
subst 37384 36628 17 13560 37386
* 112 456
+ 37382 478
= 37388 37389
* 127 8
+ 20929 4035
= 37391 37392
all 37393
spec 74 17 4718
spec 37394 51 37395
spec 37390 112 37396
subst 37380 37381 37201 37387 37397
refl 37377
law 37399
subst 37379 37371 37201 37398 37400
+ 1 37374
= 37375 37402
= 37373 1
* 37197 51
* 37197 112
+ 37405 37406
* 37219 51
* 37219 127
+ 37408 37409
= 37410 1
+ 37197 37406
+ 37219 37409
= 37413 37246
= 37409 1
* 27531 112
* 1 37416
* 37218 127
* 5 37418
= 37419 59
* 37218 1
* 112 4035
= 37421 37422
* 20929 1
* 127 59
= 37424 37425
all 37426
spec 86 17 4718
spec 37427 112 37428
spec 37423 112 37429
refl 37417
law 37431
subst 37420 37416 37199 37430 37432
* 37219 1
* 5 37421
= 37434 37435
spec 85 27531 18956
spec 37436 112 37437
subst 37415 37417 37200 37433 37438
refl 37412
law 37440
subst 37414 37406 37200 37439 37441
+ 1 37409
= 37410 37443
spec 53 37197 4718
refl 37407
law 37446
subst 37444 37405 37197 37445 37447
subst 37411 37412 37362 37442 37448
* 37219 456
+ 37408 37434
= 37450 37451
* 37306 8
* 37306 5
* 37306 1
+ 37454 37455
= 37453 37456
all 37457
spec 74 37197 4718
spec 37458 51 37459
spec 37452 112 37460
subst 37404 37407 37362 37449 37461
refl 37372
law 37463
subst 37403 37370 37362 37462 37464
subst 37376 37377 37363 37401 37465
* 37339 1
+ 37434 478
= 37467 37468
* 37307 1
+ 37455 59
= 37470 37471
all 37472
spec 80 37197 4718
spec 37473 17 37474
spec 37469 4513 37475
subst 37361 37372 37363 37466 37476
subst 37361 37363 37214 37369 37477
refl 37358
law 37479
subst 37360 37352 37214 37478 37480
+ 1 37355
= 37356 37482
= 37354 1
* 64 51
+ 37485 30850
* 18936 51
+ 37487 30853
= 37488 1
+ 64 30850
+ 18936 30853
= 37491 30924
refl 37490
law 37493
subst 37492 30850 30174 30894 37494
+ 1 30853
= 37488 37496
spec 53 64 4718
refl 37486
law 37499
subst 37497 37485 64 37498 37500
subst 37489 37490 37343 37495 37501
* 18936 456
+ 37487 30890
= 37503 37504
spec 31779 51 31780
spec 37505 112 37506
subst 37484 37486 37343 37502 37507
refl 37353
law 37509
subst 37483 37351 37343 37508 37510
subst 37357 37358 37344 37481 37511
* 37340 1
+ 30890 37467
= 37513 37514
spec 30906 37336 30907
spec 37515 4513 37516
subst 37342 37353 37344 37512 37517
subst 37342 37344 37216 37350 37518
* 37337 373
* 37340 335
= 37521 37513
refl 37520
law 37523
subst 37522 373 4513 15063 37524
* 1 335
= 37209 37526
= 37208 1
+ 64 37197
+ 37529 17
+ 18936 37219
+ 37531 1
+ 18936 37246
= 37532 37533
spec 31818 37197 31819
spec 37534 17 37535
= 37208 14205
= 37207 1
* 1 37256
* 5 25
+ 18936 59
= 37540 37541
spec 73 5 36674
spec 37542 27531 37543
= 37207 59
= 37193 1
= 37193 42
= 4035 30752
spec 66 112 4718
spec 37548 17 37549
refl 668
law 37551
subst 37547 572 27531 37550 37552
subst 37546 30902 37256 37271 37553
refl 671
law 37555
subst 37545 668 37256 37554 37556
subst 37538 37539 37529 37544 37557
refl 672
law 37559
subst 37537 671 37529 37558 37560
subst 37528 37530 37337 37536 37561
refl 673
law 37563
subst 37527 672 37337 37562 37564
subst 37335 37520 37338 37525 37565
subst 37335 37338 37216 37519 37566
refl 674
law 37568
subst 37334 673 37216 37567 37569
subst 37212 37217 37206 37333 37570
subst 37211 674 37206 37571 37569
+ 37200 37256
+ 37197 37573
+ 30174 37574
+ 64 37575
+ 17 37576
+ 17 37218
+ 37222 37578
+ 37219 37579
+ 30216 37580
+ 18936 37581
+ 112 37582
= 37583 1
+ 17 37575
+ 64 37585
+ 112 37581
+ 18936 37587
= 37588 30924
= 37587 1
+ 17 37574
+ 30174 37591
+ 112 37580
+ 30216 37593
= 37594 30245
= 37593 1
+ 17 37573
+ 37197 37597
+ 112 37579
+ 37219 37599
= 37600 37246
= 37599 1
+ 37200 37257
+ 112 37578
+ 37222 37604
= 37605 37253
refl 37603
law 37607
subst 37606 37257 37202 37262 37608
+ 112 37253
+ 37222 113
= 37610 37611
spec 14971 37200 14972
spec 37612 37256 37613
subst 37602 37603 37203 37609 37614
refl 37598
law 37616
subst 37601 37597 37203 37615 37617
+ 112 37246
+ 37219 113
= 37619 37620
spec 14971 37197 14972
spec 37621 37573 37622
subst 37596 37598 37204 37618 37623
refl 37592
law 37625
subst 37595 37591 37204 37624 37626
+ 112 30245
+ 30216 113
= 37628 37629
spec 14971 30174 14972
spec 37630 37574 37631
subst 37590 37592 37205 37627 37632
refl 37586
law 37634
subst 37589 37585 37205 37633 37635
+ 112 30924
+ 18936 113
= 37637 37638
spec 14971 64 14972
spec 37639 37575 37640
subst 37584 37586 37206 37636 37641
= 37195 113
= 37194 1
+ 1 16641
+ 51 37645
* 37646 37256
+ 5 30183
+ 51 37648
* 37649 37578
= 37650 1
+ 30174 37362
+ 64 37652
+ 37256 37653
+ 30216 37364
+ 18936 37655
+ 37578 37656
= 37657 1
+ 37200 27531
+ 37197 37659
+ 30174 37660
+ 64 37661
+ 5 37662
+ 37222 37218
+ 37219 37664
+ 30216 37665
+ 18936 37666
+ 17 37667
= 37668 1
+ 5 37661
+ 64 37670
+ 17 37666
+ 18936 37672
= 37673 30924
= 37672 1
+ 5 37660
+ 30174 37676
+ 17 37665
+ 30216 37678
= 37679 30245
= 37678 1
+ 5 37659
+ 37197 37682
+ 17 37664
+ 37219 37684
= 37685 37246
+ 17 37253
+ 37222 25
= 37687 37688
spec 36851 37200 36852
spec 37689 27531 37690
refl 37683
law 37692
subst 37686 37682 37573 37691 37693
+ 17 37246
+ 37219 25
= 37695 37696
spec 36851 37197 36852
spec 37697 37659 37698
subst 37681 37683 37574 37694 37699
refl 37677
law 37701
subst 37680 37676 37574 37700 37702
+ 17 30245
+ 30216 25
= 37704 37705
spec 36851 30174 36852
spec 37706 37660 37707
subst 37675 37677 37575 37703 37708
refl 37671
law 37710
subst 37674 37670 37575 37709 37711
+ 17 30924
+ 18936 25
= 37713 37714
spec 36851 64 36852
spec 37715 37661 37716
subst 37669 37671 37576 37712 37717
+ 27531 37653
+ 5 37719
+ 37218 37656
+ 17 37721
= 37722 25
= 37721 1
+ 27531 37652
+ 64 37725
+ 37218 37655
+ 18936 37727
= 37728 30924
= 37727 1
+ 27531 37362
+ 30174 37731
+ 37218 37364
+ 30216 37733
= 37734 30245
= 37733 1
+ 27531 37200
+ 37197 37737
+ 37218 37222
+ 37219 37739
= 37740 37246
spec 37269 37200 37270
refl 37738
law 37743
subst 37741 37737 37659 37742 37744
+ 37218 37246
+ 37219 37267
= 37746 37747
+ 30185 8
+ 30185 1
+ 5 37750
= 37749 37751
all 37752
spec 34 27531 4718
spec 37753 37197 37754
spec 37748 37200 37755
subst 37736 37738 37660 37745 37756
refl 37732
law 37758
subst 37735 37731 37660 37757 37759
+ 37218 30245
+ 30216 37267
= 37761 37762
spec 37753 30174 37754
spec 37763 37362 37764
subst 37730 37732 37661 37760 37765
refl 37726
law 37767
subst 37729 37725 37661 37766 37768
+ 37218 30924
+ 18936 37267
= 37770 37771
spec 37753 64 37754
spec 37772 37652 37773
subst 37724 37726 37662 37769 37774
refl 37720
law 37776
subst 37723 37719 37662 37775 37777
+ 37578 1
+ 17 37267
= 37779 37780
spec 36535 27531 36536
spec 37781 37653 37782
subst 37658 37720 37663 37778 37783
subst 37658 37663 37576 37718 37784
* 51 37256
* 37645 37256
+ 37786 37787
* 51 37578
* 37648 37578
+ 37789 37790
= 37791 1
+ 37256 37787
+ 37578 37790
= 37794 37779
= 37790 1
+ 30174 37200
+ 37529 37797
+ 30216 37222
+ 37531 37799
= 37800 1
+ 37197 37797
+ 64 37802
+ 37219 37799
+ 18936 37804
= 37805 30924
+ 37219 30245
+ 30216 37246
= 37807 37808
+ 37306 1
+ 5 37810
= 37309 37811
all 37812
spec 34 37197 4718
spec 37813 30174 37814
spec 37809 37200 37815
refl 37803
law 37817
subst 37806 37802 37652 37816 37818
spec 37534 37797 37535
subst 37801 37803 37653 37819 37820
* 16641 37256
+ 37539 37822
* 5 37578
* 30183 37578
+ 37824 37825
= 37826 1
+ 37529 37822
+ 37531 37825
= 37829 37532
= 37825 1
* 16641 5
* 16641 27531
+ 37832 37833
* 30183 17
* 30183 37218
+ 37835 37836
= 37837 1
+ 30174 37833
+ 30216 37836
= 37840 30245
= 37836 1
* 112 27531
* 1 37843
* 127 37218
* 5 37845
= 37846 59
= 37845 1
* 572 112
* 16638 127
= 37850 30752
refl 37849
law 37852
subst 37851 572 27531 37550 37853
= 1 37850
* 16638 1
* 127 478
= 37856 37857
spec 30665 17 30666
spec 37858 112 37859
subst 37855 37849 37843 37860 37853
subst 37848 37849 37416 37854 37861
subst 37848 37416 37199 37430 37862
refl 37844
law 37864
subst 37847 37843 37199 37863 37865
* 30183 1
* 5 4035
= 37867 37868
spec 85 112 18956
spec 37869 27531 37870
subst 37842 37844 37200 37866 37871
refl 37839
law 37873
subst 37841 37833 37200 37872 37874
+ 1 37836
= 37837 37876
= 37835 1
* 1 148
* 5 146
= 37880 59
spec 37548 5 37549
refl 37879
law 37883
subst 37881 148 30173 37882 37884
spec 37869 5 37870
subst 37878 37879 30174 37885 37886
refl 37834
law 37888
subst 37877 37832 30174 37887 37889
subst 37838 37839 37797 37875 37890
* 30183 25
+ 37835 37867
= 37892 37893
* 27525 8
* 27525 5
* 27525 1
+ 37896 37897
= 37895 37898
all 37899
spec 74 16641 4718
spec 37900 5 37901
spec 37894 27531 37902
subst 37831 37834 37797 37891 37903
refl 37828
law 37905
subst 37830 37822 37797 37904 37906
+ 1 37825
= 37826 37908
refl 37823
law 37910
subst 37909 37539 37529 37544 37911
subst 37827 37828 37798 37907 37912
* 37648 1
+ 59 37867
= 37914 37915
spec 79 16641 36699
spec 37916 37256 37917
subst 37796 37823 37798 37913 37918
subst 37796 37798 37653 37821 37919
refl 37793
law 37921
subst 37795 37787 37653 37920 37922
+ 1 37790
= 37791 37924
= 37789 1
* 51 27531
+ 238 37927
* 51 37218
+ 23349 37929
= 37930 1
+ 5 37927
+ 17 37929
= 37933 25
spec 56 27531 4718
refl 37932
law 37936
subst 37934 37927 27531 37935 37937
+ 1 37929
= 37930 37939
refl 37928
law 37941
subst 37940 238 5 30988 37942
subst 37931 37932 37256 37938 37943
* 51 25
+ 23349 55
= 37945 37946
spec 30827 5 30828
spec 37947 27531 37948
subst 37926 37928 37256 37944 37949
refl 37788
law 37951
subst 37925 37786 37256 37950 37952
subst 37792 37793 37654 37923 37953
* 37649 1
+ 55 37914
= 37955 37956
spec 29624 37645 29625
spec 37957 37256 37958
subst 37651 37788 37654 37954 37959
subst 37651 37654 37576 37785 37960
* 37646 668
* 37649 37193
= 37963 37955
refl 37962
law 37965
subst 37964 668 37256 37554 37966
* 1 37193
= 37194 37968
= 883 1
+ 37645 51
+ 37648 51
= 37972 1
+ 51 16641
+ 1 37974
+ 5 456
= 37976 15001
spec 34 1 4718
spec 33 51 37978
spec 37977 16641 37979
+ 16641 51
+ 1 37981
+ 30183 51
+ 5 37983
= 37984 8
+ 30183 1
+ 1 30183
= 37986 37987
spec 15 16641 4718
spec 37988 51 37989
refl 37982
law 37991
subst 37985 37981 37974 37990 37992
+ 37648 1
+ 5 37986
= 37994 37995
spec 22 16641 36576
spec 37996 51 37997
subst 37973 37982 37975 37993 37998
subst 37973 37975 37646 37980 37999
s 37645
= 1 37972
+ 37645 0
s 38003
+ 37648 0
s 38005
= 38006 193
add0 37645
law 38008
refl 38004
law 38010
subst 38007 38003 37645 38009 38011
addS 37645 0
law 38013
subst 37973 38004 38001 38012 38014
refl 37971
law 38016
subst 38002 37971 38001 38015 38017
= 883 193
= 786 1
* 4513 1
* 11363 5
= 38022 1
+ 55 478
+ 238 20929
= 38025 1
+ 1 478
+ 5 20929
= 38028 8
spec 37548 1 37549
refl 38027
law 38031
subst 38029 478 16641 38030 38032
+ 1 20929
= 38025 38034
refl 38024
law 38036
subst 38035 55 1 31357 38037
subst 38026 38027 37645 38033 38038
* 11363 1
+ 55 4035
= 38040 38041
spec 29624 112 29625
spec 38042 1 38043
subst 38023 38024 37645 38039 38044
= 786 64
refl 527
law 38047
subst 38046 373 4513 15063 38048
subst 38020 38021 37645 38045 38049
refl 667
law 38051
subst 38019 527 37645 38050 38052
subst 37970 38001 37971 38018 38053
subst 37970 37971 37646 38000 38054
refl 669
law 38056
subst 37969 667 37646 38055 38057
subst 37644 37962 37647 37967 38058
subst 37644 37647 37576 37961 38059
refl 670
law 38061
subst 37643 669 37576 38060 38062
subst 37196 37577 37206 37642 38063
subst 37196 37206 674 37572 38064
gen 38065
gen 38066
gen 38067
gen 38068
mp 679 37192 38069
intro 38070
imp 646 36052
all 38072
imp 38073 89
all 38074
imp 38075 89
imp 204 38076
all 38077
spec 38077 1 4718
spec 92 1 4718
mp 92 38079 38080
intro 38081
imp 526 36052
all 38083
imp 38084 89
all 38085
imp 38086 89
imp 602 38087
imp 38077 38088
all 38089
imp 1230 657
all 38091
imp 38092 89
all 38093
imp 38094 89
imp 97 38095
ind 38077
* 6 112
s 38098
* 38099 1
* 259 0
s 38101
= 38100 38102
imp 38103 89
all 38104
imp 38105 89
imp 1230 38106
all 38107
spec 38093 0 4718
mp 38108 38109 25241
intro 38110
intro 38111
mp 38096 38097 38112
spec 35322 5 35323
mp 102 38114 35325
mp 602 38115 4718
mp 204 4718 38116
* 4391 17
s 38118
= 36062 38119
imp 38120 89
all 38121
imp 38122 89
imp 27034 38123
all 38124
imp 38125 89
all 38126
imp 38127 89
* 607 5
= 38129 36252
imp 38130 89
all 38131
imp 38132 89
imp 38133 89
all 38134
* 736 5
= 38136 36263
imp 38137 89
all 38138
imp 38139 89
imp 38140 89
all 38141
imp 38142 89
imp 13307 38143
imp 13707 38144
imp 34948 38145
imp 34941 38146
imp 34535 34990
imp 469 38148
all 38149
* 902 5
s 36288
= 38151 38152
imp 38153 89
all 38154
imp 38155 89
imp 38156 89
all 38157
imp 38158 89
imp 602 38159
imp 24953 38160
imp 38150 38161
imp 34986 38162
all 38163
= 456 337
imp 38165 89
all 38166
imp 38167 89
= 59 298
imp 38169 89
all 38170
imp 38171 89
imp 587 38172
imp 469 38173
all 38174
* 934 5
* 34260 1
s 38177
= 38176 38178
imp 38179 89
all 38180
imp 38181 89
imp 38182 89
all 38183
imp 38184 89
imp 602 38185
imp 598 38186
imp 38175 38187
imp 38168 38188
all 38189
all 38190
spec 623 112 4718
spec 38191 17 38192
spec 38164 17 38193
spec 38147 5 38194
mp 583 38195 4718
mp 594 38196 4718
spec 92 17 4718
mp 13652 38197 38198
mp 955 38199 4718
* 13407 17
s 38201
= 36387 38202
imp 38203 89
all 38204
imp 38205 89
imp 3066 38206
all 38207
imp 38208 89
all 38209
imp 38210 89
* 35180 1
* 13436 17
s 38213
= 38212 38214
imp 38215 89
all 38216
imp 38217 89
imp 2533 38218
all 38219
imp 38220 89
all 38221
imp 38222 89
* 127 38202
+ 38224 17
* 13407 38225
s 38226
= 36387 38227
imp 38228 89
all 38229
imp 38230 89
imp 3066 38231
all 38232
* 17 36252
+ 38234 1
spec 38221 38235 4718
* 934 1
= 38237 5
imp 38238 89
all 38239
imp 38240 89
s 36460
* 36110 38242
* 112 38242
+ 38244 5
* 4391 38245
s 38246
= 1 38227
* 13407 1
s 38249
* 127 38250
+ 38251 1
* 13407 38252
s 38253
* 36361 38250
= 38254 38255
* 13436 1
s 38257
* 5 38258
+ 38259 1
* 13436 38260
s 38261
* 13436 5
s 38263
* 38264 38258
= 38262 38265
all 38266
spec 634 4391 4718
spec 38267 112 38268
spec 38256 5 38269
refl 38247
law 38271
subst 38248 38247 38243 38270 38272
imp 9448 89
* 36361 38202
= 36387 38275
imp 38276 89
all 38277
imp 38278 89
* 13436 234
s 38280
= 38237 38281
imp 38282 89
all 38283
imp 38284 89
* 38281 5
= 38237 38286
imp 38287 89
all 38288
imp 38289 89
imp 38285 38290
= 36320 17
imp 38292 89
all 38293
imp 38294 89
= 36320 69
imp 38296 89
all 38297
imp 38298 89
imp 38295 38299
all 38300
* 193 375
s 38302
spec 489 38303 4718
spec 38301 36110 38304
spec 38291 38242 38305
= 38212 38281
imp 38307 89
all 38308
imp 38309 89
imp 2310 38310
spec 38311 1 4718
spec 209 127 24557
spec 491 127 24559
mp 3066 38314 4718
mp 26276 38313 38315
mp 38274 38316 4718
mp 2559 38312 38317
mp 36391 38306 38318
mp 38279 4718 38319
intro 38320
* 13436 112
s 38322
* 38281 38323
= 38212 38324
imp 38325 89
all 38326
imp 38327 89
subst 4597 1 127 4718 8527
* 3819 1
= 38330 5
imp 38331 89
all 38332
imp 38333 89
* 38242 36110
= 1 38275
* 36361 1
* 1 36361
= 38337 38338
spec 66 36110 4718
spec 38339 38242 38340
refl 38243
law 38342
subst 38336 38243 38335 38341 38343
* 2432 1
= 38345 38202
imp 38346 89
all 38347
imp 38348 89
= 38330 38323
imp 38350 89
all 38351
imp 38352 89
* 38323 5
= 38330 38354
imp 38355 89
all 38356
imp 38357 89
imp 38353 38358
* 15706 1
= 38360 17
imp 38361 89
all 38362
imp 38363 89
= 38360 69
imp 38365 89
all 38366
imp 38367 89
imp 38364 38368
all 38369
spec 489 2250 4718
spec 38370 38242 38371
spec 38359 36110 38372
* 2250 17
= 38374 38242
spec 38347 17 4718
mp 38375 38376 4718
intro 38377
mp 38349 38373 38378
subst 38334 38335 38243 38344 38379
subst 38328 127 1 38329 38380
mp 38279 4718 38381
intro 38382
mp 38274 38321 38383
intro 38384
dne 38385
subst 38241 38243 38247 38273 38386
intro 38387
gen 38388
mp 38233 38236 38389
intro 38390
mp 38223 4718 38391
intro 38392
gen 38393
mp 38132 4718 38394
intro 38395
dne 38396
mp 38211 4718 38397
intro 38398
gen 38399
mp 38135 38200 38400
intro 38401
dne 38402
mp 38128 4718 38403
intro 38404
gen 38405
mp 38075 38117 38406
intro 38407
dne 38408
intro 38409
intro 38410
gen 38411
mp 38090 38113 38412
mp 38078 38082 38413
intro 38414
intro 38415
gen 38416
gen 38417
mp 666 38071 38418
intro 38419
s 148
* 17 38421
+ 38422 5
* 112 38423
s 38424
= 38425 1
* 17 17
* 5 38427
* 1 38428
+ 18959 18936
+ 38429 38430
+ 51 38431
s 572
* 38433 38421
= 1 38434
= 38434 1
+ 51 18936
+ 51 18959
* 38437 38438
+ 51 27531
+ 51 30173
* 38440 38441
= 38442 1
+ 38429 18936
+ 38438 38444
* 5 37199
+ 38446 27531
+ 38441 38447
= 38448 1
+ 18959 38444
+ 51 38450
+ 30173 38447
+ 51 38452
= 38453 456
+ 38446 1
+ 30173 38455
+ 30173 1
+ 38446 38457
= 38456 38458
+ 30215 8
+ 30215 1
+ 5 38461
= 38460 38462
all 38463
spec 34 18959 4718
spec 38464 38429 38465
spec 38459 18936 38466
refl 38451
law 38468
subst 38454 38450 38431 38467 38469
+ 38441 1
+ 51 38457
= 38471 38472
spec 15003 18959 15004
spec 38473 38444 38474
subst 38449 38451 38432 38470 38475
* 51 38438
* 18936 38438
+ 38477 38478
* 51 38441
* 27531 38441
+ 38480 38481
= 38482 1
+ 38438 38478
+ 38441 38481
= 38485 38471
= 38481 1
+ 18936 38429
+ 27531 1
+ 1 27531
= 38489 38490
spec 15 18936 4718
spec 38491 38429 38492
* 18936 18959
+ 37487 38494
* 27531 51
* 27531 30173
+ 38496 38497
= 38498 1
+ 18936 38494
+ 27531 38497
= 38501 38489
= 38497 1
* 1 38427
* 5 38504
* 5 37198
* 17 38506
= 38507 1
* 64 38427
spec 30892 38427 30893
* 59 38427
* 69 37198
* 1 37198
= 38512 38513
refl 38511
law 38515
subst 38514 59 64 18984 38516
= 1 38512
spec 84 38427 30938
subst 38518 38511 38505 38519 38516
subst 38508 38511 38509 38517 38520
subst 38508 38509 38429 38510 38521
* 17 18959
* 5 38523
* 112 30173
* 17 38525
= 38526 70
= 38525 1
* 18959 17
* 30173 1
* 5 478
= 38530 38531
spec 85 17 18956
spec 38532 17 38533
* 70 17
* 148 112
= 38536 16641
spec 27580 1 27581
refl 38535
law 38539
subst 38537 70 18959 38538 38540
= 1 38536
spec 37427 1 37428
spec 27551 17 38543
subst 38542 38535 38523 38544 38540
subst 38528 38535 38529 38541 38545
subst 38528 38529 38504 38534 38546
refl 38524
law 38548
subst 38527 38523 38504 38547 38549
spec 27591 18959 27592
subst 38503 38524 38505 38550 38551
subst 38503 38505 38429 38522 38552
refl 38500
law 38554
subst 38502 38494 38429 38553 38555
+ 1 38497
= 38498 38557
spec 53 18936 4718
refl 38495
law 38560
subst 38558 37487 18936 38559 38561
subst 38499 38500 38488 38556 38562
* 27531 456
+ 38496 27589
= 38564 38565
* 37218 8
* 37218 5
+ 38568 37421
= 38567 38569
all 38570
spec 74 18936 4718
spec 38571 51 38572
spec 38566 18959 38573
subst 38487 38495 38488 38563 38574
subst 38487 38488 38444 38493 38575
refl 38484
law 38577
subst 38486 38478 38444 38576 38578
+ 1 38481
= 38482 38580
= 38480 1
* 51 51
* 51 18959
+ 38583 38584
* 51 30173
+ 38583 38586
= 38587 1
+ 51 38584
+ 51 38586
= 38590 456
spec 56 18959 4718
refl 38589
law 38593
subst 38591 38584 18959 38592 38594
+ 1 38586
= 38587 38596
spec 56 51 4718
refl 38585
law 38599
subst 38597 38583 51 38598 38600
subst 38588 38589 38438 38595 38601
* 51 456
+ 38583 55
= 38603 38604
spec 30827 51 30828
spec 38605 18959 38606
subst 38582 38585 38438 38602 38607
refl 38479
law 38609
subst 38581 38477 38438 38608 38610
subst 38483 38484 38445 38579 38611
* 38440 1
+ 55 27589
= 38613 38614
spec 29624 18936 29625
spec 38615 38438 38616
subst 38443 38479 38445 38612 38617
subst 38443 38445 38432 38476 38618
* 38437 625
* 38440 38421
= 38621 38613
= 38421 1
+ 18959 51
+ 1 30173
= 38457 38625
spec 15 18959 4718
spec 38626 51 38627
s 18959
+ 30173 51
= 1 38630
= 38630 1
+ 18959 0
s 38633
+ 30173 0
s 38635
= 38636 193
add0 18959
law 38638
refl 38634
law 38640
subst 38637 38633 18959 38639 38641
addS 18959 0
law 38643
subst 38632 38634 38629 38642 38644
refl 38624
law 38646
subst 38631 38624 38629 38645 38647
= 38421 193
refl 625
law 38650
subst 38649 70 18959 38538 38651
subst 38623 38629 38624 38648 38652
subst 38623 38624 38438 38628 38653
refl 38620
law 38655
subst 38622 625 38438 38654 38656
* 1 38421
= 38434 38658
= 38433 1
+ 18936 51
spec 38491 51 38492
s 18936
+ 27531 51
= 1 38664
= 38664 1
+ 18936 0
s 38667
+ 27531 0
s 38669
= 38670 193
add0 18936
law 38672
refl 38668
law 38674
subst 38671 38667 18936 38673 38675
addS 18936 0
law 38677
subst 38666 38668 38663 38676 38678
refl 38661
law 38680
subst 38665 38661 38663 38679 38681
= 38433 193
refl 630
law 38684
subst 38683 69 18936 27582 38685
subst 38660 38663 38661 38682 38686
subst 38660 38661 38437 38662 38687
refl 631
law 38689
subst 38659 630 38437 38688 38690
subst 38436 38620 38439 38657 38691
subst 38436 38439 38432 38619 38692
subst 38435 631 38432 38693 38690
+ 38431 51
+ 30173 27531
+ 38446 38696
+ 38697 51
= 38698 1
+ 51 38430
+ 38429 38700
+ 38446 456
+ 51 38455
= 38702 38703
* 17 37221
+ 38705 8
+ 38705 1
+ 5 38707
= 38706 38708
all 38709
spec 34 38429 4718
spec 38710 51 38711
spec 38704 38430 38712
+ 38430 51
+ 38429 38714
+ 38696 51
+ 38446 38716
= 38717 38455
= 38716 1
+ 18959 38437
+ 30173 456
= 38721 38472
spec 38464 51 38465
spec 38722 18936 38723
+ 18959 38661
+ 30173 38664
= 38726 38457
refl 38725
law 38728
subst 38727 38661 38437 38662 38729
+ 38696 1
+ 30173 38489
= 38731 38732
+ 30215 5
+ 38734 1
= 38735 38460
all 38736
spec 23 18959 4718
spec 38737 18936 38738
spec 38733 51 38739
subst 38719 38725 38720 38730 38740
subst 38719 38720 38700 38724 38741
refl 38715
law 38743
subst 38718 38714 38700 38742 38744
+ 38697 1
+ 38446 38731
= 38746 38747
+ 38705 5
+ 38749 1
= 38750 38706
all 38751
spec 23 38429 4718
spec 38752 38430 38753
spec 38748 51 38754
subst 38699 38715 38701 38745 38755
subst 38699 38701 38432 38713 38756
s 38431
= 1 38698
+ 38431 0
s 38760
+ 38697 0
s 38762
= 38763 193
add0 38431
law 38765
refl 38761
law 38767
subst 38764 38760 38431 38766 38768
addS 38431 0
law 38770
subst 38699 38761 38758 38769 38771
refl 38695
law 38773
subst 38759 38695 38758 38772 38774
= 38425 193
= 38424 1
* 1 18936
+ 38778 5
+ 1 38779
* 17 38780
* 5 27531
+ 38782 17
+ 5 38783
* 112 38784
= 38785 1
* 17 38779
+ 70 38787
* 112 38783
+ 148 38789
= 38790 1
+ 18959 38787
+ 30173 38789
= 38793 38457
= 38789 1
* 17 38778
+ 38796 69
* 112 38782
+ 38798 572
= 38799 1
+ 38429 69
+ 38446 572
= 38802 38455
refl 38801
law 38804
subst 38803 69 18936 27582 38805
+ 1 572
= 38799 38807
= 38798 1
* 17 18936
* 1 38810
* 5 37843
= 38812 59
= 37843 1
* 18936 17
spec 27591 17 27592
* 69 17
= 37849 16641
refl 38817
law 38819
subst 38818 69 18936 27582 38820
= 1 37849
* 572 1
* 112 70
= 38823 38824
spec 37427 5 37428
spec 38825 17 38826
subst 38822 38817 38810 38827 38820
subst 38814 38817 38815 38821 38828
subst 38814 38815 38428 38816 38829
refl 38811
law 38831
subst 38813 38810 38428 38830 38832
* 18959 18936
spec 38532 18936 38533
* 70 18936
* 148 27531
= 38837 37197
refl 38836
law 38839
subst 38838 70 18959 38538 38840
= 1 38837
spec 27551 18936 38543
subst 38842 38836 38796 38843 38840
subst 38809 38836 38834 38841 38844
subst 38809 38834 38811 38835 38845
subst 38809 38811 38429 38833 38846
refl 38797
law 38848
subst 38808 38796 38429 38847 38849
subst 38800 38801 38444 38806 38850
+ 38782 1
* 112 38852
+ 38798 478
= 38853 38854
spec 37394 38778 37395
spec 38855 5 38856
subst 38795 38797 38444 38851 38857
refl 38792
law 38859
subst 38794 38787 38444 38858 38860
+ 1 38789
= 38790 38862
refl 38788
law 38864
subst 38863 70 18959 38538 38865
subst 38791 38792 38450 38861 38866
spec 37394 1 37395
spec 31338 38779 38868
subst 38786 38788 38450 38867 38869
subst 38786 38450 38431 38467 38870
= 38424 478
= 38423 1
+ 38779 1
+ 38783 5
= 38875 1
+ 38778 13
+ 38782 8
+ 5 38852
= 38878 38879
* 17 37218
+ 38881 8
+ 38881 1
+ 5 38883
= 38882 38884
all 38885
spec 34 38778 4718
spec 38886 1 38887
spec 38880 5 38888
+ 38778 8
+ 38782 18
= 38891 38852
refl 38890
law 38893
subst 38892 8 13 21406 38894
+ 38783 1
+ 38782 25
= 38896 38897
+ 38881 5
+ 38899 1
= 38900 38882
all 38901
spec 23 38778 4718
spec 38902 5 38903
spec 38898 1 38904
subst 38876 38890 38877 38895 38905
subst 38876 38877 38780 38889 38906
= 38423 13
= 38422 1
* 5 38438
* 17 38441
= 38911 1
+ 5 38778
spec 21404 38778 21405
* 5 18959
+ 27405 38915
* 17 30173
+ 36628 38917
= 38918 1
+ 5 38915
+ 17 38917
= 38921 25
= 38917 1
* 64 17
spec 30892 17 30893
* 59 17
* 69 112
= 38927 16641
refl 38926
law 38929
subst 38928 59 64 18984 38930
= 1 38927
spec 84 17 30938
subst 38932 38926 38915 38933 38930
subst 38923 38926 38924 38931 38934
subst 38923 38924 38778 38925 38935
refl 38920
law 38937
subst 38922 38915 38778 38936 38938
+ 1 38917
= 38918 38940
refl 38916
law 38942
subst 38941 27405 5 36646 38943
subst 38919 38920 38913 38939 38944
spec 36653 18959 36654
subst 38912 38916 38913 38945 38946
subst 38912 38913 38779 38914 38947
= 38422 70
refl 626
law 38950
subst 38949 625 38438 38654 38951
subst 38909 38910 38779 38948 38952
refl 627
law 38954
subst 38908 626 38779 38953 38955
subst 38873 38874 38780 38907 38956
refl 628
law 38958
subst 38872 627 38780 38957 38959
subst 38777 38781 38431 38871 38960
refl 629
law 38962
subst 38776 628 38431 38961 38963
subst 38426 38758 38695 38775 38964
subst 38426 38695 38432 38757 38965
subst 38426 38432 631 38694 38966
gen 38967
gen 38968
gen 38969
mp 635 38420 38970
intro 38971
* 22582 5
* 2250 1
s 38974
= 38973 38975
imp 38976 89
all 38977
imp 38978 89
imp 38979 89
all 38980
imp 38981 89
= 58 234
imp 38983 89
all 38984
spec 34947 193 4718
spec 460 1 4718
mp 460 38986 38987
imp 853 186
imp 34818 38989
spec 22694 17 22695
spec 38990 112 38991
+ 193 5
= 38993 17
spec 644 5 4718
+ 6 17
= 38996 1
+ 51 13
+ 168 5
= 1 38999
= 38999 1
+ 14201 5
= 39002 1
+ 51 18
= 39004 456
refl 15001
law 39006
subst 39005 8 13 21406 39007
+ 14201 1
+ 51 25
= 39009 39010
spec 15003 5 15004
spec 39011 1 39012
subst 39003 15001 38998 39008 39013
= 38999 13
= 168 1
spec 21404 51 21405
= 1 14204
= 14204 1
= 14213 193
refl 11318
law 39021
subst 39020 11317 5 27400 39022
addS 5 0
law 39024
subst 39019 11318 6 39023 39025
refl 11312
law 39027
subst 39018 11312 6 39026 39028
subst 39016 11312 14999 39017 39029
refl 7
law 39031
subst 39015 6 14999 39030 39032
subst 39001 15000 38998 39014 39033
subst 39000 7 38998 39034 39032
+ 456 5
spec 15003 1 15004
spec 15002 5 39037
= 38996 42
refl 38993
law 39040
subst 39039 193 456 11331 39041
subst 38997 39036 38998 39038 39042
subst 38997 38998 7 39035 39043
subst 38997 7 17 4718 39044
mp 38994 38995 39045
intro 39046
mp 646 38992 39047
mp 1770 39048 4718
mp 13307 38988 39049
* 24414 5
s 38345
= 39051 39052
imp 39053 89
all 39054
imp 39055 89
imp 39056 89
all 39057
imp 39058 89
* 22582 1
* 22581 22581
* 22581 39061
s 39062
= 39060 39063
imp 39064 89
all 39065
= 456 22581
imp 39067 89
all 39068
imp 39069 89
spec 570 603 4718
spec 28308 234 28309
mp 11439 39072 28311
mp 34986 39073 4718
mp 39070 39071 39074
* 25074 5
s 38330
= 39076 39077
imp 39078 89
all 39079
imp 39080 89
imp 39081 89
all 39082
imp 39083 89
* 335 17
* 335 24413
* 39085 39086
+ 39087 5
* 24414 39088
= 39089 39052
imp 39090 89
all 39091
imp 39092 89
* 373 22581
* 13289 39094
+ 39095 1
spec 39082 39096 4718
* 22582 39096
* 2250 39095
s 39099
= 39098 39100
spec 39091 39095 4718
= 39089 1
* 22582 39095
+ 39104 39060
* 24414 39087
+ 39106 39051
= 39107 1
+ 39104 39063
* 24413 24413
* 24413 39110
s 39111
+ 39106 39112
= 39113 1
* 735 39095
s 39115
+ 39104 39116
* 22634 39087
s 39118
+ 39106 39119
= 39120 1
+ 22582 735
* 39122 39095
s 39123
+ 24414 22634
* 39125 39087
s 39126
* 1 39087
s 39128
= 39127 39129
= 1 2432
= 2432 1
* 14943 375
s 39133
* 14945 337
s 39135
= 39136 1
+ 22581 735
s 39138
= 1 39125
+ 24414 1
+ 24413 1
s 39142
= 39141 39143
spec 11 22581 4718
spec 39144 735 39145
refl 39122
law 39147
subst 39140 39122 39139 39146 39148
= 39136 193
* 14945 1
+ 789 527
= 39151 39152
+ 296 5
* 39154 1
+ 28437 59
= 39155 39156
all 39157
spec 80 373 4718
spec 39158 168 39159
spec 39153 375 39160
refl 39134
law 39162
subst 39150 39133 39138 39161 39163
subst 39137 39139 39122 39149 39164
s 9233
= 2432 39166
= 1 14945
addS 373 17
law 39169
subst 39168 14943 14944 39170 15107
= 296 193
= 1 14950
subst 39173 1455 127 4718 15065
refl 335
law 39175
subst 39172 127 1455 39174 39176
subst 36780 14944 14943 39171 39177
refl 2250
law 39179
subst 39167 335 14943 39178 39180
subst 39132 39134 39122 39165 39181
subst 39131 2250 39122 39182 39180
refl 39124
law 39184
subst 39130 39122 2250 39183 39185
+ 39104 39115
s 39187
+ 39106 39118
s 39189
= 39190 193
= 1 39126
* 39125 1
* 24414 1
* 22634 1
+ 39194 39195
= 39193 39196
+ 25074 5
* 39198 1
* 25074 1
+ 39200 59
= 39199 39201
all 39202
spec 80 22582 4718
spec 39203 735 39204
spec 39197 39095 39205
refl 39123
law 39207
subst 39192 39123 39187 39206 39208
refl 39188
law 39210
subst 39191 39187 39123 39209 39211
addS 39104 39115
law 39213
subst 39121 39188 39124 39212 39214
subst 39121 39124 39100 39186 39215
+ 39106 193
= 39113 39217
= 1 39118
= 39118 1
* 168 13289
* 375 39094
* 39221 39222
* 337 39086
* 1 39224
= 39225 39111
* 373 39085
= 1 39227
= 39227 1
* 373 273
* 335 33515
= 39231 789
refl 39230
law 39233
subst 39232 273 375 4718 39234
+ 38782 30173
+ 18936 39236
+ 5 39237
= 1 39231
= 39231 1
+ 5 18936
* 4513 39241
* 11363 37201
= 39243 1
+ 39241 39236
+ 37201 1
+ 17 38489
= 39246 39247
spec 36535 18936 36536
spec 39248 39236 39249
* 51 39241
* 112 39241
+ 39251 39252
* 51 37201
* 127 37201
+ 39254 39255
= 39256 1
+ 39241 39252
+ 37201 39255
= 39259 39246
= 39255 1
+ 30173 38782
+ 1 30215
= 38461 39263
spec 15 30173 4718
spec 39264 38782 39265
* 112 18936
+ 148 39267
* 127 27531
+ 146 39269
= 39270 1
+ 30173 39267
+ 30215 39269
= 39273 38461
= 39269 1
* 5 572
* 17 16638
= 39277 70
refl 39276
law 39279
subst 39278 572 27531 37550 39280
* 30173 17
* 30215 1
* 17 4035
= 39283 39284
spec 27552 112 27553
spec 39285 17 39286
* 148 17
* 146 112
= 39289 16641
refl 39288
law 39291
subst 39290 148 30173 37882 39292
= 1 39289
* 146 1
* 127 70
= 39295 39296
spec 30665 5 30666
spec 39297 17 39298
subst 39294 39288 39267 39299 39292
subst 39275 39288 39282 39293 39300
subst 39275 39282 39276 39287 39301
subst 39275 39276 38782 39281 39302
refl 39272
law 39304
subst 39274 39267 38782 39303 39305
+ 1 39269
= 39270 39307
refl 39268
law 39309
subst 39308 148 30173 37882 39310
subst 39271 39272 39262 39306 39311
* 127 25
+ 146 4035
= 39313 39314
* 234 8
+ 27556 17283
= 39316 39317
all 39318
spec 74 112 4718
spec 39319 5 39320
spec 39315 18936 39321
subst 39261 39268 39262 39312 39322
subst 39261 39262 39236 39266 39323
refl 39258
law 39325
subst 39260 39252 39236 39324 39326
+ 1 39255
= 39256 39328
= 39254 1
* 51 18936
+ 238 39331
+ 23349 37927
= 39333 1
+ 5 39331
+ 17 37927
= 39336 25
spec 56 18936 4718
refl 39335
law 39339
subst 39337 39331 18936 39338 39340
+ 1 37927
= 39333 39342
refl 39332
law 39344
subst 39343 238 5 30988 39345
subst 39334 39335 39241 39341 39346
spec 37947 18936 37948
subst 39330 39332 39241 39347 39348
refl 39253
law 39350
subst 39329 39251 39241 39349 39351
subst 39257 39258 39245 39327 39352
spec 38042 39241 38043
subst 39244 39253 39245 39353 39354
subst 39244 39245 39238 39250 39355
* 4513 273
* 11363 33515
= 39358 38040
= 33515 1
* 14201 5
* 4513 17
= 39362 1
+ 238 69
+ 23349 572
= 39365 1
+ 5 69
+ 17 572
= 39368 25
refl 39367
law 39370
subst 39369 69 18936 27582 39371
= 39365 38807
refl 39364
law 39374
subst 39373 238 5 30988 39375
subst 39366 39367 39241 39372 39376
= 38021 38024
spec 29624 17 29625
spec 39378 5 39379
subst 39363 39364 39241 39377 39380
= 33515 18959
refl 273
law 39383
subst 39382 168 14201 14228 39384
subst 39360 39361 39241 39381 39385
refl 39357
law 39387
subst 39359 273 39241 39386 39388
* 1 33515
= 39231 39390
subst 39391 373 4513 15063 39234
subst 39240 39357 39242 39389 39392
subst 39240 39242 39238 39356 39393
subst 39239 39230 39238 39394 39234
+ 5 30173
* 14201 39396
+ 17 30215
* 4513 39398
= 39399 1
+ 18936 38782
+ 39396 39401
+ 27531 38881
+ 39398 39403
= 39404 1
+ 30173 39401
+ 5 39406
+ 30215 39403
+ 17 39408
= 39409 25
= 39408 1
+ 18936 39262
+ 30215 38881
+ 27531 39413
= 39414 38489
refl 39412
law 39416
subst 39415 39262 39236 39266 39417
+ 30215 38489
+ 27531 38461
= 39419 39420
+ 30175 8
+ 30175 1
+ 5 39423
= 39422 39424
all 39425
spec 34 30173 4718
spec 39426 18936 39427
spec 39421 38782 39428
subst 39411 39412 39237 39418 39429
refl 39407
law 39431
subst 39410 39406 39237 39430 39432
+ 39398 1
+ 17 38461
= 39434 39435
spec 36535 30173 36536
spec 39436 39401 39437
subst 39405 39407 39238 39433 39438
* 51 39396
* 17 39396
+ 39440 39441
* 51 39398
* 112 39398
+ 39443 39444
= 39445 1
+ 39396 39441
+ 39398 39444
= 39448 39434
= 39444 1
+ 69 38917
* 112 30215
+ 572 39452
= 39453 1
+ 18936 38917
+ 27531 39452
= 39456 38489
= 39452 1
* 18936 112
spec 27591 112 27592
= 18916 30752
refl 38927
law 39462
subst 39461 69 18936 27582 39463
= 1 18916
spec 38825 112 38826
subst 39465 38927 38917 39466 39463
subst 39458 38927 39459 39464 39467
subst 39458 39459 38782 39460 39468
refl 39455
law 39470
subst 39457 38917 38782 39469 39471
+ 1 39452
= 39453 39473
refl 39451
law 39475
subst 39474 69 18936 27582 39476
subst 39454 39455 39401 39472 39477
* 112 25
+ 572 478
= 39479 39480
spec 37394 5 37395
spec 39481 30173 39482
subst 39450 39451 39401 39478 39483
refl 39447
law 39485
subst 39449 39441 39401 39484 39486
+ 1 39444
= 39445 39488
= 39443 1
+ 238 38586
* 51 30215
+ 23349 39492
= 39493 1
+ 5 38586
+ 17 39492
= 39496 25
spec 56 30173 4718
refl 39495
law 39499
subst 39497 38586 30173 39498 39500
+ 1 39492
= 39493 39502
refl 39491
law 39504
subst 39503 238 5 30988 39505
subst 39494 39495 39396 39501 39506
spec 37947 30173 37948
subst 39490 39491 39396 39507 39508
refl 39442
law 39510
subst 39489 39440 39396 39509 39511
subst 39446 39447 39402 39487 39512
spec 39378 39396 39379
subst 39400 39442 39402 39513 39514
subst 39400 39402 39238 39439 39515
* 14201 13289
* 4513 39085
= 39518 38021
= 39085 1
* 4513 5
* 11363 17
= 39522 1
+ 238 148
+ 23349 146
= 39525 1
+ 5 148
+ 17 146
= 39528 25
refl 39527
law 39530
subst 39529 148 30173 37882 39531
+ 1 146
= 39525 39533
refl 39524
law 39535
subst 39534 238 5 30988 39536
subst 39526 39527 39396 39532 39537
spec 38042 5 38043
subst 39523 39524 39396 39538 39539
= 39085 18959
refl 13289
law 39542
subst 39541 373 4513 15063 39543
subst 39520 39521 39396 39540 39544
refl 39517
law 39546
subst 39519 13289 39396 39545 39547
* 1 39085
= 39227 39549
refl 39221
law 39551
subst 39550 168 14201 14228 39552
subst 39229 39517 39397 39548 39553
subst 39229 39397 39238 39516 39554
subst 39229 39238 39230 39395 39555
subst 39229 39230 22581 39235 39556
subst 39228 39221 22581 39557 39552
* 24413 1
= 39559 39111
= 1 39224
= 39224 1
* 375 373
* 39563 22581
* 337 335
* 39565 24413
* 1 24413
= 39566 39567
spec 9234 373 9235
refl 39564
law 39570
subst 39568 39563 22581 39569 39571
= 1 39566
* 39565 1
* 337 789
= 39574 39575
spec 9183 373 9184
spec 39576 22581 39577
subst 39573 39564 39222 39578 39571
subst 39562 39564 39061 39572 39579
refl 39222
law 39581
subst 39561 39222 39061 39580 39582
refl 39062
law 39584
subst 39560 39061 39222 39583 39585
subst 39226 22581 39221 39558 39586
* 39085 1
* 22634 39588
* 39227 6701
= 39589 39590
* 23615 59
* 786 7070
= 39592 39593
all 39594
* 29541 59
* 1376 70
= 39596 39597
all 39598
all 39599
spec 578 168 4718
spec 39600 375 39601
spec 39595 13289 39602
spec 39591 39094 39603
subst 39220 39223 39062 39587 39604
refl 39115
law 39606
subst 39219 39115 39062 39605 39607
refl 39109
law 39609
subst 39218 39062 39115 39608 39610
subst 39114 39117 39100 39216 39611
+ 39106 1
= 39107 39613
refl 39105
law 39615
subst 39614 39060 39063 4718 39616
subst 39108 39109 39100 39612 39617
+ 39087 1
* 24414 39619
+ 39106 39194
= 39620 39621
* 25074 8
+ 39076 39200
= 39623 39624
all 39625
spec 74 22582 4718
spec 39626 39095 39627
spec 39622 1 39628
subst 39103 39105 39100 39618 39629
mp 39101 39102 39630
intro 39631
mp 39093 39097 39632
intro 39633
mp 39084 4718 39634
intro 39635
gen 39636
mp 39066 39075 39637
intro 39638
dne 39639
mp 39059 4718 39640
intro 39641
gen 39642
mp 38985 39050 39643
intro 39644
dne 39645
mp 38982 4718 39646
intro 39647
gen 39648
mp 601 4718 39649
intro 39650
dne 39651
intro 39652
intro 39653
intro 39654
intro 39655
gen 39656
gen 39657
gen 39658
gen 39659
mp 624 38972 39660
intro 39661
* 16638 69
= 39663 1
* 112 83
* 112 69
* 127 39666
= 39667 1
* 112 30891
* 146 148
= 1 39670
spec 39297 70 39298
refl 574
law 39673
subst 39671 574 39669 39672 39674
= 39667 4035
= 39666 1
* 17 148
= 1 39678
= 39678 1
= 39678 70
refl 30891
law 39682
subst 39681 70 18959 38538 39683
subst 39680 38915 38778 38936 39684
subst 39679 30891 38778 39685 39683
* 17 64
= 39267 1
* 1 69
= 39276 59
refl 39689
law 39691
subst 39690 69 18936 27582 39692
* 18959 5
spec 38532 5 38533
* 70 5
= 39288 18959
refl 39696
law 39698
subst 39697 70 18959 38538 39699
= 1 39288
spec 27551 5 38543
subst 39701 39696 39687 39702 39699
subst 39688 39696 39694 39700 39703
subst 39688 39694 39689 39695 39704
subst 39688 39689 38778 39693 39705
= 39666 478
refl 83
law 39708
subst 39707 59 64 18984 39709
subst 39677 39687 38778 39706 39710
subst 39677 38778 30891 39686 39711
refl 39665
law 39713
subst 39676 83 30891 39712 39714
subst 39668 39669 574 39675 39715
spec 37858 59 37859
subst 39664 39665 574 39716 39717
gen 39718
gen 39719
gen 39720
gen 39721
mp 579 39662 39722
intro 39723
spec 561 1 4718
mp 469 39725 4718
* 17 38427
s 39727
= 1403 39728
imp 39729 89
all 39730
imp 39731 89
s 59
* 6 39733
= 39734 565
spec 39730 39733 4718
s 64
* 193 39737
* 1 1
* 1 39739
s 39740
= 39738 39741
subst 8303 5 193 4718 8394
* 6 5
s 39744
* 11073 39745
= 39746 1
+ 39739 39740
+ 39739 39748
+ 39739 39749
+ 1 39750
+ 1 39751
+ 1 39752
+ 51 39753
+ 51 39754
* 193 193
* 193 39756
s 39757
* 6 6
* 6 39759
s 39760
= 1 39761
= 39761 1
+ 39754 51
+ 563 564
+ 563 39765
+ 563 39766
+ 5 39767
+ 5 39768
+ 5 39769
+ 51 39770
+ 39771 51
= 39772 1
+ 39753 51
+ 51 39774
+ 39770 51
+ 51 39776
= 39777 456
= 39776 1
+ 51 39752
+ 1 39780
spec 37977 39752 37979
+ 39752 51
+ 1 39783
+ 39769 51
+ 5 39785
= 39786 8
= 39785 1
+ 51 39751
+ 1 39789
spec 37977 39751 37979
+ 39751 51
+ 1 39792
+ 39768 51
+ 5 39794
= 39795 8
= 39794 1
+ 51 39750
+ 1 39798
spec 37977 39750 37979
+ 39750 51
+ 1 39801
+ 39767 51
+ 5 39803
= 39804 8
= 39803 1
+ 51 39749
+ 39739 39807
+ 563 456
+ 563 1
+ 51 39810
= 39809 39811
+ 38427 8
+ 38427 1
+ 5 39814
= 39813 39815
all 39816
spec 34 39739 4718
spec 39817 51 39818
spec 39812 39749 39819
+ 39749 51
+ 39739 39821
+ 39766 51
+ 563 39823
= 39824 39810
= 39823 1
+ 51 39748
+ 39739 39827
spec 39812 39748 39819
+ 39748 51
+ 39739 39830
+ 39765 51
+ 563 39832
= 39833 39810
= 39832 1
+ 51 39740
+ 39739 39836
spec 39812 39740 39819
+ 39740 51
+ 39739 39839
+ 564 51
+ 563 39841
= 39842 39810
+ 564 1
+ 1 564
= 39844 39845
spec 15 39740 4718
spec 39846 51 39847
refl 39840
law 39849
subst 39843 39839 39836 39848 39850
+ 39765 1
+ 563 39844
= 39852 39853
+ 38427 5
+ 39855 1
= 39856 39813
all 39857
spec 23 39739 4718
spec 39858 39740 39859
spec 39854 51 39860
subst 39835 39840 39837 39851 39861
subst 39835 39837 39827 39838 39862
refl 39831
law 39864
subst 39834 39830 39827 39863 39865
+ 39766 1
+ 563 39852
= 39867 39868
spec 39858 39748 39859
spec 39869 51 39870
subst 39826 39831 39828 39866 39871
subst 39826 39828 39807 39829 39872
refl 39822
law 39874
subst 39825 39821 39807 39873 39875
+ 39767 1
+ 563 39867
= 39877 39878
spec 39858 39749 39859
spec 39879 51 39880
subst 39806 39822 39808 39876 39881
subst 39806 39808 39798 39820 39882
refl 39802
law 39884
subst 39805 39801 39798 39883 39885
+ 39768 1
+ 5 39877
= 39887 39888
spec 22 39750 36576
spec 39889 51 39890
subst 39797 39802 39799 39886 39891
subst 39797 39799 39789 39800 39892
refl 39793
law 39894
subst 39796 39792 39789 39893 39895
+ 39769 1
+ 5 39887
= 39897 39898
spec 22 39751 36576
spec 39899 51 39900
subst 39788 39793 39790 39896 39901
subst 39788 39790 39780 39791 39902
refl 39784
law 39904
subst 39787 39783 39780 39903 39905
+ 39770 1
+ 5 39897
= 39907 39908
spec 22 39752 36576
spec 39909 51 39910
subst 39779 39784 39781 39906 39911
subst 39779 39781 39754 39782 39912
refl 39775
law 39914
subst 39778 39774 39754 39913 39915
+ 39771 1
+ 51 39907
= 39917 39918
spec 15003 39753 15004
spec 39919 51 39920
subst 39773 39775 39755 39916 39921
s 39754
= 1 39772
+ 39754 0
s 39925
+ 39771 0
s 39927
= 39928 193
add0 39754
law 39930
refl 39926
law 39932
subst 39929 39925 39754 39931 39933
addS 39754 0
law 39935
subst 39773 39926 39923 39934 39936
refl 39764
law 39938
subst 39924 39764 39923 39937 39939
= 39761 193
= 39760 1
+ 1 39739
+ 1 39943
+ 51 39944
* 456 39945
+ 5 563
+ 5 39947
+ 51 39948
* 14999 39949
= 39950 1
+ 1 39749
+ 39945 39952
+ 5 39766
+ 39949 39954
= 39955 1
+ 39944 39952
+ 51 39957
+ 39948 39954
+ 51 39959
= 39960 456
= 39959 1
+ 39943 39952
+ 1 39963
+ 39947 39954
+ 5 39965
= 39966 8
= 39965 1
+ 39739 39952
+ 1 39969
+ 563 39954
+ 5 39971
= 39972 8
+ 563 8
+ 5 39810
= 39974 39975
spec 39817 1 39818
spec 39976 39749 39977
refl 39970
law 39979
subst 39973 39969 39751 39978 39980
+ 39947 1
= 39982 39975
spec 22 39739 36576
spec 39983 39952 39984
subst 39968 39970 39752 39981 39985
refl 39964
law 39987
subst 39967 39963 39752 39986 39988
+ 39948 1
+ 5 39982
= 39990 39991
spec 22 39943 36576
spec 39992 39952 39993
subst 39962 39964 39753 39989 39994
refl 39958
law 39996
subst 39961 39957 39753 39995 39997
+ 39949 1
+ 51 39990
= 39999 40000
spec 15003 39944 15004
spec 40001 39952 40002
subst 39956 39958 39754 39998 40003
* 51 39945
* 1 39945
+ 40005 40006
* 51 39949
* 5 39949
+ 40008 40009
= 40010 1
+ 39945 40006
+ 39949 40009
= 40013 39999
= 40009 1
* 1 39944
+ 52 40016
* 5 39948
+ 27405 40018
= 40019 1
+ 1 40016
+ 5 40018
= 40022 8
= 40018 1
* 1 39943
+ 39739 40025
* 5 39947
+ 563 40027
= 40028 39810
* 5 8
+ 563 59
= 40030 40031
spec 73 1 36674
spec 40032 39739 40033
refl 40026
law 40035
subst 40029 40025 39748 40034 40036
spec 40032 39943 40033
subst 40024 40026 39749 40037 40038
refl 40021
law 40040
subst 40023 40016 39749 40039 40041
+ 1 40018
= 40019 40043
refl 40017
law 40045
subst 40044 52 1 27408 40046
subst 40020 40021 39952 40042 40047
spec 36688 39944 36689
subst 40015 40017 39952 40048 40049
refl 40012
law 40051
subst 40014 40006 39952 40050 40052
+ 1 40009
= 40010 40054
= 40008 1
* 51 39944
+ 38583 40057
* 51 39948
+ 38583 40059
= 40060 1
+ 51 40057
+ 51 40059
= 40063 456
= 40059 1
* 51 39943
+ 55 40066
* 51 39947
+ 238 40068
= 40069 1
+ 1 40066
+ 5 40068
= 40072 8
= 40068 1
* 51 39739
+ 55 40075
* 51 563
+ 238 40077
= 40078 1
+ 1 40075
+ 5 40077
= 40081 8
spec 56 39739 4718
refl 40080
law 40084
subst 40082 40075 39739 40083 40085
+ 1 40077
= 40078 40087
refl 40076
law 40089
subst 40088 55 1 31357 40090
subst 40079 40080 39943 40086 40091
spec 30827 1 30828
spec 30826 39739 40093
subst 40074 40076 39943 40092 40094
refl 40071
law 40096
subst 40073 40066 39943 40095 40097
+ 1 40068
= 40069 40099
refl 40067
law 40101
subst 40100 55 1 31357 40102
subst 40070 40071 39944 40098 40103
spec 30826 39943 40093
subst 40065 40067 39944 40104 40105
refl 40062
law 40107
subst 40064 40057 39944 40106 40108
+ 1 40059
= 40060 40110
refl 40058
law 40112
subst 40111 38583 51 38598 40113
subst 40061 40062 39945 40109 40114
spec 38605 39944 38606
subst 40056 40058 39945 40115 40116
refl 40007
law 40118
subst 40055 40005 39945 40117 40119
subst 40011 40012 39953 40053 40120
spec 29624 1 29625
spec 29623 39945 40122
subst 39951 40007 39953 40121 40123
subst 39951 39953 39754 40004 40124
* 456 39756
* 14999 39759
= 40127 29621
= 39759 1
* 456 456
* 14999 14999
= 40131 1
+ 456 39943
spec 15002 39943 39037
* 1 456
+ 38603 40135
* 51 14999
* 5 14999
+ 40137 40138
= 40139 1
+ 456 40135
+ 14999 40138
= 40142 15000
= 40138 1
+ 52 39739
+ 27405 563
+ 1 563
= 40146 40147
refl 40145
law 40149
subst 40148 52 1 27408 40150
spec 36688 1 36689
subst 40144 40145 39943 40151 40152
refl 40141
law 40154
subst 40143 40135 39943 40153 40155
+ 1 40138
= 40139 40157
= 40137 1
+ 38583 238
= 40160 1
+ 51 55
+ 51 238
= 40163 456
refl 40162
law 40165
subst 40164 55 1 31357 40166
+ 1 238
= 40160 40168
refl 38604
law 40170
subst 40169 38583 51 38598 40171
subst 40161 40162 456 40167 40172
spec 38605 1 38606
subst 40159 38604 456 40173 40174
refl 40136
law 40176
subst 40158 38603 456 40175 40177
subst 40140 40141 40133 40156 40178
spec 29623 456 40122
subst 40132 40136 40133 40179 40180
subst 40132 40133 39945 40134 40181
* 456 193
* 14999 6
= 40184 29621
refl 40183
law 40186
subst 40185 193 456 11331 40187
* 1 6
= 39759 40189
refl 39756
law 40191
subst 40190 193 456 11331 40192
subst 40129 40183 40130 40188 40193
subst 40129 40130 39945 40182 40194
refl 40126
law 40196
subst 40128 39756 39945 40195 40197
* 1 39759
= 39760 40199
refl 39757
law 40201
subst 40200 193 456 11331 40202
subst 39942 40126 39946 40198 40203
subst 39942 39946 39754 40125 40204
refl 39758
law 40206
subst 39941 39757 39754 40205 40207
subst 39763 39923 39764 39940 40208
subst 39763 39764 39755 39922 40209
subst 39762 39758 39755 40210 40207
+ 51 456
+ 51 39943
* 40212 40213
+ 51 14999
+ 51 39947
* 40215 40216
= 40217 1
+ 1 39952
+ 51 40219
+ 40213 40220
+ 5 39954
+ 51 40222
+ 40216 40223
= 40224 1
+ 39943 40220
+ 51 40226
+ 39947 40223
+ 51 40228
= 40229 456
= 40228 1
+ 39739 40220
+ 1 40232
+ 563 40223
+ 5 40234
= 40235 8
= 40234 1
+ 39739 40219
+ 51 40238
+ 563 40222
+ 51 40240
= 40241 456
= 40240 1
spec 39976 39952 39977
subst 40243 39970 39752 39981 40244
refl 40239
law 40246
subst 40242 40238 39752 40245 40247
spec 39812 40219 39819
subst 40237 40239 39780 40248 40249
refl 40233
law 40251
subst 40236 40232 39780 40250 40252
spec 39983 40220 39984
subst 40231 40233 39781 40253 40254
subst 40231 39781 39754 39782 40255
refl 40227
law 40257
subst 40230 40226 39754 40256 40258
+ 40216 1
+ 51 39982
= 40260 40261
spec 15003 39943 15004
spec 40262 40220 40263
subst 40225 40227 39755 40259 40264
* 51 40213
* 456 40213
+ 40266 40267
* 51 40216
* 14999 40216
+ 40269 40270
= 40271 1
+ 40213 40267
+ 40216 40270
= 40274 40260
= 40270 1
+ 1 39748
+ 40213 40277
+ 5 39765
+ 40216 40279
= 40280 1
+ 39943 40277
+ 51 40282
+ 39947 40279
+ 51 40284
= 40285 456
= 40284 1
+ 39739 40277
+ 1 40288
+ 563 40279
+ 5 40290
= 40291 8
spec 39976 39748 39977
refl 40289
law 40294
subst 40292 40288 39952 40293 40295
spec 39983 40277 39984
subst 40287 40289 40219 40296 40297
refl 40283
law 40299
subst 40286 40282 40219 40298 40300
spec 40262 40277 40263
subst 40281 40283 40220 40301 40302
* 1 40213
+ 40266 40304
* 5 40216
+ 40269 40306
= 40307 1
+ 40213 40304
+ 40216 40306
= 40310 40260
= 40306 1
+ 52 40025
+ 27405 40027
= 40314 1
+ 1 40025
+ 5 40027
= 40317 8
refl 40316
law 40319
subst 40318 40025 39748 40034 40320
+ 1 40027
= 40314 40322
refl 40313
law 40324
subst 40323 52 1 27408 40325
subst 40315 40316 40277 40321 40326
spec 36688 39943 36689
subst 40312 40313 40277 40327 40328
refl 40309
law 40330
subst 40311 40304 40277 40329 40331
+ 1 40306
= 40307 40333
= 40269 1
+ 38583 40066
+ 38583 40068
= 40337 1
+ 51 40066
+ 51 40068
= 40340 456
refl 40339
law 40342
subst 40341 40066 39943 40095 40343
= 40337 40099
refl 40336
law 40346
subst 40345 38583 51 38598 40347
subst 40338 40339 40213 40344 40348
spec 38605 39943 38606
subst 40335 40336 40213 40349 40350
refl 40305
law 40352
subst 40334 40266 40213 40351 40353
subst 40308 40309 40278 40332 40354
spec 29623 40213 40122
subst 40276 40305 40278 40355 40356
subst 40276 40278 40220 40303 40357
refl 40273
law 40359
subst 40275 40267 40220 40358 40360
+ 1 40270
= 40271 40362
refl 40268
law 40364
subst 40363 40266 40213 40351 40365
subst 40272 40273 40221 40361 40366
* 40215 1
+ 55 29621
= 40368 40369
spec 29624 456 29625
spec 40370 40213 40371
subst 40218 40268 40221 40367 40372
subst 40218 40221 39755 40265 40373
* 193 1
s 40375
* 40212 40376
* 40215 39745
= 40378 40368
= 39745 1
+ 39943 51
+ 39947 51
= 40382 1
+ 51 39739
+ 1 40384
spec 37977 39739 37979
+ 39739 51
+ 1 40387
+ 563 51
+ 5 40389
= 40390 8
= 39810 40147
spec 15 39739 4718
spec 40392 51 40393
refl 40388
law 40395
subst 40391 40387 40384 40394 40396
spec 39983 51 39984
subst 40383 40388 40385 40397 40398
subst 40383 40385 40213 40386 40399
s 39943
= 1 40382
+ 39943 0
s 40403
+ 39947 0
s 40405
= 40406 193
add0 39943
law 40408
refl 40404
law 40410
subst 40407 40403 39943 40409 40411
addS 39943 0
law 40413
subst 40383 40404 40401 40412 40414
refl 40381
law 40416
subst 40402 40381 40401 40415 40417
= 39745 193
= 39744 1
* 456 1
* 14999 5
= 40422 1
+ 55 39739
+ 238 563
= 40425 40147
refl 40424
law 40427
subst 40426 55 1 31357 40428
spec 29623 1 40122
subst 40423 40424 39943 40429 40430
= 39744 64
refl 40375
law 40433
subst 40432 193 456 11331 40434
subst 40420 40421 39943 40431 40435
refl 40376
law 40437
subst 40419 40375 39943 40436 40438
subst 40380 40401 40381 40418 40439
subst 40380 40381 40213 40400 40440
refl 40377
law 40442
subst 40379 40376 40213 40441 40443
* 1 39745
= 39746 40445
s 193
= 11073 1
+ 456 51
+ 14999 51
= 40450 1
+ 51 11309
+ 51 11312
= 40453 456
refl 40452
law 40455
subst 40454 11309 456 11311 40456
spec 15002 51 39037
subst 40451 40452 40212 40457 40458
s 456
= 1 40450
+ 456 0
s 40462
+ 14999 0
s 40464
= 40465 193
add0 456
law 40467
refl 40463
law 40469
subst 40466 40462 456 40468 40470
addS 456 0
law 40472
subst 40451 40463 40460 40471 40473
refl 40449
law 40475
subst 40461 40449 40460 40474 40476
= 11073 193
refl 40447
law 40479
subst 40478 193 456 11331 40480
subst 40448 40460 40449 40477 40481
subst 40448 40449 40212 40459 40482
* 40447 40376
refl 40484
law 40485
subst 40446 40447 40212 40483 40486
subst 39747 40377 40214 40444 40487
subst 39747 40214 39755 40374 40488
subst 39747 39755 39758 40211 40489
subst 39742 193 5 39743 40490
mp 39735 39736 40491
intro 40492
mp 39732 4718 40493
intro 40494
gen 40495
mp 196 39726 40496
intro 40497
dne 40498
intro 40499
gen 40500
mp 571 39724 40501
intro 40502
spec 27449 1 27450
mp 469 40504 4718
mp 25299 40505 25485
intro 40506
mp 192 25497 40507
intro 40508
gen 40509
mp 562 40503 40510
intro 40511
imp 549 89
all 40513
= 35343 17
imp 40515 89
all 40516
imp 40517 89
imp 40518 89
imp 834 40519
imp 40520 89
imp 40521 89
all 40522
imp 40523 89
* 193 5
spec 539 40525 4718
spec 40524 17 40526
imp 842 89
all 40528
imp 40529 89
spec 40528 1 4718
imp 35350 842
* 604 1
+ 40533 5
= 40534 375
imp 40535 89
all 40536
imp 40537 89
imp 40538 89
imp 24056 40539
imp 40540 89
imp 40541 24065
all 40542
= 542 337
imp 40544 89
all 40545
imp 40546 89
imp 40547 89
imp 263 40548
imp 40549 89
imp 40550 24938
all 40551
all 40552
spec 553 112 4718
spec 40553 17 40554
spec 40543 5 40555
spec 40532 1 40556
mp 549 40557 4718
mp 272 40531 40558
intro 40559
mp 40530 4718 40560
intro 40561
gen 40562
mp 40514 40527 40563
intro 40564
dne 40565
gen 40566
gen 40567
gen 40568
mp 560 40512 40569
intro 40570
mp 548 4718 35473
intro 40572
dne 40573
mp 263 4718 40574
mp 546 4718 4718
intro 40576
intro 40577
mp 548 4718 40578
intro 40579
dne 40580
spec 687 1 4718
= 1 35486
subst 40583 542 127 4718 35494
subst 19020 542 265 35495 40584
mp 266 40582 40585
intro 40586
mp 689 4718 40587
intro 40588
gen 40589
mp 545 40581 40590
intro 40591
dne 40592
mp 269 40575 40593
intro 40594
intro 40595
gen 40596
gen 40597
gen 40598
gen 40599
mp 554 40571 40600
intro 40601
= 528 168
imp 40603 89
all 40604
imp 40605 89
imp 40606 89
imp 526 40607
imp 40608 89
imp 40609 89
all 40610
imp 40611 89
imp 538 40612
all 40613
= 7 168
imp 40615 89
all 40616
imp 40617 89
+ 1403 5
= 40619 0
imp 40620 89
all 40621
imp 40622 89
imp 40623 89
imp 40618 40624
imp 40625 89
imp 40626 89
all 40627
imp 40628 89
ind 538
+ 58 0
= 40631 0
imp 40632 89
all 40633
imp 40634 89
imp 40635 89
imp 460 40636
imp 40637 89
spec 40627 0 4718
mp 460 4718 38987
* 193 0
+ 40641 0
= 40642 0
spec 40633 0 4718
* 6 0
+ 40645 0
= 40646 1
mul0 193
law 40648
add0 40641
law 40650
subst 40647 40641 0 40649 40651
mp 40643 40644 40652
intro 40653
mp 40635 40640 40654
intro 40655
mp 40638 40639 40656
intro 40657
mp 40629 40630 40658
+ 789 5
= 40660 373
imp 40661 89
all 40662
imp 40663 89
imp 40664 89
imp 27034 40665
imp 40666 89
imp 40667 89
all 40668
imp 40669 89
mp 532 4718 4718
intro 40671
intro 40672
mp 534 4718 40673
intro 40674
dne 40675
+ 28437 5
= 40677 335
imp 40678 89
all 40679
imp 40680 89
imp 40681 89
imp 3066 40682
imp 40683 89
imp 40684 89
all 40685
imp 40686 89
= 6 373
imp 40688 89
= 11240 335
imp 40690 89
all 40691
imp 40692 89
+ 789 168
= 40694 373
imp 40695 89
all 40696
imp 40697 89
imp 40698 89
imp 40693 40699
imp 40700 89
spec 40685 6 4718
imp 39016 89
imp 40703 26220
imp 22691 40704
spec 210 6 4718
spec 40705 373 40706
mp 34835 40707 4718
mp 40689 40708 4718
mp 40693 4718 40709
+ 527 6
= 40711 168
spec 40696 1 4718
+ 786 168
= 40714 1
s 528
s 35516
= 40717 193
refl 40716
law 40719
subst 40718 528 17 4718 40720
addS 527 5
law 40722
subst 40715 40716 168 40721 40723
mp 40712 40713 40724
intro 40725
mp 40698 40710 40726
intro 40727
mp 40701 40702 40728
intro 40729
mp 40687 4718 40730
intro 40731
+ 789 0
= 40733 373
imp 40734 89
all 40735
imp 40736 89
imp 40737 89
imp 28302 40738
imp 40739 89
spec 40685 0 4718
spec 460 112 4718
mp 28302 4718 40742
* 373 193
+ 40744 0
= 40745 168
spec 40735 193 4718
+ 35919 0
= 40748 1
+ 527 373
= 35764 1
+ 64 1
+ 64 168
= 40752 40753
= 1 335
= 1 168
refl 6
law 40757
subst 40756 6 373 4718 40758
refl 373
law 40760
subst 40755 373 6 40759 40761
+ 58 6
refl 40763
law 40764
subst 40754 6 373 40762 40765
subst 40751 40711 168 40724 40766
mulS 373 1
law 40768
add0 40744
law 40770
subst 40749 40744 40750 40769 40771
subst 40749 40750 168 40767 40772
mp 40746 40747 40773
intro 40774
mp 40737 40743 40775
intro 40776
mp 40740 40741 40777
intro 40778
mp 40687 4718 40779
intro 40780
mp 40689 40732 40781
intro 40782
dne 40783
mp 40687 4718 40784
intro 40785
gen 40786
mp 531 40676 40787
intro 40788
dne 40789
intro 40790
mp 534 4718 35655
intro 40792
dne 40793
mp 526 40791 40794
mp 40670 4718 40795
intro 40796
gen 40797
mp 537 4718 40798
intro 40799
dne 40800
intro 40801
gen 40802
mp 40614 40659 40803
gen 40804
mp 540 40602 40805
intro 40806
imp 26225 508
imp 469 40808
all 40809
imp 40810 512
imp 40811 89
imp 40812 89
imp 469 40813
imp 40814 89
imp 40815 89
all 40816
imp 40817 89
imp 520 40818
all 40819
imp 11211 508
imp 469 40821
all 40822
imp 40823 200
imp 40824 89
imp 40825 89
imp 469 40826
imp 40827 89
imp 40828 89
all 40829
imp 40830 89
ind 520
= 59 168
imp 40833 89
all 40834
imp 40835 89
imp 11211 40836
imp 469 40837
all 40838
imp 102 89
imp 40839 40840
imp 40841 89
imp 40842 89
imp 460 40843
imp 40844 89
spec 40829 193 4718
spec 181 0 4718
imp 108 469
imp 465 40848
all 40849
spec 125 51 4718
spec 40850 1 40851
spec 40849 0 40852
mp 469 40853 4718
mp 11211 40854 4718
mp 11157 40847 40855
intro 40856
dne 40857
intro 40858
intro 40859
gen 40860
mp 40839 4718 40861
mp 102 40862 35325
intro 40863
mp 40842 40640 40864
intro 40865
mp 40845 40846 40866
intro 40867
mp 40831 40832 40868
= 8 335
imp 40870 89
all 40871
imp 40872 89
imp 40873 508
imp 469 40874
all 40875
imp 853 89
imp 40876 40877
imp 40878 89
imp 40879 89
imp 469 40880
imp 40881 89
imp 40882 89
all 40883
imp 40884 89
* 5 168
= 456 40886
imp 40887 89
all 40888
imp 40889 89
* 17 373
= 59 40891
imp 40892 89
all 40893
imp 40894 89
imp 26225 40895
imp 469 40896
all 40897
= 113 40886
imp 40899 89
all 40900
imp 40901 89
imp 40902 89
imp 40898 40903
imp 40904 89
imp 40905 89
imp 40890 40906
imp 40907 89
spec 40883 40189 4718
spec 476 1 4718
spec 475 6 40910
mp 469 40911 4718
spec 460 5 4718
mp 11249 40912 40913
mp 40890 4718 40914
imp 40756 89
= 70 112
imp 40917 89
all 40918
imp 40919 89
= 70 148
imp 40921 89
all 40922
imp 40923 89
imp 40920 40924
spec 489 1 4718
spec 488 5 40926
spec 40925 168 40927
imp 587 639
imp 469 40929
spec 40930 1 4718
mp 469 40931 4718
spec 491 17 24559
spec 209 168 24557
mp 26225 40934 4718
mp 40916 40935 4718
mp 526 40933 40936
mp 504 40932 40937
mp 508 40928 40938
mp 40895 4718 40939
intro 40940
= 64 40886
spec 40893 5 4718
= 18959 40891
subst 4597 1 168 4718 8527
* 1 373
= 527 40946
spec 66 168 4718
spec 40947 5 40948
subst 40944 168 1 40945 40949
mp 40942 40943 40950
intro 40951
mp 40895 4718 40952
intro 40953
mp 40916 40941 40954
intro 40955
dne 40956
intro 40957
intro 40958
gen 40959
mp 40898 4718 40960
= 8 40886
imp 40962 89
all 40963
imp 40964 89
spec 34643 1 34644
spec 36153 40189 40966
mp 121 40967 4718
spec 499 1 4718
spec 498 6 40969
mp 11249 40970 40913
mp 40965 40968 40971
mp 40902 40961 40972
intro 40973
mp 40905 40915 40974
intro 40975
mp 40908 40909 40976
intro 40977
intro 40978
mp 121 4718 4718
intro 40980
intro 40981
mp 513 4718 40982
intro 40983
dne 40984
mp 121 40979 40985
intro 40986
mp 511 4718 4718
intro 40988
intro 40989
mp 513 4718 40990
intro 40991
dne 40992
mp 511 40987 40993
intro 40994
mp 514 4718 4718
intro 40996
intro 40997
mp 516 4718 40998
intro 40999
dne 41000
mp 514 40995 41001
intro 41002
mp 516 4718 34796
intro 41004
dne 41005
mp 469 41003 41006
intro 41007
mp 517 41008 4718
mp 40885 4718 41009
intro 41010
gen 41011
mp 519 4718 41012
intro 41013
dne 41014
intro 41015
gen 41016
mp 40820 40869 41017
gen 41018
mp 522 40807 41019
intro 41020
+ 36628 1
= 41022 69
imp 41023 89
all 41024
imp 41025 89
= 25 36628
imp 41027 89
all 41028
imp 41029 89
= 113 37382
imp 41031 89
all 41032
imp 41033 89
+ 37382 1
= 41035 5
imp 41036 89
all 41037
imp 41038 89
imp 41039 121
imp 41034 41040
spec 36154 27405 36155
spec 41041 59 41042
= 5 27405
spec 36008 27405 36009
= 1 36628
refl 27405
law 41047
subst 41046 27405 5 36646 41048
mp 41044 41045 41049
mp 41030 41043 41050
= 41035 148
imp 41052 89
all 41053
imp 41054 89
imp 469 41055
imp 13652 41056
= 147 20929
imp 41058 89
all 41059
imp 41060 89
imp 108 41061
imp 13707 41062
all 41063
= 2098 112
imp 41065 89
all 41066
imp 41067 89
+ 20931 1
= 41069 148
imp 41070 89
all 41071
imp 41072 89
imp 108 41073
imp 41068 41074
all 41075
all 41076
spec 157 5 4718
spec 41077 5 41078
spec 41064 51 41079
spec 41057 1 41080
mp 4364 41081 34829
mp 469 41082 4718
mp 41026 41051 41083
intro 41084
gen 41085
gen 41086
mp 500 41021 41087
intro 41088
+ 14204 1
= 41090 11312
imp 41091 89
all 41092
imp 41093 89
= 9413 18
imp 41095 89
all 41096
imp 41097 89
imp 41098 36151
all 41099
spec 166 5 4718
spec 41100 1 41101
spec 164 51 41102
= 169 11312
imp 41104 89
all 41105
imp 41106 89
= 41090 168
imp 41108 89
all 41109
imp 41110 89
+ 14209 1
= 41112 373
imp 41113 89
all 41114
imp 41115 89
= 41112 5
imp 41117 89
all 41118
imp 41119 89
imp 22691 41120
imp 41116 41121
+ 14976 1
= 41123 17
imp 41124 89
all 41125
imp 41126 89
= 41123 5
imp 41128 89
all 41129
imp 41130 89
imp 108 41131
imp 41127 41132
all 41133
spec 125 11312 4718
spec 41134 6 41135
spec 41122 11309 41136
= 11312 6
imp 39019 41120
spec 110 11312 4718
spec 41139 6 41140
subst 40756 6 14999 39030 40758
subst 39019 14999 6 41142 39017
mp 41138 41141 41143
mp 41111 41137 41144
= 7 11312
imp 41146 89
all 41147
imp 41148 89
= 374 168
imp 41150 89
all 41151
imp 41152 89
imp 186 22691
imp 41153 41154
spec 32727 193 32728
spec 41155 11309 41156
mp 173 41157 4718
= 193 11309
imp 11308 186
spec 110 193 4718
spec 41160 11309 41161
subst 11313 11309 456 11311 11329
subst 11308 456 11309 41163 11331
mp 41159 41162 41164
mp 41149 41158 41165
mp 41107 41145 41166
mp 41094 41103 41167
intro 41168
gen 41169
gen 41170
mp 493 41089 41171
intro 41172
= 4035 572
imp 41174 89
all 41175
imp 41176 89
* 112 64
= 41178 69
spec 41175 64 4718
* 127 18936
= 41181 1
* 478 5
* 20929 17
= 41184 18959
refl 41183
law 41186
subst 41185 478 17 4718 41187
= 1 41184
spec 30665 1 30666
spec 37426 5 41190
subst 41189 41183 41178 41191 41187
subst 41182 41183 69 41188 41192
mp 41179 41180 41193
intro 41194
mp 41177 4718 41195
intro 41196
gen 41197
mp 481 4718 41198
intro 41199
dne 41200
intro 41201
gen 41202
gen 41203
gen 41204
mp 490 41173 41205
intro 41206
+ 38583 1
= 41208 69
imp 41209 89
all 41210
imp 41211 89
= 456 38583
imp 41213 89
all 41214
imp 41215 89
= 41208 5
imp 41217 89
all 41218
imp 41219 89
imp 41220 469
imp 41216 41221
spec 40850 38583 40851
spec 41222 59 41223
= 51 38583
= 51 1
imp 41226 469
spec 110 51 4718
spec 41227 38583 41228
= 1 38583
refl 38583
law 41231
subst 41230 38583 51 38598 41232
mp 41225 41229 41233
mp 41216 41224 41234
= 41208 148
imp 41236 89
all 41237
imp 41238 89
imp 469 41239
imp 716 41240
= 36211 20929
imp 41242 89
all 41243
imp 41244 89
imp 108 41245
imp 583 41246
all 41247
spec 36226 5 36227
spec 41248 51 41249
spec 41241 1 41250
mp 465 41251 4718
mp 469 41252 4718
mp 41212 41235 41253
intro 41254
intro 41255
gen 41256
gen 41257
mp 477 41207 41258
intro 41259
imp 97 460
spec 175 0 4718
spec 41261 1 41262
mp 97 41263 25235
gen 41264
mp 461 41260 41265
intro 41266
= 51 245
imp 41268 89
all 41269
imp 41270 89
imp 41271 89
imp 243 41272
imp 41273 89
= 51 265
imp 41275 89
all 41276
imp 41277 89
imp 41278 89
imp 263 41279
imp 41280 89
= 51 284
imp 41282 89
all 41283
imp 41284 89
imp 41285 89
imp 282 41286
imp 41287 89
imp 41281 41288
imp 440 41289
all 41290
all 41291
imp 41274 89
imp 41292 41293
imp 41294 89
imp 41295 89
imp 41274 41296
imp 41297 89
imp 41298 89
all 41299
imp 41300 89
spec 453 51 4718
s 38583
= 237 41303
imp 41304 89
all 41305
imp 41306 89
* 1 41303
+ 41308 51
= 51 41309
imp 41310 89
all 41311
imp 41312 89
imp 41313 89
imp 41307 41314
imp 41315 89
* 168 51
s 41317
= 7 41318
imp 41319 89
all 41320
imp 41321 89
* 1 41318
+ 41323 5
= 51 41324
imp 41325 89
all 41326
imp 41327 89
imp 41328 89
imp 41322 41329
imp 41330 89
* 276 51
s 41332
= 275 41333
imp 41334 89
all 41335
imp 41336 89
* 1 41333
+ 41338 273
= 51 41339
imp 41340 89
all 41341
imp 41342 89
imp 41343 89
imp 41337 41344
imp 41345 89
imp 41331 41346
imp 440 41347
all 41348
all 41349
imp 41316 89
imp 41350 41351
imp 41352 89
imp 41353 89
imp 41316 41354
imp 41355 89
spec 41299 51 4718
+ 236 0
= 41358 41303
spec 41305 0 4718
= 41358 1
+ 51 51
= 1 41303
= 41303 1
= 1 41362
= 41362 1
+ 51 0
s 41367
= 41368 193
refl 41368
law 41370
subst 41369 41367 51 27042 41371
addS 51 0
law 41373
subst 41366 41368 236 41372 41374
refl 41362
law 41376
subst 41365 41362 236 41375 41377
= 41303 193
refl 41303
law 41380
subst 41379 38583 51 38598 41381
subst 41364 236 41362 41378 41382
subst 41363 41303 41362 41383 41381
+ 41362 0
add0 41362
law 41386
= 41358 11315
refl 41358
law 41389
subst 41388 236 41362 41378 41390
subst 41361 41385 41362 41387 41391
subst 41361 41362 41303 41384 41392
mp 41359 41360 41393
intro 41394
mp 41307 4718 41395
* 0 41303
+ 41397 51
= 51 41398
spec 41311 0 4718
= 1 41398
= 41398 1
+ 0 51
spec 3 51 4718
= 41398 11309
= 41397 1
* 0 41362
spec 49 41362 4718
= 41397 48
refl 41397
law 41410
subst 41409 41303 41362 41383 41411
subst 41406 41407 0 41408 41412
refl 41398
law 41414
subst 41405 41397 0 41413 41415
subst 41402 41403 51 41404 41416
subst 41401 41398 51 41417 41415
mp 41399 41400 41418
intro 41419
mp 41313 41396 41420
intro 41421
mp 41316 4718 41422
mp 41350 4718 34879
mp 41316 41424 41422
intro 41425
mp 41353 41423 41426
intro 41427
mp 41356 41357 41428
intro 41429
mp 41301 41302 41430
intro 41431
mp 455 41267 41432
intro 41433
mp 232 4718 25329
spec 32727 1 32728
spec 22693 5 41436
mp 186 41437 4718
mp 204 41438 4718
mp 4359 34865 41439
intro 41440
dne 41441
intro 41442
mp 430 41435 41443
intro 41444
intro 41445
gen 41446
gen 41447
mp 436 41434 41448
intro 41449
imp 117 89
= 221 220
* 112 193
= 220 41453
imp 41454 26265
imp 1770 41455
= 41453 221
= 112 5
imp 41457 41458
imp 36151 41459
all 41460
spec 226 5 4718
spec 41461 17 41462
spec 41456 1 41463
imp 40877 587
spec 206 17 4718
spec 41465 5 41466
mp 41451 41467 4718
mp 598 41464 41468
* 112 6
= 1 41470
refl 220
law 41472
subst 41471 220 221 4718 41473
mp 41452 41469 41474
subst 8303 5 17 41475 8394
mp 37 4718 41476
intro 41477
= 41453 220
imp 41479 13403
imp 132 41480
* 127 193
= 41482 221
= 127 5
imp 41483 41484
imp 34640 41485
all 41486
spec 226 17 4718
spec 41487 5 41488
spec 41481 1 41489
mp 117 41490 4718
mp 222 41491 4718
mp 37 4718 41492
intro 41493
mp 41451 41478 41494
intro 41495
dne 41496
intro 41497
gen 41498
gen 41499
gen 41500
mp 230 41450 41501
intro 41502
= 40189 0
= 127 128
= 1 15049
refl 14214
law 41507
subst 41506 14214 112 15053 41508
subst 41505 0 1 25485 41509
subst 13404 113 17 4718 41510
intro 41511
= 40752 0
= 30924 0
imp 41514 191
spec 218 64 4718
spec 41515 1 41516
+ 18936 5
= 41518 1
= 1 40886
mulS 1 5
law 41521
refl 40189
law 41523
subst 41520 40189 40752 41522 41524
subst 41519 40189 0 4718 41525
mp 41513 41517 41526
mp 191 41512 41527
intro 41528
+ 41470 40189
+ 41470 0
= 41530 41531
+ 1 40886
= 41533 11315
= 40886 0
imp 41534 41535
+ 1 40891
= 41537 13
= 40891 5
imp 41538 41539
all 41540
spec 46 40189 4718
spec 41541 0 41542
spec 41536 41470 41543
* 127 168
+ 41545 40886
= 41546 1
* 113 6
* 9412 168
= 41549 1
* 17 6
* 112 168
= 41552 1
+ 41545 0
= 1 41554
add0 41470
law 41556
refl 41531
law 41558
subst 41555 41531 41470 41557 41559
= 1 41545
refl 41470
law 41562
subst 41561 41470 41551 4718 41563
subst 41553 41470 41531 41560 41564
* 1 168
= 41549 41566
refl 41548
law 41568
subst 41567 113 17 4718 41569
subst 41550 41551 41531 41565 41570
+ 30173 112
+ 64 41572
+ 1 41573
= 1 41549
* 14205 14999
+ 5 127
* 41577 14201
= 41578 1
+ 1 64
+ 41580 41572
+ 39241 1
+ 5 30924
= 41582 41583
spec 22 64 36576
spec 41584 41572 41585
* 1 14999
* 112 14999
+ 41587 41588
* 5 14201
* 127 14201
+ 41590 41591
= 41592 1
+ 41580 41588
+ 39241 41591
= 41595 41582
= 41591 1
+ 112 30173
spec 14980 30173 14981
+ 37382 148
* 127 51
+ 41601 146
= 41602 1
+ 112 148
+ 127 146
= 41605 128
refl 41604
law 41607
subst 41606 148 30173 37882 41608
= 41602 39533
spec 53 112 4718
refl 41600
law 41612
subst 41610 37382 112 41611 41613
subst 41603 41604 41598 41609 41614
* 127 456
+ 41601 4035
= 41616 41617
spec 39319 51 39320
spec 41618 5 41619
subst 41597 41600 41598 41615 41620
subst 41597 41598 41572 41599 41621
refl 41594
law 41623
subst 41596 41588 41572 41622 41624
+ 1 41591
= 41592 41626
= 41590 1
+ 52 64
+ 27405 18936
+ 1 18936
= 41630 41631
refl 41629
law 41633
subst 41632 52 1 27408 41634
spec 36688 5 36689
subst 41628 41629 41580 41635 41636
refl 41589
law 41638
subst 41627 41587 41580 41637 41639
subst 41593 41594 41581 41625 41640
* 41577 1
+ 59 4035
= 41642 41643
spec 79 112 36699
spec 41644 14999 41645
subst 41579 41589 41581 41641 41646
subst 41579 41581 41574 41586 41647
* 14205 6
* 41577 168
= 41650 41642
refl 41649
law 41652
subst 41651 6 14999 39030 41653
spec 14980 1 14981
subst 41567 113 14205 41655 41569
subst 41550 41649 41576 41654 41656
subst 41550 41576 41574 41648 41657
subst 41575 41548 41574 41658 41569
+ 41572 41580
+ 30215 127
+ 41661 39241
= 41662 1
+ 64 112
+ 1 41664
+ 30173 41665
+ 18936 127
+ 5 41667
+ 30215 41668
= 41669 1
+ 30173 41664
+ 1 41671
+ 30215 41667
+ 5 41673
= 41674 8
+ 30215 30924
+ 18936 38461
= 41676 41677
spec 39426 64 39427
spec 41678 112 41679
refl 41672
law 41681
subst 41675 41671 41573 41680 41682
spec 39426 1 39427
spec 38463 41664 41684
subst 41670 41672 41574 41683 41685
+ 112 41580
+ 30173 41687
+ 127 39241
+ 30215 41689
= 41690 38461
= 41689 1
+ 112 64
+ 1 41693
+ 127 18936
+ 5 41695
= 41696 8
spec 14980 64 14981
refl 41694
law 41699
subst 41697 41693 41664 41698 41700
spec 14970 64 37009
subst 41692 41694 41665 41701 41702
refl 41688
law 41704
subst 41691 41687 41665 41703 41705
+ 41661 1
+ 30215 128
= 41707 41708
+ 30175 5
+ 41710 1
= 41711 39422
all 41712
spec 23 30173 4718
spec 41713 112 41714
spec 41709 41580 41715
subst 41663 41688 41666 41706 41716
subst 41663 41666 41574 41686 41717
+ 41572 40189
+ 41661 40886
= 41720 41707
= 40886 1
= 40886 59
subst 41723 6 14999 39030 41524
subst 41722 41587 41580 41637 41724
refl 41719
law 41726
subst 41721 40189 41580 41725 41727
= 41546 41533
= 41545 1
= 41545 4035
subst 41731 6 14999 39030 41563
subst 41730 41588 41572 41622 41732
refl 41530
law 41734
subst 41729 41470 41572 41733 41735
subst 41547 41719 41660 41728 41736
subst 41547 41660 41574 41718 41737
subst 41547 41574 41548 41659 41738
subst 41547 41548 41531 41571 41739
mp 41532 41544 41740
mp 41504 41529 41741
mp 13403 4718 41742
intro 41743
gen 41744
mp 116 4718 41745
intro 41746
dne 41747
intro 41748
intro 41749
gen 41750
gen 41751
gen 41752
mp 227 41503 41753
intro 41754
+ 5 193
= 41756 0
imp 41757 11079
imp 217 41758
all 41759
= 11315 0
imp 41761 231
ind 217
mp 41762 41763 25329
= 9 0
nz 8
law 41766
= 2202 1
+ 17 6
= 1 41769
addS 5 1
law 41771
refl 41756
law 41773
subst 41770 41756 9 41772 41774
subst 41768 41756 0 4718 41775
mp 41765 41767 41776
intro 41777
dne 41778
intro 41779
intro 41780
gen 41781
mp 41760 41764 41782
gen 41783
mp 219 41755 41784
intro 41785
spec 33903 1 33904
mp 108 41787 4718
mp 187 41788 4718
mp 186 41437 41789
mp 204 41790 4718
mp 4359 34865 41791
intro 41792
dne 41793
intro 41794
intro 41795
gen 41796
gen 41797
mp 215 41786 41798
intro 41799
spec 1763 1 4718
= 26358 1
= 1 133
refl 135
law 41804
subst 41803 135 17 4718 41805
subst 16376 17 135 41806 16519
= 26358 128
+ 51 14205
+ 112 193
+ 127 6
= 1 41811
= 41811 1
+ 127 14999
= 41814 1
+ 51 9412
= 41816 456
refl 14967
law 41818
subst 41817 113 14205 41655 41819
spec 15084 1 15090
subst 41815 14967 41809 41820 41821
= 41811 128
refl 41810
law 41824
subst 41823 193 456 11331 41825
subst 41813 14966 41809 41822 41826
subst 41812 41810 41809 41827 41825
+ 4513 1
+ 11363 5
= 41830 1
spec 15041 1 15042
subst 41831 14967 41809 41820 41832
= 26358 13
refl 374
law 41835
subst 41834 373 4513 15063 41836
subst 41802 41829 41809 41833 41837
subst 41802 41809 41810 41828 41838
subst 41808 193 5 39743 41839
subst 41802 135 17 41807 41840
mp 1728 41801 41841
intro 41842
mp 1765 4718 41843
intro 41844
gen 41845
mp 196 25498 41846
intro 41847
dne 41848
mp 1731 4718 41849
intro 41850
= 112 113
= 1 14214
refl 14212
law 41854
subst 41853 14212 17 14218 41855
subst 41852 0 1 25485 41856
subst 4151 25 5 4718 41857
mp 37 4718 41858
intro 41859
dne 41860
mp 1731 4718 41861
intro 41862
mp 192 41851 41863
intro 41864
dne 41865
mp 1731 4718 41866
intro 41867
gen 41868
mp 107 4718 41869
intro 41870
dne 41871
intro 41872
intro 41873
gen 41874
gen 41875
mp 211 41800 41876
intro 41877
imp 1314 26193
all 41879
imp 206 41880
all 41881
imp 97 89
imp 41883 11211
all 41884
ind 206
mp 97 4718 25235
intro 41887
dne 41888
intro 41889
gen 41890
mp 41885 41886 41891
spec 175 1 4718
spec 174 17 41893
spec 41465 1 4718
= 336 6
imp 41896 89
all 41897
imp 41898 89
imp 853 41899
spec 175 17 4718
spec 41900 1 41901
mp 121 41902 4718
subst 22269 193 5 39743 41903
mp 1731 4718 41904
intro 41905
mp 512 41895 41906
mp 504 41894 41907
subst 40873 193 5 39743 41908
mp 25384 4718 41909
intro 41910
gen 41911
mp 196 25498 41912
intro 41913
dne 41914
mp 26193 4718 41915
intro 41916
spec 97 6 4718
subst 26225 0 1 25485 41918
mp 26193 4718 41919
intro 41920
mp 192 41917 41921
intro 41922
dne 41923
intro 41924
gen 41925
intro 41926
gen 41927
mp 41882 41892 41928
mp 207 41878 41929
intro 41930
imp 11079 89
= 6 193
imp 41933 89
all 41934
imp 41935 89
imp 41932 41936
imp 198 41937
all 41938
imp 231 89
= 0 193
imp 41941 89
all 41942
imp 41943 89
imp 41940 41944
ind 198
mp 231 4718 25328
intro 41947
dne 41948
intro 41949
mp 41945 41946 41950
= 193 193
spec 41934 1 4718
mp 41952 41953 11333
intro 41954
intro 41955
intro 41956
gen 41957
mp 41939 41951 41958
mp 199 41931 41959
intro 41960
spec 110 1 4718
spec 109 5 41962
subst 8303 5 1 4718 8394
mp 4597 41963 41964
mp 204 41438 41965
mp 4359 34865 41966
intro 41967
intro 41968
gen 41969
gen 41970
mp 190 41961 41971
intro 41972
nz 1
law 41974
= 41756 11317
+ 1 6
= 41977 11315
= 6 0
imp 41978 41979
+ 1 168
= 41981 13
= 168 5
imp 41982 41983
all 41984
spec 46 193 4718
spec 41985 0 41986
spec 41980 5 41987
= 41769 1
= 1 14212
refl 11317
law 41991
subst 41990 11317 5 27400 41992
subst 39001 5 11317 41993 4718
+ 17 14999
= 41995 1
+ 17 456
= 41997 39010
spec 36851 51 36852
spec 41998 1 41999
subst 41996 15001 38998 39008 42000
= 41769 25
subst 42002 193 456 11331 41774
subst 41989 37976 38998 42001 42003
subst 41989 38998 7 39035 42004
subst 41989 7 11317 41994 42005
mp 41976 41988 42006
mp 11079 41975 42007
mp 89 4718 42008
intro 42009
gen 42010
mp 179 4718 42011
intro 42012
dne 42013
intro 42014
gen 42015
mp 182 41973 42016
intro 42017
spec 41151 1 4718
+ 373 5
= 42020 193
= 1 135
refl 25
law 42023
subst 42022 25 5 4718 42024
subst 8303 5 25 42025 8394
= 42020 1
+ 51 42
s 25
= 1 24388
= 24388 1
+ 42 51
+ 11505 51
= 42033 1
+ 1 14201
spec 37977 17 37979
+ 1 14204
+ 5 14209
= 42038 8
refl 42037
law 42040
subst 42039 14204 14201 14208 42041
+ 11505 1
= 42043 36849
spec 22 17 36576
spec 42044 51 42045
subst 42034 42037 42035 42042 42046
subst 42034 42035 42028 42036 42047
s 42
= 1 42033
+ 42 0
s 42051
+ 11505 0
s 42053
= 42054 193
add0 42
law 42056
refl 42052
law 42058
subst 42055 42051 42 42057 42059
addS 42 0
law 42061
subst 42034 42052 42049 42060 42062
refl 42032
law 42064
subst 42050 42032 42049 42063 42065
= 24388 193
spec 14206 1 14207
refl 42029
law 42069
subst 42067 25 42 42068 42070
subst 42031 42049 42032 42066 42071
subst 42031 42032 42028 42048 42072
subst 42030 42029 42028 42073 42070
+ 4513 5
= 42075 1
+ 51 135
= 42077 456
refl 39010
law 42079
subst 42078 25 42 42068 42080
= 41829 14967
spec 15003 17 15004
spec 42082 1 42083
subst 42076 39010 42028 42081 42084
= 42020 13
refl 169
law 42087
subst 42086 168 14201 14228 42088
subst 42027 39009 42028 42085 42089
subst 42027 42028 42029 42074 42090
subst 42021 25 5 42026 42091
mp 170 42019 42092
intro 42093
mp 41153 4718 42094
intro 42095
gen 42096
mp 107 4718 42097
intro 42098
dne 42099
intro 42100
gen 42101
gen 42102
mp 176 42018 42103
intro 42104
spec 130 1 4718
+ 113 5
= 42107 18
= 9413 113
= 9412 112
imp 42109 42110
= 34346 8
= 4721 5
imp 42112 42113
all 42114
spec 40 113 4718
spec 42115 17 42116
spec 42111 5 42117
+ 9412 17
= 42119 1
+ 1 11505
+ 133 5
= 1 42122
= 42122 1
+ 6014 5
= 42125 1
+ 5 14205
spec 32 112 36867
+ 17 9412
= 42129 25
refl 36849
law 42131
subst 42130 113 14205 41655 42132
+ 6014 1
+ 17 128
= 42134 42135
spec 36535 112 36536
spec 42136 1 42137
subst 42126 36849 42127 42133 42138
subst 42126 42127 42121 42128 42139
= 42122 13
spec 14980 5 14981
refl 159
law 42143
subst 42141 135 11505 42142 42144
subst 42124 42043 42121 42140 42145
subst 42123 159 42121 42146 42144
+ 14205 5
+ 41577 17
= 42149 1
+ 1 135
+ 5 133
= 42152 8
refl 42151
law 42154
subst 42153 135 11505 42142 42155
+ 41577 1
= 42157 14969
spec 22 112 36576
spec 42158 5 42159
subst 42150 42151 42121 42156 42160
= 42119 42
refl 42107
law 42163
subst 42162 113 14205 41655 42164
subst 42120 42148 42121 42161 42165
subst 42120 42121 159 42147 42166
subst 42120 159 18 4718 42167
mp 42108 42118 42168
mp 114 42106 42169
intro 42170
mp 132 4718 42171
intro 42172
gen 42173
mp 162 4718 42174
intro 42175
dne 42176
intro 42177
gen 42178
gen 42179
gen 42180
mp 167 42105 42181
intro 42182
+ 18882 1
= 42184 146
imp 42185 89
all 42186
imp 42187 89
+ 5991 1
= 42189 18882
imp 42190 89
all 42191
imp 42192 89
+ 30173 4035
+ 18882 42194
= 42195 146
spec 42191 42194 4718
+ 30215 64
+ 5991 42198
= 42199 16641
= 1 36433
refl 698
law 42202
subst 42201 698 127 4718 42203
subst 16254 127 698 42204 16256
* 36433 5
+ 30215 42206
+ 5991 42207
* 36433 1
= 42208 42209
= 1 9412
refl 113
law 42212
subst 42211 113 17 4718 42213
subst 16376 17 113 42214 16519
= 42208 1
+ 30173 30175
+ 19392 42217
+ 64 42218
* 698 113
* 36433 9412
= 1 42221
= 42221 1
+ 5 234
* 42224 14205
+ 17 375
* 42226 41577
= 42227 1
+ 64 30173
+ 19392 30175
+ 42229 42230
+ 18936 30215
+ 28154 9114
+ 42232 42233
= 42234 1
+ 30173 42230
+ 64 42236
+ 30215 42233
+ 18936 42238
= 42239 30924
+ 30215 36507
+ 28154 38461
= 42241 42242
spec 39426 19392 39427
spec 42243 30175 42244
refl 42237
law 42246
subst 42240 42236 42218 42245 42247
+ 42232 1
= 42249 41677
spec 31818 30173 31819
spec 42250 42230 42251
subst 42235 42237 42219 42248 42252
* 5 14205
* 234 14205
+ 42254 42255
* 17 41577
* 375 41577
+ 42257 42258
= 42259 1
+ 42229 42255
+ 42232 42258
= 42262 42249
= 42258 1
+ 17283 18882
= 5992 1
+ 19392 18882
+ 28154 5991
= 42268 36507
refl 42267
law 42270
subst 42269 18882 30175 30672 42271
+ 1 5991
= 5992 42273
refl 42265
law 42275
subst 42274 17283 19392 30716 42276
subst 42266 42267 42230 42272 42277
* 375 8
+ 4722 6028
= 42279 42280
spec 30789 1 30790
spec 42281 112 42282
subst 42264 42265 42230 42278 42283
refl 42261
law 42285
subst 42263 42255 42230 42284 42286
+ 1 42258
= 42259 42288
= 42257 1
+ 59 30173
+ 69 30215
= 42292 39263
refl 42291
law 42294
subst 42293 59 64 18984 42295
spec 72 112 31341
subst 42290 42291 42229 42296 42297
refl 42256
law 42299
subst 42289 42254 42229 42298 42300
subst 42260 42261 42231 42287 42301
* 42226 1
+ 70 6028
= 42303 42304
spec 30967 234 30968
spec 42305 14205 42306
subst 42228 42256 42231 42302 42307
subst 42228 42231 42219 42253 42308
* 42224 113
* 42226 9412
= 42311 42303
refl 42310
law 42313
subst 42312 113 14205 41655 42314
* 1 9412
= 42221 42316
spec 29383 5 29384
refl 42220
law 42319
subst 42317 698 42224 42318 42320
subst 42223 42310 42225 42315 42321
subst 42223 42225 42219 42309 42322
subst 42222 42220 42219 42323 42320
+ 19392 30173
+ 64 42325
+ 30175 42326
+ 28154 30215
+ 18936 42328
+ 9114 42329
= 42330 1
+ 30175 42325
+ 64 42332
+ 9114 42328
+ 18936 42334
= 42335 30924
= 42334 1
+ 30175 30173
+ 19392 42338
+ 9114 30215
+ 28154 42340
= 42341 36507
+ 9114 1
+ 1 9114
= 42343 42344
spec 15 30175 4718
spec 42345 30173 42346
refl 42339
law 42348
subst 42342 42338 42217 42347 42349
+ 9114 36507
+ 28154 42343
= 42351 42352
+ 9126 8
+ 5 9225
= 42354 42355
all 42356
spec 34 30175 4718
spec 42357 19392 42358
spec 42353 30173 42359
subst 42337 42339 42218 42350 42360
refl 42333
law 42362
subst 42336 42332 42218 42361 42363
+ 9114 30924
+ 18936 42343
= 42365 42366
spec 42357 64 42358
spec 42367 42325 42368
subst 42331 42333 42219 42364 42369
* 698 1
+ 30173 42371
+ 30175 42372
+ 9114 42207
= 42374 42343
= 42207 1
+ 64 19392
+ 30173 42377
+ 18936 28154
+ 30215 42379
= 42380 1
+ 30173 19392
+ 64 42382
+ 30215 28154
+ 18936 42384
= 42385 30924
spec 39264 19392 39265
refl 42383
law 42388
subst 42386 42382 42325 42387 42389
spec 41678 19392 41679
subst 42381 42383 42326 42390 42391
= 42207 38461
= 42206 1
* 42224 1
* 42226 5
= 42396 1
+ 59 17283
+ 69 4722
= 42399 1
+ 64 17283
+ 18936 4722
= 42402 30924
refl 42401
law 42404
subst 42403 17283 19392 30716 42405
= 42399 31355
refl 42398
law 42408
subst 42407 59 64 18984 42409
subst 42400 42401 42377 42406 42410
spec 42305 1 42306
subst 42397 42398 42377 42411 42412
= 42206 64
refl 42371
law 42415
subst 42414 698 42224 42318 42416
subst 42394 42395 42377 42413 42417
refl 42372
law 42419
subst 42393 42371 42377 42418 42420
subst 42376 42378 42326 42392 42421
refl 42373
law 42423
subst 42375 42372 42326 42422 42424
+ 1 42207
= 42208 42426
+ 18882 42372
refl 42428
law 42429
subst 42427 18882 30175 30672 42430
subst 42216 42373 42327 42425 42431
subst 42216 42327 42219 42370 42432
subst 42216 42219 42220 42324 42433
subst 42210 113 17 42215 42434
subst 42200 698 127 42205 42435
mp 42196 42197 42436
intro 42437
mp 42193 4718 42438
intro 42439
gen 42440
mp 116 4718 42441
intro 42442
dne 42443
mp 42188 4718 42444
intro 42445
gen 42446
mp 131 4718 42447
intro 42448
dne 42449
intro 42450
intro 42451
gen 42452
gen 42453
gen 42454
gen 42455
mp 158 42183 42456
intro 42457
+ 1033 1
= 42459 133
imp 42460 89
all 42461
imp 42462 89
+ 25845 1
= 42464 1033
imp 42465 89
all 42466
imp 42467 89
+ 1033 8
= 42469 133
spec 42466 8 4718
+ 25845 18
= 42472 14205
+ 36433 1
= 42472 42474
= 42472 1
+ 5 5996
+ 1 42477
+ 698 113
+ 36433 9412
= 1 42480
= 42480 1
+ 42224 14205
+ 42226 41577
= 42484 1
+ 1 5996
+ 5 42486
spec 32 5996 36867
+ 234 14205
+ 5 42489
+ 375 41577
+ 17 42491
= 42492 25
= 42491 1
+ 1 1033
+ 5 25845
= 42496 8
spec 29383 112 29384
refl 42495
law 42499
subst 42497 1033 5996 42498 42500
+ 375 8
+ 5 1104
= 42502 42503
spec 29252 1 29253
spec 42504 112 42505
subst 42494 42495 42486 42501 42506
refl 42490
law 42508
subst 42493 42489 42486 42507 42509
+ 42226 1
+ 17 1104
= 42511 42512
spec 36535 234 36536
spec 42513 14205 42514
subst 42485 42490 42487 42510 42515
subst 42485 42487 42478 42488 42516
+ 42224 113
+ 42226 9412
= 42519 42511
refl 42518
law 42521
subst 42520 113 14205 41655 42522
+ 1 9412
= 42480 42524
refl 42479
law 42526
subst 42525 698 42224 42318 42527
subst 42482 42518 42483 42523 42528
subst 42482 42483 42478 42517 42529
subst 42481 42479 42478 42530 42527
+ 5996 13
+ 5999 21372
= 42533 1
+ 1 42224
+ 112 42535
+ 5 42226
+ 127 42537
= 42538 1
+ 112 42224
+ 1 42540
+ 127 42226
+ 5 42542
= 42543 8
+ 127 25
= 42545 42135
spec 15088 5 15089
spec 42546 234 42547
refl 42541
law 42549
subst 42544 42540 42477 42548 42550
spec 14970 42224 37009
subst 42539 42541 42478 42551 42552
+ 234 13
+ 112 42554
+ 375 21372
+ 127 42556
= 42557 128
= 42556 1
+ 1 698
+ 5 36433
= 42561 8
refl 42560
law 42563
subst 42562 698 42224 42318 42564
spec 42504 5 42505
subst 42559 42560 42535 42565 42566
refl 42555
law 42568
subst 42558 42554 42535 42567 42569
+ 5999 1
+ 127 1104
= 42571 42572
+ 698 1
= 42574 15085
all 42575
spec 23 112 4718
spec 42576 234 42577
spec 42573 13 42578
subst 42534 42555 42536 42570 42579
subst 42534 42536 42478 42553 42580
+ 5996 8
+ 5999 18
= 42583 42571
refl 42582
law 42585
subst 42584 8 13 21406 42586
+ 1 18
= 42472 42588
refl 42469
law 42590
subst 42589 1033 5996 42498 42591
subst 42476 42582 42532 42587 42592
subst 42476 42532 42478 42581 42593
subst 42476 42478 42479 42531 42594
subst 42475 113 17 42215 42595
subst 42473 698 127 42205 42596
mp 42470 42471 42597
intro 42598
mp 42468 4718 42599
intro 42600
gen 42601
mp 116 4718 42602
intro 42603
dne 42604
mp 42463 4718 42605
intro 42606
gen 42607
mp 131 4718 42608
intro 42609
dne 42610
intro 42611
intro 42612
gen 42613
gen 42614
gen 42615
gen 42616
mp 145 42458 42617
intro 42618
= 9414 17
spec 41066 8 4718
+ 234 18
= 42622 1
= 42622 13
= 1 4721
subst 42625 9412 112 4718 34474
subst 9448 112 9412 42626 9671
+ 1 41577
+ 4721 5
= 1 42629
= 42629 1
+ 34647 5
= 42632 1
+ 5 14979
spec 32 127 36867
+ 17 698
= 42636 25
spec 31798 1 31799
refl 14969
law 42639
subst 42637 128 14979 42638 42640
+ 34647 1
+ 17 2098
= 42642 42643
spec 36535 127 36536
spec 42644 1 42645
subst 42633 14969 42634 42641 42646
subst 42633 42634 42628 42635 42647
= 42629 13
spec 31798 5 31799
refl 9413
law 42651
subst 42649 9412 41577 42650 42652
subst 42631 42157 42628 42648 42653
subst 42630 9413 42628 42654 42652
+ 127 13
+ 234 21372
= 42657 1
+ 5 4721
= 42659 8
refl 42524
law 42661
subst 42660 9412 41577 42650 42662
all 42504
spec 34 127 4718
spec 42664 1 42665
spec 15087 5 42666
subst 42658 42524 42628 42663 42667
= 42622 2098
refl 9414
law 42670
subst 42669 8 13 21406 42671
subst 42623 42656 42628 42668 42672
subst 42623 42628 9413 42655 42673
subst 42624 9412 112 42627 42674
subst 42623 113 17 42215 42675
mp 42620 42621 42676
intro 42677
mp 41068 4718 42678
intro 42679
gen 42680
mp 116 4718 42681
intro 42682
dne 42683
mp 36151 4718 42684
intro 42685
gen 42686
mp 116 4718 42687
intro 42688
dne 42689
intro 42690
intro 42691
gen 42692
gen 42693
gen 42694
mp 126 42619 42695
intro 42696
= 11317 1
spec 106 0 4718
= 14212 1
subst 42700 5 1 4718 27400
mp 42698 42699 42701
intro 42702
intro 42703
gen 42704
gen 42705
mp 111 42697 42706
intro 42707
= 11309 193
spec 100 51 4718
subst 11314 456 193 11334 11311
mp 42709 42710 42711
intro 42712
gen 42713
mp 103 42708 42714
intro 42715
spec 95 1 4718
spec 3 1 4718
mp 3 42717 42718
intro 42719
gen 42720
mp 98 42716 42721
intro 42722
= 11315 1
spec 90 0 4718
mp 42724 42725 11321
intro 42726
gen 42727
mp 93 42723 42728
intro 42729
* 69 193
* 17 221
= 42731 42732
imp 84 42733
all 42734
* 1 0
* 5 42736
= 404 42737
ind 84
* 69 0
= 42740 1
* 5 0
= 20308 70
= 1 42742
mul0 1
law 42745
refl 42736
law 42747
subst 42744 42736 0 42746 42748
refl 42742
law 42750
subst 42743 0 42736 42749 42751
= 1 20308
subst 42753 42742 0 15468 42751
subst 25299 42742 42737 42752 42754
mul0 59
law 42756
subst 42741 0 42737 42755 42757
mp 42738 42739 42758
* 572 6
= 42760 1
+ 82 69
* 572 5
+ 42763 572
= 42764 1
+ 83 69
+ 39666 572
= 42767 1
+ 59 5
* 17 42769
+ 69 17
* 112 42771
= 42772 478
= 1 41551
mulS 5 1
law 42775
refl 221
law 42777
subst 42774 221 42769 42776 42778
refl 42770
law 42780
subst 42773 42769 221 42779 42781
= 1 42772
+ 69 1
* 112 42784
+ 39666 478
= 42785 42786
spec 37394 59 37395
spec 42787 5 42788
subst 42783 42770 42766 42789 42781
subst 42768 42770 42732 42782 42790
= 42764 38807
refl 42762
law 42793
subst 42792 82 83 4718 42794
subst 42765 42766 42732 42791 42795
mulS 69 1
law 42797
subst 42761 42762 42732 42796 42798
intro 42799
gen 42800
mp 42735 42759 42801
gen 42802
gen 42803
mp 87 42730 42804
intro 42805
* 15031 5
= 42807 1
* 1 18
* 5 15031
= 42810 1
+ 18959 64
+ 30173 18936
= 42813 1
+ 70 64
+ 148 18936
+ 148 1
= 42816 42817
spec 66 1 4718
spec 65 5 42819
refl 42815
law 42821
subst 42818 64 59 42820 42822
= 42813 41631
spec 65 17 42819
refl 42812
law 42826
subst 42824 18959 70 42825 42827
subst 42814 42815 77 42823 42828
* 5 113
+ 30173 59
= 42830 42831
spec 73 17 36674
spec 42832 5 42833
subst 42811 42812 77 42829 42834
* 15031 1
* 1 15031
= 42836 42837
spec 66 18 4718
spec 42838 1 42839
subst 42808 42809 77 42835 42840
gen 42841
gen 42842
gen 42843
mp 81 42806 42844
intro 42845
* 17 41756
+ 69 220
= 42847 42848
imp 72 42849
all 42850
* 5 11315
+ 59 42742
= 42852 42853
ind 72
* 17 11317
= 42856 1
= 69 1
+ 59 0
+ 69 0
= 42860 42784
refl 42859
law 42862
subst 42861 0 42742 42754 42863
= 1 42860
add0 59
law 42866
subst 42865 42859 59 42867 42863
subst 42858 42859 42853 42864 42868
= 42856 70
refl 42852
law 42871
subst 42870 11315 1 11321 42872
subst 42857 59 42853 42869 42873
mp 42854 42855 42874
* 112 41769
= 42876 1
* 17 9
* 112 2202
= 42879 1
+ 68 17
* 112 18
+ 42882 112
= 42883 1
+ 71 17
+ 572 148
+ 42886 112
= 42887 1
+ 70 17
+ 69 42889
+ 148 112
+ 572 42891
+ 572 1
= 42892 42893
mulS 17 1
law 42895
subst 41471 220 42889 42896 41473
refl 42890
law 42898
subst 42894 42889 220 42897 42899
+ 42886 1
+ 572 42817
= 42901 42902
+ 16638 5
+ 42904 1
+ 16638 8
= 42905 42906
all 42907
spec 23 69 4718
spec 42908 70 42909
spec 42903 17 42910
subst 42888 42890 42848 42900 42911
= 42883 14205
refl 42881
law 42914
subst 42913 68 71 4718 42915
subst 42884 42885 42848 42912 42916
mulS 17 8
law 42918
subst 42880 42881 42848 42917 42919
= 42876 478
refl 42847
law 42922
subst 42921 41756 9 41772 42923
subst 42877 42878 42848 42920 42924
intro 42925
gen 42926
mp 42851 42875 42927
gen 42928
gen 42929
mp 75 42846 42930
intro 42931
= 221 40525
imp 65 42933
all 42934
= 42736 48
ind 65
= 42742 1
* 0 5
= 1 42939
spec 49 1 4718
refl 48
law 42942
subst 42940 48 0 42941 42943
subst 42938 0 48 42944 42746
mp 42936 42937 42945
= 41551 1
= 42771 1
+ 64 5
= 1 33919
spec 62 1 4718
spec 61 5 42951
refl 40525
law 42953
subst 42950 40525 42949 42952 42954
= 42771 42
refl 42769
law 42957
subst 42956 59 64 4718 42958
subst 42948 42949 40525 42955 42959
subst 42947 42769 40525 42960 42776
intro 42961
gen 42962
mp 42935 42946 42963
gen 42964
mp 67 42932 42965
intro 42966
* 6 193
+ 221 193
= 42968 42969
imp 61 42970
all 42971
+ 42736 0
= 40641 42973
ind 61
= 40645 1
+ 42742 0
= 1 42977
add0 42736
law 42979
refl 42973
law 42981
subst 42978 42973 42736 42980 42982
subst 25299 42736 42973 42983 42749
subst 42976 0 42973 42984 40649
mp 42974 42975 42985
* 168 6
= 42987 1
+ 273 168
= 42989 1
+ 60 6
+ 69 5
+ 42992 168
= 42993 1
+ 60 5
s 42995
+ 42992 17
s 42997
= 42998 1
+ 42769 1
s 43000
+ 42771 5
s 43002
= 43003 1
+ 42769 193
+ 42771 6
= 43006 41977
refl 43005
law 43008
subst 43007 42769 221 42779 43009
= 1 43006
addS 42769 1
law 43012
subst 43011 43005 43001 43013 43009
subst 43004 43005 42969 43010 43014
= 42998 193
+ 42992 1
+ 42784 5
= 43017 43018
+ 668 1
+ 42893 5
= 43020 43021
all 43022
spec 29 59 4718
spec 43023 1 43024
spec 43019 5 43025
refl 42996
law 43027
subst 43016 42995 43000 43026 43028
subst 42999 43001 42969 43015 43029
addS 60 5
law 43031
subst 42994 42996 42969 43030 43032
= 42989 41981
subst 43034 58 60 4718 40765
subst 42990 42991 42969 43033 43035
mulS 6 1
law 43037
subst 42988 40763 42969 43036 43038
intro 43039
gen 43040
mp 42972 42986 43041
gen 43042
mp 63 42967 43043
intro 43044
* 51 193
= 43046 193
imp 56 43047
all 43048
= 25127 0
ind 56
mp 43050 43051 25211
* 51 6
= 43053 1
+ 55 51
+ 238 51
= 43056 1
+ 55 0
s 43058
+ 238 0
s 43060
= 43061 1
s 55
= 239 193
refl 43063
law 43065
subst 43064 55 1 4718 43066
= 43061 193
add0 55
law 43069
refl 43059
law 43071
subst 43068 43058 55 43070 43072
subst 43062 43063 193 43067 43073
addS 55 0
law 43075
subst 43057 43059 193 43074 43076
mulS 51 1
law 43078
subst 43054 43055 193 43077 43079
intro 43080
gen 43081
mp 43049 43052 43082
mp 57 43045 43083
intro 43084
= 27405 1
+ 42736 1
+ 42742 5
= 43088 1
= 43088 13
refl 43087
law 43091
subst 43090 42736 0 42746 43092
subst 43089 2 1 42718 43093
mulS 1 0
law 43095
subst 43086 43087 1 43094 43096
gen 43097
mp 54 43085 43098
intro 43099
* 0 193
= 43101 0
imp 49 43102
all 43103
* 0 0
= 43105 0
ind 49
mul0 0
law 43108
mp 43106 43107 43109
* 0 6
= 43111 1
+ 48 0
+ 42939 0
= 43114 1
add0 48
law 43116
subst 43115 48 0 4718 43117
mulS 0 1
law 43119
subst 43112 43113 0 43118 43120
intro 43121
gen 43122
mp 43104 43110 43123
mp 50 43100 43124
intro 43125
= 113 25
imp 43127 13403
= 128 8
imp 43129 41484
all 43130
spec 40 17 4718
spec 43131 5 43132
spec 43128 1 43133
= 135 1
= 11505 1
spec 14 5 11310
subst 43136 13 8 43137 4718
subst 43135 42 8 43138 42068
mp 36 43134 43139
intro 43140
gen 43141
gen 43142
gen 43143
mp 47 43126 43144
intro 43145
+ 17 193
= 43147 41756
imp 43148 37
imp 38 43149
all 43150
= 11317 11315
imp 43152 104
ind 38
subst 42700 11315 1 11321 4718
subst 2799 11317 1 43155 41993
intro 43156
mp 43153 43154 43157
= 42029 9
inj 25 8
law 43160
+ 112 6
= 43162 1
subst 43163 41756 9 41772 4718
= 1 43162
addS 17 1
law 43166
refl 43147
law 43168
subst 43165 43147 42029 43167 43169
subst 42031 43147 9 43164 43170
mp 43159 43161 43171
mp 36 4718 43172
intro 43173
intro 43174
gen 43175
mp 43151 43158 43176
gen 43177
gen 43178
mp 41 43146 43179
intro 43180
+ 112 18
= 43182 1
+ 15031 5
= 43184 1
+ 21372 1
+ 14947 1
= 43187 37259
spec 36535 17 36536
spec 43188 1 43189
= 43184 13
spec 14206 5 14207
refl 19
law 43193
subst 43191 18 21372 43192 43194
subst 43185 43186 31 43190 43195
= 1 43184
+ 15031 1
= 43198 37258
spec 9416 5 9417
spec 43199 1 43200
subst 43197 19 20 43201 43194
subst 43183 19 31 43196 43202
gen 43203
gen 43204
gen 43205
mp 35 43181 43206
intro 43207
+ 17 13
+ 135 17
= 1 43210
spec 9416 1 9417
spec 36534 5 43212
refl 26
law 43214
subst 43211 26 43209 43213 43215
= 43182 113
refl 20
law 43218
subst 43217 8 13 21406 43219
subst 43183 43209 26 43216 43220
subst 43185 20 26 43221 43201
gen 43222
gen 43223
gen 43224
mp 30 43208 43225
intro 43226
+ 18 193
+ 17 41756
= 43228 43229
imp 21 43230
all 43231
+ 8 0
+ 5 11315
= 43233 43234
ind 21
+ 18 0
= 43237 1
= 18 25
= 1 11317
refl 11315
law 43241
subst 43240 11315 1 11321 43242
subst 43239 1 11315 43243 16522
add0 8
law 43245
subst 43238 8 43234 43244 43246
mp 43235 43236 43247
+ 15031 6
= 43249 1
s 19
s 43184
= 43252 1
s 20
s 43182
= 43255 1
+ 17 9
+ 112 2202
= 43258 113
refl 43257
law 43260
subst 43259 9 41756 41775 43261
= 1 43258
addS 17 8
law 43264
subst 43263 43257 43254 43265 43261
subst 43256 43257 43229 43262 43266
= 43252 193
refl 43251
law 43269
subst 43268 19 20 4718 43270
subst 43253 43254 43229 43267 43271
addS 18 1
law 43273
subst 43250 43251 43229 43272 43274
intro 43275
gen 43276
mp 43232 43248 43277
gen 43278
gen 43279
mp 24 43227 43280
intro 43281
= 41756 38993
imp 14 43283
all 43284
= 11315 2
ind 14
= 1 32995
refl 2
law 43289
subst 43288 2 1 42718 43290
subst 42698 1 2 43291 11321
mp 43286 43287 43292
s 13
= 1 38996
spec 11 1 4718
spec 10 5 43296
subst 43295 38993 43294 43297 39041
= 2202 193
refl 9
law 43300
subst 43299 8 13 4718 43301
subst 41768 43294 38993 43298 43302
subst 41989 9 38993 43303 41772
intro 43304
gen 43305
mp 43285 43293 43306
gen 43307
mp 16 43282 43308
intro 43309
+ 6 193
s 41756
= 43311 43312
imp 10 43313
all 43314
+ 193 0
= 43316 11316
ind 10
+ 6 0
= 43319 1
subst 41933 1 11315 43243 11333
add0 193
law 43322
subst 43320 193 11316 43321 43323
mp 43317 43318 43324
+ 168 6
= 43326 1
s 7
s 38999
= 43329 1
s 9
s 2202
= 43332 193
refl 43331
law 43334
subst 43333 9 41756 41775 43335
= 43329 193
refl 43328
law 43338
subst 43337 7 9 4718 43339
subst 43330 43331 43312 43336 43340
addS 6 1
law 43342
subst 43327 43328 43312 43341 43343
intro 43344
gen 43345
mp 43315 43325 43346
gen 43347
mp 12 43310 43348
intro 43349
+ 0 193
= 43351 193
imp 3 43352
all 43353
= 25201 0
ind 3
mp 43355 43356 25203
+ 0 6
= 43358 1
s 2
s 32995
= 43361 193
refl 43360
law 43363
subst 43362 2 1 4718 43364
addS 0 1
law 43366
subst 43359 43360 193 43365 43367
intro 43368
gen 43369
mp 43354 43357 43370
mp 4 43350 43371"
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 6
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 3
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 4
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 7
theorem result15 : part15.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part15.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 6 result12
    (link Peanis.Theory.pa target part12.rest 3 result13
    (link Peanis.Theory.pa target part13.rest 4 result14
    (link Peanis.Theory.pa target part14.rest 7 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n5) + n12) = n4) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((n12 + n15) = n4) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n12) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n12) * n16))) + n13)) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n17) + n18) = n12) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n17) * n1))) → False)) → False) → (((∀ n22 : Nat, ((n0 = ((n22 * (Nat.succ ((Nat.succ n17) * n1))) + n20)) → False)) → False) → False)) → False) → ((((((((∀ n22 : Nat, ((((Nat.succ n12) + n22) = n17) → False)) → False) → (n21 = 0)) → ((((∀ n22 : Nat, (((n17 + n22) = n12) → False)) → False) → ((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((n17 + n22) = n12) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n12) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n12) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n12) * n27))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n17) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n17) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n17) * n27))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n22) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n24 * n25) * n21) = n23) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n19 = (n20 * n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ (n18 + n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 + n19))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n12) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n12) * n16))) + n14)) → False)) → False) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n17) + n18) = n12) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n17) * n3))) → False)) → False) → (((∀ n22 : Nat, ((n2 = ((n22 * (Nat.succ ((Nat.succ n17) * n3))) + n20)) → False)) → False) → False)) → False) → ((((((((∀ n22 : Nat, ((((Nat.succ n12) + n22) = n17) → False)) → False) → (n21 = 0)) → ((((∀ n22 : Nat, (((n17 + n22) = n12) → False)) → False) → ((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((n17 + n22) = n12) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n12) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n12) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n12) * n27))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n17) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n17) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n17) * n27))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n22) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n24 * n25) * n21) = n23) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n19 = (n20 * n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ (n18 + n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 + n19))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n13 = (n14 + (n12 * n6))))))))) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n7) + n14) = (Nat.succ ((Nat.succ n4) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n7)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n4) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((∀ n21 : Nat, ((((((((∀ n22 : Nat, ((((Nat.succ n4) + n22) = n5) → False)) → False) → (n21 = 0)) → ((((∀ n22 : Nat, (((n5 + n22) = n4) → False)) → False) → ((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((n5 + n22) = n4) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n4) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n4) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n4) * n27))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n5) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n5) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n5) * n27))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n22) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n24 * n25) * n21) = n23) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n22 : Nat, ((n5 = (n22 + n22)) → False)) → False) → (n19 = n21)) → (((((∀ n22 : Nat, ((n5 = (n22 + n22)) → False)) → False) → False) → (n19 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n21 : Nat, ((((Nat.succ n5) + n21) = n14) → False)) → False) → (n20 = 0)) → ((((∀ n21 : Nat, (((n14 + n21) = n5) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((((n14 + n21) = n5) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n5) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ n5) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n5) * n26))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n14) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n14) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n14) * n26))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n21) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n23 * n24) * n20) = n22) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n17 = (n19 * n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n14) * n1))) → False)) → False) → (((∀ n19 : Nat, ((n0 = ((n19 * (Nat.succ ((Nat.succ n14) * n1))) + n18)) → False)) → False) → False)) → False) → ((n16 = (n17 * n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n8) + n14) = (Nat.succ ((Nat.succ n4) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n8)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n4) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((∀ n21 : Nat, ((((((((∀ n22 : Nat, ((((Nat.succ n4) + n22) = n5) → False)) → False) → (n21 = 0)) → ((((∀ n22 : Nat, (((n5 + n22) = n4) → False)) → False) → ((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((n5 + n22) = n4) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n4) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n4) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n4) * n27))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n5) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n5) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n5) * n27))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n22) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n24 * n25) * n21) = n23) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n22 : Nat, ((n5 = (n22 + n22)) → False)) → False) → (n19 = n21)) → (((((∀ n22 : Nat, ((n5 = (n22 + n22)) → False)) → False) → False) → (n19 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n21 : Nat, ((((Nat.succ n5) + n21) = n14) → False)) → False) → (n20 = 0)) → ((((∀ n21 : Nat, (((n14 + n21) = n5) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((((n14 + n21) = n5) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n5) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ n5) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n5) * n26))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n14) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n14) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n14) * n26))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n21) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n23 * n24) * n20) = n22) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n17 = (n19 * n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n14) * n3))) → False)) → False) → (((∀ n19 : Nat, ((n2 = ((n19 * (Nat.succ ((Nat.succ n14) * n3))) + n18)) → False)) → False) → False)) → False) → ((n16 = (n17 * n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((∀ n14 : Nat, ((((((((∀ n15 : Nat, ((((Nat.succ n4) + n15) = n5) → False)) → False) → (n14 = 0)) → ((((∀ n15 : Nat, (((n5 + n15) = n4) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((((n5 + n15) = n4) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n4) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ n4) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n4) * n20))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n5) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n5) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n5) * n20))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n15) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n17 * n18) * n14) = n16) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n15 : Nat, ((n5 = (n15 + n15)) → False)) → False) → (n12 = n14)) → (((((∀ n15 : Nat, ((n5 = (n15 + n15)) → False)) → False) → False) → (n12 = 0)) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n5) * n1))) + n13)) → False)) → False) → False)) → False) → ((n9 = (n12 * n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((∀ n14 : Nat, ((((((((∀ n15 : Nat, ((((Nat.succ n4) + n15) = n5) → False)) → False) → (n14 = 0)) → ((((∀ n15 : Nat, (((n5 + n15) = n4) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((((n5 + n15) = n4) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n4) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ n4) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n4) * n20))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n5) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n5) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n5) * n20))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n15) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n17 * n18) * n14) = n16) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n15 : Nat, ((n5 = (n15 + n15)) → False)) → False) → (n12 = n14)) → (((((∀ n15 : Nat, ((n5 = (n15 + n15)) → False)) → False) → False) → (n12 = 0)) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n5) * n3))) + n13)) → False)) → False) → False)) → False) → ((n10 = (n12 * n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((∀ n14 : Nat, ((((((((∀ n15 : Nat, ((((Nat.succ n4) + n15) = n5) → False)) → False) → (n14 = 0)) → ((((∀ n15 : Nat, (((n5 + n15) = n4) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((((n5 + n15) = n4) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n4) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ n4) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n4) * n20))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n5) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n5) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n5) * n20))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n15) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n17 * n18) * n14) = n16) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n15 : Nat, ((n5 = (n15 + n15)) → False)) → False) → (n12 = n14)) → (((((∀ n15 : Nat, ((n5 = (n15 + n15)) → False)) → False) → False) → (n12 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n14 : Nat, ((((Nat.succ n5) + n14) = (Nat.succ 0)) → False)) → False) → (n13 = 0)) → ((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n5) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, ((((((Nat.succ 0) + n14) = n5) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n5) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n5) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n5) * n19))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = (Nat.succ 0)) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n14) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n16 * n17) * n13) = n15) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n11 = (n12 * n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n7 + n10) = ((n8 + n9) + (n6 * n11)))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n5) + n12) = n4)) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, ((n12 + n15) = n4)) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + 0)))) ∧ (((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n12) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n12) * n16))) + n13)))) ∧ (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n17) + n18) = n12)) → (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) ∧ ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n17) * n1)))) ∧ (∃ n22 : Nat, (n0 = ((n22 * (Nat.succ ((Nat.succ n17) * n1))) + n20)))) ∧ ((((∃ n22 : Nat, (((Nat.succ n12) + n22) = n17)) → (n21 = 0)) ∧ ((∃ n22 : Nat, ((n17 + n22) = n12)) → (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (((n17 + n22) = n12) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n12)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n12) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n12) * n27))) + n23)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n17)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n17) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n17) * n27))) + n24)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n22)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)))))))) ∧ (((n24 * n25) * n21) = n23))))))))))) ∧ (n19 = (n20 * n21)))))) ∧ ((∃ n20 : Nat, (((Nat.succ (n18 + n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 + n19))))))))))))))) → ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + 0)))) ∧ (((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n12) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n12) * n16))) + n14)))) ∧ (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n17) + n18) = n12)) → (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) ∧ ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n17) * n3)))) ∧ (∃ n22 : Nat, (n2 = ((n22 * (Nat.succ ((Nat.succ n17) * n3))) + n20)))) ∧ ((((∃ n22 : Nat, (((Nat.succ n12) + n22) = n17)) → (n21 = 0)) ∧ ((∃ n22 : Nat, ((n17 + n22) = n12)) → (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (((n17 + n22) = n12) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n12)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n12) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n12) * n27))) + n23)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n17)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n17) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n17) * n27))) + n24)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n22)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)))))))) ∧ (((n24 * n25) * n21) = n23))))))))))) ∧ (n19 = (n20 * n21)))))) ∧ ((∃ n20 : Nat, (((Nat.succ (n18 + n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 + n19))))))))))))))) → (n13 = (n14 + (n12 * n6))))))))) → ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n7) + n14) = (Nat.succ ((Nat.succ n4) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n7)))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n4)) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, ((∃ n19 : Nat, (∃ n20 : Nat, ((∃ n21 : Nat, ((((∃ n22 : Nat, (((Nat.succ n4) + n22) = n5)) → (n21 = 0)) ∧ ((∃ n22 : Nat, ((n5 + n22) = n4)) → (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (((n5 + n22) = n4) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n4)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n4) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n4) * n27))) + n23)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n5)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n5) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n5) * n27))) + n24)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n22)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)))))))) ∧ (((n24 * n25) * n21) = n23))))))))))) ∧ (((∃ n22 : Nat, (n5 = (n22 + n22))) → (n19 = n21)) ∧ (((∃ n22 : Nat, (n5 = (n22 + n22))) → False) → (n19 = 0))))) ∧ ((((∃ n21 : Nat, (((Nat.succ n5) + n21) = n14)) → (n20 = 0)) ∧ ((∃ n21 : Nat, ((n14 + n21) = n5)) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (((n14 + n21) = n5) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n5)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ n5) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n5) * n26))) + n22)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n14)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n14) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n14) * n26))) + n23)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n21)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)))))))) ∧ (((n23 * n24) * n20) = n22))))))))))) ∧ (n17 = (n19 * n20)))))) ∧ (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n14) * n1)))) ∧ (∃ n19 : Nat, (n0 = ((n19 * (Nat.succ ((Nat.succ n14) * n1))) + n18)))) ∧ (n16 = (n17 * n18)))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))))))))))))))) → ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n8) + n14) = (Nat.succ ((Nat.succ n4) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n8)))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n4)) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, ((∃ n19 : Nat, (∃ n20 : Nat, ((∃ n21 : Nat, ((((∃ n22 : Nat, (((Nat.succ n4) + n22) = n5)) → (n21 = 0)) ∧ ((∃ n22 : Nat, ((n5 + n22) = n4)) → (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (((n5 + n22) = n4) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n4)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n4) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n4) * n27))) + n23)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n5)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n5) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n5) * n27))) + n24)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n22)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)))))))) ∧ (((n24 * n25) * n21) = n23))))))))))) ∧ (((∃ n22 : Nat, (n5 = (n22 + n22))) → (n19 = n21)) ∧ (((∃ n22 : Nat, (n5 = (n22 + n22))) → False) → (n19 = 0))))) ∧ ((((∃ n21 : Nat, (((Nat.succ n5) + n21) = n14)) → (n20 = 0)) ∧ ((∃ n21 : Nat, ((n14 + n21) = n5)) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (((n14 + n21) = n5) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n5)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ n5) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n5) * n26))) + n22)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n14)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n14) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n14) * n26))) + n23)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n21)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)))))))) ∧ (((n23 * n24) * n20) = n22))))))))))) ∧ (n17 = (n19 * n20)))))) ∧ (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n14) * n3)))) ∧ (∃ n19 : Nat, (n2 = ((n19 * (Nat.succ ((Nat.succ n14) * n3))) + n18)))) ∧ (n16 = (n17 * n18)))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))))))))))))))) → ((∃ n12 : Nat, (∃ n13 : Nat, ((∃ n14 : Nat, ((((∃ n15 : Nat, (((Nat.succ n4) + n15) = n5)) → (n14 = 0)) ∧ ((∃ n15 : Nat, ((n5 + n15) = n4)) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (((n5 + n15) = n4) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n4)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ n4) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n4) * n20))) + n16)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n5)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n5) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n5) * n20))) + n17)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n15)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)))))))) ∧ (((n17 * n18) * n14) = n16))))))))))) ∧ (((∃ n15 : Nat, (n5 = (n15 + n15))) → (n12 = n14)) ∧ (((∃ n15 : Nat, (n5 = (n15 + n15))) → False) → (n12 = 0))))) ∧ (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n5) * n1))) + n13)))) ∧ (n9 = (n12 * n13)))))) → ((∃ n12 : Nat, (∃ n13 : Nat, ((∃ n14 : Nat, ((((∃ n15 : Nat, (((Nat.succ n4) + n15) = n5)) → (n14 = 0)) ∧ ((∃ n15 : Nat, ((n5 + n15) = n4)) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (((n5 + n15) = n4) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n4)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ n4) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n4) * n20))) + n16)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n5)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n5) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n5) * n20))) + n17)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n15)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)))))))) ∧ (((n17 * n18) * n14) = n16))))))))))) ∧ (((∃ n15 : Nat, (n5 = (n15 + n15))) → (n12 = n14)) ∧ (((∃ n15 : Nat, (n5 = (n15 + n15))) → False) → (n12 = 0))))) ∧ (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n5) * n3))) + n13)))) ∧ (n10 = (n12 * n13)))))) → ((∃ n12 : Nat, (∃ n13 : Nat, ((∃ n14 : Nat, ((((∃ n15 : Nat, (((Nat.succ n4) + n15) = n5)) → (n14 = 0)) ∧ ((∃ n15 : Nat, ((n5 + n15) = n4)) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (((n5 + n15) = n4) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n4)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ n4) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n4) * n20))) + n16)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n5)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n5) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n5) * n20))) + n17)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n15)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)))))))) ∧ (((n17 * n18) * n14) = n16))))))))))) ∧ (((∃ n15 : Nat, (n5 = (n15 + n15))) → (n12 = n14)) ∧ (((∃ n15 : Nat, (n5 = (n15 + n15))) → False) → (n12 = 0))))) ∧ ((((∃ n14 : Nat, (((Nat.succ n5) + n14) = (Nat.succ 0))) → (n13 = 0)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = n5)) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, ((((Nat.succ 0) + n14) = n5) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n5)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n5) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n5) * n19))) + n15)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = (Nat.succ 0))) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n19))) + n16)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n14)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)))))))) ∧ (((n16 * n17) * n13) = n15))))))))))) ∧ (n11 = (n12 * n13)))))) → ((n7 + n10) = ((n8 + n9) + (n6 * n11)))))))))))))))))))))) :=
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
