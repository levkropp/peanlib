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
v n10
s 66
* 67 4
s 68
= 24 69
imp 70 8
all 71
imp 72 8
* 2 69
+ 74 22
= 12 75
imp 76 8
all 77
imp 78 8
imp 79 8
imp 73 80
imp 81 8
v n11
= 43 83
imp 84 8
all 85
imp 86 8
v n19
s 88
+ 89 2
v n13
= 90 91
imp 92 8
all 93
imp 94 8
= 2 0
imp 95 96
+ 91 2
= 98 88
imp 99 8
all 100
imp 101 8
v n16
+ 103 22
v n22
= 104 105
s 1
+ 107 2
= 108 6
imp 109 8
all 110
imp 111 8
+ 13 1
= 12 113
imp 114 8
all 115
imp 116 8
imp 117 8
imp 112 118
imp 119 8
v n27
= 50 121
imp 122 8
all 123
imp 124 8
* 49 22
s 126
= 43 127
imp 128 8
all 129
imp 130 8
* 2 127
+ 132 4
= 25 133
imp 134 8
all 135
imp 136 8
imp 137 8
imp 131 138
imp 139 8
* 49 4
s 141
+ 142 2
s 49
* 144 22
s 145
= 143 146
imp 147 8
all 148
imp 149 8
* 2 146
+ 151 141
= 25 152
imp 153 8
all 154
imp 155 8
imp 156 8
imp 150 157
imp 158 8
imp 140 159
imp 125 160
all 161
all 162
s 44
+ 164 2
v n25
s 166
* 167 4
s 168
= 165 169
imp 170 8
all 171
imp 172 8
* 2 169
+ 174 44
= 12 175
imp 176 8
all 177
imp 178 8
imp 179 8
imp 173 180
imp 181 8
imp 182 8
imp 163 183
imp 184 8
imp 185 8
imp 120 186
imp 187 8
imp 188 8
all 189
imp 190 8
imp 191 8
all 192
imp 193 8
v n21
= 50 195
imp 196 8
all 197
imp 198 8
imp 199 160
all 200
all 201
+ 26 2
* 89 4
s 204
= 203 205
imp 206 8
all 207
imp 208 8
* 2 205
+ 210 25
= 12 211
imp 212 8
all 213
imp 214 8
imp 215 8
imp 209 216
imp 217 8
imp 218 8
imp 202 219
imp 220 8
imp 221 8
imp 120 222
imp 223 8
imp 224 8
all 225
imp 226 8
imp 227 8
all 228
imp 229 8
v n8
= 50 231
imp 232 8
all 233
imp 234 8
imp 235 160
all 236
all 237
v n6
s 239
* 240 4
s 241
= 24 242
imp 243 8
all 244
imp 245 8
* 2 242
+ 247 22
= 12 248
imp 249 8
all 250
imp 251 8
imp 252 8
imp 246 253
imp 254 8
imp 255 8
imp 238 256
imp 257 8
imp 258 8
imp 120 259
imp 260 8
imp 261 8
all 262
imp 263 8
imp 264 8
all 265
imp 266 8
* 4 2
* 268 25
= 269 12
imp 270 8
imp 267 271
imp 272 8
imp 273 8
imp 230 274
imp 275 8
imp 276 8
imp 194 277
imp 278 8
imp 279 8
imp 106 280
imp 281 8
imp 282 8
all 283
imp 284 8
imp 285 8
all 286
imp 287 8
imp 288 8
all 289
imp 290 8
imp 291 8
all 292
imp 293 8
imp 102 294
imp 295 8
imp 97 296
imp 297 8
+ 2 2
= 91 299
imp 300 8
all 301
imp 302 8
= 12 2
imp 303 304
imp 303 8
= 12 0
imp 306 307
imp 308 8
imp 305 309
imp 310 8
imp 311 8
imp 298 312
imp 313 8
imp 314 8
all 315
imp 316 8
v n12
s 318
+ 319 2
v n7
= 320 321
imp 322 8
all 323
imp 324 8
imp 325 96
+ 321 2
= 327 318
imp 328 8
all 329
imp 330 8
+ 66 22
v n15
= 332 333
v n20
= 50 335
imp 336 8
all 337
imp 338 8
imp 339 160
all 340
all 341
v n18
s 343
* 344 4
s 345
= 165 346
imp 347 8
all 348
imp 349 8
* 2 346
+ 351 44
= 12 352
imp 353 8
all 354
imp 355 8
imp 356 8
imp 350 357
imp 358 8
imp 359 8
imp 342 360
imp 361 8
imp 362 8
imp 120 363
imp 364 8
imp 365 8
all 366
imp 367 8
imp 368 8
all 369
imp 370 8
= 50 333
imp 372 8
all 373
imp 374 8
imp 375 160
all 376
all 377
s 91
* 379 4
s 380
= 203 381
imp 382 8
all 383
imp 384 8
* 2 381
+ 386 25
= 12 387
imp 388 8
all 389
imp 390 8
imp 391 8
imp 385 392
imp 393 8
imp 394 8
imp 378 395
imp 396 8
imp 397 8
imp 120 398
imp 399 8
imp 400 8
all 401
imp 402 8
imp 403 8
all 404
imp 405 8
imp 406 274
imp 407 8
imp 408 8
imp 371 409
imp 410 8
imp 411 8
imp 334 412
imp 413 8
imp 414 8
all 415
imp 416 8
imp 417 8
all 418
imp 419 8
imp 420 8
all 421
imp 422 8
imp 423 8
all 424
imp 425 8
imp 331 426
imp 427 8
imp 326 428
imp 429 8
= 22 268
imp 431 8
imp 430 432
imp 433 8
imp 434 8
imp 317 435
imp 436 8
imp 437 8
all 438
imp 439 8
imp 440 8
all 441
imp 442 8
v n17
* 164 444
s 445
= 43 446
imp 447 8
all 448
imp 449 8
* 2 446
+ 451 4
= 343 452
imp 453 8
all 454
imp 455 8
imp 456 8
imp 450 457
imp 458 8
= 12 268
imp 460 8
imp 459 461
imp 462 8
imp 463 8
imp 443 464
imp 465 8
imp 466 8
all 467
imp 468 8
imp 469 8
all 470
imp 471 8
+ 12 4
s 473
+ 474 2
s 23
* 476 25
s 477
= 475 478
imp 479 8
all 480
imp 481 8
* 2 478
+ 483 473
= 44 484
imp 485 8
all 486
imp 487 8
imp 488 8
imp 482 489
imp 490 8
imp 491 8
imp 472 492
imp 493 8
imp 494 8
imp 65 495
imp 496 8
imp 497 8
all 498
imp 499 8
imp 500 8
all 501
imp 502 8
imp 87 503
all 504
imp 505 8
imp 82 506
imp 507 8
imp 508 8
imp 21 509
imp 510 8
imp 511 8
all 512
imp 513 8
imp 514 8
all 515
imp 516 8
imp 517 492
imp 518 8
imp 519 8
imp 65 520
imp 521 8
imp 522 8
all 523
imp 524 8
imp 525 8
all 526
imp 527 8
imp 48 528
all 529
imp 530 8
imp 41 531
imp 532 8
imp 533 8
imp 21 534
imp 535 8
imp 536 8
all 537
imp 538 8
imp 539 8
all 540
imp 541 8
imp 542 8
all 543
imp 544 8
all 545
all 546
all 547
all 548
all 549"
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
+ 256 1
v n8
s 274
* 275 5
s 276
= 273 277
imp 278 89
all 279
imp 280 89
* 1 277
+ 282 112
= 17 283
imp 284 89
all 285
imp 286 89
imp 287 89
imp 281 288
imp 289 89
v n9
= 7 291
imp 292 89
all 293
imp 294 89
v n17
s 296
+ 297 1
v n13
= 298 299
imp 300 89
all 301
imp 302 89
imp 303 191
+ 299 1
= 305 296
imp 306 89
all 307
imp 308 89
v n16
+ 310 112
v n20
= 311 312
s 51
+ 314 1
= 315 238
imp 316 89
all 317
imp 318 89
+ 243 51
= 17 320
imp 321 89
all 322
imp 323 89
imp 324 89
imp 319 325
imp 326 89
v n25
= 169 328
imp 329 89
all 330
imp 331 89
* 168 112
s 333
= 7 334
imp 335 89
all 336
imp 337 89
* 1 334
+ 339 5
= 127 340
imp 341 89
all 342
imp 343 89
imp 344 89
imp 338 345
imp 346 89
* 168 5
s 348
+ 349 1
s 168
* 351 112
s 352
= 350 353
imp 354 89
all 355
imp 356 89
* 1 353
+ 358 348
= 127 359
imp 360 89
all 361
imp 362 89
imp 363 89
imp 357 364
imp 365 89
imp 347 366
imp 332 367
all 368
all 369
s 263
+ 371 1
v n23
s 373
* 374 5
s 375
= 372 376
imp 377 89
all 378
imp 379 89
* 1 376
+ 381 263
= 17 382
imp 383 89
all 384
imp 385 89
imp 386 89
imp 380 387
imp 388 89
imp 389 89
imp 370 390
imp 391 89
imp 392 89
imp 327 393
imp 394 89
imp 395 89
all 396
imp 397 89
imp 398 89
all 399
imp 400 89
v n21
= 169 402
imp 403 89
all 404
imp 405 89
imp 406 367
all 407
all 408
s 127
+ 410 1
v n19
s 412
* 413 5
s 414
= 411 415
imp 416 89
all 417
imp 418 89
* 1 415
+ 420 127
= 17 421
imp 422 89
all 423
imp 424 89
imp 425 89
imp 419 426
imp 427 89
imp 428 89
imp 409 429
imp 430 89
imp 431 89
imp 327 432
imp 433 89
imp 434 89
all 435
imp 436 89
imp 437 89
all 438
imp 439 89
= 169 274
imp 441 89
all 442
imp 443 89
imp 444 367
all 445
all 446
v n6
s 448
* 449 5
s 450
= 273 451
imp 452 89
all 453
imp 454 89
* 1 451
+ 456 112
= 17 457
imp 458 89
all 459
imp 460 89
imp 461 89
imp 455 462
imp 463 89
imp 464 89
imp 447 465
imp 466 89
imp 467 89
imp 327 468
imp 469 89
imp 470 89
all 471
imp 472 89
imp 473 89
all 474
imp 475 89
* 59 127
= 477 17
imp 478 89
imp 476 479
imp 480 89
imp 481 89
imp 440 482
imp 483 89
imp 484 89
imp 401 485
imp 486 89
imp 487 89
imp 313 488
imp 489 89
imp 490 89
all 491
imp 492 89
imp 493 89
all 494
imp 495 89
imp 496 89
all 497
imp 498 89
imp 499 89
all 500
imp 501 89
imp 309 502
imp 503 89
imp 304 504
imp 505 89
+ 1 1
= 299 507
imp 508 89
all 509
imp 510 89
= 17 1
imp 511 512
imp 511 89
= 17 0
imp 514 515
imp 516 89
imp 513 517
imp 518 89
imp 519 89
imp 506 520
imp 521 89
imp 522 89
all 523
imp 524 89
v n12
s 526
+ 527 1
v n7
= 528 529
imp 530 89
all 531
imp 532 89
imp 533 191
+ 529 1
= 535 526
imp 536 89
all 537
imp 538 89
v n10
+ 540 112
v n15
= 541 542
= 169 312
imp 544 89
all 545
imp 546 89
imp 547 367
all 548
all 549
v n18
s 551
* 552 5
s 553
= 372 554
imp 555 89
all 556
imp 557 89
* 1 554
+ 559 263
= 17 560
imp 561 89
all 562
imp 563 89
imp 564 89
imp 558 565
imp 566 89
imp 567 89
imp 550 568
imp 569 89
imp 570 89
imp 327 571
imp 572 89
imp 573 89
all 574
imp 575 89
imp 576 89
all 577
imp 578 89
= 169 542
imp 580 89
all 581
imp 582 89
imp 583 367
all 584
all 585
s 299
* 587 5
s 588
= 411 589
imp 590 89
all 591
imp 592 89
* 1 589
+ 594 127
= 17 595
imp 596 89
all 597
imp 598 89
imp 599 89
imp 593 600
imp 601 89
imp 602 89
imp 586 603
imp 604 89
imp 605 89
imp 327 606
imp 607 89
imp 608 89
all 609
imp 610 89
imp 611 89
all 612
imp 613 89
imp 614 482
imp 615 89
imp 616 89
imp 579 617
imp 618 89
imp 619 89
imp 543 620
imp 621 89
imp 622 89
all 623
imp 624 89
imp 625 89
all 626
imp 627 89
imp 628 89
all 629
imp 630 89
imp 631 89
all 632
imp 633 89
imp 539 634
imp 635 89
imp 534 636
imp 637 89
= 112 59
imp 639 89
imp 638 640
imp 641 89
imp 642 89
imp 525 643
imp 644 89
imp 645 89
all 646
imp 647 89
imp 648 89
all 649
imp 650 89
* 371 542
s 652
= 7 653
imp 654 89
all 655
imp 656 89
* 1 653
+ 658 5
= 310 659
imp 660 89
all 661
imp 662 89
imp 663 89
imp 657 664
imp 665 89
= 17 59
imp 667 89
imp 666 668
imp 669 89
imp 670 89
imp 651 671
imp 672 89
imp 673 89
all 674
imp 675 89
imp 676 89
all 677
imp 678 89
s 18
+ 680 1
s 256
* 682 127
s 683
= 681 684
imp 685 89
all 686
imp 687 89
* 1 684
+ 689 18
= 263 690
imp 691 89
all 692
imp 693 89
imp 694 89
imp 688 695
imp 696 89
imp 697 89
imp 679 698
imp 699 89
imp 700 89
imp 272 701
imp 702 89
imp 703 89
all 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 295 709
all 710
imp 711 89
imp 290 712
imp 713 89
imp 714 89
imp 251 715
imp 716 89
imp 717 89
all 718
imp 719 89
imp 720 89
all 721
imp 722 89
imp 723 698
imp 724 89
imp 725 89
imp 272 726
imp 727 89
imp 728 89
all 729
imp 730 89
imp 731 89
all 732
imp 733 89
imp 255 734
all 735
imp 736 89
imp 251 737
imp 738 89
imp 739 89
imp 251 740
imp 741 89
imp 742 89
all 743
imp 744 89
imp 745 89
all 746
imp 747 89
all 748
all 749
all 750
all 751
v n11
= 528 753
imp 754 89
all 755
imp 756 89
imp 757 191
+ 753 1
= 759 526
imp 760 89
all 761
imp 762 89
v n14
+ 764 112
= 765 542
= 169 412
imp 767 89
all 768
imp 769 89
imp 770 367
all 771
all 772
* 297 5
s 774
= 411 775
imp 776 89
all 777
imp 778 89
* 1 775
+ 780 127
= 17 781
imp 782 89
all 783
imp 784 89
imp 785 89
imp 779 786
imp 787 89
imp 788 89
imp 773 789
imp 790 89
imp 791 89
imp 327 792
imp 793 89
imp 794 89
all 795
imp 796 89
imp 797 89
all 798
imp 799 89
imp 800 482
imp 801 89
imp 802 89
imp 579 803
imp 804 89
imp 805 89
imp 766 806
imp 807 89
imp 808 89
all 809
imp 810 89
imp 811 89
all 812
imp 813 89
imp 814 89
all 815
imp 816 89
imp 817 89
all 818
imp 819 89
imp 763 820
imp 821 89
imp 758 822
imp 823 89
= 753 507
imp 825 89
all 826
imp 827 89
imp 828 512
imp 828 89
imp 830 515
imp 831 89
imp 829 832
imp 833 89
imp 834 89
imp 824 835
imp 836 89
imp 837 89
all 838
imp 839 89
s 540
+ 841 1
= 842 529
imp 843 89
all 844
imp 845 89
imp 846 191
= 535 540
imp 848 89
all 849
imp 850 89
= 541 299
= 169 551
imp 853 89
all 854
imp 855 89
imp 856 367
all 857
all 858
s 310
* 860 5
s 861
= 372 862
imp 863 89
all 864
imp 865 89
* 1 862
+ 867 263
= 17 868
imp 869 89
all 870
imp 871 89
imp 872 89
imp 866 873
imp 874 89
imp 875 89
imp 859 876
imp 877 89
imp 878 89
imp 327 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 884 89
all 885
imp 886 89
imp 887 617
imp 888 89
imp 889 89
imp 852 890
imp 891 89
imp 892 89
all 893
imp 894 89
imp 895 89
all 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 89
all 902
imp 903 89
imp 851 904
imp 905 89
imp 847 906
imp 907 89
imp 908 640
imp 909 89
imp 910 89
imp 840 911
imp 912 89
imp 913 89
all 914
imp 915 89
imp 916 89
all 917
imp 918 89
* 371 540
s 920
= 7 921
imp 922 89
all 923
imp 924 89
* 1 921
+ 926 5
= 753 927
imp 928 89
all 929
imp 930 89
imp 931 89
imp 925 932
imp 933 89
imp 934 668
imp 935 89
imp 936 89
imp 919 937
imp 938 89
imp 939 89
all 940
imp 941 89
imp 942 89
all 943
imp 944 89
imp 945 698
imp 946 89
imp 947 89
imp 272 948
imp 949 89
imp 950 89
all 951
imp 952 89
imp 953 89
all 954
imp 955 89
imp 255 956
all 957
imp 958 89
imp 251 959
imp 960 89
imp 961 89
imp 251 962
imp 963 89
imp 964 89
all 965
imp 966 89
imp 967 89
all 968
imp 969 89
all 970
all 971
all 972
all 973
= 0 0
imp 186 975
+ 127 112
= 977 263
= 169 540
imp 979 89
all 980
imp 981 89
imp 982 367
all 983
all 984
= 372 277
imp 986 89
all 987
imp 988 89
+ 282 263
= 17 990
imp 991 89
all 992
imp 993 89
imp 994 89
imp 989 995
imp 996 89
imp 997 89
imp 985 998
imp 999 89
imp 1000 89
imp 327 1001
imp 1002 89
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
all 1007
imp 1008 89
= 169 291
imp 1010 89
all 1011
imp 1012 89
imp 1013 367
all 1014
all 1015
s 529
* 1017 5
s 1018
= 411 1019
imp 1020 89
all 1021
imp 1022 89
* 1 1019
+ 1024 127
= 17 1025
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
imp 1023 1030
imp 1031 89
imp 1032 89
imp 1016 1033
imp 1034 89
imp 1035 89
imp 327 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
* 59 0
= 1045 17
imp 1046 89
imp 476 1047
imp 1048 89
imp 1049 89
imp 1044 1050
imp 1051 89
imp 1052 89
imp 1009 1053
imp 1054 89
imp 1055 89
imp 978 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
imp 204 1070
imp 1071 89
imp 976 1072
imp 1073 89
imp 186 1074
all 1075
all 1076
= 169 0
imp 1078 89
all 1079
imp 1080 89
imp 1081 367
all 1082
all 1083
imp 327 89
imp 1084 1085
imp 1086 89
imp 1087 89
imp 327 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
= 231 17
imp 1097 89
all 1098
imp 1099 89
= 231 5
imp 1101 89
all 1102
imp 1103 89
= 231 69
imp 1105 89
all 1106
imp 1107 89
imp 1104 1108
imp 1100 1109
all 1110
all 1111
* 112 1
= 1113 17
imp 1114 89
all 1115
imp 1116 89
= 1113 69
imp 1118 89
all 1119
imp 1120 89
imp 1117 1121
all 1122
all 1123
all 1124
imp 173 108
all 1126
all 1127
= 25 69
imp 1129 89
all 1130
imp 1131 89
imp 1104 1132
all 1133
all 1134
= 8 112
imp 1136 89
all 1137
imp 1138 89
= 59 17
imp 1140 89
all 1141
imp 1142 89
imp 1139 1143
imp 1104 1144
all 1145
imp 121 89
imp 1146 1147
imp 1148 89
imp 1149 89
imp 1104 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
all 1155
all 1156
= 7 256
imp 1158 89
all 1159
imp 1160 89
* 256 1
+ 1162 5
= 1163 17
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
imp 1161 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
all 1173
all 1174
* 334 1
+ 1176 5
= 1177 127
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
imp 338 1182
imp 1183 89
imp 1184 347
all 1185
all 1186
all 1187
all 1188
imp 347 89
all 1190
imp 1191 89
all 1192
all 1193
all 1194
imp 1104 197
all 1196
* 5 5
* 5 1198
s 1199
= 58 1200
imp 1201 89
all 1202
imp 1203 89
imp 1104 1204
all 1205
* 112 17
* 1207 59
* 148 70
= 1208 1209
all 1210
all 1211
all 1212
all 1213
= 231 127
imp 1215 89
all 1216
imp 1217 89
= 8 127
imp 1219 89
all 1220
imp 1221 89
= 59 263
imp 1223 89
all 1224
imp 1225 89
imp 1222 1226
imp 1104 1227
all 1228
= 25 112
imp 1230 89
all 1231
imp 1232 89
= 7 17
imp 1234 89
all 1235
imp 1236 89
* 168 263
s 1238
* 1239 5
* 256 263
s 1241
* 1242 1
s 1243
= 1240 1244
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
all 1249
imp 1250 89
imp 1237 1251
imp 1233 1252
imp 1229 1253
imp 1218 1254
all 1255
all 1256
all 1257
all 1258
s 70
* 5 1260
+ 1261 1
* 17 1262
s 1263
s 69
* 1265 1260
= 1264 1266
all 1267
all 1268
all 1269
= 59 112
imp 1271 89
all 1272
imp 1273 89
imp 204 1274
imp 1104 1275
all 1276
= 7 112
imp 1278 89
all 1279
imp 1280 89
* 6 127
s 1282
* 1283 1
* 258 17
s 1285
= 1284 1286
imp 1287 89
all 1288
imp 1289 89
imp 1281 1290
all 1291
imp 1292 89
all 1293
imp 1294 89
imp 1277 1295
imp 1100 1296
all 1297
all 1298
s 1162
+ 1207 5
* 1300 1301
+ 17 1302
* 1 1301
+ 1304 17
* 1305 256
+ 1306 5
= 1303 1307
all 1308
all 1309
all 1310
all 1311
* 258 1
= 1313 5
imp 1314 89
all 1315
imp 1316 89
+ 263 5
= 1318 265
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
imp 262 1323
imp 1324 89
imp 1317 1325
imp 272 1326
all 1327
all 1328
all 1329
all 1330
all 1331
= 231 112
imp 1333 89
all 1334
imp 1335 89
= 59 127
imp 1337 89
all 1338
imp 1339 89
imp 1139 1340
imp 1104 1341
all 1342
= 5 265
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
imp 262 1348
imp 1349 89
= 169 263
imp 1351 89
all 1352
imp 1353 89
* 168 448
s 1355
= 7 1356
imp 1357 89
all 1358
imp 1359 89
* 1 1356
+ 1361 5
= 529 1362
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
imp 1360 1367
imp 1368 89
= 112 1362
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
imp 1360 1374
imp 1375 89
imp 1369 1376
imp 1354 1377
all 1378
all 1379
imp 1380 89
imp 1350 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1139 1386
imp 1343 1387
imp 1336 1388
all 1389
all 1390
all 1391
all 1392
imp 347 1222
all 1394
all 1395
all 1396
all 1397
imp 200 1237
all 1399
all 1400
= 411 371
imp 1402 89
all 1403
imp 1404 89
* 410 5
+ 1406 112
= 1407 263
* 410 1
+ 1409 17
= 1410 263
imp 1411 204
imp 1408 1412
imp 1405 1413
all 1414
all 1415
all 1416
all 1417
all 1418
all 1419
= 169 256
imp 1421 89
all 1422
imp 1423 89
+ 1162 17
= 1425 127
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
imp 1424 1430
imp 1431 89
= 1163 127
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
imp 1161 1437
imp 1438 89
imp 1439 104
imp 1432 1440
all 1441
all 1442
all 1443
all 1444
imp 347 1184
all 1446
all 1447
all 1448
all 1449
= 7 258
imp 1451 89
all 1452
imp 1453 89
+ 264 5
= 263 1455
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
imp 1454 1460
imp 1461 89
imp 1462 104
imp 272 1463
all 1464
all 1465
all 1466
all 1467
all 1468
= 128 5
imp 1470 89
all 1471
imp 1472 89
* 168 127
s 1474
= 7 1475
imp 1476 89
all 1477
imp 1478 89
* 1 1475
+ 1480 5
= 112 1481
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
imp 1479 1486
imp 1487 89
imp 1369 1488
imp 1354 1489
all 1490
all 1491
imp 1492 89
all 1493
imp 1494 89
imp 1473 1495
imp 1146 1496
imp 1104 1497
all 1498
all 1499
all 1500
all 1501
s 1406
= 273 1503
imp 1504 89
all 1505
imp 1506 89
* 1 1503
+ 1508 112
= 17 1509
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
imp 1507 1514
imp 1515 89
= 169 448
imp 1517 89
all 1518
imp 1519 89
* 168 529
s 1521
= 7 1522
imp 1523 89
all 1524
imp 1525 89
* 1 1522
+ 1527 5
= 274 1528
imp 1529 89
all 1530
imp 1531 89
imp 1532 89
imp 1526 1533
imp 1534 89
imp 1535 347
imp 1520 1536
all 1537
all 1538
imp 1539 89
imp 1516 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
all 1548
all 1549
all 1550
all 1551
* 168 274
s 1553
= 7 1554
imp 1555 89
all 1556
imp 1557 89
* 1 1554
+ 1559 5
= 291 1560
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
imp 1558 1565
imp 1566 89
imp 1567 1369
imp 1354 1568
all 1569
all 1570
= 169 112
imp 1572 89
all 1573
imp 1574 89
= 263 1481
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
imp 1479 1580
imp 1581 89
imp 1582 1369
imp 1575 1583
imp 1571 1584
all 1585
all 1586
all 1587
all 1588
all 1589
all 1590
all 1591
imp 1520 367
all 1593
all 1594
imp 1516 89
imp 1595 1596
imp 1597 89
imp 1598 89
imp 327 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
= 169 449
imp 1608 89
all 1609
imp 1610 89
imp 1611 367
all 1612
all 1613
* 410 112
s 1615
+ 1616 1
s 410
* 1618 5
s 1619
= 1617 1620
imp 1621 89
all 1622
imp 1623 89
* 1 1620
+ 1625 1615
= 17 1626
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
imp 1624 1631
imp 1632 89
imp 1633 89
imp 1614 1634
imp 1635 89
imp 1636 89
imp 327 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1607 1645
all 1646
all 1647
imp 1607 89
all 1649
imp 1650 89
all 1651
+ 263 112
= 1653 448
= 169 753
imp 1655 89
all 1656
imp 1657 89
imp 1658 367
all 1659
all 1660
s 291
* 1662 5
s 1663
= 372 1664
imp 1665 89
all 1666
imp 1667 89
* 1 1664
+ 1669 263
= 17 1670
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
imp 1668 1675
imp 1676 89
imp 1677 89
imp 1661 1678
imp 1679 89
imp 1680 89
imp 327 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
= 411 277
imp 1690 89
all 1691
imp 1692 89
+ 282 127
= 17 1694
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
imp 1693 1699
imp 1700 89
imp 1701 89
imp 985 1702
imp 1703 89
imp 1704 89
imp 327 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
+ 1017 1
= 1714 448
imp 1715 89
all 1716
imp 1717 89
= 127 0
imp 1718 1719
+ 448 1
= 1721 529
imp 1722 89
all 1723
imp 1724 89
+ 291 112
= 1726 540
= 372 589
imp 1728 89
all 1729
imp 1730 89
+ 594 263
= 17 1732
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
imp 1731 1737
imp 1738 89
imp 1739 89
imp 586 1740
imp 1741 89
imp 1742 89
imp 327 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
= 169 764
imp 1752 89
all 1753
imp 1754 89
imp 1755 367
all 1756
all 1757
* 527 5
s 1759
= 411 1760
imp 1761 89
all 1762
imp 1763 89
* 1 1760
+ 1765 127
= 17 1766
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
imp 1764 1771
imp 1772 89
imp 1773 89
imp 1758 1774
imp 1775 89
imp 1776 89
imp 327 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
* 59 274
= 1786 17
imp 1787 89
imp 476 1788
imp 1789 89
imp 1790 89
imp 1785 1791
imp 1792 89
imp 1793 89
imp 1751 1794
imp 1795 89
imp 1796 89
imp 1727 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1725 1811
imp 1812 89
imp 1720 1813
imp 1814 89
imp 478 1815
imp 476 1816
imp 1713 1817
imp 1689 1818
imp 1654 1819
all 1820
all 1821
all 1822
all 1823
all 1824
all 1825
all 1826
= 51 0
imp 255 1828
+ 0 112
= 1830 127
= 372 1019
imp 1832 89
all 1833
imp 1834 89
+ 1024 263
= 17 1836
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
imp 1835 1841
imp 1842 89
imp 1843 89
imp 1016 1844
imp 1845 89
imp 1846 89
imp 327 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
= 411 238
imp 1856 89
all 1857
imp 1858 89
+ 243 127
= 17 1860
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
imp 1859 1865
imp 1866 89
imp 1867 89
imp 1084 1868
imp 1869 89
imp 1870 89
imp 327 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
* 59 51
= 1880 17
imp 1881 89
imp 476 1882
imp 1883 89
imp 1884 89
imp 1879 1885
imp 1886 89
imp 1887 89
imp 1855 1888
imp 1889 89
imp 1890 89
imp 1831 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 97 1905
imp 1906 89
imp 1829 1907
imp 1908 89
all 1909
imp 186 89
imp 1911 204
all 1912
all 1913
= 273 238
imp 1915 89
all 1916
imp 1917 89
+ 243 112
= 17 1919
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
imp 1918 1924
imp 1925 89
imp 1926 89
imp 1084 1927
imp 1928 89
imp 1929 89
imp 327 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
= 1 51
imp 1938 1939
all 1940
= 273 1620
imp 1942 89
all 1943
imp 1944 89
+ 1625 112
= 17 1946
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
imp 1945 1951
imp 1952 89
imp 1953 89
imp 1614 1954
imp 1955 89
imp 1956 89
imp 327 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
= 169 529
imp 1966 89
all 1967
imp 1968 89
imp 1969 367
all 1970
all 1971
* 371 5
s 1973
= 273 1974
imp 1975 89
all 1976
imp 1977 89
* 1 1974
+ 1979 112
= 17 1980
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
imp 1978 1985
imp 1986 89
imp 1987 89
imp 1972 1988
imp 1989 89
imp 1990 89
imp 327 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
* 168 1
= 5 2000
imp 2001 89
imp 1999 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 1965 2007
all 2008
all 2009
= 411 1974
imp 2011 89
all 2012
imp 2013 89
+ 1979 127
= 17 2015
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
imp 2014 2020
imp 2021 89
imp 2022 89
imp 1972 2023
imp 2024 89
imp 2025 89
imp 327 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 1999 104
imp 2034 2035
all 2036
all 2037
all 2038
imp 476 478
imp 1713 2040
imp 1689 2041
imp 1654 2042
imp 1815 2043
all 2044
all 2045
all 2046
all 2047
all 2048
all 2049
all 2050
+ 256 17
= 2052 127
= 372 127
imp 2054 89
all 2055
imp 2056 89
= 5 0
imp 2057 2058
= 128 263
imp 2060 89
all 2061
imp 2062 89
+ 529 112
= 2064 274
= 169 299
imp 2066 89
all 2067
imp 2068 89
imp 2069 367
all 2070
all 2071
s 753
* 2073 5
s 2074
= 372 2075
imp 2076 89
all 2077
imp 2078 89
* 1 2075
+ 2080 263
= 17 2081
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
imp 2079 2086
imp 2087 89
imp 2088 89
imp 2072 2089
imp 2090 89
imp 2091 89
imp 327 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
= 169 526
imp 2101 89
all 2102
imp 2103 89
imp 2104 367
all 2105
all 2106
* 841 5
s 2108
= 411 2109
imp 2110 89
all 2111
imp 2112 89
* 1 2109
+ 2114 127
= 17 2115
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
imp 2113 2120
imp 2121 89
imp 2122 89
imp 2107 2123
imp 2124 89
imp 2125 89
imp 327 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
* 59 263
= 2135 17
imp 2136 89
imp 476 2137
imp 2138 89
imp 2139 89
imp 2134 2140
imp 2141 89
imp 2142 89
imp 2100 2143
imp 2144 89
imp 2145 89
imp 2065 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
imp 2063 2160
imp 2161 89
imp 2059 2162
imp 2163 89
= 372 410
imp 2165 89
all 2166
imp 2167 89
imp 2168 191
= 411 263
imp 2170 89
all 2171
imp 2172 89
+ 1017 112
= 2174 274
= 169 527
imp 2176 89
all 2177
imp 2178 89
imp 2179 367
all 2180
all 2181
s 841
* 2183 5
s 2184
= 411 2185
imp 2186 89
all 2187
imp 2188 89
* 1 2185
+ 2190 127
= 17 2191
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
imp 2189 2196
imp 2197 89
imp 2198 89
imp 2182 2199
imp 2200 89
imp 2201 89
imp 327 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
imp 2210 482
imp 2211 89
imp 2212 89
imp 2100 2213
imp 2214 89
imp 2215 89
imp 2175 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
imp 2173 2230
imp 2231 89
imp 2169 2232
imp 2233 89
s 371
+ 2235 1
= 2236 410
imp 2237 89
all 2238
imp 2239 89
imp 2240 216
= 2174 275
= 169 587
imp 2243 89
all 2244
imp 2245 89
imp 2246 367
all 2247
all 2248
s 2073
* 2250 5
s 2251
= 372 2252
imp 2253 89
all 2254
imp 2255 89
* 1 2252
+ 2257 263
= 17 2258
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
imp 2256 2263
imp 2264 89
imp 2265 89
imp 2249 2266
imp 2267 89
imp 2268 89
imp 327 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
+ 263 127
* 59 2278
= 2279 17
imp 2280 89
imp 476 2281
imp 2282 89
imp 2283 89
imp 2210 2284
imp 2285 89
imp 2286 89
imp 2277 2287
imp 2288 89
imp 2289 89
imp 2242 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 1405 2304
imp 2305 89
imp 2241 2306
imp 2307 89
imp 2234 2308
imp 2164 2309
imp 2053 2310
all 2311
all 2312
all 2313
all 2314
all 2315
imp 1607 1104
all 2317
all 2318
= 273 17
imp 2320 89
all 2321
imp 2322 89
imp 2323 191
imp 1713 482
imp 2325 89
imp 2326 89
imp 1689 2327
imp 2328 89
imp 2329 89
imp 1654 2330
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
imp 2341 89
all 2342
imp 2343 89
imp 1233 2344
imp 2345 89
imp 2324 2346
imp 2347 89
imp 2348 191
imp 2323 2349
all 2350
all 2351
all 2352
= 411 112
imp 2354 89
all 2355
imp 2356 89
imp 2357 2058
= 113 127
imp 2359 89
all 2360
imp 2361 89
+ 448 112
= 2363 529
= 372 2109
imp 2365 89
all 2366
imp 2367 89
+ 2114 263
= 17 2369
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
imp 2368 2374
imp 2375 89
imp 2376 89
imp 2107 2377
imp 2378 89
imp 2379 89
imp 327 2380
imp 2381 89
imp 2382 89
all 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
= 411 1664
imp 2389 89
all 2390
imp 2391 89
+ 1669 127
= 17 2393
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
imp 2392 2398
imp 2399 89
imp 2400 89
imp 1661 2401
imp 2402 89
imp 2403 89
imp 327 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2412 2140
imp 2413 89
imp 2414 89
imp 2388 2415
imp 2416 89
imp 2417 89
imp 2364 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2362 2432
imp 2433 89
imp 2358 2434
imp 2435 89
imp 2357 191
imp 2412 482
imp 2438 89
imp 2439 89
imp 2388 2440
imp 2441 89
imp 2442 89
imp 2364 2443
imp 2444 89
imp 2445 89
all 2446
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
imp 2362 2457
imp 2458 89
imp 2437 2459
imp 2460 89
imp 2461 104
imp 2436 2462
all 2463
all 2464
all 2465
all 2466
imp 180 1828
= 977 127
imp 1044 1885
imp 2470 89
imp 2471 89
imp 1855 2472
imp 2473 89
imp 2474 89
imp 2469 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 92 2489
imp 2490 89
imp 2468 2491
imp 2492 89
all 2493
= 411 256
imp 2495 89
all 2496
imp 2497 89
imp 2498 191
= 273 127
imp 2500 89
all 2501
imp 2502 89
+ 449 112
= 2504 529
= 169 2073
imp 2506 89
all 2507
imp 2508 89
imp 2509 367
all 2510
all 2511
s 1662
* 2513 5
s 2514
= 411 2515
imp 2516 89
all 2517
imp 2518 89
* 1 2515
+ 2520 127
= 17 2521
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
imp 2519 2526
imp 2527 89
imp 2528 89
imp 2512 2529
imp 2530 89
imp 2531 89
imp 327 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
imp 2540 482
imp 2541 89
imp 2542 89
imp 2388 2543
imp 2544 89
imp 2545 89
imp 2505 2546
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
imp 2557 89
all 2558
imp 2559 89
imp 2503 2560
imp 2561 89
imp 2499 2562
imp 2563 89
+ 1618 1
= 2565 256
imp 2566 89
all 2567
imp 2568 89
imp 2569 216
= 273 410
imp 2571 89
all 2572
imp 2573 89
= 2504 1017
= 372 2185
imp 2576 89
all 2577
imp 2578 89
+ 2190 263
= 17 2580
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
imp 2579 2585
imp 2586 89
imp 2587 89
imp 2182 2588
imp 2589 89
imp 2590 89
imp 327 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2540 2284
imp 2600 89
imp 2601 89
imp 2599 2602
imp 2603 89
imp 2604 89
imp 2575 2605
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
imp 2616 89
all 2617
imp 2618 89
imp 2574 2619
imp 2620 89
imp 2570 2621
imp 2622 89
imp 2564 2623
imp 2436 2624
all 2625
all 2626
all 2627
all 2628
imp 2348 89
all 2630
imp 2631 89
all 2632
all 2633
= 112 507
imp 2635 89
all 2636
imp 2637 89
imp 2638 104
imp 2638 89
imp 2640 2058
imp 2641 89
imp 2639 2642
imp 2643 89
imp 2644 89
imp 2461 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
all 2653
all 2654
= 1714 263
imp 2656 89
all 2657
imp 2658 89
imp 2659 191
+ 263 1
= 2661 529
imp 2662 89
all 2663
imp 2664 89
+ 274 112
= 2666 540
= 411 2075
imp 2668 89
all 2669
imp 2670 89
+ 2080 127
= 17 2672
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
imp 2671 2677
imp 2678 89
imp 2679 89
imp 2072 2680
imp 2681 89
imp 2682 89
imp 327 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2691 482
imp 2692 89
imp 2693 89
imp 1751 2694
imp 2695 89
imp 2696 89
imp 2667 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2665 2711
imp 2712 89
imp 2660 2713
imp 2714 89
= 263 507
imp 2716 89
all 2717
imp 2718 89
imp 2719 512
imp 2719 89
imp 2721 515
imp 2722 89
imp 2720 2723
imp 2724 89
imp 2725 89
imp 2715 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2173 191
= 2661 127
imp 2733 89
all 2734
imp 2735 89
= 2666 529
imp 2388 2694
imp 2738 89
imp 2739 89
imp 2737 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
imp 2736 2754
imp 2755 89
imp 2732 2756
imp 2757 89
imp 2758 668
imp 2759 89
imp 2760 89
imp 2731 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
all 2772
all 2773
all 2774
+ 1662 1
= 2776 274
imp 2777 89
all 2778
imp 2779 89
imp 2780 191
+ 274 1
= 2782 291
imp 2783 89
all 2784
imp 2785 89
+ 753 112
= 2787 526
= 169 296
imp 2789 89
all 2790
imp 2791 89
imp 2792 367
all 2793
all 2794
s 542
* 2796 5
s 2797
= 372 2798
imp 2799 89
all 2800
imp 2801 89
* 1 2798
+ 2803 263
= 17 2804
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
imp 2802 2809
imp 2810 89
imp 2811 89
imp 2795 2812
imp 2813 89
imp 2814 89
imp 327 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
= 169 310
imp 2824 89
all 2825
imp 2826 89
imp 2827 367
all 2828
all 2829
s 764
* 2831 5
s 2832
= 411 2833
imp 2834 89
all 2835
imp 2836 89
* 1 2833
+ 2838 127
= 17 2839
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
imp 2837 2844
imp 2845 89
imp 2846 89
imp 2830 2847
imp 2848 89
imp 2849 89
imp 327 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
imp 2858 482
imp 2859 89
imp 2860 89
imp 2823 2861
imp 2862 89
imp 2863 89
imp 2788 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2786 2878
imp 2879 89
imp 2781 2880
imp 2881 89
= 274 507
imp 2883 89
all 2884
imp 2885 89
imp 2886 512
imp 2886 89
imp 2888 515
imp 2889 89
imp 2887 2890
imp 2891 89
imp 2892 89
imp 2882 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 1718 191
imp 1785 482
imp 2900 89
imp 2901 89
imp 1751 2902
imp 2903 89
imp 2904 89
imp 1727 2905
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
imp 2916 89
all 2917
imp 2918 89
imp 1725 2919
imp 2920 89
imp 2899 2921
imp 2922 89
imp 2923 640
imp 2924 89
imp 2925 89
imp 2898 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
* 410 529
s 2935
= 7 2936
imp 2937 89
all 2938
imp 2939 89
* 1 2936
+ 2941 5
= 274 2942
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
imp 2940 2947
imp 2948 89
imp 2949 668
imp 2950 89
imp 2951 89
imp 2934 2952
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
all 2963
all 2964
all 2965
all 2966
all 2967
= 7 448
imp 2969 89
all 2970
imp 2971 89
+ 2796 1
= 2973 764
imp 2974 89
all 2975
imp 2976 89
imp 2977 191
+ 764 1
= 2979 542
imp 2980 89
all 2981
imp 2982 89
+ 296 112
= 2984 551
= 169 373
imp 2986 89
all 2987
imp 2988 89
imp 2989 367
all 2990
all 2991
s 402
* 2993 5
s 2994
= 372 2995
imp 2996 89
all 2997
imp 2998 89
* 1 2995
+ 3000 263
= 17 3001
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
imp 2999 3006
imp 3007 89
imp 3008 89
imp 2992 3009
imp 3010 89
imp 3011 89
imp 327 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
v n22
= 169 3021
imp 3022 89
all 3023
imp 3024 89
imp 3025 367
all 3026
all 3027
s 312
* 3029 5
s 3030
= 411 3031
imp 3032 89
all 3033
imp 3034 89
* 1 3031
+ 3036 127
= 17 3037
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
imp 3035 3042
imp 3043 89
imp 3044 89
imp 3028 3045
imp 3046 89
imp 3047 89
imp 327 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 3056 482
imp 3057 89
imp 3058 89
imp 3020 3059
imp 3060 89
imp 3061 89
imp 2985 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 2983 3076
imp 3077 89
imp 2978 3078
imp 3079 89
= 764 507
imp 3081 89
all 3082
imp 3083 89
imp 3084 512
imp 3084 89
imp 3086 515
imp 3087 89
imp 3085 3088
imp 3089 89
imp 3090 89
imp 3080 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
+ 587 1
= 3097 529
imp 3098 89
all 3099
imp 3100 89
imp 3101 191
= 535 299
imp 3103 89
all 3104
imp 3105 89
= 541 310
= 372 415
imp 3108 89
all 3109
imp 3110 89
+ 420 263
= 17 3112
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
imp 3111 3117
imp 3118 89
imp 3119 89
imp 409 3120
imp 3121 89
imp 3122 89
imp 327 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 3131 617
imp 3132 89
imp 3133 89
imp 3107 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 3106 3148
imp 3149 89
imp 3102 3150
imp 3151 89
imp 3152 640
imp 3153 89
imp 3154 89
imp 3096 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
* 371 299
s 3164
= 7 3165
imp 3166 89
all 3167
imp 3168 89
* 1 3165
+ 3170 5
= 764 3171
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
imp 3169 3176
imp 3177 89
imp 3178 668
imp 3179 89
imp 3180 89
imp 3163 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 3189 698
imp 3190 89
imp 3191 89
imp 272 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 2972 3200
all 3201
imp 3202 89
imp 2022 3203
imp 3204 89
imp 3205 89
imp 251 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
= 842 291
imp 3215 89
all 3216
imp 3217 89
imp 3218 191
+ 291 1
= 3220 540
imp 3221 89
all 3222
imp 3223 89
+ 526 112
= 3225 299
= 411 2798
imp 3227 89
all 3228
imp 3229 89
+ 2803 127
= 17 3231
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
imp 3230 3236
imp 3237 89
imp 3238 89
imp 2795 3239
imp 3240 89
imp 3241 89
imp 327 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 3250 482
imp 3251 89
imp 3252 89
imp 887 3253
imp 3254 89
imp 3255 89
imp 3226 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 3224 3270
imp 3271 89
imp 3219 3272
imp 3273 89
= 291 507
imp 3275 89
all 3276
imp 3277 89
imp 3278 512
imp 3278 89
imp 3280 515
imp 3281 89
imp 3279 3282
imp 3283 89
imp 3284 89
imp 3274 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
+ 275 1
= 3291 529
imp 3292 89
all 3293
imp 3294 89
imp 3295 191
= 535 274
imp 3297 89
all 3298
imp 3299 89
= 541 753
= 372 2833
imp 3302 89
all 3303
imp 3304 89
+ 2838 263
= 17 3306
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
imp 3305 3311
imp 3312 89
imp 3313 89
imp 2830 3314
imp 3315 89
imp 3316 89
imp 327 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 3325 617
imp 3326 89
imp 3327 89
imp 3301 3328
imp 3329 89
imp 3330 89
all 3331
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
imp 3300 3342
imp 3343 89
imp 3296 3344
imp 3345 89
imp 3346 640
imp 3347 89
imp 3348 89
imp 3290 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
* 371 274
s 3358
= 7 3359
imp 3360 89
all 3361
imp 3362 89
* 1 3359
+ 3364 5
= 291 3365
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
imp 3363 3370
imp 3371 89
imp 3372 668
imp 3373 89
imp 3374 89
imp 3357 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
s 977
+ 3384 1
* 2235 5
s 3386
= 3385 3387
imp 3388 89
all 3389
imp 3390 89
* 1 3387
+ 3392 977
= 17 3393
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
imp 3391 3398
imp 3399 89
= 7 449
imp 3401 89
all 3402
imp 3403 89
imp 3404 3200
all 3405
imp 3406 89
imp 3400 3407
imp 3408 89
imp 3409 89
imp 251 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3383 3418
imp 3214 3419
all 3420
all 3421
all 3422
all 3423
all 3424
all 3425
all 3426
= 7 263
imp 3428 89
all 3429
imp 3430 89
+ 2831 1
= 3432 299
imp 3433 89
all 3434
imp 3435 89
imp 3436 191
= 305 764
imp 3438 89
all 3439
imp 3440 89
= 311 296
= 372 3031
imp 3443 89
all 3444
imp 3445 89
+ 3036 263
= 17 3447
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
imp 3446 3452
imp 3453 89
imp 3454 89
imp 3028 3455
imp 3456 89
imp 3457 89
imp 327 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
imp 3466 485
imp 3467 89
imp 3468 89
imp 3442 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3441 3483
imp 3484 89
imp 3437 3485
imp 3486 89
imp 3487 520
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3492 643
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
* 371 526
s 3501
= 7 3502
imp 3503 89
all 3504
imp 3505 89
* 1 3502
+ 3507 5
= 299 3508
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
imp 3506 3513
imp 3514 89
imp 3515 668
imp 3516 89
imp 3517 89
imp 3500 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 3526 698
imp 3527 89
imp 3528 89
imp 272 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3431 3537
all 3538
imp 3539 89
imp 1516 3540
imp 3541 89
imp 3542 89
imp 251 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
all 3554
all 3555
all 3556
all 3557
all 3558
= 273 2075
imp 3560 89
all 3561
imp 3562 89
+ 2080 112
= 17 3564
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
imp 3563 3569
imp 3570 89
= 7 526
imp 3572 89
all 3573
imp 3574 89
+ 3029 1
= 3576 299
imp 3577 89
all 3578
imp 3579 89
imp 3580 191
= 305 312
imp 3582 89
all 3583
imp 3584 89
= 311 373
v n28
= 169 3587
imp 3588 89
all 3589
imp 3590 89
imp 3591 367
all 3592
all 3593
v n26
s 3595
* 3596 5
s 3597
= 372 3598
imp 3599 89
all 3600
imp 3601 89
* 1 3598
+ 3603 263
= 17 3604
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
imp 3602 3609
imp 3610 89
imp 3611 89
imp 3594 3612
imp 3613 89
imp 3614 89
imp 327 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
imp 3623 485
imp 3624 89
imp 3625 89
imp 3586 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 3585 3640
imp 3641 89
imp 3581 3642
imp 3643 89
imp 3644 520
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 3649 643
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
* 371 551
s 3658
= 7 3659
imp 3660 89
all 3661
imp 3662 89
* 1 3659
+ 3664 5
= 412 3665
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
imp 3663 3670
imp 3671 89
imp 3672 668
imp 3673 89
imp 3674 89
imp 3657 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 3683 698
imp 3684 89
imp 3685 89
imp 272 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 3575 3694
all 3695
imp 3696 89
imp 3571 3697
imp 3698 89
imp 3699 89
imp 251 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3708 698
imp 3709 89
imp 3710 89
imp 272 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 2972 3719
all 3720
imp 3721 89
imp 2022 3722
imp 3723 89
imp 3724 89
imp 251 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
= 7 529
imp 3734 89
all 3735
imp 3736 89
= 2973 299
imp 3738 89
all 3739
imp 3740 89
imp 3741 191
= 305 542
imp 3743 89
all 3744
imp 3745 89
= 311 551
imp 3020 485
imp 3748 89
imp 3749 89
imp 3747 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 3746 3764
imp 3765 89
imp 3742 3766
imp 3767 89
imp 3768 520
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 3773 643
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3781 3181
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3789 698
imp 3790 89
imp 3791 89
imp 272 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3737 3800
all 3801
imp 3802 89
imp 464 3803
imp 3804 89
imp 3805 89
imp 251 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3404 3719
all 3815
imp 3816 89
imp 3400 3817
imp 3818 89
imp 3819 89
imp 251 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 3814 3828
imp 3733 3829
all 3830
all 3831
all 3832
all 3833
all 3834
all 3835
all 3836
= 273 2109
imp 3838 89
all 3839
imp 3840 89
+ 2114 112
= 17 3842
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
imp 3841 3847
imp 3848 89
= 7 753
imp 3850 89
all 3851
imp 3852 89
+ 413 1
= 3854 299
imp 3855 89
all 3856
imp 3857 89
imp 3858 191
= 305 412
imp 3860 89
all 3861
imp 3862 89
= 311 3021
v n27
= 169 3865
imp 3866 89
all 3867
imp 3868 89
imp 3869 367
all 3870
all 3871
s 328
* 3873 5
s 3874
= 372 3875
imp 3876 89
all 3877
imp 3878 89
* 1 3875
+ 3880 263
= 17 3881
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
imp 3879 3886
imp 3887 89
imp 3888 89
imp 3872 3889
imp 3890 89
imp 3891 89
imp 327 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 3900 485
imp 3901 89
imp 3902 89
imp 3864 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3863 3917
imp 3918 89
imp 3859 3919
imp 3920 89
imp 3921 520
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3926 643
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
* 371 296
s 3935
= 7 3936
imp 3937 89
all 3938
imp 3939 89
* 1 3936
+ 3941 5
= 551 3942
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
imp 3940 3947
imp 3948 89
imp 3949 668
imp 3950 89
imp 3951 89
imp 3934 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 3960 698
imp 3961 89
imp 3962 89
imp 272 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 3853 3971
all 3972
imp 3973 89
imp 3849 3974
imp 3975 89
imp 3976 89
imp 251 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 3985 698
imp 3986 89
imp 3987 89
imp 272 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3431 3996
all 3997
imp 3998 89
imp 1516 3999
imp 4000 89
imp 4001 89
imp 251 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
= 7 371
imp 4014 89
all 4015
imp 4016 89
imp 4017 3996
all 4018
imp 4019 89
imp 1953 4020
imp 4021 89
imp 4022 89
imp 251 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 4013 4034
all 4035
= 273 1664
imp 4037 89
all 4038
imp 4039 89
+ 1669 112
= 17 4041
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
imp 4040 4046
imp 4047 89
= 7 540
imp 4049 89
all 4050
imp 4051 89
+ 552 1
= 4053 299
imp 4054 89
all 4055
imp 4056 89
imp 4057 191
= 305 551
imp 4059 89
all 4060
imp 4061 89
= 311 402
= 169 3595
imp 4064 89
all 4065
imp 4066 89
imp 4067 367
all 4068
all 4069
v n24
s 4071
* 4072 5
s 4073
= 372 4074
imp 4075 89
all 4076
imp 4077 89
* 1 4074
+ 4079 263
= 17 4080
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
imp 4078 4085
imp 4086 89
imp 4087 89
imp 4070 4088
imp 4089 89
imp 4090 89
imp 327 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 4099 485
imp 4100 89
imp 4101 89
imp 4063 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4062 4116
imp 4117 89
imp 4058 4118
imp 4119 89
imp 4120 520
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 4125 643
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
* 371 310
s 4134
= 7 4135
imp 4136 89
all 4137
imp 4138 89
* 1 4135
+ 4140 5
= 296 4141
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
imp 4139 4146
imp 4147 89
imp 4148 668
imp 4149 89
imp 4150 89
imp 4133 4151
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 698
imp 4160 89
imp 4161 89
imp 272 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 4052 4170
all 4171
imp 4172 89
imp 4048 4173
imp 4174 89
imp 4175 89
imp 251 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
imp 4184 698
imp 4185 89
imp 4186 89
imp 272 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 255 4195
all 4196
imp 4197 89
imp 1926 4198
imp 4199 89
imp 4200 89
imp 251 4201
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
ind 4013
hyp
spec 4210 0 4214
imp 295 4170
all 4216
imp 4217 89
imp 290 4218
imp 4219 89
imp 4220 89
imp 251 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4229 698
imp 4230 89
imp 4231 89
imp 272 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
imp 255 4240
all 4241
imp 4242 89
imp 251 4243
imp 4244 89
imp 4245 89
imp 251 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
all 4252
imp 4253 89
imp 651 3952
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 4262 698
imp 4263 89
imp 4264 89
imp 272 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
imp 295 4273
all 4274
imp 4275 89
imp 290 4276
imp 4277 89
imp 4278 89
imp 251 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 4287 698
imp 4288 89
imp 4289 89
imp 272 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 255 4298
all 4299
imp 4300 89
imp 251 4301
imp 4302 89
imp 4303 89
imp 251 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
imp 4309 89
all 4310
imp 4311 89
all 4312
= 412 659
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
imp 657 4318
imp 4319 89
imp 4320 668
imp 4321 89
imp 4322 89
imp 651 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 4331 698
imp 4332 89
imp 4333 89
imp 272 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
imp 295 4342
all 4343
imp 4344 89
imp 290 4345
imp 4346 89
imp 4347 89
imp 251 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
imp 4356 698
imp 4357 89
imp 4358 89
imp 272 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
imp 255 4367
all 4368
imp 4369 89
imp 251 4370
imp 4371 89
imp 4372 89
imp 251 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
all 4381
all 4382
spec 751 112 4214
spec 4383 17 4384
spec 4313 5 4385
spec 4254 1 4386
mp 748 4215 4387
intro 4388
mp 4212 4213 4389
= 273 3387
imp 4391 89
all 4392
imp 4393 89
+ 3392 112
= 17 4395
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
imp 4394 4400
imp 4401 89
imp 4402 3817
imp 4403 89
imp 4404 89
imp 251 4405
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
imp 3814 89
all 4417
+ 860 1
= 4419 764
imp 4420 89
all 4421
imp 4422 89
imp 4423 191
= 2979 310
imp 4425 89
all 4426
imp 4427 89
= 2984 412
= 169 4071
imp 4430 89
all 4431
imp 4432 89
imp 4433 367
all 4434
all 4435
s 3021
* 4437 5
s 4438
= 372 4439
imp 4440 89
all 4441
imp 4442 89
* 1 4439
+ 4444 263
= 17 4445
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
imp 4443 4450
imp 4451 89
imp 4452 89
imp 4436 4453
imp 4454 89
imp 4455 89
imp 327 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
imp 4464 3059
imp 4465 89
imp 4466 89
imp 4429 4467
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
imp 4478 89
all 4479
imp 4480 89
imp 4428 4481
imp 4482 89
imp 4424 4483
imp 4484 89
imp 4485 3091
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4490 3155
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
* 371 764
s 4499
= 7 4500
imp 4501 89
all 4502
imp 4503 89
* 1 4500
+ 4505 5
= 542 4506
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
imp 4504 4511
imp 4512 89
imp 4513 668
imp 4514 89
imp 4515 89
imp 4498 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
imp 4524 698
imp 4525 89
imp 4526 89
imp 272 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
imp 3431 4535
all 4536
imp 4537 89
imp 1516 4538
imp 4539 89
imp 4540 89
imp 251 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
imp 3431 709
all 4553
imp 4554 89
imp 1516 4555
imp 4556 89
imp 4557 89
imp 251 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
all 4569
imp 3500 4151
imp 4571 89
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
imp 4578 698
imp 4579 89
imp 4580 89
imp 272 4581
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 3431 4589
all 4590
imp 4591 89
imp 1516 4592
imp 4593 89
imp 4594 89
imp 251 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
all 4606
all 4607
= 551 3508
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
imp 3506 4613
imp 4614 89
imp 4615 668
imp 4616 89
imp 4617 89
imp 3500 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
imp 4626 698
imp 4627 89
imp 4628 89
imp 272 4629
imp 4630 89
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
imp 3431 4637
all 4638
imp 4639 89
imp 1516 4640
imp 4641 89
imp 4642 89
imp 251 4643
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
all 4654
all 4655
all 4656
spec 3558 263 4214
spec 4657 127 4658
spec 4608 112 4659
spec 4570 5 4660
spec 4552 17 4661
s 449
* 4663 5
s 4664
= 273 4665
imp 4666 89
all 4667
imp 4668 89
* 1 4665
+ 4670 112
= 17 4671
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
imp 4669 4676
imp 4677 89
= 7 1017
imp 4679 89
all 4680
imp 4681 89
= 273 1760
imp 4683 89
all 4684
imp 4685 89
+ 1765 112
= 17 4687
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
imp 4686 4692
imp 4693 89
= 7 299
imp 4695 89
all 4696
imp 4697 89
+ 2993 1
= 4699 299
imp 4700 89
all 4701
imp 4702 89
imp 4703 191
= 305 402
imp 4705 89
all 4706
imp 4707 89
= 311 4071
v n29
= 169 4710
imp 4711 89
all 4712
imp 4713 89
imp 4714 367
all 4715
all 4716
s 3865
* 4718 5
s 4719
= 372 4720
imp 4721 89
all 4722
imp 4723 89
* 1 4720
+ 4725 263
= 17 4726
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
imp 4724 4731
imp 4732 89
imp 4733 89
imp 4717 4734
imp 4735 89
imp 4736 89
imp 327 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4745 485
imp 4746 89
imp 4747 89
imp 4709 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
imp 4708 4762
imp 4763 89
imp 4704 4764
imp 4765 89
imp 4766 520
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
imp 4771 643
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
* 371 412
s 4780
= 7 4781
imp 4782 89
all 4783
imp 4784 89
* 1 4781
+ 4786 5
= 312 4787
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
imp 4785 4792
imp 4793 89
imp 4794 668
imp 4795 89
imp 4796 89
imp 4779 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
imp 4805 698
imp 4806 89
imp 4807 89
imp 272 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
imp 4698 4816
all 4817
imp 4818 89
imp 4694 4819
imp 4820 89
imp 4821 89
imp 251 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 4830 698
imp 4831 89
imp 4832 89
imp 272 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
imp 4682 4841
all 4842
imp 4843 89
imp 4678 4844
imp 4845 89
imp 4846 89
imp 251 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
spec 4856 8 4214
= 372 451
imp 4860 89
all 4861
imp 4862 89
+ 456 263
= 17 4864
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
imp 4863 4869
imp 4870 89
imp 3737 4841
all 4872
imp 4873 89
imp 4871 4874
imp 4875 89
imp 4876 89
imp 251 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
= 273 1019
imp 4886 89
all 4887
imp 4888 89
+ 1024 112
= 17 4890
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
imp 4889 4895
imp 4896 89
= 7 274
imp 4898 89
all 4899
imp 4900 89
imp 4901 4535
all 4902
imp 4903 89
imp 4897 4904
imp 4905 89
imp 4906 89
imp 251 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
s 1653
+ 4916 1
= 4917 4665
imp 4918 89
all 4919
imp 4920 89
+ 4670 1653
= 17 4922
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
imp 4921 4927
imp 4928 89
imp 4929 4844
imp 4930 89
imp 4931 89
imp 251 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
imp 4915 4940
imp 4885 4941
= 273 589
imp 4943 89
all 4944
imp 4945 89
+ 594 112
= 17 4947
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
imp 4946 4952
imp 4953 89
= 7 764
imp 4955 89
all 4956
imp 4957 89
+ 4437 1
= 4959 299
imp 4960 89
all 4961
imp 4962 89
imp 4963 191
= 305 3021
imp 4965 89
all 4966
imp 4967 89
= 311 328
v n30
= 169 4970
imp 4971 89
all 4972
imp 4973 89
imp 4974 367
all 4975
all 4976
s 3587
* 4978 5
s 4979
= 372 4980
imp 4981 89
all 4982
imp 4983 89
* 1 4980
+ 4985 263
= 17 4986
imp 4987 89
all 4988
imp 4989 89
imp 4990 89
imp 4984 4991
imp 4992 89
imp 4993 89
imp 4977 4994
imp 4995 89
imp 4996 89
imp 327 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
all 5003
imp 5004 89
imp 5005 485
imp 5006 89
imp 5007 89
imp 4969 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
imp 4968 5022
imp 5023 89
imp 4964 5024
imp 5025 89
imp 5026 520
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
imp 5031 643
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
* 371 312
s 5040
= 7 5041
imp 5042 89
all 5043
imp 5044 89
* 1 5041
+ 5046 5
= 402 5047
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
imp 5045 5052
imp 5053 89
imp 5054 668
imp 5055 89
imp 5056 89
imp 5039 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 5065 698
imp 5066 89
imp 5067 89
imp 272 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
all 5074
imp 5075 89
imp 4958 5076
all 5077
imp 5078 89
imp 4954 5079
imp 5080 89
imp 5081 89
imp 251 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
imp 5090 698
imp 5091 89
imp 5092 89
imp 272 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
imp 4901 5101
all 5102
imp 5103 89
imp 1032 5104
imp 5105 89
imp 5106 89
imp 251 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
= 298 542
imp 5116 89
all 5117
imp 5118 89
imp 5119 191
+ 542 1
= 5121 296
imp 5122 89
all 5123
imp 5124 89
+ 551 112
= 5126 312
= 411 2995
imp 5128 89
all 5129
imp 5130 89
+ 3000 127
= 17 5132
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
imp 5131 5137
imp 5138 89
imp 5139 89
imp 2992 5140
imp 5141 89
imp 5142 89
imp 327 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
imp 5151 482
imp 5152 89
imp 5153 89
imp 401 5154
imp 5155 89
imp 5156 89
imp 5127 5157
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
imp 5168 89
all 5169
imp 5170 89
imp 5125 5171
imp 5172 89
imp 5120 5173
imp 5174 89
= 542 507
imp 5176 89
all 5177
imp 5178 89
imp 5179 512
imp 5179 89
imp 5181 515
imp 5182 89
imp 5180 5183
imp 5184 89
imp 5185 89
imp 5175 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
= 3432 529
imp 5192 89
all 5193
imp 5194 89
imp 5195 191
= 535 764
imp 5197 89
all 5198
imp 5199 89
= 541 296
imp 3466 617
imp 5202 89
imp 5203 89
imp 5201 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 5200 5218
imp 5219 89
imp 5196 5220
imp 5221 89
imp 5222 640
imp 5223 89
imp 5224 89
imp 5191 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 5233 671
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
imp 5241 698
imp 5242 89
imp 5243 89
imp 272 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 295 5252
all 5253
imp 5254 89
imp 290 5255
imp 5256 89
imp 5257 89
imp 251 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
s 1017
* 5267 5
s 5268
= 3385 5269
imp 5270 89
all 5271
imp 5272 89
* 1 5269
+ 5274 977
= 17 5275
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
imp 5273 5280
imp 5281 89
= 7 275
imp 5283 89
all 5284
imp 5285 89
imp 5286 5101
all 5287
imp 5288 89
imp 5282 5289
imp 5290 89
imp 5291 89
imp 251 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 5266 5300
imp 5115 5301
all 5302
= 273 2833
imp 5304 89
all 5305
imp 5306 89
+ 2838 112
= 17 5308
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
imp 5307 5313
imp 5314 89
= 7 542
imp 5316 89
all 5317
imp 5318 89
+ 374 1
= 5320 299
imp 5321 89
all 5322
imp 5323 89
imp 5324 191
= 305 373
imp 5326 89
all 5327
imp 5328 89
= 311 3595
v n31
= 169 5331
imp 5332 89
all 5333
imp 5334 89
imp 5335 367
all 5336
all 5337
s 4710
* 5339 5
s 5340
= 372 5341
imp 5342 89
all 5343
imp 5344 89
* 1 5341
+ 5346 263
= 17 5347
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
imp 5345 5352
imp 5353 89
imp 5354 89
imp 5338 5355
imp 5356 89
imp 5357 89
imp 327 5358
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
imp 5366 485
imp 5367 89
imp 5368 89
imp 5330 5369
imp 5370 89
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
all 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
imp 5329 5383
imp 5384 89
imp 5325 5385
imp 5386 89
imp 5387 520
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
imp 5392 643
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
* 371 402
s 5401
= 7 5402
imp 5403 89
all 5404
imp 5405 89
* 1 5402
+ 5407 5
= 3021 5408
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
imp 5406 5413
imp 5414 89
imp 5415 668
imp 5416 89
imp 5417 89
imp 5400 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
all 5424
imp 5425 89
imp 5426 698
imp 5427 89
imp 5428 89
imp 272 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
imp 5319 5437
all 5438
imp 5439 89
imp 5315 5440
imp 5441 89
imp 5442 89
imp 251 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
imp 5451 698
imp 5452 89
imp 5453 89
imp 272 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 2972 5462
all 5463
imp 5464 89
imp 2022 5465
imp 5466 89
imp 5467 89
imp 251 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 3404 5462
all 5477
imp 5478 89
imp 3400 5479
imp 5480 89
imp 5481 89
imp 251 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
imp 4184 5490
imp 5476 5491
all 5492
all 5493
+ 4072 1
= 5495 299
imp 5496 89
all 5497
imp 5498 89
imp 5499 191
= 305 4071
imp 5501 89
all 5502
imp 5503 89
= 311 3865
v n32
= 169 5506
imp 5507 89
all 5508
imp 5509 89
imp 5510 367
all 5511
all 5512
s 4970
* 5514 5
s 5515
= 372 5516
imp 5517 89
all 5518
imp 5519 89
* 1 5516
+ 5521 263
= 17 5522
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
imp 5520 5527
imp 5528 89
imp 5529 89
imp 5513 5530
imp 5531 89
imp 5532 89
imp 327 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
imp 5541 485
imp 5542 89
imp 5543 89
imp 5505 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
imp 5504 5558
imp 5559 89
imp 5500 5560
imp 5561 89
imp 5562 520
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 5567 643
imp 5568 89
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
all 5573
imp 5574 89
* 371 3021
s 5576
= 7 5577
imp 5578 89
all 5579
imp 5580 89
* 1 5577
+ 5582 5
= 373 5583
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
imp 5581 5588
imp 5589 89
imp 5590 668
imp 5591 89
imp 5592 89
imp 5575 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 5601 698
imp 5602 89
imp 5603 89
imp 272 5604
imp 5605 89
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
imp 3575 5612
all 5613
imp 5614 89
imp 3571 5615
imp 5616 89
imp 5617 89
imp 251 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
all 5624
imp 5625 89
imp 5626 698
imp 5627 89
imp 5628 89
imp 272 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 2972 5637
all 5638
imp 5639 89
imp 2022 5640
imp 5641 89
imp 5642 89
imp 251 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
imp 3737 3971
all 5652
imp 5653 89
imp 464 5654
imp 5655 89
imp 5656 89
imp 251 5657
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
imp 3404 5637
all 5666
imp 5667 89
imp 3400 5668
imp 5669 89
imp 5670 89
imp 251 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
imp 5665 5679
imp 5651 5680
all 5681
all 5682
all 5683
* 371 373
s 5685
= 7 5686
imp 5687 89
all 5688
imp 5689 89
* 1 5686
+ 5691 5
= 4071 5692
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
imp 5690 5697
imp 5698 89
imp 5699 668
imp 5700 89
imp 5701 89
imp 3657 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
imp 5710 698
imp 5711 89
imp 5712 89
imp 272 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
imp 3575 5721
all 5722
imp 5723 89
imp 3571 5724
imp 5725 89
imp 5726 89
imp 251 5727
imp 5728 89
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
imp 5735 698
imp 5736 89
imp 5737 89
imp 272 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
imp 2972 5746
all 5747
imp 5748 89
imp 2022 5749
imp 5750 89
imp 5751 89
imp 251 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 3781 3675
imp 5761 89
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
imp 5768 698
imp 5769 89
imp 5770 89
imp 272 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
imp 3737 5779
all 5780
imp 5781 89
imp 464 5782
imp 5783 89
imp 5784 89
imp 251 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
imp 3404 5746
all 5794
imp 5795 89
imp 3400 5796
imp 5797 89
imp 5798 89
imp 251 5799
imp 5800 89
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
imp 5793 5807
imp 5760 5808
all 5809
all 5810
all 5811
all 5812
= 328 3665
imp 5814 89
all 5815
imp 5816 89
imp 5817 89
imp 3663 5818
imp 5819 89
imp 5820 668
imp 5821 89
imp 5822 89
imp 3657 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
imp 5831 698
imp 5832 89
imp 5833 89
imp 272 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
imp 3575 5842
all 5843
imp 5844 89
imp 3571 5845
imp 5846 89
imp 5847 89
imp 251 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
imp 5856 698
imp 5857 89
imp 5858 89
imp 272 5859
imp 5860 89
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
imp 2972 5867
all 5868
imp 5869 89
imp 2022 5870
imp 5871 89
imp 5872 89
imp 251 5873
imp 5874 89
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
all 5879
imp 5880 89
= 312 3171
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
imp 3169 5886
imp 5887 89
imp 5888 668
imp 5889 89
imp 5890 89
imp 3781 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 5899 698
imp 5900 89
imp 5901 89
imp 272 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
imp 5907 89
all 5908
imp 5909 89
imp 3737 5910
all 5911
imp 5912 89
imp 464 5913
imp 5914 89
imp 5915 89
imp 251 5916
imp 5917 89
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
imp 3404 5867
all 5925
imp 5926 89
imp 3400 5927
imp 5928 89
imp 5929 89
imp 251 5930
imp 5931 89
imp 5932 89
all 5933
imp 5934 89
imp 5935 89
all 5936
imp 5937 89
imp 5924 5938
imp 5881 5939
all 5940
all 5941
all 5942
all 5943
all 5944
spec 3836 448 4214
spec 5945 263 5946
spec 5813 127 5947
spec 5684 112 5948
spec 5494 17 5949
spec 5303 5 5950
spec 4942 1 5951
mp 3733 5952 4214
mp 3814 5953 4214
mp 3828 4859 5954
intro 5955
mp 4858 4214 5956
intro 5957
gen 5958
mp 4418 4662 5959
intro 5960
dne 5961
mp 4416 4214 5962
intro 5963
gen 5964
mp 4012 4214 5965
intro 5966
dne 5967
intro 5968
gen 5969
mp 4036 4390 5970
gen 5971
gen 5972
gen 5973
gen 5974
intro 5975
s 2278
+ 5977 1
= 5978 4665
imp 5979 89
all 5980
imp 5981 89
+ 4670 2278
= 17 5983
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
imp 5982 5988
imp 5989 89
imp 5990 4844
imp 5991 89
imp 5992 89
imp 251 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
+ 448 263
s 6002
+ 6003 1
= 6004 5269
imp 6005 89
all 6006
imp 6007 89
+ 5274 6002
= 17 6009
imp 6010 89
all 6011
imp 6012 89
imp 6013 89
imp 6008 6014
imp 6015 89
imp 6016 5289
imp 6017 89
imp 6018 89
imp 251 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
all 6025
imp 6026 89
= 169 1662
imp 6028 89
all 6029
imp 6030 89
= 7 1239
imp 6032 89
all 6033
imp 6034 89
* 1 1239
+ 6036 5
= 448 6037
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
imp 6035 6042
imp 6043 89
imp 6044 347
imp 6031 6045
all 6046
all 6047
imp 6048 89
imp 6016 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
all 6055
s 275
* 6057 5
s 6058
= 273 6059
imp 6060 89
all 6061
imp 6062 89
* 1 6059
+ 6064 112
= 17 6065
imp 6066 89
all 6067
imp 6068 89
imp 6069 89
imp 6063 6070
imp 6071 89
= 169 841
imp 6073 89
all 6074
imp 6075 89
imp 1369 347
imp 6076 6077
all 6078
all 6079
imp 6080 89
imp 6072 6081
imp 6082 89
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
all 6087
imp 6088 89
+ 112 17
= 291 1528
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
imp 1526 6095
imp 6096 89
imp 6097 347
imp 1520 6098
all 6099
all 6100
imp 6101 89
imp 1516 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
all 6108
imp 6109 89
all 6110
all 6111
spec 1551 5 4214
spec 6112 1 6113
spec 1549 410 6114
spec 6089 6090 6115
+ 529 448
s 6117
+ 6118 1
= 6119 6059
imp 6120 89
all 6121
imp 6122 89
+ 6064 6117
= 17 6124
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
imp 6123 6129
imp 6130 89
= 7 1662
imp 6132 89
all 6133
imp 6134 89
imp 6135 5462
all 6136
imp 6137 89
imp 6131 6138
imp 6139 89
imp 6140 89
imp 251 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
+ 274 529
s 6150
+ 6151 1
= 6152 2515
imp 6153 89
all 6154
imp 6155 89
+ 2520 6150
= 17 6157
imp 6158 89
all 6159
imp 6160 89
imp 6161 89
imp 6156 6162
imp 6163 89
= 7 841
imp 6165 89
all 6166
imp 6167 89
= 273 2798
imp 6169 89
all 6170
imp 6171 89
+ 2803 112
= 17 6173
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
imp 6172 6178
imp 6179 89
= 7 310
imp 6181 89
all 6182
imp 6183 89
imp 6184 5612
all 6185
imp 6186 89
imp 6180 6187
imp 6188 89
imp 6189 89
imp 251 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
imp 6198 698
imp 6199 89
imp 6200 89
imp 272 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
all 6207
imp 6208 89
imp 6168 6209
all 6210
imp 6211 89
imp 6164 6212
imp 6213 89
imp 6214 89
imp 251 6215
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
all 6221
imp 6222 89
= 112 244
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
imp 242 6228
imp 6229 89
= 112 6124
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
imp 6123 6235
imp 6236 89
= 448 265
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
imp 262 6242
imp 6243 89
= 448 690
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
imp 688 6249
imp 6250 89
imp 6251 89
imp 5451 6252
imp 6253 89
imp 6254 89
imp 6244 6255
imp 6256 89
imp 6257 89
all 6258
imp 6259 89
imp 6260 89
all 6261
imp 6262 89
imp 6135 6263
all 6264
imp 6265 89
imp 6237 6266
imp 6267 89
imp 6268 89
imp 6230 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
spec 6221 5 4214
spec 6272 1 4214
* 51 112
s 6277
= 231 6278
imp 6279 89
all 6280
imp 6281 89
* 1 6278
+ 6283 0
= 127 6284
imp 6285 89
all 6286
imp 6287 89
imp 6288 89
imp 6282 6289
imp 6290 89
= 231 1017
imp 6292 89
all 6293
imp 6294 89
= 231 275
imp 6296 89
all 6297
imp 6298 89
* 51 127
s 6300
= 7 6301
imp 6302 89
all 6303
imp 6304 89
* 1 6301
+ 6306 5
= 263 6307
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
imp 6305 6312
imp 6313 89
* 51 17
s 6315
= 7 6316
imp 6317 89
all 6318
imp 6319 89
* 1 6316
+ 6321 5
= 112 6322
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
imp 6320 6327
imp 6328 89
imp 6314 6329
imp 6299 6330
spec 6047 0 4214
spec 6331 0 6332
spec 235 448 4214
mp 6295 6333 6334
mp 6291 6335 4214
mp 251 4214 6336
mp 6016 4214 4214
= 1 529
imp 6339 89
* 256 448
s 6341
= 169 6342
imp 6343 89
all 6344
imp 6345 89
* 1 6342
+ 6347 17
= 529 6348
imp 6349 89
all 6350
imp 6351 89
imp 6352 89
imp 6346 6353
imp 6354 89
* 682 448
s 6356
= 681 6357
imp 6358 89
all 6359
imp 6360 89
* 1 6357
+ 6362 18
= 529 6363
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
imp 6361 6368
imp 6369 89
imp 6370 89
imp 5090 6371
imp 6372 89
imp 6373 89
imp 6355 6374
imp 6375 89
imp 6376 89
all 6377
imp 6378 89
imp 6379 89
all 6380
* 256 529
s 6382
= 169 6383
imp 6384 89
all 6385
imp 6386 89
* 1 6383
+ 6388 17
= 274 6389
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
imp 6387 6394
imp 6395 89
* 682 529
s 6397
= 681 6398
imp 6399 89
all 6400
imp 6401 89
* 1 6398
+ 6403 18
= 274 6404
imp 6405 89
all 6406
imp 6407 89
imp 6408 89
imp 6402 6409
imp 6410 89
imp 6411 89
imp 5451 6412
imp 6413 89
imp 6414 89
imp 6396 6415
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 295 6423
spec 6424 1 4214
mp 4901 6425 4214
* 410 263
s 6427
= 169 6428
imp 6429 89
all 6430
imp 6431 89
* 1 6428
+ 6433 17
= 448 6434
imp 6435 89
all 6436
imp 6437 89
imp 6438 89
imp 6432 6439
imp 6440 89
= 5320 764
imp 6442 89
all 6443
imp 6444 89
imp 6445 191
= 2979 373
imp 6447 89
all 6448
imp 6449 89
= 2984 3595
imp 5366 3059
imp 6452 89
imp 6453 89
imp 6451 6454
imp 6455 89
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
imp 6450 6468
imp 6469 89
imp 6446 6470
imp 6471 89
imp 6472 3091
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
imp 6477 3155
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
imp 6485 5418
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
imp 6493 698
imp 6494 89
imp 6495 89
imp 272 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
imp 5319 6504
all 6505
imp 6506 89
imp 5315 6507
imp 6508 89
imp 6509 89
imp 251 6510
imp 6511 89
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
* 1618 263
s 6519
= 681 6520
imp 6521 89
all 6522
imp 6523 89
* 1 6520
+ 6525 18
= 448 6526
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
imp 6524 6531
imp 6532 89
imp 6533 89
imp 6518 6534
imp 6535 89
imp 6536 89
imp 6441 6537
imp 6538 89
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
all 6543
imp 6544 89
* 371 448
s 6546
= 169 6547
imp 6548 89
all 6549
imp 6550 89
* 1 6547
+ 6552 17
= 529 6553
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
imp 6551 6558
imp 6559 89
= 5495 542
imp 6561 89
all 6562
imp 6563 89
imp 6564 191
= 5121 4071
imp 6566 89
all 6567
imp 6568 89
= 5126 3865
imp 5541 5154
imp 6571 89
imp 6572 89
imp 6570 6573
imp 6574 89
imp 6575 89
all 6576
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
imp 6569 6587
imp 6588 89
imp 6565 6589
imp 6590 89
imp 6591 5186
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
imp 6596 5225
imp 6597 89
imp 6598 89
all 6599
imp 6600 89
imp 6601 89
all 6602
imp 6603 89
imp 6604 5593
imp 6605 89
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
all 6610
imp 6611 89
imp 6612 698
imp 6613 89
imp 6614 89
imp 272 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
imp 6184 6623
all 6624
imp 6625 89
imp 6180 6626
imp 6627 89
imp 6628 89
imp 251 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
all 6635
imp 6636 89
* 2235 448
s 6638
= 681 6639
imp 6640 89
all 6641
imp 6642 89
* 1 6639
+ 6644 18
= 529 6645
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
imp 6643 6650
imp 6651 89
imp 6652 89
imp 6637 6653
imp 6654 89
imp 6655 89
imp 6560 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
all 6662
imp 6663 89
= 273 6428
imp 6665 89
all 6666
imp 6667 89
+ 6433 112
= 448 6669
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
imp 6668 6674
imp 6675 89
s 135
+ 6677 1
= 6678 6520
imp 6679 89
all 6680
imp 6681 89
+ 6525 135
= 448 6683
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
imp 6682 6688
imp 6689 89
imp 6690 89
imp 6518 6691
imp 6692 89
imp 6693 89
imp 6676 6694
imp 6695 89
imp 6696 89
all 6697
imp 6698 89
spec 6662 5 4214
spec 6697 1 4214
= 273 841
imp 6702 89
all 6703
imp 6704 89
= 411 2073
imp 6706 89
all 6707
imp 6708 89
= 7 6428
imp 6710 89
all 6711
imp 6712 89
+ 6433 5
= 448 6714
imp 6715 89
all 6716
imp 6717 89
imp 6718 89
imp 6713 6719
imp 6720 89
imp 2949 6721
imp 6709 6722
imp 2179 1568
all 6724
spec 6725 17 4214
spec 6723 5 6726
mp 6705 6727 4214
mp 6355 6728 4214
mp 272 4214 6729
mp 5090 4214 4214
+ 682 1
= 6732 841
imp 6733 89
all 6734
imp 6735 89
= 2565 2073
imp 6737 89
all 6738
imp 6739 89
* 1618 529
s 6741
= 7 6742
imp 6743 89
all 6744
imp 6745 89
* 1 6742
+ 6747 5
= 274 6748
imp 6749 89
all 6750
imp 6751 89
imp 6752 89
imp 6746 6753
imp 6754 89
= 7 6520
imp 6756 89
all 6757
imp 6758 89
+ 6525 5
= 448 6760
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
imp 6759 6765
imp 6766 89
imp 6755 6767
imp 6740 6768
spec 6725 168 4214
spec 6769 8 6770
= 273 540
imp 6772 89
all 6773
imp 6774 89
= 411 5
imp 6776 89
all 6777
imp 6778 89
= 2565 6
imp 6780 89
all 6781
imp 6782 89
imp 6779 6783
spec 175 168 4214
spec 6784 291 6785
mp 6775 6786 4214
mp 6736 6771 6787
mp 6370 6788 4214
mp 697 6731 6789
intro 6790
mp 5092 6730 6791
intro 6792
mp 5095 6701 6793
intro 6794
mp 6699 6700 6795
intro 6796
intro 6797
mp 6370 4214 4214
intro 6799
intro 6800
mp 6372 4214 6801
intro 6802
dne 6803
mp 6370 6798 6804
intro 6805
intro 6731
intro 6807
mp 6372 4214 6808
intro 6809
dne 6810
mp 5090 6806 6811
intro 6812
mp 6373 4214 4214
intro 6814
intro 6815
mp 6375 4214 6816
intro 6817
dne 6818
mp 6373 6813 6819
intro 6820
mp 6355 4214 4214
intro 6822
intro 6823
mp 6375 4214 6824
intro 6825
dne 6826
mp 6355 6821 6827
intro 6828
mp 6376 6829 4214
mp 6664 4214 6830
intro 6831
gen 6832
mp 6378 4214 6833
intro 6834
dne 6835
mp 6545 4214 6836
intro 6837
gen 6838
mp 6381 6426 6839
intro 6840
dne 6841
intro 6842
= 8 274
imp 6844 89
all 6845
imp 6846 89
spec 210 1 4214
spec 209 529 6848
spec 1127 1 4214
spec 1126 529 6850
mp 5286 6851 4214
mp 6847 6849 6852
mp 6340 6853 4214
mp 4901 6843 6854
mp 5101 4214 6855
intro 6856
= 169 1242
imp 6858 89
all 6859
imp 6860 89
* 1 1242
+ 6862 17
= 448 6863
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
imp 6861 6868
imp 6869 89
* 682 263
s 6871
= 681 6872
imp 6873 89
all 6874
imp 6875 89
* 1 6872
+ 6877 18
= 448 6878
imp 6879 89
all 6880
imp 6881 89
imp 6882 89
imp 6876 6883
imp 6884 89
imp 6885 89
imp 5451 6886
imp 6887 89
imp 6888 89
imp 6870 6889
imp 6890 89
imp 6891 89
all 6892
imp 6893 89
imp 6894 89
all 6895
imp 6896 89
= 1 5
refl 1
law 6899
subst 6898 1 529 4214 6900
* 1662 112
s 6902
= 3291 6903
imp 6904 89
all 6905
imp 6906 89
* 1 6903
+ 6908 274
= 127 6909
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
imp 6907 6914
imp 6915 89
= 4699 412
imp 6917 89
all 6918
imp 6919 89
imp 6920 191
+ 412 1
= 6922 402
imp 6923 89
all 6924
imp 6925 89
+ 3021 112
= 6927 4071
= 411 3875
imp 6929 89
all 6930
imp 6931 89
+ 3880 127
= 17 6933
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
imp 6932 6938
imp 6939 89
imp 6940 89
imp 3872 6941
imp 6942 89
imp 6943 89
imp 327 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
imp 6952 482
imp 6953 89
imp 6954 89
imp 4745 6955
imp 6956 89
imp 6957 89
imp 6928 6958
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
imp 6969 89
all 6970
imp 6971 89
imp 6926 6972
imp 6973 89
imp 6921 6974
imp 6975 89
= 412 507
imp 6977 89
all 6978
imp 6979 89
imp 6980 512
imp 6980 89
imp 6982 515
imp 6983 89
imp 6981 6984
imp 6985 89
imp 6986 89
imp 6976 6987
imp 6988 89
imp 6989 89
all 6990
imp 6991 89
= 4053 529
imp 6993 89
all 6994
imp 6995 89
imp 6996 191
= 535 551
imp 6998 89
all 6999
imp 7000 89
= 541 402
imp 4099 617
imp 7003 89
imp 7004 89
imp 7002 7005
imp 7006 89
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
imp 7001 7019
imp 7020 89
imp 6997 7021
imp 7022 89
imp 7023 640
imp 7024 89
imp 7025 89
imp 6992 7026
imp 7027 89
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
all 7032
imp 7033 89
imp 7034 4797
imp 7035 89
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
all 7040
imp 7041 89
imp 7042 698
imp 7043 89
imp 7044 89
imp 272 7045
imp 7046 89
imp 7047 89
all 7048
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
imp 4698 7053
all 7054
imp 7055 89
imp 4694 7056
imp 7057 89
imp 7058 89
imp 251 7059
imp 7060 89
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
all 7065
imp 7066 89
+ 274 5
s 7068
+ 7069 1
* 2513 112
s 7071
= 7070 7072
imp 7073 89
all 7074
imp 7075 89
* 1 7072
+ 7077 7068
= 127 7078
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
imp 7076 7083
imp 7084 89
imp 7085 89
imp 7067 7086
imp 7087 89
imp 7088 89
imp 6916 7089
imp 7090 89
imp 7091 89
all 7092
imp 7093 89
* 841 127
s 7095
= 169 7096
imp 7097 89
all 7098
imp 7099 89
* 1 7096
+ 7101 17
= 263 7102
imp 7103 89
all 7104
imp 7105 89
imp 7106 89
imp 7100 7107
imp 7108 89
= 4959 312
imp 7110 89
all 7111
imp 7112 89
imp 7113 191
+ 312 1
= 7115 3021
imp 7116 89
all 7117
imp 7118 89
+ 373 112
= 7120 328
= 411 3598
imp 7122 89
all 7123
imp 7124 89
+ 3603 127
= 17 7126
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
imp 7125 7131
imp 7132 89
imp 7133 89
imp 3594 7134
imp 7135 89
imp 7136 89
imp 327 7137
imp 7138 89
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
all 7143
imp 7144 89
imp 7145 482
imp 7146 89
imp 7147 89
imp 5005 7148
imp 7149 89
imp 7150 89
imp 7121 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
all 7157
imp 7158 89
imp 7159 89
all 7160
imp 7161 89
imp 7162 89
all 7163
imp 7164 89
imp 7119 7165
imp 7166 89
imp 7114 7167
imp 7168 89
= 312 507
imp 7170 89
all 7171
imp 7172 89
imp 7173 512
imp 7173 89
imp 7175 515
imp 7176 89
imp 7174 7177
imp 7178 89
imp 7179 89
imp 7169 7180
imp 7181 89
imp 7182 89
all 7183
imp 7184 89
= 3854 529
imp 7186 89
all 7187
imp 7188 89
imp 7189 191
= 535 412
imp 7191 89
all 7192
imp 7193 89
= 541 3021
imp 3900 617
imp 7196 89
imp 7197 89
imp 7195 7198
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
imp 7209 89
all 7210
imp 7211 89
imp 7194 7212
imp 7213 89
imp 7190 7214
imp 7215 89
imp 7216 640
imp 7217 89
imp 7218 89
imp 7185 7219
imp 7220 89
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
all 7225
imp 7226 89
imp 7227 5057
imp 7228 89
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
imp 7235 698
imp 7236 89
imp 7237 89
imp 272 7238
imp 7239 89
imp 7240 89
all 7241
imp 7242 89
imp 7243 89
all 7244
imp 7245 89
imp 4958 7246
all 7247
imp 7248 89
imp 4954 7249
imp 7250 89
imp 7251 89
imp 251 7252
imp 7253 89
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
all 7258
imp 7259 89
* 2183 127
s 7261
= 681 7262
imp 7263 89
all 7264
imp 7265 89
* 1 7262
+ 7267 18
= 263 7268
imp 7269 89
all 7270
imp 7271 89
imp 7272 89
imp 7266 7273
imp 7274 89
imp 7275 89
imp 7260 7276
imp 7277 89
imp 7278 89
imp 7109 7279
imp 7280 89
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
spec 7285 448 4214
* 275 17
s 7287
= 1714 7288
imp 7289 89
all 7290
imp 7291 89
* 1 7288
+ 7293 529
= 112 7294
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
imp 7292 7299
imp 7300 89
= 3291 2075
imp 7302 89
all 7303
imp 7304 89
+ 2080 274
= 17 7306
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
imp 7305 7311
imp 7312 89
= 3576 551
imp 7314 89
all 7315
imp 7316 89
imp 7317 191
+ 551 1
= 7319 312
imp 7320 89
all 7321
imp 7322 89
+ 402 112
= 7324 373
= 411 4074
imp 7326 89
all 7327
imp 7328 89
+ 4079 127
= 17 7330
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
imp 7329 7335
imp 7336 89
imp 7337 89
imp 4070 7338
imp 7339 89
imp 7340 89
imp 327 7341
imp 7342 89
imp 7343 89
all 7344
imp 7345 89
imp 7346 89
all 7347
imp 7348 89
imp 7349 482
imp 7350 89
imp 7351 89
imp 3623 7352
imp 7353 89
imp 7354 89
imp 7325 7355
imp 7356 89
imp 7357 89
all 7358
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
imp 7323 7369
imp 7370 89
imp 7318 7371
imp 7372 89
= 551 507
imp 7374 89
all 7375
imp 7376 89
imp 7377 512
imp 7377 89
imp 7379 515
imp 7380 89
imp 7378 7381
imp 7382 89
imp 7383 89
imp 7373 7384
imp 7385 89
imp 7386 89
all 7387
imp 7388 89
= 298 529
imp 7390 89
all 7391
imp 7392 89
imp 7393 191
= 535 296
imp 7395 89
all 7396
imp 7397 89
= 541 312
imp 401 617
imp 7400 89
imp 7401 89
imp 7399 7402
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
all 7408
imp 7409 89
imp 7410 89
all 7411
imp 7412 89
imp 7413 89
all 7414
imp 7415 89
imp 7398 7416
imp 7417 89
imp 7394 7418
imp 7419 89
imp 7420 640
imp 7421 89
imp 7422 89
imp 7389 7423
imp 7424 89
imp 7425 89
all 7426
imp 7427 89
imp 7428 89
all 7429
imp 7430 89
imp 7431 3675
imp 7432 89
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
all 7437
imp 7438 89
imp 7439 698
imp 7440 89
imp 7441 89
imp 272 7442
imp 7443 89
imp 7444 89
all 7445
imp 7446 89
imp 7447 89
all 7448
imp 7449 89
imp 3575 7450
all 7451
imp 7452 89
imp 7313 7453
imp 7454 89
imp 7455 89
imp 251 7456
imp 7457 89
imp 7458 89
all 7459
imp 7460 89
imp 7461 89
all 7462
imp 7463 89
* 6057 17
s 7465
= 6119 7466
imp 7467 89
all 7468
imp 7469 89
* 1 7466
+ 7471 6117
= 112 7472
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
imp 7470 7477
imp 7478 89
imp 7479 89
imp 7464 7480
imp 7481 89
imp 7482 89
imp 7301 7483
imp 7484 89
spec 7092 263 4214
* 275 127
s 7487
= 1714 7488
imp 7489 89
all 7490
imp 7491 89
* 1 7488
+ 7493 529
= 263 7494
imp 7495 89
all 7496
imp 7497 89
imp 7498 89
imp 7492 7499
imp 7500 89
= 3291 275
imp 7502 89
all 7503
imp 7504 89
= 2776 1662
imp 7506 89
all 7507
imp 7508 89
* 1662 263
s 7510
= 7 7511
imp 7512 89
all 7513
imp 7514 89
* 1 7511
+ 7516 5
= 448 7517
imp 7518 89
all 7519
imp 7520 89
imp 7521 89
imp 7515 7522
imp 7523 89
= 7 6903
imp 7525 89
all 7526
imp 7527 89
+ 6908 5
= 127 7529
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
imp 7528 7534
imp 7535 89
imp 7524 7536
imp 7509 7537
imp 1369 1582
imp 6076 7539
all 7540
spec 7541 529 4214
spec 7538 448 7542
spec 92 1017 4214
mp 7505 7543 7544
mp 7501 7545 4214
mp 7301 4214 7546
mp 7464 4214 4214
mp 7479 7548 4214
intro 7549
mp 7482 7547 7550
intro 7551
mp 7485 7486 7552
intro 7553
mp 7094 7286 7554
intro 7555
subst 6897 529 1 6901 7556
mp 5101 4214 7557
intro 7558
mp 6340 6857 7559
intro 7560
dne 7561
intro 7562
gen 7563
mp 5288 6338 7564
intro 7565
mp 6018 6337 7566
intro 7567
mp 6021 6276 7568
intro 7569
mp 6274 6275 7570
intro 7571
intro 7572
mp 6048 4214 4214
intro 7574
intro 7575
mp 6050 4214 7576
intro 7577
dne 7578
mp 6048 7573 7579
intro 7580
intro 6338
intro 7582
mp 6050 4214 7583
intro 7584
dne 7585
mp 6016 7581 7586
intro 7587
mp 6051 7588 4214
mp 6223 4214 7589
intro 7590
gen 7591
mp 6053 4214 7592
intro 7593
dne 7594
mp 6149 4214 7595
intro 7596
gen 7597
mp 6056 6116 7598
intro 7599
dne 7600
intro 7601
mp 3721 4214 4214
intro 7603
intro 7604
mp 3723 4214 7605
intro 7606
dne 7607
mp 3721 7602 7608
intro 7609
mp 2022 4214 4214
intro 7611
intro 7612
mp 3723 4214 7613
intro 7614
dne 7615
mp 2022 7610 7616
intro 7617
mp 3724 4214 4214
intro 7619
intro 7620
mp 3726 4214 7621
intro 7622
dne 7623
mp 3724 7618 7624
intro 7625
mp 251 4214 4214
intro 7627
intro 7628
mp 3726 4214 7629
intro 7630
dne 7631
mp 251 7626 7632
intro 7633
mp 3727 7634 4214
mp 6027 4214 7635
intro 7636
gen 7637
mp 3729 4214 7638
intro 7639
dne 7640
mp 6001 4214 7641
intro 7642
gen 7643
mp 3732 4214 7644
intro 7645
dne 7646
intro 7647
intro 7648
gen 7649
gen 7650
gen 7651
gen 7652
gen 7653
gen 7654
gen 7655
mp 3837 5976 7656
intro 7657
imp 4017 3537
all 7659
imp 7660 89
imp 1953 7661
imp 7662 89
imp 7663 89
imp 251 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
imp 7669 89
all 7670
imp 7671 89
imp 7672 89
all 7673
imp 7674 89
imp 3554 7675
all 7676
= 3097 526
imp 7678 89
all 7679
imp 7680 89
imp 7681 191
+ 526 1
= 7683 299
imp 7684 89
all 7685
imp 7686 89
+ 542 112
= 7688 310
= 411 554
imp 7690 89
all 7691
imp 7692 89
+ 559 127
= 17 7694
imp 7695 89
all 7696
imp 7697 89
imp 7698 89
imp 7693 7699
imp 7700 89
imp 7701 89
imp 550 7702
imp 7703 89
imp 7704 89
imp 327 7705
imp 7706 89
imp 7707 89
all 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
imp 7713 482
imp 7714 89
imp 7715 89
imp 3131 7716
imp 7717 89
imp 7718 89
imp 7689 7719
imp 7720 89
imp 7721 89
all 7722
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
imp 7687 7733
imp 7734 89
imp 7682 7735
imp 7736 89
= 526 507
imp 7738 89
all 7739
imp 7740 89
imp 7741 512
imp 7741 89
imp 7743 515
imp 7744 89
imp 7742 7745
imp 7746 89
imp 7747 89
imp 7737 7748
imp 7749 89
imp 7750 89
all 7751
imp 7752 89
+ 2073 1
= 7754 529
imp 7755 89
all 7756
imp 7757 89
imp 7758 191
= 535 753
imp 7760 89
all 7761
imp 7762 89
= 541 764
= 372 775
imp 7765 89
all 7766
imp 7767 89
+ 780 263
= 17 7769
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
imp 7768 7774
imp 7775 89
imp 7776 89
imp 773 7777
imp 7778 89
imp 7779 89
imp 327 7780
imp 7781 89
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
imp 7788 617
imp 7789 89
imp 7790 89
imp 7764 7791
imp 7792 89
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
all 7797
imp 7798 89
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
imp 7763 7805
imp 7806 89
imp 7759 7807
imp 7808 89
imp 7809 640
imp 7810 89
imp 7811 89
imp 7753 7812
imp 7813 89
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
all 7818
imp 7819 89
* 371 753
s 7821
= 7 7822
imp 7823 89
all 7824
imp 7825 89
* 1 7822
+ 7827 5
= 526 7828
imp 7829 89
all 7830
imp 7831 89
imp 7832 89
imp 7826 7833
imp 7834 89
imp 7835 668
imp 7836 89
imp 7837 89
imp 7820 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
imp 7843 89
all 7844
imp 7845 89
imp 7846 698
imp 7847 89
imp 7848 89
imp 272 7849
imp 7850 89
imp 7851 89
all 7852
imp 7853 89
imp 7854 89
all 7855
imp 7856 89
imp 255 7857
all 7858
imp 7859 89
imp 1926 7860
imp 7861 89
imp 7862 89
imp 251 7863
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
ind 3554
spec 7872 0 4214
= 3097 753
imp 7877 89
all 7878
imp 7879 89
imp 7880 191
= 759 299
imp 7882 89
all 7883
imp 7884 89
= 765 310
imp 3131 803
imp 7887 89
imp 7888 89
imp 7886 7889
imp 7890 89
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
all 7895
imp 7896 89
imp 7897 89
all 7898
imp 7899 89
imp 7900 89
all 7901
imp 7902 89
imp 7885 7903
imp 7904 89
imp 7881 7905
imp 7906 89
imp 7907 835
imp 7908 89
imp 7909 89
all 7910
imp 7911 89
imp 7912 911
imp 7913 89
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
all 7918
imp 7919 89
imp 7920 7838
imp 7921 89
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
all 7926
imp 7927 89
imp 7928 698
imp 7929 89
imp 7930 89
imp 272 7931
imp 7932 89
imp 7933 89
all 7934
imp 7935 89
imp 7936 89
all 7937
imp 7938 89
imp 255 7939
all 7940
imp 7941 89
imp 251 7942
imp 7943 89
imp 7944 89
imp 251 7945
imp 7946 89
imp 7947 89
all 7948
imp 7949 89
imp 7950 89
all 7951
imp 7952 89
imp 919 3518
imp 7954 89
imp 7955 89
all 7956
imp 7957 89
imp 7958 89
all 7959
imp 7960 89
imp 7961 698
imp 7962 89
imp 7963 89
imp 272 7964
imp 7965 89
imp 7966 89
all 7967
imp 7968 89
imp 7969 89
all 7970
imp 7971 89
imp 255 7972
all 7973
imp 7974 89
imp 251 7975
imp 7976 89
imp 7977 89
imp 251 7978
imp 7979 89
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
all 7986
= 764 927
imp 7988 89
all 7989
imp 7990 89
imp 7991 89
imp 925 7992
imp 7993 89
imp 7994 668
imp 7995 89
imp 7996 89
imp 919 7997
imp 7998 89
imp 7999 89
all 8000
imp 8001 89
imp 8002 89
all 8003
imp 8004 89
imp 8005 698
imp 8006 89
imp 8007 89
imp 272 8008
imp 8009 89
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
all 8014
imp 8015 89
imp 255 8016
all 8017
imp 8018 89
imp 251 8019
imp 8020 89
imp 8021 89
imp 251 8022
imp 8023 89
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
all 8028
imp 8029 89
all 8030
all 8031
spec 973 112 4214
spec 8032 17 8033
spec 7987 5 8034
spec 7953 1 8035
mp 970 7876 8036
intro 8037
mp 7874 7875 8038
imp 4402 3407
imp 8040 89
imp 8041 89
imp 251 8042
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
imp 3383 89
all 8054
= 7754 540
imp 8056 89
all 8057
imp 8058 89
imp 8059 191
+ 540 1
= 8061 753
imp 8062 89
all 8063
imp 8064 89
+ 299 112
= 8066 764
= 411 862
imp 8068 89
all 8069
imp 8070 89
+ 867 127
= 17 8072
imp 8073 89
all 8074
imp 8075 89
imp 8076 89
imp 8071 8077
imp 8078 89
imp 8079 89
imp 859 8080
imp 8081 89
imp 8082 89
imp 327 8083
imp 8084 89
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
all 8089
imp 8090 89
imp 8091 482
imp 8092 89
imp 8093 89
imp 7788 8094
imp 8095 89
imp 8096 89
imp 8067 8097
imp 8098 89
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
all 8103
imp 8104 89
imp 8105 89
all 8106
imp 8107 89
imp 8108 89
all 8109
imp 8110 89
imp 8065 8111
imp 8112 89
imp 8060 8113
imp 8114 89
= 540 507
imp 8116 89
all 8117
imp 8118 89
imp 8119 512
imp 8119 89
imp 8121 515
imp 8122 89
imp 8120 8123
imp 8124 89
imp 8125 89
imp 8115 8126
imp 8127 89
imp 8128 89
all 8129
imp 8130 89
= 2776 448
imp 8132 89
all 8133
imp 8134 89
imp 8135 191
= 1721 291
imp 8137 89
all 8138
imp 8139 89
= 1726 526
imp 2823 2902
imp 8142 89
imp 8143 89
imp 8141 8144
imp 8145 89
imp 8146 89
all 8147
imp 8148 89
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
all 8153
imp 8154 89
imp 8155 89
all 8156
imp 8157 89
imp 8140 8158
imp 8159 89
imp 8136 8160
imp 8161 89
imp 8162 640
imp 8163 89
imp 8164 89
imp 8131 8165
imp 8166 89
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
* 410 291
s 8174
= 7 8175
imp 8176 89
all 8177
imp 8178 89
* 1 8175
+ 8180 5
= 540 8181
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
imp 8179 8186
imp 8187 89
imp 8188 668
imp 8189 89
imp 8190 89
imp 8173 8191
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
= 528 274
imp 8203 89
all 8204
imp 8205 89
imp 8206 191
= 2782 526
imp 8208 89
all 8209
imp 8210 89
= 2787 542
imp 579 2861
imp 8213 89
imp 8214 89
imp 8212 8215
imp 8216 89
imp 8217 89
all 8218
imp 8219 89
imp 8220 89
all 8221
imp 8222 89
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
all 8227
imp 8228 89
imp 8211 8229
imp 8230 89
imp 8207 8231
imp 8232 89
imp 8233 2893
imp 8234 89
imp 8235 89
all 8236
imp 8237 89
imp 8238 2926
imp 8239 89
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
all 8244
imp 8245 89
* 410 540
s 8247
= 7 8248
imp 8249 89
all 8250
imp 8251 89
* 1 8248
+ 8253 5
= 753 8254
imp 8255 89
all 8256
imp 8257 89
imp 8258 89
imp 8252 8259
imp 8260 89
imp 8261 668
imp 8262 89
imp 8263 89
imp 8246 8264
imp 8265 89
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
all 8270
imp 8271 89
imp 8272 89
all 8273
imp 8274 89
all 8275
* 410 753
s 8277
= 7 8278
imp 8279 89
all 8280
imp 8281 89
* 1 8278
+ 8283 5
= 526 8284
imp 8285 89
all 8286
imp 8287 89
imp 8288 89
imp 8282 8289
imp 8290 89
imp 8291 668
imp 8292 89
imp 8293 89
imp 2934 8294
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
all 8305
all 8306
= 299 2942
imp 8308 89
all 8309
imp 8310 89
imp 8311 89
imp 2940 8312
imp 8313 89
imp 8314 668
imp 8315 89
imp 8316 89
imp 2934 8317
imp 8318 89
imp 8319 89
all 8320
imp 8321 89
imp 8322 89
all 8323
imp 8324 89
imp 8325 89
all 8326
imp 8327 89
all 8328
all 8329
all 8330
spec 2967 263 4214
spec 8331 127 8332
spec 8307 112 8333
spec 8276 17 8334
spec 8202 5 8335
= 4419 542
imp 8337 89
all 8338
imp 8339 89
imp 8340 191
= 5121 310
imp 8342 89
all 8343
imp 8344 89
= 5126 412
imp 4464 5154
imp 8347 89
imp 8348 89
imp 8346 8349
imp 8350 89
imp 8351 89
all 8352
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
imp 8345 8363
imp 8364 89
imp 8341 8365
imp 8366 89
imp 8367 5186
imp 8368 89
imp 8369 89
all 8370
imp 8371 89
imp 8372 5225
imp 8373 89
imp 8374 89
all 8375
imp 8376 89
imp 8377 89
all 8378
imp 8379 89
imp 8380 4516
imp 8381 89
imp 8382 89
all 8383
imp 8384 89
imp 8385 89
all 8386
imp 8387 89
imp 8388 698
imp 8389 89
imp 8390 89
imp 272 8391
imp 8392 89
imp 8393 89
all 8394
imp 8395 89
imp 8396 89
all 8397
imp 8398 89
imp 4682 8399
all 8400
imp 8401 89
imp 4678 8402
imp 8403 89
imp 8404 89
imp 251 8405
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
spec 8414 8 4214
imp 3737 8399
all 8418
imp 8419 89
imp 4871 8420
imp 8421 89
imp 8422 89
imp 251 8423
imp 8424 89
imp 8425 89
all 8426
imp 8427 89
imp 8428 89
all 8429
imp 8430 89
imp 2882 640
imp 8432 89
imp 8433 89
imp 8131 8434
imp 8435 89
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
all 8440
imp 8441 89
* 449 291
s 8443
= 7 8444
imp 8445 89
all 8446
imp 8447 89
* 1 8444
+ 8449 5
= 540 8450
imp 8451 89
all 8452
imp 8453 89
imp 8454 89
imp 8448 8455
imp 8456 89
imp 8457 668
imp 8458 89
imp 8459 89
imp 8442 8460
imp 8461 89
imp 8462 89
all 8463
imp 8464 89
imp 8465 89
all 8466
imp 8467 89
imp 4929 8402
imp 8469 89
imp 8470 89
imp 251 8471
imp 8472 89
imp 8473 89
all 8474
imp 8475 89
imp 8476 89
all 8477
imp 8478 89
imp 8468 8479
imp 8431 8480
= 298 310
imp 8482 89
all 8483
imp 8484 89
imp 8485 191
+ 310 1
= 8487 296
imp 8488 89
all 8489
imp 8490 89
+ 412 112
= 8492 312
= 411 4439
imp 8494 89
all 8495
imp 8496 89
+ 4444 127
= 17 8498
imp 8499 89
all 8500
imp 8501 89
imp 8502 89
imp 8497 8503
imp 8504 89
imp 8505 89
imp 4436 8506
imp 8507 89
imp 8508 89
imp 327 8509
imp 8510 89
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
all 8515
imp 8516 89
imp 8517 482
imp 8518 89
imp 8519 89
imp 401 8520
imp 8521 89
imp 8522 89
imp 8493 8523
imp 8524 89
imp 8525 89
all 8526
imp 8527 89
imp 8528 89
all 8529
imp 8530 89
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
all 8535
imp 8536 89
imp 8491 8537
imp 8538 89
imp 8486 8539
imp 8540 89
= 310 507
imp 8542 89
all 8543
imp 8544 89
imp 8545 512
imp 8545 89
imp 8547 515
imp 8548 89
imp 8546 8549
imp 8550 89
imp 8551 89
imp 8541 8552
imp 8553 89
imp 8554 89
all 8555
imp 8556 89
= 2973 529
imp 8558 89
all 8559
imp 8560 89
imp 8561 191
= 535 542
imp 8563 89
all 8564
imp 8565 89
= 541 551
imp 3020 617
imp 8568 89
imp 8569 89
imp 8567 8570
imp 8571 89
imp 8572 89
all 8573
imp 8574 89
imp 8575 89
all 8576
imp 8577 89
imp 8578 89
all 8579
imp 8580 89
imp 8581 89
all 8582
imp 8583 89
imp 8566 8584
imp 8585 89
imp 8562 8586
imp 8587 89
imp 8588 640
imp 8589 89
imp 8590 89
imp 8557 8591
imp 8592 89
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
all 8597
imp 8598 89
imp 8599 671
imp 8600 89
imp 8601 89
all 8602
imp 8603 89
imp 8604 89
all 8605
imp 8606 89
imp 8607 698
imp 8608 89
imp 8609 89
imp 272 8610
imp 8611 89
imp 8612 89
all 8613
imp 8614 89
imp 8615 89
all 8616
imp 8617 89
imp 4901 8618
all 8619
imp 8620 89
imp 1032 8621
imp 8622 89
imp 8623 89
imp 251 8624
imp 8625 89
imp 8626 89
all 8627
imp 8628 89
imp 8629 89
all 8630
imp 8631 89
imp 3274 640
imp 8633 89
imp 8634 89
imp 840 8635
imp 8636 89
imp 8637 89
all 8638
imp 8639 89
imp 8640 89
all 8641
imp 8642 89
* 1017 540
s 8644
= 7 8645
imp 8646 89
all 8647
imp 8648 89
* 1 8645
+ 8650 5
= 753 8651
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
imp 8649 8656
imp 8657 89
imp 8658 668
imp 8659 89
imp 8660 89
imp 8643 8661
imp 8662 89
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
all 8667
imp 8668 89
imp 5286 8618
all 8670
imp 8671 89
imp 5282 8672
imp 8673 89
imp 8674 89
imp 251 8675
imp 8676 89
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
all 8681
imp 8682 89
imp 8669 8683
imp 8632 8684
all 8685
= 4053 296
imp 8687 89
all 8688
imp 8689 89
imp 8690 191
+ 296 1
= 8692 551
imp 8693 89
all 8694
imp 8695 89
+ 312 112
= 8697 402
= 411 376
imp 8699 89
all 8700
imp 8701 89
+ 381 127
= 17 8703
imp 8704 89
all 8705
imp 8706 89
imp 8707 89
imp 8702 8708
imp 8709 89
imp 8710 89
imp 370 8711
imp 8712 89
imp 8713 89
imp 327 8714
imp 8715 89
imp 8716 89
all 8717
imp 8718 89
imp 8719 89
all 8720
imp 8721 89
imp 8722 482
imp 8723 89
imp 8724 89
imp 4099 8725
imp 8726 89
imp 8727 89
imp 8698 8728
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
imp 8696 8742
imp 8743 89
imp 8691 8744
imp 8745 89
= 296 507
imp 8747 89
all 8748
imp 8749 89
imp 8750 512
imp 8750 89
imp 8752 515
imp 8753 89
imp 8751 8754
imp 8755 89
imp 8756 89
imp 8746 8757
imp 8758 89
imp 8759 89
all 8760
imp 8761 89
= 4419 529
imp 8763 89
all 8764
imp 8765 89
imp 8766 191
= 535 310
imp 8768 89
all 8769
imp 8770 89
= 541 412
imp 4464 617
imp 8773 89
imp 8774 89
imp 8772 8775
imp 8776 89
imp 8777 89
all 8778
imp 8779 89
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
all 8784
imp 8785 89
imp 8786 89
all 8787
imp 8788 89
imp 8771 8789
imp 8790 89
imp 8767 8791
imp 8792 89
imp 8793 640
imp 8794 89
imp 8795 89
imp 8762 8796
imp 8797 89
imp 8798 89
all 8799
imp 8800 89
imp 8801 89
all 8802
imp 8803 89
imp 8804 4151
imp 8805 89
imp 8806 89
all 8807
imp 8808 89
imp 8809 89
all 8810
imp 8811 89
imp 8812 698
imp 8813 89
imp 8814 89
imp 272 8815
imp 8816 89
imp 8817 89
all 8818
imp 8819 89
imp 8820 89
all 8821
imp 8822 89
imp 2972 8823
all 8824
imp 8825 89
imp 2022 8826
imp 8827 89
imp 8828 89
imp 251 8829
imp 8830 89
imp 8831 89
all 8832
imp 8833 89
imp 8834 89
all 8835
imp 8836 89
imp 3404 8823
all 8838
imp 8839 89
imp 3400 8840
imp 8841 89
imp 8842 89
imp 251 8843
imp 8844 89
imp 8845 89
all 8846
imp 8847 89
imp 8848 89
all 8849
imp 8850 89
imp 7846 8851
imp 8837 8852
all 8853
all 8854
= 3854 764
imp 8856 89
all 8857
imp 8858 89
imp 8859 191
= 2979 412
imp 8861 89
all 8862
imp 8863 89
= 2984 3021
imp 3900 3059
imp 8866 89
imp 8867 89
imp 8865 8868
imp 8869 89
imp 8870 89
all 8871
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
imp 8864 8882
imp 8883 89
imp 8860 8884
imp 8885 89
imp 8886 3091
imp 8887 89
imp 8888 89
all 8889
imp 8890 89
imp 8891 3155
imp 8892 89
imp 8893 89
all 8894
imp 8895 89
imp 8896 89
all 8897
imp 8898 89
imp 8899 3952
imp 8900 89
imp 8901 89
all 8902
imp 8903 89
imp 8904 89
all 8905
imp 8906 89
imp 8907 698
imp 8908 89
imp 8909 89
imp 272 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
all 8916
imp 8917 89
imp 2972 8918
all 8919
imp 8920 89
imp 2022 8921
imp 8922 89
imp 8923 89
imp 251 8924
imp 8925 89
imp 8926 89
all 8927
imp 8928 89
imp 8929 89
all 8930
imp 8931 89
= 3432 291
imp 8933 89
all 8934
imp 8935 89
imp 8936 191
= 3220 764
imp 8938 89
all 8939
imp 8940 89
= 3225 296
imp 3466 3253
imp 8943 89
imp 8944 89
imp 8942 8945
imp 8946 89
imp 8947 89
all 8948
imp 8949 89
imp 8950 89
all 8951
imp 8952 89
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
all 8957
imp 8958 89
imp 8941 8959
imp 8960 89
imp 8937 8961
imp 8962 89
imp 8963 3285
imp 8964 89
imp 8965 89
all 8966
imp 8967 89
imp 8968 3349
imp 8969 89
imp 8970 89
all 8971
imp 8972 89
imp 8973 89
all 8974
imp 8975 89
imp 8976 3518
imp 8977 89
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
all 8982
imp 8983 89
imp 3404 8918
all 8985
imp 8986 89
imp 3400 8987
imp 8988 89
imp 8989 89
imp 251 8990
imp 8991 89
imp 8992 89
all 8993
imp 8994 89
imp 8995 89
all 8996
imp 8997 89
imp 8984 8998
imp 8932 8999
all 9000
all 9001
all 9002
imp 3163 3675
imp 9004 89
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
all 9009
imp 9010 89
imp 9011 698
imp 9012 89
imp 9013 89
imp 272 9014
imp 9015 89
imp 9016 89
all 9017
imp 9018 89
imp 9019 89
all 9020
imp 9021 89
imp 2972 9022
all 9023
imp 9024 89
imp 2022 9025
imp 9026 89
imp 9027 89
imp 251 9028
imp 9029 89
imp 9030 89
all 9031
imp 9032 89
imp 9033 89
all 9034
imp 9035 89
imp 3357 3181
imp 9037 89
imp 9038 89
all 9039
imp 9040 89
imp 9041 89
all 9042
imp 9043 89
imp 3404 9022
all 9045
imp 9046 89
imp 3400 9047
imp 9048 89
imp 9049 89
imp 251 9050
imp 9051 89
imp 9052 89
all 9053
imp 9054 89
imp 9055 89
all 9056
imp 9057 89
imp 9044 9058
imp 9036 9059
all 9060
all 9061
all 9062
all 9063
imp 3163 5891
imp 9065 89
imp 9066 89
all 9067
imp 9068 89
imp 9069 89
all 9070
imp 9071 89
imp 9072 698
imp 9073 89
imp 9074 89
imp 272 9075
imp 9076 89
imp 9077 89
all 9078
imp 9079 89
imp 9080 89
all 9081
imp 9082 89
imp 2972 9083
all 9084
imp 9085 89
imp 2022 9086
imp 9087 89
imp 9088 89
imp 251 9089
imp 9090 89
imp 9091 89
all 9092
imp 9093 89
imp 9094 89
all 9095
imp 9096 89
= 542 3365
imp 9098 89
all 9099
imp 9100 89
imp 9101 89
imp 3363 9102
imp 9103 89
imp 9104 668
imp 9105 89
imp 9106 89
imp 3357 9107
imp 9108 89
imp 9109 89
all 9110
imp 9111 89
imp 9112 89
all 9113
imp 9114 89
imp 3404 9083
all 9116
imp 9117 89
imp 3400 9118
imp 9119 89
imp 9120 89
imp 251 9121
imp 9122 89
imp 9123 89
all 9124
imp 9125 89
imp 9126 89
all 9127
imp 9128 89
imp 9115 9129
imp 9097 9130
all 9131
all 9132
all 9133
all 9134
all 9135
spec 3426 448 4214
spec 9136 263 9137
spec 9064 127 9138
spec 9003 112 9139
spec 8855 17 9140
spec 8686 5 9141
spec 8481 1 9142
mp 3214 9143 4214
mp 3383 9144 4214
mp 3418 8417 9145
intro 9146
mp 8416 4214 9147
intro 9148
gen 9149
mp 8055 8336 9150
intro 9151
dne 9152
mp 8053 4214 9153
intro 9154
gen 9155
mp 3553 4214 9156
intro 9157
dne 9158
intro 9159
gen 9160
mp 7677 8039 9161
gen 9162
gen 9163
gen 9164
gen 9165
mp 3559 7658 9166
intro 9167
imp 5990 8402
imp 9169 89
imp 9170 89
imp 251 9171
imp 9172 89
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
imp 6016 8672
imp 9180 89
imp 9181 89
imp 251 9182
imp 9183 89
imp 9184 89
all 9185
imp 9186 89
imp 9187 89
all 9188
imp 9189 89
imp 6135 8823
all 9191
imp 9192 89
imp 6131 9193
imp 9194 89
imp 9195 89
imp 251 9196
imp 9197 89
imp 9198 89
all 9199
imp 9200 89
imp 9201 89
all 9202
imp 9203 89
= 3854 551
imp 9205 89
all 9206
imp 9207 89
imp 9208 191
= 7319 412
imp 9210 89
all 9211
imp 9212 89
= 7324 3021
imp 3900 7352
imp 9215 89
imp 9216 89
imp 9214 9217
imp 9218 89
imp 9219 89
all 9220
imp 9221 89
imp 9222 89
all 9223
imp 9224 89
imp 9225 89
all 9226
imp 9227 89
imp 9228 89
all 9229
imp 9230 89
imp 9213 9231
imp 9232 89
imp 9209 9233
imp 9234 89
imp 9235 7384
imp 9236 89
imp 9237 89
all 9238
imp 9239 89
imp 9240 7423
imp 9241 89
imp 9242 89
all 9243
imp 9244 89
imp 9245 89
all 9246
imp 9247 89
imp 9248 3952
imp 9249 89
imp 9250 89
all 9251
imp 9252 89
imp 9253 89
all 9254
imp 9255 89
imp 9256 698
imp 9257 89
imp 9258 89
imp 272 9259
imp 9260 89
imp 9261 89
all 9262
imp 9263 89
imp 9264 89
all 9265
imp 9266 89
imp 6168 9267
all 9268
imp 9269 89
imp 6164 9270
imp 9271 89
imp 9272 89
imp 251 9273
imp 9274 89
imp 9275 89
all 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
imp 8812 6252
imp 9282 89
imp 9283 89
imp 6244 9284
imp 9285 89
imp 9286 89
all 9287
imp 9288 89
imp 9289 89
all 9290
imp 9291 89
imp 6135 9292
all 9293
imp 9294 89
imp 6237 9295
imp 9296 89
imp 9297 89
imp 6230 9298
imp 9299 89
imp 9300 89
all 9301
imp 9302 89
spec 9279 5 4214
spec 9301 1 4214
imp 8607 6371
imp 9306 89
imp 9307 89
imp 6355 9308
imp 9309 89
imp 9310 89
all 9311
imp 9312 89
imp 9313 89
all 9314
imp 8812 6412
imp 9316 89
imp 9317 89
imp 6396 9318
imp 9319 89
imp 9320 89
all 9321
imp 9322 89
imp 9323 89
all 9324
imp 9325 89
imp 295 9326
spec 9327 1 4214
mp 4901 9328 4214
= 4419 274
imp 9330 89
all 9331
imp 9332 89
imp 9333 191
= 2782 310
imp 9335 89
all 9336
imp 9337 89
= 2787 412
imp 4464 2861
imp 9340 89
imp 9341 89
imp 9339 9342
imp 9343 89
imp 9344 89
all 9345
imp 9346 89
imp 9347 89
all 9348
imp 9349 89
imp 9350 89
all 9351
imp 9352 89
imp 9353 89
all 9354
imp 9355 89
imp 9338 9356
imp 9357 89
imp 9334 9358
imp 9359 89
imp 9360 640
imp 9361 89
imp 9362 89
imp 8762 9363
imp 9364 89
imp 9365 89
all 9366
imp 9367 89
imp 9368 89
all 9369
imp 9370 89
* 449 310
s 9372
= 7 9373
imp 9374 89
all 9375
imp 9376 89
* 1 9373
+ 9378 5
= 296 9379
imp 9380 89
all 9381
imp 9382 89
imp 9383 89
imp 9377 9384
imp 9385 89
imp 9386 668
imp 9387 89
imp 9388 89
imp 9371 9389
imp 9390 89
imp 9391 89
all 9392
imp 9393 89
imp 9394 89
all 9395
imp 9396 89
imp 9397 6534
imp 9398 89
imp 9399 89
imp 6441 9400
imp 9401 89
imp 9402 89
all 9403
imp 9404 89
imp 9405 89
all 9406
imp 9407 89
= 298 291
imp 9409 89
all 9410
imp 9411 89
imp 9412 191
= 3220 296
imp 9414 89
all 9415
imp 9416 89
= 3225 312
imp 401 3253
imp 9419 89
imp 9420 89
imp 9418 9421
imp 9422 89
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
all 9427
imp 9428 89
imp 9429 89
all 9430
imp 9431 89
imp 9432 89
all 9433
imp 9434 89
imp 9417 9435
imp 9436 89
imp 9413 9437
imp 9438 89
imp 9439 640
imp 9440 89
imp 9441 89
imp 9240 9442
imp 9443 89
imp 9444 89
all 9445
imp 9446 89
imp 9447 89
all 9448
imp 9449 89
* 1017 296
s 9451
= 7 9452
imp 9453 89
all 9454
imp 9455 89
* 1 9452
+ 9457 5
= 551 9458
imp 9459 89
all 9460
imp 9461 89
imp 9462 89
imp 9456 9463
imp 9464 89
imp 9465 668
imp 9466 89
imp 9467 89
imp 9450 9468
imp 9469 89
imp 9470 89
all 9471
imp 9472 89
imp 9473 89
all 9474
imp 9475 89
imp 9476 6653
imp 9477 89
imp 9478 89
imp 6560 9479
imp 9480 89
imp 9481 89
all 9482
imp 9483 89
imp 9484 89
all 9485
imp 9486 89
imp 9397 6691
imp 9488 89
imp 9489 89
imp 6676 9490
imp 9491 89
imp 9492 89
all 9493
imp 9494 89
spec 9485 5 4214
spec 9493 1 4214
mp 8607 4214 4214
mp 697 9498 6789
intro 9499
mp 8609 6730 9500
intro 9501
mp 8612 9497 9502
intro 9503
mp 9495 9496 9504
intro 9505
intro 9506
mp 9306 4214 6801
intro 9508
dne 9509
mp 6370 9507 9510
intro 9511
intro 9498
intro 9513
mp 9306 4214 9514
intro 9515
dne 9516
mp 8607 9512 9517
intro 9518
mp 9307 4214 4214
intro 9520
intro 9521
mp 9309 4214 9522
intro 9523
dne 9524
mp 9307 9519 9525
intro 9526
mp 9309 4214 6824
intro 9528
dne 9529
mp 6355 9527 9530
intro 9531
mp 9310 9532 4214
mp 9487 4214 9533
intro 9534
gen 9535
mp 9312 4214 9536
intro 9537
dne 9538
mp 9408 4214 9539
intro 9540
gen 9541
mp 9315 9329 9542
intro 9543
dne 9544
intro 9545
mp 4901 9546 6854
mp 8618 4214 9547
intro 9548
imp 8812 6886
imp 9550 89
imp 9551 89
imp 6870 9552
imp 9553 89
imp 9554 89
all 9555
imp 9556 89
imp 9557 89
all 9558
imp 9559 89
imp 3487 640
imp 9561 89
imp 9562 89
imp 8372 9563
imp 9564 89
imp 9565 89
all 9566
imp 9567 89
imp 9568 89
all 9569
imp 9570 89
* 2073 764
s 9572
= 7 9573
imp 9574 89
all 9575
imp 9576 89
* 1 9573
+ 9578 5
= 542 9579
imp 9580 89
all 9581
imp 9582 89
imp 9583 89
imp 9577 9584
imp 9585 89
imp 9586 668
imp 9587 89
imp 9588 89
imp 9571 9589
imp 9590 89
imp 9591 89
all 9592
imp 9593 89
imp 9594 89
all 9595
imp 9596 89
imp 9597 7086
imp 9598 89
imp 9599 89
imp 6916 9600
imp 9601 89
imp 9602 89
all 9603
imp 9604 89
imp 3080 640
imp 9606 89
imp 9607 89
imp 8557 9608
imp 9609 89
imp 9610 89
all 9611
imp 9612 89
imp 9613 89
all 9614
imp 9615 89
* 527 542
s 9617
= 7 9618
imp 9619 89
all 9620
imp 9621 89
* 1 9618
+ 9623 5
= 310 9624
imp 9625 89
all 9626
imp 9627 89
imp 9628 89
imp 9622 9629
imp 9630 89
imp 9631 668
imp 9632 89
imp 9633 89
imp 9616 9634
imp 9635 89
imp 9636 89
all 9637
imp 9638 89
imp 9639 89
all 9640
imp 9641 89
imp 9642 7276
imp 9643 89
imp 9644 89
imp 7109 9645
imp 9646 89
imp 9647 89
all 9648
imp 9649 89
imp 9650 89
spec 9651 448 4214
imp 7737 640
imp 9653 89
imp 9654 89
imp 3096 9655
imp 9656 89
imp 9657 89
all 9658
imp 9659 89
imp 9660 89
all 9661
imp 9662 89
* 841 299
s 9664
= 7 9665
imp 9666 89
all 9667
imp 9668 89
* 1 9665
+ 9670 5
= 764 9671
imp 9672 89
all 9673
imp 9674 89
imp 9675 89
imp 9669 9676
imp 9677 89
= 529 59
imp 9679 89
imp 9678 9680
imp 9681 89
imp 9682 89
imp 9663 9683
imp 9684 89
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
all 9689
imp 9690 89
imp 9691 7480
imp 9692 89
imp 9693 89
imp 7301 9694
imp 9695 89
spec 9603 263 4214
mp 9691 4214 4214
mp 7479 9698 4214
intro 9699
mp 9693 7547 9700
intro 9701
mp 9696 9697 9702
intro 9703
mp 9605 9652 9704
intro 9705
subst 9560 529 1 6901 9706
mp 8618 4214 9707
intro 9708
mp 6340 9549 9709
intro 9710
dne 9711
intro 9712
gen 9713
mp 8671 6338 9714
intro 9715
mp 9181 6337 9716
intro 9717
mp 9184 9305 9718
intro 9719
mp 9303 9304 9720
intro 9721
intro 9722
mp 6048 9723 7579
intro 9724
mp 6016 9725 7586
intro 9726
mp 6051 9727 4214
mp 9281 4214 9728
intro 9729
gen 9730
mp 6053 4214 9731
intro 9732
dne 9733
mp 9204 4214 9734
intro 9735
gen 9736
mp 6056 6116 9737
intro 9738
dne 9739
intro 9740
mp 3202 4214 4214
intro 9742
intro 9743
mp 3204 4214 9744
intro 9745
dne 9746
mp 3202 9741 9747
intro 9748
mp 3204 4214 7613
intro 9750
dne 9751
mp 2022 9749 9752
intro 9753
mp 3205 4214 4214
intro 9755
intro 9756
mp 3207 4214 9757
intro 9758
dne 9759
mp 3205 9754 9760
intro 9761
mp 3207 4214 7629
intro 9763
dne 9764
mp 251 9762 9765
intro 9766
mp 3208 9767 4214
mp 9190 4214 9768
intro 9769
gen 9770
mp 3210 4214 9771
intro 9772
dne 9773
mp 9179 4214 9774
intro 9775
gen 9776
mp 3213 4214 9777
intro 9778
dne 9779
intro 9780
intro 9781
gen 9782
gen 9783
gen 9784
gen 9785
gen 9786
gen 9787
gen 9788
mp 3427 9168 9789
intro 9790
= 448 507
imp 9792 89
all 9793
imp 9794 89
imp 9795 512
imp 9795 89
imp 9797 515
imp 9798 89
imp 9796 9799
imp 9800 89
imp 9801 89
imp 2923 9802
imp 9803 89
imp 9804 89
all 9805
imp 9806 89
imp 2057 191
imp 2134 482
imp 9809 89
imp 9810 89
imp 2100 9811
imp 9812 89
imp 9813 89
imp 2065 9814
imp 9815 89
imp 9816 89
all 9817
imp 9818 89
imp 9819 89
all 9820
imp 9821 89
imp 9822 89
all 9823
imp 9824 89
imp 9825 89
all 9826
imp 9827 89
imp 2063 9828
imp 9829 89
imp 9808 9830
imp 9831 89
imp 9832 668
imp 9833 89
imp 9834 89
imp 9807 9835
imp 9836 89
imp 9837 89
all 9838
imp 9839 89
imp 9840 89
all 9841
imp 9842 89
imp 9843 89
all 9844
= 3291 263
imp 9846 89
all 9847
imp 9848 89
imp 9849 191
= 2661 274
imp 9851 89
all 9852
imp 9853 89
= 2666 753
imp 3325 2694
imp 9856 89
imp 9857 89
imp 9855 9858
imp 9859 89
imp 9860 89
all 9861
imp 9862 89
imp 9863 89
all 9864
imp 9865 89
imp 9866 89
all 9867
imp 9868 89
imp 9869 89
all 9870
imp 9871 89
imp 9854 9872
imp 9873 89
imp 9850 9874
imp 9875 89
imp 9876 2726
imp 9877 89
imp 9878 89
all 9879
imp 9880 89
imp 9881 2761
imp 9882 89
imp 9883 89
all 9884
imp 9885 89
imp 9886 89
all 9887
imp 9888 89
imp 9889 89
all 9890
imp 9891 89
= 2776 263
imp 9893 89
all 9894
imp 9895 89
imp 9896 191
= 2661 291
imp 9898 89
all 9899
imp 9900 89
= 2666 526
imp 2823 2694
imp 9903 89
imp 9904 89
imp 9902 9905
imp 9906 89
imp 9907 89
all 9908
imp 9909 89
imp 9910 89
all 9911
imp 9912 89
imp 9913 89
all 9914
imp 9915 89
imp 9916 89
all 9917
imp 9918 89
imp 9901 9919
imp 9920 89
imp 9897 9921
imp 9922 89
imp 9923 2726
imp 9924 89
imp 9925 89
all 9926
imp 9927 89
imp 9928 2761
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
all 9939
spec 2774 17 4214
spec 9940 1 9941
spec 9892 5 9942
imp 8055 89
= 7 6342
imp 9945 89
all 9946
imp 9947 89
+ 6347 5
= 529 9949
imp 9950 89
all 9951
imp 9952 89
imp 9953 89
imp 9948 9954
imp 9955 89
imp 9956 89
all 9957
imp 1535 89
all 9959
imp 9960 89
= 291 340
imp 9962 89
all 9963
imp 9964 89
imp 9965 89
imp 338 9966
imp 9967 89
imp 9968 89
all 9969
imp 9970 89
all 9971
spec 1194 263 4214
spec 9972 127 9973
spec 9961 5 9974
imp 8468 89
all 9976
imp 9977 89
= 1207 59
imp 9979 89
imp 3372 9980
imp 9981 89
imp 9982 89
imp 3357 9983
imp 9984 89
imp 9985 89
all 9986
imp 9987 89
imp 9988 89
all 9989
imp 9990 89
spec 9976 59 4214
= 127 59
imp 9993 89
imp 2923 9994
imp 9995 89
imp 9996 89
imp 2898 9997
imp 9998 89
imp 9999 89
all 10000
imp 10001 89
imp 10002 89
all 10003
imp 10004 89
= 69 70
imp 10006 89
imp 2949 10007
imp 10008 89
imp 10009 89
imp 10005 10010
imp 10011 89
imp 10012 89
all 10013
imp 10014 89
spec 9989 5 4214
= 529 507
imp 10017 89
all 10018
imp 10019 89
imp 10020 512
imp 10020 89
imp 10022 515
imp 10023 89
imp 10021 10024
imp 10025 89
imp 10026 89
imp 3346 10027
imp 10028 89
imp 10029 89
all 10030
imp 10031 89
+ 449 1
= 10033 263
imp 10034 89
all 10035
imp 10036 89
imp 10037 191
= 2661 448
imp 10039 89
all 10040
imp 10041 89
= 2666 291
= 372 1760
imp 10044 89
all 10045
imp 10046 89
+ 1765 263
= 17 10048
imp 10049 89
all 10050
imp 10051 89
imp 10052 89
imp 10047 10053
imp 10054 89
imp 10055 89
imp 1758 10056
imp 10057 89
imp 10058 89
imp 327 10059
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
imp 10064 89
all 10065
imp 10066 89
imp 10067 2694
imp 10068 89
imp 10069 89
imp 10043 10070
imp 10071 89
imp 10072 89
all 10073
imp 10074 89
imp 10075 89
all 10076
imp 10077 89
imp 10078 89
all 10079
imp 10080 89
imp 10081 89
all 10082
imp 10083 89
imp 10042 10084
imp 10085 89
imp 10038 10086
imp 10087 89
imp 10088 640
imp 10089 89
imp 10090 89
imp 10032 10091
imp 10092 89
imp 10093 89
all 10094
imp 10095 89
imp 10096 89
all 10097
imp 10098 89
= 59 59
imp 10100 89
imp 9956 10101
imp 10102 89
imp 10103 89
imp 10099 10104
imp 10105 89
spec 10013 1 4214
mp 10099 4214 4214
mp 9956 4214 4214
refl 59
law 10110
mp 10100 10109 10111
intro 10112
mp 10103 10108 10113
intro 10114
mp 10106 10107 10115
intro 10116
mp 10015 10016 10117
intro 10118
mp 9991 9992 10119
intro 10120
mp 9978 4214 10121
intro 10122
gen 10123
mp 9958 9975 10124
intro 10125
dne 10126
mp 9944 4214 10127
intro 10128
gen 10129
mp 9845 9943 10130
intro 10131
dne 10132
gen 10133
gen 10134
gen 10135
gen 10136
gen 10137
mp 2968 9791 10138
intro 10139
= 372 112
imp 10141 89
all 10142
imp 10143 89
imp 10144 191
= 113 263
imp 10146 89
all 10147
imp 10148 89
= 2363 274
imp 2100 2440
imp 10151 89
imp 10152 89
imp 10150 10153
imp 10154 89
imp 10155 89
all 10156
imp 10157 89
imp 10158 89
all 10159
imp 10160 89
imp 10161 89
all 10162
imp 10163 89
imp 10164 89
all 10165
imp 10166 89
imp 10149 10167
imp 10168 89
imp 10145 10169
imp 10170 89
imp 10171 2645
imp 10172 89
imp 10173 89
all 10174
imp 10175 89
imp 10176 89
all 10177
= 10033 112
imp 10179 89
all 10180
imp 10181 89
imp 10182 191
= 113 448
imp 10184 89
all 10185
imp 10186 89
= 2363 291
imp 10067 2440
imp 10189 89
imp 10190 89
imp 10188 10191
imp 10192 89
imp 10193 89
all 10194
imp 10195 89
imp 10196 89
all 10197
imp 10198 89
imp 10199 89
all 10200
imp 10201 89
imp 10202 89
all 10203
imp 10204 89
imp 10187 10205
imp 10206 89
imp 10183 10207
imp 10208 89
imp 10209 2645
imp 10210 89
imp 10211 89
all 10212
imp 10213 89
imp 10214 89
all 10215
imp 10216 89
spec 2654 17 4214
spec 10217 1 10218
= 3291 448
imp 10220 89
all 10221
imp 10222 89
imp 10223 191
= 1721 274
imp 10225 89
all 10226
imp 10227 89
= 1726 753
imp 3325 2902
imp 10230 89
imp 10231 89
imp 10229 10232
imp 10233 89
imp 10234 89
all 10235
imp 10236 89
imp 10237 89
all 10238
imp 10239 89
imp 10240 89
all 10241
imp 10242 89
imp 10243 89
all 10244
imp 10245 89
imp 10228 10246
imp 10247 89
imp 10224 10248
imp 10249 89
imp 10250 9802
imp 10251 89
imp 10252 89
all 10253
imp 10254 89
= 372 448
imp 10256 89
all 10257
imp 10258 89
imp 10259 191
= 1721 263
imp 10261 89
all 10262
imp 10263 89
= 1726 274
imp 2100 2902
imp 10266 89
imp 10267 89
imp 10265 10268
imp 10269 89
imp 10270 89
all 10271
imp 10272 89
imp 10273 89
all 10274
imp 10275 89
imp 10276 89
all 10277
imp 10278 89
imp 10279 89
all 10280
imp 10281 89
imp 10264 10282
imp 10283 89
imp 10260 10284
imp 10285 89
imp 10286 668
imp 10287 89
imp 10288 89
imp 10255 10289
imp 10290 89
imp 10291 89
all 10292
imp 10293 89
imp 10294 89
all 10295
imp 10296 89
imp 10297 89
all 10298
imp 10299 89
imp 2503 191
= 2064 448
imp 1689 9811
imp 10303 89
imp 10304 89
imp 10302 10305
imp 10306 89
imp 10307 89
all 10308
imp 10309 89
imp 10310 89
all 10311
imp 10312 89
imp 10313 89
all 10314
imp 10315 89
imp 10316 89
all 10317
imp 10318 89
imp 132 10319
imp 10320 89
imp 10301 10321
imp 10322 89
imp 10323 89
all 10324
= 411 17
imp 10326 89
all 10327
imp 10328 89
imp 10329 191
= 25 127
imp 10331 89
all 10332
imp 10333 89
= 1653 529
imp 2388 2327
imp 10336 89
imp 10337 89
imp 10335 10338
imp 10339 89
imp 10340 89
all 10341
imp 10342 89
imp 10343 89
all 10344
imp 10345 89
imp 10346 89
all 10347
imp 10348 89
imp 10349 89
all 10350
imp 10351 89
imp 10334 10352
imp 10353 89
imp 10330 10354
imp 10355 89
imp 10356 89
all 10357
imp 10358 89
spec 2633 5 4214
spec 10359 17 10360
= 2776 529
imp 10362 89
all 10363
imp 10364 89
imp 10365 191
= 535 291
imp 10367 89
all 10368
imp 10369 89
= 541 526
imp 2823 617
imp 10372 89
imp 10373 89
imp 10371 10374
imp 10375 89
imp 10376 89
all 10377
imp 10378 89
imp 10379 89
all 10380
imp 10381 89
imp 10382 89
all 10383
imp 10384 89
imp 10385 89
all 10386
imp 10387 89
imp 10370 10388
imp 10389 89
imp 10366 10390
imp 10391 89
imp 10392 10027
imp 10393 89
imp 10394 89
all 10395
imp 10396 89
= 10033 529
imp 10398 89
all 10399
imp 10400 89
imp 10401 191
= 535 448
imp 10403 89
all 10404
imp 10405 89
= 541 291
imp 10067 617
imp 10408 89
imp 10409 89
imp 10407 10410
imp 10411 89
imp 10412 89
all 10413
imp 10414 89
imp 10415 89
all 10416
imp 10417 89
imp 10418 89
all 10419
imp 10420 89
imp 10421 89
all 10422
imp 10423 89
imp 10406 10424
imp 10425 89
imp 10402 10426
imp 10427 89
imp 10428 668
imp 10429 89
imp 10430 89
imp 10397 10431
imp 10432 89
imp 10433 89
all 10434
imp 10435 89
imp 10436 89
all 10437
imp 10438 89
imp 10439 89
all 10440
imp 10441 89
imp 10286 9980
imp 10443 89
imp 10444 89
imp 10255 10445
imp 10446 89
imp 10447 89
all 10448
imp 10449 89
imp 10450 89
all 10451
imp 10452 89
spec 10440 59 4214
= 112 1
imp 2719 10455
= 112 0
imp 2721 10457
imp 10458 89
imp 10456 10459
imp 10460 89
imp 10461 89
imp 2715 10462
imp 10463 89
imp 10464 89
all 10465
imp 10466 89
imp 2758 10007
imp 10468 89
imp 10469 89
imp 10467 10470
imp 10471 89
imp 10472 89
all 10473
imp 10474 89
spec 10451 5 4214
= 10033 127
imp 10477 89
all 10478
imp 10479 89
imp 10480 191
= 128 448
imp 10482 89
all 10483
imp 10484 89
= 2064 291
imp 10067 9811
imp 10487 89
imp 10488 89
imp 10486 10489
imp 10490 89
imp 10491 89
all 10492
imp 10493 89
imp 10494 89
all 10495
imp 10496 89
imp 10497 89
all 10498
imp 10499 89
imp 10500 89
all 10501
imp 10502 89
imp 10485 10503
imp 10504 89
imp 10481 10505
imp 10506 89
= 127 507
imp 10508 89
all 10509
imp 10510 89
imp 10511 512
imp 10511 89
imp 10513 515
imp 10514 89
imp 10512 10515
imp 10516 89
imp 10517 89
imp 10507 10518
imp 10519 89
imp 10520 89
all 10521
imp 10522 89
imp 10323 10101
imp 10524 89
imp 10525 89
imp 10523 10526
imp 10527 89
spec 10473 1 4214
mp 10523 4214 4214
mp 10323 4214 4214
mp 10100 10531 10111
intro 10532
mp 10525 10530 10533
intro 10534
mp 10528 10529 10535
intro 10536
mp 10475 10476 10537
intro 10538
mp 10453 10454 10539
intro 10540
mp 10442 4214 10541
intro 10542
gen 10543
mp 10325 10361 10544
intro 10545
dne 10546
mp 10300 4214 10547
intro 10548
gen 10549
mp 10178 10219 10550
intro 10551
dne 10552
gen 10553
gen 10554
gen 10555
mp 2775 10140 10556
intro 10557
spec 10359 1 10360
imp 10511 104
imp 10513 2058
imp 10561 89
imp 10560 10562
imp 10563 89
imp 10564 89
imp 9832 10565
imp 10566 89
imp 10567 89
all 10568
imp 10569 89
imp 10570 89
all 10571
imp 10572 89
= 17 507
imp 10574 89
all 10575
imp 10576 89
imp 10577 89
= 0 1
imp 2638 10579
imp 2640 975
imp 10581 89
imp 10580 10582
imp 10583 89
imp 10584 89
imp 2461 10585
imp 10586 89
imp 10587 89
all 10588
imp 10589 89
spec 10571 0 4214
imp 10577 10579
imp 10578 975
imp 10593 89
imp 10592 10594
imp 10595 89
imp 10596 89
imp 2348 10597
imp 10598 89
spec 10588 1 4214
mp 2348 4214 4214
mp 10577 4214 4214
intro 10602
dne 10603
intro 10604
mp 10592 4214 10605
refl 0
law 10607
intro 10608
mp 10593 10606 10609
intro 10610
mp 10596 10601 10611
intro 10612
mp 10599 10600 10613
intro 10614
mp 10590 10591 10615
intro 10616
mp 10573 4214 10617
intro 10618
spec 10571 1 4214
= 1 1
imp 10577 10621
imp 10578 191
imp 10623 89
imp 10622 10624
imp 10625 89
imp 10626 89
imp 2348 10627
imp 10628 89
spec 2648 1 4214
intro 6900
mp 10622 4214 10631
mp 10623 10632 10605
intro 10633
mp 10626 10601 10634
intro 10635
mp 10629 10630 10636
intro 10637
mp 2650 10620 10638
intro 10639
mp 10573 4214 10640
intro 10641
mp 10578 10619 10642
intro 10643
dne 10644
mp 10573 4214 10645
intro 10646
gen 10647
mp 2631 10559 10648
intro 10649
dne 10650
gen 10651
gen 10652
mp 2655 10558 10653
intro 10654
= 6732 17
imp 10656 89
all 10657
imp 10658 89
imp 10659 191
= 25 256
imp 10661 89
all 10662
imp 10663 89
= 1653 449
= 372 2515
imp 10666 89
all 10667
imp 10668 89
+ 2520 263
= 17 10670
imp 10671 89
all 10672
imp 10673 89
imp 10674 89
imp 10669 10675
imp 10676 89
imp 10677 89
imp 2512 10678
imp 10679 89
imp 10680 89
imp 327 10681
imp 10682 89
imp 10683 89
all 10684
imp 10685 89
imp 10686 89
all 10687
imp 10688 89
imp 10689 2327
imp 10690 89
imp 10691 89
imp 10665 10692
imp 10693 89
imp 10694 89
all 10695
imp 10696 89
imp 10697 89
all 10698
imp 10699 89
imp 10700 89
all 10701
imp 10702 89
imp 10703 89
all 10704
imp 10705 89
imp 10664 10706
imp 10707 89
imp 10660 10708
imp 10709 89
imp 10710 89
all 10711
imp 10712 89
all 10713
imp 2633 10714
all 10715
imp 1100 191
= 25 0
imp 10718 89
all 10719
imp 10720 89
= 1653 0
= 372 238
imp 10723 89
all 10724
imp 10725 89
+ 243 263
= 17 10727
imp 10728 89
all 10729
imp 10730 89
imp 10731 89
imp 10726 10732
imp 10733 89
imp 10734 89
imp 1084 10735
imp 10736 89
imp 10737 89
imp 327 10738
imp 10739 89
imp 10740 89
all 10741
imp 10742 89
imp 10743 89
all 10744
imp 10745 89
imp 10746 2327
imp 10747 89
imp 10748 89
imp 10722 10749
imp 10750 89
imp 10751 89
all 10752
imp 10753 89
imp 10754 89
all 10755
imp 10756 89
imp 10757 89
all 10758
imp 10759 89
imp 10760 89
all 10761
imp 10762 89
imp 10721 10763
imp 10764 89
imp 10717 10765
imp 10766 89
imp 10767 89
all 10768
imp 10769 89
all 10770
ind 2633
imp 1104 975
imp 216 89
all 10774
imp 10775 89
= 977 0
imp 10746 1053
imp 10778 89
imp 10779 89
imp 10777 10780
imp 10781 89
imp 10782 89
all 10783
imp 10784 89
imp 10785 89
all 10786
imp 10787 89
imp 10788 89
all 10789
imp 10790 89
imp 10791 89
all 10792
imp 10793 89
imp 10776 10794
imp 10795 89
imp 10773 10796
imp 10797 89
spec 10768 0 4214
imp 1104 10798
spec 1076 0 4214
spec 10800 1 10801
imp 10579 89
imp 10803 1104
imp 97 10804
spec 210 0 4214
spec 10805 1 10806
spec 97 1 4214
mp 97 10807 10808
subst 191 0 1 4214 10608
mp 191 4214 10810
intro 10811
mp 10803 10809 10812
mp 1104 10802 10813
mp 10798 10799 10814
intro 10815
mp 10770 4214 10816
intro 10817
imp 1104 1828
imp 10746 2472
imp 10820 89
imp 10821 89
imp 10777 10822
imp 10823 89
imp 10824 89
all 10825
imp 10826 89
imp 10827 89
all 10828
imp 10829 89
imp 10830 89
all 10831
imp 10832 89
imp 10833 89
all 10834
imp 10835 89
imp 10776 10836
imp 10837 89
imp 10819 10838
imp 10839 89
spec 10768 51 4214
subst 6898 1 0 4214 6900
spec 1909 0 4214
subst 10840 0 1 10842 10843
mp 10840 10841 10844
intro 10845
mp 10770 4214 10846
intro 10847
mp 192 10818 10848
intro 10849
dne 10850
gen 10851
mp 10771 10772 10852
spec 198 1 4214
mp 192 10854 4214
= 2565 112
imp 10856 89
all 10857
imp 10858 89
imp 10859 191
= 113 410
imp 10861 89
all 10862
imp 10863 89
= 2363 1017
imp 2599 2440
imp 10866 89
imp 10867 89
imp 10865 10868
imp 10869 89
imp 10870 89
all 10871
imp 10872 89
imp 10873 89
all 10874
imp 10875 89
imp 10876 89
all 10877
imp 10878 89
imp 10879 89
all 10880
imp 10881 89
imp 10864 10882
imp 10883 89
imp 10860 10884
imp 10885 89
imp 10886 89
all 10887
imp 10888 89
= 372 17
imp 10890 89
all 10891
imp 10892 89
imp 10893 191
= 25 263
imp 10895 89
all 10896
imp 10897 89
= 1653 274
imp 2100 2327
imp 10900 89
imp 10901 89
imp 10899 10902
imp 10903 89
imp 10904 89
all 10905
imp 10906 89
imp 10907 89
all 10908
imp 10909 89
imp 10910 89
all 10911
imp 10912 89
imp 10913 89
all 10914
imp 10915 89
imp 10898 10916
imp 10917 89
imp 10894 10918
imp 10919 89
imp 10920 89
all 10921
imp 10922 89
spec 10923 1 4214
= 2236 127
imp 10925 89
all 10926
imp 10927 89
imp 10928 191
= 128 371
imp 10930 89
all 10931
imp 10932 89
= 2064 275
imp 2277 9811
imp 10935 89
imp 10936 89
imp 10934 10937
imp 10938 89
imp 10939 89
all 10940
imp 10941 89
imp 10942 89
all 10943
imp 10944 89
imp 10945 89
all 10946
imp 10947 89
imp 10948 89
all 10949
imp 10950 89
imp 10933 10951
imp 10952 89
imp 10929 10953
imp 10954 89
imp 10955 89
all 10956
imp 10957 89
= 372 256
imp 10959 89
all 10960
imp 10961 89
imp 10962 191
= 273 263
imp 10964 89
all 10965
imp 10966 89
= 2504 274
imp 2100 2543
imp 10969 89
imp 10970 89
imp 10968 10971
imp 10972 89
imp 10973 89
all 10974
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
imp 10967 10985
imp 10986 89
imp 10963 10987
imp 10988 89
imp 10989 89
all 10990
= 10033 17
imp 10992 89
all 10993
imp 10994 89
imp 10995 191
= 25 448
imp 10997 89
all 10998
imp 10999 89
= 1653 291
imp 10067 2327
imp 11002 89
imp 11003 89
imp 11001 11004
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
imp 11015 89
all 11016
imp 11017 89
imp 11000 11018
imp 11019 89
imp 10996 11020
imp 11021 89
imp 11022 89
all 11023
imp 11024 89
spec 11025 6 4214
+ 4663 1
= 11027 263
imp 11028 89
all 11029
imp 11030 89
imp 11031 191
= 2661 449
imp 11033 89
all 11034
imp 11035 89
= 2666 1662
= 169 2831
imp 11038 89
all 11039
imp 11040 89
imp 11041 367
all 11042
all 11043
s 527
* 11045 5
s 11046
= 372 11047
imp 11048 89
all 11049
imp 11050 89
* 1 11047
+ 11052 263
= 17 11053
imp 11054 89
all 11055
imp 11056 89
imp 11057 89
imp 11051 11058
imp 11059 89
imp 11060 89
imp 11044 11061
imp 11062 89
imp 11063 89
imp 327 11064
imp 11065 89
imp 11066 89
all 11067
imp 11068 89
imp 11069 89
all 11070
imp 11071 89
imp 11072 2694
imp 11073 89
imp 11074 89
imp 11037 11075
imp 11076 89
imp 11077 89
all 11078
imp 11079 89
imp 11080 89
all 11081
imp 11082 89
imp 11083 89
all 11084
imp 11085 89
imp 11086 89
all 11087
imp 11088 89
imp 11036 11089
imp 11090 89
imp 11032 11091
imp 11092 89
imp 11093 89
all 11094
imp 11095 89
imp 10928 216
imp 2134 2284
imp 11098 89
imp 11099 89
imp 2277 11100
imp 11101 89
imp 11102 89
imp 10934 11103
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
imp 11114 89
all 11115
imp 11116 89
imp 10933 11117
imp 11118 89
imp 11097 11119
imp 11120 89
spec 11094 8 4214
= 11027 5
imp 11123 89
all 11124
imp 11125 89
= 18 0
imp 11126 11127
= 8 449
imp 11129 89
all 11130
imp 11131 89
= 977 1662
* 59 6002
= 11134 17
imp 11135 89
imp 476 11136
imp 11137 89
imp 11138 89
imp 1044 11139
imp 11140 89
imp 11141 89
imp 11072 11142
imp 11143 89
imp 11144 89
imp 11133 11145
imp 11146 89
imp 11147 89
all 11148
imp 11149 89
imp 11150 89
all 11151
imp 11152 89
imp 11153 89
all 11154
imp 11155 89
imp 11156 89
all 11157
imp 11158 89
imp 11132 11159
imp 11160 89
imp 11128 11161
imp 11162 89
= 1 127
refl 112
law 11165
subst 11164 112 168 4214 11166
imp 10144 2058
imp 2100 2415
imp 11169 89
imp 11170 89
imp 10150 11171
imp 11172 89
imp 11173 89
all 11174
imp 11175 89
imp 11176 89
all 11177
imp 11178 89
imp 11179 89
all 11180
imp 11181 89
imp 11182 89
all 11183
imp 11184 89
imp 10149 11185
imp 11186 89
imp 11168 11187
imp 11188 89
imp 10480 515
* 59 448
= 11191 17
imp 11192 89
imp 476 11193
imp 11194 89
imp 11195 89
imp 2134 11196
imp 11197 89
imp 11198 89
imp 10067 11199
imp 11200 89
imp 11201 89
imp 10486 11202
imp 11203 89
imp 11204 89
all 11205
imp 11206 89
imp 11207 89
all 11208
imp 11209 89
imp 11210 89
all 11211
imp 11212 89
imp 11213 89
all 11214
imp 11215 89
imp 10485 11216
imp 11217 89
imp 11190 11218
imp 11219 89
= 10033 410
imp 11221 89
all 11222
imp 11223 89
imp 11224 191
= 411 448
imp 11226 89
all 11227
imp 11228 89
= 2174 291
imp 10067 2213
imp 11231 89
imp 11232 89
imp 11230 11233
imp 11234 89
imp 11235 89
all 11236
imp 11237 89
imp 11238 89
all 11239
imp 11240 89
imp 11241 89
all 11242
imp 11243 89
imp 11244 89
all 11245
imp 11246 89
imp 11229 11247
imp 11248 89
imp 11225 11249
imp 11250 89
= 11027 410
imp 11252 89
all 11253
imp 11254 89
imp 11255 10718
= 411 449
imp 11257 89
all 11258
imp 11259 89
= 2174 1662
+ 448 127
* 59 11262
= 11263 17
imp 11264 89
imp 476 11265
imp 11266 89
imp 11267 89
imp 2210 11268
imp 11269 89
imp 11270 89
imp 11072 11271
imp 11272 89
imp 11273 89
imp 11261 11274
imp 11275 89
imp 11276 89
all 11277
imp 11278 89
imp 11279 89
all 11280
imp 11281 89
imp 11282 89
all 11283
imp 11284 89
imp 11285 89
all 11286
imp 11287 89
imp 11260 11288
imp 11289 89
imp 11256 11290
imp 11291 89
imp 11251 11292
imp 11220 11293
imp 2659 2058
imp 2691 2140
imp 11296 89
imp 11297 89
imp 1751 11298
imp 11299 89
imp 11300 89
imp 2667 11301
imp 11302 89
imp 11303 89
all 11304
imp 11305 89
imp 11306 89
all 11307
imp 11308 89
imp 11309 89
all 11310
imp 11311 89
imp 11312 89
all 11313
imp 11314 89
imp 2665 11315
imp 11316 89
imp 11295 11317
imp 11318 89
= 1714 371
imp 11320 89
all 11321
imp 11322 89
imp 11323 191
= 372 529
imp 11325 89
all 11326
imp 11327 89
+ 275 112
= 11329 540
= 411 2252
imp 11331 89
all 11332
imp 11333 89
+ 2257 127
= 17 11335
imp 11336 89
all 11337
imp 11338 89
imp 11339 89
imp 11334 11340
imp 11341 89
imp 11342 89
imp 2249 11343
imp 11344 89
imp 11345 89
imp 327 11346
imp 11347 89
imp 11348 89
all 11349
imp 11350 89
imp 11351 89
all 11352
imp 11353 89
imp 11354 482
imp 11355 89
imp 11356 89
imp 1751 11357
imp 11358 89
imp 11359 89
imp 11330 11360
imp 11361 89
imp 11362 89
all 11363
imp 11364 89
imp 11365 89
all 11366
imp 11367 89
imp 11368 89
all 11369
imp 11370 89
imp 11371 89
all 11372
imp 11373 89
imp 11328 11374
imp 11375 89
imp 11324 11376
imp 11377 89
+ 5267 1
= 11379 371
imp 11380 89
all 11381
imp 11382 89
imp 11383 216
= 372 1017
imp 11385 89
all 11386
imp 11387 89
= 11329 841
= 169 2796
imp 11390 89
all 11391
imp 11392 89
imp 11393 367
all 11394
all 11395
s 587
* 11397 5
s 11398
= 372 11399
imp 11400 89
all 11401
imp 11402 89
* 1 11399
+ 11404 263
= 17 11405
imp 11406 89
all 11407
imp 11408 89
imp 11409 89
imp 11403 11410
imp 11411 89
imp 11412 89
imp 11396 11413
imp 11414 89
imp 11415 89
imp 327 11416
imp 11417 89
imp 11418 89
all 11419
imp 11420 89
imp 11421 89
all 11422
imp 11423 89
imp 11354 2284
imp 11425 89
imp 11426 89
imp 11424 11427
imp 11428 89
imp 11429 89
imp 11389 11430
imp 11431 89
imp 11432 89
all 11433
imp 11434 89
imp 11435 89
all 11436
imp 11437 89
imp 11438 89
all 11439
imp 11440 89
imp 11441 89
all 11442
imp 11443 89
imp 11388 11444
imp 11445 89
imp 11384 11446
imp 11447 89
imp 11378 11448
imp 11319 11449
all 11450
= 3291 112
imp 11452 89
all 11453
imp 11454 89
imp 11455 2058
= 113 274
imp 11457 89
all 11458
imp 11459 89
= 2363 753
imp 3325 2415
imp 11462 89
imp 11463 89
imp 11461 11464
imp 11465 89
imp 11466 89
all 11467
imp 11468 89
imp 11469 89
all 11470
imp 11471 89
imp 11472 89
all 11473
imp 11474 89
imp 11475 89
all 11476
imp 11477 89
imp 11460 11478
imp 11479 89
imp 11456 11480
imp 11481 89
= 3291 256
imp 11483 89
all 11484
imp 11485 89
imp 11486 191
= 273 274
imp 11488 89
all 11489
imp 11490 89
= 2504 753
imp 3325 2543
imp 11493 89
imp 11494 89
imp 11492 11495
imp 11496 89
imp 11497 89
all 11498
imp 11499 89
imp 11500 89
all 11501
imp 11502 89
imp 11503 89
all 11504
imp 11505 89
imp 11506 89
all 11507
imp 11508 89
imp 11491 11509
imp 11510 89
imp 11487 11511
imp 11512 89
+ 6057 1
= 11514 256
imp 11515 89
all 11516
imp 11517 89
imp 11518 216
= 273 275
imp 11520 89
all 11521
imp 11522 89
= 2504 2073
= 169 860
imp 11525 89
all 11526
imp 11527 89
imp 11528 367
all 11529
all 11530
s 2831
* 11532 5
s 11533
= 372 11534
imp 11535 89
all 11536
imp 11537 89
* 1 11534
+ 11539 263
= 17 11540
imp 11541 89
all 11542
imp 11543 89
imp 11544 89
imp 11538 11545
imp 11546 89
imp 11547 89
imp 11531 11548
imp 11549 89
imp 11550 89
imp 327 11551
imp 11552 89
imp 11553 89
all 11554
imp 11555 89
imp 11556 89
all 11557
imp 11558 89
imp 11559 2602
imp 11560 89
imp 11561 89
imp 11524 11562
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
imp 11523 11576
imp 11577 89
imp 11519 11578
imp 11579 89
imp 11513 11580
imp 11482 11581
all 11582
all 11583
spec 2628 127 4214
spec 11584 17 11585
spec 11451 5 11586
spec 11294 1 11587
mp 11189 11588 4214
mp 10989 11589 4214
subst 11163 168 112 11167 11590
mp 11121 11122 11591
intro 11592
mp 11096 4214 11593
intro 11594
gen 11595
mp 10991 11026 11596
intro 11597
dne 11598
mp 10958 4214 11599
intro 11600
gen 11601
mp 10358 10924 11602
intro 11603
dne 11604
mp 10889 4214 11605
intro 11606
gen 11607
mp 196 10855 11608
intro 11609
dne 11610
mp 10713 4214 11611
intro 11612
+ 351 1
= 11614 5
imp 11615 89
all 11616
imp 11617 89
imp 11618 1828
= 8 168
imp 11620 89
all 11621
imp 11622 89
= 977 371
imp 6076 367
all 11625
all 11626
= 372 6059
imp 11628 89
all 11629
imp 11630 89
+ 6064 263
= 17 11632
imp 11633 89
all 11634
imp 11635 89
imp 11636 89
imp 11631 11637
imp 11638 89
imp 11639 89
imp 11627 11640
imp 11641 89
imp 11642 89
imp 327 11643
imp 11644 89
imp 11645 89
all 11646
imp 11647 89
imp 11648 89
all 11649
imp 11650 89
imp 11651 2472
imp 11652 89
imp 11653 89
imp 11624 11654
imp 11655 89
imp 11656 89
all 11657
imp 11658 89
imp 11659 89
all 11660
imp 11661 89
imp 11662 89
all 11663
imp 11664 89
imp 11665 89
all 11666
imp 11667 89
imp 11623 11668
imp 11669 89
imp 11619 11670
imp 11671 89
spec 10711 51 4214
= 6732 5
imp 11674 89
all 11675
imp 11676 89
imp 11677 1828
= 8 256
imp 11679 89
all 11680
imp 11681 89
= 977 449
imp 10689 2472
imp 11684 89
imp 11685 89
imp 11683 11686
imp 11687 89
imp 11688 89
all 11689
imp 11690 89
imp 11691 89
all 11692
imp 11693 89
imp 11694 89
all 11695
imp 11696 89
imp 11697 89
all 11698
imp 11699 89
imp 11682 11700
imp 11701 89
imp 11678 11702
imp 11703 89
spec 1909 6 4214
subst 11704 0 1 10842 11705
mp 11672 11673 11706
intro 11707
mp 10713 4214 11708
intro 11709
mp 192 11613 11710
intro 11711
dne 11712
gen 11713
intro 11714
gen 11715
mp 10716 10853 11716
mp 2634 10655 11717
intro 11718
imp 2357 89
= 112 17
imp 11721 89
= 17 112
imp 11723 89
imp 10455 89
imp 11725 6779
imp 1473 11726
spec 210 17 4214
spec 11727 112 11728
= 372 5
imp 11730 89
all 11731
imp 11732 89
imp 11733 89
= 8 263
imp 11735 89
all 11736
imp 11737 89
imp 11734 11738
spec 1913 112 4214
spec 11739 17 11740
mp 11720 11741 4214
mp 2362 11729 11742
= 1 112
refl 17
law 11745
subst 11744 17 112 4214 11746
mp 11721 4214 11747
intro 11748
mp 11724 11743 11749
imp 2240 11127
imp 2210 11139
imp 11752 89
imp 11753 89
imp 2277 11754
imp 11755 89
imp 11756 89
imp 2242 11757
imp 11758 89
imp 11759 89
all 11760
imp 11761 89
imp 11762 89
all 11763
imp 11764 89
imp 11765 89
all 11766
imp 11767 89
imp 11768 89
all 11769
imp 11770 89
imp 1405 11771
imp 11772 89
imp 11751 11773
imp 11774 89
imp 2168 2058
imp 2210 2140
imp 11777 89
imp 11778 89
imp 2100 11779
imp 11780 89
imp 11781 89
imp 2175 11782
imp 11783 89
imp 11784 89
all 11785
imp 11786 89
imp 11787 89
all 11788
imp 11789 89
imp 11790 89
all 11791
imp 11792 89
imp 11793 89
all 11794
imp 11795 89
imp 2173 11796
imp 11797 89
imp 11776 11798
imp 11799 89
imp 2057 515
imp 2100 11199
imp 11802 89
imp 11803 89
imp 2065 11804
imp 11805 89
imp 11806 89
all 11807
imp 11808 89
imp 11809 89
all 11810
imp 11811 89
imp 11812 89
all 11813
imp 11814 89
imp 11815 89
all 11816
imp 11817 89
imp 2063 11818
imp 11819 89
imp 11801 11820
imp 11821 89
+ 410 5
= 11823 263
imp 10037 10457
* 59 529
= 11826 17
imp 11827 89
imp 476 11828
imp 11829 89
imp 11830 89
imp 2691 11831
imp 11832 89
imp 11833 89
imp 10067 11834
imp 11835 89
imp 11836 89
imp 10043 11837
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
imp 11848 89
all 11849
imp 11850 89
imp 10042 11851
imp 11852 89
imp 11825 11853
imp 11854 89
= 10033 371
imp 11856 89
all 11857
imp 11858 89
imp 11859 191
= 11329 291
imp 10067 11357
imp 11862 89
imp 11863 89
imp 11861 11864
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
imp 10259 11878
imp 11879 89
imp 11860 11880
imp 11881 89
= 11027 371
imp 11883 89
all 11884
imp 11885 89
= 113 0
imp 11886 11887
= 372 449
imp 11889 89
all 11890
imp 11891 89
= 11329 1662
+ 529 127
* 59 11894
= 11895 17
imp 11896 89
imp 476 11897
imp 11898 89
imp 11899 89
imp 11354 11900
imp 11901 89
imp 11902 89
imp 11072 11903
imp 11904 89
imp 11905 89
imp 11893 11906
imp 11907 89
imp 11908 89
all 11909
imp 11910 89
imp 11911 89
all 11912
imp 11913 89
imp 11914 89
all 11915
imp 11916 89
imp 11917 89
all 11918
imp 11919 89
imp 11892 11920
imp 11921 89
imp 11888 11922
imp 11923 89
imp 11882 11924
imp 11855 11925
imp 11824 11926
+ 371 17
= 11928 448
imp 1718 2058
imp 1785 2140
imp 11931 89
imp 11932 89
imp 1751 11933
imp 11934 89
imp 11935 89
imp 1727 11936
imp 11937 89
imp 11938 89
all 11939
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
imp 1725 11950
imp 11951 89
imp 11930 11952
imp 11953 89
= 1714 449
imp 11955 89
all 11956
imp 11957 89
imp 11958 191
+ 1662 112
= 11960 540
= 411 11047
imp 11962 89
all 11963
imp 11964 89
+ 11052 127
= 17 11966
imp 11967 89
all 11968
imp 11969 89
imp 11970 89
imp 11965 11971
imp 11972 89
imp 11973 89
imp 11044 11974
imp 11975 89
imp 11976 89
imp 327 11977
imp 11978 89
imp 11979 89
all 11980
imp 11981 89
imp 11982 89
all 11983
imp 11984 89
imp 11985 482
imp 11986 89
imp 11987 89
imp 1751 11988
imp 11989 89
imp 11990 89
imp 11961 11991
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
imp 12002 89
all 12003
imp 12004 89
imp 10401 12005
imp 12006 89
imp 11959 12007
imp 12008 89
= 11379 449
imp 12010 89
all 12011
imp 12012 89
imp 12013 216
= 10033 1017
imp 12015 89
all 12016
imp 12017 89
= 11960 841
imp 11985 2284
imp 12020 89
imp 12021 89
imp 11424 12022
imp 12023 89
imp 12024 89
imp 12019 12025
imp 12026 89
imp 12027 89
all 12028
imp 12029 89
imp 12030 89
all 12031
imp 12032 89
imp 12033 89
all 12034
imp 12035 89
imp 12036 89
all 12037
imp 12038 89
imp 12018 12039
imp 12040 89
imp 12014 12041
imp 12042 89
imp 12009 12043
imp 11954 12044
imp 11929 12045
all 12046
+ 449 17
= 12048 529
imp 3295 2058
imp 614 2140
imp 12051 89
imp 12052 89
imp 3325 12053
imp 12054 89
imp 12055 89
imp 3301 12056
imp 12057 89
imp 12058 89
all 12059
imp 12060 89
imp 12061 89
all 12062
imp 12063 89
imp 12064 89
all 12065
imp 12066 89
imp 12067 89
all 12068
imp 12069 89
imp 3300 12070
imp 12071 89
imp 12050 12072
imp 12073 89
= 3291 1017
imp 12075 89
all 12076
imp 12077 89
imp 12078 191
= 1714 274
imp 12080 89
all 12081
imp 12082 89
+ 841 112
= 12084 753
= 411 11399
imp 12086 89
all 12087
imp 12088 89
+ 11404 127
= 17 12090
imp 12091 89
all 12092
imp 12093 89
imp 12094 89
imp 12089 12095
imp 12096 89
imp 12097 89
imp 11396 12098
imp 12099 89
imp 12100 89
imp 327 12101
imp 12102 89
imp 12103 89
all 12104
imp 12105 89
imp 12106 89
all 12107
imp 12108 89
imp 12109 482
imp 12110 89
imp 12111 89
imp 3325 12112
imp 12113 89
imp 12114 89
imp 12085 12115
imp 12116 89
imp 12117 89
all 12118
imp 12119 89
imp 12120 89
all 12121
imp 12122 89
imp 12123 89
all 12124
imp 12125 89
imp 12126 89
all 12127
imp 12128 89
imp 12083 12129
imp 12130 89
imp 12079 12131
imp 12132 89
= 11514 1017
imp 12134 89
all 12135
imp 12136 89
imp 12137 216
= 1714 275
imp 12139 89
all 12140
imp 12141 89
= 12084 2073
imp 12109 2284
imp 12144 89
imp 12145 89
imp 11559 12146
imp 12147 89
imp 12148 89
imp 12143 12149
imp 12150 89
imp 12151 89
all 12152
imp 12153 89
imp 12154 89
all 12155
imp 12156 89
imp 12157 89
all 12158
imp 12159 89
imp 12160 89
all 12161
imp 12162 89
imp 12142 12163
imp 12164 89
imp 12138 12165
imp 12166 89
imp 12133 12167
imp 12074 12168
imp 12049 12169
all 12170
all 12171
= 2052 274
= 2776 127
imp 12174 89
all 12175
imp 12176 89
imp 12177 2058
= 128 291
imp 12179 89
all 12180
imp 12181 89
= 2064 526
imp 2823 2143
imp 12184 89
imp 12185 89
imp 12183 12186
imp 12187 89
imp 12188 89
all 12189
imp 12190 89
imp 12191 89
all 12192
imp 12193 89
imp 12194 89
all 12195
imp 12196 89
imp 12197 89
all 12198
imp 12199 89
imp 12182 12200
imp 12201 89
imp 12178 12202
imp 12203 89
= 2776 410
imp 12205 89
all 12206
imp 12207 89
imp 12208 191
= 411 291
imp 12210 89
all 12211
imp 12212 89
= 2174 526
imp 2823 2213
imp 12215 89
imp 12216 89
imp 12214 12217
imp 12218 89
imp 12219 89
all 12220
imp 12221 89
imp 12222 89
all 12223
imp 12224 89
imp 12225 89
all 12226
imp 12227 89
imp 12228 89
all 12229
imp 12230 89
imp 12213 12231
imp 12232 89
imp 12209 12233
imp 12234 89
+ 2513 1
= 12236 410
imp 12237 89
all 12238
imp 12239 89
imp 12240 216
= 411 1662
imp 12242 89
all 12243
imp 12244 89
= 2174 527
= 169 297
imp 12247 89
all 12248
imp 12249 89
imp 12250 367
all 12251
all 12252
s 2796
* 12254 5
s 12255
= 372 12256
imp 12257 89
all 12258
imp 12259 89
* 1 12256
+ 12261 263
= 17 12262
imp 12263 89
all 12264
imp 12265 89
imp 12266 89
imp 12260 12267
imp 12268 89
imp 12269 89
imp 12253 12270
imp 12271 89
imp 12272 89
imp 327 12273
imp 12274 89
imp 12275 89
all 12276
imp 12277 89
imp 12278 89
all 12279
imp 12280 89
imp 12281 2287
imp 12282 89
imp 12283 89
imp 12246 12284
imp 12285 89
imp 12286 89
all 12287
imp 12288 89
imp 12289 89
all 12290
imp 12291 89
imp 12292 89
all 12293
imp 12294 89
imp 12295 89
all 12296
imp 12297 89
imp 12245 12298
imp 12299 89
imp 12241 12300
imp 12301 89
imp 12235 12302
imp 12204 12303
imp 12173 12304
all 12305
all 12306
all 12307
spec 2315 127 4214
spec 12308 112 12309
spec 12172 1 12310
spec 12047 17 12311
spec 11927 5 12312
mp 2500 12313 4214
mp 11822 12314 4214
mp 11800 12315 4214
mp 11775 4214 12316
intro 12317
gen 12318
mp 2502 11750 12319
intro 12320
dne 12321
mp 2623 4214 12322
intro 12323
imp 2240 191
imp 2277 2213
imp 12326 89
imp 12327 89
imp 2242 12328
imp 12329 89
imp 12330 89
all 12331
imp 12332 89
imp 12333 89
all 12334
imp 12335 89
imp 12336 89
all 12337
imp 12338 89
imp 12339 89
all 12340
imp 12341 89
imp 1405 12342
imp 12343 89
imp 12325 12344
imp 12345 89
= 1 18
= 13 51
= 1 17
= 273 112
imp 12350 89
all 12351
imp 12352 89
imp 12353 1828
= 113 112
imp 12355 89
all 12356
imp 12357 89
= 2363 448
imp 2412 1885
imp 12360 89
imp 12361 89
imp 1689 12362
imp 12363 89
imp 12364 89
imp 12359 12365
imp 12366 89
imp 12367 89
all 12368
imp 12369 89
imp 12370 89
all 12371
imp 12372 89
imp 12373 89
all 12374
imp 12375 89
imp 12376 89
all 12377
imp 12378 89
imp 12358 12379
imp 12380 89
imp 12354 12381
imp 12382 89
imp 12353 2058
imp 1689 2415
imp 12385 89
imp 12386 89
imp 12359 12387
imp 12388 89
imp 12389 89
all 12390
imp 12391 89
imp 12392 89
all 12393
imp 12394 89
imp 12395 89
all 12396
imp 12397 89
imp 12398 89
all 12399
imp 12400 89
imp 12358 12401
imp 12402 89
imp 12384 12403
imp 12404 89
= 411 127
imp 12406 89
all 12407
imp 12408 89
imp 12409 515
= 128 127
imp 12411 89
all 12412
imp 12413 89
= 2064 529
imp 2388 11199
imp 12416 89
imp 12417 89
imp 12415 12418
imp 12419 89
imp 12420 89
all 12421
imp 12422 89
imp 12423 89
all 12424
imp 12425 89
imp 12426 89
all 12427
imp 12428 89
imp 12429 89
all 12430
imp 12431 89
imp 12414 12432
imp 12433 89
imp 12410 12434
imp 12435 89
imp 12409 191
imp 2388 9811
imp 12438 89
imp 12439 89
imp 12415 12440
imp 12441 89
imp 12442 89
all 12443
imp 12444 89
imp 12445 89
all 12446
imp 12447 89
imp 12448 89
all 12449
imp 12450 89
imp 12451 89
all 12452
imp 12453 89
imp 12414 12454
imp 12455 89
imp 12437 12456
imp 12457 89
imp 12458 512
imp 12436 12459
= 372 263
imp 12461 89
all 12462
imp 12463 89
imp 12464 2058
= 2661 263
imp 12466 89
all 12467
imp 12468 89
= 2666 274
imp 2100 11298
imp 12471 89
imp 12472 89
imp 12470 12473
imp 12474 89
imp 12475 89
all 12476
imp 12477 89
imp 12478 89
all 12479
imp 12480 89
imp 12481 89
all 12482
imp 12483 89
imp 12484 89
all 12485
imp 12486 89
imp 12469 12487
imp 12488 89
imp 12465 12489
imp 12490 89
imp 12464 191
imp 2100 2694
imp 12493 89
imp 12494 89
imp 12470 12495
imp 12496 89
imp 12497 89
all 12498
imp 12499 89
imp 12500 89
all 12501
imp 12502 89
imp 12503 89
all 12504
imp 12505 89
imp 12506 89
all 12507
imp 12508 89
imp 12469 12509
imp 12510 89
imp 12492 12511
imp 12512 89
imp 12513 104
imp 12491 12514
all 12515
imp 10182 2058
imp 10067 2415
imp 12518 89
imp 12519 89
imp 10188 12520
imp 12521 89
imp 12522 89
all 12523
imp 12524 89
imp 12525 89
all 12526
imp 12527 89
imp 12528 89
all 12529
imp 12530 89
imp 12531 89
all 12532
imp 12533 89
imp 10187 12534
imp 12535 89
imp 12517 12536
imp 12537 89
imp 10209 104
imp 12538 12539
all 12540
all 12541
spec 2466 17 4214
spec 12542 17 12543
spec 12516 5 12544
spec 12460 51 12545
= 7 127
imp 12547 89
all 12548
imp 12549 89
imp 12550 515
= 2064 127
imp 1855 11199
imp 12553 89
imp 12554 89
imp 12552 12555
imp 12556 89
imp 12557 89
all 12558
imp 12559 89
imp 12560 89
all 12561
imp 12562 89
imp 12563 89
all 12564
imp 12565 89
imp 12566 89
all 12567
imp 12568 89
imp 1473 12569
imp 12570 89
imp 12551 12571
imp 12572 89
subst 12573 112 17 4214 4214
mp 12405 12546 12574
spec 2493 17 4214
mp 12383 12575 12576
refl 5
law 12578
subst 12349 5 51 12577 12579
= 231 51
imp 2234 191
imp 2168 12582
imp 11022 191
imp 10995 12584
all 12585
spec 2352 112 4214
spec 12586 168 12587
spec 12583 1 12588
= 7 410
imp 12590 89
all 12591
imp 12592 89
subst 11164 112 17 4214 11166
spec 92 168 4214
subst 12593 17 112 12594 12595
mp 2498 12589 12596
mp 2564 12597 4214
subst 6898 1 0 12598 6900
add0 51
law 12600
subst 12581 0 1 12599 12601
subst 12348 51 5 12580 12602
refl 8
law 12604
subst 12347 8 51 12603 12605
imp 12593 1828
= 2174 127
imp 2210 1885
imp 12609 89
imp 12610 89
imp 1855 12611
imp 12612 89
imp 12613 89
imp 12608 12614
imp 12615 89
imp 12616 89
all 12617
imp 12618 89
imp 12619 89
all 12620
imp 12621 89
imp 12622 89
all 12623
imp 12624 89
imp 12625 89
all 12626
imp 12627 89
imp 6779 12628
imp 12629 89
imp 12607 12630
imp 12631 89
= 256 193
refl 168
law 12634
subst 12633 17 112 12594 12635
spec 2493 168 4214
subst 12632 168 256 12636 12637
subst 12346 51 8 12606 12638
mp 2623 4214 12639
intro 12640
mp 11722 12324 12641
intro 12642
dne 12643
mp 2623 4214 12644
intro 12645
= 13 0
imp 9832 191
imp 2057 12648
spec 12586 17 12587
spec 12649 5 12650
mp 2357 12651 4214
mp 2436 12652 4214
subst 12349 5 0 12653 12579
= 2 0
= 113 256
imp 12656 89
all 12657
imp 12658 89
imp 1473 11733
imp 2057 12660
= 10033 5
imp 12662 89
all 12663
imp 12664 89
imp 108 12665
imp 10995 12666
all 12667
spec 125 256 4214
spec 12668 17 12669
spec 12661 168 12670
mp 2357 12671 4214
spec 102 17 4214
mp 12659 12672 12673
mp 2498 12589 12674
mp 2564 12675 4214
subst 6898 1 0 12676 6900
add0 0
law 12678
subst 12655 0 1 12677 12679
subst 12647 0 5 12654 12680
subst 12347 8 0 12681 12605
= 2236 5
imp 12683 89
all 12684
imp 12685 89
imp 12686 975
= 8 371
imp 12688 89
all 12689
imp 12690 89
= 977 275
imp 2277 1053
imp 12693 89
imp 12694 89
imp 12692 12695
imp 12696 89
imp 12697 89
all 12698
imp 12699 89
imp 12700 89
all 12701
imp 12702 89
imp 12703 89
all 12704
imp 12705 89
imp 12706 89
all 12707
imp 12708 89
imp 12691 12709
imp 12710 89
imp 12687 12711
imp 12712 89
imp 12686 12713
spec 1076 256 4214
spec 12714 168 12715
= 2236 6
imp 12717 89
all 12718
imp 12719 89
imp 11733 12720
spec 175 256 4214
spec 12721 17 12722
mp 2357 12723 4214
mp 2569 12716 12724
subst 12346 0 8 12682 12725
mp 2623 4214 12726
intro 12727
mp 11720 12646 12728
intro 12729
dne 12730
intro 12731
intro 12732
gen 12733
gen 12734
gen 12735
gen 12736
mp 2629 11719 12737
intro 12738
spec 1651 1 4214
= 169 17
imp 12741 89
all 12742
imp 12743 89
imp 12744 1828
= 25 17
imp 12746 89
all 12747
imp 12748 89
= 1653 263
imp 1713 1885
imp 12751 89
imp 12752 89
imp 1009 12753
imp 12754 89
imp 12755 89
imp 12750 12756
imp 12757 89
imp 12758 89
all 12759
imp 12760 89
imp 12761 89
all 12762
imp 12763 89
imp 12764 89
all 12765
imp 12766 89
imp 12767 89
all 12768
imp 12769 89
imp 12749 12770
imp 12771 89
imp 12745 12772
imp 12773 89
* 52 51
= 12775 1
+ 5 0
= 12777 5
+ 17 0
= 12779 17
= 1880 5
imp 12781 12383
imp 1938 12782
imp 2034 12783
imp 2034 12784
imp 12780 12785
+ 112 0
= 12787 112
imp 4871 89
imp 447 12789
imp 12790 89
imp 12791 89
imp 327 12792
imp 12793 89
imp 12794 89
all 12795
imp 12796 89
imp 12797 89
all 12798
imp 12799 89
= 411 451
imp 12801 89
all 12802
imp 12803 89
+ 456 127
= 17 12805
imp 12806 89
all 12807
imp 12808 89
imp 12809 89
imp 12804 12810
imp 12811 89
imp 12812 89
imp 447 12813
imp 12814 89
imp 12815 89
imp 327 12816
imp 12817 89
imp 12818 89
all 12819
imp 12820 89
imp 12821 89
all 12822
imp 12823 89
imp 12409 1828
imp 2134 1885
imp 12826 89
imp 12827 89
imp 2388 12828
imp 12829 89
imp 12830 89
imp 12415 12831
imp 12832 89
imp 12833 89
all 12834
imp 12835 89
imp 12836 89
all 12837
imp 12838 89
imp 12839 89
all 12840
imp 12841 89
imp 12842 89
all 12843
imp 12844 89
imp 12414 12845
imp 12846 89
imp 12825 12847
imp 12848 89
imp 1881 12849
imp 1938 12850
imp 12824 12851
imp 12800 12852
imp 12788 12853
all 12854
+ 127 0
= 12856 127
imp 12464 1828
imp 2691 1885
imp 12859 89
imp 12860 89
imp 2100 12861
imp 12862 89
imp 12863 89
imp 12470 12864
imp 12865 89
imp 12866 89
all 12867
imp 12868 89
imp 12869 89
all 12870
imp 12871 89
imp 12872 89
all 12873
imp 12874 89
imp 12875 89
all 12876
imp 12877 89
imp 12469 12878
imp 12879 89
imp 12858 12880
imp 12881 89
imp 1881 12882
imp 1938 12883
imp 1044 12884
imp 1855 12885
imp 12857 12886
all 12887
all 12888
= 10033 448
imp 12890 89
all 12891
imp 12892 89
imp 12893 1828
= 1721 448
imp 12895 89
all 12896
imp 12897 89
= 1726 291
imp 1785 1885
imp 12900 89
imp 12901 89
imp 10067 12902
imp 12903 89
imp 12904 89
imp 12899 12905
imp 12906 89
imp 12907 89
all 12908
imp 12909 89
imp 12910 89
all 12911
imp 12912 89
imp 12913 89
all 12914
imp 12915 89
imp 12916 89
all 12917
imp 12918 89
imp 12898 12919
imp 12920 89
imp 12894 12921
imp 12922 89
imp 1881 12923
imp 476 12924
imp 1713 12925
imp 1009 12926
imp 12750 12927
all 12928
all 12929
all 12930
= 1714 529
imp 12932 89
all 12933
imp 12934 89
imp 12935 1719
= 535 529
imp 12937 89
all 12938
imp 12939 89
= 541 540
imp 614 1791
imp 12942 89
imp 12943 89
imp 1751 12944
imp 12945 89
imp 12946 89
imp 12941 12947
imp 12948 89
imp 12949 89
all 12950
imp 12951 89
imp 12952 89
all 12953
imp 12954 89
imp 12955 89
all 12956
imp 12957 89
imp 12958 89
all 12959
imp 12960 89
imp 12940 12961
imp 12962 89
imp 12936 12963
imp 12964 89
imp 478 12965
imp 476 12966
imp 2412 12967
imp 1689 12968
imp 12359 12969
all 12970
all 12971
all 12972
all 12973
imp 10223 1719
imp 3325 1794
imp 12976 89
imp 12977 89
imp 10229 12978
imp 12979 89
imp 12980 89
all 12981
imp 12982 89
imp 12983 89
all 12984
imp 12985 89
imp 12986 89
all 12987
imp 12988 89
imp 12989 89
all 12990
imp 12991 89
imp 10228 12992
imp 12993 89
imp 12975 12994
imp 12995 89
imp 478 12996
imp 476 12997
imp 1713 12998
imp 2388 12999
imp 10335 13000
all 13001
all 13002
all 13003
all 13004
all 13005
spec 1826 5 4214
spec 13006 5 13007
spec 12974 51 13008
spec 12931 0 13009
spec 12889 1 13010
spec 12855 1 13011
spec 12786 51 13012
add0 5
law 13014
mp 12778 13013 13015
mp 1607 13016 4214
mp 1607 13017 4214
mp 1096 13018 4214
* 5 51
* 13020 51
= 13021 1
spec 53 1 4214
= 13021 52
refl 12775
law 13025
subst 13024 52 1 13023 13026
subst 13022 52 1 13023 13027
mp 12776 13019 13028
mp 12774 4214 13029
intro 13030
gen 13031
mp 1650 12740 13032
intro 13033
dne 13034
gen 13035
mp 2494 12739 13036
intro 13037
imp 290 89
imp 985 13039
imp 13040 89
imp 13041 89
imp 327 13042
imp 13043 89
imp 13044 89
all 13045
imp 13046 89
imp 13047 89
all 13048
imp 13049 89
imp 13050 89
all 13051
spec 1651 127 4214
= 127 112
imp 476 89
all 13055
spec 1651 17 4214
= 263 127
= 69 193
imp 13059 89
all 13060
= 59 0
imp 13062 89
spec 198 59 4214
= 0 59
imp 1104 10803
spec 189 0 4214
spec 13066 59 13067
= 231 148
imp 13069 89
all 13070
imp 13071 89
imp 1104 13072
imp 1336 13073
spec 1111 5 4214
spec 13074 1 13075
imp 3849 89
imp 2107 13077
imp 13078 89
imp 13079 89
imp 327 13080
imp 13081 89
imp 13082 89
all 13083
imp 13084 89
imp 13085 89
all 13086
imp 13087 89
imp 13088 1104
spec 2318 448 4214
spec 13089 5 13090
mp 2412 13091 4214
mp 1100 13076 13092
imp 4897 89
imp 1016 13094
imp 13095 89
imp 13096 89
imp 327 13097
imp 13098 89
imp 13099 89
all 13100
imp 13101 89
imp 13102 89
all 13103
imp 13104 89
imp 13105 1104
spec 2318 112 4214
spec 13106 1 13107
mp 476 13108 4214
mp 1104 13093 13109
mp 1108 13068 13110
= 1 69
subst 13112 59 0 4214 10111
mp 13065 13111 13113
intro 13114
mp 13063 13064 13115
= 448 263
* 448 193
* 263 193
= 13118 13119
* 529 193
= 13121 13118
= 529 448
imp 13122 13123
* 274 193
= 13125 221
= 274 5
imp 13126 13127
all 13128
spec 229 448 4214
spec 13129 263 13130
spec 13124 1 13131
* 529 1
* 448 1
= 13133 13134
* 529 1207
= 13136 1
* 69 448
* 263 69
* 1207 529
= 13140 1
= 127 1
* 69 263
* 1207 448
= 13144 1
* 17 263
* 5 13146
* 448 1207
= 1 13148
= 13148 1
* 5 17
* 263 13151
* 17 112
* 448 13153
= 13154 1
* 263 17
* 5 13156
* 448 112
* 17 13158
= 13159 70
* 1 448
= 13134 13161
spec 66 263 4214
spec 13162 17 13163
refl 13157
law 13165
subst 13160 13156 13146 13164 13166
* 5 263
* 13168 17
* 17 448
* 13170 1
* 17 13134
= 13171 13172
* 148 1
* 112 59
= 13174 13175
all 13176
spec 86 5 4214
spec 13177 263 13178
spec 13173 17 13179
* 263 5
* 13181 17
* 448 17
* 13183 112
* 1 112
= 13184 13185
spec 13162 5 13163
refl 13182
law 13188
subst 13186 13181 13168 13187 13189
= 1 13184
* 13183 1
* 448 70
= 13192 13193
* 529 5
* 13195 1
* 529 59
= 13196 13197
all 13198
spec 86 263 4214
spec 13199 5 13200
spec 13194 17 13201
subst 13191 13182 13152 13202 13189
subst 13155 13182 13169 13190 13203
subst 13155 13169 13157 13180 13204
subst 13155 13157 13147 13167 13205
= 13148 13134
= 1113 13185
spec 66 17 4214
spec 13208 5 13209
refl 13139
law 13211
subst 13207 69 13151 13210 13212
subst 13150 13152 13147 13206 13213
subst 13149 13139 13147 13214 13212
* 13151 263
* 13153 1
* 17 1113
= 13217 13218
spec 13177 17 13178
spec 13219 263 13220
= 13144 13161
refl 13143
law 13223
subst 13222 69 13151 13210 13224
subst 13145 13216 13147 13221 13225
subst 13145 13147 13139 13215 13226
= 1 13144
= 10033 2075
imp 13229 89
all 13230
imp 13231 89
+ 2080 448
= 17 13233
imp 13234 89
all 13235
imp 13236 89
imp 13237 89
imp 13232 13238
imp 13239 89
imp 13240 89
imp 2072 13241
imp 13242 89
imp 13243 89
imp 327 13244
imp 13245 89
imp 13246 89
all 13247
imp 13248 89
imp 13249 89
all 13250
imp 13251 89
= 11894 274
= 263 0
imp 2780 13254
* 59 291
= 13256 17
imp 13257 89
imp 476 13258
imp 13259 89
imp 13260 89
imp 2858 13261
imp 13262 89
imp 13263 89
imp 2823 13264
imp 13265 89
imp 13266 89
imp 2788 13267
imp 13268 89
imp 13269 89
all 13270
imp 13271 89
imp 13272 89
all 13273
imp 13274 89
imp 13275 89
all 13276
imp 13277 89
imp 13278 89
all 13279
imp 13280 89
imp 2786 13281
imp 13282 89
imp 13255 13283
imp 13284 89
= 448 0
imp 3218 13286
* 59 540
= 13288 17
imp 13289 89
imp 476 13290
imp 13291 89
imp 13292 89
imp 3250 13293
imp 13294 89
imp 13295 89
imp 887 13296
imp 13297 89
imp 13298 89
imp 3226 13299
imp 13300 89
imp 13301 89
all 13302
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
imp 3224 13313
imp 13314 89
imp 13287 13315
imp 13316 89
+ 274 263
= 13318 291
= 1714 1760
imp 13320 89
all 13321
imp 13322 89
+ 1765 529
= 17 13324
imp 13325 89
all 13326
imp 13327 89
imp 13328 89
imp 13323 13329
imp 13330 89
imp 13331 89
imp 1758 13332
imp 13333 89
imp 13334 89
imp 327 13335
imp 13336 89
imp 13337 89
all 13338
imp 13339 89
imp 13340 89
all 13341
imp 13342 89
* 1113 448
= 13344 127
imp 13050 13345
imp 13252 13346
imp 13343 13347
imp 13319 13348
imp 13317 13349
= 529 0
imp 8059 13351
* 59 753
= 13353 17
imp 13354 89
imp 476 13355
imp 13356 89
imp 13357 89
imp 8091 13358
imp 13359 89
imp 13360 89
imp 7788 13361
imp 13362 89
imp 13363 89
imp 8067 13364
imp 13365 89
imp 13366 89
all 13367
imp 13368 89
imp 13369 89
all 13370
imp 13371 89
imp 13372 89
all 13373
imp 13374 89
imp 13375 89
all 13376
imp 13377 89
imp 8065 13378
imp 13379 89
imp 13352 13380
imp 13381 89
+ 291 448
= 13383 540
= 3291 589
imp 13385 89
all 13386
imp 13387 89
+ 594 274
= 17 13389
imp 13390 89
all 13391
imp 13392 89
imp 13393 89
imp 13388 13394
imp 13395 89
imp 13396 89
imp 586 13397
imp 13398 89
imp 13399 89
imp 327 13400
imp 13401 89
imp 13402 89
all 13403
imp 13404 89
imp 13405 89
all 13406
imp 13407 89
imp 4048 89
imp 1661 13409
imp 13410 89
imp 13411 89
imp 327 13412
imp 13413 89
imp 13414 89
all 13415
imp 13416 89
imp 13417 89
all 13418
imp 13419 89
= 11826 263
imp 13420 13421
imp 1785 13422
imp 13408 13423
imp 13384 13424
imp 13382 13425
all 13426
= 274 0
imp 757 13428
* 59 526
= 13430 17
imp 13431 89
imp 476 13432
imp 13433 89
imp 13434 89
imp 800 13435
imp 13436 89
imp 13437 89
imp 579 13438
imp 13439 89
imp 13440 89
imp 766 13441
imp 13442 89
imp 13443 89
all 13444
imp 13445 89
imp 13446 89
all 13447
imp 13448 89
imp 13449 89
all 13450
imp 13451 89
imp 13452 89
all 13453
imp 13454 89
imp 763 13455
imp 13456 89
imp 13429 13457
imp 13458 89
+ 540 529
= 13460 753
imp 13088 1787
imp 614 13462
imp 3325 13463
imp 13461 13464
imp 13459 13465
all 13466
all 13467
= 291 0
imp 7681 13469
* 59 299
= 13471 17
imp 13472 89
imp 476 13473
imp 13474 89
imp 13475 89
imp 7713 13476
imp 13477 89
imp 13478 89
imp 3131 13479
imp 13480 89
imp 13481 89
imp 7689 13482
imp 13483 89
imp 13484 89
all 13485
imp 13486 89
imp 13487 89
all 13488
imp 13489 89
imp 13490 89
all 13491
imp 13492 89
imp 13493 89
all 13494
imp 13495 89
imp 7687 13496
imp 13497 89
imp 13470 13498
imp 13499 89
imp 476 13257
imp 2858 13501
imp 2823 13502
imp 2788 13503
imp 13500 13504
all 13505
all 13506
all 13507
imp 3436 1719
imp 440 1791
imp 13510 89
imp 13511 89
imp 3466 13512
imp 13513 89
imp 13514 89
imp 3442 13515
imp 13516 89
imp 13517 89
all 13518
imp 13519 89
imp 13520 89
all 13521
imp 13522 89
imp 13523 89
all 13524
imp 13525 89
imp 13526 89
all 13527
imp 13528 89
imp 3441 13529
imp 13530 89
imp 13509 13531
imp 13532 89
imp 3250 2040
imp 887 13534
imp 3226 13535
imp 13533 13536
all 13537
all 13538
all 13539
all 13540
= 2973 448
imp 13542 89
all 13543
imp 13544 89
imp 13545 1719
= 1721 542
imp 13547 89
all 13548
imp 13549 89
= 1726 551
imp 3020 1794
imp 13552 89
imp 13553 89
imp 13551 13554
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
imp 13565 89
all 13566
imp 13567 89
imp 13550 13568
imp 13569 89
imp 13546 13570
imp 13571 89
= 1653 764
imp 7788 2041
imp 13573 13574
imp 13572 13575
all 13576
all 13577
all 13578
all 13579
all 13580
spec 2050 274 4214
spec 13581 529 13582
spec 13541 263 13583
spec 13508 127 13584
spec 13468 112 13585
spec 13427 17 13586
spec 13350 5 13587
mp 13285 13588 4214
mp 13253 13589 4214
mp 13252 13590 4214
mp 2388 13591 4214
mp 1044 13592 4214
subst 13228 13143 112 13593 13224
subst 13142 13143 13139 13227 13594
imp 2780 13286
imp 2858 13293
imp 13597 89
imp 13598 89
imp 2823 13599
imp 13600 89
imp 13601 89
imp 2788 13602
imp 13603 89
imp 13604 89
all 13605
imp 13606 89
imp 13607 89
all 13608
imp 13609 89
imp 13610 89
all 13611
imp 13612 89
imp 13613 89
all 13614
imp 13615 89
imp 2786 13616
imp 13617 89
imp 13596 13618
imp 13619 89
imp 3218 13351
imp 3250 13358
imp 13622 89
imp 13623 89
imp 887 13624
imp 13625 89
imp 13626 89
imp 3226 13627
imp 13628 89
imp 13629 89
all 13630
imp 13631 89
imp 13632 89
all 13633
imp 13634 89
imp 13635 89
all 13636
imp 13637 89
imp 13638 89
all 13639
imp 13640 89
imp 3224 13641
imp 13642 89
imp 13621 13643
imp 13644 89
* 1113 529
= 13646 127
imp 13050 13647
imp 13252 13648
imp 13343 13649
imp 13319 13650
imp 13645 13651
imp 8059 13428
imp 8091 13435
imp 13654 89
imp 13655 89
imp 7788 13656
imp 13657 89
imp 13658 89
imp 8067 13659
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
imp 13670 89
all 13671
imp 13672 89
imp 8065 13673
imp 13674 89
imp 13653 13675
imp 13676 89
= 1786 263
imp 13420 13678
imp 1785 13679
imp 13408 13680
imp 13384 13681
imp 13677 13682
all 13683
imp 757 13469
imp 800 13476
imp 13686 89
imp 13687 89
imp 579 13688
imp 13689 89
imp 13690 89
imp 766 13691
imp 13692 89
imp 13693 89
all 13694
imp 13695 89
imp 13696 89
all 13697
imp 13698 89
imp 13699 89
all 13700
imp 13701 89
imp 13702 89
all 13703
imp 13704 89
imp 763 13705
imp 13706 89
imp 13685 13707
imp 13708 89
imp 13088 13257
imp 614 13710
imp 3325 13711
imp 13461 13712
imp 13709 13713
all 13714
all 13715
= 540 0
imp 7681 13717
* 59 764
= 13719 17
imp 13720 89
imp 476 13721
imp 13722 89
imp 13723 89
imp 7713 13724
imp 13725 89
imp 13726 89
imp 3131 13727
imp 13728 89
imp 13729 89
imp 7689 13730
imp 13731 89
imp 13732 89
all 13733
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
imp 7687 13744
imp 13745 89
imp 13718 13746
imp 13747 89
imp 476 13289
imp 2858 13749
imp 2823 13750
imp 2788 13751
imp 13748 13752
all 13753
all 13754
all 13755
spec 13541 448 13583
spec 13756 127 13757
spec 13716 112 13758
spec 13684 17 13759
spec 13652 5 13760
mp 13620 13761 4214
mp 13253 13762 4214
mp 13252 13763 4214
mp 2388 13764 4214
mp 1044 13765 4214
subst 13141 112 13139 13595 13766
* 5 13170
= 1 13140
* 13151 448
spec 13219 448 13220
* 1 529
= 13140 13772
refl 13138
law 13774
subst 13773 69 13151 13210 13775
subst 13141 13770 13768 13771 13776
subst 13769 13138 13768 13777 13775
* 448 13151
* 529 13153
= 13780 1
* 5 13183
* 529 112
* 17 13783
= 13784 70
= 13133 13772
spec 66 448 4214
spec 13786 17 13787
refl 13782
law 13789
subst 13785 13183 13170 13788 13790
* 5 448
* 13792 17
* 17 529
* 13794 1
* 17 13133
= 13795 13796
spec 13177 448 13178
spec 13797 17 13798
* 448 5
* 13800 17
* 529 17
* 13802 112
= 13803 13185
spec 13786 5 13787
refl 13801
law 13806
subst 13804 13800 13792 13805 13807
= 1 13803
* 13802 1
* 529 70
= 13810 13811
* 274 5
* 13813 1
* 274 59
= 13814 13815
all 13816
spec 86 448 4214
spec 13817 5 13818
spec 13812 17 13819
subst 13809 13801 13779 13820 13807
subst 13781 13801 13793 13808 13821
subst 13781 13793 13782 13799 13822
subst 13781 13782 13768 13791 13823
= 13136 13133
* 448 69
refl 13826
law 13827
subst 13825 69 13151 13210 13828
subst 13137 13779 13768 13824 13829
subst 13137 13768 13138 13778 13830
subst 13137 13138 13139 13767 13831
subst 13135 69 193 4214 13832
mp 13120 13132 13833
mp 13117 4214 13834
intro 13835
gen 13836
mp 13061 13116 13837
intro 13838
dne 13839
mp 13058 4214 13840
intro 13841
gen 13842
mp 13056 13057 13843
intro 13844
dne 13845
mp 13054 4214 13846
intro 13847
gen 13848
mp 13052 13053 13849
intro 13850
dne 13851
mp 11721 4214 13852
intro 13853
gen 13854
mp 13052 13053 13855
intro 13856
dne 13857
mp 37 4214 13858
intro 13859
gen 13860
mp 2361 11742 13861
intro 13862
dne 13863
mp 104 4214 13864
intro 13865
spec 12649 1 12650
mp 2357 13867 4214
mp 2461 13868 4214
subst 6898 1 0 13869 6900
subst 512 0 1 13870 12653
mp 104 4214 13871
intro 13872
mp 11720 13866 13873
intro 13874
dne 13875
intro 13876
intro 13877
gen 13878
gen 13879
gen 13880
gen 13881
mp 2467 13038 13882
intro 13883
mp 2324 4214 4214
intro 13885
intro 13886
mp 2347 4214 13887
intro 13888
dne 13889
mp 2323 13890 4214
intro 13891
intro 13892
gen 13893
gen 13894
gen 13895
mp 2353 13884 13896
intro 13897
imp 1965 1104
all 13899
imp 2318 13900
all 13901
imp 1938 1104
all 13903
ind 2318
spec 1940 1 4214
mp 1938 13906 4214
subst 6898 1 51 13907 6900
spec 235 0 4214
subst 1104 51 1 13908 13909
intro 13910
gen 13911
mp 13904 13905 13912
= 169 1017
imp 13914 89
all 13915
imp 13916 89
imp 13917 367
all 13918
all 13919
imp 4402 89
imp 13920 13921
imp 13922 89
imp 13923 89
imp 327 13924
imp 13925 89
imp 13926 89
all 13927
imp 13928 89
imp 13929 89
all 13930
imp 13931 89
= 5 1162
imp 13933 89
imp 476 13934
imp 13935 89
imp 13936 89
all 13937
imp 13938 89
imp 13932 13939
spec 2009 5 4214
spec 13940 1 13941
mp 1965 13942 4214
subst 12349 5 2000 4214 12579
= 231 256
imp 13945 89
all 13946
imp 13947 89
= 231 410
imp 13949 89
all 13950
imp 13951 89
= 231 1406
imp 13953 89
all 13954
imp 13955 89
imp 1104 13956
imp 13952 13957
spec 1111 168 4214
spec 13958 1 13959
spec 235 17 4214
mp 13948 13960 13961
imp 476 1104
spec 13963 1 4214
mp 1999 13964 4214
mp 1104 13962 13965
subst 1104 2000 5 13944 13966
intro 13967
mp 2001 4214 4214
intro 13969
intro 13970
mp 2003 4214 13971
intro 13972
dne 13973
mp 2001 13968 13974
intro 13975
mp 1999 4214 4214
intro 13977
intro 13978
mp 2003 4214 13979
intro 13980
dne 13981
mp 1999 13976 13982
intro 13983
mp 2004 13984 4214
mp 1100 4214 13985
intro 13986
gen 13987
mp 2006 13943 13988
intro 13989
dne 13990
intro 13991
gen 13992
intro 13993
gen 13994
mp 13902 13913 13995
mp 2319 13898 13996
intro 13997
imp 11886 11127
imp 11354 11139
imp 14000 89
imp 14001 89
imp 11072 14002
imp 14003 89
imp 14004 89
imp 11893 14005
imp 14006 89
imp 14007 89
all 14008
imp 14009 89
imp 14010 89
all 14011
imp 14012 89
imp 14013 89
all 14014
imp 14015 89
imp 14016 89
all 14017
imp 14018 89
imp 11892 14019
imp 14020 89
imp 13999 14021
imp 14022 89
= 6090 0
imp 12013 14024
* 59 6117
= 14026 17
imp 14027 89
imp 476 14028
imp 14029 89
imp 14030 89
imp 11985 14031
imp 14032 89
imp 14033 89
imp 11424 14034
imp 14035 89
imp 14036 89
imp 12019 14037
imp 14038 89
imp 14039 89
all 14040
imp 14041 89
imp 14042 89
all 14043
imp 14044 89
imp 14045 89
all 14046
imp 14047 89
imp 14048 89
all 14049
imp 14050 89
imp 12018 14051
imp 14052 89
imp 14025 14053
imp 14054 89
imp 12137 10777
* 59 6150
= 14057 17
imp 14058 89
imp 476 14059
imp 14060 89
imp 14061 89
imp 12109 14062
imp 14063 89
imp 14064 89
imp 11559 14065
imp 14066 89
imp 14067 89
imp 12143 14068
imp 14069 89
imp 14070 89
all 14071
imp 14072 89
imp 14073 89
all 14074
imp 14075 89
imp 14076 89
all 14077
imp 14078 89
imp 14079 89
all 14080
imp 14081 89
imp 12142 14082
imp 14083 89
imp 14056 14084
imp 14085 89
* 371 1
* 450 14087
* 14088 977
* 1017 17
= 14089 14090
* 275 112
s 14092
+ 14093 1
= 14094 6059
imp 14095 89
all 14096
imp 14097 89
+ 6064 14092
= 17 14099
imp 14100 89
all 14101
imp 14102 89
imp 14103 89
imp 14098 14104
imp 14105 89
imp 14106 89
imp 11627 14107
imp 14108 89
imp 14109 89
imp 327 14110
imp 14111 89
imp 14112 89
all 14113
imp 14114 89
imp 14115 89
all 14116
imp 14117 89
* 1662 127
s 14119
+ 14120 1
= 14121 2515
imp 14122 89
all 14123
imp 14124 89
+ 2520 14119
= 17 14126
imp 14127 89
all 14128
imp 14129 89
imp 14130 89
imp 14125 14131
imp 14132 89
imp 14133 89
imp 2512 14134
imp 14135 89
imp 14136 89
imp 327 14137
imp 14138 89
imp 14139 89
all 14140
imp 14141 89
imp 14142 89
all 14143
imp 14144 89
* 841 263
s 14146
+ 14147 1
= 14148 2185
imp 14149 89
all 14150
imp 14151 89
+ 2190 14146
= 17 14153
imp 14154 89
all 14155
imp 14156 89
imp 14157 89
imp 14152 14158
imp 14159 89
imp 14160 89
imp 2182 14161
imp 14162 89
imp 14163 89
imp 327 14164
imp 14165 89
imp 14166 89
all 14167
imp 14168 89
imp 14169 89
all 14170
imp 14171 89
+ 449 371
= 14173 1017
+ 1017 449
= 14175 275
* 2073 448
s 14177
+ 14178 1
= 14179 2252
imp 14180 89
all 14181
imp 14182 89
+ 2257 14177
= 17 14184
imp 14185 89
all 14186
imp 14187 89
imp 14188 89
imp 14183 14189
imp 14190 89
imp 14191 89
imp 2249 14192
imp 14193 89
imp 14194 89
imp 327 14195
imp 14196 89
imp 14197 89
all 14198
imp 14199 89
imp 14200 89
all 14201
imp 14202 89
= 273 2515
imp 14204 89
all 14205
imp 14206 89
+ 2520 112
= 17 14208
imp 14209 89
all 14210
imp 14211 89
imp 14212 89
imp 14207 14213
imp 14214 89
imp 14215 89
imp 2512 14216
imp 14217 89
imp 14218 89
imp 327 14219
imp 14220 89
imp 14221 89
all 14222
imp 14223 89
imp 14224 89
all 14225
imp 14226 89
* 14090 1
* 14228 2278
= 14229 14092
= 12236 275
imp 14231 89
all 14232
imp 14233 89
= 2278 0
imp 14234 14235
= 3291 1662
imp 14237 89
all 14238
imp 14239 89
+ 2073 112
= 14241 527
= 411 11534
imp 14243 89
all 14244
imp 14245 89
+ 11539 127
= 17 14247
imp 14248 89
all 14249
imp 14250 89
imp 14251 89
imp 14246 14252
imp 14253 89
imp 14254 89
imp 11531 14255
imp 14256 89
imp 14257 89
imp 327 14258
imp 14259 89
imp 14260 89
all 14261
imp 14262 89
imp 14263 89
all 14264
imp 14265 89
+ 291 274
* 59 14267
= 14268 17
imp 14269 89
imp 476 14270
imp 14271 89
imp 14272 89
imp 14266 14273
imp 14274 89
imp 14275 89
imp 12281 14276
imp 14277 89
imp 14278 89
imp 14242 14279
imp 14280 89
imp 14281 89
all 14282
imp 14283 89
imp 14284 89
all 14285
imp 14286 89
imp 14287 89
all 14288
imp 14289 89
imp 14290 89
all 14291
imp 14292 89
imp 14240 14293
imp 14294 89
imp 14236 14295
imp 14296 89
imp 14230 14297
imp 14227 14298
imp 14172 14299
imp 14203 14300
imp 14176 14301
+ 275 1017
= 14303 1662
* 527 529
s 14305
+ 14306 1
= 14307 11047
imp 14308 89
all 14309
imp 14310 89
+ 11052 14305
= 17 14312
imp 14313 89
all 14314
imp 14315 89
imp 14316 89
imp 14311 14317
imp 14318 89
imp 14319 89
imp 11044 14320
imp 14321 89
imp 14322 89
imp 327 14323
imp 14324 89
imp 14325 89
all 14326
imp 14327 89
imp 14328 89
all 14329
imp 14330 89
= 273 2185
imp 14332 89
all 14333
imp 14334 89
+ 2190 112
= 17 14336
imp 14337 89
all 14338
imp 14339 89
imp 14340 89
imp 14335 14341
imp 14342 89
imp 14343 89
imp 2182 14344
imp 14345 89
imp 14346 89
imp 327 14347
imp 14348 89
imp 14349 89
all 14350
imp 14351 89
imp 14352 89
all 14353
imp 14354 89
= 11134 14119
+ 2183 1
= 14357 1662
imp 14358 89
all 14359
imp 14360 89
= 6002 0
imp 14361 14362
= 2776 841
imp 14364 89
all 14365
imp 14366 89
+ 527 112
= 14368 587
= 169 552
imp 14370 89
all 14371
imp 14372 89
imp 14373 367
all 14374
all 14375
s 860
* 14377 5
s 14378
= 372 14379
imp 14380 89
all 14381
imp 14382 89
* 1 14379
+ 14384 263
= 17 14385
imp 14386 89
all 14387
imp 14388 89
imp 14389 89
imp 14383 14390
imp 14391 89
imp 14392 89
imp 14376 14393
imp 14394 89
imp 14395 89
imp 327 14396
imp 14397 89
imp 14398 89
all 14399
imp 14400 89
imp 14401 89
all 14402
imp 14403 89
= 411 12256
imp 14405 89
all 14406
imp 14407 89
+ 12261 127
= 17 14409
imp 14410 89
all 14411
imp 14412 89
imp 14413 89
imp 14408 14414
imp 14415 89
imp 14416 89
imp 12253 14417
imp 14418 89
imp 14419 89
imp 327 14420
imp 14421 89
imp 14422 89
all 14423
imp 14424 89
imp 14425 89
all 14426
imp 14427 89
+ 540 291
* 59 14429
= 14430 17
imp 14431 89
imp 476 14432
imp 14433 89
imp 14434 89
imp 14428 14435
imp 14436 89
imp 14437 89
imp 14404 14438
imp 14439 89
imp 14440 89
imp 14369 14441
imp 14442 89
imp 14443 89
all 14444
imp 14445 89
imp 14446 89
all 14447
imp 14448 89
imp 14449 89
all 14450
imp 14451 89
imp 14452 89
all 14453
imp 14454 89
imp 14367 14455
imp 14456 89
imp 14363 14457
imp 14458 89
imp 14356 14459
imp 14355 14460
imp 11354 14461
imp 14331 14462
imp 14304 14463
all 14464
+ 1662 275
= 14466 841
= 273 2252
imp 14468 89
all 14469
imp 14470 89
+ 2257 112
= 17 14472
imp 14473 89
all 14474
imp 14475 89
imp 14476 89
imp 14471 14477
imp 14478 89
imp 14479 89
imp 2249 14480
imp 14481 89
imp 14482 89
imp 327 14483
imp 14484 89
imp 14485 89
all 14486
imp 14487 89
imp 14488 89
all 14489
imp 14490 89
+ 2250 1
= 14492 841
imp 14493 89
all 14494
imp 14495 89
= 6117 0
imp 14496 14497
= 842 2073
imp 14499 89
all 14500
imp 14501 89
+ 587 112
= 14503 2831
= 169 413
imp 14505 89
all 14506
imp 14507 89
imp 14508 367
all 14509
all 14510
s 297
* 14512 5
s 14513
= 372 14514
imp 14515 89
all 14516
imp 14517 89
* 1 14514
+ 14519 263
= 17 14520
imp 14521 89
all 14522
imp 14523 89
imp 14524 89
imp 14518 14525
imp 14526 89
imp 14527 89
imp 14511 14528
imp 14529 89
imp 14530 89
imp 327 14531
imp 14532 89
imp 14533 89
all 14534
imp 14535 89
imp 14536 89
all 14537
imp 14538 89
= 411 14379
imp 14540 89
all 14541
imp 14542 89
+ 14384 127
= 17 14544
imp 14545 89
all 14546
imp 14547 89
imp 14548 89
imp 14543 14549
imp 14550 89
imp 14551 89
imp 14376 14552
imp 14553 89
imp 14554 89
imp 327 14555
imp 14556 89
imp 14557 89
all 14558
imp 14559 89
imp 14560 89
all 14561
imp 14562 89
+ 753 540
* 59 14564
= 14565 17
imp 14566 89
imp 476 14567
imp 14568 89
imp 14569 89
imp 14563 14570
imp 14571 89
imp 14572 89
imp 14539 14573
imp 14574 89
imp 14575 89
imp 14504 14576
imp 14577 89
imp 14578 89
all 14579
imp 14580 89
imp 14581 89
all 14582
imp 14583 89
imp 14584 89
all 14585
imp 14586 89
imp 14587 89
all 14588
imp 14589 89
imp 14502 14590
imp 14591 89
imp 14498 14592
imp 14593 89
imp 14027 14594
imp 14491 14595
imp 11985 14596
imp 11424 14597
imp 14467 14598
all 14599
all 14600
+ 11045 1
= 14602 2073
imp 14603 89
all 14604
imp 14605 89
= 6150 0
imp 14606 14607
= 7754 527
imp 14609 89
all 14610
imp 14611 89
+ 2831 112
= 14613 2796
= 169 3029
imp 14615 89
all 14616
imp 14617 89
imp 14618 367
all 14619
all 14620
s 552
* 14622 5
s 14623
= 372 14624
imp 14625 89
all 14626
imp 14627 89
* 1 14624
+ 14629 263
= 17 14630
imp 14631 89
all 14632
imp 14633 89
imp 14634 89
imp 14628 14635
imp 14636 89
imp 14637 89
imp 14621 14638
imp 14639 89
imp 14640 89
imp 327 14641
imp 14642 89
imp 14643 89
all 14644
imp 14645 89
imp 14646 89
all 14647
imp 14648 89
= 411 14514
imp 14650 89
all 14651
imp 14652 89
+ 14519 127
= 17 14654
imp 14655 89
all 14656
imp 14657 89
imp 14658 89
imp 14653 14659
imp 14660 89
imp 14661 89
imp 14511 14662
imp 14663 89
imp 14664 89
imp 327 14665
imp 14666 89
imp 14667 89
all 14668
imp 14669 89
imp 14670 89
all 14671
imp 14672 89
+ 526 753
* 59 14674
= 14675 17
imp 14676 89
imp 476 14677
imp 14678 89
imp 14679 89
imp 14673 14680
imp 14681 89
imp 14682 89
imp 14649 14683
imp 14684 89
imp 14685 89
imp 14614 14686
imp 14687 89
imp 14688 89
all 14689
imp 14690 89
imp 14691 89
all 14692
imp 14693 89
imp 14694 89
all 14695
imp 14696 89
imp 14697 89
all 14698
imp 14699 89
imp 14612 14700
imp 14701 89
imp 14608 14702
imp 14703 89
imp 14058 14704
imp 476 14705
imp 12109 14706
imp 11559 14707
imp 12143 14708
all 14709
all 14710
all 14711
+ 11397 1
= 14713 527
imp 14714 89
all 14715
imp 14716 89
imp 14717 1719
= 528 587
imp 14719 89
all 14720
imp 14721 89
+ 2796 112
= 14723 860
= 169 2993
imp 14725 89
all 14726
imp 14727 89
imp 14728 367
all 14729
all 14730
s 413
* 14732 5
s 14733
= 372 14734
imp 14735 89
all 14736
imp 14737 89
* 1 14734
+ 14739 263
= 17 14740
imp 14741 89
all 14742
imp 14743 89
imp 14744 89
imp 14738 14745
imp 14746 89
imp 14747 89
imp 14731 14748
imp 14749 89
imp 14750 89
imp 327 14751
imp 14752 89
imp 14753 89
all 14754
imp 14755 89
imp 14756 89
all 14757
imp 14758 89
= 411 14624
imp 14760 89
all 14761
imp 14762 89
+ 14629 127
= 17 14764
imp 14765 89
all 14766
imp 14767 89
imp 14768 89
imp 14763 14769
imp 14770 89
imp 14771 89
imp 14621 14772
imp 14773 89
imp 14774 89
imp 327 14775
imp 14776 89
imp 14777 89
all 14778
imp 14779 89
imp 14780 89
all 14781
imp 14782 89
imp 14783 1791
imp 14784 89
imp 14785 89
imp 14759 14786
imp 14787 89
imp 14788 89
imp 14724 14789
imp 14790 89
imp 14791 89
all 14792
imp 14793 89
imp 14794 89
all 14795
imp 14796 89
imp 14797 89
all 14798
imp 14799 89
imp 14800 89
all 14801
imp 14802 89
imp 14722 14803
imp 14804 89
imp 14718 14805
imp 14806 89
imp 478 14807
imp 476 14808
imp 14266 14809
imp 12281 14810
imp 14242 14811
all 14812
all 14813
all 14814
all 14815
= 1653 587
+ 11532 1
= 14818 448
imp 14819 89
all 14820
imp 14821 89
imp 14822 1719
= 1721 2831
imp 14824 89
all 14825
imp 14826 89
= 1726 297
= 169 4437
imp 14829 89
all 14830
imp 14831 89
imp 14832 367
all 14833
all 14834
s 3029
* 14836 5
s 14837
= 372 14838
imp 14839 89
all 14840
imp 14841 89
* 1 14838
+ 14843 263
= 17 14844
imp 14845 89
all 14846
imp 14847 89
imp 14848 89
imp 14842 14849
imp 14850 89
imp 14851 89
imp 14835 14852
imp 14853 89
imp 14854 89
imp 327 14855
imp 14856 89
imp 14857 89
all 14858
imp 14859 89
imp 14860 89
all 14861
imp 14862 89
imp 14863 1794
imp 14864 89
imp 14865 89
imp 14828 14866
imp 14867 89
imp 14868 89
all 14869
imp 14870 89
imp 14871 89
all 14872
imp 14873 89
imp 14874 89
all 14875
imp 14876 89
imp 14877 89
all 14878
imp 14879 89
imp 14827 14880
imp 14881 89
imp 14823 14882
imp 14883 89
imp 478 14884
imp 476 14885
imp 1713 14886
imp 14404 14887
imp 14817 14888
all 14889
all 14890
all 14891
all 14892
all 14893
spec 1826 1017 4214
spec 14894 449 14895
spec 14816 977 14896
spec 14712 371 14897
spec 14601 14090 14898
spec 14465 450 14899
spec 14302 14087 14900
= 14175 1
+ 449 263
s 14903
+ 1017 448
s 14905
= 14906 193
refl 14904
law 14908
subst 14907 14903 529 4214 14909
+ 263 448
+ 51 14911
+ 51 14912
= 1 14906
= 14906 1
+ 14912 51
+ 448 529
+ 51 14917
+ 14918 51
= 14919 1
+ 14911 51
+ 51 14921
+ 14917 51
+ 51 14923
= 14924 231
= 14923 1
+ 51 448
+ 263 14927
+ 448 231
+ 51 1721
= 14929 14930
+ 529 8
+ 5 535
= 14932 14933
all 14934
spec 34 263 4214
spec 14935 51 14936
spec 14931 448 14937
+ 448 51
+ 263 14939
+ 529 51
+ 448 14941
= 14942 1721
+ 1 529
= 535 14944
spec 15 448 4214
spec 14945 51 14946
refl 14940
law 14948
subst 14943 14939 14927 14947 14949
+ 14917 1
+ 448 535
= 14951 14952
+ 529 5
+ 14954 1
= 14955 14932
all 14956
spec 23 263 4214
spec 14957 448 14958
spec 14953 51 14959
subst 14926 14940 14928 14950 14960
subst 14926 14928 14912 14938 14961
refl 14922
law 14963
subst 14925 14921 14912 14962 14964
+ 14918 1
+ 51 14951
= 14966 14967
+ 51 5
+ 14969 1
+ 51 8
= 14970 14971
all 14972
spec 23 51 4214
spec 14973 14911 14974
spec 14968 51 14975
subst 14920 14922 14913 14965 14976
s 14912
= 1 14919
+ 14912 0
s 14980
+ 14918 0
s 14982
= 14983 193
add0 14912
law 14985
refl 14981
law 14987
subst 14984 14980 14912 14986 14988
addS 14912 0
law 14990
subst 14920 14981 14978 14989 14991
refl 14916
law 14993
subst 14979 14916 14978 14992 14994
= 14905 1
+ 14927 263
+ 51 529
+ 14998 448
= 14999 1
+ 51 6002
+ 51 6117
= 15002 231
spec 14945 263 14946
refl 15001
law 15005
subst 15003 6002 14911 15004 15006
+ 14998 1
+ 51 535
= 15008 15009
spec 14973 448 14974
spec 15010 263 15011
subst 15000 15001 14912 15007 15012
+ 1 448
= 14905 15014
= 1017 1
= 1 14941
= 14941 1
+ 448 0
s 15019
+ 529 0
s 15021
= 15022 193
add0 448
law 15024
refl 15020
law 15026
subst 15023 15019 448 15025 15027
addS 448 0
law 15029
subst 15018 15020 449 15028 15030
refl 14939
law 15032
subst 15017 14939 449 15031 15033
subst 15016 14939 14927 14947 15034
refl 14903
law 15036
subst 15015 449 14927 15035 15037
subst 14996 14997 14912 15013 15038
subst 14907 14903 14912 15039 14909
subst 14915 14978 14916 14995 15040
subst 14915 14916 14913 14977 15041
subst 14914 14904 14913 15042 14909
+ 51 263
+ 14927 15044
+ 14998 14927
= 15046 1
+ 448 15044
+ 51 15048
+ 529 14927
+ 51 15050
= 15051 231
= 15050 1
+ 529 231
= 15054 15009
+ 274 8
+ 5 2782
= 15056 15057
all 15058
spec 34 448 4214
spec 15059 51 15060
spec 15055 263 15061
subst 15053 15001 14912 15007 15062
refl 15049
law 15064
subst 15052 15048 14912 15063 15065
spec 15010 15044 15011
subst 15047 15049 14913 15066 15067
+ 14927 371
+ 14998 449
= 15070 15008
= 449 1
+ 263 51
= 1721 15014
spec 15 263 4214
spec 15074 51 15075
= 1 14939
= 14939 1
+ 263 0
s 15079
= 15020 193
add0 263
law 15082
refl 15080
law 15084
subst 15081 15079 263 15083 15085
addS 263 0
law 15087
subst 15078 15080 371 15086 15088
refl 15073
law 15090
subst 15077 15073 371 15089 15091
subst 15072 15073 15044 15076 15092
refl 15069
law 15094
subst 15071 371 15044 15093 15095
+ 1 449
= 14175 15097
refl 14173
law 15099
subst 15098 449 14927 15035 15100
subst 14902 15069 15045 15096 15101
subst 14902 15045 14913 15068 15102
subst 14902 14913 14904 15043 15103
subst 14902 14904 1017 14910 15104
mp 14174 14901 15105
imp 3571 89
imp 2072 15107
imp 15108 89
imp 15109 89
imp 327 15110
imp 15111 89
imp 15112 89
all 15113
imp 15114 89
imp 15115 89
all 15116
imp 15117 89
* 2073 112
s 15119
+ 15120 1
= 15121 2252
imp 15122 89
all 15123
imp 15124 89
+ 2257 15119
= 17 15126
imp 15127 89
all 15128
imp 15129 89
imp 15130 89
imp 15125 15131
imp 15132 89
imp 15133 89
imp 2249 15134
imp 15135 89
imp 15136 89
imp 327 15137
imp 15138 89
imp 15139 89
all 15140
imp 15141 89
imp 15142 89
all 15143
imp 15144 89
imp 15118 15145
spec 1647 529 4214
spec 15146 17 15147
mp 2388 15148 4214
mp 14172 15106 15149
* 841 112
s 15151
+ 15152 1
= 15153 2185
imp 15154 89
all 15155
imp 15156 89
+ 2190 15151
= 17 15158
imp 15159 89
all 15160
imp 15161 89
imp 15162 89
imp 15157 15163
imp 15164 89
imp 15165 89
imp 2182 15166
imp 15167 89
imp 15168 89
imp 327 15169
imp 15170 89
imp 15171 89
all 15172
imp 15173 89
imp 15174 89
all 15175
imp 15176 89
imp 13088 15177
spec 1647 448 4214
spec 15178 5 15179
mp 2412 15180 4214
mp 14145 15150 15181
+ 6903 1
= 15183 2515
imp 15184 89
all 15185
imp 15186 89
+ 2520 6902
= 17 15188
imp 15189 89
all 15190
imp 15191 89
imp 15192 89
imp 15187 15193
imp 15194 89
imp 15195 89
imp 2512 15196
imp 15197 89
imp 15198 89
imp 327 15199
imp 15200 89
imp 15201 89
all 15202
imp 15203 89
imp 15204 89
all 15205
imp 15206 89
imp 13420 15207
spec 1647 263 4214
spec 15208 1 15209
mp 13050 15210 4214
mp 14118 15182 15211
* 14090 450
* 15213 2278
= 15214 1
* 5 14087
* 15216 127
* 449 15217
* 450 1
* 15219 112
* 371 15220
+ 15218 15221
* 17 450
* 15223 263
* 1017 15224
* 14090 5
* 15226 127
* 449 15227
+ 15225 15228
= 15229 1
* 449 17
* 371 17
+ 15231 15232
* 1017 112
* 449 112
+ 15234 15235
* 193 112
= 15236 15237
= 1 274
= 1 14905
subst 15240 14903 529 4214 15037
refl 529
law 15242
subst 15239 529 14903 15241 15243
= 15236 1
+ 13146 13170
+ 17 15246
+ 17 15247
* 14904 17
* 14906 112
= 1 15250
= 15250 1
* 14913 17
+ 51 14918
* 15254 112
= 15255 1
* 14912 17
+ 6315 15257
* 14918 112
+ 6277 15259
= 15260 1
+ 17 15257
+ 112 15259
= 15263 113
= 15259 1
* 14911 17
+ 6315 15266
* 14917 112
+ 6277 15268
= 15269 1
+ 17 15266
+ 112 15268
= 15272 113
= 15268 1
+ 13156 13183
+ 13158 13783
= 15276 1
+ 13146 13183
* 112 448
+ 15279 13783
+ 15279 1
= 15280 15281
refl 15278
law 15283
subst 15282 13183 13170 13788 15284
+ 1 13783
= 15276 15286
refl 15275
law 15288
subst 15287 13156 13146 13164 15289
subst 15277 15278 15246 15285 15290
* 14917 1
+ 13134 13133
= 15292 15293
* 14954 1
+ 13133 59
= 15295 15296
all 15297
spec 80 263 4214
spec 15298 448 15299
spec 15294 17 15300
subst 15274 15275 15246 15291 15301
refl 15271
law 15303
subst 15273 15266 15246 15302 15304
+ 1 15268
= 15269 15306
spec 56 17 4214
refl 15267
law 15309
subst 15307 6315 17 15308 15310
subst 15270 15271 15247 15305 15311
* 14918 1
+ 55 15292
= 15313 15314
* 14969 1
+ 55 59
= 15316 15317
all 15318
spec 80 51 4214
spec 15319 14911 15320
spec 15315 17 15321
subst 15265 15267 15247 15312 15322
refl 15262
law 15324
subst 15264 15257 15247 15323 15325
+ 1 15259
= 15260 15327
refl 15258
law 15329
subst 15328 6315 17 15308 15330
subst 15261 15262 15248 15326 15331
* 15254 1
+ 55 15313
= 15333 15334
spec 15319 14912 15320
spec 15335 17 15336
subst 15256 15258 15248 15332 15337
= 15250 13185
refl 15249
law 15340
subst 15339 14904 14913 15042 15341
subst 15252 15253 15248 15338 15342
subst 15251 15249 15248 15343 15341
+ 17 13170
+ 17 13146
+ 15345 15346
* 112 529
+ 112 15348
+ 112 15279
+ 15349 15350
= 15351 1
+ 13170 15346
+ 17 15353
+ 15348 15350
+ 112 15355
= 15356 113
= 15355 1
+ 13170 13146
+ 17 15359
+ 15348 15279
+ 112 15361
= 15362 113
+ 15348 1
+ 1 15348
= 15364 15365
spec 15 13170 4214
spec 15366 13146 15367
refl 15360
law 15369
subst 15363 15359 15246 15368 15370
+ 15348 113
+ 112 15364
= 15372 15373
* 127 274
+ 15375 8
+ 15375 1
+ 5 15377
= 15376 15378
all 15379
spec 34 13170 4214
spec 15380 17 15381
spec 15374 13146 15382
subst 15358 15360 15247 15371 15383
refl 15354
law 15385
subst 15357 15353 15247 15384 15386
+ 15349 1
= 15388 15373
+ 127 5
+ 15390 1
+ 127 8
= 15391 15392
all 15393
spec 23 17 4214
spec 15394 13170 15395
spec 15389 15346 15396
subst 15352 15354 15248 15387 15397
+ 15345 15232
+ 15349 15235
= 15400 15388
= 15235 1
* 15044 17
* 14927 112
= 15404 1
+ 6315 13156
+ 6277 13158
= 15407 1
+ 17 13156
+ 112 13158
= 15410 113
refl 15409
law 15412
subst 15411 13156 13146 13164 15413
+ 1 13158
= 15407 15415
refl 15406
law 15417
subst 15416 6315 17 15308 15418
subst 15408 15409 15346 15414 15419
* 14927 1
+ 55 13134
= 15421 15422
spec 15319 263 15320
spec 15423 17 15424
subst 15405 15406 15346 15420 15425
= 15235 13185
refl 15232
law 15428
subst 15427 371 15044 15093 15429
subst 15402 15403 15346 15426 15430
refl 15399
law 15432
subst 15401 15232 15346 15431 15433
+ 1 15235
= 15236 15435
= 15234 1
* 14927 17
* 14998 112
= 15439 1
+ 6315 13183
+ 6277 13783
= 15442 1
+ 17 13183
+ 112 13783
= 15445 113
refl 15444
law 15447
subst 15446 13183 13170 13788 15448
= 15442 15286
refl 15441
law 15451
subst 15450 6315 17 15308 15452
subst 15443 15444 15345 15449 15453
* 14998 1
+ 55 13133
= 15455 15456
spec 15319 448 15320
spec 15457 17 15458
subst 15440 15441 15345 15454 15459
= 15234 13185
refl 15231
law 15462
subst 15461 449 14927 15035 15463
subst 15437 15438 15345 15460 15464
refl 15233
law 15466
subst 15436 15231 15345 15465 15467
subst 15245 15399 15347 15434 15468
subst 15245 15347 15248 15398 15469
subst 15245 15248 15249 15344 15470
subst 15238 14903 529 15244 15471
* 1017 1
+ 15473 15228
= 15474 15236
= 1 15224
+ 448 371
= 15477 529
imp 3295 1719
imp 3325 12944
imp 15480 89
imp 15481 89
imp 3301 15482
imp 15483 89
imp 15484 89
all 15485
imp 15486 89
imp 15487 89
all 15488
imp 15489 89
imp 15490 89
all 15491
imp 15492 89
imp 15493 89
all 15494
imp 15495 89
imp 3300 15496
imp 15497 89
imp 15479 15498
imp 15499 89
+ 529 449
= 15501 274
* 70 263
= 15503 112
imp 14227 15504
imp 2388 15505
imp 13252 15506
imp 15502 15507
imp 13285 15508
+ 274 1017
= 15510 291
= 11191 127
imp 14355 15512
imp 2691 15513
imp 13343 15514
imp 15511 15515
imp 13317 15516
all 15517
+ 291 275
= 15519 540
imp 14491 11827
imp 1785 15521
imp 1751 15522
imp 15520 15523
imp 13382 15524
all 15525
all 15526
imp 476 1787
imp 614 15528
imp 3325 15529
imp 3301 15530
imp 13459 15531
all 15532
all 15533
all 15534
imp 7681 1719
imp 7713 1791
imp 15537 89
imp 15538 89
imp 3131 15539
imp 15540 89
imp 15541 89
imp 7689 15542
imp 15543 89
imp 15544 89
all 15545
imp 15546 89
imp 15547 89
all 15548
imp 15549 89
imp 15550 89
all 15551
imp 15552 89
imp 15553 89
all 15554
imp 15555 89
imp 7687 15556
imp 15557 89
imp 15536 15558
imp 15559 89
imp 2858 2040
imp 2823 15561
imp 2788 15562
imp 15560 15563
all 15564
all 15565
all 15566
all 15567
= 3432 448
imp 15569 89
all 15570
imp 15571 89
imp 15572 1719
= 1721 764
imp 15574 89
all 15575
imp 15576 89
= 1726 296
imp 3466 1794
imp 15579 89
imp 15580 89
imp 15578 15581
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
imp 15592 89
all 15593
imp 15594 89
imp 15577 15595
imp 15596 89
imp 15573 15597
imp 15598 89
= 1653 299
imp 887 2041
imp 15600 15601
imp 15599 15602
all 15603
all 15604
all 15605
all 15606
all 15607
spec 2050 529 4214
spec 15608 448 15609
spec 15568 127 15610
spec 15535 371 15611
spec 15527 17 15612
spec 15518 5 15613
spec 15509 14087 15614
mp 15500 15615 4214
= 15501 1
subst 15240 14903 14912 15039 15037
= 15501 535
refl 15477
law 15620
subst 15619 371 15044 15093 15621
subst 15617 15048 14912 15063 15622
subst 15617 14912 14903 15618 15623
subst 15617 14903 529 4214 15624
mp 15478 15616 15625
mp 2388 15626 4214
mp 2412 15627 4214
mp 14118 15628 15211
refl 15217
law 15630
subst 15476 15217 17 15629 15631
* 449 1
+ 15234 15633
= 15634 15236
= 1 15227
= 14903 529
imp 12078 10457
imp 12109 11831
imp 15639 89
imp 15640 89
imp 3325 15641
imp 15642 89
imp 15643 89
imp 12085 15644
imp 15645 89
imp 15646 89
all 15647
imp 15648 89
imp 15649 89
all 15650
imp 15651 89
imp 15652 89
all 15653
imp 15654 89
imp 15655 89
all 15656
imp 15657 89
imp 12083 15658
imp 15659 89
imp 15638 15660
imp 15661 89
= 2776 275
imp 15663 89
all 15664
imp 15665 89
imp 15666 1719
= 3291 291
imp 15668 89
all 15669
imp 15670 89
= 14241 526
imp 14266 1791
imp 15673 89
imp 15674 89
imp 2823 15675
imp 15676 89
imp 15677 89
imp 15672 15678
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
imp 15689 89
all 15690
imp 15691 89
imp 15671 15692
imp 15693 89
imp 15667 15694
imp 15695 89
= 14905 274
* 14228 127
= 15698 112
imp 13420 15699
imp 14172 15700
imp 13252 15701
imp 15697 15702
imp 15696 15703
= 842 1662
imp 15705 89
all 15706
imp 15707 89
imp 15708 13254
= 2776 540
imp 15710 89
all 15711
imp 15712 89
= 14368 299
imp 14428 13261
imp 15715 89
imp 15716 89
imp 887 15717
imp 15718 89
imp 15719 89
imp 15714 15720
imp 15721 89
imp 15722 89
all 15723
imp 15724 89
imp 15725 89
all 15726
imp 15727 89
imp 15728 89
all 15729
imp 15730 89
imp 15731 89
all 15732
imp 15733 89
imp 15713 15734
imp 15735 89
imp 15709 15736
imp 15737 89
+ 275 529
= 15739 291
= 2135 127
imp 13088 15741
imp 11354 15742
imp 13343 15743
imp 15740 15744
imp 15738 15745
all 15746
= 7754 841
imp 15748 89
all 15749
imp 15750 89
imp 15751 13286
= 842 753
imp 15753 89
all 15754
imp 15755 89
= 14503 764
imp 14563 13293
imp 15758 89
imp 15759 89
imp 7788 15760
imp 15761 89
imp 15762 89
imp 15757 15763
imp 15764 89
imp 15765 89
all 15766
imp 15767 89
imp 15768 89
all 15769
imp 15770 89
imp 15771 89
all 15772
imp 15773 89
imp 15774 89
all 15775
imp 15776 89
imp 15756 15777
imp 15778 89
imp 15752 15779
imp 15780 89
+ 1662 274
= 15782 540
imp 15118 11192
imp 11985 15784
imp 1751 15785
imp 15783 15786
imp 15781 15787
all 15788
all 15789
= 528 2073
imp 15791 89
all 15792
imp 15793 89
imp 15794 13351
= 7754 526
imp 15796 89
all 15797
imp 15798 89
= 14613 542
imp 14673 13358
imp 15801 89
imp 15802 89
imp 579 15803
imp 15804 89
imp 15805 89
imp 15800 15806
imp 15807 89
imp 15808 89
all 15809
imp 15810 89
imp 15811 89
all 15812
imp 15813 89
imp 15814 89
all 15815
imp 15816 89
imp 15817 89
all 15818
imp 15819 89
imp 15799 15820
imp 15821 89
imp 15795 15822
imp 15823 89
imp 476 11827
imp 12109 15825
imp 3325 15826
imp 12085 15827
imp 15824 15828
all 15829
all 15830
all 15831
= 3097 527
imp 15833 89
all 15834
imp 15835 89
imp 15836 1719
= 528 299
imp 15838 89
all 15839
imp 15840 89
= 14723 310
imp 3131 14786
imp 15843 89
imp 15844 89
imp 15842 15845
imp 15846 89
imp 15847 89
all 15848
imp 15849 89
imp 15850 89
all 15851
imp 15852 89
imp 15853 89
all 15854
imp 15855 89
imp 15856 89
all 15857
imp 15858 89
imp 15841 15859
imp 15860 89
imp 15837 15861
imp 15862 89
imp 14266 2040
imp 2823 15864
imp 15672 15865
imp 15863 15866
all 15867
all 15868
all 15869
all 15870
spec 15608 449 15609
spec 15871 112 15872
spec 15832 263 15873
spec 15790 17 15874
spec 15747 450 15875
spec 15704 1 15876
mp 15662 15877 4214
mp 15637 15878 4214
mp 2388 15879 4214
mp 14145 15880 15181
mp 13050 15881 4214
refl 15220
law 15883
subst 15636 15220 17 15882 15884
subst 15635 17 15220 15885 15467
subst 15475 17 15217 15632 15886
subst 15230 15233 14090 15472 15887
* 5 112
* 1 15889
* 112 263
* 5 15891
* 1 15892
* 263 448
* 112 15894
* 5 15895
* 1 15896
* 5 15279
* 1 15898
* 5 127
* 1 15900
* 127 263
* 5 15902
* 1 15903
* 127 15894
* 5 15905
* 1 15906
* 127 448
* 5 15908
* 1 15909
+ 15907 15910
+ 15904 15911
+ 15901 15912
+ 15899 15913
+ 15897 15914
+ 15893 15915
+ 15890 15916
= 1 15229
+ 15897 15899
+ 15893 15919
+ 15890 15920
+ 15913 15921
* 17 15894
* 5 15923
* 448 529
* 263 15925
* 17 15926
* 5 15927
* 263 529
* 17 15929
* 5 15930
+ 15928 15931
+ 15924 15932
+ 13147 15933
* 17 127
* 5 15935
* 17 15908
* 5 15937
* 127 15925
* 17 15939
* 5 15940
* 127 529
* 17 15942
* 5 15943
+ 15941 15944
+ 15938 15945
+ 15936 15946
+ 15934 15947
= 15948 1
+ 15899 15912
+ 15897 15950
+ 15893 15951
+ 15890 15952
+ 15901 15953
+ 15944 15933
+ 15941 15955
+ 15938 15956
+ 15936 15957
+ 13147 15958
= 15959 1
+ 15901 15952
+ 15890 15961
+ 13147 15957
+ 15936 15963
+ 15936 1
= 15964 15965
= 15963 1
+ 15901 15951
+ 15893 15968
+ 13147 15956
+ 15938 15970
+ 15938 1
= 15971 15972
= 15970 1
+ 15901 15950
+ 15897 15975
+ 13147 15955
+ 15941 15977
+ 15941 1
= 15978 15979
+ 15944 1
+ 13147 15981
+ 13147 1
+ 15944 15983
= 15982 15984
* 17 15279
+ 15986 8
+ 15986 1
+ 5 15988
= 15987 15989
all 15990
spec 34 15901 4214
spec 15991 15899 15992
spec 15985 15912 15993
refl 15976
law 15995
subst 15980 15975 15914 15994 15996
+ 13147 15979
+ 15941 15983
= 15998 15999
spec 15991 15897 15992
spec 16000 15950 16001
subst 15974 15976 15915 15997 16002
refl 15969
law 16004
subst 15973 15968 15915 16003 16005
+ 13147 15972
+ 15938 15983
= 16007 16008
spec 15991 15893 15992
spec 16009 15951 16010
subst 15967 15969 15916 16006 16011
refl 15962
law 16013
subst 15966 15961 15916 16012 16014
+ 13147 15965
+ 15936 15983
= 16016 16017
spec 15991 15890 15992
spec 16018 15952 16019
subst 15960 15962 15917 16015 16020
+ 15912 15921
+ 15901 16022
+ 15933 15947
+ 13147 16024
= 16025 15983
= 16024 1
+ 15899 15911
+ 15897 16028
+ 15893 16029
+ 15890 16030
+ 15904 16031
+ 15944 15932
+ 15941 16033
+ 15938 16034
+ 15936 16035
+ 15924 16036
= 16037 1
+ 15904 16030
+ 15890 16039
+ 15924 16035
+ 15936 16041
= 16042 15965
= 16041 1
+ 15904 16029
+ 15893 16045
+ 15924 16034
+ 15938 16047
= 16048 15972
= 16047 1
+ 15904 16028
+ 15897 16051
+ 15924 16033
+ 15941 16053
= 16054 15979
+ 15924 15981
+ 15924 1
+ 15944 16057
= 16056 16058
* 112 15925
* 17 16060
+ 16061 8
+ 16061 1
+ 5 16063
= 16062 16064
all 16065
spec 34 15904 4214
spec 16066 15899 16067
spec 16059 15911 16068
refl 16052
law 16070
subst 16055 16051 15950 16069 16071
+ 15924 15979
+ 15941 16057
= 16073 16074
spec 16066 15897 16067
spec 16075 16028 16076
subst 16050 16052 15951 16072 16077
refl 16046
law 16079
subst 16049 16045 15951 16078 16080
+ 15924 15972
+ 15938 16057
= 16082 16083
spec 16066 15893 16067
spec 16084 16029 16085
subst 16044 16046 15952 16081 16086
refl 16040
law 16088
subst 16043 16039 15952 16087 16089
+ 15924 15965
+ 15936 16057
= 16091 16092
spec 16066 15890 16067
spec 16093 16030 16094
subst 16038 16040 15953 16090 16095
+ 15911 15921
+ 15904 16097
+ 15932 15947
+ 15924 16099
= 16100 16057
= 16099 1
+ 15899 15910
+ 15897 16103
+ 15893 16104
+ 15890 16105
+ 15907 16106
+ 15944 15931
+ 15941 16108
+ 15938 16109
+ 15936 16110
+ 15928 16111
= 16112 1
+ 15907 16105
+ 15890 16114
+ 15928 16110
+ 15936 16116
= 16117 15965
= 16116 1
+ 15907 16104
+ 15893 16120
+ 15928 16109
+ 15938 16122
= 16123 15972
= 16122 1
+ 15907 16103
+ 15897 16126
+ 15928 16108
+ 15941 16128
= 16129 15979
+ 15928 15981
+ 15928 1
+ 15944 16132
= 16131 16133
* 529 274
* 448 16135
* 112 16136
* 17 16137
+ 16138 8
+ 16138 1
+ 5 16140
= 16139 16141
all 16142
spec 34 15907 4214
spec 16143 15899 16144
spec 16134 15910 16145
refl 16127
law 16147
subst 16130 16126 16028 16146 16148
+ 15928 15979
+ 15941 16132
= 16150 16151
spec 16143 15897 16144
spec 16152 16103 16153
subst 16125 16127 16029 16149 16154
refl 16121
law 16156
subst 16124 16120 16029 16155 16157
+ 15928 15972
+ 15938 16132
= 16159 16160
spec 16143 15893 16144
spec 16161 16104 16162
subst 16119 16121 16030 16158 16163
refl 16115
law 16165
subst 16118 16114 16030 16164 16166
+ 15928 15965
+ 15936 16132
= 16168 16169
spec 16143 15890 16144
spec 16170 16105 16171
subst 16113 16115 16031 16167 16172
+ 15910 15921
+ 15907 16174
+ 15931 15947
+ 15928 16176
= 16177 16132
= 16176 1
+ 15910 15920
+ 15890 16180
+ 15931 15946
+ 15936 16182
= 16183 15965
= 16182 1
+ 15910 15919
+ 15893 16186
+ 15931 15945
+ 15938 16188
= 16189 15972
= 16188 1
+ 15910 15899
+ 15897 16192
+ 15931 15944
+ 15941 16194
= 16195 15979
+ 15931 1
+ 1 15931
= 16197 16198
spec 15 15910 4214
spec 16199 15899 16200
refl 16193
law 16202
subst 16196 16192 16103 16201 16203
+ 15931 15979
+ 15941 16197
= 16205 16206
* 448 274
* 112 16208
* 17 16209
+ 16210 8
+ 16210 1
+ 5 16212
= 16211 16213
all 16214
spec 34 15910 4214
spec 16215 15897 16216
spec 16207 15899 16217
subst 16191 16193 16104 16204 16218
refl 16187
law 16220
subst 16190 16186 16104 16219 16221
+ 15931 15972
+ 15938 16197
= 16223 16224
spec 16215 15893 16216
spec 16225 15919 16226
subst 16185 16187 16105 16222 16227
refl 16181
law 16229
subst 16184 16180 16105 16228 16230
+ 15931 15965
+ 15936 16197
= 16232 16233
spec 16215 15890 16216
spec 16234 15920 16235
subst 16179 16181 16106 16231 16236
refl 16175
law 16238
subst 16178 16174 16106 16237 16239
+ 15932 1
+ 15928 16197
= 16241 16242
+ 16138 5
+ 16244 1
= 16245 16139
all 16246
spec 23 15907 4214
spec 16247 15910 16248
spec 16243 15921 16249
subst 16102 16175 16107 16240 16250
subst 16102 16107 16031 16173 16251
refl 16098
law 16253
subst 16101 16097 16031 16252 16254
+ 15933 1
+ 15924 16241
= 16256 16257
+ 16061 5
+ 16259 1
= 16260 16062
all 16261
spec 23 15904 4214
spec 16262 15911 16263
spec 16258 15921 16264
subst 16027 16098 16032 16255 16265
subst 16027 16032 15953 16096 16266
refl 16023
law 16268
subst 16026 16022 15953 16267 16269
+ 15934 1
+ 13147 16256
= 16271 16272
+ 15986 5
+ 16274 1
= 16275 15987
all 16276
spec 23 15901 4214
spec 16277 15912 16278
spec 16273 15921 16279
subst 15949 16023 15954 16270 16280
subst 15949 15954 15917 16021 16281
+ 15913 15221
+ 15934 15228
= 16284 16271
= 15228 1
+ 15890 15899
* 15044 16287
+ 15936 15944
* 14927 16289
= 16290 1
+ 15893 15897
+ 16287 16292
+ 15938 15941
+ 16289 16294
= 16295 1
+ 15899 16292
+ 15890 16297
+ 15944 16294
+ 15936 16299
= 16300 15965
= 16299 1
+ 15899 15897
+ 15893 16303
+ 15944 15941
+ 15938 16305
= 16306 15972
+ 1 15944
= 15981 16308
spec 15 15899 4214
spec 16309 15897 16310
refl 16304
law 16312
subst 16307 16303 15919 16311 16313
+ 15944 15972
+ 15938 15981
= 16315 16316
* 263 274
* 112 16318
* 17 16319
+ 16320 8
+ 16320 1
+ 5 16322
= 16321 16323
all 16324
spec 34 15899 4214
spec 16325 15893 16326
spec 16317 15897 16327
subst 16302 16304 15920 16314 16328
refl 16298
law 16330
subst 16301 16297 15920 16329 16331
+ 16289 1
+ 15936 15981
= 16333 16334
* 17 15891
+ 16336 5
+ 16337 1
+ 16336 8
= 16338 16339
all 16340
spec 23 15890 4214
spec 16341 15899 16342
spec 16335 16292 16343
subst 16296 16298 15921 16332 16344
* 51 16287
* 263 16287
+ 16346 16347
* 51 16289
* 448 16289
+ 16349 16350
= 16351 1
+ 16287 16347
+ 16289 16350
= 16354 16333
= 16350 1
* 263 15890
* 263 15899
+ 16357 16358
* 448 15936
* 448 15944
+ 16360 16361
= 16362 1
+ 15893 16358
+ 15938 16361
= 16365 15972
= 16361 1
* 263 15898
* 1 16368
* 448 15943
* 5 16370
= 16371 59
= 16370 1
* 263 15279
* 5 16374
* 448 15942
* 17 16376
= 16377 70
= 16376 1
* 15891 448
* 15908 1
* 127 13134
= 16381 16382
* 13181 1
* 263 59
= 16384 16385
all 16386
spec 86 112 4214
spec 16387 263 16388
spec 16383 448 16389
* 263 112
* 16391 448
* 448 127
* 16393 529
= 16394 13772
spec 13162 112 13163
refl 16392
law 16397
subst 16395 16391 15891 16396 16398
= 1 16394
* 16393 1
* 127 1
* 448 16402
= 16401 16403
spec 13199 112 13200
spec 16404 448 16405
subst 16400 16392 16374 16406 16398
subst 16379 16392 16380 16399 16407
subst 16379 16380 15895 16390 16408
refl 16375
law 16410
subst 16378 16374 15895 16409 16411
* 13168 15279
spec 13173 15279 13179
* 13181 15279
* 13183 15942
* 1 15942
= 16416 16417
refl 16415
law 16419
subst 16418 13181 13168 13187 16420
= 1 16416
spec 13194 15279 13201
subst 16422 16415 16368 16423 16420
subst 16373 16415 16413 16421 16424
subst 16373 16413 16375 16414 16425
subst 16373 16375 15896 16412 16426
refl 16369
law 16428
subst 16372 16368 15896 16427 16429
* 1 263
* 16431 15898
* 13792 1
* 5 13134
= 16433 16434
spec 86 1 4214
spec 85 263 16436
spec 16435 15898 16437
* 263 1
* 16439 15898
* 13800 15943
* 1 15943
= 16441 16442
spec 13162 1 13163
refl 16440
law 16445
subst 16443 16439 16431 16444 16446
= 1 16441
* 13800 1
* 448 59
= 16449 16450
spec 13199 1 13200
spec 16451 15898 16452
subst 16448 16440 16358 16453 16446
subst 16367 16440 16432 16447 16454
subst 16367 16432 16369 16438 16455
subst 16367 16369 15897 16430 16456
refl 16364
law 16458
subst 16366 16358 15897 16457 16459
+ 1 16361
= 16362 16461
= 16360 1
* 263 15889
* 1 16464
* 448 15935
* 5 16466
= 16467 59
= 16466 1
* 5 16391
* 17 16393
= 16471 70
refl 16470
law 16473
subst 16472 16391 15891 16396 16474
* 13168 112
spec 13173 112 13179
* 13181 112
* 13183 127
* 1 127
= 16479 16480
refl 16478
law 16482
subst 16481 13181 13168 13187 16483
= 1 16479
spec 13194 112 13201
subst 16485 16478 16464 16486 16483
subst 16469 16478 16476 16484 16487
subst 16469 16476 16470 16477 16488
subst 16469 16470 15892 16475 16489
refl 16465
law 16491
subst 16468 16464 15892 16490 16492
* 16431 15889
spec 16435 15889 16437
* 16439 15889
* 13800 15935
* 1 15935
= 16497 16498
refl 16496
law 16500
subst 16499 16439 16431 16444 16501
= 1 16497
spec 16451 15889 16452
subst 16503 16496 16357 16504 16501
subst 16463 16496 16494 16502 16505
subst 16463 16494 16465 16495 16506
subst 16463 16465 15893 16493 16507
refl 16359
law 16509
subst 16462 16357 15893 16508 16510
subst 16363 16364 16292 16460 16511
* 448 15965
+ 16360 13134
= 16513 16514
* 529 8
+ 13195 13133
= 16516 16517
all 16518
spec 74 263 4214
spec 16519 15890 16520
spec 16515 15899 16521
subst 16356 16359 16292 16512 16522
refl 16353
law 16524
subst 16355 16347 16292 16523 16525
+ 1 16350
= 16351 16527
= 16349 1
* 51 15890
* 51 15899
+ 16530 16531
* 51 15936
* 51 15944
+ 16533 16534
= 16535 1
+ 15890 16531
+ 15936 16534
= 16538 15965
spec 56 15899 4214
refl 16537
law 16541
subst 16539 16531 15899 16540 16542
+ 1 16534
= 16535 16544
spec 56 15890 4214
refl 16532
law 16547
subst 16545 16530 15890 16546 16548
subst 16536 16537 16287 16543 16549
* 51 15965
+ 16533 55
= 16551 16552
* 51 8
+ 237 55
= 16554 16555
all 16556
spec 74 51 4214
spec 16557 15890 16558
spec 16553 15899 16559
subst 16529 16532 16287 16550 16560
refl 16348
law 16562
subst 16528 16346 16287 16561 16563
subst 16352 16353 16293 16526 16564
spec 15423 16287 15424
subst 16291 16348 16293 16565 16566
subst 16291 16293 15921 16345 16567
* 15044 15220
* 14927 15227
= 16570 15421
= 15227 1
* 1 13792
+ 64 16573
* 16574 112
* 5 13794
+ 13151 16576
* 16577 127
= 16578 1
* 64 112
* 16573 112
+ 16580 16581
* 13151 127
* 16576 127
+ 16583 16584
= 16585 1
+ 15890 16581
+ 15936 16584
= 16588 15965
= 16584 1
* 13792 112
* 1 16591
* 13794 127
* 5 16593
= 16594 59
= 16593 1
* 5 13158
* 529 127
* 17 16598
= 16599 70
spec 13786 112 13787
refl 16597
law 16602
subst 16600 13158 15279 16601 16603
spec 13797 112 13798
subst 16596 16597 15898 16604 16605
refl 16592
law 16607
subst 16595 16591 15898 16606 16608
* 16576 1
* 5 13795
= 16610 16611
spec 85 13792 16436
spec 16612 112 16613
subst 16590 16592 15899 16609 16614
refl 16587
law 16616
subst 16589 16581 15899 16615 16617
+ 1 16584
= 16585 16619
* 13151 1
* 5 70
= 16621 16622
spec 85 5 16436
spec 16623 112 16624
refl 16582
law 16626
subst 16620 16580 15890 16625 16627
subst 16586 16587 16287 16618 16628
* 16577 1
+ 16621 16610
= 16630 16631
+ 13153 5
* 16633 1
+ 13217 59
= 16634 16635
all 16636
spec 80 64 4214
spec 16637 16573 16638
spec 16632 112 16639
subst 16579 16582 16287 16629 16640
= 15227 16480
= 15226 1
+ 5 13792
* 16644 1
+ 17 13794
* 16646 5
= 16647 1
+ 59 16433
* 13794 5
+ 69 16650
= 16651 1
+ 64 16433
+ 13151 16650
+ 13151 1
= 16654 16655
= 16650 1
* 5 13161
* 5 529
* 17 16659
= 16660 1
* 64 448
spec 16623 448 16624
* 69 529
= 16664 13772
* 1 17
= 70 16666
spec 66 5 4214
spec 16667 1 16668
refl 11191
law 16670
subst 16665 59 64 16669 16671
= 1 16664
spec 13177 1 13178
spec 84 448 16674
subst 16673 11191 16658 16675 16671
subst 16661 11191 16662 16672 16676
subst 16661 16662 16573 16663 16677
* 17 13195
= 16679 70
spec 13786 1 13787
refl 16434
law 16682
subst 16680 13134 13161 16681 16683
spec 13797 1 13798
subst 16657 16434 16658 16684 16685
subst 16657 16658 16573 16678 16686
refl 16653
law 16688
subst 16656 16433 16573 16687 16689
+ 1 16650
= 16651 16691
refl 16649
law 16693
subst 16692 59 64 16669 16694
subst 16652 16653 16574 16690 16695
* 16646 1
+ 70 13795
= 16697 16698
* 135 1
+ 1113 59
= 16700 16701
all 16702
spec 80 5 4214
spec 16703 13792 16704
spec 16699 1 16705
subst 16648 16649 16574 16696 16706
= 15226 64
= 14090 1
* 14927 5
* 14998 17
= 16711 1
+ 237 13800
+ 6315 13802
= 16714 1
+ 5 13800
+ 17 13802
= 16717 25
refl 16716
law 16719
subst 16718 13800 13792 13805 16720
+ 1 13802
= 16714 16722
spec 56 5 4214
refl 16713
law 16725
subst 16723 237 5 16724 16726
subst 16715 16716 16644 16721 16727
spec 15457 5 15458
subst 16712 16713 16644 16728 16729
= 14090 16666
refl 450
law 16732
subst 16731 449 14927 15035 16733
subst 16709 16710 16644 16730 16734
refl 15219
law 16736
subst 16708 450 16644 16735 16737
subst 16643 16645 16574 16707 16738
subst 16642 15219 16574 16739 15884
subst 16572 16575 16287 16641 16740
refl 16569
law 16742
subst 16571 15220 16287 16741 16743
* 1 15227
= 15228 16745
refl 15221
law 16747
subst 16746 371 15044 15093 16748
subst 16286 16569 16288 16744 16749
subst 16286 16288 15921 16568 16750
refl 16283
law 16752
subst 16285 15221 15921 16751 16753
+ 1 15228
= 15229 16755
= 15225 1
+ 15901 15904
* 14927 16758
+ 13147 15924
* 14998 16760
= 16761 1
+ 16758 15911
+ 16760 1
+ 13147 16057
= 16764 16765
spec 16277 15904 16278
spec 16766 15911 16767
* 51 16758
* 448 16758
+ 16769 16770
* 51 16760
* 529 16760
+ 16772 16773
= 16774 1
+ 16758 16770
+ 16760 16773
= 16777 16764
= 16773 1
+ 15910 15907
spec 16199 15907 16200
* 448 15901
* 448 15904
+ 16782 16783
* 529 13147
* 529 15924
+ 16785 16786
= 16787 1
+ 15910 16783
+ 15931 16786
= 16790 16197
= 16786 1
* 448 15903
* 1 16793
* 529 15923
* 5 16795
= 16796 59
= 16795 1
* 448 15902
* 5 16799
* 529 15894
* 17 16801
= 16802 70
= 16801 1
* 448 263
* 127 16805
* 529 448
* 263 16807
= 16808 16439
spec 13786 263 13787
refl 16806
law 16811
subst 16809 16805 15894 16810 16812
* 15908 263
* 15929 1
* 263 13133
= 16815 16816
all 16451
spec 86 127 4214
spec 16818 448 16819
spec 16817 263 16820
* 16393 263
* 529 263
* 16823 448
= 16824 13161
spec 13786 127 13787
refl 16822
law 16827
subst 16825 16393 15908 16826 16828
= 1 16824
* 16823 1
* 529 16439
= 16831 16832
spec 13817 127 13818
spec 16833 263 16834
subst 16830 16822 16799 16835 16828
subst 16804 16822 16814 16829 16836
subst 16804 16814 16806 16821 16837
subst 16804 16806 15905 16813 16838
refl 16800
law 16840
subst 16803 16799 15905 16839 16841
* 13792 15902
spec 13797 15902 13798
* 13800 15902
* 13802 15894
* 1 15894
= 16846 16847
refl 16845
law 16849
subst 16848 13800 13792 13805 16850
= 1 16846
spec 13812 15902 13819
subst 16852 16845 16793 16853 16850
subst 16798 16845 16843 16851 16854
subst 16798 16843 16800 16844 16855
subst 16798 16800 15906 16842 16856
refl 16794
law 16858
subst 16797 16793 15906 16857 16859
* 13161 15903
* 16659 1
* 5 13133
= 16862 16863
spec 85 448 16436
spec 16864 15903 16865
* 13134 15903
* 13195 15923
* 1 15923
= 16868 16869
refl 16867
law 16871
subst 16870 13134 13161 16681 16872
= 1 16868
spec 13817 1 13818
spec 13198 15903 16875
subst 16874 16867 16783 16876 16872
subst 16792 16867 16861 16873 16877
subst 16792 16861 16794 16866 16878
subst 16792 16794 15907 16860 16879
refl 16789
law 16881
subst 16791 16783 15907 16880 16882
+ 1 16786
= 16787 16884
= 16785 1
* 448 15900
* 1 16887
* 529 13146
* 5 16889
= 16890 59
= 16889 1
* 5 16393
* 17 16823
= 16894 70
refl 16893
law 16896
subst 16895 16393 15908 16826 16897
* 13792 127
spec 13797 127 13798
* 13800 127
* 13802 263
= 16902 16431
refl 16901
law 16904
subst 16903 13800 13792 13805 16905
= 1 16902
spec 13812 127 13819
subst 16907 16901 16887 16908 16905
subst 16892 16901 16899 16906 16909
subst 16892 16899 16893 16900 16910
subst 16892 16893 15909 16898 16911
refl 16888
law 16913
subst 16891 16887 15909 16912 16914
* 13161 15900
spec 16864 15900 16865
* 13134 15900
* 13195 13146
* 1 13146
= 16919 16920
refl 16918
law 16922
subst 16921 13134 13161 16681 16923
= 1 16919
spec 13198 15900 16875
subst 16925 16918 16782 16926 16923
subst 16886 16918 16916 16924 16927
subst 16886 16916 16888 16917 16928
subst 16886 16888 15910 16915 16929
refl 16784
law 16931
subst 16885 16782 15910 16930 16932
subst 16788 16789 16780 16883 16933
* 529 15983
+ 16785 13133
= 16935 16936
* 274 8
* 274 1
+ 13813 16939
= 16938 16940
all 16941
spec 74 448 4214
spec 16942 15901 16943
spec 16937 15904 16944
subst 16779 16784 16780 16934 16945
subst 16779 16780 15911 16781 16946
refl 16776
law 16948
subst 16778 16770 15911 16947 16949
+ 1 16773
= 16774 16951
= 16772 1
* 51 15901
* 51 15904
+ 16954 16955
* 51 13147
* 51 15924
+ 16957 16958
= 16959 1
+ 15901 16955
+ 13147 16958
= 16962 15983
spec 56 15904 4214
refl 16961
law 16965
subst 16963 16955 15904 16964 16966
+ 1 16958
= 16959 16968
spec 56 15901 4214
refl 16956
law 16971
subst 16969 16954 15901 16970 16972
subst 16960 16961 16758 16967 16973
* 51 15983
+ 16957 55
= 16975 16976
spec 16557 15901 16558
spec 16977 15904 16978
subst 16953 16956 16758 16974 16979
refl 16771
law 16981
subst 16952 16769 16758 16980 16982
subst 16775 16776 16763 16950 16983
spec 15457 16758 15458
subst 16762 16771 16763 16984 16985
subst 16762 16763 15913 16768 16986
* 14927 15217
* 14998 15224
= 16989 15455
= 15224 1
* 1 13168
+ 64 16992
* 16993 127
+ 13151 13768
* 16995 263
= 16996 1
* 64 127
* 16992 127
+ 16998 16999
* 13768 263
+ 13216 17001
= 17002 1
+ 15901 16999
+ 13147 17001
= 17005 15983
= 17001 1
* 13168 127
* 1 17008
* 13170 263
* 5 17010
= 17011 59
= 17010 1
* 263 127
* 5 17014
* 17 16805
= 17016 70
spec 13162 127 13163
refl 17015
law 17019
subst 17017 17014 15902 17018 17020
spec 13173 127 13179
subst 17013 17015 15903 17021 17022
refl 17009
law 17024
subst 17012 17008 15903 17023 17025
* 13768 1
* 5 13171
= 17027 17028
spec 85 13168 16436
spec 17029 127 17030
subst 17007 17009 15904 17026 17031
refl 17004
law 17033
subst 17006 16999 15904 17032 17034
+ 1 17001
= 17002 17036
spec 16623 127 16624
refl 17000
law 17039
subst 17037 16998 15901 17038 17040
subst 17003 17004 16758 17035 17041
* 16995 1
+ 16621 17027
= 17043 17044
spec 16637 16992 16638
spec 17045 127 17046
subst 16997 17000 16758 17042 17047
= 15224 16431
= 15223 1
+ 1 16431
* 5 17051
* 17 16644
= 17053 1
* 5 16431
+ 59 17055
* 17 13792
+ 69 17057
= 17058 1
+ 64 17055
+ 13151 17057
= 17061 16655
= 17057 1
* 64 263
spec 16623 263 16624
= 13138 13161
refl 2135
law 17067
subst 17066 59 64 16669 17068
= 1 13138
spec 84 263 16674
subst 17070 2135 17055 17071 17068
subst 17063 2135 17064 17069 17072
subst 17063 17064 16992 17065 17073
refl 17060
law 17075
subst 17062 17055 16992 17074 17076
+ 1 17057
= 17058 17078
refl 17056
law 17080
subst 17079 59 64 16669 17081
subst 17059 17060 16993 17077 17082
* 112 8
+ 148 1113
= 17084 17085
all 17086
spec 74 5 4214
spec 17087 1 17088
spec 72 16431 17089
subst 17054 17056 16993 17083 17090
= 15223 70
= 450 1
* 15044 1
= 16710 1
+ 55 16439
= 16713 1
+ 1 16439
= 16716 8
refl 17098
law 17100
subst 17099 16439 16431 16444 17101
+ 1 13800
= 16713 17103
spec 56 1 4214
refl 17096
law 17106
subst 17104 55 1 17105 17107
subst 17097 17098 17051 17102 17108
spec 15423 1 15424
subst 17095 17096 17051 17109 17110
= 450 64
refl 14087
law 17113
subst 17112 371 15044 15093 17114
subst 17093 17094 17051 17111 17115
refl 15216
law 17117
subst 17092 14087 17051 17116 17118
subst 17050 17052 16993 17091 17119
subst 17049 15216 16993 17120 15631
subst 16991 16994 16758 17048 17121
refl 16988
law 17123
subst 16990 15217 16758 17122 17124
* 1 15224
= 15225 17126
refl 15218
law 17128
subst 17127 449 14927 15035 17129
subst 16757 16988 16759 17125 17130
subst 16757 16759 15913 16987 17131
refl 15222
law 17133
subst 16756 15218 15913 17132 17134
subst 15230 16283 15922 16754 17135
subst 15230 15922 15917 16282 17136
subst 15918 15222 15917 17137 17134
* 5 15894
* 1 17139
+ 17140 16573
+ 16992 17141
+ 64 17142
+ 112 127
* 17143 17144
* 17 15925
* 5 17146
+ 17147 16576
+ 13768 17148
+ 13151 17149
+ 127 263
* 17150 17151
= 17152 1
+ 15890 15901
+ 17154 15952
+ 15936 13147
+ 17156 15957
= 17157 1
+ 17156 1
= 17159 16017
spec 16341 15901 16342
spec 17160 15952 17161
subst 17158 15962 15917 16015 17162
* 64 17144
* 17142 17144
+ 17164 17165
* 13151 17151
* 17149 17151
+ 17167 17168
= 17169 1
+ 17154 17165
+ 17156 17168
= 17172 17159
= 17168 1
+ 15893 15904
+ 17175 16029
+ 15938 15924
+ 17177 16034
= 17178 1
+ 17177 1
= 17180 16083
* 112 15929
* 17 17182
+ 17183 5
+ 17184 1
+ 17183 8
= 17185 17186
all 17187
spec 23 15893 4214
spec 17188 15904 17189
spec 17181 16029 17190
subst 17179 16046 15952 16081 17191
* 16992 17144
* 17141 17144
+ 17193 17194
* 13768 17151
* 17148 17151
+ 17196 17197
= 17198 1
+ 17175 17194
+ 17177 17197
= 17201 17180
= 17197 1
+ 15897 15907
+ 17204 16103
+ 15941 15928
+ 17206 16108
= 17207 1
+ 17206 1
= 17209 16151
* 263 16135
* 112 17211
* 17 17212
+ 17213 5
+ 17214 1
+ 17213 8
= 17215 17216
all 17217
spec 23 15897 4214
spec 17218 15907 17219
spec 17210 16103 17220
subst 17208 16127 16029 16149 17221
* 17140 17144
* 16573 17144
+ 17223 17224
* 17147 17151
* 16576 17151
+ 17226 17227
= 17228 1
+ 17204 17224
+ 17206 17227
= 17231 17209
= 17227 1
* 16573 127
+ 16581 17234
* 16576 263
+ 16584 17236
= 17237 1
+ 15899 17234
+ 15944 17236
= 17240 15981
= 17236 1
* 1 16899
* 13794 263
* 5 17244
= 17245 59
= 17244 1
subst 17247 16893 15909 16898 16900
refl 17243
law 17249
subst 17246 16899 15909 17248 17250
spec 16612 127 16613
subst 17242 17243 15910 17251 17252
refl 17239
law 17254
subst 17241 17234 15910 17253 17255
+ 1 17236
= 17237 17257
refl 17235
law 17259
subst 17258 16581 15899 16615 17260
subst 17238 17239 16103 17256 17261
* 16576 128
+ 16584 16610
= 17263 17264
* 112 274
* 17 17266
* 17267 8
* 17267 5
* 17267 1
+ 17269 17270
= 17268 17271
all 17272
spec 74 16573 4214
spec 17273 112 17274
spec 17265 127 17275
subst 17233 17235 16103 17262 17276
refl 17230
law 17278
subst 17232 17224 16103 17277 17279
+ 1 17227
= 17228 17281
= 17226 1
* 17140 112
* 17140 127
+ 17284 17285
* 17147 127
* 17147 263
+ 17287 17288
= 17289 1
+ 15897 17285
+ 15941 17288
= 17292 15979
= 17288 1
* 17139 127
* 1 17295
* 17146 263
* 5 17297
= 17298 59
= 17297 1
* 15894 127
* 5 17301
* 15925 263
* 17 17303
= 17304 70
= 17303 1
* 263 15908
* 448 15929
= 17308 1
* 15902 448
* 15894 1
* 263 13134
= 17311 17312
spec 16818 263 16819
spec 17313 448 17314
* 17014 448
* 16805 529
= 17317 13772
refl 17316
law 17319
subst 17318 17014 15902 17018 17320
= 1 17317
* 16805 1
* 448 16439
= 17323 17324
spec 13199 127 13200
spec 17325 448 17326
subst 17322 17316 17307 17327 17320
subst 17309 17316 17310 17321 17328
subst 17309 17310 15905 17315 17329
* 263 16393
* 448 16823
= 17332 13134
refl 17331
law 17334
subst 17333 16393 15908 16826 17335
* 15925 1
* 448 13133
= 17337 17338
spec 13199 448 13200
spec 17339 127 17340
subst 17306 17331 17307 17336 17341
subst 17306 17307 15905 17330 17342
refl 17302
law 17344
subst 17305 17301 15905 17343 17345
* 17146 1
* 17 17337
= 17347 17348
spec 13177 15894 13178
spec 17349 127 17350
subst 17300 17302 15906 17346 17351
refl 17296
law 17353
subst 17299 17295 15906 17352 17354
* 17147 1
* 5 17347
= 17356 17357
spec 85 17139 16436
spec 17358 127 17359
subst 17294 17296 15907 17355 17360
refl 17291
law 17362
subst 17293 17285 15907 17361 17363
+ 1 17288
= 17289 17365
= 17287 1
* 17139 112
* 1 17368
* 17146 127
* 5 17370
= 17371 59
= 17370 1
* 15894 112
* 5 17374
* 15925 127
* 17 17376
= 17377 70
= 17376 1
* 263 13158
* 448 16598
= 17381 13134
refl 17380
law 17383
subst 17382 13158 15279 16601 17384
spec 17339 112 17340
subst 17379 17380 16374 17385 17386
subst 17379 16374 15895 16409 17387
refl 17375
law 17389
subst 17378 17374 15895 17388 17390
spec 17349 112 17350
subst 17373 17375 15896 17391 17392
refl 17369
law 17394
subst 17372 17368 15896 17393 17395
spec 17358 112 17359
subst 17367 17369 15897 17396 17397
refl 17286
law 17399
subst 17366 17284 15897 17398 17400
subst 17290 17291 17204 17364 17401
* 17147 128
+ 17287 17356
= 17403 17404
* 112 16135
* 17 17406
* 17407 8
* 17407 5
* 17407 1
+ 17409 17410
= 17408 17411
all 17412
spec 74 17140 4214
spec 17413 112 17414
spec 17405 127 17415
subst 17283 17286 17204 17402 17416
refl 17225
law 17418
subst 17282 17223 17204 17417 17419
subst 17229 17230 17205 17280 17420
* 17148 1
+ 17356 16610
= 17422 17423
+ 17407 5
* 17425 1
+ 17410 59
= 17426 17427
all 17428
spec 80 17140 4214
spec 17429 16573 17430
spec 17424 17144 17431
subst 17203 17225 17205 17421 17432
subst 17203 17205 16029 17222 17433
refl 17200
law 17435
subst 17202 17194 16029 17434 17436
+ 1 17197
= 17198 17438
= 17196 1
* 16992 112
+ 17441 16999
* 13768 127
+ 17443 17001
= 17444 1
+ 15893 16999
+ 15938 17001
= 17447 15972
refl 17446
law 17449
subst 17448 16999 15904 17032 17450
= 17444 17036
= 17443 1
* 1 16476
* 13170 127
* 5 17455
= 17456 59
= 17455 1
subst 17458 16470 15892 16475 16477
refl 17454
law 17460
subst 17457 16476 15892 17459 17461
spec 17029 112 17030
subst 17453 17454 15893 17462 17463
refl 17442
law 17465
subst 17452 17441 15893 17464 17466
subst 17445 17446 17175 17451 17467
* 13768 128
+ 17443 17027
= 17469 17470
* 17 15348
* 17472 8
* 17472 5
* 17472 1
+ 17474 17475
= 17473 17476
all 17477
spec 74 16992 4214
spec 17478 112 17479
spec 17471 127 17480
subst 17440 17442 17175 17468 17481
refl 17195
law 17483
subst 17439 17193 17175 17482 17484
subst 17199 17200 17176 17437 17485
* 17149 1
+ 17027 17422
= 17487 17488
+ 17472 5
* 17490 1
+ 17475 59
= 17491 17492
all 17493
spec 80 16992 4214
spec 17494 17141 17495
spec 17489 17144 17496
subst 17174 17195 17176 17486 17497
subst 17174 17176 15952 17192 17498
refl 17171
law 17500
subst 17173 17165 15952 17499 17501
+ 1 17168
= 17169 17503
= 17167 1
+ 16580 16998
+ 16583 13216
= 17507 1
+ 15890 16998
+ 15936 13216
= 17510 15965
refl 17509
law 17512
subst 17511 16998 15901 17038 17513
+ 1 13216
= 17507 17515
refl 17506
law 17517
subst 17516 16580 15890 16625 17518
subst 17508 17509 17154 17514 17519
* 13151 128
+ 16583 16621
= 17521 17522
* 13153 8
* 13153 5
+ 17525 13217
= 17524 17526
all 17527
spec 74 64 4214
spec 17528 112 17529
spec 17523 127 17530
subst 17505 17506 17154 17520 17531
refl 17166
law 17533
subst 17504 17164 17154 17532 17534
subst 17170 17171 17155 17502 17535
* 17150 1
+ 16621 17487
= 17537 17538
spec 16637 17142 16638
spec 17539 17144 17540
subst 17153 17166 17155 17536 17541
subst 17153 17155 15917 17163 17542
* 17143 977
* 17150 2278
= 17545 17537
+ 1 263
= 2661 17547
spec 15 127 4214
spec 17548 112 17549
refl 17544
law 17551
subst 17546 977 17144 17550 17552
* 1 2278
= 15214 17554
= 15213 1
* 16644 17051
* 16646 16644
= 17558 1
+ 16993 17141
+ 16995 1
+ 13768 1
+ 13151 17562
= 17561 17563
+ 16633 1
+ 13153 8
= 17565 17566
all 17567
spec 23 64 4214
spec 17568 16992 17569
spec 17564 17141 17570
* 13792 17051
+ 17052 17572
* 13794 16644
+ 17053 17574
= 17575 1
+ 16993 17572
+ 16995 17574
= 17578 17561
= 17574 1
+ 16573 17140
+ 16576 1
+ 1 16576
= 17582 17583
spec 15 16573 4214
spec 17584 17140 17585
* 13792 16431
+ 16433 17587
* 13794 13792
+ 16650 17589
= 17590 1
+ 16573 17587
+ 16576 17589
= 17593 17582
= 17589 1
* 5 16847
* 5 15925
* 17 17597
= 17598 1
* 64 15894
spec 16623 15894 16624
* 59 15894
* 69 15925
* 1 15925
= 17603 17604
refl 17602
law 17606
subst 17605 59 64 16669 17607
= 1 17603
spec 84 15894 16674
subst 17609 17602 17596 17610 17607
subst 17599 17602 17600 17608 17611
subst 17599 17600 17140 17601 17612
* 448 16431
* 5 17614
* 529 13792
* 17 17616
= 17617 70
= 17616 1
* 1 16805
* 5 16807
= 17621 59
refl 17620
law 17623
subst 17622 16805 15894 16810 17624
* 13161 263
spec 16864 263 16865
* 13134 263
* 13195 448
= 17629 13161
refl 17628
law 17631
subst 17630 13134 13161 16681 17632
= 1 17629
spec 13198 263 16875
subst 17634 17628 17614 17635 17632
subst 17619 17628 17626 17633 17636
subst 17619 17626 17620 17627 17637
subst 17619 17620 16847 17625 17638
refl 17615
law 17640
subst 17618 17614 16847 17639 17641
spec 13797 16431 13798
subst 17595 17615 17596 17642 17643
subst 17595 17596 17140 17613 17644
refl 17592
law 17646
subst 17594 17587 17140 17645 17647
+ 1 17589
= 17590 17649
refl 17588
law 17651
subst 17650 16433 16573 16687 17652
subst 17591 17592 17581 17648 17653
* 13794 8
+ 16650 13795
= 17655 17656
* 17266 8
* 17266 5
* 17266 1
+ 17659 17660
= 17658 17661
all 17662
spec 74 13792 4214
spec 17663 1 17664
spec 17657 16431 17665
subst 17580 17588 17581 17654 17666
subst 17580 17581 17141 17586 17667
refl 17577
law 17669
subst 17579 17572 17141 17668 17670
+ 1 17574
= 17575 17672
refl 17573
law 17674
subst 17673 17052 16993 17091 17675
subst 17576 17577 17560 17671 17676
spec 16699 17051 16705
subst 17559 17573 17560 17677 17678
subst 17559 17560 17143 17571 17679
* 16644 14087
* 16646 450
= 17682 16697
refl 17681
law 17684
subst 17683 14087 17051 17116 17685
* 1 450
= 15213 17687
refl 14088
law 17689
subst 17688 450 16644 16735 17690
subst 17556 17681 17557 17686 17691
subst 17556 17557 17143 17680 17692
refl 14089
law 17694
subst 17555 14088 17143 17693 17695
subst 15215 17544 17145 17553 17696
subst 15215 17145 15917 17543 17697
subst 15215 15917 15222 17138 17698
subst 15215 15222 14090 15888 17699
mp 14091 15212 17700
mp 14086 4214 17701
intro 17702
gen 17703
mp 13052 13053 17704
intro 17705
dne 17706
mp 14055 4214 17707
intro 17708
gen 17709
mp 13052 13053 17710
intro 17711
dne 17712
mp 14023 4214 17713
intro 17714
gen 17715
mp 13052 13053 17716
intro 17717
dne 17718
intro 17719
intro 17720
intro 17721
gen 17722
gen 17723
gen 17724
gen 17725
gen 17726
mp 2316 13998 17727
intro 17728
mp 1812 4214 4214
intro 17730
intro 17731
mp 1814 4214 17732
intro 17733
dne 17734
spec 1723 112 4214
mp 1654 17736 4214
intro 17737
mp 1725 17735 17738
= 13143 112
= 13144 127
* 127 112
* 17742 529
= 17743 263
* 17014 274
= 17745 448
* 16805 291
= 17747 1
= 2776 589
imp 17749 89
all 17750
imp 17751 89
+ 594 291
= 17 17753
imp 17754 89
all 17755
imp 17756 89
imp 17757 89
imp 17752 17758
imp 17759 89
imp 17760 89
imp 586 17761
imp 17762 89
imp 17763 89
imp 327 17764
imp 17765 89
imp 17766 89
all 17767
imp 17768 89
imp 17769 89
all 17770
imp 17771 89
= 842 2833
imp 17773 89
all 17774
imp 17775 89
+ 2838 540
= 17 17777
imp 17778 89
all 17779
imp 17780 89
imp 17781 89
imp 17776 17782
imp 17783 89
imp 17784 89
imp 2830 17785
imp 17786 89
imp 17787 89
imp 327 17788
imp 17789 89
imp 17790 89
all 17791
imp 17792 89
imp 17793 89
all 17794
imp 17795 89
imp 5315 89
imp 2830 17797
imp 17798 89
imp 17799 89
imp 327 17800
imp 17801 89
imp 17802 89
all 17803
imp 17804 89
imp 17805 89
all 17806
imp 17807 89
= 529 1
imp 17808 17809
imp 17796 17810
imp 6180 89
imp 2795 17812
imp 17813 89
imp 17814 89
imp 327 17815
imp 17816 89
imp 17817 89
all 17818
imp 17819 89
imp 17820 89
all 17821
imp 17822 89
imp 17823 104
imp 3250 17824
all 17825
spec 2038 540 4214
spec 17826 448 17827
spec 17811 17 17828
mp 17772 17829 4214
mp 1751 17830 4214
refl 448
law 17832
subst 6339 448 17 17831 17833
* 16431 291
= 17835 112
= 1 448
= 3291 1760
imp 17838 89
all 17839
imp 17840 89
+ 1765 274
= 17 17842
imp 17843 89
all 17844
imp 17845 89
imp 17846 89
imp 17841 17847
imp 17848 89
imp 17849 89
imp 1758 17850
imp 17851 89
imp 17852 89
imp 327 17853
imp 17854 89
imp 17855 89
all 17856
imp 17857 89
imp 17858 89
all 17859
imp 17860 89
imp 4954 89
imp 586 17862
imp 17863 89
imp 17864 89
imp 327 17865
imp 17866 89
imp 17867 89
all 17868
imp 17869 89
imp 17870 89
all 17871
imp 17872 89
= 448 1
imp 17873 17874
imp 17772 17875
imp 17808 104
imp 2858 17877
all 17878
spec 2038 291 4214
spec 17879 263 17880
spec 17876 5 17881
mp 17861 17882 4214
mp 1785 17883 4214
refl 263
law 17885
subst 17837 263 5 17884 17886
* 70 291
= 17888 112
= 1 263
= 1714 2109
imp 17891 89
all 17892
imp 17893 89
+ 2114 529
= 17 17895
imp 17896 89
all 17897
imp 17898 89
imp 17899 89
imp 17894 17900
imp 17901 89
imp 17902 89
imp 2107 17903
imp 17904 89
imp 17905 89
imp 327 17906
imp 17907 89
imp 17908 89
all 17909
imp 17910 89
imp 17911 89
all 17912
imp 17913 89
imp 7313 89
imp 2072 17915
imp 17916 89
imp 17917 89
imp 327 17918
imp 17919 89
imp 17920 89
all 17921
imp 17922 89
imp 17923 89
all 17924
imp 17925 89
= 263 1
imp 15118 17927
imp 17926 17928
imp 4694 89
imp 1758 17930
imp 17931 89
imp 17932 89
imp 327 17933
imp 17934 89
imp 17935 89
all 17936
imp 17937 89
imp 17938 89
all 17939
imp 17940 89
imp 17941 104
imp 1785 17942
all 17943
spec 2038 529 4214
spec 17944 127 17945
spec 17929 1 17946
mp 17914 17947 4214
imp 1354 367
all 17949
all 17950
* 256 5
s 17952
= 411 17953
imp 17954 89
all 17955
imp 17956 89
* 1 17953
+ 17958 127
= 17 17959
imp 17960 89
all 17961
imp 17962 89
imp 17963 89
imp 17957 17964
imp 17965 89
imp 17966 89
imp 17951 17967
imp 17968 89
imp 17969 89
imp 327 17970
imp 17971 89
imp 17972 89
all 17973
imp 17974 89
imp 17975 89
all 17976
imp 17977 89
+ 291 529
= 1726 17979
+ 1 127
+ 1 274
= 17981 17982
= 127 274
imp 17983 17984
= 17547 13
= 263 5
imp 17986 17987
all 17988
spec 46 112 4214
spec 17989 529 17990
spec 17985 291 17991
+ 540 127
= 17993 1
+ 540 274
= 1 17995
refl 17979
law 17997
subst 17996 17979 540 4214 17998
subst 17994 540 17979 17999 4214
mp 17980 17992 18000
subst 17978 112 529 18001 4214
mp 13088 17948 18002
refl 127
law 18004
subst 17890 127 1 18003 18005
subst 17889 1 127 18006 4214
subst 17836 5 263 17887 18007
subst 17748 17 448 17834 18008
intro 18009
mp 1787 4214 4214
intro 18011
intro 18012
mp 1789 4214 18013
intro 18014
dne 18015
mp 1787 18010 18016
intro 18017
mp 476 4214 4214
intro 18019
intro 18020
mp 1789 4214 18021
intro 18022
dne 18023
mp 476 18018 18024
intro 18025
mp 1790 4214 4214
intro 18027
intro 18028
mp 1792 4214 18029
intro 18030
dne 18031
mp 1790 18026 18032
intro 18033
mp 1785 4214 4214
intro 18035
intro 18036
mp 1792 4214 18037
intro 18038
dne 18039
mp 1785 18034 18040
intro 18041
mp 1793 4214 4214
intro 18043
intro 18044
mp 1795 4214 18045
intro 18046
dne 18047
mp 1793 18042 18048
intro 18049
mp 1751 4214 4214
intro 18051
intro 18052
mp 1795 4214 18053
intro 18054
dne 18055
mp 1751 18050 18056
intro 18057
mp 1796 4214 4214
intro 18059
intro 18060
mp 1798 4214 18061
intro 18062
dne 18063
mp 1796 18058 18064
intro 18065
mp 1727 4214 4214
intro 18067
intro 18068
mp 1798 4214 18069
intro 18070
dne 18071
mp 1727 18066 18072
intro 18073
mp 1799 18074 4214
mp 17746 4214 18075
intro 18076
gen 18077
mp 1801 4214 18078
intro 18079
dne 18080
mp 17744 4214 18081
intro 18082
gen 18083
mp 1804 4214 18084
intro 18085
dne 18086
mp 17741 4214 18087
intro 18088
gen 18089
mp 1807 4214 18090
intro 18091
dne 18092
mp 17740 4214 18093
intro 18094
gen 18095
mp 1810 17739 18096
intro 18097
dne 18098
intro 18099
intro 18100
intro 18101
intro 18102
intro 18103
gen 18104
gen 18105
gen 18106
gen 18107
gen 18108
gen 18109
gen 18110
mp 2051 17729 18111
intro 18112
= 411 3387
imp 18114 89
all 18115
imp 18116 89
+ 3392 127
= 17 18118
imp 18119 89
all 18120
imp 18121 89
imp 18122 89
imp 18117 18123
imp 18124 89
imp 18125 89
imp 13920 18126
imp 18127 89
imp 18128 89
imp 327 18129
imp 18130 89
imp 18131 89
all 18132
imp 18133 89
imp 18134 89
all 18135
imp 18136 89
imp 13932 104
imp 18137 18138
all 18139
all 18140
imp 2038 18141
all 18142
imp 1938 104
imp 1879 18144
all 18145
all 18146
ind 2038
spec 1940 5 4214
mp 1879 18149 4214
subst 512 51 1 13908 18150
intro 18151
intro 18152
gen 18153
gen 18154
mp 18147 18148 18155
= 17 1162
imp 18157 89
imp 476 18158
imp 18159 89
imp 18160 89
all 18161
= 169 275
imp 18163 89
all 18164
imp 18165 89
imp 18166 367
all 18167
all 18168
imp 4678 89
imp 18169 18170
imp 18171 89
imp 18172 89
imp 327 18173
imp 18174 89
imp 18175 89
all 18176
imp 18177 89
imp 18178 89
all 18179
imp 18180 89
= 5 1409
imp 18182 89
imp 13105 18183
imp 18184 89
imp 18185 89
all 18186
imp 18187 89
imp 18181 18188
spec 2009 17 4214
spec 18189 5 18190
mp 18137 18191 4214
= 17 1409
imp 18193 89
imp 13105 18194
imp 18195 89
imp 18196 89
all 18197
= 411 4665
imp 18199 89
all 18200
imp 18201 89
+ 4670 127
= 17 18203
imp 18204 89
all 18205
imp 18206 89
imp 18207 89
imp 18202 18208
imp 18209 89
imp 18210 89
imp 18169 18211
imp 18212 89
imp 18213 89
imp 327 18214
imp 18215 89
imp 18216 89
all 18217
imp 18218 89
imp 18219 89
all 18220
imp 18221 89
imp 6031 367
all 18223
all 18224
= 273 5269
imp 18226 89
all 18227
imp 18228 89
+ 5274 112
= 17 18230
imp 18231 89
all 18232
imp 18233 89
imp 18234 89
imp 18229 18235
imp 18236 89
imp 18237 89
imp 18225 18238
imp 18239 89
imp 18240 89
imp 327 18241
imp 18242 89
imp 18243 89
all 18244
imp 18245 89
imp 18246 89
all 18247
imp 18248 89
= 5 14087
imp 18250 89
imp 13050 18251
imp 18252 89
imp 18253 89
all 18254
imp 18255 89
imp 18249 18256
spec 2009 112 4214
spec 18257 5 18258
mp 18222 18259 4214
= 15232 1
mp 18193 4214 4214
intro 18262
intro 18263
mp 18195 4214 18264
intro 18265
dne 18266
subst 11744 17 1409 18267 11746
= 15232 14087
imp 13050 512
imp 1009 18270
imp 13420 104
imp 2412 18272
all 18273
spec 18274 5 4214
spec 18271 1 18275
= 112 1406
imp 18277 89
imp 1044 18278
mp 1044 4214 4214
intro 18280
intro 18281
mp 18279 4214 18282
intro 18283
dne 18284
mp 1044 18276 18285
mp 13105 4214 4214
intro 18287
intro 18288
mp 18195 4214 18289
intro 18290
dne 18291
mp 13105 18286 18292
refl 1406
law 18294
subst 18269 5 1 18293 18295
subst 18261 1409 17 18268 18296
mp 18277 4214 4214
intro 18298
intro 18299
mp 18279 4214 18300
intro 18301
dne 18302
subst 13142 1406 17 18297 18303
mp 11721 4214 18304
intro 18305
gen 18306
mp 18198 18260 18307
intro 18308
dne 18309
mp 37 4214 18310
intro 18311
gen 18312
mp 18162 18192 18313
intro 18314
dne 18315
intro 18316
intro 18317
gen 18318
gen 18319
intro 18320
gen 18321
mp 18143 18156 18322
mp 2039 18113 18323
intro 18324
imp 18162 89
= 112 1409
imp 18327 89
imp 13105 18328
imp 18329 89
imp 18330 89
all 18331
imp 18332 89
s 15232
= 7 18334
imp 18335 89
all 18336
imp 18337 89
* 1 18334
+ 18339 5
= 112 18340
imp 18341 89
all 18342
imp 18343 89
imp 18344 89
imp 18338 18345
imp 18346 89
imp 18347 89
all 18348
= 263 340
imp 18350 89
all 18351
imp 18352 89
imp 18353 89
imp 338 18354
imp 18355 89
imp 18356 89
all 18357
imp 18358 89
all 18359
spec 1194 5 4214
spec 18360 1 18361
spec 1192 112 18362
= 127 14087
imp 18364 89
imp 13050 18365
imp 18366 89
imp 18367 89
all 18368
imp 18369 89
spec 18368 1 4214
= 127 320
imp 18372 89
all 18373
imp 18374 89
imp 18375 89
imp 319 18376
imp 18377 89
= 448 340
imp 18379 89
all 18380
imp 18381 89
imp 18382 89
imp 338 18383
imp 18384 89
= 448 359
imp 18386 89
all 18387
imp 18388 89
imp 18389 89
imp 357 18390
imp 18391 89
imp 18385 18392
imp 444 18393
all 18394
all 18395
= 169 451
imp 18397 89
all 18398
imp 18399 89
+ 456 17
= 127 18401
imp 18402 89
all 18403
imp 18404 89
imp 18405 89
imp 18400 18406
imp 18407 89
imp 18408 89
imp 18396 18409
imp 18410 89
imp 18411 89
imp 18378 18412
imp 18413 89
imp 18414 89
all 18415
imp 18416 89
spec 13103 17 4214
= 315 6316
imp 18419 89
all 18420
imp 18421 89
+ 6321 51
= 112 18423
imp 18424 89
all 18425
imp 18426 89
imp 18427 89
imp 18422 18428
imp 18429 89
* 351 127
s 18431
= 350 18432
imp 18433 89
all 18434
imp 18435 89
* 1 18432
+ 18437 348
= 263 18438
imp 18439 89
all 18440
imp 18441 89
imp 18442 89
imp 18436 18443
imp 18444 89
imp 1582 18445
imp 1969 18446
all 18447
all 18448
imp 18449 18348
imp 18450 89
imp 18451 89
imp 18430 18452
imp 18453 89
spec 18415 5 4214
mp 18430 4214 4214
= 7 1242
imp 18457 89
all 18458
imp 18459 89
+ 6862 5
= 448 18461
imp 18462 89
all 18463
imp 18464 89
imp 18465 89
imp 18460 18466
imp 18467 89
+ 17953 1
= 18469 6872
imp 18470 89
all 18471
imp 18472 89
+ 6877 17952
= 448 18474
imp 18475 89
all 18476
imp 18477 89
imp 18478 89
imp 18473 18479
imp 18480 89
imp 18468 18481
imp 11523 18482
* 351 448
s 18484
= 350 18485
imp 18486 89
all 18487
imp 18488 89
* 1 18485
+ 18490 348
= 529 18491
imp 18492 89
all 18493
imp 18494 89
imp 18495 89
imp 18489 18496
imp 18497 89
imp 1369 18498
imp 6031 18499
all 18500
spec 18501 5 4214
spec 18483 1 18502
= 535 1017
imp 18504 89
all 18505
imp 18506 89
= 2782 5
imp 18508 89
all 18509
imp 18510 89
= 273 5
imp 18512 89
all 18513
imp 18514 89
imp 18511 18515
imp 11491 18516
imp 108 6779
imp 10329 18518
all 18519
spec 125 6 4214
spec 18520 448 18521
spec 18517 449 18522
mp 1969 18523 4214
spec 102 448 4214
mp 18507 18524 18525
mp 13917 18503 18526
mp 1582 18527 4214
intro 18528
intro 18529
gen 18530
gen 18531
mp 18449 4214 18532
mp 18347 18533 4214
intro 18534
mp 18451 18456 18535
intro 18536
mp 18454 18455 18537
intro 18538
mp 18417 18418 18539
intro 18540
mp 13105 4214 18541
+ 1974 1
* 2235 17
s 18544
= 18543 18545
imp 18546 89
all 18547
imp 18548 89
* 1 18545
+ 18550 1973
= 112 18551
imp 18552 89
all 18553
imp 18554 89
imp 18555 89
imp 18549 18556
imp 18557 89
= 411 18545
imp 18559 89
all 18560
imp 18561 89
+ 18550 127
= 112 18563
imp 18564 89
all 18565
imp 18566 89
imp 18567 89
imp 18562 18568
imp 18569 89
* 4663 112
s 18571
= 372 18572
imp 18573 89
all 18574
imp 18575 89
* 1 18572
+ 18577 263
= 127 18578
imp 18579 89
all 18580
imp 18581 89
imp 18582 89
imp 18576 18583
imp 18584 89
= 7 18572
imp 18586 89
all 18587
imp 18588 89
+ 18577 5
= 127 18590
imp 18591 89
all 18592
imp 18593 89
imp 18594 89
imp 18589 18595
imp 18596 89
imp 18597 13142
imp 18585 18598
* 5267 127
s 18600
= 169 18601
imp 18602 89
all 18603
imp 18604 89
* 1 18601
+ 18606 17
= 263 18607
imp 18608 89
all 18609
imp 18610 89
imp 18611 89
imp 18605 18612
imp 18613 89
= 7 18601
imp 18615 89
all 18616
imp 18617 89
+ 18606 5
= 263 18619
imp 18620 89
all 18621
imp 18622 89
imp 18623 89
imp 18618 18624
imp 18625 89
imp 18626 104
imp 18614 18627
all 18628
imp 18468 104
imp 6870 18630
all 18631
all 18632
= 529 265
imp 18634 89
all 18635
imp 18636 89
imp 18637 89
imp 262 18638
imp 18639 89
= 529 1455
imp 18641 89
all 18642
imp 18643 89
imp 18644 89
imp 1454 18645
imp 18646 89
imp 18647 104
imp 18640 18648
all 18649
all 18650
all 18651
spec 1468 17 4214
spec 18652 5 18653
spec 18633 410 18654
spec 18629 112 18655
spec 18599 1409 18656
mp 18570 18657 4214
= 372 371
imp 18659 89
all 18660
imp 18661 89
= 10033 449
imp 18663 89
all 18664
imp 18665 89
s 15235
= 7 18667
imp 18668 89
all 18669
imp 18670 89
* 1 18667
+ 18672 5
= 127 18673
imp 18674 89
all 18675
imp 18676 89
imp 18677 89
imp 18671 18678
imp 18679 89
+ 451 1
= 18681 18572
imp 18682 89
all 18683
imp 18684 89
+ 18577 450
= 127 18686
imp 18687 89
all 18688
imp 18689 89
imp 18690 89
imp 18685 18691
imp 18692 89
imp 18680 18693
imp 18666 18694
imp 13917 18446
all 18696
spec 18697 127 4214
spec 18695 1 18698
spec 92 410 4214
mp 18662 18699 18700
mp 18347 18701 4214
mp 18558 18658 18702
mp 18327 18542 18703
intro 18704
mp 18330 18371 18705
intro 18706
mp 18370 4214 18707
intro 18708
gen 18709
mp 18349 18363 18710
intro 18711
dne 18712
intro 18713
mp 1953 4214 4214
intro 18715
intro 18716
mp 1955 4214 18717
intro 18718
dne 18719
mp 1953 18714 18720
intro 18721
mp 1614 4214 4214
intro 18723
intro 18724
mp 1955 4214 18725
intro 18726
dne 18727
mp 1614 18722 18728
intro 18729
mp 1956 4214 4214
intro 18731
intro 18732
mp 1958 4214 18733
intro 18734
dne 18735
mp 1956 18730 18736
intro 18737
mp 327 4214 4214
intro 18739
intro 18740
mp 1958 4214 18741
intro 18742
dne 18743
mp 327 18738 18744
intro 18745
mp 1959 18746 4214
mp 18333 4214 18747
intro 18748
gen 18749
mp 1961 4214 18750
intro 18751
dne 18752
mp 18326 4214 18753
intro 18754
gen 18755
mp 1964 4214 18756
intro 18757
dne 18758
intro 18759
gen 18760
gen 18761
mp 2010 18325 18762
intro 18763
= 5 51
= 17 51
= 411 6316
imp 18767 89
all 18768
imp 18769 89
+ 6321 127
= 112 18771
imp 18772 89
all 18773
imp 18774 89
imp 18775 89
imp 18770 18776
imp 18777 89
imp 6329 10455
imp 18778 18779
= 169 6278
imp 18781 89
all 18782
imp 18783 89
+ 6283 17
= 127 18785
imp 18786 89
all 18787
imp 18788 89
imp 18789 89
imp 18784 18790
imp 18791 89
= 7 6278
imp 18793 89
all 18794
imp 18795 89
+ 6283 5
= 127 18797
imp 18798 89
all 18799
imp 18800 89
imp 18801 89
imp 18796 18802
imp 18803 89
imp 18804 104
imp 18792 18805
all 18806
= 448 1455
imp 18808 89
all 18809
imp 18810 89
imp 18811 89
imp 1454 18812
imp 18813 89
imp 18814 104
imp 6244 18815
all 18816
all 18817
all 18818
spec 1468 5 4214
spec 18819 1 18820
spec 1466 0 18821
spec 18807 17 18822
spec 18780 51 18823
mp 1926 18824 4214
mp 327 18825 4214
intro 18826
mp 1926 4214 4214
intro 18828
intro 18829
mp 1928 4214 18830
intro 18831
dne 18832
mp 1926 18827 18833
intro 18834
mp 1084 4214 4214
intro 18836
intro 18837
mp 1928 4214 18838
intro 18839
dne 18840
mp 1084 18835 18841
intro 18842
mp 1929 4214 4214
intro 18844
intro 18845
mp 1931 4214 18846
intro 18847
dne 18848
mp 1929 18843 18849
intro 18850
mp 1931 4214 18741
intro 18852
dne 18853
mp 327 18851 18854
intro 18855
mp 1932 18856 4214
mp 18766 4214 18857
intro 18858
gen 18859
mp 1934 4214 18860
intro 18861
dne 18862
mp 18765 4214 18863
intro 18864
gen 18865
mp 1937 4214 18866
intro 18867
dne 18868
intro 18869
gen 18870
mp 1941 18764 18871
intro 18872
imp 204 89
spec 1400 1 4214
spec 1399 5 18875
mp 18874 18876 4214
mp 186 4214 18877
intro 18878
dne 18879
intro 18880
gen 18881
gen 18882
mp 1914 18873 18883
intro 18884
imp 1081 1828
= 2 17
imp 18887 89
all 18888
imp 18889 89
= 1830 263
imp 1009 1888
imp 18892 89
imp 18893 89
imp 18891 18894
imp 18895 89
imp 18896 89
all 18897
imp 18898 89
imp 18899 89
all 18900
imp 18901 89
imp 18902 89
all 18903
imp 18904 89
imp 18905 89
all 18906
imp 18907 89
imp 18890 18908
imp 18909 89
imp 18886 18910
imp 18911 89
* 55 51
= 18913 1
+ 0 5
= 18915 5
+ 0 17
= 18917 17
= 18913 5
= 273 0
imp 18920 89
all 18921
imp 18922 89
imp 18923 1828
= 2 112
imp 18925 89
all 18926
imp 18927 89
= 1830 448
imp 1689 1888
imp 18930 89
imp 18931 89
imp 18929 18932
imp 18933 89
imp 18934 89
all 18935
imp 18936 89
imp 18937 89
all 18938
imp 18939 89
imp 18940 89
all 18941
imp 18942 89
imp 18943 89
all 18944
imp 18945 89
imp 18928 18946
imp 18947 89
imp 18924 18948
imp 18949 89
imp 18919 18950
imp 1999 18951
imp 1096 18952
imp 2034 18953
imp 18918 18954
= 1830 112
= 411 0
imp 18957 89
all 18958
imp 18959 89
imp 18960 1828
= 2 127
imp 18962 89
all 18963
imp 18964 89
= 1830 529
imp 2388 1888
imp 18967 89
imp 18968 89
imp 18966 18969
imp 18970 89
imp 18971 89
all 18972
imp 18973 89
imp 18974 89
all 18975
imp 18976 89
imp 18977 89
all 18978
imp 18979 89
imp 18980 89
all 18981
imp 18982 89
imp 18965 18983
imp 18984 89
imp 18961 18985
imp 18986 89
imp 1881 18987
imp 476 18988
imp 1879 18989
imp 12800 18990
imp 18956 18991
all 18992
+ 0 127
= 18994 127
= 372 0
imp 18996 89
all 18997
imp 18998 89
imp 18999 1828
= 2 263
imp 19001 89
all 19002
imp 19003 89
= 1830 274
imp 2100 1888
imp 19006 89
imp 19007 89
imp 19005 19008
imp 19009 89
imp 19010 89
all 19011
imp 19012 89
imp 19013 89
all 19014
imp 19015 89
imp 19016 89
all 19017
imp 19018 89
imp 19019 89
all 19020
imp 19021 89
imp 19004 19022
imp 19023 89
imp 19000 19024
imp 19025 89
imp 1881 19026
imp 13105 19027
imp 1879 19028
imp 1855 19029
imp 18995 19030
all 19031
all 19032
= 10033 0
imp 19034 89
all 19035
imp 19036 89
imp 19037 1828
= 2 448
imp 19039 89
all 19040
imp 19041 89
= 1830 291
imp 10067 1888
imp 19044 89
imp 19045 89
imp 19043 19046
imp 19047 89
imp 19048 89
all 19049
imp 19050 89
imp 19051 89
all 19052
imp 19053 89
imp 19054 89
all 19055
imp 19056 89
imp 19057 89
all 19058
imp 19059 89
imp 19042 19060
imp 19061 89
imp 19038 19062
imp 19063 89
imp 1881 19064
imp 476 19065
imp 1879 19066
imp 1009 19067
imp 18891 19068
all 19069
all 19070
all 19071
= 1714 0
imp 19073 89
all 19074
imp 19075 89
imp 19076 1719
= 2 529
imp 19078 89
all 19079
imp 19080 89
= 1830 540
imp 1879 1791
imp 19083 89
imp 19084 89
imp 1751 19085
imp 19086 89
imp 19087 89
imp 19082 19088
imp 19089 89
imp 19090 89
all 19091
imp 19092 89
imp 19093 89
all 19094
imp 19095 89
imp 19096 89
all 19097
imp 19098 89
imp 19099 89
all 19100
imp 19101 89
imp 19081 19102
imp 19103 89
imp 19077 19104
imp 19105 89
imp 478 19106
imp 476 19107
imp 1879 19108
imp 1689 19109
imp 18929 19110
all 19111
all 19112
all 19113
all 19114
spec 13006 0 13007
spec 19115 51 19116
spec 19072 5 19117
spec 19033 1 19118
spec 18993 51 19119
spec 18955 1 19120
spec 3 5 4214
mp 18916 19121 19122
mp 1607 19123 4214
mp 1096 19124 4214
mp 1607 19125 4214
* 237 51
= 19127 1
= 19127 52
refl 18913
law 19130
subst 19129 55 1 17105 19131
subst 19128 52 1 13023 19132
mp 18914 19126 19133
mp 18912 4214 19134
intro 19135
gen 19136
mp 1650 12740 19137
intro 19138
dne 19139
gen 19140
mp 1910 18885 19141
intro 19142
spec 181 448 4214
= 535 5
imp 19145 89
all 19146
imp 19147 89
= 3291 5
imp 19149 89
all 19150
imp 19151 89
imp 19148 19152
imp 3295 19153
= 2776 17
imp 19155 89
all 19156
imp 19157 89
= 2776 5
imp 19159 89
all 19160
imp 19161 89
imp 108 19162
imp 19158 19163
all 19164
spec 125 449 4214
spec 19165 263 19166
spec 19154 448 19167
mp 1718 19168 4214
mp 1725 19169 17738
mp 12935 19144 19170
intro 19171
dne 19172
intro 19173
mp 1720 4214 19174
+ 274 448
= 19176 291
imp 13420 11828
imp 19178 89
imp 19179 89
imp 2691 19180
imp 19181 89
imp 19182 89
imp 10067 19183
imp 19184 89
imp 19185 89
imp 19177 19186
imp 19187 89
imp 19188 89
all 19189
imp 19190 89
imp 19191 89
all 19192
imp 19193 89
imp 19194 89
all 19195
imp 19196 89
spec 1809 112 4214
+ 529 263
= 19199 274
= 1714 2075
imp 19201 89
all 19202
imp 19203 89
+ 2080 529
= 17 19205
imp 19206 89
all 19207
imp 19208 89
imp 19209 89
imp 19204 19210
imp 19211 89
imp 19212 89
imp 2072 19213
imp 19214 89
imp 19215 89
imp 327 19216
imp 19217 89
imp 19218 89
all 19219
imp 19220 89
imp 19221 89
all 19222
imp 19223 89
imp 15512 89
imp 13050 19225
imp 19226 89
imp 19227 89
imp 2134 19228
imp 19229 89
imp 19230 89
imp 19224 19231
imp 19232 89
imp 19233 89
imp 19200 19234
imp 19235 89
imp 19236 89
all 19237
imp 19238 89
imp 19239 89
all 19240
imp 19241 89
spec 19195 17 4214
= 11262 529
= 10033 2109
imp 19245 89
all 19246
imp 19247 89
+ 2114 448
= 17 19249
imp 19250 89
all 19251
imp 19252 89
imp 19253 89
imp 19248 19254
imp 19255 89
imp 19256 89
imp 2107 19257
imp 19258 89
imp 19259 89
imp 327 19260
imp 19261 89
imp 19262 89
all 19263
imp 19264 89
imp 19265 89
all 19266
imp 19267 89
imp 15504 89
imp 13105 19269
imp 19270 89
imp 19271 89
imp 1689 19272
imp 19273 89
imp 19274 89
imp 19268 19275
imp 19276 89
imp 19277 89
imp 19244 19278
imp 19279 89
imp 19280 89
all 19281
imp 19282 89
spec 19240 5 4214
spec 19281 1 4214
mp 1654 4214 4214
mp 1689 4214 4214
mp 1713 4214 4214
mp 478 18019 4214
intro 19289
mp 481 19288 19290
intro 19291
mp 2326 19287 19292
intro 19293
mp 2329 19286 19294
intro 19295
mp 2332 19285 19296
intro 19297
mp 19283 19284 19298
intro 19299
mp 19242 19243 19300
intro 19301
mp 19197 19198 19302
intro 19303
intro 19304
mp 1812 19175 19305
intro 19306
intro 19307
intro 19308
intro 19309
intro 19310
intro 19311
gen 19312
gen 19313
gen 19314
gen 19315
gen 19316
gen 19317
gen 19318
mp 1827 19143 19319
intro 19320
imp 1965 89
all 19322
imp 19323 89
imp 1651 19324
all 19325
imp 1938 89
all 19327
imp 19328 89
ind 1651
spec 19327 51 4214
mp 1096 19331 4214
intro 19332
mp 19329 19330 19333
imp 13932 89
all 19335
imp 19336 89
spec 19335 58 4214
* 371 112
s 19339
+ 19340 1
= 19341 3387
imp 19342 89
all 19343
imp 19344 89
+ 3392 19339
= 17 19346
imp 19347 89
all 19348
imp 19349 89
imp 19350 89
imp 19345 19351
imp 19352 89
imp 19353 89
imp 13920 19354
imp 19355 89
imp 19356 89
imp 327 19357
imp 19358 89
imp 19359 89
all 19360
imp 19361 89
imp 19362 89
all 19363
imp 19364 89
imp 1999 19365
spec 1647 5 4214
spec 19366 1 19367
mp 1607 19368 4214
mp 1645 19338 19369
intro 19370
mp 19337 4214 19371
intro 19372
gen 19373
mp 1650 4214 19374
intro 19375
dne 19376
intro 19377
gen 19378
mp 19326 19334 19379
mp 1652 19321 19380
intro 19381
* 371 127
s 19383
+ 19384 1
= 19385 3387
imp 19386 89
all 19387
imp 19388 89
+ 3392 19383
= 17 19390
imp 19391 89
all 19392
imp 19393 89
imp 19394 89
imp 19389 19395
imp 19396 89
imp 19397 89
imp 13920 19398
imp 19399 89
imp 19400 89
imp 327 19401
imp 19402 89
imp 19403 89
all 19404
imp 19405 89
imp 19406 89
all 19407
imp 19408 89
* 449 263
s 19410
+ 19411 1
= 19412 4665
imp 19413 89
all 19414
imp 19415 89
+ 4670 19410
= 17 19417
imp 19418 89
all 19419
imp 19420 89
imp 19421 89
imp 19416 19422
imp 19423 89
imp 19424 89
imp 18169 19425
imp 19426 89
imp 19427 89
imp 327 19428
imp 19429 89
imp 19430 89
all 19431
imp 19432 89
imp 19433 89
all 19434
imp 19435 89
imp 18166 6045
all 19437
all 19438
imp 19439 89
imp 19424 19440
imp 19441 89
imp 19442 89
all 19443
imp 19444 89
imp 19445 89
all 19446
imp 6031 6077
all 19448
all 19449
imp 19450 89
imp 18237 19451
imp 19452 89
imp 19453 89
all 19454
imp 19455 89
imp 19456 89
all 19457
imp 19458 89
* 256 17
spec 1549 256 6114
spec 19459 19460 19461
* 1017 448
s 19463
+ 19464 1
= 19465 5269
imp 19466 89
all 19467
imp 19468 89
+ 5274 19463
= 17 19470
imp 19471 89
all 19472
imp 19473 89
imp 19474 89
imp 19469 19475
imp 19476 89
imp 19477 89
imp 18225 19478
imp 19479 89
imp 19480 89
imp 327 19481
imp 19482 89
imp 19483 89
all 19484
imp 19485 89
imp 19486 89
all 19487
imp 19488 89
* 275 529
s 19490
+ 19491 1
= 19492 6059
imp 19493 89
all 19494
imp 19495 89
+ 6064 19490
= 17 19497
imp 19498 89
all 19499
imp 19500 89
imp 19501 89
imp 19496 19502
imp 19503 89
imp 19504 89
imp 11627 19505
imp 19506 89
imp 19507 89
imp 327 19508
imp 19509 89
imp 19510 89
all 19511
imp 19512 89
imp 19513 89
all 19514
imp 19515 89
= 112 320
imp 19517 89
all 19518
imp 19519 89
imp 19520 89
imp 319 19521
imp 19522 89
= 263 359
imp 19524 89
all 19525
imp 19526 89
imp 19527 89
imp 357 19528
imp 19529 89
imp 18356 19530
imp 6031 19531
all 19532
all 19533
= 112 19470
imp 19535 89
all 19536
imp 19537 89
imp 19538 89
imp 19469 19539
imp 19540 89
imp 19541 89
imp 19534 19542
imp 19543 89
imp 19544 89
imp 19523 19545
imp 19546 89
imp 19547 89
all 19548
imp 19549 89
spec 19514 5 4214
spec 19548 1 4214
= 315 6278
imp 19553 89
all 19554
imp 19555 89
+ 6283 51
= 127 19557
imp 19558 89
all 19559
imp 19560 89
imp 19561 89
imp 19556 19562
imp 19563 89
= 231 449
imp 19565 89
all 19566
imp 19567 89
imp 6295 6330
spec 19438 0 4214
spec 19569 51 19570
spec 235 263 4214
mp 19568 19571 19572
mp 19564 19573 4214
mp 327 4214 19574
= 5 529
imp 19576 89
* 351 263
s 19578
= 350 19579
imp 19580 89
all 19581
imp 19582 89
* 1 19579
+ 19584 348
= 448 19585
imp 19586 89
all 19587
imp 19588 89
imp 19589 89
imp 19583 19590
imp 19591 89
= 11614 275
imp 19593 89
all 19594
imp 19595 89
= 6732 1662
imp 19597 89
all 19598
imp 19599 89
= 7 6357
imp 19601 89
all 19602
imp 19603 89
+ 6362 5
= 529 19605
imp 19606 89
all 19607
imp 19608 89
imp 19609 89
imp 19604 19610
imp 19611 89
= 7 684
imp 19613 89
all 19614
imp 19615 89
+ 689 5
= 263 19617
imp 19618 89
all 19619
imp 19620 89
imp 19621 89
imp 19616 19622
imp 19623 89
imp 19612 19624
imp 19600 19625
imp 1535 6044
imp 6076 19627
all 19628
spec 19629 6 4214
spec 19626 58 19630
= 6732 6
imp 19632 89
all 19633
imp 19634 89
imp 18515 19635
spec 175 6 4214
spec 19636 529 19637
mp 444 19638 4214
mp 19596 19631 19639
= 273 291
imp 19641 89
all 19642
imp 19643 89
= 18469 6357
imp 19645 89
all 19646
imp 19647 89
+ 6362 17952
= 529 19649
imp 19650 89
all 19651
imp 19652 89
imp 19653 89
imp 19648 19654
imp 19655 89
imp 9956 19656
imp 19644 19657
* 351 529
s 19659
= 350 19660
imp 19661 89
all 19662
imp 19663 89
* 1 19660
+ 19665 348
= 274 19666
imp 19667 89
all 19668
imp 19669 89
imp 19670 89
imp 19664 19671
imp 19672 89
imp 1535 19673
imp 982 19674
all 19675
spec 19676 5 4214
spec 19658 1 19677
mp 444 19678 4214
all 19629
imp 2509 1568
all 19681
all 19682
= 273 1662
imp 19684 89
all 19685
imp 19686 89
imp 1462 9956
imp 19687 19688
imp 19683 19689
* 168 291
s 19691
= 7 19692
imp 19693 89
all 19694
imp 19695 89
* 1 19692
+ 19697 5
= 540 19698
imp 19699 89
all 19700
imp 19701 89
imp 19702 89
imp 19696 19703
imp 19704 89
imp 19705 1535
imp 2179 19706
all 19707
all 19708
imp 6044 1535
imp 6076 19710
imp 19709 19711
all 19712
* 168 540
s 19714
= 7 19715
imp 19716 89
all 19717
imp 19718 89
* 1 19715
+ 19720 5
= 753 19721
imp 19722 89
all 19723
imp 19724 89
imp 19725 89
imp 19719 19726
imp 19727 89
imp 19728 1567
imp 1354 19729
all 19730
all 19731
imp 1369 1567
imp 1575 19733
imp 19732 19734
all 19735
all 19736
* 168 753
s 19738
= 7 19739
imp 19740 89
all 19741
imp 19742 89
* 1 19739
+ 19744 5
= 526 19745
imp 19746 89
all 19747
imp 19748 89
imp 19749 89
imp 19743 19750
imp 19751 89
= 540 1362
imp 19753 89
all 19754
imp 19755 89
imp 19756 89
imp 1360 19757
imp 19758 89
imp 19752 19759
imp 1354 19760
all 19761
all 19762
= 274 1481
imp 19764 89
all 19765
imp 19766 89
imp 19767 89
imp 1479 19768
imp 19769 89
imp 19770 19705
imp 1575 19771
imp 19763 19772
all 19773
all 19774
all 19775
* 168 526
s 19777
= 7 19778
imp 19779 89
all 19780
imp 19781 89
* 1 19778
+ 19783 5
= 299 19784
imp 19785 89
all 19786
imp 19787 89
imp 19788 89
imp 19782 19789
imp 19790 89
imp 19791 1369
imp 1354 19792
all 19793
all 19794
imp 1582 19728
imp 1575 19796
imp 19795 19797
all 19798
all 19799
all 19800
all 19801
= 764 1560
imp 19803 89
all 19804
imp 19805 89
imp 19806 89
imp 1558 19807
imp 19808 89
imp 19809 1369
imp 1354 19810
all 19811
all 19812
= 526 1362
imp 19814 89
all 19815
imp 19816 89
imp 19817 89
imp 1360 19818
imp 19819 89
imp 1582 19820
imp 1575 19821
imp 19813 19822
all 19823
all 19824
all 19825
all 19826
all 19827
spec 1591 263 4214
spec 19828 127 19829
spec 19802 112 19830
spec 19776 17 19831
spec 19737 1017 19832
spec 19713 5 19833
spec 19690 1 19834
mp 19680 19835 4214
mp 18166 19836 4214
mp 347 19837 4214
mp 6044 19679 19838
mp 19592 19640 19839
intro 19840
= 25 274
imp 19842 89
all 19843
imp 19844 89
imp 512 89
imp 19846 18515
imp 121 19847
spec 210 5 4214
spec 19848 529 19849
= 273 6
imp 19851 89
all 19852
imp 19853 89
imp 19854 121
spec 1127 5 4214
spec 19855 529 19856
mp 18166 19857 4214
mp 19845 19850 19858
mp 19577 19859 4214
mp 444 19841 19860
mp 366 4214 19861
intro 19862
* 6 17
s 19864
+ 19865 1
s 6
* 19867 127
s 19868
= 19866 19869
imp 19870 89
all 19871
imp 19872 89
* 1 19869
+ 19874 19864
= 263 19875
imp 19876 89
all 19877
imp 19878 89
imp 19879 89
imp 19873 19880
imp 19881 89
subst 12349 5 529 4214 12579
+ 1664 1
* 2513 127
s 19885
= 19884 19886
imp 19887 89
all 19888
imp 19889 89
* 1 19886
+ 19891 1663
= 263 19892
imp 19893 89
all 19894
imp 19895 89
imp 19896 89
imp 19890 19897
imp 19898 89
= 7 14093
imp 19900 89
all 19901
imp 19902 89
* 1 14093
+ 19904 5
= 127 19905
imp 19906 89
all 19907
imp 19908 89
imp 19909 89
imp 19903 19910
imp 19911 89
= 1714 14093
imp 19913 89
all 19914
imp 19915 89
+ 19904 529
= 127 19917
imp 19918 89
all 19919
imp 19920 89
imp 19921 89
imp 19916 19922
imp 19923 89
= 3291 14120
imp 19925 89
all 19926
imp 19927 89
* 1 14120
+ 19929 274
= 263 19930
imp 19931 89
all 19932
imp 19933 89
imp 19934 89
imp 19928 19935
imp 19936 89
= 7 14120
imp 19938 89
all 19939
imp 19940 89
+ 19929 5
= 263 19942
imp 19943 89
all 19944
imp 19945 89
imp 19946 89
imp 19941 19947
imp 19948 89
imp 19949 17809
imp 19937 19950
= 169 14147
imp 19952 89
all 19953
imp 19954 89
* 1 14147
+ 19956 17
= 448 19957
imp 19958 89
all 19959
imp 19960 89
imp 19961 89
imp 19955 19962
imp 19963 89
= 7 14147
imp 19965 89
all 19966
imp 19967 89
+ 19956 5
= 448 19969
imp 19970 89
all 19971
imp 19972 89
imp 19973 89
imp 19968 19974
imp 19975 89
imp 19976 104
imp 19964 19977
all 19978
imp 9956 104
imp 6355 19980
all 19981
all 19982
= 274 265
imp 19984 89
all 19985
imp 19986 89
imp 19987 89
imp 262 19988
imp 19989 89
= 274 1455
imp 19991 89
all 19992
imp 19993 89
imp 19994 89
imp 1454 19995
imp 19996 89
imp 19997 104
imp 19990 19998
all 19999
all 20000
all 20001
spec 1468 112 4214
spec 20002 17 20003
spec 19983 529 20004
spec 19979 448 20005
spec 19951 1 20006
* 275 263
s 20008
= 1714 20009
imp 20010 89
all 20011
imp 20012 89
* 1 20009
+ 20014 529
= 448 20015
imp 20016 89
all 20017
imp 20018 89
imp 20019 89
imp 20013 20020
imp 20021 89
* 1662 448
s 20023
= 7 20024
imp 20025 89
all 20026
imp 20027 89
* 1 20024
+ 20029 5
= 529 20030
imp 20031 89
all 20032
imp 20033 89
imp 20034 89
imp 20028 20035
imp 20036 89
imp 20037 19949
imp 7509 20038
spec 19629 529 4214
spec 20039 448 20040
mp 7505 20041 7544
mp 20022 20042 4214
mp 19924 20007 20043
= 169 1283
imp 20045 89
all 20046
imp 20047 89
* 1 1283
+ 20049 17
= 263 20050
imp 20051 89
all 20052
imp 20053 89
imp 20054 89
imp 20048 20055
imp 20056 89
subst 20057 5 529 4214 4214
mp 19912 20044 20058
subst 19899 448 1 20059 4214
subst 19882 529 5 19883 20060
mp 366 4214 20061
intro 20062
mp 19577 19863 20063
intro 20064
dne 20065
intro 20066
intro 20067
gen 20068
gen 20069
mp 18169 4214 20070
mp 19424 20071 4214
intro 20072
mp 19427 19575 20073
intro 20074
mp 19430 19552 20075
intro 20076
mp 19550 19551 20077
intro 20078
intro 20079
mp 19439 4214 4214
intro 20081
intro 20082
mp 19441 4214 20083
intro 20084
dne 20085
mp 19439 20080 20086
intro 20087
mp 19424 4214 4214
intro 20089
intro 20090
mp 19441 4214 20091
intro 20092
dne 20093
mp 19424 20088 20094
intro 20095
mp 19442 20096 4214
mp 19516 4214 20097
intro 20098
gen 20099
mp 19444 4214 20100
intro 20101
dne 20102
mp 19489 4214 20103
intro 20104
gen 20105
mp 19447 19462 20106
intro 20107
dne 20108
intro 20109
mp 1516 4214 4214
intro 20111
intro 20112
mp 1597 4214 20113
intro 20114
dne 20115
mp 1516 20110 20116
intro 20117
mp 1595 4214 4214
intro 20119
intro 20120
mp 1597 4214 20121
intro 20122
dne 20123
mp 1595 20118 20124
intro 20125
mp 1598 4214 4214
intro 20127
intro 20128
mp 1600 4214 20129
intro 20130
dne 20131
mp 1598 20126 20132
intro 20133
mp 1600 4214 18741
intro 20135
dne 20136
mp 327 20134 20137
intro 20138
mp 1601 20139 4214
mp 19436 4214 20140
intro 20141
gen 20142
mp 1603 4214 20143
intro 20144
dne 20145
mp 19409 4214 20146
intro 20147
gen 20148
mp 1606 4214 20149
intro 20150
dne 20151
intro 20152
gen 20153
gen 20154
mp 1648 19382 20155
intro 20156
= 7 6383
imp 20158 89
all 20159
imp 20160 89
+ 6388 5
= 274 20162
imp 20163 89
all 20164
imp 20165 89
imp 20166 89
imp 20161 20167
imp 20168 89
imp 20169 89
all 20170
imp 1567 89
all 20172
imp 20173 89
= 540 340
imp 20175 89
all 20176
imp 20177 89
imp 20178 89
imp 338 20179
imp 20180 89
imp 20181 89
all 20182
imp 20183 89
all 20184
spec 1194 448 4214
spec 20185 263 20186
spec 20174 5 20187
* 410 274
s 20189
= 7 20190
imp 20191 89
all 20192
imp 20193 89
* 1 20190
+ 20195 5
= 291 20196
imp 20197 89
all 20198
imp 20199 89
imp 20200 89
imp 20194 20201
imp 20202 89
* 410 448
s 20204
= 169 20205
imp 20206 89
all 20207
imp 20208 89
* 1 20205
+ 20210 17
= 529 20211
imp 20212 89
all 20213
imp 20214 89
imp 20215 89
imp 20209 20216
imp 20217 89
= 7 20205
imp 20219 89
all 20220
imp 20221 89
+ 20210 5
= 529 20223
imp 20224 89
all 20225
imp 20226 89
imp 20227 89
imp 20222 20228
imp 20229 89
imp 20230 104
imp 20218 20231
* 371 529
s 20233
= 169 20234
imp 20235 89
all 20236
imp 20237 89
* 1 20234
+ 20239 17
= 274 20240
imp 20241 89
all 20242
imp 20243 89
imp 20244 89
imp 20238 20245
imp 20246 89
= 7 20234
imp 20248 89
all 20249
imp 20250 89
+ 20239 5
= 274 20252
imp 20253 89
all 20254
imp 20255 89
imp 20256 89
imp 20251 20257
imp 20258 89
imp 20259 104
imp 20247 20260
all 20261
* 256 274
s 20263
= 169 20264
imp 20265 89
all 20266
imp 20267 89
* 1 20264
+ 20269 17
= 291 20270
imp 20271 89
all 20272
imp 20273 89
imp 20274 89
imp 20268 20275
imp 20276 89
= 7 20264
imp 20278 89
all 20279
imp 20280 89
+ 20269 5
= 291 20282
imp 20283 89
all 20284
imp 20285 89
imp 20286 89
imp 20281 20287
imp 20288 89
imp 20289 104
imp 20277 20290
all 20291
all 20292
= 540 265
imp 20294 89
all 20295
imp 20296 89
imp 20297 89
imp 262 20298
imp 20299 89
= 540 1455
imp 20301 89
all 20302
imp 20303 89
imp 20304 89
imp 1454 20305
imp 20306 89
imp 20307 104
imp 20300 20308
all 20309
all 20310
all 20311
spec 1468 263 4214
spec 20312 127 20313
spec 20293 17 20314
spec 20262 1 20315
spec 20232 5 20316
imp 20203 20230
imp 2173 20318
imp 1520 19706
all 20320
spec 20321 17 4214
spec 20319 1 20322
mp 2503 20323 4214
mp 20169 20324 4214
mp 18468 20317 20325
mp 6870 20326 4214
subst 20203 1 5 20327 4214
mp 6396 4214 20328
intro 20329
gen 20330
mp 20171 20188 20331
intro 20332
dne 20333
intro 20334
intro 20335
intro 20336
gen 20337
gen 20338
gen 20339
gen 20340
gen 20341
gen 20342
gen 20343
mp 1592 20157 20344
intro 20345
imp 1222 1143
imp 1104 20347
all 20348
+ 263 17
+ 20350 1
= 20351 5
imp 20352 89
all 20353
imp 20354 89
imp 20355 89
imp 20349 20356
imp 20357 89
imp 20358 89
imp 1104 20359
imp 20360 89
imp 20361 89
all 20362
+ 2363 1
= 20364 5
imp 20365 89
all 20366
imp 20367 89
imp 20368 89
imp 1146 20369
imp 20370 89
imp 20371 89
imp 1104 20372
imp 20373 89
imp 20374 89
all 20375
imp 20376 89
spec 1156 113 4214
spec 20377 5 20378
imp 1567 347
imp 1969 20380
all 20381
all 20382
imp 20383 89
imp 2022 20384
imp 20385 89
imp 20386 89
all 20387
imp 20388 89
imp 20389 89
all 20390
imp 20391 89
imp 1535 1488
imp 1520 20393
all 20394
all 20395
imp 20396 89
all 20397
= 2661 5
imp 20399 89
all 20400
imp 20401 89
imp 11738 1143
imp 1104 20403
all 20404
= 1721 5
imp 20406 89
all 20407
imp 20408 89
imp 1567 1488
imp 1969 20410
all 20411
all 20412
imp 20413 89
all 20414
imp 20415 89
imp 20409 20416
imp 20405 20417
imp 1104 20418
imp 19705 1488
imp 1354 20420
all 20421
all 20422
imp 20423 89
all 20424
imp 20425 89
imp 19148 20426
imp 1146 20427
imp 1104 20428
all 20429
= 753 1362
imp 20431 89
all 20432
imp 20433 89
imp 20434 89
imp 1360 20435
imp 20436 89
imp 20437 1488
imp 1354 20438
all 20439
all 20440
imp 20441 89
all 20442
imp 20443 89
imp 18511 20444
imp 1146 20445
imp 1104 20446
all 20447
all 20448
spec 1501 127 4214
spec 20449 112 20450
spec 20430 17 20451
spec 20419 1 20452
mp 1104 20453 4214
mp 20349 20454 4214
= 2661 20350
imp 20456 89
all 20457
imp 20458 89
= 1721 2363
imp 20460 89
all 20461
imp 20462 89
imp 20368 20409
imp 20463 20464
= 535 17
imp 20466 89
all 20467
imp 20468 89
imp 108 19148
imp 20469 20470
all 20471
spec 125 127 4214
spec 20472 15390 20473
spec 20465 1 20474
= 15390 15390
spec 20457 5 4214
refl 15390
law 20478
mp 20476 20477 20479
intro 20480
mp 20459 20475 20481
mp 20355 20482 4214
mp 20402 20455 20483
imp 19705 347
imp 444 20485
all 20486
all 20487
imp 20488 89
imp 4871 20489
imp 20490 89
imp 20491 89
all 20492
imp 20493 89
imp 20494 89
all 20495
imp 20496 89
= 411 19340
imp 20498 89
all 20499
imp 20500 89
* 1 19340
+ 20502 127
= 5 20503
imp 20504 89
all 20505
imp 20506 89
imp 20507 89
imp 20501 20508
imp 20509 89
= 127 6037
imp 20511 89
all 20512
imp 20513 89
imp 20514 89
imp 6035 20515
imp 20516 89
= 112 6037
imp 20518 89
all 20519
imp 20520 89
imp 20521 89
imp 6035 20522
imp 20523 89
imp 20517 20524
imp 1969 20525
all 20526
all 20527
imp 20528 89
imp 20510 20529
imp 20530 89
imp 20531 89
all 20532
imp 11738 1274
imp 1104 20534
all 20535
= 8 448
imp 20537 89
all 20538
imp 20539 89
imp 20540 1340
imp 1104 20541
all 20542
* 449 127
s 20544
= 169 20545
imp 20546 89
all 20547
imp 20548 89
* 1 20545
+ 20550 17
= 5 20551
imp 20552 89
all 20553
imp 20554 89
imp 20555 89
imp 20549 20556
imp 20557 89
= 263 1362
imp 20559 89
all 20560
imp 20561 89
imp 20562 89
imp 1360 20563
imp 20564 89
imp 20565 1376
imp 444 20566
all 20567
all 20568
imp 20569 89
imp 20558 20570
imp 20571 89
imp 20572 89
all 20573
imp 20574 89
imp 1139 20575
imp 20543 20576
imp 1336 20577
imp 1139 1226
imp 1104 20579
all 20580
= 5 6863
imp 20582 89
all 20583
imp 20584 89
imp 20585 89
imp 6861 20586
imp 20587 89
= 448 1528
imp 20589 89
all 20590
imp 20591 89
imp 20592 89
imp 1526 20593
imp 20594 89
= 112 1528
imp 20596 89
all 20597
imp 20598 89
imp 20599 89
imp 1526 20600
imp 20601 89
imp 20595 20602
imp 1354 20603
all 20604
all 20605
imp 20606 89
imp 20588 20607
imp 20608 89
imp 20609 89
all 20610
imp 20611 89
imp 1222 20612
imp 20581 20613
imp 1218 20614
all 20615
spec 1392 1 4214
spec 1391 5 20617
spec 20616 112 20618
spec 20578 17 20619
mp 1100 20620 4214
mp 20536 20621 4214
= 20364 17
imp 20623 89
all 20624
imp 20625 89
= 113 2363
imp 20627 89
all 20628
imp 20629 89
= 128 11894
imp 20631 89
all 20632
imp 20633 89
+ 11894 1
= 20635 5
imp 20636 89
all 20637
imp 20638 89
imp 20639 1473
imp 20634 20640
= 2661 17
imp 20642 89
all 20643
imp 20644 89
imp 108 20402
imp 20645 20646
all 20647
spec 125 17 4214
spec 20648 20350 20649
spec 20641 5 20650
+ 17 263
= 20652 20350
spec 20628 263 4214
+ 1 112
= 113 20655
spec 15 17 4214
spec 20656 263 20657
mp 20653 20654 20658
intro 20659
mp 20630 20651 20660
mp 20626 20661 4214
mp 117 20622 20662
= 10033 1019
imp 20664 89
all 20665
imp 20666 89
+ 1024 448
= 17 20668
imp 20669 89
all 20670
imp 20671 89
imp 20672 89
imp 20667 20673
imp 20674 89
imp 19728 347
imp 1013 20676
all 20677
all 20678
imp 20679 89
imp 20675 20680
imp 20681 89
imp 20682 89
all 20683
imp 20684 89
imp 20685 89
all 20686
imp 20687 89
spec 20686 1 4214
imp 1567 20524
imp 1969 20690
all 20691
all 20692
imp 20693 89
imp 20510 20694
imp 20695 89
spec 20492 17 4214
mp 20510 4214 4214
= 263 9949
imp 20699 89
all 20700
imp 20701 89
imp 20702 89
imp 9948 20703
imp 20704 89
= 127 9949
imp 20706 89
all 20707
imp 20708 89
imp 20709 89
imp 9948 20710
imp 20711 89
imp 20705 20712
imp 11491 20713
= 263 1528
imp 20715 89
all 20716
imp 20717 89
imp 20718 89
imp 1526 20719
imp 20720 89
imp 20595 20721
imp 1013 20722
all 20723
spec 20724 5 4214
spec 20714 1 20725
mp 1969 20726 4214
* 256 291
s 20728
= 7 20729
imp 20730 89
all 20731
imp 20732 89
* 1 20729
+ 20734 5
= 540 20735
imp 20736 89
all 20737
imp 20738 89
imp 20739 89
imp 20733 20740
imp 20741 89
imp 20742 20705
imp 11491 20743
imp 19728 20595
imp 1013 20745
all 20746
spec 20747 5 4214
spec 20744 1 20748
mp 1969 20749 4214
mp 1567 20750 4214
mp 20517 20727 20751
intro 20752
intro 20753
gen 20754
gen 20755
mp 20693 20698 20756
intro 20757
mp 20696 20697 20758
intro 20759
mp 20494 20689 20760
intro 20761
intro 20762
mp 20528 4214 4214
intro 20764
intro 20765
mp 20530 4214 20766
intro 20767
dne 20768
mp 20528 20763 20769
intro 20770
intro 20698
intro 20772
mp 20530 4214 20773
intro 20774
dne 20775
mp 20510 20771 20776
intro 20777
mp 20531 20778 4214
mp 20688 4214 20779
intro 20780
gen 20781
mp 20533 20663 20782
intro 20783
dne 20784
mp 20497 4214 20785
intro 20786
gen 20787
mp 20398 20484 20788
intro 20789
dne 20790
intro 20791
mp 20355 4214 4214
intro 20793
intro 20794
mp 20357 4214 20795
intro 20796
dne 20797
mp 20355 20792 20798
intro 20799
mp 20349 4214 4214
intro 20801
intro 20802
mp 20357 4214 20803
intro 20804
dne 20805
mp 20349 20800 20806
intro 20807
mp 20358 4214 4214
intro 20809
intro 20810
mp 20360 4214 20811
intro 20812
dne 20813
mp 20358 20808 20814
intro 20815
mp 1104 4214 4214
intro 20817
intro 20818
mp 20360 4214 20819
intro 20820
dne 20821
mp 1104 20816 20822
intro 20823
mp 20361 20824 4214
mp 20392 4214 20825
intro 20826
gen 20827
mp 20363 20379 20828
intro 20829
dne 20830
gen 20831
gen 20832
gen 20833
gen 20834
mp 1552 20346 20835
intro 20836
= 169 127
imp 20838 89
all 20839
imp 20840 89
imp 1535 20524
imp 20841 20842
all 20843
all 20844
imp 20845 89
all 20846
imp 20847 89
imp 1139 20848
all 20849
spec 20849 5 4214
spec 92 5 4214
mp 12749 20851 20852
intro 20853
= 169 410
imp 20855 89
all 20856
imp 20857 89
imp 20858 20842
all 20859
all 20860
imp 20861 89
all 20862
imp 20863 89
imp 1281 20864
imp 20849 20865
all 20866
imp 1081 1489
all 20868
all 20869
imp 20870 89
all 20871
imp 20872 89
imp 18890 20873
ind 20849
= 0 340
imp 20876 89
all 20877
imp 20878 89
imp 20879 89
imp 338 20880
imp 20881 89
imp 6044 20882
imp 1081 20883
all 20884
all 20885
spec 20871 0 4214
spec 181 5 4214
imp 97 18515
imp 18923 20889
spec 18520 0 18521
spec 20890 5 20891
mp 1081 20892 4214
spec 97 5 4214
mp 18890 20893 20894
mp 12744 20888 20895
intro 20896
dne 20897
intro 20898
intro 20899
gen 20900
gen 20901
mp 20886 20887 20902
intro 20903
intro 20904
mp 20874 20875 20905
mp 1139 4214 4214
= 169 371
imp 20908 89
all 20909
imp 20910 89
imp 1567 1376
imp 20911 20912
all 20913
all 20914
imp 20915 89
all 20916
imp 20917 89
imp 19705 20602
imp 1611 20919
all 20920
all 20921
imp 20922 89
all 20923
imp 20924 89
= 5 6434
imp 20926 89
all 20927
imp 20928 89
imp 20929 89
imp 6432 20930
imp 20931 89
imp 20721 20602
imp 1520 20933
all 20934
all 20935
imp 20936 89
imp 20932 20937
imp 20938 89
imp 20939 89
all 20940
= 231 263
imp 20942 89
all 20943
imp 20944 89
= 59 448
imp 20946 89
all 20947
imp 20948 89
imp 11738 20949
imp 1104 20950
all 20951
= 5 6553
imp 20953 89
all 20954
imp 20955 89
imp 20956 89
imp 6551 20957
imp 20958 89
= 448 1560
imp 20960 89
all 20961
imp 20962 89
imp 20963 89
imp 1558 20964
imp 20965 89
= 112 1560
imp 20967 89
all 20968
imp 20969 89
imp 20970 89
imp 1558 20971
imp 20972 89
imp 20966 20973
imp 1969 20974
all 20975
all 20976
imp 20977 89
imp 20959 20978
imp 20979 89
imp 20980 89
all 20981
imp 20982 89
imp 11738 20983
imp 20952 20984
imp 20945 20985
= 231 448
imp 20987 89
all 20988
imp 20989 89
= 59 529
imp 20991 89
all 20992
imp 20993 89
imp 1139 20994
imp 1104 20995
all 20996
= 5 6389
imp 20998 89
all 20999
imp 21000 89
imp 21001 89
imp 6387 21002
imp 21003 89
= 529 19698
imp 21005 89
all 21006
imp 21007 89
imp 21008 89
imp 19696 21009
imp 21010 89
= 112 19698
imp 21012 89
all 21013
imp 21014 89
imp 21015 89
imp 19696 21016
imp 21017 89
imp 21011 21018
imp 1354 21019
all 21020
all 21021
imp 21022 89
imp 21004 21023
imp 21024 89
imp 21025 89
all 21026
imp 21027 89
imp 20540 21028
imp 20997 21029
imp 20990 21030
all 21031
= 274 1362
imp 21033 89
all 21034
imp 21035 89
imp 21036 89
imp 1360 21037
imp 21038 89
imp 21039 1376
imp 1354 21040
all 21041
all 21042
imp 21043 89
imp 1350 21044
imp 21045 89
imp 21046 89
all 21047
imp 21048 89
imp 1139 21049
imp 1343 21050
imp 1336 21051
all 21052
all 21053
spec 1392 5 4214
spec 21054 112 21055
spec 21032 17 21056
spec 20986 1 21057
mp 1218 21058 4214
= 8 529
imp 21060 89
all 21061
imp 21062 89
imp 21063 20949
imp 1104 21064
spec 21065 1 4214
mp 1104 21066 4214
imp 20402 108
imp 10898 21068
spec 125 1 4214
spec 124 112 21070
spec 21069 263 21071
mp 1222 21072 4214
mp 10485 21073 4214
mp 20540 21067 21074
intro 21075
intro 21076
gen 21077
mp 1229 21059 21078
= 535 127
imp 21080 89
all 21081
imp 21082 89
imp 18511 108
imp 19845 21084
spec 124 448 21070
spec 21085 112 21086
imp 2949 6847
= 8 291
imp 21089 89
all 21090
imp 21091 89
imp 1567 21092
all 21093
= 8 540
imp 21095 89
all 21096
imp 21097 89
imp 20181 21098
all 21099
all 21100
spec 1397 448 4214
spec 21101 263 21102
spec 21094 17 21103
spec 21088 1 21104
mp 9956 21105 4214
mp 21063 21087 21106
mp 21083 21107 4214
mp 1222 21079 21108
imp 19728 20973
imp 13917 21110
all 21111
all 21112
imp 21113 89
all 21114
imp 21115 89
spec 21114 1 4214
= 5 263
imp 21118 89
= 273 529
imp 21120 89
all 21121
imp 21122 89
= 448 20282
imp 21124 89
all 21125
imp 21126 89
imp 21127 89
imp 20281 21128
imp 21129 89
= 127 20282
imp 21131 89
all 21132
imp 21133 89
imp 21134 89
imp 20281 21135
imp 21136 89
imp 21130 21137
imp 21123 21138
= 263 19698
imp 21140 89
all 21141
imp 21142 89
imp 21143 89
imp 19696 21144
imp 21145 89
imp 21011 21146
imp 444 21147
all 21148
spec 21149 5 4214
spec 21139 1 21150
mp 1520 21151 4214
* 256 540
s 21153
= 7 21154
imp 21155 89
all 21156
imp 21157 89
* 1 21154
+ 21159 5
= 753 21160
imp 21161 89
all 21162
imp 21163 89
imp 21164 89
imp 21158 21165
imp 21166 89
imp 21167 21130
imp 21123 21168
imp 19752 21011
imp 444 21170
all 21171
spec 21172 5 4214
spec 21169 1 21173
mp 1520 21174 4214
mp 19705 21175 4214
mp 20721 21152 21176
intro 21177
spec 19848 263 19849
spec 19855 263 19856
mp 1611 21180 4214
mp 11000 21179 21181
mp 21119 21182 4214
mp 1520 21178 21183
mp 20602 4214 21184
intro 21185
* 6 274
s 21187
= 169 21188
imp 21189 89
all 21190
imp 21191 89
* 1 21188
+ 21193 17
= 127 21194
imp 21195 89
all 21196
imp 21197 89
imp 21198 89
imp 21192 21199
imp 21200 89
subst 12349 5 263 4214 12579
* 1017 274
s 21203
= 7 21204
imp 21205 89
all 21206
imp 21207 89
* 1 21204
+ 21209 5
= 127 21210
imp 21211 89
all 21212
imp 21213 89
imp 21214 89
imp 21208 21215
imp 21216 89
= 411 8444
imp 21218 89
all 21219
imp 21220 89
+ 8449 127
= 540 21222
imp 21223 89
all 21224
imp 21225 89
imp 21226 89
imp 21221 21227
imp 21228 89
= 372 8645
imp 21230 89
all 21231
imp 21232 89
+ 8650 263
= 753 21234
imp 21235 89
all 21236
imp 21237 89
imp 21238 89
imp 21233 21239
imp 21240 89
imp 8658 13142
imp 21241 21242
* 275 753
s 21244
= 169 21245
imp 21246 89
all 21247
imp 21248 89
* 1 21245
+ 21250 17
= 526 21251
imp 21252 89
all 21253
imp 21254 89
imp 21255 89
imp 21249 21256
imp 21257 89
= 7 21245
imp 21259 89
all 21260
imp 21261 89
+ 21250 5
= 526 21263
imp 21264 89
all 21265
imp 21266 89
imp 21267 89
imp 21262 21268
imp 21269 89
imp 21270 104
imp 21258 21271
all 21272
* 256 526
s 21274
= 169 21275
imp 21276 89
all 21277
imp 21278 89
* 1 21275
+ 21280 17
= 299 21281
imp 21282 89
all 21283
imp 21284 89
imp 21285 89
imp 21279 21286
imp 21287 89
= 7 21275
imp 21289 89
all 21290
imp 21291 89
+ 21280 5
= 299 21293
imp 21294 89
all 21295
imp 21296 89
imp 21297 89
imp 21292 21298
imp 21299 89
imp 21300 104
imp 21288 21301
all 21302
all 21303
= 764 265
imp 21305 89
all 21306
imp 21307 89
imp 21308 89
imp 262 21309
imp 21310 89
= 764 1455
imp 21312 89
all 21313
imp 21314 89
imp 21315 89
imp 1454 21316
imp 21317 89
imp 21318 104
imp 21311 21319
all 21320
all 21321
all 21322
spec 1468 291 4214
spec 21323 274 21324
spec 21304 263 21325
spec 21273 112 21326
spec 21243 1 21327
mp 21229 21328 4214
mp 8457 21329 4214
subst 21217 112 1 21330 4214
intro 21331
* 6 540
s 21333
= 169 21334
imp 21335 89
all 21336
imp 21337 89
* 1 21334
+ 21339 17
= 753 21340
imp 21341 89
all 21342
imp 21343 89
imp 21344 89
imp 21338 21345
imp 21346 89
subst 17837 263 5 21202 17886
subst 21347 5 263 21348 4214
mp 8457 21332 21349
subst 21201 263 5 21202 21350
mp 20602 4214 21351
intro 21352
mp 21119 21186 21353
intro 21354
dne 21355
intro 21356
intro 21357
gen 21358
gen 21359
mp 20922 21117 21360
intro 21361
intro 21362
mp 20936 4214 4214
intro 21364
intro 21365
mp 20938 4214 21366
intro 21367
dne 21368
mp 20936 21363 21369
intro 21370
mp 20932 4214 4214
intro 21372
intro 21373
mp 20938 4214 21374
intro 21375
dne 21376
mp 20932 21371 21377
intro 21378
mp 20939 21379 4214
mp 21116 4214 21380
intro 21381
gen 21382
mp 20941 21109 21383
intro 21384
dne 21385
mp 20925 4214 21386
intro 21387
gen 21388
mp 9958 9975 21389
intro 21390
dne 21391
mp 20918 4214 21392
intro 21393
gen 21394
mp 20847 20907 21395
intro 21396
dne 21397
intro 21398
= 25 168
imp 21400 89
all 21401
imp 21402 89
imp 186 108
imp 21403 21404
spec 124 193 21070
spec 21405 17 21406
spec 102 1 4214
mp 102 21407 21408
mp 1281 21409 4214
mp 1139 21399 21410
intro 21411
intro 21412
gen 21413
mp 20867 20906 21414
mp 20850 20854 21415
intro 21416
intro 21417
intro 21418
gen 21419
gen 21420
gen 21421
gen 21422
mp 1502 20837 21423
intro 21424
+ 1313 5
= 21426 263
imp 21427 89
all 21428
imp 21429 89
imp 21430 89
imp 1454 21431
imp 21432 89
+ 1313 17
= 21434 263
imp 21435 89
all 21436
imp 21437 89
imp 21438 89
imp 262 21439
imp 21440 89
* 6428 1
+ 21442 112
= 21443 448
imp 21444 89
all 21445
imp 21446 89
imp 21447 89
imp 6668 21448
imp 21449 89
+ 21442 5
= 21451 448
imp 21452 89
all 21453
imp 21454 89
imp 21455 89
imp 6713 21456
imp 21457 89
imp 21458 512
imp 21450 21459
* 6547 1
+ 21461 17
= 21462 529
imp 21463 89
all 21464
imp 21465 89
imp 21466 89
imp 6551 21467
imp 21468 89
= 7 6547
imp 21470 89
all 21471
imp 21472 89
+ 21461 5
= 21474 529
imp 21475 89
all 21476
imp 21477 89
imp 21478 89
imp 21473 21479
imp 21480 89
imp 21481 104
imp 21469 21482
all 21483
= 1425 274
imp 21485 89
all 21486
imp 21487 89
imp 21488 89
imp 1424 21489
imp 21490 89
= 1163 274
imp 21492 89
all 21493
imp 21494 89
imp 21495 89
imp 1161 21496
imp 21497 89
imp 21498 104
imp 21491 21499
all 21500
all 21501
spec 1444 127 4214
spec 21502 333 21503
spec 21484 5 21504
spec 21460 1 21505
imp 6721 21458
* 1356 1
+ 21508 5
= 21509 529
imp 21510 89
all 21511
imp 21512 89
imp 21513 89
imp 1360 21514
imp 21515 89
imp 1369 21516
all 21517
= 274 340
imp 21519 89
all 21520
imp 21521 89
imp 21522 89
imp 338 21523
imp 21524 89
= 1177 274
imp 21526 89
all 21527
imp 21528 89
imp 21529 89
imp 338 21530
imp 21531 89
imp 21525 21532
all 21533
all 21534
spec 1449 127 4214
spec 21535 112 21536
spec 21518 17 21537
spec 21507 5 21538
mp 272 21539 4214
mp 21441 21506 21540
spec 21507 1 21538
mp 1462 21542 4214
mp 21433 21541 21543
intro 21544
intro 21545
gen 21546
gen 21547
gen 21548
gen 21549
gen 21550
mp 1469 21425 21551
intro 21552
mp 338 4214 4214
intro 21554
intro 21555
mp 346 4214 21556
intro 21557
dne 21558
mp 338 4214 21559
mp 344 4214 4214
intro 21561
intro 21562
mp 346 4214 21563
intro 21564
dne 21565
spec 21436 1 4214
* 258 5
+ 21568 17
= 21569 1
subst 17890 127 340 4214 18005
= 21569 42
= 1313 264
spec 66 334 4214
spec 21573 1 21574
refl 1177
law 21576
subst 21572 1176 339 21575 21577
subst 21570 340 127 21571 21578
mp 1178 21567 21579
intro 21580
mp 21438 4214 21581
intro 21582
gen 21583
mp 343 21566 21584
intro 21585
dne 21586
mp 1181 21560 21587
intro 21588
intro 21589
gen 21590
gen 21591
gen 21592
gen 21593
mp 1450 21553 21594
intro 21595
imp 1411 89
all 21597
+ 1406 17
= 1407 21599
= 17981 20655
imp 21601 13054
spec 17989 17 17990
spec 21602 1406 21603
+ 15232 127
= 21605 1
+ 14087 112
+ 15232 112
= 21607 21608
imp 1139 512
imp 121 21610
spec 214 5 4214
spec 21611 1 21612
= 273 371
imp 21614 89
all 21615
imp 21616 89
+ 1973 112
= 21618 448
+ 14087 127
= 21620 448
imp 21621 204
imp 21619 21622
imp 11260 21623
+ 450 127
= 21625 529
+ 15633 263
= 21627 529
imp 21628 204
imp 21626 21629
imp 11388 21630
all 21631
= 10033 275
imp 21633 89
all 21634
imp 21635 89
+ 1018 263
= 21637 274
+ 15473 17
= 21639 274
imp 21640 204
imp 21638 21641
imp 21636 21642
all 21643
all 21644
+ 276 112
= 21646 291
* 275 1
+ 21648 17
= 21649 291
imp 21650 204
imp 21647 21651
imp 12245 21652
all 21653
all 21654
all 21655
= 1407 540
= 1410 540
imp 21658 204
imp 21657 21659
imp 1405 21660
all 21661
all 21662
all 21663
all 21664
spec 1419 263 4214
spec 21665 127 21666
spec 21656 17 21667
spec 21645 112 21668
spec 21632 1 21669
spec 21624 5 21670
mp 21617 21671 4214
mp 1411 21672 4214
mp 1408 21673 4214
mp 108 21613 21674
= 21605 448
= 21607 448
imp 21677 1139
imp 21676 21678
imp 11892 21679
+ 450 263
= 21681 529
+ 15633 127
= 21683 529
imp 21684 204
imp 21682 21685
imp 12018 21686
all 21687
+ 1018 448
= 21689 274
imp 21690 21641
imp 12142 21691
all 21692
all 21693
spec 21656 112 21667
spec 21694 17 21695
spec 21688 5 21696
spec 21680 1 21697
mp 1405 21698 4214
mp 1408 21699 4214
mp 1411 21700 4214
mp 204 21675 21701
subst 12349 5 1 21702 12579
subst 6898 1 5 21703 6900
refl 21599
law 21705
subst 21609 5 1 21704 21706
= 1 21618
refl 1410
law 21709
subst 21708 1410 263 4214 21710
subst 17874 1410 21599 21707 21711
subst 21606 263 21599 21712 4214
mp 21600 21604 21713
mp 11721 4214 21714
intro 21715
gen 21716
mp 21598 4214 21717
intro 21718
dne 21719
mp 37 4214 21720
intro 21721
gen 21722
mp 1428 4214 21723
intro 21724
dne 21725
intro 21726
mp 1436 4214 4214
intro 21728
intro 21729
mp 1438 4214 21730
intro 21731
dne 21732
mp 1436 21727 21733
intro 21734
mp 1161 4214 4214
intro 21736
intro 21737
mp 1438 4214 21738
intro 21739
dne 21740
mp 1161 21735 21741
intro 21742
mp 1439 21743 4214
intro 21744
mp 1429 4214 4214
intro 21746
intro 21747
mp 1431 4214 21748
intro 21749
dne 21750
mp 1429 21745 21751
intro 21752
mp 1424 4214 4214
intro 21754
intro 21755
mp 1431 4214 21756
intro 21757
dne 21758
mp 1424 21753 21759
intro 21760
mp 1432 21761 4214
intro 21762
intro 21763
gen 21764
gen 21765
gen 21766
gen 21767
mp 1445 21596 21768
intro 21769
s 21605
+ 21771 1
= 21772 21605
imp 21773 89
all 21774
imp 21775 89
spec 181 1407 4214
+ 21618 1
= 21778 21605
imp 21779 89
all 21780
imp 21781 89
= 21772 21618
imp 21783 89
all 21784
imp 21785 89
+ 15235 263
s 21787
+ 21788 1
+ 15231 127
= 21789 21790
imp 21791 89
all 21792
imp 21793 89
+ 21790 1
= 21795 5
imp 21796 89
all 21797
imp 21798 89
= 21789 5
imp 21800 89
all 21801
imp 21802 89
imp 21799 21803
imp 21794 21804
* 1017 127
+ 21806 448
s 21807
+ 21808 1
= 21809 17
imp 21810 89
all 21811
imp 21812 89
= 21809 5
imp 21814 89
all 21815
imp 21816 89
imp 108 21817
imp 21813 21818
all 21819
s 1407
spec 125 21821 4214
spec 21820 1410 21822
spec 21805 1407 21823
+ 15232 371
+ 21825 1
= 21826 21618
imp 21827 89
all 21828
imp 21829 89
= 21772 21825
imp 21831 89
all 21832
imp 21833 89
+ 15235 449
= 21789 21835
imp 21836 89
all 21837
imp 21838 89
+ 21835 1
= 21840 5
imp 21841 89
all 21842
imp 21843 89
imp 21844 21803
imp 21839 21845
+ 1406 410
spec 21820 21847 21822
spec 21846 1410 21848
+ 15232 410
+ 21850 1
= 21851 21825
imp 21852 89
all 21853
imp 21854 89
= 21772 21850
imp 21856 89
all 21857
imp 21858 89
+ 15235 371
= 21789 21860
imp 21861 89
all 21862
imp 21863 89
+ 21860 1
= 21865 5
imp 21866 89
all 21867
imp 21868 89
imp 21869 21803
imp 21864 21870
+ 1406 256
spec 21820 21872 21822
spec 21871 21847 21873
= 21821 21872
= 21771 1
imp 21876 21803
spec 110 21821 4214
spec 21877 21872 21878
= 1 21850
addS 1406 112
law 21881
refl 21872
law 21883
subst 21880 21872 21821 21882 21884
mp 21875 21879 21885
mp 21859 21874 21886
+ 15232 1
= 21888 15232
imp 21889 89
all 21890
imp 21891 89
+ 15235 1
= 21893 15235
imp 21894 89
all 21895
imp 21896 89
+ 15235 5
= 21865 21898
imp 21899 89
all 21900
imp 21901 89
imp 11733 21902
imp 21897 21903
+ 21806 1
= 21905 21806
imp 21906 89
all 21907
imp 21908 89
+ 21806 17
+ 21910 1
+ 21806 5
= 21911 21912
imp 21913 89
all 21914
imp 21915 89
imp 108 21916
imp 21909 21917
all 21918
+ 20008 1
= 21920 112
imp 21921 89
all 21922
imp 21923 89
+ 20008 17
+ 21925 1
= 21926 135
imp 21927 89
all 21928
imp 21929 89
imp 108 21930
imp 21924 21931
all 21932
all 21933
spec 144 1406 4214
spec 21934 1406 21935
spec 21919 256 21936
spec 21904 410 21937
spec 92 1406 4214
mp 21892 21938 21939
mp 1405 21940 4214
mp 21855 21887 21941
mp 21834 21849 21942
+ 1973 1
= 21944 21618
imp 21945 89
all 21946
imp 21947 89
= 21826 1973
imp 21949 89
all 21950
imp 21951 89
= 21840 15231
imp 21953 89
all 21954
imp 21955 89
+ 15231 1
= 21957 5
imp 21958 89
all 21959
imp 21960 89
imp 21961 21844
imp 21956 21962
+ 21806 1017
+ 21964 1
= 21965 17
imp 21966 89
all 21967
imp 21968 89
= 21965 5
imp 21970 89
all 21971
imp 21972 89
imp 108 21973
imp 21969 21974
all 21975
spec 125 21847 4214
spec 21976 1409 21977
spec 21963 1410 21978
* 371 168
+ 21980 1
= 21981 1973
imp 21982 89
all 21983
imp 21984 89
= 21826 21980
imp 21986 89
all 21987
imp 21988 89
* 449 256
= 21840 21990
imp 21991 89
all 21992
imp 21993 89
+ 21990 1
= 21995 5
imp 21996 89
all 21997
imp 21998 89
imp 21999 21844
imp 21994 22000
* 410 6
spec 21976 22002 21977
spec 22001 1409 22003
= 21847 22002
= 21825 1
imp 22006 21844
spec 110 21847 4214
spec 22007 22002 22008
= 1 21980
mulS 410 5
law 22011
refl 22002
law 22013
subst 22010 22002 21847 22012 22014
mp 22005 22009 22015
mp 21989 22004 22016
= 21995 450
imp 22018 89
all 22019
imp 22020 89
imp 18515 22021
imp 18666 22022
= 1714 1017
imp 22024 89
all 22025
imp 22026 89
+ 14090 1
= 22028 1018
imp 22029 89
all 22030
imp 22031 89
imp 108 22032
imp 22027 22033
all 22034
+ 7287 1
= 22036 148
imp 22037 89
all 22038
imp 22039 89
imp 108 22040
imp 11455 22041
all 22042
all 22043
spec 157 410 4214
spec 22044 410 22045
spec 22035 6 22046
spec 22023 1 22047
mp 18662 22048 18700
mp 186 22049 4214
mp 21985 22017 22050
mp 21952 21979 22051
= 1410 1410
spec 21946 17 4214
mp 22053 22054 21710
intro 22055
mp 21948 22052 22056
mp 21830 21943 22057
mp 21786 21824 22058
= 1410 1407
= 21618 1
imp 22061 21799
spec 110 1410 4214
spec 22062 1407 22063
= 1 21605
refl 1407
law 22066
subst 22065 1407 263 4214 22067
subst 22061 263 1407 22068 4214
mp 22060 22064 22069
mp 21782 22059 22070
mp 21776 21777 22071
intro 22072
mp 186 22073 18877
intro 22074
dne 22075
intro 22076
intro 22077
intro 22078
gen 22079
gen 22080
gen 22081
gen 22082
gen 22083
gen 22084
mp 1420 21770 22085
intro 22086
imp 6898 89
spec 209 5 6848
imp 1147 1139
spec 206 5 4214
spec 22090 1 22091
mp 200 22092 4214
mp 204 22089 22093
imp 512 121
spec 110 5 4214
spec 22095 1 22096
subst 6898 1 5 4214 6900
mp 104 22097 22098
mp 108 4214 22099
intro 22100
mp 22088 22094 22101
intro 22102
gen 22103
gen 22104
mp 1401 22087 22105
intro 22106
+ 5 339
= 22108 127
spec 10896 339 4214
* 5 258
+ 17 22111
= 22112 1
= 25 42
spec 15 5 4214
spec 22114 339 22115
subst 22113 340 127 21571 22116
mp 22109 22110 22117
intro 22118
mp 10898 4214 22119
intro 22120
gen 22121
mp 343 21566 22122
intro 22123
dne 22124
intro 22125
gen 22126
gen 22127
gen 22128
gen 22129
mp 1398 22107 22130
intro 22131
* 6 263
s 22133
* 22134 1
* 6428 17
s 22136
= 22135 22137
imp 22138 89
all 22139
imp 22140 89
imp 12550 22141
all 22142
imp 22143 89
all 22144
imp 204 1226
imp 1104 22146
all 22147
* 6 448
s 22149
* 22150 1
* 6342 17
s 22152
= 22151 22153
imp 22154 89
all 22155
imp 22156 89
imp 1281 22157
all 22158
imp 22159 89
all 22160
imp 22161 89
imp 22148 22162
imp 1218 22163
spec 1298 17 4214
spec 22164 5 22165
mp 1336 22166 4214
mp 1343 22167 4214
= 5 6669
imp 22169 89
all 22170
imp 22171 89
imp 22172 89
imp 6668 22173
imp 22174 89
imp 1535 20602
imp 1520 22176
all 22177
all 22178
imp 22179 89
imp 22175 22180
imp 22181 89
imp 22182 89
all 22183
imp 22184 89
s 21568
* 257 263
+ 22187 17
* 22186 22188
+ 263 22189
= 22190 265
imp 22191 89
all 22192
imp 22193 89
imp 22194 89
imp 262 22195
imp 22196 89
* 6547 112
s 22198
* 6546 529
+ 22200 127
* 22199 22201
+ 529 22202
= 22203 1362
imp 22204 89
all 22205
imp 22206 89
imp 22207 89
imp 1360 22208
imp 22209 89
imp 1369 22210
imp 1354 22211
all 22212
all 22213
imp 22214 89
imp 22197 22215
imp 22216 89
s 1176
* 333 127
+ 22219 5
* 22218 22220
+ 127 22221
spec 22183 22222 4214
= 25 257
imp 22224 89
all 22225
imp 22226 89
imp 121 19854
spec 175 5 4214
spec 22228 333 22229
= 128 257
imp 22231 89
all 22232
imp 22233 89
imp 20402 121
imp 10149 22235
= 128 17
imp 22237 89
all 22238
imp 22239 89
imp 108 1473
imp 22240 22241
all 22242
spec 125 5 4214
spec 22243 112 22244
spec 22236 333 22245
mp 10334 22246 4214
+ 6300 1
= 22248 257
imp 22249 89
all 22250
imp 22251 89
= 128 6300
imp 22253 89
all 22254
imp 22255 89
* 51 263
= 2661 22257
imp 22258 89
all 22259
imp 22260 89
+ 22257 1
= 22262 5
imp 22263 89
all 22264
imp 22265 89
imp 22266 20402
imp 22261 22267
= 1721 17
imp 22269 89
all 22270
imp 22271 89
imp 108 20409
imp 22272 22273
all 22274
spec 125 112 4214
spec 22275 6277 22276
spec 22268 333 22277
= 112 6277
imp 13142 20402
spec 110 112 4214
spec 22280 6277 22281
= 1 6300
spec 56 112 4214
refl 6277
law 22285
subst 22283 6277 112 22284 22286
mp 22279 22282 22287
mp 22256 22278 22288
= 22262 1406
imp 22290 89
all 22291
imp 22292 89
imp 20402 22293
imp 13952 22294
= 231 371
imp 22296 89
all 22297
imp 22298 89
+ 6315 1
= 22300 1973
imp 22301 89
all 22302
imp 22303 89
imp 108 22304
imp 22299 22305
all 22306
= 22300 148
imp 22308 89
all 22309
imp 22310 89
imp 108 22311
imp 1336 22312
all 22313
all 22314
spec 157 51 4214
spec 22315 168 22316
spec 22307 112 22317
spec 22295 112 22318
mp 13948 22319 13961
spec 92 112 4214
mp 12414 22320 22321
mp 22252 22289 22322
mp 22234 22247 22323
mp 22227 22230 22324
mp 262 4214 22325
* 1 22220
+ 22327 127
* 22328 334
+ 22329 5
= 22222 22330
spec 22192 22328 4214
s 1313
* 22333 22188
+ 263 22334
* 1 22188
+ 22336 263
* 22337 258
+ 22338 17
= 22335 22339
s 21442
* 6427 448
+ 22342 5
* 22341 22343
+ 448 22344
* 1 22343
+ 22346 448
* 22347 6428
+ 22348 5
= 22345 22349
all 22350
s 21461
* 6546 17
+ 22353 5
* 22352 22354
+ 17 22355
* 1 22354
+ 22357 17
* 22358 6547
+ 22359 5
= 22356 22360
all 22361
all 22362
spec 1311 333 4214
spec 22363 127 22364
spec 22351 5 22365
spec 22340 1 22366
mp 22331 22332 22367
intro 22368
mp 22194 22326 22369
intro 22370
mp 22197 4214 22371
= 21508 22202
imp 22373 89
all 22374
imp 22375 89
* 6383 1
= 22377 5
imp 22378 89
all 22379
imp 22380 89
= 7068 6389
imp 22382 89
all 22383
imp 22384 89
imp 22385 89
imp 6387 22386
imp 22387 89
imp 22381 22388
imp 6396 22389
+ 22342 112
* 22137 22391
= 169 20190
imp 22393 89
all 22394
imp 22395 89
+ 20195 17
= 291 22397
imp 22398 89
all 22399
imp 22400 89
imp 22401 89
imp 22396 22402
imp 22403 89
* 20190 1
= 22405 5
imp 22406 89
all 22407
imp 22408 89
+ 291 5
= 22410 22397
imp 22411 89
all 22412
imp 22413 89
imp 22414 89
imp 22396 22415
imp 22416 89
imp 22409 22417
imp 22404 22418
all 22419
= 169 20729
imp 22421 89
all 22422
imp 22423 89
+ 20734 17
= 540 22425
imp 22426 89
all 22427
imp 22428 89
imp 22429 89
imp 22424 22430
imp 22431 89
* 20729 1
= 22433 5
imp 22434 89
all 22435
imp 22436 89
+ 540 5
= 22438 22425
imp 22439 89
all 22440
imp 22441 89
imp 22442 89
imp 22424 22443
imp 22444 89
imp 22437 22445
imp 22432 22446
all 22447
all 22448
= 753 265
imp 22450 89
all 22451
imp 22452 89
imp 22453 89
imp 262 22454
imp 22455 89
+ 753 5
= 22457 265
imp 22458 89
all 22459
imp 22460 89
imp 22461 89
imp 262 22462
imp 22463 89
imp 1317 22464
imp 22456 22465
all 22466
all 22467
all 22468
spec 1331 448 4214
spec 22469 263 22470
spec 22449 5 22471
spec 22420 1 22472
spec 22390 22392 22473
mp 1369 22474 4214
= 21508 22199
imp 22476 89
all 22477
imp 22478 89
* 449 529
s 22480
* 22481 127
s 22482
= 22377 22483
imp 22484 89
all 22485
imp 22486 89
* 22483 5
= 22377 22488
imp 22489 89
all 22490
imp 22491 89
imp 22487 22492
= 22405 17
imp 22494 89
all 22495
imp 22496 89
= 22405 69
imp 22498 89
all 22499
imp 22500 89
imp 22497 22501
all 22502
spec 1124 22134 4214
spec 22503 22137 22504
spec 22493 22391 22505
* 6 529
s 22507
* 22508 1
= 22509 22483
imp 22510 89
all 22511
imp 22512 89
imp 2972 22513
spec 22514 5 4214
mp 1354 22515 4214
mp 22479 22506 22516
mp 22376 22475 22517
intro 22518
intro 22519
gen 22520
gen 22521
mp 22214 22372 22522
intro 22523
mp 22217 22223 22524
intro 22525
mp 22185 4214 22526
intro 22527
gen 22528
mp 22145 22168 22529
intro 22530
dne 22531
intro 22532
intro 22533
intro 22534
gen 22535
gen 22536
gen 22537
gen 22538
mp 1393 22132 22539
intro 22540
mp 262 4214 4214
intro 22542
intro 22543
mp 271 4214 22544
intro 22545
dne 22546
mp 262 4214 22547
mp 269 4214 4214
intro 22549
intro 22550
mp 271 4214 22551
intro 22552
dne 22553
+ 448 17
= 22555 6669
imp 22556 89
all 22557
imp 22558 89
= 21442 17
imp 22560 89
all 22561
+ 6552 127
= 2064 22563
imp 22564 89
all 22565
imp 22566 89
* 8 6428
+ 22568 112
= 22555 22569
spec 22565 8 4214
* 18 6547
+ 22572 127
= 20655 22573
* 5 6428
+ 22575 112
subst 6339 448 22576 4214 17833
* 17 6547
+ 22578 127
+ 22579 1
= 22580 22573
* 6547 5
= 1 22582
refl 21442
law 22584
subst 22583 21442 17 4214 22585
subst 11744 17 21442 22586 11746
+ 22579 22582
= 22588 1
* 1 15902
+ 13168 112
+ 15903 22591
+ 5 22592
+ 16431 22593
+ 22590 22594
+ 1 22595
= 1 22573
= 22573 1
+ 15903 13168
+ 5 22599
+ 16431 22600
+ 22590 22601
+ 1 22602
+ 22603 112
+ 15923 13170
+ 17 22605
+ 13792 22606
+ 17139 22607
+ 5 22608
+ 22609 127
= 22610 1
+ 22602 112
+ 1 22612
+ 22608 127
+ 5 22614
= 22615 8
= 22614 1
+ 22601 112
+ 22590 22618
+ 22607 127
+ 17139 22620
+ 17139 1
= 22621 22622
= 22620 1
+ 22600 112
+ 16431 22625
+ 22606 127
+ 13792 22627
+ 13792 1
= 22628 22629
= 22627 1
+ 22599 112
+ 5 22632
+ 22605 127
+ 17 22634
= 22635 25
+ 22605 1
+ 13170 1
+ 15923 22638
= 22637 22639
+ 16060 5
+ 22641 1
+ 16060 8
= 22642 22643
all 22644
spec 23 15903 4214
spec 22645 13168 22646
spec 22640 112 22647
refl 22633
law 22649
subst 22636 22632 22592 22648 22650
+ 22606 1
+ 17 22637
= 22652 22653
+ 112 8
= 159 22655
all 22656
spec 23 5 4214
spec 22657 22599 22658
spec 22654 112 22659
subst 22631 22633 22593 22651 22660
refl 22626
law 22662
subst 22630 22625 22593 22661 22663
+ 22607 1
+ 13792 22652
= 22665 22666
+ 13794 5
+ 22668 1
+ 13794 8
= 22669 22670
all 22671
spec 23 16431 4214
spec 22672 22600 22673
spec 22667 112 22674
subst 22624 22626 22594 22664 22675
refl 22619
law 22677
subst 22623 22618 22594 22676 22678
+ 22608 1
+ 17139 22665
= 22680 22681
+ 17146 5
+ 22683 1
+ 17146 8
= 22684 22685
all 22686
spec 23 22590 4214
spec 22687 22601 22688
spec 22682 112 22689
subst 22617 22619 22595 22679 22690
refl 22613
law 22692
subst 22616 22612 22595 22691 22693
+ 22609 1
+ 5 22680
= 22695 22696
spec 23 1 4214
spec 22 22602 22698
spec 22697 112 22699
subst 22611 22613 22596 22694 22700
= 22573 17981
= 22572 1
+ 15902 263
+ 51 22704
* 13 22705
+ 5 17
+ 15894 448
+ 51 22708
* 22707 22709
= 22710 1
+ 22590 16431
+ 1 22712
+ 22713 22600
+ 17139 13792
+ 5 22715
+ 22716 22606
= 22717 1
+ 22712 22600
+ 1 22719
+ 22715 22606
+ 5 22721
= 22722 8
+ 22715 1
+ 17139 22629
= 22724 22725
spec 22687 16431 22688
spec 22726 22600 22727
refl 22720
law 22729
subst 22723 22719 22602 22728 22730
+ 22716 1
+ 5 22724
= 22732 22733
spec 22 22712 22698
spec 22734 22600 22735
subst 22718 22720 22603 22731 22736
* 1 22705
* 5 22705
+ 22738 22739
* 5 22709
* 17 22709
+ 22741 22742
= 22743 1
+ 22713 22739
+ 22716 22742
= 22746 22732
= 22742 1
* 5 22704
+ 13020 22749
* 17 51
* 17 22708
+ 22751 22752
= 22753 1
+ 5 22749
+ 17 22752
= 22756 25
+ 15894 1
* 17 22758
+ 15923 70
= 22759 22760
spec 17087 15902 17088
spec 22761 263 22762
refl 22755
law 22764
subst 22757 22749 22599 22763 22765
+ 1 22752
= 22753 22767
spec 53 5 4214
refl 22750
law 22770
subst 22768 13020 5 22769 22771
subst 22754 22755 22600 22766 22772
* 17 231
+ 22751 70
= 22774 22775
spec 17087 51 17088
spec 22776 22704 22777
subst 22748 22750 22600 22773 22778
refl 22745
law 22780
subst 22747 22739 22600 22779 22781
+ 1 22742
= 22743 22783
= 22741 1
* 1 22704
+ 52 22786
* 5 22708
+ 13020 22788
= 22789 1
+ 1 22786
+ 5 22788
= 22792 8
* 5 22758
+ 17139 59
= 22794 22795
spec 74 1 4214
spec 73 15902 22797
spec 22796 263 22798
refl 22791
law 22800
subst 22793 22786 22712 22799 22801
+ 1 22788
= 22789 22803
refl 22787
law 22805
subst 22804 52 1 13023 22806
subst 22790 22791 22713 22802 22807
* 5 231
+ 13020 59
= 22809 22810
spec 73 51 22797
spec 22811 22704 22812
subst 22785 22787 22713 22808 22813
refl 22740
law 22815
subst 22784 22738 22713 22814 22816
subst 22744 22745 22714 22782 22817
* 22707 1
+ 59 70
= 22819 22820
spec 80 1 4214
spec 79 5 22822
spec 22821 22705 22823
subst 22711 22740 22714 22818 22824
subst 22711 22714 22603 22737 22825
* 13 6428
* 22707 6547
= 22828 22819
= 6547 1
+ 22704 51
+ 22708 51
= 22832 1
+ 15902 15044
+ 15894 231
+ 51 22758
= 22835 22836
+ 15925 8
+ 15925 1
+ 5 22839
= 22838 22840
all 22841
spec 34 15902 4214
spec 22842 51 22843
spec 22837 263 22844
+ 15902 15073
+ 15894 14939
= 22847 22758
refl 22846
law 22849
subst 22848 15073 15044 15076 22850
+ 22708 1
+ 15894 1721
= 22852 22853
+ 15925 5
+ 22855 1
= 22856 22838
all 22857
spec 23 15902 4214
spec 22858 263 22859
spec 22854 51 22860
subst 22833 22846 22834 22851 22861
subst 22833 22834 22705 22845 22862
s 22704
= 1 22832
+ 22704 0
s 22866
+ 22708 0
s 22868
= 22869 193
add0 22704
law 22871
refl 22867
law 22873
subst 22870 22866 22704 22872 22874
addS 22704 0
law 22876
subst 22833 22867 22864 22875 22877
refl 22831
law 22879
subst 22865 22831 22864 22878 22880
= 6547 193
= 6546 1
+ 51 127
* 22884 263
* 15044 448
= 22886 1
+ 263 15902
spec 15074 15902 15075
+ 22257 15902
* 51 448
+ 22891 15894
+ 1 15894
= 22892 22893
spec 56 263 4214
refl 22890
law 22896
subst 22894 22257 263 22895 22897
= 17094 17096
spec 15319 127 15320
spec 22899 263 22900
subst 22887 22890 22888 22898 22901
subst 22887 22888 22704 22889 22902
= 6546 13161
= 371 1
+ 127 51
spec 17548 51 17549
= 1 15073
= 15073 1
s 12856
= 15080 193
add0 127
law 22912
refl 22910
law 22914
subst 22911 12856 127 22913 22915
addS 127 0
law 22917
subst 22909 22910 410 22916 22918
refl 22906
law 22920
subst 22908 22906 410 22919 22921
subst 22905 22906 22884 22907 22922
refl 6427
law 22924
subst 22904 410 22884 22923 22925
subst 22883 22885 22704 22903 22926
refl 6428
law 22928
subst 22882 6427 22704 22927 22929
subst 22830 22864 22831 22881 22930
subst 22830 22831 22705 22863 22931
refl 22827
law 22933
subst 22829 6428 22705 22932 22934
= 22572 6552
spec 22114 1 22115
refl 22568
law 22938
subst 22936 8 13 22937 22939
subst 22703 22827 22706 22935 22940
subst 22703 22706 22603 22826 22941
refl 22569
law 22943
subst 22702 22568 22603 22942 22944
subst 22598 22604 22596 22701 22945
subst 22597 22569 22596 22946 22944
+ 22593 22713
+ 13170 127
+ 15923 22949
+ 17 22950
+ 22951 22716
= 22952 1
+ 16431 22592
+ 22590 22954
+ 1 22955
+ 5 22956
+ 13792 22950
+ 17139 22958
+ 5 22959
+ 17 22960
= 22961 1
+ 5 22955
+ 1 22963
+ 17 22959
+ 5 22965
= 22966 8
= 22965 1
+ 5 22954
+ 22590 22969
+ 17 22958
+ 17139 22971
= 22972 22622
+ 17 22629
+ 13792 25
= 22974 22975
+ 5 113
= 22655 22977
all 22978
spec 34 5 4214
spec 22979 16431 22980
spec 22976 22592 22981
refl 22970
law 22983
subst 22973 22969 22594 22982 22984
+ 17 22622
+ 17139 25
= 22986 22987
spec 22979 22590 22980
spec 22988 22954 22989
subst 22968 22970 22595 22985 22990
refl 22964
law 22992
subst 22967 22963 22595 22991 22993
spec 22979 1 22980
spec 32 22955 22995
subst 22962 22964 22596 22994 22996
+ 22592 22713
+ 5 22998
+ 22950 22716
+ 17 23000
= 23001 25
= 23000 1
+ 16431 22591
+ 22590 23004
+ 1 23005
+ 15903 23006
+ 13792 22949
+ 17139 23008
+ 5 23009
+ 15923 23010
= 23011 1
+ 15903 23005
+ 1 23013
+ 15923 23009
+ 5 23015
= 23016 8
= 23015 1
+ 15903 23004
+ 22590 23019
+ 15923 23008
+ 17139 23021
= 23022 22622
+ 15923 22629
+ 15923 1
+ 13792 23025
= 23024 23026
+ 16060 1
+ 5 23028
= 22643 23029
all 23030
spec 34 15903 4214
spec 23031 16431 23032
spec 23027 22591 23033
refl 23020
law 23035
subst 23023 23019 22954 23034 23036
+ 15923 22622
+ 17139 23025
= 23038 23039
spec 23031 22590 23032
spec 23040 23004 23041
subst 23018 23020 22955 23037 23042
refl 23014
law 23044
subst 23017 23013 22955 23043 23045
+ 15923 8
+ 5 23025
= 23047 23048
spec 23031 1 23032
spec 23049 23005 23050
subst 23012 23014 22956 23046 23051
+ 22591 22713
+ 15903 23053
+ 22949 22716
+ 15923 23055
= 23056 23025
= 23055 1
+ 16431 112
+ 22590 23059
+ 1 23060
+ 13168 23061
+ 13792 127
+ 17139 23063
+ 5 23064
+ 13170 23065
= 23066 1
+ 13168 23060
+ 1 23068
+ 13170 23064
+ 5 23070
= 23071 8
= 23070 1
+ 13168 23059
+ 22590 23074
+ 13170 23063
+ 17139 23076
= 23077 22622
+ 13170 22629
+ 13792 22638
= 23079 23080
+ 15348 8
+ 5 15364
= 23082 23083
all 23084
spec 34 13168 4214
spec 23085 16431 23086
spec 23081 112 23087
refl 23075
law 23089
subst 23078 23074 23004 23088 23090
+ 13170 22622
+ 17139 22638
= 23092 23093
spec 23085 22590 23086
spec 23094 23059 23095
subst 23073 23075 23005 23091 23096
refl 23069
law 23098
subst 23072 23068 23005 23097 23099
+ 13170 8
+ 5 22638
= 23101 23102
spec 23085 1 23086
spec 23103 23060 23104
subst 23067 23069 23006 23100 23105
+ 112 22713
+ 13168 23107
+ 127 22716
+ 13170 23109
= 23110 22638
= 23109 1
+ 112 22712
+ 1 23113
+ 127 22715
+ 5 23115
= 23116 8
= 23115 1
+ 112 16431
+ 22590 23119
+ 127 13792
+ 17139 23121
= 23122 22622
= 128 17981
spec 15 112 4214
spec 23124 16431 23125
refl 23120
law 23127
subst 23123 23119 23059 23126 23128
+ 127 22622
+ 17139 128
= 23130 23131
+ 263 8
+ 5 2661
= 23133 23134
all 23135
spec 34 112 4214
spec 23136 22590 23137
spec 23132 16431 23138
subst 23118 23120 23060 23129 23139
refl 23114
law 23141
subst 23117 23113 23060 23140 23142
+ 5 128
= 15392 23144
spec 23136 1 23137
spec 23145 22712 23146
subst 23112 23114 23061 23143 23147
refl 23108
law 23149
subst 23111 23107 23061 23148 23150
+ 22949 1
+ 13170 128
= 23152 23153
+ 15348 5
+ 23155 1
= 23156 23082
all 23157
spec 23 13168 4214
spec 23158 112 23159
spec 23154 22713 23160
subst 23058 23108 23062 23151 23161
subst 23058 23062 23006 23106 23162
refl 23054
law 23164
subst 23057 23053 23006 23163 23165
+ 22950 1
+ 15923 23152
= 23167 23168
spec 22645 22591 22646
spec 23169 22713 23170
subst 23003 23054 23007 23166 23171
subst 23003 23007 22956 23052 23172
refl 22999
law 23174
subst 23002 22998 22956 23173 23175
+ 22951 1
+ 17 23167
= 23177 23178
spec 22657 22592 22658
spec 23179 22713 23180
subst 22953 22999 22957 23176 23181
subst 22953 22957 22596 22997 23182
+ 22593 21442
+ 22951 22582
= 23185 23177
= 22582 1
* 22705 1
* 22709 5
= 23189 1
* 22704 1
+ 55 23191
* 22708 5
+ 237 23193
= 23194 1
+ 1 23191
+ 5 23193
= 23197 8
= 23193 1
* 15902 1
+ 23200 16439
* 15894 5
+ 23202 13800
= 23203 1
+ 22590 16439
+ 17139 13800
= 23206 22622
refl 23205
law 23208
subst 23207 16439 16431 16444 23209
= 23203 17103
= 23202 1
* 127 16431
* 263 13792
= 23214 1
* 16480 263
* 13168 1
* 5 16439
= 23217 23218
spec 85 127 16436
spec 23219 263 23220
* 16402 263
* 13181 448
= 23223 13161
= 16439 16431
spec 66 127 4214
spec 23225 1 23226
refl 23222
law 23228
subst 23224 16402 16480 23227 23229
= 1 23223
spec 16818 1 16819
spec 16386 263 23232
subst 23231 23222 23213 23233 23229
subst 23215 23222 23216 23230 23234
subst 23215 23216 22590 23221 23235
* 127 16439
* 263 13800
= 23238 16439
refl 23237
law 23240
subst 23239 16439 16431 16444 23241
spec 17313 1 17314
subst 23212 23237 23213 23242 23243
subst 23212 23213 22590 23236 23244
refl 23201
law 23246
subst 23211 23200 22590 23245 23247
subst 23204 23205 22712 23210 23248
* 22708 1
+ 17311 13134
= 23250 23251
* 22855 1
+ 17337 59
= 23253 23254
all 23255
spec 80 15902 4214
spec 23256 263 23257
spec 23252 1 23258
subst 23199 23201 22712 23249 23259
refl 23196
law 23261
subst 23198 23191 22712 23260 23262
+ 1 23193
= 23194 23264
refl 23192
law 23266
subst 23265 55 1 17105 23267
subst 23195 23196 22713 23263 23268
* 22709 1
+ 55 23250
= 23270 23271
spec 15319 22704 15320
spec 23272 1 23273
subst 23190 23192 22713 23269 23274
= 22582 64
subst 23276 6428 22705 22932 22585
subst 23187 23188 22713 23275 23277
refl 23184
law 23279
subst 23186 21442 22713 23278 23280
+ 1 22582
= 22588 23282
= 22579 1
= 22579 17981
= 22578 1
= 22578 70
refl 22575
law 23288
subst 23287 6428 22705 22932 23289
subst 23286 22739 22600 22779 23290
refl 22576
law 23292
subst 23285 22575 22600 23291 23293
subst 23284 22625 22593 22661 23294
+ 22576 21442
refl 23296
law 23297
subst 23283 22576 22593 23295 23298
subst 22589 23184 22948 23281 23299
subst 22589 22948 22596 23183 23300
subst 22589 22596 22569 22947 23301
subst 22581 21442 17 22587 23302
subst 22574 22576 448 22577 23303
mp 22570 22571 23304
intro 23305
mp 22567 4214 23306
intro 23307
gen 23308
mp 22562 4214 23309
intro 23310
dne 23311
mp 22559 4214 23312
intro 23313
gen 23314
mp 268 22554 23315
intro 23316
dne 23317
mp 1322 22548 23318
intro 23319
intro 23320
intro 23321
gen 23322
gen 23323
gen 23324
gen 23325
gen 23326
mp 1332 22541 23327
intro 23328
+ 17742 17
* 1503 23330
+ 112 23331
= 23332 1
* 1 13153
* 112 112
* 17 23335
* 1 23336
+ 17 13153
+ 5 23338
+ 23337 23339
+ 23334 23340
+ 15890 23341
+ 64 23342
* 5 23330
+ 23344 112
* 23345 410
+ 23346 17
= 1 23347
= 23347 1
+ 23337 23338
+ 23334 23350
+ 15890 23351
+ 64 23352
+ 23353 5
* 112 127
* 5 23355
* 127 127
* 112 23357
* 5 23358
+ 112 23355
+ 23359 23360
+ 23356 23361
+ 15936 23362
+ 13151 23363
+ 23364 17
= 23365 1
+ 23352 5
+ 64 23367
+ 23363 17
+ 13151 23369
= 23370 16655
= 23369 1
+ 23351 5
+ 15890 23373
+ 23362 17
+ 15936 23375
= 23376 15965
= 23375 1
+ 23350 5
+ 23334 23379
+ 23361 17
+ 23356 23381
+ 23356 1
= 23382 23383
= 23381 1
+ 23338 5
+ 23337 23386
+ 23360 17
+ 23359 23388
+ 23359 1
= 23389 23390
= 23388 1
+ 5 13153
+ 17 23393
+ 112 25
+ 17 113
= 23395 23396
all 23145
spec 34 17 4214
spec 23398 5 23399
spec 23397 13153 23400
+ 17 16633
+ 23355 17
+ 112 23403
= 23404 113
+ 23355 1
+ 1 23355
= 23406 23407
spec 15 13153 4214
spec 23408 5 23409
refl 23402
law 23411
subst 23405 16633 23393 23410 23412
+ 23360 1
+ 112 23406
= 23414 23415
spec 15394 13153 15395
spec 23416 5 23417
subst 23392 23402 23394 23413 23418
subst 23392 23394 23339 23401 23419
refl 23387
law 23421
subst 23391 23386 23339 23420 23422
+ 23361 1
+ 23359 23414
= 23424 23425
* 263 263
* 127 23427
* 17 23428
+ 23429 5
+ 23430 1
+ 23429 8
= 23431 23432
all 23433
spec 23 23337 4214
spec 23434 23338 23435
spec 23426 5 23436
subst 23385 23387 23340 23423 23437
refl 23380
law 23439
subst 23384 23379 23340 23438 23440
+ 23362 1
+ 23356 23424
= 23442 23443
* 17 15902
+ 23445 5
+ 23446 1
+ 23445 8
= 23447 23448
all 23449
spec 23 23334 4214
spec 23450 23350 23451
spec 23444 5 23452
subst 23378 23380 23341 23441 23453
refl 23374
law 23455
subst 23377 23373 23341 23454 23456
+ 23363 1
+ 15936 23442
= 23458 23459
spec 16341 23351 16342
spec 23460 5 23461
subst 23372 23374 23342 23457 23462
refl 23368
law 23464
subst 23371 23367 23342 23463 23465
+ 23364 1
+ 13151 23458
= 23467 23468
spec 17568 23352 17569
spec 23469 5 23470
subst 23366 23368 23343 23466 23471
= 23347 42
= 23346 1
+ 23334 17
+ 64 23475
+ 51 112
* 23476 23477
+ 23356 112
+ 13151 23479
* 23480 22884
= 23481 1
+ 64 15890
+ 23483 23351
+ 13151 15936
+ 23485 1
+ 13151 15965
= 23486 23487
spec 17568 15890 17569
spec 23488 23351 23489
* 64 23477
* 23475 23477
+ 23491 23492
* 13151 22884
* 23479 22884
+ 23494 23495
= 23496 1
+ 23483 23492
+ 23485 23495
= 23499 23486
= 23495 1
+ 23334 23337
+ 23502 23338
+ 23356 23359
+ 23504 1
+ 23356 23390
= 23505 23506
spec 23450 23337 23451
spec 23507 23338 23508
* 23334 23477
* 17 23477
+ 23510 23511
* 23356 22884
* 112 22884
+ 23513 23514
= 23515 1
+ 23502 23511
+ 23504 23514
= 23518 23505
= 23514 1
+ 22751 13153
* 112 51
+ 23522 23355
= 23523 23407
spec 53 17 4214
refl 23521
law 23526
subst 23524 22751 17 23525 23527
* 112 231
+ 23522 1113
= 23529 23530
* 127 8
* 127 5
+ 23533 16402
= 23532 23534
all 23535
spec 74 17 4214
spec 23536 51 23537
spec 23531 112 23538
subst 23520 23521 23338 23528 23539
refl 23517
law 23541
subst 23519 23511 23338 23540 23542
+ 1 23514
= 23515 23544
= 23513 1
* 23334 51
* 23334 112
+ 23547 23548
* 23356 51
* 23356 127
+ 23550 23551
= 23552 1
+ 23334 23548
+ 23356 23551
= 23555 23383
= 23551 1
* 13153 112
* 1 23558
* 23355 127
* 5 23560
= 23561 59
* 23355 1
* 112 16402
= 23563 23564
* 23533 1
* 127 59
= 23566 23567
all 23568
spec 86 17 4214
spec 23569 112 23570
spec 23565 112 23571
refl 23559
law 23573
subst 23562 23558 23336 23572 23574
* 23356 1
* 5 23563
= 23576 23577
spec 85 13153 16436
spec 23578 112 23579
subst 23557 23559 23337 23575 23580
refl 23554
law 23582
subst 23556 23548 23337 23581 23583
+ 1 23551
= 23552 23585
spec 53 23334 4214
refl 23549
law 23588
subst 23586 23547 23334 23587 23589
subst 23553 23554 23502 23584 23590
* 23356 231
+ 23550 23576
= 23592 23593
* 23445 8
* 23445 5
* 23445 1
+ 23596 23597
= 23595 23598
all 23599
spec 74 23334 4214
spec 23600 51 23601
spec 23594 112 23602
subst 23546 23549 23502 23591 23603
refl 23512
law 23605
subst 23545 23510 23502 23604 23606
subst 23516 23517 23503 23543 23607
* 23479 1
+ 23576 1113
= 23609 23610
* 23446 1
+ 23597 59
= 23612 23613
all 23614
spec 80 23334 4214
spec 23615 17 23616
spec 23611 23477 23617
subst 23501 23512 23503 23608 23618
subst 23501 23503 23351 23509 23619
refl 23498
law 23621
subst 23500 23492 23351 23620 23622
+ 1 23495
= 23496 23624
= 23494 1
* 64 51
+ 23627 16580
* 13151 51
+ 23629 16583
= 23630 1
+ 64 16580
+ 13151 16583
= 23633 16655
refl 23632
law 23635
subst 23634 16580 15890 16625 23636
+ 1 16583
= 23630 23638
spec 53 64 4214
refl 23628
law 23641
subst 23639 23627 64 23640 23642
subst 23631 23632 23483 23637 23643
* 13151 231
+ 23629 16621
= 23645 23646
spec 17528 51 17529
spec 23647 112 23648
subst 23626 23628 23483 23644 23649
refl 23493
law 23651
subst 23625 23491 23483 23650 23652
subst 23497 23498 23484 23623 23653
* 23480 1
+ 16621 23609
= 23655 23656
spec 16637 23475 16638
spec 23657 23477 23658
subst 23482 23493 23484 23654 23659
subst 23482 23484 23353 23490 23660
* 23476 256
* 23480 410
= 23663 23655
= 410 1
+ 112 51
spec 23124 51 23125
= 1 22906
= 22906 1
s 12787
= 22910 193
add0 112
law 23672
refl 23670
law 23674
subst 23671 12787 112 23673 23675
addS 112 0
law 23677
subst 23669 23670 256 23676 23678
refl 23666
law 23680
subst 23668 23666 256 23679 23681
subst 23665 23666 23477 23667 23682
refl 23662
law 23684
subst 23664 256 23477 23683 23685
* 1 410
= 23346 23687
= 23345 1
+ 64 23334
+ 23690 17
+ 13151 23356
+ 23692 1
+ 13151 23383
= 23693 23694
spec 17568 23334 17569
spec 23695 17 23696
= 23345 20655
= 23344 1
* 1 23393
* 5 25
+ 13151 59
= 23701 23702
spec 73 5 22797
spec 23703 13153 23704
= 23344 59
= 23330 1
= 23330 42
= 16402 16480
spec 66 112 4214
spec 23709 17 23710
refl 1301
law 23712
subst 23708 1207 13153 23711 23713
subst 23707 16633 23393 23410 23714
refl 1304
law 23716
subst 23706 1301 23393 23715 23717
subst 23699 23700 23690 23705 23718
refl 1305
law 23720
subst 23698 1304 23690 23719 23721
subst 23689 23691 23476 23697 23722
refl 1306
law 23724
subst 23688 1305 23476 23723 23725
subst 23474 23662 23478 23686 23726
subst 23474 23478 23353 23661 23727
refl 1307
law 23729
subst 23473 1306 23353 23728 23730
subst 23349 23354 23343 23472 23731
subst 23348 1307 23343 23732 23730
+ 23337 23393
+ 23334 23734
+ 15890 23735
+ 64 23736
+ 17 23737
+ 17 23355
+ 23359 23739
+ 23356 23740
+ 15936 23741
+ 13151 23742
+ 112 23743
= 23744 1
+ 17 23736
+ 64 23746
+ 112 23742
+ 13151 23748
= 23749 16655
= 23748 1
+ 17 23735
+ 15890 23752
+ 112 23741
+ 15936 23754
= 23755 15965
= 23754 1
+ 17 23734
+ 23334 23758
+ 112 23740
+ 23356 23760
= 23761 23383
= 23760 1
+ 23337 23394
+ 112 23739
+ 23359 23765
= 23766 23390
refl 23764
law 23768
subst 23767 23394 23339 23401 23769
+ 112 23390
+ 23359 113
= 23771 23772
spec 23398 23337 23399
spec 23773 23393 23774
subst 23763 23764 23340 23770 23775
refl 23759
law 23777
subst 23762 23758 23340 23776 23778
+ 112 23383
+ 23356 113
= 23780 23781
spec 23398 23334 23399
spec 23782 23734 23783
subst 23757 23759 23341 23779 23784
refl 23753
law 23786
subst 23756 23752 23341 23785 23787
+ 112 15965
+ 15936 113
= 23789 23790
spec 23398 15890 23399
spec 23791 23735 23792
subst 23751 23753 23342 23788 23793
refl 23747
law 23795
subst 23750 23746 23342 23794 23796
+ 112 16655
+ 13151 113
= 23798 23799
spec 23398 64 23399
spec 23800 23736 23801
subst 23745 23747 23343 23797 23802
= 23332 113
= 23331 1
+ 1 13185
+ 51 23806
* 23807 23393
+ 5 15900
+ 51 23809
* 23810 23739
= 23811 1
+ 15890 23502
+ 64 23813
+ 23393 23814
+ 15936 23504
+ 13151 23816
+ 23739 23817
= 23818 1
+ 23337 13153
+ 23334 23820
+ 15890 23821
+ 64 23822
+ 5 23823
+ 23359 23355
+ 23356 23825
+ 15936 23826
+ 13151 23827
+ 17 23828
= 23829 1
+ 5 23822
+ 64 23831
+ 17 23827
+ 13151 23833
= 23834 16655
= 23833 1
+ 5 23821
+ 15890 23837
+ 17 23826
+ 15936 23839
= 23840 15965
= 23839 1
+ 5 23820
+ 23334 23843
+ 17 23825
+ 23356 23845
= 23846 23383
+ 17 23390
+ 23359 25
= 23848 23849
spec 22979 23337 22980
spec 23850 13153 23851
refl 23844
law 23853
subst 23847 23843 23734 23852 23854
+ 17 23383
+ 23356 25
= 23856 23857
spec 22979 23334 22980
spec 23858 23820 23859
subst 23842 23844 23735 23855 23860
refl 23838
law 23862
subst 23841 23837 23735 23861 23863
+ 17 15965
+ 15936 25
= 23865 23866
spec 22979 15890 22980
spec 23867 23821 23868
subst 23836 23838 23736 23864 23869
refl 23832
law 23871
subst 23835 23831 23736 23870 23872
+ 17 16655
+ 13151 25
= 23874 23875
spec 22979 64 22980
spec 23876 23822 23877
subst 23830 23832 23737 23873 23878
+ 13153 23814
+ 5 23880
+ 23355 23817
+ 17 23882
= 23883 25
= 23882 1
+ 13153 23813
+ 64 23886
+ 23355 23816
+ 13151 23888
= 23889 16655
= 23888 1
+ 13153 23502
+ 15890 23892
+ 23355 23504
+ 15936 23894
= 23895 15965
= 23894 1
+ 13153 23337
+ 23334 23898
+ 23355 23359
+ 23356 23900
= 23901 23383
spec 23408 23337 23409
refl 23899
law 23904
subst 23902 23898 23820 23903 23905
+ 23355 23383
+ 23356 23406
= 23907 23908
+ 15902 8
+ 15902 1
+ 5 23911
= 23910 23912
all 23913
spec 34 13153 4214
spec 23914 23334 23915
spec 23909 23337 23916
subst 23897 23899 23821 23906 23917
refl 23893
law 23919
subst 23896 23892 23821 23918 23920
+ 23355 15965
+ 15936 23406
= 23922 23923
spec 23914 15890 23915
spec 23924 23502 23925
subst 23891 23893 23822 23921 23926
refl 23887
law 23928
subst 23890 23886 23822 23927 23929
+ 23355 16655
+ 13151 23406
= 23931 23932
spec 23914 64 23915
spec 23933 23813 23934
subst 23885 23887 23823 23930 23935
refl 23881
law 23937
subst 23884 23880 23823 23936 23938
+ 23739 1
+ 17 23406
= 23940 23941
spec 22657 13153 22658
spec 23942 23814 23943
subst 23819 23881 23824 23939 23944
subst 23819 23824 23737 23879 23945
* 51 23393
* 23806 23393
+ 23947 23948
* 51 23739
* 23809 23739
+ 23950 23951
= 23952 1
+ 23393 23948
+ 23739 23951
= 23955 23940
= 23951 1
+ 15890 23337
+ 23690 23958
+ 15936 23359
+ 23692 23960
= 23961 1
+ 23334 23958
+ 64 23963
+ 23356 23960
+ 13151 23965
= 23966 16655
+ 23356 15965
+ 15936 23383
= 23968 23969
+ 23445 1
+ 5 23971
= 23448 23972
all 23973
spec 34 23334 4214
spec 23974 15890 23975
spec 23970 23337 23976
refl 23964
law 23978
subst 23967 23963 23813 23977 23979
spec 23695 23958 23696
subst 23962 23964 23814 23980 23981
* 13185 23393
+ 23700 23983
* 5 23739
* 15900 23739
+ 23985 23986
= 23987 1
+ 23690 23983
+ 23692 23986
= 23990 23693
= 23986 1
* 13185 5
* 13185 13153
+ 23993 23994
* 15900 17
* 15900 23355
+ 23996 23997
= 23998 1
+ 15890 23994
+ 15936 23997
= 24001 15965
= 23997 1
* 112 13153
* 1 24004
* 127 23355
* 5 24006
= 24007 59
= 24006 1
* 1207 112
* 17742 127
= 24011 16480
refl 24010
law 24013
subst 24012 1207 13153 23711 24014
= 1 24011
* 17742 1
* 127 1113
= 24017 24018
spec 16387 17 16388
spec 24019 112 24020
subst 24016 24010 24004 24021 24014
subst 24009 24010 23558 24015 24022
subst 24009 23558 23336 23572 24023
refl 24005
law 24025
subst 24008 24004 23336 24024 24026
* 15900 1
* 5 16402
= 24028 24029
spec 85 112 16436
spec 24030 13153 24031
subst 24003 24005 23337 24027 24032
refl 24000
law 24034
subst 24002 23994 23337 24033 24035
+ 1 23997
= 23998 24037
= 23996 1
* 1 148
* 5 146
= 24041 59
spec 23709 5 23710
refl 24040
law 24044
subst 24042 148 15889 24043 24045
spec 24030 5 24031
subst 24039 24040 15890 24046 24047
refl 23995
law 24049
subst 24038 23993 15890 24048 24050
subst 23999 24000 23958 24036 24051
* 15900 25
+ 23996 24028
= 24053 24054
* 13146 8
* 13146 5
* 13146 1
+ 24057 24058
= 24056 24059
all 24060
spec 74 13185 4214
spec 24061 5 24062
spec 24055 13153 24063
subst 23992 23995 23958 24052 24064
refl 23989
law 24066
subst 23991 23983 23958 24065 24067
+ 1 23986
= 23987 24069
refl 23984
law 24071
subst 24070 23700 23690 23705 24072
subst 23988 23989 23959 24068 24073
* 23809 1
+ 59 24028
= 24075 24076
spec 79 13185 22822
spec 24077 23393 24078
subst 23957 23984 23959 24074 24079
subst 23957 23959 23814 23982 24080
refl 23954
law 24082
subst 23956 23948 23814 24081 24083
+ 1 23951
= 23952 24085
= 23950 1
* 51 13153
+ 237 24088
* 51 23355
+ 6315 24090
= 24091 1
+ 5 24088
+ 17 24090
= 24094 25
spec 56 13153 4214
refl 24093
law 24097
subst 24095 24088 13153 24096 24098
+ 1 24090
= 24091 24100
refl 24089
law 24102
subst 24101 237 5 16724 24103
subst 24092 24093 23393 24099 24104
* 51 25
+ 6315 55
= 24106 24107
spec 16557 5 16558
spec 24108 13153 24109
subst 24087 24089 23393 24105 24110
refl 23949
law 24112
subst 24086 23947 23393 24111 24113
subst 23953 23954 23815 24084 24114
* 23810 1
+ 55 24075
= 24116 24117
spec 15319 23806 15320
spec 24118 23393 24119
subst 23812 23949 23815 24115 24120
subst 23812 23815 23737 23946 24121
* 23807 1301
* 23810 23330
= 24124 24116
refl 24123
law 24126
subst 24125 1301 23393 23715 24127
* 1 23330
= 23331 24129
= 1503 1
+ 23806 51
+ 23809 51
= 24133 1
+ 51 13185
+ 1 24135
+ 5 231
= 24137 14971
spec 34 1 4214
spec 33 51 24139
spec 24138 13185 24140
+ 13185 51
+ 1 24142
+ 15900 51
+ 5 24144
= 24145 8
+ 15900 1
+ 1 15900
= 24147 24148
spec 15 13185 4214
spec 24149 51 24150
refl 24143
law 24152
subst 24146 24142 24135 24151 24153
+ 23809 1
+ 5 24147
= 24155 24156
spec 22 13185 22698
spec 24157 51 24158
subst 24134 24143 24136 24154 24159
subst 24134 24136 23807 24141 24160
s 23806
= 1 24133
+ 23806 0
s 24164
+ 23809 0
s 24166
= 24167 193
add0 23806
law 24169
refl 24165
law 24171
subst 24168 24164 23806 24170 24172
addS 23806 0
law 24174
subst 24134 24165 24162 24173 24175
refl 24132
law 24177
subst 24163 24132 24162 24176 24178
= 1503 193
= 1406 1
* 23477 1
* 22884 5
= 24183 1
+ 55 1113
+ 237 23533
= 24186 1
+ 1 1113
+ 5 23533
= 24189 8
spec 23709 1 23710
refl 24188
law 24192
subst 24190 1113 13185 24191 24193
+ 1 23533
= 24186 24195
refl 24185
law 24197
subst 24196 55 1 17105 24198
subst 24187 24188 23806 24194 24199
* 22884 1
+ 55 16402
= 24201 24202
spec 15319 112 15320
spec 24203 1 24204
subst 24184 24185 23806 24200 24205
= 1406 64
refl 1162
law 24208
subst 24207 256 23477 23683 24209
subst 24181 24182 23806 24206 24210
refl 1300
law 24212
subst 24180 1162 23806 24211 24213
subst 24131 24162 24132 24179 24214
subst 24131 24132 23807 24161 24215
refl 1302
law 24217
subst 24130 1300 23807 24216 24218
subst 23805 24123 23808 24128 24219
subst 23805 23808 23737 24122 24220
refl 1303
law 24222
subst 23804 1302 23737 24221 24223
subst 23333 23738 23343 23803 24224
subst 23333 23343 1307 23733 24225
gen 24226
gen 24227
gen 24228
gen 24229
mp 1312 23329 24230
intro 24231
imp 1281 22141
all 24233
imp 24234 89
all 24235
imp 24236 89
imp 204 24237
all 24238
spec 24238 1 4214
spec 92 1 4214
mp 92 24240 24241
intro 24242
imp 1161 22141
all 24244
imp 24245 89
all 24246
imp 24247 89
imp 1237 24248
imp 24238 24249
all 24250
imp 255 1290
all 24252
imp 24253 89
all 24254
imp 24255 89
imp 97 24256
ind 24238
* 6 112
s 24259
* 24260 1
* 334 0
s 24262
= 24261 24263
imp 24264 89
all 24265
imp 24266 89
imp 255 24267
all 24268
spec 24254 0 4214
spec 181 1 4214
imp 97 186
imp 1081 24272
imp 108 18515
imp 2323 24274
all 24275
spec 125 193 4214
spec 24276 0 24277
spec 24273 1 24278
mp 255 24279 4214
mp 97 24280 10808
mp 180 24271 24281
intro 24282
dne 24283
intro 24284
gen 24285
mp 24269 24270 24286
intro 24287
intro 24288
mp 24257 24258 24289
spec 21405 5 21406
mp 102 24291 21408
mp 1237 24292 4214
mp 204 4214 24293
* 6547 17
s 24295
= 22151 24296
imp 24297 89
all 24298
imp 24299 89
imp 12593 24300
all 24301
imp 24302 89
all 24303
imp 24304 89
* 1242 5
= 24306 22341
imp 24307 89
all 24308
imp 24309 89
imp 24310 89
all 24311
* 1356 5
= 24313 22352
imp 24314 89
all 24315
imp 24316 89
imp 24317 89
all 24318
imp 24319 89
imp 12550 24320
imp 12414 24321
imp 20952 24322
imp 20945 24323
imp 20540 20994
imp 1104 24325
all 24326
* 1522 5
s 22377
= 24328 24329
imp 24330 89
all 24331
imp 24332 89
imp 24333 89
all 24334
imp 24335 89
imp 1237 24336
imp 10898 24337
imp 24327 24338
imp 20990 24339
all 24340
= 231 529
imp 24342 89
all 24343
imp 24344 89
= 59 274
imp 24346 89
all 24347
imp 24348 89
imp 1222 24349
imp 1104 24350
all 24351
* 1554 5
* 20264 1
s 24354
= 24353 24355
imp 24356 89
all 24357
imp 24358 89
imp 24359 89
all 24360
imp 24361 89
imp 1237 24362
imp 1233 24363
imp 24352 24364
imp 24345 24365
all 24366
all 24367
spec 1258 112 4214
spec 24368 17 24369
spec 24341 17 24370
spec 24324 5 24371
mp 1218 24372 4214
mp 1229 24373 4214
spec 92 17 4214
mp 12358 24374 24375
mp 1575 24376 4214
* 22481 17
s 24378
= 22509 24379
imp 24380 89
all 24381
imp 24382 89
imp 4017 24383
all 24384
imp 24385 89
all 24386
imp 24387 89
* 21188 1
* 21204 17
s 24390
= 24389 24391
imp 24392 89
all 24393
imp 24394 89
imp 3404 24395
all 24396
imp 24397 89
all 24398
imp 24399 89
* 127 24379
+ 24401 17
* 22481 24402
s 24403
= 22509 24404
imp 24405 89
all 24406
imp 24407 89
imp 4017 24408
all 24409
* 17 22341
+ 24411 1
spec 24398 24412 4214
* 1554 1
= 24414 5
imp 24415 89
all 24416
imp 24417 89
s 22582
* 22199 24419
* 112 24419
+ 24421 5
* 6547 24422
s 24423
= 1 24404
* 22481 1
s 24426
* 127 24427
+ 24428 1
* 22481 24429
s 24430
* 22483 24427
= 24431 24432
* 21204 1
s 24434
* 5 24435
+ 24436 1
* 21204 24437
s 24438
* 21204 5
s 24440
* 24441 24435
= 24439 24442
all 24443
spec 1269 6547 4214
spec 24444 112 24445
spec 24433 5 24446
refl 24424
law 24448
subst 24425 24424 24420 24447 24449
imp 11164 89
* 22483 24379
= 22509 24452
imp 24453 89
all 24454
imp 24455 89
* 21204 263
s 24457
= 24414 24458
imp 24459 89
all 24460
imp 24461 89
* 24458 5
= 24414 24463
imp 24464 89
all 24465
imp 24466 89
imp 24462 24467
= 22433 17
imp 24469 89
all 24470
imp 24471 89
= 22433 69
imp 24473 89
all 24474
imp 24475 89
imp 24472 24476
all 24477
* 193 448
s 24479
spec 1124 24480 4214
spec 24478 22199 24481
spec 24468 24419 24482
= 24389 24458
imp 24484 89
all 24485
imp 24486 89
imp 2972 24487
spec 24488 1 4214
spec 209 127 6848
spec 1126 127 6850
mp 4017 24491 4214
mp 11738 24490 24492
mp 24451 24493 4214
mp 3431 24489 24494
mp 22513 24483 24495
mp 24456 4214 24496
intro 24497
* 21204 112
s 24499
* 24458 24500
= 24389 24501
imp 24502 89
all 24503
imp 24504 89
subst 6898 1 127 4214 6900
* 449 274
s 24507
* 24508 1
= 24509 5
imp 24510 89
all 24511
imp 24512 89
* 24419 22199
= 1 24452
* 22483 1
* 1 22483
= 24516 24517
spec 66 22199 4214
spec 24518 24419 24519
refl 24420
law 24521
subst 24515 24420 24514 24520 24522
* 20234 1
= 24524 24379
imp 24525 89
all 24526
imp 24527 89
= 24509 24500
imp 24529 89
all 24530
imp 24531 89
* 24500 5
= 24509 24533
imp 24534 89
all 24535
imp 24536 89
imp 24532 24537
* 1017 291
s 24539
* 24540 1
= 24541 17
imp 24542 89
all 24543
imp 24544 89
= 24541 69
imp 24546 89
all 24547
imp 24548 89
imp 24545 24549
all 24550
spec 1124 20205 4214
spec 24551 24419 24552
spec 24538 22199 24553
* 20205 17
= 24555 24419
spec 24526 17 4214
mp 24556 24557 4214
intro 24558
mp 24528 24554 24559
subst 24513 24514 24420 24523 24560
subst 24505 127 1 24506 24561
mp 24456 4214 24562
intro 24563
mp 24451 24498 24564
intro 24565
dne 24566
subst 24418 24420 24424 24450 24567
intro 24568
gen 24569
mp 24410 24413 24570
intro 24571
mp 24400 4214 24572
intro 24573
gen 24574
mp 24309 4214 24575
intro 24576
dne 24577
mp 24388 4214 24578
intro 24579
gen 24580
mp 24312 24377 24581
intro 24582
dne 24583
mp 24305 4214 24584
intro 24585
gen 24586
mp 24236 24294 24587
intro 24588
dne 24589
intro 24590
intro 24591
gen 24592
mp 24251 24290 24593
mp 24239 24243 24594
intro 24595
intro 24596
gen 24597
gen 24598
mp 1299 24232 24599
intro 24600
s 148
* 17 24602
+ 24603 5
* 112 24604
s 24605
= 24606 1
* 17 17
* 5 24608
* 1 24609
+ 16666 13151
+ 24610 24611
+ 51 24612
s 1207
* 24614 24602
= 1 24615
= 24615 1
+ 51 13151
+ 51 16666
* 24618 24619
+ 51 13153
+ 51 15889
* 24621 24622
= 24623 1
+ 24610 13151
+ 24619 24625
* 5 23336
+ 24627 13153
+ 24622 24628
= 24629 1
+ 16666 24625
+ 51 24631
+ 15889 24628
+ 51 24633
= 24634 231
+ 24627 1
+ 15889 24636
+ 15889 1
+ 24627 24638
= 24637 24639
+ 15935 8
+ 15935 1
+ 5 24642
= 24641 24643
all 24644
spec 34 16666 4214
spec 24645 24610 24646
spec 24640 13151 24647
refl 24632
law 24649
subst 24635 24631 24612 24648 24650
+ 24622 1
+ 51 24638
= 24652 24653
spec 14973 16666 14974
spec 24654 24625 24655
subst 24630 24632 24613 24651 24656
* 51 24619
* 13151 24619
+ 24658 24659
* 51 24622
* 13153 24622
+ 24661 24662
= 24663 1
+ 24619 24659
+ 24622 24662
= 24666 24652
= 24662 1
+ 13151 24610
+ 13153 1
+ 1 13153
= 24670 24671
spec 15 13151 4214
spec 24672 24610 24673
* 13151 16666
+ 23629 24675
* 13153 51
* 13153 15889
+ 24677 24678
= 24679 1
+ 13151 24675
+ 13153 24678
= 24682 24670
= 24678 1
* 1 24608
* 5 24685
* 5 23335
* 17 24687
= 24688 1
* 64 24608
spec 16623 24608 16624
* 59 24608
* 69 23335
* 1 23335
= 24693 24694
refl 24692
law 24696
subst 24695 59 64 16669 24697
= 1 24693
spec 84 24608 16674
subst 24699 24692 24686 24700 24697
subst 24689 24692 24690 24698 24701
subst 24689 24690 24610 24691 24702
* 17 16666
* 5 24704
* 112 15889
* 17 24706
= 24707 70
= 24706 1
* 16666 17
* 15889 1
* 5 1113
= 24711 24712
spec 85 17 16436
spec 24713 17 24714
* 70 17
* 148 112
= 24717 13185
spec 13208 1 13209
refl 24716
law 24720
subst 24718 70 16666 24719 24721
= 1 24717
spec 23569 1 23570
spec 13176 17 24724
subst 24723 24716 24704 24725 24721
subst 24709 24716 24710 24722 24726
subst 24709 24710 24685 24715 24727
refl 24705
law 24729
subst 24708 24704 24685 24728 24730
spec 13219 16666 13220
subst 24684 24705 24686 24731 24732
subst 24684 24686 24610 24703 24733
refl 24681
law 24735
subst 24683 24675 24610 24734 24736
+ 1 24678
= 24679 24738
spec 53 13151 4214
refl 24676
law 24741
subst 24739 23629 13151 24740 24742
subst 24680 24681 24669 24737 24743
* 13153 231
+ 24677 13217
= 24745 24746
* 23355 8
* 23355 5
+ 24749 23563
= 24748 24750
all 24751
spec 74 13151 4214
spec 24752 51 24753
spec 24747 16666 24754
subst 24668 24676 24669 24744 24755
subst 24668 24669 24625 24674 24756
refl 24665
law 24758
subst 24667 24659 24625 24757 24759
+ 1 24662
= 24663 24761
= 24661 1
* 51 51
* 51 16666
+ 24764 24765
* 51 15889
+ 24764 24767
= 24768 1
+ 51 24765
+ 51 24767
= 24771 231
spec 56 16666 4214
refl 24770
law 24774
subst 24772 24765 16666 24773 24775
+ 1 24767
= 24768 24777
spec 56 51 4214
refl 24766
law 24780
subst 24778 24764 51 24779 24781
subst 24769 24770 24619 24776 24782
* 51 231
+ 24764 55
= 24784 24785
spec 16557 51 16558
spec 24786 16666 24787
subst 24763 24766 24619 24783 24788
refl 24660
law 24790
subst 24762 24658 24619 24789 24791
subst 24664 24665 24626 24760 24792
* 24621 1
+ 55 13217
= 24794 24795
spec 15319 13151 15320
spec 24796 24619 24797
subst 24624 24660 24626 24793 24798
subst 24624 24626 24613 24657 24799
* 24618 1260
* 24621 24602
= 24802 24794
= 24602 1
+ 16666 51
+ 1 15889
= 24638 24806
spec 15 16666 4214
spec 24807 51 24808
s 16666
+ 15889 51
= 1 24811
= 24811 1
+ 16666 0
s 24814
+ 15889 0
s 24816
= 24817 193
add0 16666
law 24819
refl 24815
law 24821
subst 24818 24814 16666 24820 24822
addS 16666 0
law 24824
subst 24813 24815 24810 24823 24825
refl 24805
law 24827
subst 24812 24805 24810 24826 24828
= 24602 193
refl 1260
law 24831
subst 24830 70 16666 24719 24832
subst 24804 24810 24805 24829 24833
subst 24804 24805 24619 24809 24834
refl 24801
law 24836
subst 24803 1260 24619 24835 24837
* 1 24602
= 24615 24839
= 24614 1
+ 13151 51
spec 24672 51 24673
s 13151
+ 13153 51
= 1 24845
= 24845 1
+ 13151 0
s 24848
+ 13153 0
s 24850
= 24851 193
add0 13151
law 24853
refl 24849
law 24855
subst 24852 24848 13151 24854 24856
addS 13151 0
law 24858
subst 24847 24849 24844 24857 24859
refl 24842
law 24861
subst 24846 24842 24844 24860 24862
= 24614 193
refl 1265
law 24865
subst 24864 69 13151 13210 24866
subst 24841 24844 24842 24863 24867
subst 24841 24842 24618 24843 24868
refl 1266
law 24870
subst 24840 1265 24618 24869 24871
subst 24617 24801 24620 24838 24872
subst 24617 24620 24613 24800 24873
subst 24616 1266 24613 24874 24871
+ 24612 51
+ 15889 13153
+ 24627 24877
+ 24878 51
= 24879 1
+ 51 24611
+ 24610 24881
+ 24627 231
+ 51 24636
= 24883 24884
* 17 23358
+ 24886 8
+ 24886 1
+ 5 24888
= 24887 24889
all 24890
spec 34 24610 4214
spec 24891 51 24892
spec 24885 24611 24893
+ 24611 51
+ 24610 24895
+ 24877 51
+ 24627 24897
= 24898 24636
= 24897 1
+ 16666 24618
+ 15889 231
= 24902 24653
spec 24645 51 24646
spec 24903 13151 24904
+ 16666 24842
+ 15889 24845
= 24907 24638
refl 24906
law 24909
subst 24908 24842 24618 24843 24910
+ 24877 1
+ 15889 24670
= 24912 24913
+ 15935 5
+ 24915 1
= 24916 24641
all 24917
spec 23 16666 4214
spec 24918 13151 24919
spec 24914 51 24920
subst 24900 24906 24901 24911 24921
subst 24900 24901 24881 24905 24922
refl 24896
law 24924
subst 24899 24895 24881 24923 24925
+ 24878 1
+ 24627 24912
= 24927 24928
+ 24886 5
+ 24930 1
= 24931 24887
all 24932
spec 23 24610 4214
spec 24933 24611 24934
spec 24929 51 24935
subst 24880 24896 24882 24926 24936
subst 24880 24882 24613 24894 24937
s 24612
= 1 24879
+ 24612 0
s 24941
+ 24878 0
s 24943
= 24944 193
add0 24612
law 24946
refl 24942
law 24948
subst 24945 24941 24612 24947 24949
addS 24612 0
law 24951
subst 24880 24942 24939 24950 24952
refl 24876
law 24954
subst 24940 24876 24939 24953 24955
= 24606 193
= 24605 1
* 1 13151
+ 24959 5
+ 1 24960
* 17 24961
* 5 13153
+ 24963 17
+ 5 24964
* 112 24965
= 24966 1
* 17 24960
+ 70 24968
* 112 24964
+ 148 24970
= 24971 1
+ 16666 24968
+ 15889 24970
= 24974 24638
= 24970 1
* 17 24959
+ 24977 69
* 112 24963
+ 24979 1207
= 24980 1
+ 24610 69
+ 24627 1207
= 24983 24636
refl 24982
law 24985
subst 24984 69 13151 13210 24986
+ 1 1207
= 24980 24988
= 24979 1
* 17 13151
* 1 24991
* 5 24004
= 24993 59
= 24004 1
* 13151 17
spec 13219 17 13220
* 69 17
= 24010 13185
refl 24998
law 25000
subst 24999 69 13151 13210 25001
= 1 24010
* 1207 1
* 112 70
= 25004 25005
spec 23569 5 23570
spec 25006 17 25007
subst 25003 24998 24991 25008 25001
subst 24995 24998 24996 25002 25009
subst 24995 24996 24609 24997 25010
refl 24992
law 25012
subst 24994 24991 24609 25011 25013
* 16666 13151
spec 24713 13151 24714
* 70 13151
* 148 13153
= 25018 23334
refl 25017
law 25020
subst 25019 70 16666 24719 25021
= 1 25018
spec 13176 13151 24724
subst 25023 25017 24977 25024 25021
subst 24990 25017 25015 25022 25025
subst 24990 25015 24992 25016 25026
subst 24990 24992 24610 25014 25027
refl 24978
law 25029
subst 24989 24977 24610 25028 25030
subst 24981 24982 24625 24987 25031
+ 24963 1
* 112 25033
+ 24979 1113
= 25034 25035
spec 23536 24959 23537
spec 25036 5 25037
subst 24976 24978 24625 25032 25038
refl 24973
law 25040
subst 24975 24968 24625 25039 25041
+ 1 24970
= 24971 25043
refl 24969
law 25045
subst 25044 70 16666 24719 25046
subst 24972 24973 24631 25042 25047
spec 23536 1 23537
spec 17086 24960 25049
subst 24967 24969 24631 25048 25050
subst 24967 24631 24612 24648 25051
= 24605 1113
= 24604 1
+ 24960 1
+ 24964 5
= 25056 1
+ 24959 13
+ 24963 8
+ 5 25033
= 25059 25060
* 17 23355
+ 25062 8
+ 25062 1
+ 5 25064
= 25063 25065
all 25066
spec 34 24959 4214
spec 25067 1 25068
spec 25061 5 25069
+ 24959 8
+ 24963 18
= 25072 25033
refl 25071
law 25074
subst 25073 8 13 22937 25075
+ 24964 1
+ 24963 25
= 25077 25078
+ 25062 5
+ 25080 1
= 25081 25063
all 25082
spec 23 24959 4214
spec 25083 5 25084
spec 25079 1 25085
subst 25057 25071 25058 25076 25086
subst 25057 25058 24961 25070 25087
= 24604 13
= 24603 1
* 5 24619
* 17 24622
= 25092 1
+ 5 24959
spec 22114 24959 22115
* 5 16666
+ 13020 25096
* 17 15889
+ 22751 25098
= 25099 1
+ 5 25096
+ 17 25098
= 25102 25
= 25098 1
* 64 17
spec 16623 17 16624
* 59 17
* 69 112
= 25108 13185
refl 25107
law 25110
subst 25109 59 64 16669 25111
= 1 25108
spec 84 17 16674
subst 25113 25107 25096 25114 25111
subst 25104 25107 25105 25112 25115
subst 25104 25105 24959 25106 25116
refl 25101
law 25118
subst 25103 25096 24959 25117 25119
+ 1 25098
= 25099 25121
refl 25097
law 25123
subst 25122 13020 5 22769 25124
subst 25100 25101 25094 25120 25125
spec 22776 16666 22777
subst 25093 25097 25094 25126 25127
subst 25093 25094 24960 25095 25128
= 24603 70
refl 1261
law 25131
subst 25130 1260 24619 24835 25132
subst 25090 25091 24960 25129 25133
refl 1262
law 25135
subst 25089 1261 24960 25134 25136
subst 25054 25055 24961 25088 25137
refl 1263
law 25139
subst 25053 1262 24961 25138 25140
subst 24958 24962 24612 25052 25141
refl 1264
law 25143
subst 24957 1263 24612 25142 25144
subst 24607 24939 24876 24956 25145
subst 24607 24876 24613 24938 25146
subst 24607 24613 1266 24875 25147
gen 25148
gen 25149
gen 25150
mp 1270 24601 25151
intro 25152
* 6342 5
* 20205 1
s 25155
= 25154 25156
imp 25157 89
all 25158
imp 25159 89
imp 25160 89
all 25161
imp 25162 89
= 58 263
imp 25164 89
all 25165
spec 20951 193 4214
spec 235 1 4214
mp 235 25167 25168
imp 1473 186
imp 20841 25170
spec 24276 17 24277
spec 25171 112 25172
+ 193 5
= 25174 17
spec 1279 5 4214
+ 6 17
= 25177 1
+ 51 13
+ 168 5
= 1 25180
= 25180 1
+ 51 17
+ 25183 5
= 25184 1
+ 51 18
= 25186 231
refl 14971
law 25188
subst 25187 8 13 22937 25189
+ 25183 1
+ 51 25
= 25191 25192
spec 14973 5 14974
spec 25193 1 25194
subst 25185 14971 25179 25190 25195
= 25180 13
= 168 1
+ 5 51
spec 22114 51 22115
+ 17 51
= 1 25201
= 25201 1
s 12777
s 12779
= 25205 193
refl 25204
law 25207
subst 25206 12777 5 13015 25208
addS 5 0
law 25210
subst 25203 25204 6 25209 25211
refl 25199
law 25213
subst 25202 25199 6 25212 25214
subst 25198 25199 14969 25200 25215
refl 7
law 25217
subst 25197 6 14969 25216 25218
subst 25182 14970 25179 25196 25219
subst 25181 7 25179 25220 25218
+ 231 5
spec 14973 1 14974
spec 14972 5 25223
= 25177 42
= 6 1
+ 1 51
spec 15 1 4214
spec 14 51 25228
= 1 25199
= 25199 1
+ 1 0
s 25232
= 25204 193
add0 1
law 25235
refl 25233
law 25237
subst 25234 25232 1 25236 25238
addS 1 0
law 25240
subst 25231 25233 193 25239 25241
refl 25227
law 25243
subst 25230 25227 193 25242 25244
subst 25226 25227 231 25229 25245
refl 25174
law 25247
subst 25225 193 231 25246 25248
subst 25178 25222 25179 25224 25249
subst 25178 25179 7 25221 25250
subst 25178 7 17 4214 25251
mp 25175 25176 25252
intro 25253
mp 1281 25173 25254
mp 2362 25255 4214
mp 12550 25169 25256
* 2936 5
s 24524
= 25258 25259
imp 25260 89
all 25261
imp 25262 89
imp 25263 89
all 25264
imp 25265 89
* 6342 1
* 6341 6341
* 6341 25268
s 25269
= 25267 25270
imp 25271 89
all 25272
= 231 6341
imp 25274 89
all 25275
imp 25276 89
spec 1205 1238 4214
spec 13958 263 13959
mp 13948 25279 13961
mp 20990 25280 4214
mp 25277 25278 25281
* 3359 5
s 24509
= 25283 25284
imp 25285 89
all 25286
imp 25287 89
imp 25288 89
all 25289
imp 25290 89
* 410 17
* 410 2935
* 25292 25293
+ 25294 5
* 2936 25295
= 25296 25259
imp 25297 89
all 25298
imp 25299 89
* 256 6341
* 17952 25301
+ 25302 1
spec 25289 25303 4214
* 6342 25303
* 20205 25302
s 25306
= 25305 25307
spec 25298 25302 4214
= 25296 1
* 6342 25302
+ 25311 25267
* 2936 25294
+ 25313 25258
= 25314 1
+ 25311 25270
* 2935 2935
* 2935 25317
s 25318
+ 25313 25319
= 25320 1
* 1355 25302
s 25322
+ 25311 25323
* 6382 25294
s 25325
+ 25313 25326
= 25327 1
+ 6342 1355
* 25329 25302
s 25330
+ 2936 6382
* 25332 25294
s 25333
* 1 25294
s 25335
= 25334 25336
= 1 20234
= 20234 1
+ 256 168
* 25340 448
s 25341
+ 410 256
* 25343 529
s 25344
= 25345 1
+ 6341 1355
s 25347
= 1 25332
+ 2936 1
+ 2935 1
s 25351
= 25350 25352
spec 11 6341 4214
spec 25353 1355 25354
refl 25329
law 25356
subst 25349 25329 25348 25355 25357
= 25345 193
* 25343 1
+ 1409 1162
= 25360 25361
+ 371 5
* 25363 1
+ 14087 59
= 25364 25365
all 25366
spec 80 256 4214
spec 25367 168 25368
spec 25362 448 25369
refl 25342
law 25371
subst 25359 25341 25347 25370 25372
subst 25346 25348 25329 25358 25373
s 13772
= 20234 25375
s 2052
= 1 25343
addS 256 17
law 25379
refl 25340
law 25381
subst 25378 25340 25377 25380 25382
= 371 193
+ 410 112
= 1 25385
refl 2052
law 25387
subst 25386 2052 127 4214 25388
refl 410
law 25390
subst 25384 127 2052 25389 25391
subst 22905 25377 25340 25383 25392
refl 20205
law 25394
subst 25376 410 25340 25393 25395
subst 25339 25342 25329 25374 25396
subst 25338 20205 25329 25397 25395
refl 25331
law 25399
subst 25337 25329 20205 25398 25400
+ 25311 25322
s 25402
+ 25313 25325
s 25404
= 25405 193
= 1 25333
* 25332 1
* 2936 1
* 6382 1
+ 25409 25410
= 25408 25411
+ 3359 5
* 25413 1
* 3359 1
+ 25415 59
= 25414 25416
all 25417
spec 80 6342 4214
spec 25418 1355 25419
spec 25412 25302 25420
refl 25330
law 25422
subst 25407 25330 25402 25421 25423
refl 25403
law 25425
subst 25406 25402 25330 25424 25426
addS 25311 25322
law 25428
subst 25328 25403 25331 25427 25429
subst 25328 25331 25307 25401 25430
+ 25313 193
= 25320 25432
= 1 25325
= 25325 1
* 168 17952
* 448 25301
* 25436 25437
* 529 25293
* 1 25439
= 25440 25318
* 256 25292
= 1 25442
= 25442 1
* 256 348
* 410 19460
= 25446 1409
refl 25445
law 25448
subst 25447 348 448 4214 25449
+ 24963 15889
+ 13151 25451
+ 5 25452
= 1 25446
= 25446 1
+ 5 13151
* 23477 25456
* 22884 23338
= 25458 1
+ 25456 25451
+ 23338 1
+ 17 24670
= 25461 25462
spec 22657 13151 22658
spec 25463 25451 25464
* 51 25456
* 112 25456
+ 25466 25467
* 51 23338
* 127 23338
+ 25469 25470
= 25471 1
+ 25456 25467
+ 23338 25470
= 25474 25461
= 25470 1
+ 15889 24963
+ 1 15935
= 24642 25478
spec 15 15889 4214
spec 25479 24963 25480
* 112 13151
+ 148 25482
* 127 13153
+ 146 25484
= 25485 1
+ 15889 25482
+ 15935 25484
= 25488 24642
= 25484 1
* 5 1207
* 17 17742
= 25492 70
refl 25491
law 25494
subst 25493 1207 13153 23711 25495
* 15889 17
* 15935 1
* 17 16402
= 25498 25499
spec 13177 112 13178
spec 25500 17 25501
* 148 17
* 146 112
= 25504 13185
refl 25503
law 25506
subst 25505 148 15889 24043 25507
= 1 25504
* 146 1
* 127 70
= 25510 25511
spec 16387 5 16388
spec 25512 17 25513
subst 25509 25503 25482 25514 25507
subst 25490 25503 25497 25508 25515
subst 25490 25497 25491 25502 25516
subst 25490 25491 24963 25496 25517
refl 25487
law 25519
subst 25489 25482 24963 25518 25520
+ 1 25484
= 25485 25522
refl 25483
law 25524
subst 25523 148 15889 24043 25525
subst 25486 25487 25477 25521 25526
* 127 25
+ 146 16402
= 25528 25529
* 263 8
+ 13181 16439
= 25531 25532
all 25533
spec 74 112 4214
spec 25534 5 25535
spec 25530 13151 25536
subst 25476 25483 25477 25527 25537
subst 25476 25477 25451 25481 25538
refl 25473
law 25540
subst 25475 25467 25451 25539 25541
+ 1 25470
= 25471 25543
= 25469 1
* 51 13151
+ 237 25546
+ 6315 24088
= 25548 1
+ 5 25546
+ 17 24088
= 25551 25
spec 56 13151 4214
refl 25550
law 25554
subst 25552 25546 13151 25553 25555
+ 1 24088
= 25548 25557
refl 25547
law 25559
subst 25558 237 5 16724 25560
subst 25549 25550 25456 25556 25561
spec 24108 13151 24109
subst 25545 25547 25456 25562 25563
refl 25468
law 25565
subst 25544 25466 25456 25564 25566
subst 25472 25473 25460 25542 25567
spec 24203 25456 24204
subst 25459 25468 25460 25568 25569
subst 25459 25460 25453 25465 25570
* 23477 348
* 22884 19460
= 25573 24201
= 19460 1
* 25183 5
* 23477 17
= 25577 1
+ 237 69
+ 6315 1207
= 25580 1
+ 5 69
+ 17 1207
= 25583 25
refl 25582
law 25585
subst 25584 69 13151 13210 25586
= 25580 24988
refl 25579
law 25589
subst 25588 237 5 16724 25590
subst 25581 25582 25456 25587 25591
= 24182 24185
spec 15319 17 15320
spec 25593 5 25594
subst 25578 25579 25456 25592 25595
= 19460 16666
= 256 1
spec 20656 51 20657
= 1 23666
= 23666 1
= 23670 193
add0 17
law 25603
refl 25205
law 25605
subst 25602 12779 17 25604 25606
addS 17 0
law 25608
subst 25601 25205 168 25607 25609
refl 25201
law 25611
subst 25600 25201 168 25610 25612
subst 25598 25201 25183 25599 25613
refl 348
law 25615
subst 25597 168 25183 25614 25616
subst 25575 25576 25456 25596 25617
refl 25572
law 25619
subst 25574 348 25456 25618 25620
* 1 19460
= 25446 25622
subst 25623 256 23477 23683 25449
subst 25455 25572 25457 25621 25624
subst 25455 25457 25453 25571 25625
subst 25454 25445 25453 25626 25449
+ 5 15889
* 25183 25628
+ 17 15935
* 23477 25630
= 25631 1
+ 13151 24963
+ 25628 25633
+ 13153 25062
+ 25630 25635
= 25636 1
+ 15889 25633
+ 5 25638
+ 15935 25635
+ 17 25640
= 25641 25
= 25640 1
+ 13151 25477
+ 15935 25062
+ 13153 25645
= 25646 24670
refl 25644
law 25648
subst 25647 25477 25451 25481 25649
+ 15935 24670
+ 13153 24642
= 25651 25652
+ 15891 8
+ 15891 1
+ 5 25655
= 25654 25656
all 25657
spec 34 15889 4214
spec 25658 13151 25659
spec 25653 24963 25660
subst 25643 25644 25452 25650 25661
refl 25639
law 25663
subst 25642 25638 25452 25662 25664
+ 25630 1
+ 17 24642
= 25666 25667
spec 22657 15889 22658
spec 25668 25633 25669
subst 25637 25639 25453 25665 25670
* 51 25628
* 17 25628
+ 25672 25673
* 51 25630
* 112 25630
+ 25675 25676
= 25677 1
+ 25628 25673
+ 25630 25676
= 25680 25666
= 25676 1
+ 69 25098
* 112 15935
+ 1207 25684
= 25685 1
+ 13151 25098
+ 13153 25684
= 25688 24670
= 25684 1
* 13151 112
spec 13219 112 13220
* 1207 127
= 25693 16480
refl 25108
law 25695
subst 25694 69 13151 13210 25696
= 1 25693
spec 25006 112 25007
subst 25698 25108 25098 25699 25696
subst 25690 25108 25691 25697 25700
subst 25690 25691 24963 25692 25701
refl 25687
law 25703
subst 25689 25098 24963 25702 25704
+ 1 25684
= 25685 25706
refl 25683
law 25708
subst 25707 69 13151 13210 25709
subst 25686 25687 25633 25705 25710
* 112 25
+ 1207 1113
= 25712 25713
spec 23536 5 23537
spec 25714 15889 25715
subst 25682 25683 25633 25711 25716
refl 25679
law 25718
subst 25681 25673 25633 25717 25719
+ 1 25676
= 25677 25721
= 25675 1
+ 237 24767
* 51 15935
+ 6315 25725
= 25726 1
+ 5 24767
+ 17 25725
= 25729 25
spec 56 15889 4214
refl 25728
law 25732
subst 25730 24767 15889 25731 25733
+ 1 25725
= 25726 25735
refl 25724
law 25737
subst 25736 237 5 16724 25738
subst 25727 25728 25628 25734 25739
spec 24108 15889 24109
subst 25723 25724 25628 25740 25741
refl 25674
law 25743
subst 25722 25672 25628 25742 25744
subst 25678 25679 25634 25720 25745
spec 25593 25628 25594
subst 25632 25674 25634 25746 25747
subst 25632 25634 25453 25671 25748
* 25183 17952
* 23477 25292
= 25751 24182
= 25292 1
* 23477 5
* 22884 17
= 25755 1
+ 237 148
+ 6315 146
= 25758 1
+ 5 148
+ 17 146
= 25761 25
refl 25760
law 25763
subst 25762 148 15889 24043 25764
+ 1 146
= 25758 25766
refl 25757
law 25768
subst 25767 237 5 16724 25769
subst 25759 25760 25628 25765 25770
spec 24203 5 24204
subst 25756 25757 25628 25771 25772
= 25292 16666
refl 17952
law 25775
subst 25774 256 23477 23683 25776
subst 25753 25754 25628 25773 25777
refl 25750
law 25779
subst 25752 17952 25628 25778 25780
* 1 25292
= 25442 25782
refl 25436
law 25784
subst 25783 168 25183 25614 25785
subst 25444 25750 25629 25781 25786
subst 25444 25629 25453 25749 25787
subst 25444 25453 25445 25627 25788
subst 25444 25445 6341 25450 25789
subst 25443 25436 6341 25790 25785
* 2935 1
= 25792 25318
= 1 25439
= 25439 1
* 448 256
* 25796 6341
* 529 410
* 25798 2935
* 1 2935
= 25799 25800
spec 13786 256 13787
refl 25797
law 25803
subst 25801 25796 6341 25802 25804
= 1 25799
* 25798 1
* 529 1409
= 25807 25808
spec 13817 256 13818
spec 25809 6341 25810
subst 25806 25797 25437 25811 25804
subst 25795 25797 25268 25805 25812
refl 25437
law 25814
subst 25794 25437 25268 25813 25815
refl 25269
law 25817
subst 25793 25268 25437 25816 25818
subst 25441 6341 25436 25791 25819
* 25292 1
* 6382 25821
* 25442 13133
= 25822 25823
* 20189 59
* 1406 16939
= 25825 25826
all 25827
* 15232 59
* 1973 70
= 25829 25830
all 25831
all 25832
spec 1213 168 4214
spec 25833 448 25834
spec 25828 17952 25835
spec 25824 25301 25836
subst 25435 25438 25269 25820 25837
refl 25322
law 25839
subst 25434 25322 25269 25838 25840
refl 25316
law 25842
subst 25433 25269 25322 25841 25843
subst 25321 25324 25307 25431 25844
+ 25313 1
= 25314 25846
refl 25312
law 25848
subst 25847 25267 25270 4214 25849
subst 25315 25316 25307 25845 25850
+ 25294 1
* 2936 25852
+ 25313 25409
= 25853 25854
* 3359 8
+ 25283 25415
= 25856 25857
all 25858
spec 74 6342 4214
spec 25859 25302 25860
spec 25855 1 25861
subst 25310 25312 25307 25851 25862
mp 25308 25309 25863
intro 25864
mp 25300 25304 25865
intro 25866
mp 25291 4214 25867
intro 25868
gen 25869
mp 25273 25282 25870
intro 25871
dne 25872
mp 25266 4214 25873
intro 25874
gen 25875
mp 25166 25257 25876
intro 25877
dne 25878
mp 25163 4214 25879
intro 25880
gen 25881
mp 1236 4214 25882
intro 25883
dne 25884
intro 25885
intro 25886
intro 25887
intro 25888
gen 25889
gen 25890
gen 25891
gen 25892
mp 1259 25153 25893
intro 25894
* 17742 69
= 25896 1
* 112 83
* 112 69
* 127 25899
= 25900 1
* 112 16622
* 146 148
= 1 25903
spec 25512 70 25513
refl 1209
law 25906
subst 25904 1209 25902 25905 25907
= 25900 16402
= 25899 1
* 17 148
= 1 25911
= 25911 1
= 25911 70
refl 16622
law 25915
subst 25914 70 16666 24719 25916
subst 25913 25096 24959 25117 25917
subst 25912 16622 24959 25918 25916
* 17 64
= 25482 1
* 1 69
= 25491 59
refl 25922
law 25924
subst 25923 69 13151 13210 25925
* 16666 5
spec 24713 5 24714
* 70 5
= 25503 16666
refl 25929
law 25931
subst 25930 70 16666 24719 25932
= 1 25503
spec 13176 5 24724
subst 25934 25929 25920 25935 25932
subst 25921 25929 25927 25933 25936
subst 25921 25927 25922 25928 25937
subst 25921 25922 24959 25926 25938
= 25899 1113
refl 83
law 25941
subst 25940 59 64 16669 25942
subst 25910 25920 24959 25939 25943
subst 25910 24959 16622 25919 25944
refl 25898
law 25946
subst 25909 83 16622 25945 25947
subst 25901 25902 1209 25908 25948
spec 24019 59 24020
subst 25897 25898 1209 25949 25950
gen 25951
gen 25952
gen 25953
gen 25954
mp 1214 25895 25955
intro 25956
spec 1196 1 4214
mp 1104 25958 4214
* 17 24608
s 25960
= 2000 25961
imp 25962 89
all 25963
imp 25964 89
s 59
* 6 25966
= 25967 1200
spec 25963 25966 4214
s 64
* 193 25970
* 1 1
* 1 25972
s 25973
= 25971 25974
subst 12349 5 193 4214 12579
* 6 5
s 25977
* 19867 25978
= 25979 1
+ 25972 25973
+ 25972 25981
+ 25972 25982
+ 1 25983
+ 1 25984
+ 1 25985
+ 51 25986
+ 51 25987
* 193 193
* 193 25989
s 25990
* 6 6
* 6 25992
s 25993
= 1 25994
= 25994 1
+ 25987 51
+ 1198 1199
+ 1198 25998
+ 1198 25999
+ 5 26000
+ 5 26001
+ 5 26002
+ 51 26003
+ 26004 51
= 26005 1
+ 25986 51
+ 51 26007
+ 26003 51
+ 51 26009
= 26010 231
= 26009 1
+ 51 25985
+ 1 26013
spec 24138 25985 24140
+ 25985 51
+ 1 26016
+ 26002 51
+ 5 26018
= 26019 8
= 26018 1
+ 51 25984
+ 1 26022
spec 24138 25984 24140
+ 25984 51
+ 1 26025
+ 26001 51
+ 5 26027
= 26028 8
= 26027 1
+ 51 25983
+ 1 26031
spec 24138 25983 24140
+ 25983 51
+ 1 26034
+ 26000 51
+ 5 26036
= 26037 8
= 26036 1
+ 51 25982
+ 25972 26040
+ 1198 231
+ 1198 1
+ 51 26043
= 26042 26044
+ 24608 8
+ 24608 1
+ 5 26047
= 26046 26048
all 26049
spec 34 25972 4214
spec 26050 51 26051
spec 26045 25982 26052
+ 25982 51
+ 25972 26054
+ 25999 51
+ 1198 26056
= 26057 26043
= 26056 1
+ 51 25981
+ 25972 26060
spec 26045 25981 26052
+ 25981 51
+ 25972 26063
+ 25998 51
+ 1198 26065
= 26066 26043
= 26065 1
+ 51 25973
+ 25972 26069
spec 26045 25973 26052
+ 25973 51
+ 25972 26072
+ 1199 51
+ 1198 26074
= 26075 26043
+ 1199 1
+ 1 1199
= 26077 26078
spec 15 25973 4214
spec 26079 51 26080
refl 26073
law 26082
subst 26076 26072 26069 26081 26083
+ 25998 1
+ 1198 26077
= 26085 26086
+ 24608 5
+ 26088 1
= 26089 26046
all 26090
spec 23 25972 4214
spec 26091 25973 26092
spec 26087 51 26093
subst 26068 26073 26070 26084 26094
subst 26068 26070 26060 26071 26095
refl 26064
law 26097
subst 26067 26063 26060 26096 26098
+ 25999 1
+ 1198 26085
= 26100 26101
spec 26091 25981 26092
spec 26102 51 26103
subst 26059 26064 26061 26099 26104
subst 26059 26061 26040 26062 26105
refl 26055
law 26107
subst 26058 26054 26040 26106 26108
+ 26000 1
+ 1198 26100
= 26110 26111
spec 26091 25982 26092
spec 26112 51 26113
subst 26039 26055 26041 26109 26114
subst 26039 26041 26031 26053 26115
refl 26035
law 26117
subst 26038 26034 26031 26116 26118
+ 26001 1
+ 5 26110
= 26120 26121
spec 22 25983 22698
spec 26122 51 26123
subst 26030 26035 26032 26119 26124
subst 26030 26032 26022 26033 26125
refl 26026
law 26127
subst 26029 26025 26022 26126 26128
+ 26002 1
+ 5 26120
= 26130 26131
spec 22 25984 22698
spec 26132 51 26133
subst 26021 26026 26023 26129 26134
subst 26021 26023 26013 26024 26135
refl 26017
law 26137
subst 26020 26016 26013 26136 26138
+ 26003 1
+ 5 26130
= 26140 26141
spec 22 25985 22698
spec 26142 51 26143
subst 26012 26017 26014 26139 26144
subst 26012 26014 25987 26015 26145
refl 26008
law 26147
subst 26011 26007 25987 26146 26148
+ 26004 1
+ 51 26140
= 26150 26151
spec 14973 25986 14974
spec 26152 51 26153
subst 26006 26008 25988 26149 26154
s 25987
= 1 26005
+ 25987 0
s 26158
+ 26004 0
s 26160
= 26161 193
add0 25987
law 26163
refl 26159
law 26165
subst 26162 26158 25987 26164 26166
addS 25987 0
law 26168
subst 26006 26159 26156 26167 26169
refl 25997
law 26171
subst 26157 25997 26156 26170 26172
= 25994 193
= 25993 1
+ 1 25972
+ 1 26176
+ 51 26177
* 231 26178
+ 5 1198
+ 5 26180
+ 51 26181
* 14969 26182
= 26183 1
+ 1 25982
+ 26178 26185
+ 5 25999
+ 26182 26187
= 26188 1
+ 26177 26185
+ 51 26190
+ 26181 26187
+ 51 26192
= 26193 231
= 26192 1
+ 26176 26185
+ 1 26196
+ 26180 26187
+ 5 26198
= 26199 8
= 26198 1
+ 25972 26185
+ 1 26202
+ 1198 26187
+ 5 26204
= 26205 8
+ 1198 8
+ 5 26043
= 26207 26208
spec 26050 1 26051
spec 26209 25982 26210
refl 26203
law 26212
subst 26206 26202 25984 26211 26213
+ 26180 1
= 26215 26208
spec 22 25972 22698
spec 26216 26185 26217
subst 26201 26203 25985 26214 26218
refl 26197
law 26220
subst 26200 26196 25985 26219 26221
+ 26181 1
+ 5 26215
= 26223 26224
spec 22 26176 22698
spec 26225 26185 26226
subst 26195 26197 25986 26222 26227
refl 26191
law 26229
subst 26194 26190 25986 26228 26230
+ 26182 1
+ 51 26223
= 26232 26233
spec 14973 26177 14974
spec 26234 26185 26235
subst 26189 26191 25987 26231 26236
* 51 26178
* 1 26178
+ 26238 26239
* 51 26182
* 5 26182
+ 26241 26242
= 26243 1
+ 26178 26239
+ 26182 26242
= 26246 26232
= 26242 1
* 1 26177
+ 52 26249
* 5 26181
+ 13020 26251
= 26252 1
+ 1 26249
+ 5 26251
= 26255 8
= 26251 1
* 1 26176
+ 25972 26258
* 5 26180
+ 1198 26260
= 26261 26043
* 5 8
+ 1198 59
= 26263 26264
spec 73 1 22797
spec 26265 25972 26266
refl 26259
law 26268
subst 26262 26258 25981 26267 26269
spec 26265 26176 26266
subst 26257 26259 25982 26270 26271
refl 26254
law 26273
subst 26256 26249 25982 26272 26274
+ 1 26251
= 26252 26276
refl 26250
law 26278
subst 26277 52 1 13023 26279
subst 26253 26254 26185 26275 26280
spec 22811 26177 22812
subst 26248 26250 26185 26281 26282
refl 26245
law 26284
subst 26247 26239 26185 26283 26285
+ 1 26242
= 26243 26287
= 26241 1
* 51 26177
+ 24764 26290
* 51 26181
+ 24764 26292
= 26293 1
+ 51 26290
+ 51 26292
= 26296 231
= 26292 1
* 51 26176
+ 55 26299
* 51 26180
+ 237 26301
= 26302 1
+ 1 26299
+ 5 26301
= 26305 8
= 26301 1
* 51 25972
+ 55 26308
* 51 1198
+ 237 26310
= 26311 1
+ 1 26308
+ 5 26310
= 26314 8
spec 56 25972 4214
refl 26313
law 26317
subst 26315 26308 25972 26316 26318
+ 1 26310
= 26311 26320
refl 26309
law 26322
subst 26321 55 1 17105 26323
subst 26312 26313 26176 26319 26324
spec 16557 1 16558
spec 16556 25972 26326
subst 26307 26309 26176 26325 26327
refl 26304
law 26329
subst 26306 26299 26176 26328 26330
+ 1 26301
= 26302 26332
refl 26300
law 26334
subst 26333 55 1 17105 26335
subst 26303 26304 26177 26331 26336
spec 16556 26176 26326
subst 26298 26300 26177 26337 26338
refl 26295
law 26340
subst 26297 26290 26177 26339 26341
+ 1 26292
= 26293 26343
refl 26291
law 26345
subst 26344 24764 51 24779 26346
subst 26294 26295 26178 26342 26347
spec 24786 26177 24787
subst 26289 26291 26178 26348 26349
refl 26240
law 26351
subst 26288 26238 26178 26350 26352
subst 26244 26245 26186 26286 26353
spec 15319 1 15320
spec 15318 26178 26355
subst 26184 26240 26186 26354 26356
subst 26184 26186 25987 26237 26357
* 231 25989
* 14969 25992
= 26360 15316
= 25992 1
* 231 231
* 14969 14969
= 26364 1
+ 231 26176
spec 14972 26176 25223
* 1 231
+ 24784 26368
* 51 14969
* 5 14969
+ 26370 26371
= 26372 1
+ 231 26368
+ 14969 26371
= 26375 14970
= 26371 1
+ 52 25972
+ 13020 1198
+ 1 1198
= 26379 26380
refl 26378
law 26382
subst 26381 52 1 13023 26383
spec 22811 1 22812
subst 26377 26378 26176 26384 26385
refl 26374
law 26387
subst 26376 26368 26176 26386 26388
+ 1 26371
= 26372 26390
= 26370 1
+ 24764 237
= 26393 1
+ 51 55
+ 51 237
= 26396 231
refl 26395
law 26398
subst 26397 55 1 17105 26399
+ 1 237
= 26393 26401
refl 24785
law 26403
subst 26402 24764 51 24779 26404
subst 26394 26395 231 26400 26405
spec 24786 1 24787
subst 26392 24785 231 26406 26407
refl 26369
law 26409
subst 26391 24784 231 26408 26410
subst 26373 26374 26366 26389 26411
spec 15318 231 26355
subst 26365 26369 26366 26412 26413
subst 26365 26366 26178 26367 26414
* 231 193
* 14969 6
= 26417 15316
refl 26416
law 26419
subst 26418 193 231 25246 26420
* 1 6
= 25992 26422
refl 25989
law 26424
subst 26423 193 231 25246 26425
subst 26362 26416 26363 26421 26426
subst 26362 26363 26178 26415 26427
refl 26359
law 26429
subst 26361 25989 26178 26428 26430
* 1 25992
= 25993 26432
refl 25990
law 26434
subst 26433 193 231 25246 26435
subst 26175 26359 26179 26431 26436
subst 26175 26179 25987 26358 26437
refl 25991
law 26439
subst 26174 25990 25987 26438 26440
subst 25996 26156 25997 26173 26441
subst 25996 25997 25988 26155 26442
subst 25995 25991 25988 26443 26440
+ 51 231
+ 51 26176
* 26445 26446
+ 51 14969
+ 51 26180
* 26448 26449
= 26450 1
+ 1 26185
+ 51 26452
+ 26446 26453
+ 5 26187
+ 51 26455
+ 26449 26456
= 26457 1
+ 26176 26453
+ 51 26459
+ 26180 26456
+ 51 26461
= 26462 231
= 26461 1
+ 25972 26453
+ 1 26465
+ 1198 26456
+ 5 26467
= 26468 8
= 26467 1
+ 25972 26452
+ 51 26471
+ 1198 26455
+ 51 26473
= 26474 231
= 26473 1
spec 26209 26185 26210
subst 26476 26203 25985 26214 26477
refl 26472
law 26479
subst 26475 26471 25985 26478 26480
spec 26045 26452 26052
subst 26470 26472 26013 26481 26482
refl 26466
law 26484
subst 26469 26465 26013 26483 26485
spec 26216 26453 26217
subst 26464 26466 26014 26486 26487
subst 26464 26014 25987 26015 26488
refl 26460
law 26490
subst 26463 26459 25987 26489 26491
+ 26449 1
+ 51 26215
= 26493 26494
spec 14973 26176 14974
spec 26495 26453 26496
subst 26458 26460 25988 26492 26497
* 51 26446
* 231 26446
+ 26499 26500
* 51 26449
* 14969 26449
+ 26502 26503
= 26504 1
+ 26446 26500
+ 26449 26503
= 26507 26493
= 26503 1
+ 1 25981
+ 26446 26510
+ 5 25998
+ 26449 26512
= 26513 1
+ 26176 26510
+ 51 26515
+ 26180 26512
+ 51 26517
= 26518 231
= 26517 1
+ 25972 26510
+ 1 26521
+ 1198 26512
+ 5 26523
= 26524 8
spec 26209 25981 26210
refl 26522
law 26527
subst 26525 26521 26185 26526 26528
spec 26216 26510 26217
subst 26520 26522 26452 26529 26530
refl 26516
law 26532
subst 26519 26515 26452 26531 26533
spec 26495 26510 26496
subst 26514 26516 26453 26534 26535
* 1 26446
+ 26499 26537
* 5 26449
+ 26502 26539
= 26540 1
+ 26446 26537
+ 26449 26539
= 26543 26493
= 26539 1
+ 52 26258
+ 13020 26260
= 26547 1
+ 1 26258
+ 5 26260
= 26550 8
refl 26549
law 26552
subst 26551 26258 25981 26267 26553
+ 1 26260
= 26547 26555
refl 26546
law 26557
subst 26556 52 1 13023 26558
subst 26548 26549 26510 26554 26559
spec 22811 26176 22812
subst 26545 26546 26510 26560 26561
refl 26542
law 26563
subst 26544 26537 26510 26562 26564
+ 1 26539
= 26540 26566
= 26502 1
+ 24764 26299
+ 24764 26301
= 26570 1
+ 51 26299
+ 51 26301
= 26573 231
refl 26572
law 26575
subst 26574 26299 26176 26328 26576
= 26570 26332
refl 26569
law 26579
subst 26578 24764 51 24779 26580
subst 26571 26572 26446 26577 26581
spec 24786 26176 24787
subst 26568 26569 26446 26582 26583
refl 26538
law 26585
subst 26567 26499 26446 26584 26586
subst 26541 26542 26511 26565 26587
spec 15318 26446 26355
subst 26509 26538 26511 26588 26589
subst 26509 26511 26453 26536 26590
refl 26506
law 26592
subst 26508 26500 26453 26591 26593
+ 1 26503
= 26504 26595
refl 26501
law 26597
subst 26596 26499 26446 26584 26598
subst 26505 26506 26454 26594 26599
* 26448 1
+ 55 15316
= 26601 26602
spec 15319 231 15320
spec 26603 26446 26604
subst 26451 26501 26454 26600 26605
subst 26451 26454 25988 26498 26606
* 193 1
s 26608
* 26445 26609
* 26448 25978
= 26611 26601
= 25978 1
+ 26176 51
+ 26180 51
= 26615 1
+ 51 25972
+ 1 26617
spec 24138 25972 24140
+ 25972 51
+ 1 26620
+ 1198 51
+ 5 26622
= 26623 8
= 26043 26380
spec 15 25972 4214
spec 26625 51 26626
refl 26621
law 26628
subst 26624 26620 26617 26627 26629
spec 26216 51 26217
subst 26616 26621 26618 26630 26631
subst 26616 26618 26446 26619 26632
s 26176
= 1 26615
+ 26176 0
s 26636
+ 26180 0
s 26638
= 26639 193
add0 26176
law 26641
refl 26637
law 26643
subst 26640 26636 26176 26642 26644
addS 26176 0
law 26646
subst 26616 26637 26634 26645 26647
refl 26614
law 26649
subst 26635 26614 26634 26648 26650
= 25978 193
= 25977 1
* 231 1
* 14969 5
= 26655 1
+ 55 25972
+ 237 1198
= 26658 26380
refl 26657
law 26660
subst 26659 55 1 17105 26661
spec 15318 1 26355
subst 26656 26657 26176 26662 26663
= 25977 64
refl 26608
law 26666
subst 26665 193 231 25246 26667
subst 26653 26654 26176 26664 26668
refl 26609
law 26670
subst 26652 26608 26176 26669 26671
subst 26613 26634 26614 26651 26672
subst 26613 26614 26446 26633 26673
refl 26610
law 26675
subst 26612 26609 26446 26674 26676
* 1 25978
= 25979 26678
s 193
= 19867 1
+ 231 51
+ 14969 51
= 26683 1
+ 51 25227
+ 51 25199
= 26686 231
refl 26685
law 26688
subst 26687 25227 231 25229 26689
spec 14972 51 25223
subst 26684 26685 26445 26690 26691
s 231
= 1 26683
+ 231 0
s 26695
+ 14969 0
s 26697
= 26698 193
add0 231
law 26700
refl 26696
law 26702
subst 26699 26695 231 26701 26703
addS 231 0
law 26705
subst 26684 26696 26693 26704 26706
refl 26682
law 26708
subst 26694 26682 26693 26707 26709
= 19867 193
refl 26680
law 26712
subst 26711 193 231 25246 26713
subst 26681 26693 26682 26710 26714
subst 26681 26682 26445 26692 26715
* 26680 26609
refl 26717
law 26718
subst 26679 26680 26445 26716 26719
subst 25980 26610 26447 26677 26720
subst 25980 26447 25988 26607 26721
subst 25980 25988 25991 26444 26722
subst 25975 193 5 25976 26723
mp 25968 25969 26724
intro 26725
mp 25965 4214 26726
intro 26727
gen 26728
mp 196 25959 26729
intro 26730
dne 26731
intro 26732
gen 26733
mp 1206 25957 26734
intro 26735
spec 13066 1 13067
mp 1104 26737 4214
mp 10579 26738 10842
intro 26739
mp 192 10854 26740
intro 26741
gen 26742
mp 1197 26736 26743
intro 26744
imp 1184 89
all 26746
= 21426 17
imp 26748 89
all 26749
imp 26750 89
imp 26751 89
imp 1454 26752
imp 26753 89
imp 26754 89
all 26755
imp 26756 89
* 193 5
spec 1174 26758 4214
spec 26757 17 26759
imp 1462 89
all 26761
imp 26762 89
spec 26761 1 4214
imp 21433 1462
* 1239 1
+ 26766 5
= 26767 448
imp 26768 89
all 26769
imp 26770 89
imp 26771 89
imp 6035 26772
imp 26773 89
imp 26774 6044
all 26775
= 1177 529
imp 26777 89
all 26778
imp 26779 89
imp 26780 89
imp 338 26781
imp 26782 89
= 529 340
imp 26784 89
all 26785
imp 26786 89
imp 26787 89
imp 338 26788
imp 26789 89
imp 26783 26790
all 26791
all 26792
spec 1188 112 4214
spec 26793 17 26794
spec 26776 5 26795
spec 26765 1 26796
mp 1184 26797 4214
mp 347 26764 26798
intro 26799
mp 26763 4214 26800
intro 26801
gen 26802
mp 26747 26760 26803
intro 26804
dne 26805
gen 26806
gen 26807
gen 26808
mp 1195 26745 26809
intro 26810
mp 1183 4214 21556
intro 26812
dne 26813
mp 338 4214 26814
mp 1181 4214 4214
intro 26816
intro 26817
mp 1183 4214 26818
intro 26819
dne 26820
spec 267 1 4214
= 1 21569
subst 26823 1177 127 4214 21577
subst 17927 1177 340 21578 26824
mp 341 26822 26825
intro 26826
mp 269 4214 26827
intro 26828
gen 26829
mp 1180 26821 26830
intro 26831
dne 26832
mp 344 26815 26833
intro 26834
intro 26835
gen 26836
gen 26837
gen 26838
gen 26839
mp 1189 26811 26840
intro 26841
= 1163 168
imp 26843 89
all 26844
imp 26845 89
imp 26846 89
imp 1161 26847
imp 26848 89
imp 26849 89
all 26850
imp 26851 89
imp 1173 26852
all 26853
= 7 168
imp 26855 89
all 26856
imp 26857 89
+ 2000 5
= 26859 0
imp 26860 89
all 26861
imp 26862 89
imp 26863 89
imp 26858 26864
imp 26865 89
imp 26866 89
all 26867
imp 26868 89
ind 1173
+ 58 0
= 26871 0
imp 26872 89
all 26873
imp 26874 89
imp 26875 89
imp 235 26876
imp 26877 89
spec 26867 0 4214
mp 235 4214 25168
* 193 0
+ 26881 0
= 26882 0
spec 26873 0 4214
* 6 0
+ 26885 0
= 26886 1
mul0 193
law 26888
add0 26881
law 26890
subst 26887 26881 0 26889 26891
mp 26883 26884 26892
intro 26893
mp 26875 26880 26894
intro 26895
mp 26878 26879 26896
intro 26897
mp 26869 26870 26898
+ 1409 5
= 26900 256
imp 26901 89
all 26902
imp 26903 89
imp 26904 89
imp 12593 26905
imp 26906 89
imp 26907 89
all 26908
imp 26909 89
mp 1167 4214 4214
intro 26911
intro 26912
mp 1169 4214 26913
intro 26914
dne 26915
+ 14087 5
= 26917 410
imp 26918 89
all 26919
imp 26920 89
imp 26921 89
imp 4017 26922
imp 26923 89
imp 26924 89
all 26925
imp 26926 89
= 6 256
imp 26928 89
= 11614 410
imp 26930 89
all 26931
imp 26932 89
+ 1409 168
= 26934 256
imp 26935 89
all 26936
imp 26937 89
imp 26938 89
imp 26933 26939
imp 26940 89
spec 26925 6 4214
imp 25198 89
imp 26943 11677
imp 18515 26944
spec 210 6 4214
spec 26945 256 26946
mp 20858 26947 4214
mp 26929 26948 4214
mp 26933 4214 26949
+ 1162 6
= 26951 168
spec 26936 1 4214
+ 1406 168
= 26954 1
s 1163
s 21599
= 26957 193
refl 26956
law 26959
subst 26958 1163 17 4214 26960
addS 1162 5
law 26962
subst 26955 26956 168 26961 26963
mp 26952 26953 26964
intro 26965
mp 26938 26950 26966
intro 26967
mp 26941 26942 26968
intro 26969
mp 26927 4214 26970
intro 26971
+ 1409 0
= 26973 256
imp 26974 89
all 26975
imp 26976 89
imp 26977 89
imp 13952 26978
imp 26979 89
spec 26925 0 4214
spec 235 112 4214
mp 13952 4214 26982
* 256 193
+ 26984 0
= 26985 168
spec 26975 193 4214
+ 22002 0
= 26988 1
+ 1162 256
= 21847 1
+ 64 1
+ 64 168
= 26992 26993
= 1 410
= 1 168
refl 6
law 26997
subst 26996 6 256 4214 26998
refl 256
law 27000
subst 26995 256 6 26999 27001
+ 58 6
refl 27003
law 27004
subst 26994 6 256 27002 27005
subst 26991 26951 168 26964 27006
mulS 256 1
law 27008
add0 26984
law 27010
subst 26989 26984 26990 27009 27011
subst 26989 26990 168 27007 27012
mp 26986 26987 27013
intro 27014
mp 26977 26983 27015
intro 27016
mp 26980 26981 27017
intro 27018
mp 26927 4214 27019
intro 27020
mp 26929 26972 27021
intro 27022
dne 27023
mp 26927 4214 27024
intro 27025
gen 27026
mp 1166 26916 27027
intro 27028
dne 27029
intro 27030
mp 1169 4214 21738
intro 27032
dne 27033
mp 1161 27031 27034
mp 26910 4214 27035
intro 27036
gen 27037
mp 1172 4214 27038
intro 27039
dne 27040
intro 27041
gen 27042
mp 26854 26899 27043
gen 27044
mp 1175 26842 27045
intro 27046
imp 11682 1143
imp 1104 27048
all 27049
imp 27050 1147
imp 27051 89
imp 27052 89
imp 1104 27053
imp 27054 89
imp 27055 89
all 27056
imp 27057 89
imp 1155 27058
all 27059
imp 10776 1143
imp 1104 27061
all 27062
imp 27063 200
imp 27064 89
imp 27065 89
imp 1104 27066
imp 27067 89
imp 27068 89
all 27069
imp 27070 89
ind 1155
= 59 168
imp 27073 89
all 27074
imp 27075 89
imp 10776 27076
imp 1104 27077
all 27078
imp 102 89
imp 27079 27080
imp 27081 89
imp 27082 89
imp 235 27083
imp 27084 89
spec 27069 193 4214
= 231 0
imp 27087 89
all 27088
imp 27089 89
spec 181 0 4214
imp 108 1104
imp 1100 27092
all 27093
spec 125 51 4214
spec 27094 1 27095
spec 27093 0 27096
mp 1104 27097 4214
mp 10776 27098 4214
mp 27090 27091 27099
intro 27100
dne 27101
intro 27102
intro 27103
gen 27104
mp 27079 4214 27105
mp 102 27106 21408
intro 27107
mp 27082 26880 27108
intro 27109
mp 27085 27086 27110
intro 27111
mp 27071 27072 27112
= 8 410
imp 27114 89
all 27115
imp 27116 89
imp 27117 1143
imp 1104 27118
all 27119
imp 1473 89
imp 27120 27121
imp 27122 89
imp 27123 89
imp 1104 27124
imp 27125 89
imp 27126 89
all 27127
imp 27128 89
* 5 168
= 231 27130
imp 27131 89
all 27132
imp 27133 89
* 17 256
= 59 27135
imp 27136 89
all 27137
imp 27138 89
imp 11682 27139
imp 1104 27140
all 27141
= 113 27130
imp 27143 89
all 27144
imp 27145 89
imp 27146 89
imp 27142 27147
imp 27148 89
imp 27149 89
imp 27134 27150
imp 27151 89
spec 27127 26422 4214
= 231 168
imp 27154 89
all 27155
imp 27156 89
spec 1111 1 4214
spec 1110 6 27158
mp 1104 27159 4214
spec 235 5 4214
mp 27157 27160 27161
mp 27134 4214 27162
imp 26996 89
= 70 112
imp 27165 89
all 27166
imp 27167 89
= 70 148
imp 27169 89
all 27170
imp 27171 89
imp 27168 27172
spec 1124 1 4214
spec 1123 5 27174
spec 27173 168 27175
imp 1222 1274
imp 1104 27177
spec 27178 1 4214
mp 1104 27179 4214
spec 1126 17 6850
spec 209 168 6848
mp 11682 27182 4214
mp 27164 27183 4214
mp 1161 27181 27184
mp 1139 27180 27185
mp 1143 27176 27186
mp 27139 4214 27187
intro 27188
= 64 27130
spec 27137 5 4214
= 16666 27135
subst 6898 1 168 4214 6900
* 1 256
= 1162 27194
spec 66 168 4214
spec 27195 5 27196
subst 27192 168 1 27193 27197
mp 27190 27191 27198
intro 27199
mp 27139 4214 27200
intro 27201
mp 27164 27189 27202
intro 27203
dne 27204
intro 27205
intro 27206
gen 27207
mp 27142 4214 27208
= 8 27130
imp 27210 89
all 27211
imp 27212 89
spec 20648 1 20649
spec 22242 26422 27214
mp 121 27215 4214
spec 1134 1 4214
spec 1133 6 27217
mp 27157 27218 27161
mp 27213 27216 27219
mp 27146 27209 27220
intro 27221
mp 27149 27163 27222
intro 27223
mp 27152 27153 27224
intro 27225
intro 27226
mp 121 4214 4214
intro 27228
intro 27229
mp 1148 4214 27230
intro 27231
dne 27232
mp 121 27227 27233
intro 27234
mp 1146 4214 4214
intro 27236
intro 27237
mp 1148 4214 27238
intro 27239
dne 27240
mp 1146 27235 27241
intro 27242
mp 1149 4214 4214
intro 27244
intro 27245
mp 1151 4214 27246
intro 27247
dne 27248
mp 1149 27243 27249
intro 27250
mp 1151 4214 20819
intro 27252
dne 27253
mp 1104 27251 27254
intro 27255
mp 1152 27256 4214
mp 27129 4214 27257
intro 27258
gen 27259
mp 1154 4214 27260
intro 27261
dne 27262
intro 27263
gen 27264
mp 27060 27113 27265
gen 27266
mp 1157 27047 27267
intro 27268
+ 22751 1
= 27270 69
imp 27271 89
all 27272
imp 27273 89
= 25 22751
imp 27275 89
all 27276
imp 27277 89
= 113 23522
imp 27279 89
all 27280
imp 27281 89
+ 23522 1
= 27283 5
imp 27284 89
all 27285
imp 27286 89
imp 27287 121
imp 27282 27288
spec 22243 13020 22244
spec 27289 59 27290
= 5 13020
spec 22095 13020 22096
= 1 22751
refl 13020
law 27295
subst 27294 13020 5 22769 27296
mp 27292 27293 27297
mp 27278 27291 27298
= 27283 148
imp 27300 89
all 27301
imp 27302 89
imp 1104 27303
imp 12358 27304
= 147 23533
imp 27306 89
all 27307
imp 27308 89
imp 108 27309
imp 12414 27310
all 27311
= 2661 112
imp 27313 89
all 27314
imp 27315 89
+ 13156 1
= 27317 148
imp 27318 89
all 27319
imp 27320 89
imp 108 27321
imp 27316 27322
all 27323
all 27324
spec 157 5 4214
spec 27325 5 27326
spec 27312 51 27327
spec 27305 1 27328
mp 12749 27329 20852
mp 1104 27330 4214
mp 27274 27299 27331
intro 27332
gen 27333
gen 27334
mp 1135 27269 27335
intro 27336
+ 25201 1
= 27338 25199
imp 27339 89
all 27340
imp 27341 89
= 15391 18
imp 27343 89
all 27344
imp 27345 89
imp 27346 22240
all 27347
spec 166 5 4214
spec 27348 1 27349
spec 164 51 27350
= 169 25199
imp 27352 89
all 27353
imp 27354 89
= 27338 168
imp 27356 89
all 27357
imp 27358 89
+ 23666 1
= 27360 256
imp 27361 89
all 27362
imp 27363 89
= 27360 5
imp 27365 89
all 27366
imp 27367 89
imp 18515 27368
imp 27364 27369
+ 22906 1
= 27371 17
imp 27372 89
all 27373
imp 27374 89
= 27371 5
imp 27376 89
all 27377
imp 27378 89
imp 108 27379
imp 27375 27380
all 27381
spec 125 25199 4214
spec 27382 6 27383
spec 27370 25227 27384
= 25199 6
imp 25203 27368
spec 110 25199 4214
spec 27387 6 27388
subst 26996 6 14969 25216 26998
subst 25203 14969 6 27390 25200
mp 27386 27389 27391
mp 27359 27385 27392
= 7 25199
imp 27394 89
all 27395
imp 27396 89
= 273 168
imp 27398 89
all 27399
imp 27400 89
imp 186 18515
imp 27401 27402
spec 18520 193 18521
spec 27403 25227 27404
mp 173 27405 4214
= 193 25227
imp 25226 186
spec 110 193 4214
spec 27408 25227 27409
subst 25230 25227 231 25229 25244
subst 25226 231 25227 27411 25246
mp 27407 27410 27412
mp 27397 27406 27413
mp 27355 27393 27414
mp 27342 27351 27415
intro 27416
gen 27417
gen 27418
mp 1128 27337 27419
intro 27420
= 16402 1207
imp 27422 89
all 27423
imp 27424 89
* 112 64
= 27426 69
spec 27423 64 4214
* 127 13151
= 27429 1
* 1113 5
* 23533 17
= 27432 16666
refl 27431
law 27434
subst 27433 1113 17 4214 27435
= 1 27432
spec 16387 1 16388
spec 23568 5 27438
subst 27437 27431 27426 27439 27435
subst 27430 27431 69 27436 27440
mp 27427 27428 27441
intro 27442
mp 27425 4214 27443
intro 27444
gen 27445
mp 1116 4214 27446
intro 27447
dne 27448
intro 27449
gen 27450
gen 27451
gen 27452
mp 1125 27421 27453
intro 27454
+ 24764 1
= 27456 69
imp 27457 89
all 27458
imp 27459 89
= 231 24764
imp 27461 89
all 27462
imp 27463 89
= 27456 5
imp 27465 89
all 27466
imp 27467 89
imp 27468 1104
imp 27464 27469
spec 27094 24764 27095
spec 27470 59 27471
= 51 24764
= 51 1
imp 27474 1104
spec 110 51 4214
spec 27475 24764 27476
= 1 24764
refl 24764
law 27479
subst 27478 24764 51 24779 27480
mp 27473 27477 27481
mp 27464 27472 27482
= 27456 148
imp 27484 89
all 27485
imp 27486 89
imp 1104 27487
imp 1336 27488
= 22300 23533
imp 27490 89
all 27491
imp 27492 89
imp 108 27493
imp 1218 27494
all 27495
spec 22315 5 22316
spec 27496 51 27497
spec 27489 1 27498
mp 1100 27499 4214
mp 1104 27500 4214
mp 27460 27483 27501
intro 27502
intro 27503
gen 27504
gen 27505
mp 1112 27455 27506
intro 27507
= 51 320
imp 27509 89
all 27510
imp 27511 89
imp 27512 89
imp 319 27513
imp 27514 89
= 51 340
imp 27516 89
all 27517
imp 27518 89
imp 27519 89
imp 338 27520
imp 27521 89
= 51 359
imp 27523 89
all 27524
imp 27525 89
imp 27526 89
imp 357 27527
imp 27528 89
imp 27522 27529
imp 1081 27530
all 27531
all 27532
imp 27515 89
imp 27533 27534
imp 27535 89
imp 27536 89
imp 27515 27537
imp 27538 89
imp 27539 89
all 27540
imp 27541 89
spec 1094 51 4214
s 24764
= 315 27544
imp 27545 89
all 27546
imp 27547 89
* 1 27544
+ 27549 51
= 51 27550
imp 27551 89
all 27552
imp 27553 89
imp 27554 89
imp 27548 27555
imp 27556 89
* 168 51
s 27558
= 7 27559
imp 27560 89
all 27561
imp 27562 89
* 1 27559
+ 27564 5
= 51 27565
imp 27566 89
all 27567
imp 27568 89
imp 27569 89
imp 27563 27570
imp 27571 89
* 351 51
s 27573
= 350 27574
imp 27575 89
all 27576
imp 27577 89
* 1 27574
+ 27579 348
= 51 27580
imp 27581 89
all 27582
imp 27583 89
imp 27584 89
imp 27578 27585
imp 27586 89
imp 27572 27587
imp 1081 27588
all 27589
all 27590
imp 27557 89
imp 27591 27592
imp 27593 89
imp 27594 89
imp 27557 27595
imp 27596 89
spec 27540 51 4214
+ 314 0
= 27599 27544
spec 27546 0 4214
= 27599 1
+ 51 51
= 1 27544
= 27544 1
= 1 27603
= 27603 1
+ 51 0
s 27608
= 27609 193
refl 27609
law 27611
subst 27610 27608 51 12601 27612
addS 51 0
law 27614
subst 27607 27609 314 27613 27615
refl 27603
law 27617
subst 27606 27603 314 27616 27618
= 27544 193
refl 27544
law 27621
subst 27620 24764 51 24779 27622
subst 27605 314 27603 27619 27623
subst 27604 27544 27603 27624 27622
+ 27603 0
add0 27603
law 27627
= 27599 25232
refl 27599
law 27630
subst 27629 314 27603 27619 27631
subst 27602 27626 27603 27628 27632
subst 27602 27603 27544 27625 27633
mp 27600 27601 27634
intro 27635
mp 27548 4214 27636
* 0 27544
+ 27638 51
= 51 27639
spec 27552 0 4214
= 1 27639
= 27639 1
+ 0 51
spec 3 51 4214
= 27639 25227
= 27638 1
* 0 27603
spec 49 27603 4214
= 27638 48
refl 27638
law 27651
subst 27650 27544 27603 27624 27652
subst 27647 27648 0 27649 27653
refl 27639
law 27655
subst 27646 27638 0 27654 27656
subst 27643 27644 51 27645 27657
subst 27642 27639 51 27658 27656
mp 27640 27641 27659
intro 27660
mp 27554 27637 27661
intro 27662
mp 27557 4214 27663
mp 27591 4214 20902
mp 27557 27665 27663
intro 27666
mp 27594 27664 27667
intro 27668
mp 27597 27598 27669
intro 27670
mp 27542 27543 27671
intro 27672
mp 1096 27508 27673
intro 27674
mp 976 4214 10609
spec 18520 1 18521
spec 24275 5 27677
mp 186 27678 4214
mp 204 27679 4214
mp 12744 20888 27680
intro 27681
dne 27682
intro 27683
mp 1071 27676 27684
intro 27685
intro 27686
gen 27687
gen 27688
mp 1077 27675 27689
intro 27690
= 0 244
imp 27692 89
all 27693
imp 27694 89
imp 27695 89
imp 242 27696
imp 27697 89
= 0 265
imp 27699 89
all 27700
imp 27701 89
imp 27702 89
imp 262 27703
imp 27704 89
imp 10392 640
imp 27706 89
imp 27707 89
imp 8131 27708
imp 27709 89
imp 27710 89
all 27711
imp 27712 89
imp 27713 89
all 27714
imp 27715 89
* 371 291
s 27717
= 7 27718
imp 27719 89
all 27720
imp 27721 89
* 1 27718
+ 27723 5
= 540 27724
imp 27725 89
all 27726
imp 27727 89
imp 27728 89
imp 27722 27729
imp 27730 89
imp 27731 668
imp 27732 89
imp 27733 89
imp 27716 27734
imp 27735 89
imp 27736 89
all 27737
imp 27738 89
imp 27739 89
all 27740
imp 27741 89
= 0 690
imp 27743 89
all 27744
imp 27745 89
imp 27746 89
imp 688 27747
imp 27748 89
imp 27749 89
imp 27742 27750
imp 27751 89
imp 27752 89
imp 27705 27753
imp 27754 89
imp 27755 89
all 27756
imp 27757 89
imp 27758 89
all 27759
imp 27760 89
imp 255 27761
all 27762
imp 27763 89
imp 27698 27764
imp 27765 89
imp 27766 89
imp 27698 27767
imp 27768 89
imp 27769 89
all 27770
imp 27771 89
spec 968 0 4214
* 51 0
s 27774
= 231 27775
imp 27776 89
all 27777
imp 27778 89
* 1 27775
+ 27780 0
= 0 27781
imp 27782 89
all 27783
imp 27784 89
imp 27785 89
imp 27779 27786
imp 27787 89
* 256 0
s 27789
= 169 27790
imp 27791 89
all 27792
imp 27793 89
* 1 27790
+ 27795 17
= 0 27796
imp 27797 89
all 27798
imp 27799 89
imp 27800 89
imp 27794 27801
imp 27802 89
* 682 0
s 27804
= 681 27805
imp 27806 89
all 27807
imp 27808 89
* 1 27805
+ 27810 18
= 0 27811
imp 27812 89
all 27813
imp 27814 89
imp 27815 89
imp 27809 27816
imp 27817 89
imp 27818 89
imp 3383 27819
imp 27820 89
imp 27821 89
imp 27803 27822
imp 27823 89
imp 27824 89
all 27825
imp 27826 89
imp 27827 89
all 27828
imp 27829 89
imp 255 27830
all 27831
imp 27832 89
imp 27788 27833
imp 27834 89
imp 27835 89
imp 27788 27836
imp 27837 89
spec 27770 0 4214
spec 235 27774 4214
mp 27779 4214 27840
* 0 27775
+ 27842 0
= 0 27843
spec 27783 0 4214
= 1 27843
= 27843 1
+ 0 0
= 27843 25232
= 27842 1
* 0 51
spec 49 51 4214
= 27842 48
= 27775 193
mul0 51
law 27855
refl 27775
law 27857
subst 27854 27774 0 27856 27858
refl 27842
law 27860
subst 27853 27775 51 27859 27861
subst 27850 27851 0 27852 27862
refl 27843
law 27864
subst 27849 27842 0 27863 27865
subst 27847 27848 0 12679 27866
subst 27846 27843 0 27867 27865
mp 27844 27845 27868
intro 27869
mp 27785 27841 27870
intro 27871
mp 27788 4214 27872
mp 27832 27873 24286
intro 27874
mp 27835 27873 27875
intro 27876
mp 27838 27839 27877
intro 27878
mp 27772 27773 27879
intro 27880
gen 27881
gen 27882
gen 27883
gen 27884
mp 974 27691 27885
intro 27886
= 4419 299
imp 27888 89
all 27889
imp 27890 89
imp 27891 191
= 305 310
imp 27893 89
all 27894
imp 27895 89
= 311 412
imp 4464 485
imp 27898 89
imp 27899 89
imp 27897 27900
imp 27901 89
imp 27902 89
all 27903
imp 27904 89
imp 27905 89
all 27906
imp 27907 89
imp 27908 89
all 27909
imp 27910 89
imp 27911 89
all 27912
imp 27913 89
imp 27896 27914
imp 27915 89
imp 27892 27916
imp 27917 89
imp 27918 520
imp 27919 89
imp 27920 89
all 27921
imp 27922 89
imp 27923 643
imp 27924 89
imp 27925 89
all 27926
imp 27927 89
imp 27928 89
all 27929
imp 27930 89
imp 27931 4516
imp 27932 89
imp 27933 89
all 27934
imp 27935 89
imp 27936 89
all 27937
imp 27938 89
imp 27939 698
imp 27940 89
imp 27941 89
imp 272 27942
imp 27943 89
imp 27944 89
all 27945
imp 27946 89
imp 27947 89
all 27948
imp 27949 89
imp 4901 27950
all 27951
imp 27952 89
imp 4897 27953
imp 27954 89
imp 27955 89
imp 251 27956
imp 27957 89
imp 27958 89
all 27959
imp 27960 89
imp 27961 89
all 27962
imp 27963 89
imp 27964 27750
imp 27965 89
imp 27966 89
imp 27705 27967
imp 27968 89
imp 27969 89
all 27970
imp 27971 89
imp 27972 89
all 27973
imp 27974 89
imp 255 27975
all 27976
imp 27977 89
imp 27698 27978
imp 27979 89
imp 27980 89
imp 27698 27981
imp 27982 89
imp 27983 89
all 27984
imp 27985 89
spec 746 0 4214
imp 3814 27819
imp 27988 89
imp 27989 89
imp 27803 27990
imp 27991 89
imp 27992 89
all 27993
imp 27994 89
imp 27995 89
all 27996
imp 27997 89
imp 255 27998
all 27999
imp 28000 89
imp 27788 28001
imp 28002 89
imp 28003 89
imp 27788 28004
imp 28005 89
spec 27984 0 4214
mp 28000 27873 24286
intro 28008
mp 28003 27873 28009
intro 28010
mp 28006 28007 28011
intro 28012
mp 27986 27987 28013
intro 28014
gen 28015
gen 28016
gen 28017
gen 28018
mp 752 27887 28019
intro 28020
imp 97 235
spec 175 0 4214
spec 28022 1 28023
mp 97 28024 10808
gen 28025
mp 236 28021 28026
intro 28027
imp 117 89
= 221 220
* 112 193
= 220 28031
imp 28032 11723
imp 2362 28033
= 28031 221
= 112 5
imp 28035 28036
imp 22240 28037
all 28038
spec 226 5 4214
spec 28039 17 28040
spec 28034 1 28041
imp 27121 1222
spec 206 17 4214
spec 28043 5 28044
mp 28029 28045 4214
mp 1233 28042 28046
* 112 6
= 1 28048
refl 220
law 28050
subst 28049 220 221 4214 28051
mp 28030 28047 28052
subst 12349 5 17 28053 12579
mp 37 4214 28054
intro 28055
= 28031 220
imp 28057 11721
imp 132 28058
* 127 193
= 28060 221
= 127 5
imp 28061 28062
imp 20645 28063
all 28064
spec 226 17 4214
spec 28065 5 28066
spec 28059 1 28067
mp 117 28068 4214
mp 222 28069 4214
mp 37 4214 28070
intro 28071
mp 28029 28056 28072
intro 28073
dne 28074
intro 28075
gen 28076
gen 28077
gen 28078
mp 230 28028 28079
intro 28080
= 26422 0
= 127 128
= 1 12856
refl 12787
law 28085
subst 28084 12787 112 23673 28086
subst 28083 0 1 10842 28087
subst 13142 113 17 4214 28088
intro 28089
= 26992 0
= 16655 0
imp 28092 191
spec 218 64 4214
spec 28093 1 28094
+ 13151 5
= 28096 1
= 1 27130
mulS 1 5
law 28099
refl 26422
law 28101
subst 28098 26422 26992 28100 28102
subst 28097 26422 0 4214 28103
mp 28091 28095 28104
mp 191 28090 28105
intro 28106
+ 28048 26422
+ 28048 0
= 28108 28109
+ 1 27130
= 28111 25232
= 27130 0
imp 28112 28113
+ 1 27135
= 28115 13
= 27135 5
imp 28116 28117
all 28118
spec 46 26422 4214
spec 28119 0 28120
spec 28114 28048 28121
* 127 168
+ 28123 27130
= 28124 1
* 113 6
* 15390 168
= 28127 1
* 17 6
* 112 168
= 28130 1
+ 28123 0
= 1 28132
add0 28048
law 28134
refl 28109
law 28136
subst 28133 28109 28048 28135 28137
= 1 28123
refl 28048
law 28140
subst 28139 28048 28129 4214 28141
subst 28131 28048 28109 28138 28142
* 1 168
= 28127 28144
refl 28126
law 28146
subst 28145 113 17 4214 28147
subst 28128 28129 28109 28143 28148
+ 15889 112
+ 64 28150
+ 1 28151
= 1 28127
* 20655 14969
+ 5 127
* 28155 25183
= 28156 1
+ 1 64
+ 28158 28150
+ 25456 1
+ 5 16655
= 28160 28161
spec 22 64 22698
spec 28162 28150 28163
* 1 14969
* 112 14969
+ 28165 28166
* 5 25183
* 127 25183
+ 28168 28169
= 28170 1
+ 28158 28166
+ 25456 28169
= 28173 28160
= 28169 1
+ 112 15889
spec 23124 15889 23125
+ 23522 148
* 127 51
+ 28179 146
= 28180 1
+ 112 148
+ 127 146
= 28183 128
refl 28182
law 28185
subst 28184 148 15889 24043 28186
= 28180 25766
spec 53 112 4214
refl 28178
law 28190
subst 28188 23522 112 28189 28191
subst 28181 28182 28176 28187 28192
* 127 231
+ 28179 16402
= 28194 28195
spec 25534 51 25535
spec 28196 5 28197
subst 28175 28178 28176 28193 28198
subst 28175 28176 28150 28177 28199
refl 28172
law 28201
subst 28174 28166 28150 28200 28202
+ 1 28169
= 28170 28204
= 28168 1
+ 52 64
+ 13020 13151
+ 1 13151
= 28208 28209
refl 28207
law 28211
subst 28210 52 1 13023 28212
spec 22811 5 22812
subst 28206 28207 28158 28213 28214
refl 28167
law 28216
subst 28205 28165 28158 28215 28217
subst 28171 28172 28159 28203 28218
* 28155 1
+ 59 16402
= 28220 28221
spec 79 112 22822
spec 28222 14969 28223
subst 28157 28167 28159 28219 28224
subst 28157 28159 28152 28164 28225
* 20655 6
* 28155 168
= 28228 28220
refl 28227
law 28230
subst 28229 6 14969 25216 28231
spec 23124 1 23125
subst 28145 113 20655 28233 28147
subst 28128 28227 28154 28232 28234
subst 28128 28154 28152 28226 28235
subst 28153 28126 28152 28236 28147
+ 28150 28158
+ 15935 127
+ 28239 25456
= 28240 1
+ 64 112
+ 1 28242
+ 15889 28243
+ 13151 127
+ 5 28245
+ 15935 28246
= 28247 1
+ 15889 28242
+ 1 28249
+ 15935 28245
+ 5 28251
= 28252 8
+ 15935 16655
+ 13151 24642
= 28254 28255
spec 25658 64 25659
spec 28256 112 28257
refl 28250
law 28259
subst 28253 28249 28151 28258 28260
spec 25658 1 25659
spec 24644 28242 28262
subst 28248 28250 28152 28261 28263
+ 112 28158
+ 15889 28265
+ 127 25456
+ 15935 28267
= 28268 24642
= 28267 1
+ 112 64
+ 1 28271
+ 127 13151
+ 5 28273
= 28274 8
spec 23124 64 23125
refl 28272
law 28277
subst 28275 28271 28242 28276 28278
spec 23145 64 23146
subst 28270 28272 28243 28279 28280
refl 28266
law 28282
subst 28269 28265 28243 28281 28283
+ 28239 1
+ 15935 128
= 28285 28286
+ 15891 5
+ 28288 1
= 28289 25654
all 28290
spec 23 15889 4214
spec 28291 112 28292
spec 28287 28158 28293
subst 28241 28266 28244 28284 28294
subst 28241 28244 28152 28264 28295
+ 28150 26422
+ 28239 27130
= 28298 28285
= 27130 1
= 27130 59
subst 28301 6 14969 25216 28102
subst 28300 28165 28158 28215 28302
refl 28297
law 28304
subst 28299 26422 28158 28303 28305
= 28124 28111
= 28123 1
= 28123 16402
subst 28309 6 14969 25216 28141
subst 28308 28166 28150 28200 28310
refl 28108
law 28312
subst 28307 28048 28150 28311 28313
subst 28125 28297 28238 28306 28314
subst 28125 28238 28152 28296 28315
subst 28125 28152 28126 28237 28316
subst 28125 28126 28109 28149 28317
mp 28110 28122 28318
mp 28082 28107 28319
mp 11721 4214 28320
intro 28321
gen 28322
mp 116 4214 28323
intro 28324
dne 28325
intro 28326
intro 28327
gen 28328
gen 28329
gen 28330
mp 227 28081 28331
intro 28332
+ 5 193
= 28334 0
= 193 0
imp 28335 28336
imp 217 28337
all 28338
= 25232 0
imp 28340 975
ind 217
mp 28341 28342 10609
= 9 0
nz 8
law 28345
= 680 1
+ 17 6
= 1 28348
addS 5 1
law 28350
refl 28334
law 28352
subst 28349 28334 9 28351 28353
subst 28347 28334 0 4214 28354
mp 28344 28346 28355
intro 28356
dne 28357
intro 28358
intro 28359
gen 28360
mp 28339 28343 28361
gen 28362
mp 219 28333 28363
intro 28364
spec 19848 1 19849
mp 108 28366 4214
mp 187 28367 4214
mp 186 27678 28368
mp 204 28369 4214
mp 12744 20888 28370
intro 28371
dne 28372
intro 28373
intro 28374
gen 28375
gen 28376
mp 215 28365 28377
intro 28378
spec 2355 1 4214
= 11823 1
= 1 133
refl 135
law 28383
subst 28382 135 17 4214 28384
subst 11744 17 135 28385 11746
= 11823 128
+ 51 20655
+ 112 193
+ 127 6
= 1 28390
= 28390 1
+ 112 231
+ 127 14969
= 28394 1
+ 51 113
+ 51 15390
= 28397 231
refl 28396
law 28399
subst 28398 113 20655 28233 28400
+ 127 231
+ 51 128
= 28402 28403
spec 23136 51 23137
spec 28404 1 28405
subst 28395 28396 28388 28401 28406
= 28390 128
refl 28389
law 28409
subst 28408 193 231 25246 28410
subst 28392 28393 28388 28407 28411
subst 28391 28389 28388 28412 28410
+ 23477 1
+ 22884 5
= 28415 1
+ 22884 1
= 28417 28403
spec 14973 112 14974
spec 28418 1 28419
subst 28416 28396 28388 28401 28420
= 11823 13
refl 273
law 28423
subst 28422 256 23477 23683 28424
subst 28381 28414 28388 28421 28425
subst 28381 28388 28389 28413 28426
subst 28387 193 5 25976 28427
subst 28381 135 17 28386 28428
mp 2320 28380 28429
intro 28430
mp 2357 4214 28431
intro 28432
gen 28433
mp 196 10855 28434
intro 28435
dne 28436
mp 2323 4214 28437
intro 28438
= 112 113
= 1 12787
refl 12779
law 28442
subst 28441 12779 17 25604 28443
subst 28440 0 1 10842 28444
subst 10455 25 5 4214 28445
mp 37 4214 28446
intro 28447
dne 28448
mp 2323 4214 28449
intro 28450
mp 192 28439 28451
intro 28452
dne 28453
mp 2323 4214 28454
intro 28455
gen 28456
mp 107 4214 28457
intro 28458
dne 28459
intro 28460
intro 28461
gen 28462
gen 28463
mp 211 28379 28464
intro 28465
imp 1911 11623
all 28467
imp 206 28468
all 28469
imp 97 89
imp 28471 10776
all 28472
ind 206
mp 97 4214 10808
intro 28475
dne 28476
intro 28477
gen 28478
mp 28473 28474 28479
spec 175 1 4214
spec 174 17 28481
spec 28043 1 4214
= 411 6
imp 28484 89
all 28485
imp 28486 89
imp 1473 28487
spec 175 17 4214
spec 28488 1 28489
mp 121 28490 4214
subst 6779 193 5 25976 28491
mp 2323 4214 28492
intro 28493
mp 1147 28483 28494
mp 1139 28482 28495
subst 27117 193 5 25976 28496
mp 10664 4214 28497
intro 28498
gen 28499
mp 196 10855 28500
intro 28501
dne 28502
mp 11623 4214 28503
intro 28504
spec 97 6 4214
subst 11682 0 1 10842 28506
mp 11623 4214 28507
intro 28508
mp 192 28505 28509
intro 28510
dne 28511
intro 28512
gen 28513
intro 28514
gen 28515
mp 28470 28480 28516
mp 207 28466 28517
intro 28518
imp 28336 89
= 6 193
imp 28521 89
all 28522
imp 28523 89
imp 28520 28524
imp 198 28525
all 28526
imp 975 89
= 0 193
imp 28529 89
all 28530
imp 28531 89
imp 28528 28532
ind 198
mp 975 4214 10608
intro 28535
dne 28536
intro 28537
mp 28533 28534 28538
= 193 193
spec 28522 1 4214
refl 193
law 28542
mp 28540 28541 28543
intro 28544
intro 28545
intro 28546
gen 28547
mp 28527 28539 28548
mp 199 28519 28549
intro 28550
spec 110 1 4214
spec 109 5 28552
subst 12349 5 1 4214 12579
mp 6898 28553 28554
mp 204 27679 28555
mp 12744 20888 28556
intro 28557
intro 28558
gen 28559
gen 28560
mp 190 28551 28561
intro 28562
nz 1
law 28564
= 28334 12777
+ 1 6
= 28567 25232
= 6 0
imp 28568 28569
+ 1 168
= 28571 13
= 168 5
imp 28572 28573
all 28574
spec 46 193 4214
spec 28575 0 28576
spec 28570 5 28577
= 28348 1
= 1 12779
refl 12777
law 28581
subst 28580 12777 5 13015 28582
subst 25182 5 12777 28583 4214
+ 17 14969
= 28585 1
+ 17 231
= 28587 25192
spec 22979 51 22980
spec 28588 1 28589
subst 28586 14971 25179 25190 28590
= 28348 25
subst 28592 193 231 25246 28353
subst 28579 24137 25179 28591 28593
subst 28579 25179 7 25221 28594
subst 28579 7 12777 28584 28595
mp 28566 28578 28596
mp 28336 28565 28597
mp 89 4214 28598
intro 28599
gen 28600
mp 179 4214 28601
intro 28602
dne 28603
intro 28604
gen 28605
mp 182 28563 28606
intro 28607
spec 27399 1 4214
+ 256 5
= 28610 193
= 1 135
refl 25
law 28613
subst 28612 25 5 4214 28614
subst 12349 5 25 28615 12579
= 28610 1
+ 51 42
s 25
= 1 6677
= 6677 1
+ 42 51
+ 5 112
+ 28623 51
= 28624 1
+ 1 25183
spec 24138 17 24140
+ 1 25201
+ 5 23666
= 28629 8
refl 28628
law 28631
subst 28630 25201 25183 25599 28632
+ 28623 1
= 28634 22977
spec 22 17 22698
spec 28635 51 28636
subst 28625 28628 28626 28633 28637
subst 28625 28626 28618 28627 28638
s 42
= 1 28624
+ 42 0
s 28642
+ 28623 0
s 28644
= 28645 193
add0 42
law 28647
refl 28643
law 28649
subst 28646 28642 42 28648 28650
addS 42 0
law 28652
subst 28625 28643 28640 28651 28653
refl 28622
law 28655
subst 28641 28622 28640 28654 28656
= 6677 193
spec 20656 1 20657
refl 28619
law 28660
subst 28658 25 42 28659 28661
subst 28621 28640 28622 28657 28662
subst 28621 28622 28618 28639 28663
subst 28620 28619 28618 28664 28661
+ 23477 5
= 28666 1
+ 51 135
= 28668 231
refl 25192
law 28670
subst 28669 25 42 28659 28671
= 28414 28396
spec 14973 17 14974
spec 28673 1 28674
subst 28667 25192 28618 28672 28675
= 28610 13
refl 169
law 28678
subst 28677 168 25183 25614 28679
subst 28617 25191 28618 28676 28680
subst 28617 28618 28619 28665 28681
subst 28611 25 5 28616 28682
mp 170 28609 28683
intro 28684
mp 27401 4214 28685
intro 28686
gen 28687
mp 107 4214 28688
intro 28689
dne 28690
intro 28691
gen 28692
gen 28693
mp 176 28608 28694
intro 28695
spec 130 1 4214
+ 113 5
= 28698 18
= 15391 113
= 15390 112
imp 28700 28701
= 20351 8
= 20350 5
imp 28703 28704
all 28705
spec 40 113 4214
spec 28706 17 28707
spec 28702 5 28708
+ 15390 17
= 28710 1
+ 1 28623
+ 133 5
= 1 28713
= 28713 1
+ 17 127
+ 28716 5
= 28717 1
+ 5 20655
spec 32 112 22995
+ 17 15390
= 28721 25
refl 22977
law 28723
subst 28722 113 20655 28233 28724
+ 28716 1
+ 17 128
= 28726 28727
spec 22657 112 22658
spec 28728 1 28729
subst 28718 22977 28719 28725 28730
subst 28718 28719 28712 28720 28731
= 28713 13
spec 23124 5 23125
refl 159
law 28735
subst 28733 135 28623 28734 28736
subst 28715 28634 28712 28732 28737
subst 28714 159 28712 28738 28736
+ 20655 5
+ 28155 17
= 28741 1
+ 1 135
+ 5 133
= 28744 8
refl 28743
law 28746
subst 28745 135 28623 28734 28747
+ 28155 1
= 28749 23144
spec 22 112 22698
spec 28750 5 28751
subst 28742 28743 28712 28748 28752
= 28710 42
refl 28698
law 28755
subst 28754 113 20655 28233 28756
subst 28711 28740 28712 28753 28757
subst 28711 28712 159 28739 28758
subst 28711 159 18 4214 28759
mp 28699 28709 28760
mp 114 28697 28761
intro 28762
mp 132 4214 28763
intro 28764
gen 28765
mp 162 4214 28766
intro 28767
dne 28768
intro 28769
gen 28770
gen 28771
gen 28772
mp 167 28696 28773
intro 28774
+ 16391 1
= 28776 146
imp 28777 89
all 28778
imp 28779 89
+ 16393 1
= 28781 16391
imp 28782 89
all 28783
imp 28784 89
+ 15889 16402
+ 16391 28786
= 28787 146
spec 28783 28786 4214
+ 15935 64
+ 16393 28790
= 28791 13185
= 1 22555
refl 1318
law 28794
subst 28793 1318 127 4214 28795
subst 17890 127 1318 28796 18005
* 22555 5
+ 15935 28798
+ 16393 28799
* 22555 1
= 28800 28801
= 1 15390
refl 113
law 28804
subst 28803 113 17 4214 28805
subst 11744 17 113 28806 11746
= 28800 1
+ 15889 15891
+ 16431 28809
+ 64 28810
* 1318 113
* 22555 15390
= 1 28813
= 28813 1
+ 5 263
* 28816 20655
+ 17 448
* 28818 28155
= 28819 1
+ 64 15889
+ 16431 15891
+ 28821 28822
+ 13151 15935
+ 13792 15908
+ 28824 28825
= 28826 1
+ 15889 28822
+ 64 28828
+ 15935 28825
+ 13151 28830
= 28831 16655
+ 15935 22629
+ 13792 24642
= 28833 28834
spec 25658 16431 25659
spec 28835 15891 28836
refl 28829
law 28838
subst 28832 28828 28810 28837 28839
+ 28824 1
= 28841 28255
spec 17568 15889 17569
spec 28842 28822 28843
subst 28827 28829 28811 28840 28844
* 5 20655
* 263 20655
+ 28846 28847
* 17 28155
* 448 28155
+ 28849 28850
= 28851 1
+ 28821 28847
+ 28824 28850
= 28854 28841
= 28850 1
+ 16439 16391
+ 13800 16393
= 28858 1
+ 16431 16391
+ 13792 16393
= 28861 22629
refl 28860
law 28863
subst 28862 16391 15891 16396 28864
+ 1 16393
= 28858 28866
refl 28857
law 28868
subst 28867 16439 16431 16444 28869
subst 28859 28860 28822 28865 28870
* 448 8
+ 13800 13134
= 28872 28873
spec 16519 1 16520
spec 28874 112 28875
subst 28856 28857 28822 28871 28876
refl 28853
law 28878
subst 28855 28847 28822 28877 28879
+ 1 28850
= 28851 28881
= 28849 1
+ 59 15889
+ 69 15935
= 28885 25478
refl 28884
law 28887
subst 28886 59 64 16669 28888
spec 72 112 17089
subst 28883 28884 28821 28889 28890
refl 28848
law 28892
subst 28882 28846 28821 28891 28893
subst 28852 28853 28823 28880 28894
* 28818 1
+ 70 13134
= 28896 28897
spec 16703 263 16704
spec 28898 20655 28899
subst 28820 28848 28823 28895 28900
subst 28820 28823 28811 28845 28901
* 28816 113
* 28818 15390
= 28904 28896
refl 28903
law 28906
subst 28905 113 20655 28233 28907
* 1 15390
= 28813 28909
spec 15074 5 15075
refl 28812
law 28912
subst 28910 1318 28816 28911 28913
subst 28815 28903 28817 28908 28914
subst 28815 28817 28811 28902 28915
subst 28814 28812 28811 28916 28913
+ 16431 15889
+ 64 28918
+ 15891 28919
+ 13792 15935
+ 13151 28921
+ 15908 28922
= 28923 1
+ 15891 28918
+ 64 28925
+ 15908 28921
+ 13151 28927
= 28928 16655
= 28927 1
+ 15891 15889
+ 16431 28931
+ 15908 15935
+ 13792 28933
= 28934 22629
+ 15908 1
+ 1 15908
= 28936 28937
spec 15 15891 4214
spec 28938 15889 28939
refl 28932
law 28941
subst 28935 28931 28809 28940 28942
+ 15908 22629
+ 13792 28936
= 28944 28945
+ 15929 8
+ 15929 1
+ 5 28948
= 28947 28949
all 28950
spec 34 15891 4214
spec 28951 16431 28952
spec 28946 15889 28953
subst 28930 28932 28810 28943 28954
refl 28926
law 28956
subst 28929 28925 28810 28955 28957
+ 15908 16655
+ 13151 28936
= 28959 28960
spec 28951 64 28952
spec 28961 28918 28962
subst 28924 28926 28811 28958 28963
* 1318 1
+ 15889 28965
+ 15891 28966
+ 15908 28799
= 28968 28936
= 28799 1
+ 64 16431
+ 15889 28971
+ 13151 13792
+ 15935 28973
= 28974 1
+ 15889 16431
+ 64 28976
+ 15935 13792
+ 13151 28978
= 28979 16655
spec 25479 16431 25480
refl 28977
law 28982
subst 28980 28976 28918 28981 28983
spec 28256 16431 28257
subst 28975 28977 28919 28984 28985
= 28799 24642
= 28798 1
* 28816 1
* 28818 5
= 28990 1
+ 59 16439
+ 69 13800
= 28993 1
+ 64 16439
+ 13151 13800
= 28996 16655
refl 28995
law 28998
subst 28997 16439 16431 16444 28999
= 28993 17103
refl 28992
law 29002
subst 29001 59 64 16669 29003
subst 28994 28995 28971 29000 29004
spec 28898 1 28899
subst 28991 28992 28971 29005 29006
= 28798 64
refl 28965
law 29009
subst 29008 1318 28816 28911 29010
subst 28988 28989 28971 29007 29011
refl 28966
law 29013
subst 28987 28965 28971 29012 29014
subst 28970 28972 28919 28986 29015
refl 28967
law 29017
subst 28969 28966 28919 29016 29018
+ 1 28799
= 28800 29020
+ 16391 28966
refl 29022
law 29023
subst 29021 16391 15891 16396 29024
subst 28808 28967 28920 29019 29025
subst 28808 28920 28811 28964 29026
subst 28808 28811 28812 28917 29027
subst 28802 113 17 28807 29028
subst 28792 1318 127 28797 29029
mp 28788 28789 29030
intro 29031
mp 28785 4214 29032
intro 29033
gen 29034
mp 116 4214 29035
intro 29036
dne 29037
mp 28780 4214 29038
intro 29039
gen 29040
mp 131 4214 29041
intro 29042
dne 29043
intro 29044
intro 29045
gen 29046
gen 29047
gen 29048
gen 29049
mp 158 28775 29050
intro 29051
+ 1653 1
= 29053 133
imp 29054 89
all 29055
imp 29056 89
+ 11262 1
= 29058 1653
imp 29059 89
all 29060
imp 29061 89
+ 1653 8
= 29063 133
spec 29060 8 4214
+ 11262 18
= 29066 20655
+ 22555 1
= 29066 29068
= 29066 1
+ 112 263
+ 5 29071
+ 1 29072
+ 1318 113
+ 22555 15390
= 1 29075
= 29075 1
+ 28816 20655
+ 28818 28155
= 29079 1
+ 1 29071
+ 5 29081
spec 32 29071 22995
+ 263 20655
+ 5 29084
+ 448 28155
+ 17 29086
= 29087 25
= 29086 1
+ 1 1653
+ 5 11262
= 29091 8
spec 15074 112 15075
refl 29090
law 29094
subst 29092 1653 29071 29093 29095
+ 448 8
+ 5 1721
= 29097 29098
spec 14935 1 14936
spec 29099 112 29100
subst 29089 29090 29081 29096 29101
refl 29085
law 29103
subst 29088 29084 29081 29102 29104
+ 28818 1
+ 17 1721
= 29106 29107
spec 22657 263 22658
spec 29108 20655 29109
subst 29080 29085 29082 29105 29110
subst 29080 29082 29073 29083 29111
+ 28816 113
+ 28818 15390
= 29114 29106
refl 29113
law 29116
subst 29115 113 20655 28233 29117
+ 1 15390
= 29075 29119
refl 29074
law 29121
subst 29120 1318 28816 28911 29122
subst 29077 29113 29078 29118 29123
subst 29077 29078 29073 29112 29124
subst 29076 29074 29073 29125 29122
+ 29071 13
+ 127 448
+ 29128 22707
= 29129 1
+ 1 28816
+ 112 29131
+ 5 28818
+ 127 29133
= 29134 1
+ 112 28816
+ 1 29136
+ 127 28818
+ 5 29138
= 29139 8
+ 127 25
= 29141 28727
spec 23136 5 23137
spec 29142 263 29143
refl 29137
law 29145
subst 29140 29136 29072 29144 29146
spec 23145 28816 23146
subst 29135 29137 29073 29147 29148
+ 263 13
+ 112 29150
+ 448 22707
+ 127 29152
= 29153 128
= 29152 1
+ 1 1318
+ 5 22555
= 29157 8
refl 29156
law 29159
subst 29158 1318 28816 28911 29160
spec 29099 5 29100
subst 29155 29156 29131 29161 29162
refl 29151
law 29164
subst 29154 29150 29131 29163 29165
+ 29128 1
+ 127 1721
= 29167 29168
+ 1318 1
= 29170 23133
all 29171
spec 23 112 4214
spec 29172 263 29173
spec 29169 13 29174
subst 29130 29151 29132 29166 29175
subst 29130 29132 29073 29149 29176
+ 29071 8
+ 29128 18
= 29179 29167
refl 29178
law 29181
subst 29180 8 13 22937 29182
+ 1 18
= 29066 29184
refl 29063
law 29186
subst 29185 1653 29071 29093 29187
subst 29070 29178 29127 29183 29188
subst 29070 29127 29073 29177 29189
subst 29070 29073 29074 29126 29190
subst 29069 113 17 28807 29191
subst 29067 1318 127 28797 29192
mp 29064 29065 29193
intro 29194
mp 29062 4214 29195
intro 29196
gen 29197
mp 116 4214 29198
intro 29199
dne 29200
mp 29057 4214 29201
intro 29202
gen 29203
mp 131 4214 29204
intro 29205
dne 29206
intro 29207
intro 29208
gen 29209
gen 29210
gen 29211
gen 29212
mp 145 29052 29213
intro 29214
= 15392 17
spec 27314 8 4214
+ 263 18
= 29218 1
= 29218 13
= 1 20350
subst 29221 15390 112 4214 20479
subst 11164 112 15390 29222 11166
+ 1 28155
+ 20350 5
= 1 29225
= 29225 1
+ 20652 5
= 29228 1
+ 5 17981
spec 32 127 22995
+ 17 1318
= 29232 25
spec 17548 1 17549
refl 23144
law 29235
subst 29233 128 17981 29234 29236
+ 20652 1
+ 17 2661
= 29238 29239
spec 22657 127 22658
spec 29240 1 29241
subst 29229 23144 29230 29237 29242
subst 29229 29230 29224 29231 29243
= 29225 13
spec 17548 5 17549
refl 15391
law 29247
subst 29245 15390 28155 29246 29248
subst 29227 28749 29224 29244 29249
subst 29226 15391 29224 29250 29248
+ 127 13
+ 263 22707
= 29253 1
+ 5 20350
= 29255 8
refl 29119
law 29257
subst 29256 15390 28155 29246 29258
all 29099
spec 34 127 4214
spec 29260 1 29261
spec 23135 5 29262
subst 29254 29119 29224 29259 29263
= 29218 2661
refl 15392
law 29266
subst 29265 8 13 22937 29267
subst 29219 29252 29224 29264 29268
subst 29219 29224 15391 29251 29269
subst 29220 15390 112 29223 29270
subst 29219 113 17 28807 29271
mp 29216 29217 29272
intro 29273
mp 27316 4214 29274
intro 29275
gen 29276
mp 116 4214 29277
intro 29278
dne 29279
mp 22240 4214 29280
intro 29281
gen 29282
mp 116 4214 29283
intro 29284
dne 29285
intro 29286
intro 29287
gen 29288
gen 29289
gen 29290
mp 126 29215 29291
intro 29292
= 12777 1
spec 106 0 4214
= 12779 1
subst 29296 5 1 4214 13015
mp 29294 29295 29297
intro 29298
intro 29299
gen 29300
gen 29301
mp 111 29293 29302
intro 29303
= 25227 193
spec 100 51 4214
= 1 6
subst 29307 193 231 25246 28543
subst 25231 231 193 29308 25229
mp 29305 29306 29309
intro 29310
gen 29311
mp 103 29304 29312
intro 29313
spec 95 1 4214
spec 3 1 4214
mp 3 29315 29316
intro 29317
gen 29318
mp 98 29314 29319
intro 29320
= 25232 1
spec 90 0 4214
mp 29322 29323 25236
intro 29324
gen 29325
mp 93 29321 29326
intro 29327
* 69 193
* 17 221
= 29329 29330
imp 84 29331
all 29332
* 1 0
* 5 29334
= 1045 29335
ind 84
* 69 0
= 29338 1
* 5 0
* 17 0
= 29341 70
= 1 29340
mul0 1
law 29344
refl 29334
law 29346
subst 29343 29334 0 29345 29347
refl 29340
law 29349
subst 29342 0 29334 29348 29350
= 1 29341
mul0 5
law 29353
subst 29352 29340 0 29354 29350
subst 10579 29340 29335 29351 29355
mul0 59
law 29357
subst 29339 0 29335 29356 29358
mp 29336 29337 29359
* 1207 6
= 29361 1
+ 82 69
* 1207 5
+ 29364 1207
= 29365 1
+ 83 69
+ 25899 1207
= 29368 1
+ 59 5
* 17 29370
+ 69 17
* 112 29372
= 29373 1113
= 1 28129
mulS 5 1
law 29376
refl 221
law 29378
subst 29375 221 29370 29377 29379
refl 29371
law 29381
subst 29374 29370 221 29380 29382
= 1 29373
+ 69 1
* 112 29385
+ 25899 1113
= 29386 29387
spec 23536 59 23537
spec 29388 5 29389
subst 29384 29371 29367 29390 29382
subst 29369 29371 29330 29383 29391
= 29365 24988
refl 29363
law 29394
subst 29393 82 83 4214 29395
subst 29366 29367 29330 29392 29396
mulS 69 1
law 29398
subst 29362 29363 29330 29397 29399
intro 29400
gen 29401
mp 29333 29360 29402
gen 29403
gen 29404
mp 87 29328 29405
intro 29406
* 6090 5
= 29408 1
* 1 18
* 5 6090
= 29411 1
+ 16666 64
+ 15889 13151
= 29414 1
+ 70 64
+ 148 13151
+ 148 1
= 29417 29418
spec 66 1 4214
spec 65 5 29420
refl 29416
law 29422
subst 29419 64 59 29421 29423
= 29414 28209
spec 65 17 29420
refl 29413
law 29427
subst 29425 16666 70 29426 29428
subst 29415 29416 77 29424 29429
* 5 113
+ 15889 59
= 29431 29432
spec 73 17 22797
spec 29433 5 29434
subst 29412 29413 77 29430 29435
* 6090 1
* 1 6090
= 29437 29438
spec 66 18 4214
spec 29439 1 29440
subst 29409 29410 77 29436 29441
gen 29442
gen 29443
gen 29444
mp 81 29407 29445
intro 29446
* 17 28334
+ 69 220
= 29448 29449
imp 72 29450
all 29451
* 5 25232
+ 59 29340
= 29453 29454
ind 72
* 17 12777
= 29457 1
= 69 1
+ 59 0
+ 69 0
= 29461 29385
refl 29460
law 29463
subst 29462 0 29340 29355 29464
= 1 29461
add0 59
law 29467
subst 29466 29460 59 29468 29464
subst 29459 29460 29454 29465 29469
= 29457 70
refl 29453
law 29472
subst 29471 25232 1 25236 29473
subst 29458 59 29454 29470 29474
mp 29455 29456 29475
* 112 28348
= 29477 1
* 17 9
* 112 680
= 29480 1
+ 68 17
* 112 18
+ 29483 112
= 29484 1
+ 71 17
+ 1207 148
+ 29487 112
= 29488 1
+ 70 17
+ 69 29490
+ 148 112
+ 1207 29492
+ 1207 1
= 29493 29494
mulS 17 1
law 29496
subst 28049 220 29490 29497 28051
refl 29491
law 29499
subst 29495 29490 220 29498 29500
+ 29487 1
+ 1207 29418
= 29502 29503
+ 17742 5
+ 29505 1
+ 17742 8
= 29506 29507
all 29508
spec 23 69 4214
spec 29509 70 29510
spec 29504 17 29511
subst 29489 29491 29449 29501 29512
= 29484 20655
refl 29482
law 29515
subst 29514 68 71 4214 29516
subst 29485 29486 29449 29513 29517
mulS 17 8
law 29519
subst 29481 29482 29449 29518 29520
= 29477 1113
refl 29448
law 29523
subst 29522 28334 9 28351 29524
subst 29478 29479 29449 29521 29525
intro 29526
gen 29527
mp 29452 29476 29528
gen 29529
gen 29530
mp 75 29447 29531
intro 29532
= 221 26758
imp 65 29534
all 29535
= 29334 48
ind 65
= 29340 1
* 0 5
= 1 29540
spec 49 1 4214
refl 48
law 29543
subst 29541 48 0 29542 29544
subst 29539 0 48 29545 29345
mp 29537 29538 29546
= 28129 1
= 29372 1
+ 64 5
= 1 19864
spec 62 1 4214
spec 61 5 29552
refl 26758
law 29554
subst 29551 26758 29550 29553 29555
= 29372 42
refl 29370
law 29558
subst 29557 59 64 4214 29559
subst 29549 29550 26758 29556 29560
subst 29548 29370 26758 29561 29377
intro 29562
gen 29563
mp 29536 29547 29564
gen 29565
mp 67 29533 29566
intro 29567
* 6 193
+ 221 193
= 29569 29570
imp 61 29571
all 29572
+ 29334 0
= 26881 29574
ind 61
= 26885 1
+ 29340 0
= 1 29578
add0 29334
law 29580
refl 29574
law 29582
subst 29579 29574 29334 29581 29583
subst 10579 29334 29574 29584 29348
subst 29577 0 29574 29585 26889
mp 29575 29576 29586
* 168 6
= 29588 1
+ 348 168
= 29590 1
+ 60 6
+ 69 5
+ 29593 168
= 29594 1
+ 60 5
s 29596
+ 29593 17
s 29598
= 29599 1
+ 29370 1
s 29601
+ 29372 5
s 29603
= 29604 1
+ 29370 193
+ 29372 6
= 29607 28567
refl 29606
law 29609
subst 29608 29370 221 29380 29610
= 1 29607
addS 29370 1
law 29613
subst 29612 29606 29602 29614 29610
subst 29605 29606 29570 29611 29615
= 29599 193
+ 29593 1
+ 29385 5
= 29618 29619
+ 1301 1
+ 29494 5
= 29621 29622
all 29623
spec 29 59 4214
spec 29624 1 29625
spec 29620 5 29626
refl 29597
law 29628
subst 29617 29596 29601 29627 29629
subst 29600 29602 29570 29616 29630
addS 60 5
law 29632
subst 29595 29597 29570 29631 29633
= 29590 28571
subst 29635 58 60 4214 27005
subst 29591 29592 29570 29634 29636
mulS 6 1
law 29638
subst 29589 27003 29570 29637 29639
intro 29640
gen 29641
mp 29573 29587 29642
gen 29643
mp 63 29568 29644
intro 29645
* 51 193
= 29647 193
imp 56 29648
all 29649
= 27774 0
ind 56
mp 29651 29652 27856
* 51 6
= 29654 1
+ 55 51
+ 237 51
= 29657 1
+ 55 0
s 29659
+ 237 0
s 29661
= 29662 1
s 55
= 238 193
refl 29664
law 29666
subst 29665 55 1 4214 29667
= 29662 193
add0 55
law 29670
refl 29660
law 29672
subst 29669 29659 55 29671 29673
subst 29663 29664 193 29668 29674
addS 55 0
law 29676
subst 29658 29660 193 29675 29677
mulS 51 1
law 29679
subst 29655 29656 193 29678 29680
intro 29681
gen 29682
mp 29650 29653 29683
mp 57 29646 29684
intro 29685
= 13020 1
+ 29334 1
+ 29340 5
= 29689 1
= 29689 13
refl 29688
law 29692
subst 29691 29334 0 29345 29693
subst 29690 2 1 29316 29694
mulS 1 0
law 29696
subst 29687 29688 1 29695 29697
gen 29698
mp 54 29686 29699
intro 29700
* 0 193
= 29702 0
imp 49 29703
all 29704
* 0 0
= 29706 0
ind 49
mul0 0
law 29709
mp 29707 29708 29710
* 0 6
= 29712 1
+ 48 0
+ 29540 0
= 29715 1
add0 48
law 29717
subst 29716 48 0 4214 29718
mulS 0 1
law 29720
subst 29713 29714 0 29719 29721
intro 29722
gen 29723
mp 29705 29711 29724
mp 50 29701 29725
intro 29726
= 113 25
imp 29728 11721
= 128 8
imp 29730 28062
all 29731
spec 40 17 4214
spec 29732 5 29733
spec 29729 1 29734
= 135 1
= 28623 1
spec 14 5 25228
subst 29737 13 8 29738 4214
subst 29736 42 8 29739 28659
mp 36 29735 29740
intro 29741
gen 29742
gen 29743
gen 29744
mp 47 29727 29745
intro 29746
+ 17 193
= 29748 28334
imp 29749 37
imp 38 29750
all 29751
= 12777 25232
imp 29753 104
ind 38
subst 29296 25232 1 25236 4214
subst 512 12777 1 29756 28583
intro 29757
mp 29754 29755 29758
= 28619 9
inj 25 8
law 29761
+ 112 6
= 29763 1
subst 29764 28334 9 28351 4214
= 1 29763
addS 17 1
law 29767
refl 29748
law 29769
subst 29766 29748 28619 29768 29770
subst 28621 29748 9 29765 29771
mp 29760 29762 29772
mp 36 4214 29773
intro 29774
intro 29775
gen 29776
mp 29752 29759 29777
gen 29778
gen 29779
mp 41 29747 29780
intro 29781
+ 112 18
= 29783 1
+ 6090 5
= 29785 1
+ 22707 1
+ 17 112
+ 29788 1
= 29789 23396
spec 22657 17 22658
spec 29790 1 29791
= 29785 13
spec 20656 5 20657
refl 19
law 29795
subst 29793 18 22707 29794 29796
subst 29786 29787 31 29792 29797
= 1 29785
+ 6090 1
= 29800 23395
spec 15394 5 15395
spec 29801 1 29802
subst 29799 19 20 29803 29796
subst 29784 19 31 29798 29804
gen 29805
gen 29806
gen 29807
mp 35 29782 29808
intro 29809
+ 17 13
+ 135 17
= 1 29812
spec 15394 1 15395
spec 22656 5 29814
refl 26
law 29816
subst 29813 26 29811 29815 29817
= 29783 113
refl 20
law 29820
subst 29819 8 13 22937 29821
subst 29784 29811 26 29818 29822
subst 29786 20 26 29823 29803
gen 29824
gen 29825
gen 29826
mp 30 29810 29827
intro 29828
+ 18 193
+ 17 28334
= 29830 29831
imp 21 29832
all 29833
+ 8 0
+ 5 25232
= 29835 29836
ind 21
+ 18 0
= 29839 1
= 18 25
= 1 12777
refl 25232
law 29843
subst 29842 25232 1 25236 29844
subst 29841 1 25232 29845 12605
add0 8
law 29847
subst 29840 8 29836 29846 29848
mp 29837 29838 29849
+ 6090 6
= 29851 1
s 19
s 29785
= 29854 1
s 20
s 29783
= 29857 1
+ 17 9
+ 112 680
= 29860 113
refl 29859
law 29862
subst 29861 9 28334 28354 29863
= 1 29860
addS 17 8
law 29866
subst 29865 29859 29856 29867 29863
subst 29858 29859 29831 29864 29868
= 29854 193
refl 29853
law 29871
subst 29870 19 20 4214 29872
subst 29855 29856 29831 29869 29873
addS 18 1
law 29875
subst 29852 29853 29831 29874 29876
intro 29877
gen 29878
mp 29834 29850 29879
gen 29880
gen 29881
mp 24 29829 29882
intro 29883
= 28334 25174
imp 14 29885
all 29886
= 25232 2
ind 14
= 1 18915
refl 2
law 29891
subst 29890 2 1 29316 29892
subst 29294 1 2 29893 25236
mp 29888 29889 29894
s 13
= 1 25177
spec 11 1 4214
spec 10 5 29898
subst 29897 25174 29896 29899 25248
= 680 193
refl 9
law 29902
subst 29901 8 13 4214 29903
subst 28347 29896 25174 29900 29904
subst 28579 9 25174 29905 28351
intro 29906
gen 29907
mp 29887 29895 29908
gen 29909
mp 16 29884 29910
intro 29911
+ 6 193
s 28334
= 29913 29914
imp 10 29915
all 29916
+ 193 0
= 29918 25233
ind 10
+ 6 0
= 29921 1
subst 28521 1 25232 29845 28543
add0 193
law 29924
subst 29922 193 25233 29923 29925
mp 29919 29920 29926
+ 168 6
= 29928 1
s 7
s 25180
= 29931 1
s 9
s 680
= 29934 193
refl 29933
law 29936
subst 29935 9 28334 28354 29937
= 29931 193
refl 29930
law 29940
subst 29939 7 9 4214 29941
subst 29932 29933 29914 29938 29942
addS 6 1
law 29944
subst 29929 29930 29914 29943 29945
intro 29946
gen 29947
mp 29917 29927 29948
gen 29949
mp 12 29912 29950
intro 29951
+ 0 193
= 29953 193
imp 3 29954
all 29955
= 27848 0
ind 3
mp 29957 29958 12679
+ 0 6
= 29960 1
s 2
s 18915
= 29963 193
refl 29962
law 29965
subst 29964 2 1 4214 29966
addS 0 1
law 29968
subst 29961 29962 193 29967 29969
intro 29970
gen 29971
mp 29956 29959 29972
mp 4 29952 29973"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 9
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 3
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 9 result11
    (link Peanis.Theory.pa target part11.rest 3 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n4) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n3) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n10)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n3) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((∀ n20 : Nat, ((((((((∀ n21 : Nat, ((((Nat.succ n2) + n21) = n8) → False)) → False) → (n20 = 0)) → ((((∀ n21 : Nat, (((n8 + n21) = n2) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((((n8 + n21) = n2) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n2) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ n2) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n2) * n26))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n8) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n8) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n8) * n26))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n21) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n23 * n24) * n20) = n22) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n21 : Nat, ((n8 = (n21 + n21)) → False)) → False) → (n18 = n20)) → (((((∀ n21 : Nat, ((n8 = (n21 + n21)) → False)) → False) → False) → (n18 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n20 : Nat, ((((Nat.succ n8) + n20) = n13) → False)) → False) → (n19 = 0)) → ((((∀ n20 : Nat, (((n13 + n20) = n8) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((n13 + n20) = n8) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n8) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n8) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n8) * n25))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n13) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n13) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n13) * n25))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n20) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n22 * n23) * n19) = n21) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n16 = (n18 * n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n13) * n1))) → False)) → False) → (((∀ n18 : Nat, ((n0 = ((n18 * (Nat.succ ((Nat.succ n13) * n1))) + n17)) → False)) → False) → False)) → False) → ((n15 = (n16 * n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n4)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)))) ∧ (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n3) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n10)))) ∧ (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n3)) → (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, ((∃ n18 : Nat, (∃ n19 : Nat, ((∃ n20 : Nat, ((((∃ n21 : Nat, (((Nat.succ n2) + n21) = n8)) → (n20 = 0)) ∧ ((∃ n21 : Nat, ((n8 + n21) = n2)) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (((n8 + n21) = n2) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n2)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ n2) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n2) * n26))) + n22)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n8)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n8) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n8) * n26))) + n23)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n21)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)))))))) ∧ (((n23 * n24) * n20) = n22))))))))))) ∧ (((∃ n21 : Nat, (n8 = (n21 + n21))) → (n18 = n20)) ∧ (((∃ n21 : Nat, (n8 = (n21 + n21))) → False) → (n18 = 0))))) ∧ ((((∃ n20 : Nat, (((Nat.succ n8) + n20) = n13)) → (n19 = 0)) ∧ ((∃ n20 : Nat, ((n13 + n20) = n8)) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (((n13 + n20) = n8) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n8)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n8) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n8) * n25))) + n21)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n13)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n13) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n13) * n25))) + n22)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n20)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)))))))) ∧ (((n22 * n23) * n19) = n21))))))))))) ∧ (n16 = (n18 * n19)))))) ∧ (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n13) * n1)))) ∧ (∃ n18 : Nat, (n0 = ((n18 * (Nat.succ ((Nat.succ n13) * n1))) + n17)))) ∧ (n15 = (n16 * n17)))))) ∧ ((∃ n16 : Nat, (((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15))))))))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))))))))) :=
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
