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
v n11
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
v n14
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
v n19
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
v n17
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
= 50 83
imp 173 8
all 174
imp 175 8
imp 176 138
all 177
all 178
+ 26 2
v n12
s 181
* 182 4
s 183
= 180 184
imp 185 8
all 186
imp 187 8
* 2 184
+ 189 25
= 12 190
imp 191 8
all 192
imp 193 8
imp 194 8
imp 188 195
imp 196 8
imp 197 8
imp 179 198
imp 199 8
imp 200 8
imp 98 201
imp 202 8
imp 203 8
all 204
imp 205 8
imp 206 8
all 207
imp 208 8
v n8
= 50 210
imp 211 8
all 212
imp 213 8
imp 214 138
all 215
all 216
s 69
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
imp 217 234
imp 235 8
imp 236 8
imp 98 237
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
imp 209 252
imp 253 8
imp 254 8
imp 172 255
imp 256 8
imp 257 8
imp 84 258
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
imp 80 272
imp 273 8
imp 75 274
imp 275 8
+ 2 2
= 69 277
imp 278 8
all 279
imp 280 8
imp 281 8
= 12 2
imp 282 283
= 12 0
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
* 142 66
s 296
= 43 297
imp 298 8
all 299
imp 300 8
* 2 297
+ 302 4
= 181 303
imp 304 8
all 305
imp 306 8
imp 307 8
imp 301 308
imp 309 8
= 12 246
imp 311 8
imp 310 312
imp 313 8
imp 314 8
imp 295 315
imp 316 8
imp 317 8
all 318
imp 319 8
imp 320 8
all 321
imp 322 8
+ 12 4
s 324
+ 325 2
s 23
* 327 25
s 328
= 326 329
imp 330 8
all 331
imp 332 8
* 2 329
+ 334 324
= 44 335
imp 336 8
all 337
imp 338 8
imp 339 8
imp 333 340
imp 341 8
imp 342 8
imp 323 343
imp 344 8
imp 345 8
imp 65 346
imp 347 8
imp 348 8
all 349
imp 350 8
imp 351 8
all 352
imp 353 8
imp 48 354
all 355
imp 356 8
imp 41 357
imp 358 8
imp 359 8
imp 21 360
imp 361 8
imp 362 8
all 363
imp 364 8
imp 365 8
all 366
imp 367 8
imp 368 8
all 369
imp 370 8
all 371
all 372
all 373
all 374"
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
v n9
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
+ 273 112
v n12
= 287 288
s 51
+ 290 1
= 291 238
imp 292 89
all 293
imp 294 89
+ 243 51
= 17 296
imp 297 89
all 298
imp 299 89
imp 300 89
imp 295 301
imp 302 89
v n17
= 169 304
imp 305 89
all 306
imp 307 89
* 168 112
s 309
= 7 310
imp 311 89
all 312
imp 313 89
* 1 310
+ 315 5
= 127 316
imp 317 89
all 318
imp 319 89
imp 320 89
imp 314 321
imp 322 89
* 168 5
s 324
+ 325 1
s 168
* 327 112
s 328
= 326 329
imp 330 89
all 331
imp 332 89
* 1 329
+ 334 324
= 127 335
imp 336 89
all 337
imp 338 89
imp 339 89
imp 333 340
imp 341 89
imp 323 342
imp 308 343
all 344
all 345
s 263
+ 347 1
v n15
s 349
* 350 5
s 351
= 348 352
imp 353 89
all 354
imp 355 89
* 1 352
+ 357 263
= 17 358
imp 359 89
all 360
imp 361 89
imp 362 89
imp 356 363
imp 364 89
imp 365 89
imp 346 366
imp 367 89
imp 368 89
imp 303 369
imp 370 89
imp 371 89
all 372
imp 373 89
imp 374 89
all 375
imp 376 89
v n14
= 169 378
imp 379 89
all 380
imp 381 89
imp 382 343
all 383
all 384
s 127
+ 386 1
s 288
* 388 5
s 389
= 387 390
imp 391 89
all 392
imp 393 89
* 1 390
+ 395 127
= 17 396
imp 397 89
all 398
imp 399 89
imp 400 89
imp 394 401
imp 402 89
imp 403 89
imp 385 404
imp 405 89
imp 406 89
imp 303 407
imp 408 89
imp 409 89
all 410
imp 411 89
imp 412 89
all 413
imp 414 89
v n8
= 169 416
imp 417 89
all 418
imp 419 89
imp 420 343
all 421
all 422
+ 256 1
s 276
* 425 5
s 426
= 424 427
imp 428 89
all 429
imp 430 89
* 1 427
+ 432 112
= 17 433
imp 434 89
all 435
imp 436 89
imp 437 89
imp 431 438
imp 439 89
imp 440 89
imp 423 441
imp 442 89
imp 443 89
imp 303 444
imp 445 89
imp 446 89
all 447
imp 448 89
imp 449 89
all 450
imp 451 89
* 59 127
= 453 17
imp 454 89
imp 452 455
imp 456 89
imp 457 89
imp 415 458
imp 459 89
imp 460 89
imp 377 461
imp 462 89
imp 463 89
imp 289 464
imp 465 89
imp 466 89
all 467
imp 468 89
imp 469 89
all 470
imp 471 89
imp 472 89
all 473
imp 474 89
imp 475 89
all 476
imp 477 89
imp 286 478
imp 479 89
imp 281 480
imp 481 89
+ 1 1
= 276 483
imp 484 89
all 485
imp 486 89
imp 487 89
= 17 1
imp 488 489
= 17 0
imp 487 491
imp 492 89
imp 490 493
imp 494 89
imp 495 89
imp 482 496
imp 497 89
imp 498 89
all 499
imp 500 89
* 347 273
s 502
= 7 503
imp 504 89
all 505
imp 506 89
v n10
* 1 503
+ 509 5
= 508 510
imp 511 89
all 512
imp 513 89
imp 514 89
imp 507 515
imp 516 89
= 17 59
imp 518 89
imp 517 519
imp 520 89
imp 521 89
imp 501 522
imp 523 89
imp 524 89
all 525
imp 526 89
imp 527 89
all 528
imp 529 89
s 18
+ 531 1
s 256
* 533 127
s 534
= 532 535
imp 536 89
all 537
imp 538 89
* 1 535
+ 540 18
= 263 541
imp 542 89
all 543
imp 544 89
imp 545 89
imp 539 546
imp 547 89
imp 548 89
imp 530 549
imp 550 89
imp 551 89
imp 272 552
imp 553 89
imp 554 89
all 555
imp 556 89
imp 557 89
all 558
imp 559 89
imp 255 560
all 561
imp 562 89
imp 251 563
imp 564 89
imp 565 89
imp 251 566
imp 567 89
imp 568 89
all 569
imp 570 89
imp 571 89
all 572
imp 573 89
all 574
all 575
all 576
= 0 0
imp 186 578
+ 127 112
= 580 263
= 169 508
imp 582 89
all 583
imp 584 89
imp 585 343
all 586
all 587
s 416
* 589 5
s 590
= 348 591
imp 592 89
all 593
imp 594 89
* 1 591
+ 596 263
= 17 597
imp 598 89
all 599
imp 600 89
imp 601 89
imp 595 602
imp 603 89
imp 604 89
imp 588 605
imp 606 89
imp 607 89
imp 303 608
imp 609 89
imp 610 89
all 611
imp 612 89
imp 613 89
all 614
imp 615 89
= 169 273
imp 617 89
all 618
imp 619 89
imp 620 343
all 621
all 622
v n7
s 624
* 625 5
s 626
= 387 627
imp 628 89
all 629
imp 630 89
* 1 627
+ 632 127
= 17 633
imp 634 89
all 635
imp 636 89
imp 637 89
imp 631 638
imp 639 89
imp 640 89
imp 623 641
imp 642 89
imp 643 89
imp 303 644
imp 645 89
imp 646 89
all 647
imp 648 89
imp 649 89
all 650
imp 651 89
* 59 0
= 653 17
imp 654 89
imp 452 655
imp 656 89
imp 657 89
imp 652 658
imp 659 89
imp 660 89
imp 616 661
imp 662 89
imp 663 89
imp 581 664
imp 665 89
imp 666 89
all 667
imp 668 89
imp 669 89
all 670
imp 671 89
imp 672 89
all 673
imp 674 89
imp 675 89
all 676
imp 677 89
imp 204 678
imp 679 89
imp 579 680
imp 681 89
imp 186 682
all 683
all 684
= 169 0
imp 686 89
all 687
imp 688 89
imp 689 343
all 690
all 691
imp 303 89
imp 692 693
imp 694 89
imp 695 89
imp 303 696
imp 697 89
imp 698 89
all 699
imp 700 89
imp 701 89
all 702
imp 703 89
= 231 17
imp 705 89
all 706
imp 707 89
= 231 5
imp 709 89
all 710
imp 711 89
= 231 69
imp 713 89
all 714
imp 715 89
imp 712 716
imp 708 717
all 718
all 719
* 112 1
= 721 17
imp 722 89
all 723
imp 724 89
= 721 69
imp 726 89
all 727
imp 728 89
imp 725 729
all 730
all 731
all 732
imp 173 108
all 734
all 735
= 25 69
imp 737 89
all 738
imp 739 89
imp 712 740
all 741
all 742
= 8 112
imp 744 89
all 745
imp 746 89
= 59 17
imp 748 89
all 749
imp 750 89
imp 747 751
imp 712 752
all 753
imp 121 89
imp 754 755
imp 756 89
imp 757 89
imp 712 758
imp 759 89
imp 760 89
all 761
imp 762 89
all 763
all 764
= 7 256
imp 766 89
all 767
imp 768 89
* 256 1
+ 770 5
= 771 17
imp 772 89
all 773
imp 774 89
imp 775 89
imp 769 776
imp 777 89
imp 778 89
all 779
imp 780 89
all 781
all 782
* 310 1
+ 784 5
= 785 127
imp 786 89
all 787
imp 788 89
imp 789 89
imp 314 790
imp 791 89
imp 792 323
all 793
all 794
all 795
all 796
imp 323 89
all 798
imp 799 89
all 800
all 801
all 802
imp 712 197
all 804
* 5 5
* 5 806
s 807
= 58 808
imp 809 89
all 810
imp 811 89
imp 712 812
all 813
* 112 17
* 815 59
* 148 70
= 816 817
all 818
all 819
all 820
all 821
= 231 127
imp 823 89
all 824
imp 825 89
= 8 127
imp 827 89
all 828
imp 829 89
= 59 263
imp 831 89
all 832
imp 833 89
imp 830 834
imp 712 835
all 836
= 25 112
imp 838 89
all 839
imp 840 89
= 7 17
imp 842 89
all 843
imp 844 89
* 168 263
s 846
* 847 5
* 256 263
s 849
* 850 1
s 851
= 848 852
imp 853 89
all 854
imp 855 89
imp 856 89
all 857
imp 858 89
imp 845 859
imp 841 860
imp 837 861
imp 826 862
all 863
all 864
all 865
all 866
s 70
* 5 868
+ 869 1
* 17 870
s 871
s 69
* 873 868
= 872 874
all 875
all 876
all 877
= 59 112
imp 879 89
all 880
imp 881 89
imp 204 882
imp 712 883
all 884
= 7 112
imp 886 89
all 887
imp 888 89
* 6 127
s 890
* 891 1
* 258 17
s 893
= 892 894
imp 895 89
all 896
imp 897 89
imp 889 898
all 899
imp 900 89
all 901
imp 902 89
imp 885 903
imp 708 904
all 905
all 906
s 770
+ 815 5
* 908 909
+ 17 910
* 1 909
+ 912 17
* 913 256
+ 914 5
= 911 915
all 916
all 917
all 918
all 919
* 258 1
= 921 5
imp 922 89
all 923
imp 924 89
+ 263 5
= 926 265
imp 927 89
all 928
imp 929 89
imp 930 89
imp 262 931
imp 932 89
imp 925 933
imp 272 934
all 935
all 936
all 937
all 938
all 939
= 231 112
imp 941 89
all 942
imp 943 89
= 59 127
imp 945 89
all 946
imp 947 89
imp 747 948
imp 712 949
all 950
= 5 265
imp 952 89
all 953
imp 954 89
imp 955 89
imp 262 956
imp 957 89
= 169 263
imp 959 89
all 960
imp 961 89
* 168 276
s 963
= 7 964
imp 965 89
all 966
imp 967 89
* 1 964
+ 969 5
= 624 970
imp 971 89
all 972
imp 973 89
imp 974 89
imp 968 975
imp 976 89
= 112 970
imp 978 89
all 979
imp 980 89
imp 981 89
imp 968 982
imp 983 89
imp 977 984
imp 962 985
all 986
all 987
imp 988 89
imp 958 989
imp 990 89
imp 991 89
all 992
imp 993 89
imp 747 994
imp 951 995
imp 944 996
all 997
all 998
all 999
all 1000
imp 323 830
all 1002
all 1003
all 1004
all 1005
imp 200 845
all 1007
all 1008
= 387 347
imp 1010 89
all 1011
imp 1012 89
* 386 5
+ 1014 112
= 1015 263
* 386 1
+ 1017 17
= 1018 263
imp 1019 204
imp 1016 1020
imp 1013 1021
all 1022
all 1023
all 1024
all 1025
all 1026
all 1027
= 169 256
imp 1029 89
all 1030
imp 1031 89
+ 770 17
= 1033 127
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
imp 1032 1038
imp 1039 89
= 771 127
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
imp 769 1045
imp 1046 89
imp 1047 104
imp 1040 1048
all 1049
all 1050
all 1051
all 1052
imp 323 792
all 1054
all 1055
all 1056
all 1057
= 7 258
imp 1059 89
all 1060
imp 1061 89
+ 264 5
= 263 1063
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
imp 1062 1068
imp 1069 89
imp 1070 104
imp 272 1071
all 1072
all 1073
all 1074
all 1075
all 1076
= 128 5
imp 1078 89
all 1079
imp 1080 89
* 168 127
s 1082
= 7 1083
imp 1084 89
all 1085
imp 1086 89
* 1 1083
+ 1088 5
= 112 1089
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
imp 1087 1094
imp 1095 89
imp 977 1096
imp 962 1097
all 1098
all 1099
imp 1100 89
all 1101
imp 1102 89
imp 1081 1103
imp 754 1104
imp 712 1105
all 1106
all 1107
all 1108
all 1109
s 1014
= 424 1111
imp 1112 89
all 1113
imp 1114 89
* 1 1111
+ 1116 112
= 17 1117
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
imp 1115 1122
imp 1123 89
= 169 276
imp 1125 89
all 1126
imp 1127 89
* 168 624
s 1129
= 7 1130
imp 1131 89
all 1132
imp 1133 89
* 1 1130
+ 1135 5
= 416 1136
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
imp 1134 1141
imp 1142 89
imp 1143 323
imp 1128 1144
all 1145
all 1146
imp 1147 89
imp 1124 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
all 1156
all 1157
all 1158
all 1159
* 168 416
s 1161
= 7 1162
imp 1163 89
all 1164
imp 1165 89
* 1 1162
+ 1167 5
= 273 1168
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
imp 1166 1173
imp 1174 89
imp 1175 977
imp 962 1176
all 1177
all 1178
= 169 112
imp 1180 89
all 1181
imp 1182 89
= 263 1089
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
imp 1087 1188
imp 1189 89
imp 1190 977
imp 1183 1191
imp 1179 1192
all 1193
all 1194
all 1195
all 1196
all 1197
all 1198
all 1199
imp 1128 343
all 1201
all 1202
imp 1124 89
imp 1203 1204
imp 1205 89
imp 1206 89
imp 303 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
= 169 425
imp 1216 89
all 1217
imp 1218 89
imp 1219 343
all 1220
all 1221
* 386 112
s 1223
+ 1224 1
s 386
* 1226 5
s 1227
= 1225 1228
imp 1229 89
all 1230
imp 1231 89
* 1 1228
+ 1233 1223
= 17 1234
imp 1235 89
all 1236
imp 1237 89
imp 1238 89
imp 1232 1239
imp 1240 89
imp 1241 89
imp 1222 1242
imp 1243 89
imp 1244 89
imp 303 1245
imp 1246 89
imp 1247 89
all 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 1215 1253
all 1254
all 1255
imp 1215 89
all 1257
imp 1258 89
all 1259
+ 263 112
= 1261 276
v n11
= 169 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 343
all 1268
all 1269
* 274 5
s 1271
= 348 1272
imp 1273 89
all 1274
imp 1275 89
* 1 1272
+ 1277 263
= 17 1278
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
imp 1276 1283
imp 1284 89
imp 1285 89
imp 1270 1286
imp 1287 89
imp 1288 89
imp 303 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
all 1295
imp 1296 89
= 387 591
imp 1298 89
all 1299
imp 1300 89
+ 596 127
= 17 1302
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
imp 1301 1307
imp 1308 89
imp 1309 89
imp 588 1310
imp 1311 89
imp 1312 89
imp 303 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
all 1319
imp 1320 89
+ 625 1
= 1322 276
imp 1323 89
all 1324
imp 1325 89
= 127 0
imp 1326 1327
= 282 624
imp 1329 89
all 1330
imp 1331 89
= 287 508
= 169 349
imp 1334 89
all 1335
imp 1336 89
imp 1337 343
all 1338
all 1339
v n13
s 1341
* 1342 5
s 1343
= 348 1344
imp 1345 89
all 1346
imp 1347 89
* 1 1344
+ 1349 263
= 17 1350
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
imp 1348 1355
imp 1356 89
imp 1357 89
imp 1340 1358
imp 1359 89
imp 1360 89
imp 303 1361
imp 1362 89
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
* 59 416
= 1370 17
imp 1371 89
imp 452 1372
imp 1373 89
imp 1374 89
imp 415 1375
imp 1376 89
imp 1377 89
imp 1369 1378
imp 1379 89
imp 1380 89
imp 1333 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1332 1395
imp 1396 89
imp 1328 1397
imp 1398 89
imp 454 1399
imp 452 1400
imp 1321 1401
imp 1297 1402
imp 1262 1403
all 1404
all 1405
all 1406
all 1407
all 1408
all 1409
all 1410
= 51 0
imp 255 1412
+ 0 112
= 1414 127
= 348 627
imp 1416 89
all 1417
imp 1418 89
+ 632 263
= 17 1420
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
imp 1419 1425
imp 1426 89
imp 1427 89
imp 623 1428
imp 1429 89
imp 1430 89
imp 303 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
all 1437
imp 1438 89
= 387 238
imp 1440 89
all 1441
imp 1442 89
+ 243 127
= 17 1444
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
imp 1443 1449
imp 1450 89
imp 1451 89
imp 692 1452
imp 1453 89
imp 1454 89
imp 303 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
* 59 51
= 1464 17
imp 1465 89
imp 452 1466
imp 1467 89
imp 1468 89
imp 1463 1469
imp 1470 89
imp 1471 89
imp 1439 1472
imp 1473 89
imp 1474 89
imp 1415 1475
imp 1476 89
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
all 1487
imp 1488 89
imp 97 1489
imp 1490 89
imp 1413 1491
imp 1492 89
all 1493
imp 186 89
imp 1495 204
all 1496
all 1497
= 424 238
imp 1499 89
all 1500
imp 1501 89
+ 243 112
= 17 1503
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
imp 1502 1508
imp 1509 89
imp 1510 89
imp 692 1511
imp 1512 89
imp 1513 89
imp 303 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
all 1520
imp 1521 89
= 1 51
imp 1522 1523
all 1524
= 424 1228
imp 1526 89
all 1527
imp 1528 89
+ 1233 112
= 17 1530
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
imp 1529 1535
imp 1536 89
imp 1537 89
imp 1222 1538
imp 1539 89
imp 1540 89
imp 303 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
= 169 624
imp 1550 89
all 1551
imp 1552 89
imp 1553 343
all 1554
all 1555
* 347 5
s 1557
= 424 1558
imp 1559 89
all 1560
imp 1561 89
* 1 1558
+ 1563 112
= 17 1564
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
imp 1562 1569
imp 1570 89
imp 1571 89
imp 1556 1572
imp 1573 89
imp 1574 89
imp 303 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
* 168 1
= 5 1584
imp 1585 89
imp 1583 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
imp 1549 1591
all 1592
all 1593
= 387 1558
imp 1595 89
all 1596
imp 1597 89
+ 1563 127
= 17 1599
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
imp 1598 1604
imp 1605 89
imp 1606 89
imp 1556 1607
imp 1608 89
imp 1609 89
imp 303 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
imp 1583 104
imp 1618 1619
all 1620
all 1621
all 1622
imp 452 454
imp 1321 1624
imp 1297 1625
imp 1262 1626
imp 1399 1627
all 1628
all 1629
all 1630
all 1631
all 1632
all 1633
all 1634
+ 256 17
= 1636 127
= 348 127
imp 1638 89
all 1639
imp 1640 89
= 5 0
imp 1641 1642
= 128 263
imp 1644 89
all 1645
imp 1646 89
+ 624 112
= 1648 416
= 169 1341
imp 1650 89
all 1651
imp 1652 89
imp 1653 343
all 1654
all 1655
s 1263
* 1657 5
s 1658
= 348 1659
imp 1660 89
all 1661
imp 1662 89
* 1 1659
+ 1664 263
= 17 1665
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
imp 1663 1670
imp 1671 89
imp 1672 89
imp 1656 1673
imp 1674 89
imp 1675 89
imp 303 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
= 169 288
imp 1685 89
all 1686
imp 1687 89
imp 1688 343
all 1689
all 1690
s 508
* 1692 5
s 1693
= 387 1694
imp 1695 89
all 1696
imp 1697 89
* 1 1694
+ 1699 127
= 17 1700
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
imp 1698 1705
imp 1706 89
imp 1707 89
imp 1691 1708
imp 1709 89
imp 1710 89
imp 303 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
* 59 263
= 1720 17
imp 1721 89
imp 452 1722
imp 1723 89
imp 1724 89
imp 1719 1725
imp 1726 89
imp 1727 89
imp 1684 1728
imp 1729 89
imp 1730 89
imp 1649 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 1647 1745
imp 1746 89
imp 1643 1747
imp 1748 89
= 348 386
imp 1750 89
all 1751
imp 1752 89
imp 1753 191
= 387 263
imp 1755 89
all 1756
imp 1757 89
+ 625 112
= 1759 416
= 169 388
imp 1761 89
all 1762
imp 1763 89
imp 1764 343
all 1765
all 1766
s 1692
* 1768 5
s 1769
= 387 1770
imp 1771 89
all 1772
imp 1773 89
* 1 1770
+ 1775 127
= 17 1776
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
imp 1774 1781
imp 1782 89
imp 1783 89
imp 1767 1784
imp 1785 89
imp 1786 89
imp 303 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 1795 458
imp 1796 89
imp 1797 89
imp 1684 1798
imp 1799 89
imp 1800 89
imp 1760 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 1758 1815
imp 1816 89
imp 1754 1817
imp 1818 89
s 347
+ 1820 1
= 1821 386
imp 1822 89
all 1823
imp 1824 89
imp 1825 216
= 1759 589
= 169 1342
imp 1828 89
all 1829
imp 1830 89
imp 1831 343
all 1832
all 1833
s 1657
* 1835 5
s 1836
= 348 1837
imp 1838 89
all 1839
imp 1840 89
* 1 1837
+ 1842 263
= 17 1843
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
imp 1841 1848
imp 1849 89
imp 1850 89
imp 1834 1851
imp 1852 89
imp 1853 89
imp 303 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
+ 263 127
* 59 1863
= 1864 17
imp 1865 89
imp 452 1866
imp 1867 89
imp 1868 89
imp 1795 1869
imp 1870 89
imp 1871 89
imp 1862 1872
imp 1873 89
imp 1874 89
imp 1827 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
all 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
imp 1013 1889
imp 1890 89
imp 1826 1891
imp 1892 89
imp 1819 1893
imp 1749 1894
imp 1637 1895
all 1896
all 1897
all 1898
all 1899
all 1900
imp 1215 712
all 1902
all 1903
= 424 17
imp 1905 89
all 1906
imp 1907 89
imp 1908 191
imp 1321 458
imp 1910 89
imp 1911 89
imp 1297 1912
imp 1913 89
imp 1914 89
imp 1262 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 841 1929
imp 1930 89
imp 1909 1931
imp 1932 89
imp 1933 191
imp 1908 1934
all 1935
all 1936
all 1937
= 387 112
imp 1939 89
all 1940
imp 1941 89
imp 1942 1642
= 113 127
imp 1944 89
all 1945
imp 1946 89
+ 276 112
= 1948 624
= 348 1694
imp 1950 89
all 1951
imp 1952 89
+ 1699 263
= 17 1954
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
imp 1953 1959
imp 1960 89
imp 1961 89
imp 1691 1962
imp 1963 89
imp 1964 89
imp 303 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
= 387 1272
imp 1974 89
all 1975
imp 1976 89
+ 1277 127
= 17 1978
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
imp 1977 1983
imp 1984 89
imp 1985 89
imp 1270 1986
imp 1987 89
imp 1988 89
imp 303 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
imp 1997 1725
imp 1998 89
imp 1999 89
imp 1973 2000
imp 2001 89
imp 2002 89
imp 1949 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 1947 2017
imp 2018 89
imp 1943 2019
imp 2020 89
imp 1942 191
imp 1997 458
imp 2023 89
imp 2024 89
imp 1973 2025
imp 2026 89
imp 2027 89
imp 1949 2028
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
imp 2039 89
all 2040
imp 2041 89
imp 1947 2042
imp 2043 89
imp 2022 2044
imp 2045 89
imp 2046 104
imp 2021 2047
all 2048
all 2049
all 2050
all 2051
imp 180 1412
= 580 127
imp 652 1469
imp 2055 89
imp 2056 89
imp 1439 2057
imp 2058 89
imp 2059 89
imp 2054 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 92 2074
imp 2075 89
imp 2053 2076
imp 2077 89
all 2078
= 387 256
imp 2080 89
all 2081
imp 2082 89
imp 2083 191
= 424 127
imp 2085 89
all 2086
imp 2087 89
+ 425 112
= 2089 624
= 169 1657
imp 2091 89
all 2092
imp 2093 89
imp 2094 343
all 2095
all 2096
s 274
* 2098 5
s 2099
= 387 2100
imp 2101 89
all 2102
imp 2103 89
* 1 2100
+ 2105 127
= 17 2106
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
imp 2104 2111
imp 2112 89
imp 2113 89
imp 2097 2114
imp 2115 89
imp 2116 89
imp 303 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 2125 458
imp 2126 89
imp 2127 89
imp 1973 2128
imp 2129 89
imp 2130 89
imp 2090 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 2088 2145
imp 2146 89
imp 2084 2147
imp 2148 89
+ 1226 1
= 2150 256
imp 2151 89
all 2152
imp 2153 89
imp 2154 216
= 424 386
imp 2156 89
all 2157
imp 2158 89
= 2089 625
= 348 1770
imp 2161 89
all 2162
imp 2163 89
+ 1775 263
= 17 2165
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
imp 2164 2170
imp 2171 89
imp 2172 89
imp 1767 2173
imp 2174 89
imp 2175 89
imp 303 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2125 1869
imp 2185 89
imp 2186 89
imp 2184 2187
imp 2188 89
imp 2189 89
imp 2160 2190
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
imp 2201 89
all 2202
imp 2203 89
imp 2159 2204
imp 2205 89
imp 2155 2206
imp 2207 89
imp 2149 2208
imp 2021 2209
all 2210
all 2211
all 2212
all 2213
imp 1933 89
all 2215
imp 2216 89
all 2217
all 2218
= 112 483
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
imp 2224 104
imp 2223 1642
imp 2226 89
imp 2225 2227
imp 2228 89
imp 2229 89
imp 2046 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
all 2238
all 2239
+ 425 1
= 2241 263
imp 2242 89
all 2243
imp 2244 89
imp 2245 191
+ 263 1
= 2247 276
imp 2248 89
all 2249
imp 2250 89
+ 416 112
= 2252 273
= 348 390
imp 2254 89
all 2255
imp 2256 89
+ 395 263
= 17 2258
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
imp 2257 2263
imp 2264 89
imp 2265 89
imp 385 2266
imp 2267 89
imp 2268 89
imp 303 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
= 387 1659
imp 2278 89
all 2279
imp 2280 89
+ 1664 127
= 17 2282
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
imp 2281 2287
imp 2288 89
imp 2289 89
imp 1656 2290
imp 2291 89
imp 2292 89
imp 303 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
imp 2301 458
imp 2302 89
imp 2303 89
imp 2277 2304
imp 2305 89
imp 2306 89
imp 2253 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2251 2321
imp 2322 89
imp 2246 2323
imp 2324 89
= 263 483
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
imp 2330 489
imp 2329 491
imp 2332 89
imp 2331 2333
imp 2334 89
imp 2335 89
imp 2325 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
* 386 276
s 2342
= 7 2343
imp 2344 89
all 2345
imp 2346 89
* 1 2343
+ 2348 5
= 624 2349
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
imp 2347 2354
imp 2355 89
imp 2356 519
imp 2357 89
imp 2358 89
imp 2341 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
all 2370
all 2371
all 2372
all 2373
= 7 276
imp 2375 89
all 2376
imp 2377 89
+ 388 1
= 2379 276
imp 2380 89
all 2381
imp 2382 89
imp 2383 191
= 282 288
imp 2385 89
all 2386
imp 2387 89
= 287 349
v n20
= 169 2390
imp 2391 89
all 2392
imp 2393 89
imp 2394 343
all 2395
all 2396
v n18
s 2398
* 2399 5
s 2400
= 348 2401
imp 2402 89
all 2403
imp 2404 89
* 1 2401
+ 2406 263
= 17 2407
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
imp 2405 2412
imp 2413 89
imp 2414 89
imp 2397 2415
imp 2416 89
imp 2417 89
imp 303 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 2426 461
imp 2427 89
imp 2428 89
imp 2389 2429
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
imp 2388 2443
imp 2444 89
imp 2384 2445
imp 2446 89
imp 2447 496
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
* 347 288
s 2453
= 7 2454
imp 2455 89
all 2456
imp 2457 89
* 1 2454
+ 2459 5
= 1341 2460
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
imp 2458 2465
imp 2466 89
imp 2467 519
imp 2468 89
imp 2469 89
imp 2452 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2478 549
imp 2479 89
imp 2480 89
imp 272 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 2378 2489
all 2490
imp 2491 89
imp 1606 2492
imp 2493 89
imp 2494 89
imp 251 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 1326 191
imp 1369 461
imp 2505 89
imp 2506 89
imp 1333 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 1332 2521
imp 2522 89
imp 2504 2523
imp 2524 89
imp 2525 496
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
* 347 624
s 2531
= 7 2532
imp 2533 89
all 2534
imp 2535 89
* 1 2532
+ 2537 5
= 416 2538
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
imp 2536 2543
imp 2544 89
imp 2545 519
imp 2546 89
imp 2547 89
imp 2530 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
s 580
+ 2557 1
* 1820 5
s 2559
= 2558 2560
imp 2561 89
all 2562
imp 2563 89
* 1 2560
+ 2565 580
= 17 2566
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
imp 2564 2571
imp 2572 89
= 7 425
imp 2574 89
all 2575
imp 2576 89
imp 2577 2489
all 2578
imp 2579 89
imp 2573 2580
imp 2581 89
imp 2582 89
imp 251 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2556 2591
imp 2503 2592
all 2593
all 2594
all 2595
all 2596
all 2597
all 2598
= 7 263
imp 2600 89
all 2601
imp 2602 89
+ 1657 1
= 2604 276
imp 2605 89
all 2606
imp 2607 89
imp 2608 191
= 282 1263
imp 2610 89
all 2611
imp 2612 89
= 287 378
v n19
= 169 2615
imp 2616 89
all 2617
imp 2618 89
imp 2619 343
all 2620
all 2621
s 304
* 2623 5
s 2624
= 348 2625
imp 2626 89
all 2627
imp 2628 89
* 1 2625
+ 2630 263
= 17 2631
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
imp 2629 2636
imp 2637 89
imp 2638 89
imp 2622 2639
imp 2640 89
imp 2641 89
imp 303 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 2650 461
imp 2651 89
imp 2652 89
imp 2614 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 2613 2667
imp 2668 89
imp 2609 2669
imp 2670 89
imp 2671 496
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
* 347 1263
s 2677
= 7 2678
imp 2679 89
all 2680
imp 2681 89
* 1 2678
+ 2683 5
= 288 2684
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
imp 2682 2689
imp 2690 89
imp 2691 519
imp 2692 89
imp 2693 89
imp 2676 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
imp 2702 549
imp 2703 89
imp 2704 89
imp 272 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 2603 2713
all 2714
imp 2715 89
imp 1124 2716
imp 2717 89
imp 2718 89
imp 251 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
= 7 347
imp 2731 89
all 2732
imp 2733 89
imp 2734 2713
all 2735
imp 2736 89
imp 1537 2737
imp 2738 89
imp 2739 89
imp 251 2740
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
imp 2730 2751
all 2752
+ 1692 1
= 2754 276
imp 2755 89
all 2756
imp 2757 89
imp 2758 191
= 282 508
imp 2760 89
all 2761
imp 2762 89
= 287 1341
= 169 2398
imp 2765 89
all 2766
imp 2767 89
imp 2768 343
all 2769
all 2770
v n16
s 2772
* 2773 5
s 2774
= 348 2775
imp 2776 89
all 2777
imp 2778 89
* 1 2775
+ 2780 263
= 17 2781
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
imp 2779 2786
imp 2787 89
imp 2788 89
imp 2771 2789
imp 2790 89
imp 2791 89
imp 303 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2800 461
imp 2801 89
imp 2802 89
imp 2764 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 2763 2817
imp 2818 89
imp 2759 2819
imp 2820 89
imp 2821 496
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
* 347 508
s 2827
= 7 2828
imp 2829 89
all 2830
imp 2831 89
* 1 2828
+ 2833 5
= 1263 2834
imp 2835 89
all 2836
imp 2837 89
imp 2838 89
imp 2832 2839
imp 2840 89
imp 2841 519
imp 2842 89
imp 2843 89
imp 2826 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2852 549
imp 2853 89
imp 2854 89
imp 272 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 255 2863
all 2864
imp 2865 89
imp 1510 2866
imp 2867 89
imp 2868 89
imp 251 2869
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
ind 2730
hyp
spec 2878 0 2882
imp 501 2844
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
all 2889
imp 2890 89
imp 2891 549
imp 2892 89
imp 2893 89
imp 272 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
imp 255 2902
all 2903
imp 2904 89
imp 251 2905
imp 2906 89
imp 2907 89
imp 251 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
= 288 510
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
imp 507 2921
imp 2922 89
imp 2923 519
imp 2924 89
imp 2925 89
imp 501 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
imp 2934 549
imp 2935 89
imp 2936 89
imp 272 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 255 2945
all 2946
imp 2947 89
imp 251 2948
imp 2949 89
imp 2950 89
imp 251 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
all 2959
spec 576 17 2882
spec 2960 5 2961
spec 2916 1 2962
mp 574 2883 2963
intro 2964
mp 2880 2881 2965
= 424 2560
imp 2967 89
all 2968
imp 2969 89
+ 2565 112
= 17 2971
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
imp 2970 2976
imp 2977 89
imp 2978 2580
imp 2979 89
imp 2980 89
imp 251 2981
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
imp 2556 89
all 2993
+ 589 1
= 2995 263
imp 2996 89
all 2997
imp 2998 89
imp 2999 191
= 2247 416
imp 3001 89
all 3002
imp 3003 89
= 2252 1263
= 169 2772
imp 3006 89
all 3007
imp 3008 89
imp 3009 343
all 3010
all 3011
s 378
* 3013 5
s 3014
= 348 3015
imp 3016 89
all 3017
imp 3018 89
* 1 3015
+ 3020 263
= 17 3021
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
imp 3019 3026
imp 3027 89
imp 3028 89
imp 3012 3029
imp 3030 89
imp 3031 89
imp 303 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
imp 3040 2304
imp 3041 89
imp 3042 89
imp 3005 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3004 3057
imp 3058 89
imp 3000 3059
imp 3060 89
imp 3061 2336
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
* 386 416
s 3067
= 7 3068
imp 3069 89
all 3070
imp 3071 89
* 1 3068
+ 3073 5
= 273 3074
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
imp 3072 3079
imp 3080 89
imp 3081 519
imp 3082 89
imp 3083 89
imp 3066 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
* 386 273
s 3096
= 7 3097
imp 3098 89
all 3099
imp 3100 89
* 1 3097
+ 3102 5
= 508 3103
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
imp 3101 3108
imp 3109 89
imp 3110 519
imp 3111 89
imp 3112 89
imp 2341 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
all 3124
= 1263 2349
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
imp 2347 3130
imp 3131 89
imp 3132 519
imp 3133 89
imp 3134 89
imp 2341 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
all 3146
all 3147
spec 2373 127 2882
spec 3148 112 3149
spec 3125 17 3150
spec 3095 5 3151
s 425
* 3153 5
s 3154
= 424 3155
imp 3156 89
all 3157
imp 3158 89
* 1 3155
+ 3160 112
= 17 3161
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
imp 3159 3166
imp 3167 89
= 7 625
imp 3169 89
all 3170
imp 3171 89
+ 1342 1
= 3173 276
imp 3174 89
all 3175
imp 3176 89
imp 3177 191
= 282 1341
imp 3179 89
all 3180
imp 3181 89
= 287 2772
v n21
= 169 3184
imp 3185 89
all 3186
imp 3187 89
imp 3188 343
all 3189
all 3190
s 2615
* 3192 5
s 3193
= 348 3194
imp 3195 89
all 3196
imp 3197 89
* 1 3194
+ 3199 263
= 17 3200
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
imp 3198 3205
imp 3206 89
imp 3207 89
imp 3191 3208
imp 3209 89
imp 3210 89
imp 303 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
imp 3219 461
imp 3220 89
imp 3221 89
imp 3183 3222
imp 3223 89
imp 3224 89
all 3225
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
imp 3182 3236
imp 3237 89
imp 3178 3238
imp 3239 89
imp 3240 496
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
* 347 1341
s 3246
= 7 3247
imp 3248 89
all 3249
imp 3250 89
* 1 3247
+ 3252 5
= 378 3253
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
imp 3251 3258
imp 3259 89
imp 3260 519
imp 3261 89
imp 3262 89
imp 3245 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 3271 549
imp 3272 89
imp 3273 89
imp 272 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3172 3282
all 3283
imp 3284 89
imp 3168 3285
imp 3286 89
imp 3287 89
imp 251 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
spec 3297 8 2882
= 348 427
imp 3301 89
all 3302
imp 3303 89
+ 432 263
= 17 3305
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
imp 3304 3310
imp 3311 89
= 7 624
imp 3313 89
all 3314
imp 3315 89
imp 3316 3282
all 3317
imp 3318 89
imp 3312 3319
imp 3320 89
imp 3321 89
imp 251 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
= 2995 624
imp 3331 89
all 3332
imp 3333 89
imp 3334 191
+ 624 1
= 3336 416
imp 3337 89
all 3338
imp 3339 89
+ 508 112
= 3341 1263
= 387 1344
imp 3343 89
all 3344
imp 3345 89
+ 1349 127
= 17 3347
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
imp 3346 3352
imp 3353 89
imp 3354 89
imp 1340 3355
imp 3356 89
imp 3357 89
imp 303 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
imp 3366 458
imp 3367 89
imp 3368 89
imp 3040 3369
imp 3370 89
imp 3371 89
imp 3342 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 3340 3386
imp 3387 89
imp 3335 3388
imp 3389 89
= 624 483
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
imp 3395 489
imp 3394 491
imp 3397 89
imp 3396 3398
imp 3399 89
imp 3400 89
imp 3390 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
* 425 416
s 3407
= 7 3408
imp 3409 89
all 3410
imp 3411 89
* 1 3408
+ 3413 5
= 273 3414
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
imp 3412 3419
imp 3420 89
imp 3421 519
imp 3422 89
imp 3423 89
imp 3406 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
s 1261
+ 3433 1
= 3434 3155
imp 3435 89
all 3436
imp 3437 89
+ 3160 1261
= 17 3439
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
imp 3438 3444
imp 3445 89
imp 3446 3285
imp 3447 89
imp 3448 89
imp 251 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 3432 3457
imp 3330 3458
= 7 416
imp 3460 89
all 3461
imp 3462 89
+ 3013 1
= 3464 276
imp 3465 89
all 3466
imp 3467 89
imp 3468 191
= 282 378
imp 3470 89
all 3471
imp 3472 89
= 287 304
v n22
= 169 3475
imp 3476 89
all 3477
imp 3478 89
imp 3479 343
all 3480
all 3481
s 2390
* 3483 5
s 3484
= 348 3485
imp 3486 89
all 3487
imp 3488 89
* 1 3485
+ 3490 263
= 17 3491
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
imp 3489 3496
imp 3497 89
imp 3498 89
imp 3482 3499
imp 3500 89
imp 3501 89
imp 303 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3510 461
imp 3511 89
imp 3512 89
imp 3474 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
imp 3473 3527
imp 3528 89
imp 3469 3529
imp 3530 89
imp 3531 496
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
* 347 378
s 3537
= 7 3538
imp 3539 89
all 3540
imp 3541 89
* 1 3538
+ 3543 5
= 349 3544
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
imp 3542 3549
imp 3550 89
imp 3551 519
imp 3552 89
imp 3553 89
imp 3536 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 3562 549
imp 3563 89
imp 3564 89
imp 272 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 3463 3573
all 3574
imp 3575 89
imp 640 3576
imp 3577 89
imp 3578 89
imp 251 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
= 275 416
imp 3588 89
all 3589
imp 3590 89
imp 3591 191
+ 416 1
= 3593 273
imp 3594 89
all 3595
imp 3596 89
+ 1263 112
= 3598 288
= 387 3015
imp 3600 89
all 3601
imp 3602 89
+ 3020 127
= 17 3604
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
imp 3603 3609
imp 3610 89
imp 3611 89
imp 3012 3612
imp 3613 89
imp 3614 89
imp 303 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
imp 3623 458
imp 3624 89
imp 3625 89
imp 377 3626
imp 3627 89
imp 3628 89
imp 3599 3629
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
imp 3640 89
all 3641
imp 3642 89
imp 3597 3643
imp 3644 89
imp 3592 3645
imp 3646 89
= 416 483
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
imp 3652 489
imp 3651 491
imp 3654 89
imp 3653 3655
imp 3656 89
imp 3657 89
imp 3647 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
* 625 273
s 3664
= 7 3665
imp 3666 89
all 3667
imp 3668 89
* 1 3665
+ 3670 5
= 508 3671
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
imp 3669 3676
imp 3677 89
imp 3678 519
imp 3679 89
imp 3680 89
imp 3663 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
s 625
* 3690 5
s 3691
= 2558 3692
imp 3693 89
all 3694
imp 3695 89
* 1 3692
+ 3697 580
= 17 3698
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
imp 3696 3703
imp 3704 89
= 7 589
imp 3706 89
all 3707
imp 3708 89
imp 3709 3573
all 3710
imp 3711 89
imp 3705 3712
imp 3713 89
imp 3714 89
imp 251 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 3689 3723
imp 3587 3724
all 3725
+ 350 1
= 3727 276
imp 3728 89
all 3729
imp 3730 89
imp 3731 191
= 282 349
imp 3733 89
all 3734
imp 3735 89
= 287 2398
v n23
= 169 3738
imp 3739 89
all 3740
imp 3741 89
imp 3742 343
all 3743
all 3744
s 3184
* 3746 5
s 3747
= 348 3748
imp 3749 89
all 3750
imp 3751 89
* 1 3748
+ 3753 263
= 17 3754
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 3752 3759
imp 3760 89
imp 3761 89
imp 3745 3762
imp 3763 89
imp 3764 89
imp 303 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 3773 461
imp 3774 89
imp 3775 89
imp 3737 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 3736 3790
imp 3791 89
imp 3732 3792
imp 3793 89
imp 3794 496
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
* 347 349
s 3800
= 7 3801
imp 3802 89
all 3803
imp 3804 89
* 1 3801
+ 3806 5
= 2772 3807
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
imp 3805 3812
imp 3813 89
imp 3814 519
imp 3815 89
imp 3816 89
imp 3799 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3825 549
imp 3826 89
imp 3827 89
imp 272 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 2378 3836
all 3837
imp 3838 89
imp 1606 3839
imp 3840 89
imp 3841 89
imp 251 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 2577 3836
all 3851
imp 3852 89
imp 2573 3853
imp 3854 89
imp 3855 89
imp 251 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 2852 3864
imp 3850 3865
all 3866
all 3867
* 347 2772
s 3869
= 7 3870
imp 3871 89
all 3872
imp 3873 89
* 1 3870
+ 3875 5
= 304 3876
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
imp 3874 3881
imp 3882 89
imp 3883 519
imp 3884 89
imp 3885 89
imp 2452 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
imp 3894 549
imp 3895 89
imp 3896 89
imp 272 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
imp 2378 3905
all 3906
imp 3907 89
imp 1606 3908
imp 3909 89
imp 3910 89
imp 251 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 2530 2694
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 2577 3905
all 3928
imp 3929 89
imp 2573 3930
imp 3931 89
imp 3932 89
imp 251 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 3927 3941
imp 3919 3942
all 3943
all 3944
all 3945
= 2398 2460
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
imp 2458 3951
imp 3952 89
imp 3953 519
imp 3954 89
imp 3955 89
imp 2452 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 3964 549
imp 3965 89
imp 3966 89
imp 272 3967
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
imp 2378 3975
all 3976
imp 3977 89
imp 1606 3978
imp 3979 89
imp 3980 89
imp 251 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
= 1341 2538
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
imp 2536 3994
imp 3995 89
imp 3996 519
imp 3997 89
imp 3998 89
imp 2530 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 2577 3975
all 4008
imp 4009 89
imp 2573 4010
imp 4011 89
imp 4012 89
imp 251 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
imp 4007 4021
imp 3989 4022
all 4023
all 4024
all 4025
all 4026
spec 2598 263 2882
spec 4027 127 4028
spec 3946 112 4029
spec 3868 17 4030
spec 3726 5 4031
spec 3459 1 4032
mp 2503 4033 2882
mp 2556 4034 2882
mp 2591 3300 4035
intro 4036
mp 3299 2882 4037
intro 4038
gen 4039
mp 2994 3152 4040
intro 4041
dne 4042
mp 2992 2882 4043
intro 4044
gen 4045
mp 2729 2882 4046
intro 4047
dne 4048
intro 4049
gen 4050
mp 2753 2966 4051
gen 4052
gen 4053
gen 4054
intro 4055
s 1863
+ 4057 1
= 4058 3155
imp 4059 89
all 4060
imp 4061 89
+ 3160 1863
= 17 4063
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
imp 4062 4068
imp 4069 89
imp 4070 3285
imp 4071 89
imp 4072 89
imp 251 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
+ 276 263
s 4082
+ 4083 1
= 4084 3692
imp 4085 89
all 4086
imp 4087 89
+ 3697 4082
= 17 4089
imp 4090 89
all 4091
imp 4092 89
imp 4093 89
imp 4088 4094
imp 4095 89
imp 4096 3712
imp 4097 89
imp 4098 89
imp 251 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
= 169 274
imp 4108 89
all 4109
imp 4110 89
= 7 847
imp 4112 89
all 4113
imp 4114 89
* 1 847
+ 4116 5
= 276 4117
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
imp 4115 4122
imp 4123 89
imp 4124 323
imp 4111 4125
all 4126
all 4127
imp 4128 89
imp 4096 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
all 4135
s 589
* 4137 5
s 4138
= 424 4139
imp 4140 89
all 4141
imp 4142 89
* 1 4139
+ 4144 112
= 17 4145
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
imp 4143 4150
imp 4151 89
= 169 1692
imp 4153 89
all 4154
imp 4155 89
imp 977 323
imp 4156 4157
all 4158
all 4159
imp 4160 89
imp 4152 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
+ 112 17
= 273 1136
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
imp 1134 4175
imp 4176 89
imp 4177 323
imp 1128 4178
all 4179
all 4180
imp 4181 89
imp 1124 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
all 4190
all 4191
spec 1159 5 2882
spec 4192 1 4193
spec 1157 386 4194
spec 4169 4170 4195
+ 624 276
s 4197
+ 4198 1
= 4199 4139
imp 4200 89
all 4201
imp 4202 89
+ 4144 4197
= 17 4204
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
imp 4203 4209
imp 4210 89
= 7 274
imp 4212 89
all 4213
imp 4214 89
imp 4215 3836
all 4216
imp 4217 89
imp 4211 4218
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
+ 416 624
s 4230
+ 4231 1
= 4232 2100
imp 4233 89
all 4234
imp 4235 89
+ 2105 4230
= 17 4237
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
imp 4236 4242
imp 4243 89
= 7 1692
imp 4245 89
all 4246
imp 4247 89
+ 2773 1
= 4249 276
imp 4250 89
all 4251
imp 4252 89
imp 4253 191
= 282 2772
imp 4255 89
all 4256
imp 4257 89
= 287 2615
v n24
= 169 4260
imp 4261 89
all 4262
imp 4263 89
imp 4264 343
all 4265
all 4266
s 3475
* 4268 5
s 4269
= 348 4270
imp 4271 89
all 4272
imp 4273 89
* 1 4270
+ 4275 263
= 17 4276
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
imp 4274 4281
imp 4282 89
imp 4283 89
imp 4267 4284
imp 4285 89
imp 4286 89
imp 303 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
imp 4295 461
imp 4296 89
imp 4297 89
imp 4259 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
imp 4309 89
all 4310
imp 4311 89
imp 4258 4312
imp 4313 89
imp 4254 4314
imp 4315 89
imp 4316 496
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 4321 3886
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
imp 4329 549
imp 4330 89
imp 4331 89
imp 272 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
imp 4337 89
all 4338
imp 4339 89
imp 4248 4340
all 4341
imp 4342 89
imp 4244 4343
imp 4344 89
imp 4345 89
imp 251 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
all 4352
imp 4353 89
= 112 244
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
imp 242 4359
imp 4360 89
= 112 4204
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
imp 4203 4366
imp 4367 89
= 276 265
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
imp 262 4373
imp 4374 89
= 276 541
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
imp 539 4380
imp 4381 89
imp 4382 89
imp 3825 4383
imp 4384 89
imp 4385 89
imp 4375 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
imp 4215 4394
all 4395
imp 4396 89
imp 4368 4397
imp 4398 89
imp 4399 89
imp 4361 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
spec 4352 5 2882
spec 4403 1 2882
* 51 112
s 4408
= 231 4409
imp 4410 89
all 4411
imp 4412 89
* 1 4409
+ 4414 0
= 127 4415
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
imp 4413 4420
imp 4421 89
= 231 625
imp 4423 89
all 4424
imp 4425 89
= 231 589
imp 4427 89
all 4428
imp 4429 89
* 51 127
s 4431
= 7 4432
imp 4433 89
all 4434
imp 4435 89
* 1 4432
+ 4437 5
= 263 4438
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
imp 4436 4443
imp 4444 89
* 51 17
s 4446
= 7 4447
imp 4448 89
all 4449
imp 4450 89
* 1 4447
+ 4452 5
= 112 4453
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
imp 4451 4458
imp 4459 89
imp 4445 4460
imp 4430 4461
spec 4127 0 2882
spec 4462 0 4463
spec 235 276 2882
mp 4426 4464 4465
mp 4422 4466 2882
mp 251 2882 4467
mp 4096 2882 2882
= 1 624
imp 4470 89
* 256 276
s 4472
= 169 4473
imp 4474 89
all 4475
imp 4476 89
* 1 4473
+ 4478 17
= 624 4479
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
imp 4477 4484
imp 4485 89
* 533 276
s 4487
= 532 4488
imp 4489 89
all 4490
imp 4491 89
* 1 4488
+ 4493 18
= 624 4494
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
imp 4492 4499
imp 4500 89
imp 4501 89
imp 3562 4502
imp 4503 89
imp 4504 89
imp 4486 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
all 4511
= 7 273
imp 4513 89
all 4514
imp 4515 89
* 256 624
s 4517
= 169 4518
imp 4519 89
all 4520
imp 4521 89
* 1 4518
+ 4523 17
= 416 4524
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
imp 4522 4529
imp 4530 89
* 533 624
s 4532
= 532 4533
imp 4534 89
all 4535
imp 4536 89
* 1 4533
+ 4538 18
= 416 4539
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
imp 4537 4544
imp 4545 89
imp 4546 89
imp 3825 4547
imp 4548 89
imp 4549 89
imp 4531 4550
imp 4551 89
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4516 4558
spec 4559 1 2882
mp 3463 4560 2882
* 386 263
s 4562
= 169 4563
imp 4564 89
all 4565
imp 4566 89
* 1 4563
+ 4568 17
= 276 4569
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
imp 4567 4574
imp 4575 89
= 3727 624
imp 4577 89
all 4578
imp 4579 89
imp 4580 191
= 3336 349
imp 4582 89
all 4583
imp 4584 89
= 3341 2398
imp 3773 3369
imp 4587 89
imp 4588 89
imp 4586 4589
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
imp 4585 4603
imp 4604 89
imp 4581 4605
imp 4606 89
imp 4607 3401
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
* 425 349
s 4613
= 7 4614
imp 4615 89
all 4616
imp 4617 89
* 1 4614
+ 4619 5
= 2772 4620
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
imp 4618 4625
imp 4626 89
imp 4627 519
imp 4628 89
imp 4629 89
imp 4612 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
* 1226 263
s 4639
= 532 4640
imp 4641 89
all 4642
imp 4643 89
* 1 4640
+ 4645 18
= 276 4646
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
imp 4644 4651
imp 4652 89
imp 4653 89
imp 4638 4654
imp 4655 89
imp 4656 89
imp 4576 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
* 347 276
s 4666
= 169 4667
imp 4668 89
all 4669
imp 4670 89
* 1 4667
+ 4672 17
= 624 4673
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
imp 4671 4678
imp 4679 89
= 4249 416
imp 4681 89
all 4682
imp 4683 89
imp 4684 191
= 3593 2772
imp 4686 89
all 4687
imp 4688 89
= 3598 2615
imp 4295 3626
imp 4691 89
imp 4692 89
imp 4690 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
imp 4689 4707
imp 4708 89
imp 4685 4709
imp 4710 89
imp 4711 3658
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
* 625 2772
s 4717
= 7 4718
imp 4719 89
all 4720
imp 4721 89
* 1 4718
+ 4723 5
= 304 4724
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
imp 4722 4729
imp 4730 89
imp 4731 519
imp 4732 89
imp 4733 89
imp 4716 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
* 1820 276
s 4743
= 532 4744
imp 4745 89
all 4746
imp 4747 89
* 1 4744
+ 4749 18
= 624 4750
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
imp 4748 4755
imp 4756 89
imp 4757 89
imp 4742 4758
imp 4759 89
imp 4760 89
imp 4680 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
= 424 4563
imp 4770 89
all 4771
imp 4772 89
+ 4568 112
= 276 4774
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
imp 4773 4779
imp 4780 89
s 135
+ 4782 1
= 4783 4640
imp 4784 89
all 4785
imp 4786 89
+ 4645 135
= 276 4788
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
imp 4787 4793
imp 4794 89
imp 4795 89
imp 4638 4796
imp 4797 89
imp 4798 89
imp 4781 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
spec 4767 5 2882
spec 4802 1 2882
= 424 1692
imp 4807 89
all 4808
imp 4809 89
= 387 1657
imp 4811 89
all 4812
imp 4813 89
* 386 624
s 4815
= 7 4816
imp 4817 89
all 4818
imp 4819 89
* 1 4816
+ 4821 5
= 416 4822
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
imp 4820 4827
imp 4828 89
= 7 4563
imp 4830 89
all 4831
imp 4832 89
+ 4568 5
= 276 4834
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
imp 4833 4839
imp 4840 89
imp 4829 4841
imp 4814 4842
imp 1764 1176
all 4844
spec 4845 17 2882
spec 4843 5 4846
mp 4810 4847 2882
mp 4486 4848 2882
mp 272 2882 4849
mp 3562 2882 2882
+ 533 1
= 4852 1692
imp 4853 89
all 4854
imp 4855 89
= 2150 1657
imp 4857 89
all 4858
imp 4859 89
* 1226 624
s 4861
= 7 4862
imp 4863 89
all 4864
imp 4865 89
* 1 4862
+ 4867 5
= 416 4868
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
imp 4866 4873
imp 4874 89
= 7 4640
imp 4876 89
all 4877
imp 4878 89
+ 4645 5
= 276 4880
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
imp 4879 4885
imp 4886 89
imp 4875 4887
imp 4860 4888
spec 4845 168 2882
spec 4889 8 4890
= 424 508
imp 4892 89
all 4893
imp 4894 89
= 387 5
imp 4896 89
all 4897
imp 4898 89
= 2150 6
imp 4900 89
all 4901
imp 4902 89
imp 4899 4903
spec 175 168 2882
spec 4904 273 4905
mp 4895 4906 2882
mp 4856 4891 4907
mp 4501 4908 2882
mp 548 4851 4909
intro 4910
mp 3564 4850 4911
intro 4912
mp 3567 4806 4913
intro 4914
mp 4804 4805 4915
intro 4916
intro 4917
mp 4501 2882 2882
intro 4919
intro 4920
mp 4503 2882 4921
intro 4922
dne 4923
mp 4501 4918 4924
intro 4925
intro 4851
intro 4927
mp 4503 2882 4928
intro 4929
dne 4930
mp 3562 4926 4931
intro 4932
mp 4504 2882 2882
intro 4934
intro 4935
mp 4506 2882 4936
intro 4937
dne 4938
mp 4504 4933 4939
intro 4940
mp 4486 2882 2882
intro 4942
intro 4943
mp 4506 2882 4944
intro 4945
dne 4946
mp 4486 4941 4947
intro 4948
mp 4507 4949 2882
mp 4769 2882 4950
intro 4951
gen 4952
mp 4509 2882 4953
intro 4954
dne 4955
mp 4665 2882 4956
intro 4957
gen 4958
mp 4512 4561 4959
intro 4960
dne 4961
intro 4962
= 8 416
imp 4964 89
all 4965
imp 4966 89
spec 210 1 2882
spec 209 624 4968
spec 735 1 2882
spec 734 624 4970
mp 3709 4971 2882
mp 4967 4969 4972
mp 4471 4973 2882
mp 3463 4963 4974
mp 3573 2882 4975
intro 4976
= 169 850
imp 4978 89
all 4979
imp 4980 89
* 1 850
+ 4982 17
= 276 4983
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
imp 4981 4988
imp 4989 89
* 533 263
s 4991
= 532 4992
imp 4993 89
all 4994
imp 4995 89
* 1 4992
+ 4997 18
= 276 4998
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
imp 4996 5003
imp 5004 89
imp 5005 89
imp 3825 5006
imp 5007 89
imp 5008 89
imp 4990 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
= 1 5
refl 1
law 5019
subst 5018 1 624 2882 5020
* 274 112
s 5022
= 2995 5023
imp 5024 89
all 5025
imp 5026 89
* 1 5023
+ 5028 416
= 127 5029
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
imp 5027 5034
imp 5035 89
= 3173 288
imp 5037 89
all 5038
imp 5039 89
imp 5040 191
+ 288 1
= 5042 1341
imp 5043 89
all 5044
imp 5045 89
+ 349 112
= 5047 2772
= 387 2401
imp 5049 89
all 5050
imp 5051 89
+ 2406 127
= 17 5053
imp 5054 89
all 5055
imp 5056 89
imp 5057 89
imp 5052 5058
imp 5059 89
imp 5060 89
imp 2397 5061
imp 5062 89
imp 5063 89
imp 303 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5072 458
imp 5073 89
imp 5074 89
imp 3219 5075
imp 5076 89
imp 5077 89
imp 5048 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
imp 5046 5092
imp 5093 89
imp 5041 5094
imp 5095 89
= 288 483
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
imp 5101 489
imp 5100 491
imp 5103 89
imp 5102 5104
imp 5105 89
imp 5106 89
imp 5096 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
* 1657 1341
s 5113
= 7 5114
imp 5115 89
all 5116
imp 5117 89
* 1 5114
+ 5119 5
= 378 5120
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
imp 5118 5125
imp 5126 89
imp 5127 519
imp 5128 89
imp 5129 89
imp 5112 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
imp 5135 89
all 5136
imp 5137 89
+ 416 5
s 5139
+ 5140 1
* 2098 112
s 5142
= 5141 5143
imp 5144 89
all 5145
imp 5146 89
* 1 5143
+ 5148 5139
= 127 5149
imp 5150 89
all 5151
imp 5152 89
imp 5153 89
imp 5147 5154
imp 5155 89
imp 5156 89
imp 5138 5157
imp 5158 89
imp 5159 89
imp 5036 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
* 1692 127
s 5166
= 169 5167
imp 5168 89
all 5169
imp 5170 89
* 1 5167
+ 5172 17
= 263 5173
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
imp 5171 5178
imp 5179 89
= 3464 1341
imp 5181 89
all 5182
imp 5183 89
imp 5184 191
+ 1341 1
= 5186 378
imp 5187 89
all 5188
imp 5189 89
+ 2772 112
= 5191 304
= 387 3194
imp 5193 89
all 5194
imp 5195 89
+ 3199 127
= 17 5197
imp 5198 89
all 5199
imp 5200 89
imp 5201 89
imp 5196 5202
imp 5203 89
imp 5204 89
imp 3191 5205
imp 5206 89
imp 5207 89
imp 303 5208
imp 5209 89
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
imp 5216 458
imp 5217 89
imp 5218 89
imp 3510 5219
imp 5220 89
imp 5221 89
imp 5192 5222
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
imp 5233 89
all 5234
imp 5235 89
imp 5190 5236
imp 5237 89
imp 5185 5238
imp 5239 89
= 1341 483
imp 5241 89
all 5242
imp 5243 89
imp 5244 89
imp 5245 489
imp 5244 491
imp 5247 89
imp 5246 5248
imp 5249 89
imp 5250 89
imp 5240 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
* 388 378
s 5257
= 7 5258
imp 5259 89
all 5260
imp 5261 89
* 1 5258
+ 5263 5
= 349 5264
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
imp 5262 5269
imp 5270 89
imp 5271 519
imp 5272 89
imp 5273 89
imp 5256 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
* 1768 127
s 5283
= 532 5284
imp 5285 89
all 5286
imp 5287 89
* 1 5284
+ 5289 18
= 263 5290
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
imp 5288 5295
imp 5296 89
imp 5297 89
imp 5282 5298
imp 5299 89
imp 5300 89
imp 5180 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
spec 5307 276 2882
* 589 17
s 5309
= 1322 5310
imp 5311 89
all 5312
imp 5313 89
* 1 5310
+ 5315 624
= 112 5316
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
imp 5314 5321
imp 5322 89
= 2379 1263
imp 5324 89
all 5325
imp 5326 89
imp 5327 191
+ 1263 1
= 5329 288
imp 5330 89
all 5331
imp 5332 89
+ 378 112
= 5334 349
= 387 2625
imp 5336 89
all 5337
imp 5338 89
+ 2630 127
= 17 5340
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
imp 5339 5345
imp 5346 89
imp 5347 89
imp 2622 5348
imp 5349 89
imp 5350 89
imp 303 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
imp 5359 458
imp 5360 89
imp 5361 89
imp 2426 5362
imp 5363 89
imp 5364 89
imp 5335 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5333 5379
imp 5380 89
imp 5328 5381
imp 5382 89
= 1263 483
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
imp 5388 489
imp 5387 491
imp 5390 89
imp 5389 5391
imp 5392 89
imp 5393 89
imp 5383 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
* 1692 288
s 5400
= 7 5401
imp 5402 89
all 5403
imp 5404 89
* 1 5401
+ 5406 5
= 1341 5407
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
imp 5405 5412
imp 5413 89
= 624 59
imp 5415 89
imp 5414 5416
imp 5417 89
imp 5418 89
imp 5399 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
* 4137 17
s 5428
= 4199 5429
imp 5430 89
all 5431
imp 5432 89
* 1 5429
+ 5434 4197
= 112 5435
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
imp 5433 5440
imp 5441 89
imp 5442 89
imp 5427 5443
imp 5444 89
imp 5445 89
imp 5323 5446
imp 5447 89
spec 5163 263 2882
* 589 127
s 5450
= 1322 5451
imp 5452 89
all 5453
imp 5454 89
* 1 5451
+ 5456 624
= 263 5457
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
imp 5455 5462
imp 5463 89
= 2995 589
imp 5465 89
all 5466
imp 5467 89
= 275 274
imp 5469 89
all 5470
imp 5471 89
* 274 263
s 5473
= 7 5474
imp 5475 89
all 5476
imp 5477 89
* 1 5474
+ 5479 5
= 276 5480
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
imp 5478 5485
imp 5486 89
= 7 5023
imp 5488 89
all 5489
imp 5490 89
+ 5028 5
= 127 5492
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
imp 5491 5497
imp 5498 89
imp 5487 5499
imp 5472 5500
imp 977 1190
imp 4156 5502
all 5503
spec 5504 624 2882
spec 5501 276 5505
spec 92 625 2882
mp 5468 5506 5507
mp 5464 5508 2882
mp 5323 2882 5509
mp 5427 2882 2882
mp 5442 5511 2882
intro 5512
mp 5445 5510 5513
intro 5514
mp 5448 5449 5515
intro 5516
mp 5165 5308 5517
intro 5518
subst 5017 624 1 5021 5519
mp 3573 2882 5520
intro 5521
mp 4471 4977 5522
intro 5523
dne 5524
intro 5525
gen 5526
mp 3711 4469 5527
intro 5528
mp 4098 4468 5529
intro 5530
mp 4101 4407 5531
intro 5532
mp 4405 4406 5533
intro 5534
intro 5535
mp 4128 2882 2882
intro 5537
intro 5538
mp 4130 2882 5539
intro 5540
dne 5541
mp 4128 5536 5542
intro 5543
intro 4469
intro 5545
mp 4130 2882 5546
intro 5547
dne 5548
mp 4096 5544 5549
intro 5550
mp 4131 5551 2882
mp 4354 2882 5552
intro 5553
gen 5554
mp 4133 2882 5555
intro 5556
dne 5557
mp 4229 2882 5558
intro 5559
gen 5560
mp 4136 4196 5561
intro 5562
dne 5563
intro 5564
mp 2491 2882 2882
intro 5566
intro 5567
mp 2493 2882 5568
intro 5569
dne 5570
mp 2491 5565 5571
intro 5572
mp 1606 2882 2882
intro 5574
intro 5575
mp 2493 2882 5576
intro 5577
dne 5578
mp 1606 5573 5579
intro 5580
mp 2494 2882 2882
intro 5582
intro 5583
mp 2496 2882 5584
intro 5585
dne 5586
mp 2494 5581 5587
intro 5588
mp 251 2882 2882
intro 5590
intro 5591
mp 2496 2882 5592
intro 5593
dne 5594
mp 251 5589 5595
intro 5596
mp 2497 5597 2882
mp 4107 2882 5598
intro 5599
gen 5600
mp 2499 2882 5601
intro 5602
dne 5603
mp 4081 2882 5604
intro 5605
gen 5606
mp 2502 2882 5607
intro 5608
dne 5609
intro 5610
intro 5611
gen 5612
gen 5613
gen 5614
gen 5615
gen 5616
gen 5617
mp 2599 4056 5618
intro 5619
= 348 112
imp 5621 89
all 5622
imp 5623 89
imp 5624 191
= 113 263
imp 5626 89
all 5627
imp 5628 89
= 1948 416
imp 1684 2025
imp 5631 89
imp 5632 89
imp 5630 5633
imp 5634 89
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
all 5645
imp 5646 89
imp 5629 5647
imp 5648 89
imp 5625 5649
imp 5650 89
imp 5651 2230
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
spec 2239 5 2882
spec 5659 1 5660
imp 2994 89
= 7 850
imp 5663 89
all 5664
imp 5665 89
+ 4982 5
= 276 5667
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
imp 5666 5672
imp 5673 89
imp 5674 89
all 5675
imp 977 89
all 5677
imp 5678 89
= 416 316
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
imp 314 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
all 5689
spec 802 127 2882
spec 5690 112 5691
spec 5679 5 5692
imp 3432 89
all 5694
imp 5695 89
= 815 59
imp 5697 89
imp 2545 5698
imp 5699 89
imp 5700 89
imp 2530 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
spec 5694 59 2882
= 112 1
imp 2330 5711
= 112 0
imp 2329 5713
imp 5714 89
imp 5712 5715
imp 5716 89
imp 5717 89
imp 2325 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
= 69 70
imp 5724 89
imp 2356 5725
imp 5726 89
imp 5727 89
imp 5723 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
spec 5707 5 2882
imp 1641 191
imp 1719 458
imp 5736 89
imp 5737 89
imp 1684 5738
imp 5739 89
imp 5740 89
imp 1649 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
imp 1647 5755
imp 5756 89
imp 5735 5757
imp 5758 89
= 127 483
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
imp 5764 489
imp 5763 491
imp 5766 89
imp 5765 5767
imp 5768 89
imp 5769 89
imp 5759 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
= 59 59
imp 5776 89
imp 5674 5777
imp 5778 89
imp 5779 89
imp 5775 5780
imp 5781 89
spec 5731 1 2882
mp 5775 2882 2882
mp 5674 2882 2882
refl 59
law 5786
mp 5776 5785 5787
intro 5788
mp 5779 5784 5789
intro 5790
mp 5782 5783 5791
intro 5792
mp 5733 5734 5793
intro 5794
mp 5709 5710 5795
intro 5796
mp 5696 2882 5797
intro 5798
gen 5799
mp 5676 5693 5800
intro 5801
dne 5802
mp 5662 2882 5803
intro 5804
gen 5805
mp 2237 5661 5806
intro 5807
dne 5808
gen 5809
gen 5810
gen 5811
gen 5812
mp 2374 5620 5813
intro 5814
= 387 17
imp 5816 89
all 5817
imp 5818 89
imp 5819 191
= 25 127
imp 5821 89
all 5822
imp 5823 89
= 1261 624
imp 1973 1912
imp 5826 89
imp 5827 89
imp 5825 5828
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
imp 5824 5842
imp 5843 89
imp 5820 5844
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
spec 2218 5 2882
spec 5849 1 5850
imp 5764 104
imp 5763 1642
imp 5853 89
imp 5852 5854
imp 5855 89
imp 5856 89
imp 5759 5857
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
= 17 483
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
spec 5863 1 2882
= 1 1
imp 5870 5872
imp 5869 191
imp 5874 89
imp 5873 5875
imp 5876 89
imp 5877 89
imp 1933 5878
imp 5879 89
spec 2233 1 2882
mp 1933 2882 2882
intro 5020
mp 5873 2882 5883
mp 5869 2882 2882
intro 5885
dne 5886
intro 5887
mp 5874 5884 5888
intro 5889
mp 5877 5882 5890
intro 5891
mp 5880 5881 5892
intro 5893
mp 2235 5871 5894
intro 5895
mp 5865 2882 5896
intro 5897
= 0 1
imp 2224 5899
imp 2223 578
imp 5901 89
imp 5900 5902
imp 5903 89
imp 5904 89
imp 2046 5905
imp 5906 89
imp 5907 89
all 5908
imp 5909 89
spec 5863 0 2882
imp 5870 5899
imp 5869 578
imp 5913 89
imp 5912 5914
imp 5915 89
imp 5916 89
imp 1933 5917
imp 5918 89
spec 5908 1 2882
mp 5912 2882 5888
refl 0
law 5922
intro 5923
mp 5913 5921 5924
intro 5925
mp 5916 5882 5926
intro 5927
mp 5919 5920 5928
intro 5929
mp 5910 5911 5930
intro 5931
mp 5865 2882 5932
intro 5933
mp 5870 5898 5934
intro 5935
dne 5936
mp 5865 2882 5937
intro 5938
gen 5939
mp 2216 5851 5940
intro 5941
dne 5942
gen 5943
gen 5944
mp 2240 5815 5945
intro 5946
= 4852 17
imp 5948 89
all 5949
imp 5950 89
imp 5951 191
= 25 256
imp 5953 89
all 5954
imp 5955 89
= 1261 425
= 348 2100
imp 5958 89
all 5959
imp 5960 89
+ 2105 263
= 17 5962
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
imp 5961 5967
imp 5968 89
imp 5969 89
imp 2097 5970
imp 5971 89
imp 5972 89
imp 303 5973
imp 5974 89
imp 5975 89
all 5976
imp 5977 89
imp 5978 89
all 5979
imp 5980 89
imp 5981 1912
imp 5982 89
imp 5983 89
imp 5957 5984
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
imp 5956 5998
imp 5999 89
imp 5952 6000
imp 6001 89
imp 6002 89
all 6003
imp 6004 89
all 6005
imp 2218 6006
all 6007
imp 708 191
= 25 0
imp 6010 89
all 6011
imp 6012 89
= 1261 0
= 348 238
imp 6015 89
all 6016
imp 6017 89
+ 243 263
= 17 6019
imp 6020 89
all 6021
imp 6022 89
imp 6023 89
imp 6018 6024
imp 6025 89
imp 6026 89
imp 692 6027
imp 6028 89
imp 6029 89
imp 303 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
imp 6038 1912
imp 6039 89
imp 6040 89
imp 6014 6041
imp 6042 89
imp 6043 89
all 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
imp 6013 6055
imp 6056 89
imp 6009 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
all 6062
ind 2218
imp 712 578
imp 216 89
all 6066
imp 6067 89
= 580 0
imp 6038 661
imp 6070 89
imp 6071 89
imp 6069 6072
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
imp 6068 6086
imp 6087 89
imp 6065 6088
imp 6089 89
spec 6060 0 2882
imp 712 6090
spec 684 0 2882
spec 6092 1 6093
imp 5899 89
imp 6095 712
imp 97 6096
spec 210 0 2882
spec 6097 1 6098
spec 97 1 2882
mp 97 6099 6100
subst 191 0 1 2882 5923
mp 191 2882 6102
intro 6103
mp 6095 6101 6104
mp 712 6094 6105
mp 6090 6091 6106
intro 6107
mp 6062 2882 6108
intro 6109
imp 712 1412
imp 6038 2057
imp 6112 89
imp 6113 89
imp 6069 6114
imp 6115 89
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
imp 6068 6128
imp 6129 89
imp 6111 6130
imp 6131 89
spec 6060 51 2882
subst 5018 1 0 2882 5020
spec 1493 0 2882
subst 6132 0 1 6134 6135
mp 6132 6133 6136
intro 6137
mp 6062 2882 6138
intro 6139
mp 192 6110 6140
intro 6141
dne 6142
gen 6143
mp 6063 6064 6144
spec 198 1 2882
mp 192 6146 2882
= 2150 112
imp 6148 89
all 6149
imp 6150 89
imp 6151 191
= 113 386
imp 6153 89
all 6154
imp 6155 89
= 1948 625
imp 2184 2025
imp 6158 89
imp 6159 89
imp 6157 6160
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
imp 6156 6174
imp 6175 89
imp 6152 6176
imp 6177 89
imp 6178 89
all 6179
imp 6180 89
= 348 17
imp 6182 89
all 6183
imp 6184 89
imp 6185 191
= 25 263
imp 6187 89
all 6188
imp 6189 89
= 1261 416
imp 1684 1912
imp 6192 89
imp 6193 89
imp 6191 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
imp 6190 6208
imp 6209 89
imp 6186 6210
imp 6211 89
imp 6212 89
all 6213
imp 6214 89
spec 6215 1 2882
= 1821 127
imp 6217 89
all 6218
imp 6219 89
imp 6220 191
= 128 347
imp 6222 89
all 6223
imp 6224 89
= 1648 589
imp 1862 5738
imp 6227 89
imp 6228 89
imp 6226 6229
imp 6230 89
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
imp 6225 6243
imp 6244 89
imp 6221 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
= 348 256
imp 6251 89
all 6252
imp 6253 89
imp 6254 191
= 424 263
imp 6256 89
all 6257
imp 6258 89
= 2089 416
imp 1684 2128
imp 6261 89
imp 6262 89
imp 6260 6263
imp 6264 89
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
imp 6274 89
all 6275
imp 6276 89
imp 6259 6277
imp 6278 89
imp 6255 6279
imp 6280 89
imp 6281 89
all 6282
= 2241 17
imp 6284 89
all 6285
imp 6286 89
imp 6287 191
= 25 276
imp 6289 89
all 6290
imp 6291 89
= 1261 273
imp 2277 1912
imp 6294 89
imp 6295 89
imp 6293 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
all 6308
imp 6309 89
imp 6292 6310
imp 6311 89
imp 6288 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
spec 6317 6 2882
+ 3153 1
= 6319 263
imp 6320 89
all 6321
imp 6322 89
imp 6323 191
= 2247 425
imp 6325 89
all 6326
imp 6327 89
= 2252 274
= 169 3013
imp 6330 89
all 6331
imp 6332 89
imp 6333 343
all 6334
all 6335
s 388
* 6337 5
s 6338
= 348 6339
imp 6340 89
all 6341
imp 6342 89
* 1 6339
+ 6344 263
= 17 6345
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
imp 6343 6350
imp 6351 89
imp 6352 89
imp 6336 6353
imp 6354 89
imp 6355 89
imp 303 6356
imp 6357 89
imp 6358 89
all 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
imp 6364 2304
imp 6365 89
imp 6366 89
imp 6329 6367
imp 6368 89
imp 6369 89
all 6370
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
all 6376
imp 6377 89
imp 6378 89
all 6379
imp 6380 89
imp 6328 6381
imp 6382 89
imp 6324 6383
imp 6384 89
imp 6385 89
all 6386
imp 6387 89
imp 6220 216
imp 1719 1869
imp 6390 89
imp 6391 89
imp 1862 6392
imp 6393 89
imp 6394 89
imp 6226 6395
imp 6396 89
imp 6397 89
all 6398
imp 6399 89
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
imp 6406 89
all 6407
imp 6408 89
imp 6225 6409
imp 6410 89
imp 6389 6411
imp 6412 89
spec 6386 8 2882
= 6319 5
imp 6415 89
all 6416
imp 6417 89
= 18 0
imp 6418 6419
= 8 425
imp 6421 89
all 6422
imp 6423 89
= 580 274
* 59 4082
= 6426 17
imp 6427 89
imp 452 6428
imp 6429 89
imp 6430 89
imp 652 6431
imp 6432 89
imp 6433 89
imp 6364 6434
imp 6435 89
imp 6436 89
imp 6425 6437
imp 6438 89
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
all 6443
imp 6444 89
imp 6445 89
all 6446
imp 6447 89
imp 6448 89
all 6449
imp 6450 89
imp 6424 6451
imp 6452 89
imp 6420 6453
imp 6454 89
= 1 127
refl 112
law 6457
subst 6456 112 168 2882 6458
imp 5624 1642
imp 1684 2000
imp 6461 89
imp 6462 89
imp 5630 6463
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
imp 5629 6477
imp 6478 89
imp 6460 6479
imp 6480 89
= 2241 127
imp 6482 89
all 6483
imp 6484 89
imp 6485 491
= 128 276
imp 6487 89
all 6488
imp 6489 89
= 1648 273
* 59 276
= 6492 17
imp 6493 89
imp 452 6494
imp 6495 89
imp 6496 89
imp 1719 6497
imp 6498 89
imp 6499 89
imp 2277 6500
imp 6501 89
imp 6502 89
imp 6491 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
all 6512
imp 6513 89
imp 6514 89
all 6515
imp 6516 89
imp 6490 6517
imp 6518 89
imp 6486 6519
imp 6520 89
= 2241 386
imp 6522 89
all 6523
imp 6524 89
imp 6525 191
= 387 276
imp 6527 89
all 6528
imp 6529 89
= 1759 273
imp 2277 1798
imp 6532 89
imp 6533 89
imp 6531 6534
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
imp 6545 89
all 6546
imp 6547 89
imp 6530 6548
imp 6549 89
imp 6526 6550
imp 6551 89
= 6319 386
imp 6553 89
all 6554
imp 6555 89
imp 6556 6010
= 387 425
imp 6558 89
all 6559
imp 6560 89
= 1759 274
+ 276 127
* 59 6563
= 6564 17
imp 6565 89
imp 452 6566
imp 6567 89
imp 6568 89
imp 1795 6569
imp 6570 89
imp 6571 89
imp 6364 6572
imp 6573 89
imp 6574 89
imp 6562 6575
imp 6576 89
imp 6577 89
all 6578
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
imp 6561 6589
imp 6590 89
imp 6557 6591
imp 6592 89
imp 6552 6593
imp 6521 6594
= 1322 263
imp 6596 89
all 6597
imp 6598 89
imp 6599 1642
= 2247 624
imp 6601 89
all 6602
imp 6603 89
= 2252 508
imp 2301 1725
imp 6606 89
imp 6607 89
imp 1369 6608
imp 6609 89
imp 6610 89
imp 6605 6611
imp 6612 89
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
all 6623
imp 6624 89
imp 6604 6625
imp 6626 89
imp 6600 6627
imp 6628 89
= 1322 347
imp 6630 89
all 6631
imp 6632 89
imp 6633 191
= 348 624
imp 6635 89
all 6636
imp 6637 89
+ 589 112
= 6639 508
= 387 1837
imp 6641 89
all 6642
imp 6643 89
+ 1842 127
= 17 6645
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
imp 6644 6650
imp 6651 89
imp 6652 89
imp 1834 6653
imp 6654 89
imp 6655 89
imp 303 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
all 6662
imp 6663 89
imp 6664 458
imp 6665 89
imp 6666 89
imp 1369 6667
imp 6668 89
imp 6669 89
imp 6640 6670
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
imp 6681 89
all 6682
imp 6683 89
imp 6638 6684
imp 6685 89
imp 6634 6686
imp 6687 89
+ 3690 1
= 6689 347
imp 6690 89
all 6691
imp 6692 89
imp 6693 216
= 348 625
imp 6695 89
all 6696
imp 6697 89
= 6639 1692
= 169 350
imp 6700 89
all 6701
imp 6702 89
imp 6703 343
all 6704
all 6705
s 1342
* 6707 5
s 6708
= 348 6709
imp 6710 89
all 6711
imp 6712 89
* 1 6709
+ 6714 263
= 17 6715
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
imp 6713 6720
imp 6721 89
imp 6722 89
imp 6706 6723
imp 6724 89
imp 6725 89
imp 303 6726
imp 6727 89
imp 6728 89
all 6729
imp 6730 89
imp 6731 89
all 6732
imp 6733 89
imp 6664 1869
imp 6735 89
imp 6736 89
imp 6734 6737
imp 6738 89
imp 6739 89
imp 6699 6740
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
imp 6751 89
all 6752
imp 6753 89
imp 6698 6754
imp 6755 89
imp 6694 6756
imp 6757 89
imp 6688 6758
imp 6629 6759
all 6760
= 2995 112
imp 6762 89
all 6763
imp 6764 89
imp 6765 1642
= 113 416
imp 6767 89
all 6768
imp 6769 89
= 1948 1263
imp 3040 2000
imp 6772 89
imp 6773 89
imp 6771 6774
imp 6775 89
imp 6776 89
all 6777
imp 6778 89
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
all 6786
imp 6787 89
imp 6770 6788
imp 6789 89
imp 6766 6790
imp 6791 89
= 2995 256
imp 6793 89
all 6794
imp 6795 89
imp 6796 191
= 424 416
imp 6798 89
all 6799
imp 6800 89
= 2089 1263
imp 3040 2128
imp 6803 89
imp 6804 89
imp 6802 6805
imp 6806 89
imp 6807 89
all 6808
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
imp 6801 6819
imp 6820 89
imp 6797 6821
imp 6822 89
+ 4137 1
= 6824 256
imp 6825 89
all 6826
imp 6827 89
imp 6828 216
= 424 589
imp 6830 89
all 6831
imp 6832 89
= 2089 1657
= 169 2773
imp 6835 89
all 6836
imp 6837 89
imp 6838 343
all 6839
all 6840
s 3013
* 6842 5
s 6843
= 348 6844
imp 6845 89
all 6846
imp 6847 89
* 1 6844
+ 6849 263
= 17 6850
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
imp 6848 6855
imp 6856 89
imp 6857 89
imp 6841 6858
imp 6859 89
imp 6860 89
imp 303 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
all 6867
imp 6868 89
imp 6869 2187
imp 6870 89
imp 6871 89
imp 6834 6872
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
imp 6833 6886
imp 6887 89
imp 6829 6888
imp 6889 89
imp 6823 6890
imp 6792 6891
all 6892
all 6893
spec 2213 127 2882
spec 6894 17 6895
spec 6761 5 6896
spec 6595 1 6897
mp 6481 6898 2882
mp 6281 6899 2882
subst 6455 168 112 6459 6900
mp 6413 6414 6901
intro 6902
mp 6388 2882 6903
intro 6904
gen 6905
mp 6283 6318 6906
intro 6907
dne 6908
mp 6250 2882 6909
intro 6910
gen 6911
mp 5848 6216 6912
intro 6913
dne 6914
mp 6181 2882 6915
intro 6916
gen 6917
mp 196 6147 6918
intro 6919
dne 6920
mp 6005 2882 6921
intro 6922
+ 327 1
= 6924 5
imp 6925 89
all 6926
imp 6927 89
imp 6928 1412
= 8 168
imp 6930 89
all 6931
imp 6932 89
= 580 347
imp 4156 343
all 6935
all 6936
= 348 4139
imp 6938 89
all 6939
imp 6940 89
+ 4144 263
= 17 6942
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
imp 6941 6947
imp 6948 89
imp 6949 89
imp 6937 6950
imp 6951 89
imp 6952 89
imp 303 6953
imp 6954 89
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
imp 6961 2057
imp 6962 89
imp 6963 89
imp 6934 6964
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
imp 6933 6978
imp 6979 89
imp 6929 6980
imp 6981 89
spec 6003 51 2882
= 4852 5
imp 6984 89
all 6985
imp 6986 89
imp 6987 1412
= 8 256
imp 6989 89
all 6990
imp 6991 89
= 580 425
imp 5981 2057
imp 6994 89
imp 6995 89
imp 6993 6996
imp 6997 89
imp 6998 89
all 6999
imp 7000 89
imp 7001 89
all 7002
imp 7003 89
imp 7004 89
all 7005
imp 7006 89
imp 7007 89
all 7008
imp 7009 89
imp 6992 7010
imp 7011 89
imp 6988 7012
imp 7013 89
spec 1493 6 2882
subst 7014 0 1 6134 7015
mp 6982 6983 7016
intro 7017
mp 6005 2882 7018
intro 7019
mp 192 6923 7020
intro 7021
dne 7022
gen 7023
intro 7024
gen 7025
mp 6008 6145 7026
mp 2219 5947 7027
intro 7028
imp 1942 89
= 112 17
imp 7031 89
= 17 112
imp 7033 89
imp 5711 89
imp 7035 4899
imp 1081 7036
spec 210 17 2882
spec 7037 112 7038
= 348 5
imp 7040 89
all 7041
imp 7042 89
imp 7043 89
= 8 263
imp 7045 89
all 7046
imp 7047 89
imp 7044 7048
spec 1497 112 2882
spec 7049 17 7050
mp 7030 7051 2882
mp 1947 7039 7052
= 1 112
refl 17
law 7055
subst 7054 17 112 2882 7056
mp 7031 2882 7057
intro 7058
mp 7034 7053 7059
imp 1825 6419
imp 1795 6431
imp 7062 89
imp 7063 89
imp 1862 7064
imp 7065 89
imp 7066 89
imp 1827 7067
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
imp 7078 89
all 7079
imp 7080 89
imp 1013 7081
imp 7082 89
imp 7061 7083
imp 7084 89
imp 1753 1642
imp 1795 1725
imp 7087 89
imp 7088 89
imp 1684 7089
imp 7090 89
imp 7091 89
imp 1760 7092
imp 7093 89
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
all 7104
imp 7105 89
imp 1758 7106
imp 7107 89
imp 7086 7108
imp 7109 89
imp 1641 491
imp 1684 6500
imp 7112 89
imp 7113 89
imp 1649 7114
imp 7115 89
imp 7116 89
all 7117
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
imp 1647 7128
imp 7129 89
imp 7111 7130
imp 7131 89
+ 386 5
= 7133 263
imp 2245 5713
* 59 624
= 7136 17
imp 7137 89
imp 452 7138
imp 7139 89
imp 7140 89
imp 2301 7141
imp 7142 89
imp 7143 89
imp 2277 7144
imp 7145 89
imp 7146 89
imp 2253 7147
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
imp 2251 7161
imp 7162 89
imp 7135 7163
imp 7164 89
= 2241 347
imp 7166 89
all 7167
imp 7168 89
imp 7169 191
= 348 276
imp 7171 89
all 7172
imp 7173 89
= 6639 273
imp 2277 6667
imp 7176 89
imp 7177 89
imp 7175 7178
imp 7179 89
imp 7180 89
all 7181
imp 7182 89
imp 7183 89
all 7184
imp 7185 89
imp 7186 89
all 7187
imp 7188 89
imp 7189 89
all 7190
imp 7191 89
imp 7174 7192
imp 7193 89
imp 7170 7194
imp 7195 89
= 6319 347
imp 7197 89
all 7198
imp 7199 89
= 113 0
imp 7200 7201
= 348 425
imp 7203 89
all 7204
imp 7205 89
= 6639 274
+ 624 127
* 59 7208
= 7209 17
imp 7210 89
imp 452 7211
imp 7212 89
imp 7213 89
imp 6664 7214
imp 7215 89
imp 7216 89
imp 6364 7217
imp 7218 89
imp 7219 89
imp 7207 7220
imp 7221 89
imp 7222 89
all 7223
imp 7224 89
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
imp 7206 7234
imp 7235 89
imp 7202 7236
imp 7237 89
imp 7196 7238
imp 7165 7239
imp 7134 7240
+ 347 17
= 7242 276
imp 1326 1642
imp 415 1725
imp 7245 89
imp 7246 89
imp 1369 7247
imp 7248 89
imp 7249 89
imp 1333 7250
imp 7251 89
imp 7252 89
all 7253
imp 7254 89
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
imp 1332 7264
imp 7265 89
imp 7244 7266
imp 7267 89
= 1322 425
imp 7269 89
all 7270
imp 7271 89
imp 7272 191
= 2241 624
imp 7274 89
all 7275
imp 7276 89
+ 274 112
= 7278 508
= 387 6339
imp 7280 89
all 7281
imp 7282 89
+ 6344 127
= 17 7284
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
imp 7283 7289
imp 7290 89
imp 7291 89
imp 6336 7292
imp 7293 89
imp 7294 89
imp 303 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
imp 7303 458
imp 7304 89
imp 7305 89
imp 1369 7306
imp 7307 89
imp 7308 89
imp 7279 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
all 7318
imp 7319 89
imp 7320 89
all 7321
imp 7322 89
imp 7277 7323
imp 7324 89
imp 7273 7325
imp 7326 89
= 6689 425
imp 7328 89
all 7329
imp 7330 89
imp 7331 216
= 2241 625
imp 7333 89
all 7334
imp 7335 89
= 7278 1692
imp 7303 1869
imp 7338 89
imp 7339 89
imp 6734 7340
imp 7341 89
imp 7342 89
imp 7337 7343
imp 7344 89
imp 7345 89
all 7346
imp 7347 89
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
imp 7336 7357
imp 7358 89
imp 7332 7359
imp 7360 89
imp 7327 7361
imp 7268 7362
imp 7243 7363
all 7364
+ 425 17
= 7366 624
imp 3334 1642
imp 3366 1725
imp 7369 89
imp 7370 89
imp 3040 7371
imp 7372 89
imp 7373 89
imp 3342 7374
imp 7375 89
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
imp 3340 7388
imp 7389 89
imp 7368 7390
imp 7391 89
= 2995 625
imp 7393 89
all 7394
imp 7395 89
imp 7396 191
= 1322 416
imp 7398 89
all 7399
imp 7400 89
+ 1692 112
= 7402 1263
= 387 6709
imp 7404 89
all 7405
imp 7406 89
+ 6714 127
= 17 7408
imp 7409 89
all 7410
imp 7411 89
imp 7412 89
imp 7407 7413
imp 7414 89
imp 7415 89
imp 6706 7416
imp 7417 89
imp 7418 89
imp 303 7419
imp 7420 89
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
imp 7427 458
imp 7428 89
imp 7429 89
imp 3040 7430
imp 7431 89
imp 7432 89
imp 7403 7433
imp 7434 89
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
all 7439
imp 7440 89
imp 7441 89
all 7442
imp 7443 89
imp 7444 89
all 7445
imp 7446 89
imp 7401 7447
imp 7448 89
imp 7397 7449
imp 7450 89
= 6824 625
imp 7452 89
all 7453
imp 7454 89
imp 7455 216
= 1322 589
imp 7457 89
all 7458
imp 7459 89
= 7402 1657
imp 7427 1869
imp 7462 89
imp 7463 89
imp 6869 7464
imp 7465 89
imp 7466 89
imp 7461 7467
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
imp 7460 7481
imp 7482 89
imp 7456 7483
imp 7484 89
imp 7451 7485
imp 7392 7486
imp 7367 7487
all 7488
all 7489
= 1636 416
= 275 127
imp 7492 89
all 7493
imp 7494 89
imp 7495 1642
= 128 273
imp 7497 89
all 7498
imp 7499 89
= 1648 288
imp 377 1728
imp 7502 89
imp 7503 89
imp 7501 7504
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
imp 7515 89
all 7516
imp 7517 89
imp 7500 7518
imp 7519 89
imp 7496 7520
imp 7521 89
= 275 386
imp 7523 89
all 7524
imp 7525 89
imp 7526 191
= 387 273
imp 7528 89
all 7529
imp 7530 89
= 1759 288
imp 377 1798
imp 7533 89
imp 7534 89
imp 7532 7535
imp 7536 89
imp 7537 89
all 7538
imp 7539 89
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
all 7547
imp 7548 89
imp 7531 7549
imp 7550 89
imp 7527 7551
imp 7552 89
+ 2098 1
= 7554 386
imp 7555 89
all 7556
imp 7557 89
imp 7558 216
= 387 274
imp 7560 89
all 7561
imp 7562 89
= 1759 388
= 169 2623
imp 7565 89
all 7566
imp 7567 89
imp 7568 343
all 7569
all 7570
s 350
* 7572 5
s 7573
= 348 7574
imp 7575 89
all 7576
imp 7577 89
* 1 7574
+ 7579 263
= 17 7580
imp 7581 89
all 7582
imp 7583 89
imp 7584 89
imp 7578 7585
imp 7586 89
imp 7587 89
imp 7571 7588
imp 7589 89
imp 7590 89
imp 303 7591
imp 7592 89
imp 7593 89
all 7594
imp 7595 89
imp 7596 89
all 7597
imp 7598 89
imp 7599 1872
imp 7600 89
imp 7601 89
imp 7564 7602
imp 7603 89
imp 7604 89
all 7605
imp 7606 89
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
all 7611
imp 7612 89
imp 7613 89
all 7614
imp 7615 89
imp 7563 7616
imp 7617 89
imp 7559 7618
imp 7619 89
imp 7553 7620
imp 7522 7621
imp 7491 7622
all 7623
all 7624
all 7625
spec 1900 127 2882
spec 7626 112 7627
spec 7490 1 7628
spec 7365 17 7629
spec 7241 5 7630
mp 2085 7631 2882
mp 7132 7632 2882
mp 7110 7633 2882
mp 7085 2882 7634
intro 7635
gen 7636
mp 2087 7060 7637
intro 7638
dne 7639
mp 2208 2882 7640
intro 7641
imp 1825 191
imp 1862 1798
imp 7644 89
imp 7645 89
imp 1827 7646
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
all 7655
imp 7656 89
imp 7657 89
all 7658
imp 7659 89
imp 1013 7660
imp 7661 89
imp 7643 7662
imp 7663 89
= 1 18
= 13 51
= 1 17
= 424 112
imp 7668 89
all 7669
imp 7670 89
imp 7671 1412
= 113 112
imp 7673 89
all 7674
imp 7675 89
= 1948 276
imp 1997 1469
imp 7678 89
imp 7679 89
imp 1297 7680
imp 7681 89
imp 7682 89
imp 7677 7683
imp 7684 89
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
all 7692
imp 7693 89
imp 7694 89
all 7695
imp 7696 89
imp 7676 7697
imp 7698 89
imp 7672 7699
imp 7700 89
imp 7671 1642
imp 1297 2000
imp 7703 89
imp 7704 89
imp 7677 7705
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
imp 7676 7719
imp 7720 89
imp 7702 7721
imp 7722 89
= 387 127
imp 7724 89
all 7725
imp 7726 89
imp 7727 491
= 128 127
imp 7729 89
all 7730
imp 7731 89
= 1648 624
imp 1973 6500
imp 7734 89
imp 7735 89
imp 7733 7736
imp 7737 89
imp 7738 89
all 7739
imp 7740 89
imp 7741 89
all 7742
imp 7743 89
imp 7744 89
all 7745
imp 7746 89
imp 7747 89
all 7748
imp 7749 89
imp 7732 7750
imp 7751 89
imp 7728 7752
imp 7753 89
imp 7727 191
imp 1973 5738
imp 7756 89
imp 7757 89
imp 7733 7758
imp 7759 89
imp 7760 89
all 7761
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
imp 7732 7772
imp 7773 89
imp 7755 7774
imp 7775 89
imp 7776 489
imp 7754 7777
= 348 263
imp 7779 89
all 7780
imp 7781 89
imp 7782 1642
= 2247 263
imp 7784 89
all 7785
imp 7786 89
= 2252 416
imp 1684 6608
imp 7789 89
imp 7790 89
imp 7788 7791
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
imp 7787 7805
imp 7806 89
imp 7783 7807
imp 7808 89
imp 7782 191
imp 1684 2304
imp 7811 89
imp 7812 89
imp 7788 7813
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
imp 7824 89
all 7825
imp 7826 89
imp 7787 7827
imp 7828 89
imp 7810 7829
imp 7830 89
imp 7831 104
imp 7809 7832
all 7833
= 2241 112
imp 7835 89
all 7836
imp 7837 89
imp 7838 1642
= 113 276
imp 7840 89
all 7841
imp 7842 89
= 1948 273
imp 2277 2000
imp 7845 89
imp 7846 89
imp 7844 7847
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
imp 7858 89
all 7859
imp 7860 89
imp 7843 7861
imp 7862 89
imp 7839 7863
imp 7864 89
imp 7838 191
imp 2277 2025
imp 7867 89
imp 7868 89
imp 7844 7869
imp 7870 89
imp 7871 89
all 7872
imp 7873 89
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
all 7878
imp 7879 89
imp 7880 89
all 7881
imp 7882 89
imp 7843 7883
imp 7884 89
imp 7866 7885
imp 7886 89
imp 7887 104
imp 7865 7888
all 7889
all 7890
spec 2051 17 2882
spec 7891 17 7892
spec 7834 5 7893
spec 7778 51 7894
= 7 127
imp 7896 89
all 7897
imp 7898 89
imp 7899 491
= 1648 127
imp 1439 6500
imp 7902 89
imp 7903 89
imp 7901 7904
imp 7905 89
imp 7906 89
all 7907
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
imp 1081 7918
imp 7919 89
imp 7900 7920
imp 7921 89
subst 7922 112 17 2882 2882
mp 7723 7895 7923
spec 2078 17 2882
mp 7701 7924 7925
refl 5
law 7927
subst 7667 5 51 7926 7928
= 231 51
imp 1819 191
imp 1753 7931
imp 6314 191
imp 6287 7933
all 7934
spec 1937 112 2882
spec 7935 168 7936
spec 7932 1 7937
= 7 386
imp 7939 89
all 7940
imp 7941 89
subst 6456 112 17 2882 6458
spec 92 168 2882
subst 7942 17 112 7943 7944
mp 2083 7938 7945
mp 2149 7946 2882
subst 5018 1 0 7947 5020
add0 51
law 7949
subst 7930 0 1 7948 7950
subst 7666 51 5 7929 7951
refl 8
law 7953
subst 7665 8 51 7952 7954
imp 7942 1412
= 1759 127
imp 1795 1469
imp 7958 89
imp 7959 89
imp 1439 7960
imp 7961 89
imp 7962 89
imp 7957 7963
imp 7964 89
imp 7965 89
all 7966
imp 7967 89
imp 7968 89
all 7969
imp 7970 89
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
all 7975
imp 7976 89
imp 4899 7977
imp 7978 89
imp 7956 7979
imp 7980 89
= 256 193
refl 168
law 7983
subst 7982 17 112 7943 7984
spec 2078 168 2882
subst 7981 168 256 7985 7986
subst 7664 51 8 7955 7987
mp 2208 2882 7988
intro 7989
mp 7032 7642 7990
intro 7991
dne 7992
mp 2208 2882 7993
intro 7994
= 13 0
imp 5759 191
imp 1641 7997
spec 7935 17 7936
spec 7998 5 7999
mp 1942 8000 2882
mp 2021 8001 2882
subst 7667 5 0 8002 7928
= 2 0
= 113 256
imp 8005 89
all 8006
imp 8007 89
imp 1081 7043
imp 1641 8009
= 2241 5
imp 8011 89
all 8012
imp 8013 89
imp 108 8014
imp 6287 8015
all 8016
spec 125 256 2882
spec 8017 17 8018
spec 8010 168 8019
mp 1942 8020 2882
spec 102 17 2882
mp 8008 8021 8022
mp 2083 7938 8023
mp 2149 8024 2882
subst 5018 1 0 8025 5020
add0 0
law 8027
subst 8004 0 1 8026 8028
subst 7996 0 5 8003 8029
subst 7665 8 0 8030 7954
= 1821 5
imp 8032 89
all 8033
imp 8034 89
imp 8035 578
= 8 347
imp 8037 89
all 8038
imp 8039 89
= 580 589
imp 1862 661
imp 8042 89
imp 8043 89
imp 8041 8044
imp 8045 89
imp 8046 89
all 8047
imp 8048 89
imp 8049 89
all 8050
imp 8051 89
imp 8052 89
all 8053
imp 8054 89
imp 8055 89
all 8056
imp 8057 89
imp 8040 8058
imp 8059 89
imp 8036 8060
imp 8061 89
imp 8035 8062
spec 684 256 2882
spec 8063 168 8064
= 1821 6
imp 8066 89
all 8067
imp 8068 89
imp 7043 8069
spec 175 256 2882
spec 8070 17 8071
mp 1942 8072 2882
mp 2154 8065 8073
subst 7664 0 8 8031 8074
mp 2208 2882 8075
intro 8076
mp 7030 7995 8077
intro 8078
dne 8079
intro 8080
intro 8081
gen 8082
gen 8083
gen 8084
gen 8085
mp 2214 7029 8086
intro 8087
spec 1259 1 2882
= 169 17
imp 8090 89
all 8091
imp 8092 89
imp 8093 1412
= 25 17
imp 8095 89
all 8096
imp 8097 89
= 1261 263
imp 1321 1469
imp 8100 89
imp 8101 89
imp 616 8102
imp 8103 89
imp 8104 89
imp 8099 8105
imp 8106 89
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
all 8111
imp 8112 89
imp 8113 89
all 8114
imp 8115 89
imp 8116 89
all 8117
imp 8118 89
imp 8098 8119
imp 8120 89
imp 8094 8121
imp 8122 89
* 52 51
= 8124 1
+ 5 0
= 8126 5
+ 17 0
= 8128 17
= 1464 5
imp 8130 7701
imp 1522 8131
imp 1618 8132
imp 1618 8133
imp 8129 8134
+ 112 0
= 8136 112
imp 3312 89
imp 423 8138
imp 8139 89
imp 8140 89
imp 303 8141
imp 8142 89
imp 8143 89
all 8144
imp 8145 89
imp 8146 89
all 8147
imp 8148 89
= 387 427
imp 8150 89
all 8151
imp 8152 89
+ 432 127
= 17 8154
imp 8155 89
all 8156
imp 8157 89
imp 8158 89
imp 8153 8159
imp 8160 89
imp 8161 89
imp 423 8162
imp 8163 89
imp 8164 89
imp 303 8165
imp 8166 89
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
imp 7727 1412
imp 1719 1469
imp 8175 89
imp 8176 89
imp 1973 8177
imp 8178 89
imp 8179 89
imp 7733 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
all 8186
imp 8187 89
imp 8188 89
all 8189
imp 8190 89
imp 8191 89
all 8192
imp 8193 89
imp 7732 8194
imp 8195 89
imp 8174 8196
imp 8197 89
imp 1465 8198
imp 1522 8199
imp 8173 8200
imp 8149 8201
imp 8137 8202
all 8203
+ 127 0
= 8205 127
imp 7782 1412
imp 2301 1469
imp 8208 89
imp 8209 89
imp 1684 8210
imp 8211 89
imp 8212 89
imp 7788 8213
imp 8214 89
imp 8215 89
all 8216
imp 8217 89
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
imp 8224 89
all 8225
imp 8226 89
imp 7787 8227
imp 8228 89
imp 8207 8229
imp 8230 89
imp 1465 8231
imp 1522 8232
imp 652 8233
imp 1439 8234
imp 8206 8235
all 8236
all 8237
= 2241 276
imp 8239 89
all 8240
imp 8241 89
imp 8242 1412
= 282 276
imp 8244 89
all 8245
imp 8246 89
= 287 273
imp 415 1469
imp 8249 89
imp 8250 89
imp 2277 8251
imp 8252 89
imp 8253 89
imp 8248 8254
imp 8255 89
imp 8256 89
all 8257
imp 8258 89
imp 8259 89
all 8260
imp 8261 89
imp 8262 89
all 8263
imp 8264 89
imp 8265 89
all 8266
imp 8267 89
imp 8247 8268
imp 8269 89
imp 8243 8270
imp 8271 89
imp 1465 8272
imp 452 8273
imp 1321 8274
imp 616 8275
imp 8099 8276
all 8277
all 8278
all 8279
= 1322 624
imp 8281 89
all 8282
imp 8283 89
imp 8284 1327
= 3336 624
imp 8286 89
all 8287
imp 8288 89
= 3341 508
imp 3366 1375
imp 8291 89
imp 8292 89
imp 1369 8293
imp 8294 89
imp 8295 89
imp 8290 8296
imp 8297 89
imp 8298 89
all 8299
imp 8300 89
imp 8301 89
all 8302
imp 8303 89
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
all 8308
imp 8309 89
imp 8289 8310
imp 8311 89
imp 8285 8312
imp 8313 89
imp 454 8314
imp 452 8315
imp 1997 8316
imp 1297 8317
imp 7677 8318
all 8319
all 8320
all 8321
all 8322
= 2995 276
imp 8324 89
all 8325
imp 8326 89
imp 8327 1327
= 282 416
imp 8329 89
all 8330
imp 8331 89
= 287 1263
imp 3040 1378
imp 8334 89
imp 8335 89
imp 8333 8336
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
imp 8347 89
all 8348
imp 8349 89
imp 8332 8350
imp 8351 89
imp 8328 8352
imp 8353 89
imp 454 8354
imp 452 8355
imp 1321 8356
imp 1973 8357
imp 5825 8358
all 8359
all 8360
all 8361
all 8362
all 8363
spec 1410 5 2882
spec 8364 5 8365
spec 8323 51 8366
spec 8280 0 8367
spec 8238 1 8368
spec 8204 1 8369
spec 8135 51 8370
add0 5
law 8372
mp 8127 8371 8373
mp 1215 8374 2882
mp 1215 8375 2882
mp 704 8376 2882
* 5 51
* 8378 51
= 8379 1
spec 53 1 2882
= 8379 52
refl 8124
law 8383
subst 8382 52 1 8381 8384
subst 8380 52 1 8381 8385
mp 8125 8377 8386
mp 8123 2882 8387
intro 8388
gen 8389
mp 1258 8089 8390
intro 8391
dne 8392
gen 8393
mp 2079 8088 8394
intro 8395
= 424 591
imp 8397 89
all 8398
imp 8399 89
+ 596 112
= 17 8401
imp 8402 89
all 8403
imp 8404 89
imp 8405 89
imp 8400 8406
imp 8407 89
imp 8408 89
imp 588 8409
imp 8410 89
imp 8411 89
imp 303 8412
imp 8413 89
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
all 8418
imp 8419 89
imp 8420 89
all 8421
spec 1259 127 2882
= 127 112
imp 452 89
all 8425
spec 1259 17 2882
= 263 127
= 69 193
imp 8429 89
all 8430
= 59 0
imp 8432 89
spec 198 59 2882
= 0 59
imp 712 6095
spec 189 0 2882
spec 8436 59 8437
= 231 148
imp 8439 89
all 8440
imp 8441 89
imp 712 8442
imp 944 8443
spec 719 5 2882
spec 8444 1 8445
= 424 1694
imp 8447 89
all 8448
imp 8449 89
+ 1699 112
= 17 8451
imp 8452 89
all 8453
imp 8454 89
imp 8455 89
imp 8450 8456
imp 8457 89
imp 8458 89
imp 1691 8459
imp 8460 89
imp 8461 89
imp 303 8462
imp 8463 89
imp 8464 89
all 8465
imp 8466 89
imp 8467 89
all 8468
imp 8469 89
imp 8470 712
spec 1903 276 2882
spec 8471 5 8472
mp 1997 8473 2882
mp 708 8446 8474
= 424 627
imp 8476 89
all 8477
imp 8478 89
+ 632 112
= 17 8480
imp 8481 89
all 8482
imp 8483 89
imp 8484 89
imp 8479 8485
imp 8486 89
imp 8487 89
imp 623 8488
imp 8489 89
imp 8490 89
imp 303 8491
imp 8492 89
imp 8493 89
all 8494
imp 8495 89
imp 8496 89
all 8497
imp 8498 89
imp 8499 712
spec 1903 112 2882
spec 8500 1 8501
mp 452 8502 2882
mp 712 8475 8503
mp 716 8438 8504
= 1 69
subst 8506 59 0 2882 5787
mp 8435 8505 8507
intro 8508
mp 8433 8434 8509
= 276 263
* 276 193
* 263 193
= 8512 8513
* 624 193
= 8515 8512
= 624 276
imp 8516 8517
* 416 193
= 8519 221
= 416 5
imp 8520 8521
all 8522
spec 229 276 2882
spec 8523 263 8524
spec 8518 1 8525
* 624 1
* 276 1
= 8527 8528
* 624 815
= 8530 1
* 69 276
* 263 69
* 815 624
= 8534 1
= 127 1
* 69 263
* 815 276
= 8538 1
* 17 263
* 5 8540
* 276 815
= 1 8542
= 8542 1
* 5 17
* 263 8545
* 17 112
* 276 8547
= 8548 1
* 263 17
* 5 8550
* 276 112
* 17 8552
= 8553 70
* 1 276
= 8528 8555
spec 66 263 2882
spec 8556 17 8557
refl 8551
law 8559
subst 8554 8550 8540 8558 8560
* 5 263
* 8562 17
* 17 276
* 8564 1
* 17 8528
= 8565 8566
* 148 1
* 112 59
= 8568 8569
all 8570
spec 86 5 2882
spec 8571 263 8572
spec 8567 17 8573
* 263 5
* 8575 17
* 276 17
* 8577 112
* 1 112
= 8578 8579
spec 8556 5 8557
refl 8576
law 8582
subst 8580 8575 8562 8581 8583
= 1 8578
* 8577 1
* 276 70
= 8586 8587
* 624 5
* 8589 1
* 624 59
= 8590 8591
all 8592
spec 86 263 2882
spec 8593 5 8594
spec 8588 17 8595
subst 8585 8576 8546 8596 8583
subst 8549 8576 8563 8584 8597
subst 8549 8563 8551 8574 8598
subst 8549 8551 8541 8561 8599
= 8542 8528
= 721 8579
spec 66 17 2882
spec 8602 5 8603
refl 8533
law 8605
subst 8601 69 8545 8604 8606
subst 8544 8546 8541 8600 8607
subst 8543 8533 8541 8608 8606
* 8545 263
* 8547 1
* 17 721
= 8611 8612
spec 8571 17 8572
spec 8613 263 8614
= 8538 8555
refl 8537
law 8617
subst 8616 69 8545 8604 8618
subst 8539 8610 8541 8615 8619
subst 8539 8541 8533 8609 8620
= 1 8538
= 2241 1659
imp 8623 89
all 8624
imp 8625 89
+ 1664 276
= 17 8627
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
imp 8626 8632
imp 8633 89
imp 8634 89
imp 1656 8635
imp 8636 89
imp 8637 89
imp 303 8638
imp 8639 89
imp 8640 89
all 8641
imp 8642 89
imp 8643 89
all 8644
imp 8645 89
= 7208 416
= 263 0
imp 3591 8648
* 59 273
= 8650 17
imp 8651 89
imp 452 8652
imp 8653 89
imp 8654 89
imp 3623 8655
imp 8656 89
imp 8657 89
imp 377 8658
imp 8659 89
imp 8660 89
imp 3599 8661
imp 8662 89
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
all 8667
imp 8668 89
imp 8669 89
all 8670
imp 8671 89
imp 8672 89
all 8673
imp 8674 89
imp 3597 8675
imp 8676 89
imp 8649 8677
imp 8678 89
= 2754 273
imp 8680 89
all 8681
imp 8682 89
= 276 0
imp 8683 8684
+ 273 1
= 8686 508
imp 8687 89
all 8688
imp 8689 89
+ 288 112
= 8691 1341
= 387 352
imp 8693 89
all 8694
imp 8695 89
+ 357 127
= 17 8697
imp 8698 89
all 8699
imp 8700 89
imp 8701 89
imp 8696 8702
imp 8703 89
imp 8704 89
imp 346 8705
imp 8706 89
imp 8707 89
imp 303 8708
imp 8709 89
imp 8710 89
all 8711
imp 8712 89
imp 8713 89
all 8714
imp 8715 89
* 59 508
= 8717 17
imp 8718 89
imp 452 8719
imp 8720 89
imp 8721 89
imp 8716 8722
imp 8723 89
imp 8724 89
imp 2800 8725
imp 8726 89
imp 8727 89
imp 8692 8728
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
imp 8690 8742
imp 8743 89
imp 8685 8744
imp 8745 89
+ 416 263
= 8747 273
= 1322 390
imp 8749 89
all 8750
imp 8751 89
+ 395 624
= 17 8753
imp 8754 89
all 8755
imp 8756 89
imp 8757 89
imp 8752 8758
imp 8759 89
imp 8760 89
imp 385 8761
imp 8762 89
imp 8763 89
imp 303 8764
imp 8765 89
imp 8766 89
all 8767
imp 8768 89
imp 8769 89
all 8770
imp 8771 89
* 721 276
= 8773 127
imp 8420 8774
imp 8646 8775
imp 8772 8776
imp 8748 8777
imp 8746 8778
= 2604 508
imp 8780 89
all 8781
imp 8782 89
= 624 0
imp 8783 8784
+ 508 1
= 8786 1263
imp 8787 89
all 8788
imp 8789 89
+ 1341 112
= 8791 378
= 387 2775
imp 8793 89
all 8794
imp 8795 89
+ 2780 127
= 17 8797
imp 8798 89
all 8799
imp 8800 89
imp 8801 89
imp 8796 8802
imp 8803 89
imp 8804 89
imp 2771 8805
imp 8806 89
imp 8807 89
imp 303 8808
imp 8809 89
imp 8810 89
all 8811
imp 8812 89
imp 8813 89
all 8814
imp 8815 89
* 59 1263
= 8817 17
imp 8818 89
imp 452 8819
imp 8820 89
imp 8821 89
imp 8816 8822
imp 8823 89
imp 8824 89
imp 2650 8825
imp 8826 89
imp 8827 89
imp 8792 8828
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
all 8834
imp 8835 89
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
all 8840
imp 8841 89
imp 8790 8842
imp 8843 89
imp 8785 8844
imp 8845 89
+ 273 276
= 8847 508
= 2995 1344
imp 8849 89
all 8850
imp 8851 89
+ 1349 416
= 17 8853
imp 8854 89
all 8855
imp 8856 89
imp 8857 89
imp 8852 8858
imp 8859 89
imp 8860 89
imp 1340 8861
imp 8862 89
imp 8863 89
imp 303 8864
imp 8865 89
imp 8866 89
all 8867
imp 8868 89
imp 8869 89
all 8870
imp 8871 89
= 424 1272
imp 8873 89
all 8874
imp 8875 89
+ 1277 112
= 17 8877
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
imp 8876 8882
imp 8883 89
imp 8884 89
imp 1270 8885
imp 8886 89
imp 8887 89
imp 303 8888
imp 8889 89
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
all 8894
imp 8895 89
= 7136 263
imp 8896 8897
imp 415 8898
imp 8872 8899
imp 8848 8900
imp 8846 8901
all 8902
= 416 0
imp 5327 8904
* 59 288
= 8906 17
imp 8907 89
imp 452 8908
imp 8909 89
imp 8910 89
imp 5359 8911
imp 8912 89
imp 8913 89
imp 2426 8914
imp 8915 89
imp 8916 89
imp 5335 8917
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
imp 5333 8931
imp 8932 89
imp 8905 8933
imp 8934 89
+ 508 624
= 8936 1263
imp 8470 1371
imp 3366 8938
imp 3040 8939
imp 8937 8940
imp 8935 8941
all 8942
all 8943
= 273 0
imp 5040 8945
* 59 1341
= 8947 17
imp 8948 89
imp 452 8949
imp 8950 89
imp 8951 89
imp 5072 8952
imp 8953 89
imp 8954 89
imp 3219 8955
imp 8956 89
imp 8957 89
imp 5048 8958
imp 8959 89
imp 8960 89
all 8961
imp 8962 89
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
all 8967
imp 8968 89
imp 8969 89
all 8970
imp 8971 89
imp 5046 8972
imp 8973 89
imp 8946 8974
imp 8975 89
imp 452 8651
imp 3623 8977
imp 377 8978
imp 3599 8979
imp 8976 8980
all 8981
all 8982
all 8983
imp 5184 1327
imp 5216 1375
imp 8986 89
imp 8987 89
imp 3510 8988
imp 8989 89
imp 8990 89
imp 5192 8991
imp 8992 89
imp 8993 89
all 8994
imp 8995 89
imp 8996 89
all 8997
imp 8998 89
imp 8999 89
all 9000
imp 9001 89
imp 9002 89
all 9003
imp 9004 89
imp 5190 9005
imp 9006 89
imp 8985 9007
imp 9008 89
imp 8716 1624
imp 2800 9010
imp 8692 9011
imp 9009 9012
all 9013
all 9014
all 9015
all 9016
imp 3731 1327
imp 3773 1378
imp 9019 89
imp 9020 89
imp 3737 9021
imp 9022 89
imp 9023 89
all 9024
imp 9025 89
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
all 9030
imp 9031 89
imp 9032 89
all 9033
imp 9034 89
imp 3736 9035
imp 9036 89
imp 9018 9037
imp 9038 89
= 1261 378
imp 2650 1625
imp 9040 9041
imp 9039 9042
all 9043
all 9044
all 9045
all 9046
all 9047
spec 1634 416 2882
spec 9048 624 9049
spec 9017 263 9050
spec 8984 127 9051
spec 8944 112 9052
spec 8903 17 9053
spec 8779 5 9054
mp 8679 9055 2882
mp 8647 9056 2882
mp 8646 9057 2882
mp 1973 9058 2882
mp 652 9059 2882
subst 8622 8537 112 9060 8618
subst 8536 8537 8533 8621 9061
imp 3591 8684
imp 3623 8722
imp 9064 89
imp 9065 89
imp 377 9066
imp 9067 89
imp 9068 89
imp 3599 9069
imp 9070 89
imp 9071 89
all 9072
imp 9073 89
imp 9074 89
all 9075
imp 9076 89
imp 9077 89
all 9078
imp 9079 89
imp 9080 89
all 9081
imp 9082 89
imp 3597 9083
imp 9084 89
imp 9063 9085
imp 9086 89
imp 8683 8784
imp 8716 8822
imp 9089 89
imp 9090 89
imp 2800 9091
imp 9092 89
imp 9093 89
imp 8692 9094
imp 9095 89
imp 9096 89
all 9097
imp 9098 89
imp 9099 89
all 9100
imp 9101 89
imp 9102 89
all 9103
imp 9104 89
imp 9105 89
all 9106
imp 9107 89
imp 8690 9108
imp 9109 89
imp 9088 9110
imp 9111 89
* 721 624
= 9113 127
imp 8420 9114
imp 8646 9115
imp 8772 9116
imp 8748 9117
imp 9112 9118
imp 8783 8904
imp 8816 8911
imp 9121 89
imp 9122 89
imp 2650 9123
imp 9124 89
imp 9125 89
imp 8792 9126
imp 9127 89
imp 9128 89
all 9129
imp 9130 89
imp 9131 89
all 9132
imp 9133 89
imp 9134 89
all 9135
imp 9136 89
imp 9137 89
all 9138
imp 9139 89
imp 8790 9140
imp 9141 89
imp 9120 9142
imp 9143 89
= 1370 263
imp 8896 9145
imp 415 9146
imp 8872 9147
imp 8848 9148
imp 9144 9149
all 9150
imp 5327 8945
imp 5359 8952
imp 9153 89
imp 9154 89
imp 2426 9155
imp 9156 89
imp 9157 89
imp 5335 9158
imp 9159 89
imp 9160 89
all 9161
imp 9162 89
imp 9163 89
all 9164
imp 9165 89
imp 9166 89
all 9167
imp 9168 89
imp 9169 89
all 9170
imp 9171 89
imp 5333 9172
imp 9173 89
imp 9152 9174
imp 9175 89
imp 8470 8651
imp 3366 9177
imp 3040 9178
imp 8937 9179
imp 9176 9180
all 9181
all 9182
= 508 0
imp 5040 9184
* 59 378
= 9186 17
imp 9187 89
imp 452 9188
imp 9189 89
imp 9190 89
imp 5072 9191
imp 9192 89
imp 9193 89
imp 3219 9194
imp 9195 89
imp 9196 89
imp 5048 9197
imp 9198 89
imp 9199 89
all 9200
imp 9201 89
imp 9202 89
all 9203
imp 9204 89
imp 9205 89
all 9206
imp 9207 89
imp 9208 89
all 9209
imp 9210 89
imp 5046 9211
imp 9212 89
imp 9185 9213
imp 9214 89
imp 452 8718
imp 3623 9216
imp 377 9217
imp 3599 9218
imp 9215 9219
all 9220
all 9221
all 9222
spec 9017 276 9050
spec 9223 127 9224
spec 9183 112 9225
spec 9151 17 9226
spec 9119 5 9227
mp 9087 9228 2882
mp 8647 9229 2882
mp 8646 9230 2882
mp 1973 9231 2882
mp 652 9232 2882
subst 8535 112 8533 9062 9233
* 5 8564
= 1 8534
* 8545 276
spec 8613 276 8614
* 1 624
= 8534 9239
refl 8532
law 9241
subst 9240 69 8545 8604 9242
subst 8535 9237 9235 9238 9243
subst 9236 8532 9235 9244 9242
* 276 8545
* 624 8547
= 9247 1
* 5 8577
* 624 112
* 17 9250
= 9251 70
= 8527 9239
spec 66 276 2882
spec 9253 17 9254
refl 9249
law 9256
subst 9252 8577 8564 9255 9257
* 5 276
* 9259 17
* 17 624
* 9261 1
* 17 8527
= 9262 9263
spec 8571 276 8572
spec 9264 17 9265
* 276 5
* 9267 17
* 624 17
* 9269 112
= 9270 8579
spec 9253 5 9254
refl 9268
law 9273
subst 9271 9267 9259 9272 9274
= 1 9270
* 9269 1
* 624 70
= 9277 9278
* 416 5
* 9280 1
* 416 59
= 9281 9282
all 9283
spec 86 276 2882
spec 9284 5 9285
spec 9279 17 9286
subst 9276 9268 9246 9287 9274
subst 9248 9268 9260 9275 9288
subst 9248 9260 9249 9266 9289
subst 9248 9249 9235 9258 9290
= 8530 8527
* 276 69
refl 9293
law 9294
subst 9292 69 8545 8604 9295
subst 8531 9246 9235 9291 9296
subst 8531 9235 8532 9245 9297
subst 8531 8532 8533 9234 9298
subst 8529 69 193 2882 9299
mp 8514 8526 9300
mp 8511 2882 9301
intro 9302
gen 9303
mp 8431 8510 9304
intro 9305
dne 9306
mp 8428 2882 9307
intro 9308
gen 9309
mp 8426 8427 9310
intro 9311
dne 9312
mp 8424 2882 9313
intro 9314
gen 9315
mp 8422 8423 9316
intro 9317
dne 9318
mp 7031 2882 9319
intro 9320
gen 9321
mp 8422 8423 9322
intro 9323
dne 9324
mp 37 2882 9325
intro 9326
gen 9327
mp 1946 7052 9328
intro 9329
dne 9330
mp 104 2882 9331
intro 9332
spec 7998 1 7999
mp 1942 9334 2882
mp 2046 9335 2882
subst 5018 1 0 9336 5020
subst 489 0 1 9337 8002
mp 104 2882 9338
intro 9339
mp 7030 9333 9340
intro 9341
dne 9342
intro 9343
intro 9344
gen 9345
gen 9346
gen 9347
gen 9348
mp 2052 8396 9349
intro 9350
mp 1909 2882 2882
intro 9352
intro 9353
mp 1932 2882 9354
intro 9355
dne 9356
mp 1908 9357 2882
intro 9358
intro 9359
gen 9360
gen 9361
gen 9362
mp 1938 9351 9363
intro 9364
imp 1549 712
all 9366
imp 1903 9367
all 9368
imp 1522 712
all 9370
ind 1903
spec 1524 1 2882
mp 1522 9373 2882
subst 5018 1 51 9374 5020
spec 235 0 2882
subst 712 51 1 9375 9376
intro 9377
gen 9378
mp 9371 9372 9379
= 169 625
imp 9381 89
all 9382
imp 9383 89
imp 9384 343
all 9385
all 9386
imp 2978 89
imp 9387 9388
imp 9389 89
imp 9390 89
imp 303 9391
imp 9392 89
imp 9393 89
all 9394
imp 9395 89
imp 9396 89
all 9397
imp 9398 89
= 5 770
imp 9400 89
imp 452 9401
imp 9402 89
imp 9403 89
all 9404
imp 9405 89
imp 9399 9406
spec 1593 5 2882
spec 9407 1 9408
mp 1549 9409 2882
subst 7667 5 1584 2882 7928
= 231 256
imp 9412 89
all 9413
imp 9414 89
= 231 386
imp 9416 89
all 9417
imp 9418 89
= 231 1014
imp 9420 89
all 9421
imp 9422 89
imp 712 9423
imp 9419 9424
spec 719 168 2882
spec 9425 1 9426
spec 235 17 2882
mp 9415 9427 9428
imp 452 712
spec 9430 1 2882
mp 1583 9431 2882
mp 712 9429 9432
subst 712 1584 5 9411 9433
intro 9434
mp 1585 2882 2882
intro 9436
intro 9437
mp 1587 2882 9438
intro 9439
dne 9440
mp 1585 9435 9441
intro 9442
mp 1583 2882 2882
intro 9444
intro 9445
mp 1587 2882 9446
intro 9447
dne 9448
mp 1583 9443 9449
intro 9450
mp 1588 9451 2882
mp 708 2882 9452
intro 9453
gen 9454
mp 1590 9410 9455
intro 9456
dne 9457
intro 9458
gen 9459
intro 9460
gen 9461
mp 9369 9380 9462
mp 1904 9365 9463
intro 9464
imp 7200 6419
imp 6664 6431
imp 9467 89
imp 9468 89
imp 6364 9469
imp 9470 89
imp 9471 89
imp 7207 9472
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
imp 7206 9486
imp 9487 89
imp 9466 9488
imp 9489 89
= 4170 0
imp 7331 9491
* 59 4197
= 9493 17
imp 9494 89
imp 452 9495
imp 9496 89
imp 9497 89
imp 7303 9498
imp 9499 89
imp 9500 89
imp 6734 9501
imp 9502 89
imp 9503 89
imp 7337 9504
imp 9505 89
imp 9506 89
all 9507
imp 9508 89
imp 9509 89
all 9510
imp 9511 89
imp 9512 89
all 9513
imp 9514 89
imp 9515 89
all 9516
imp 9517 89
imp 7336 9518
imp 9519 89
imp 9492 9520
imp 9521 89
imp 7455 6069
* 59 4230
= 9524 17
imp 9525 89
imp 452 9526
imp 9527 89
imp 9528 89
imp 7427 9529
imp 9530 89
imp 9531 89
imp 6869 9532
imp 9533 89
imp 9534 89
imp 7461 9535
imp 9536 89
imp 9537 89
all 9538
imp 9539 89
imp 9540 89
all 9541
imp 9542 89
imp 9543 89
all 9544
imp 9545 89
imp 9546 89
all 9547
imp 9548 89
imp 7460 9549
imp 9550 89
imp 9523 9551
imp 9552 89
* 347 1
* 426 9554
* 9555 580
* 625 17
= 9556 9557
* 589 112
s 9559
+ 9560 1
= 9561 4139
imp 9562 89
all 9563
imp 9564 89
+ 4144 9559
= 17 9566
imp 9567 89
all 9568
imp 9569 89
imp 9570 89
imp 9565 9571
imp 9572 89
imp 9573 89
imp 6937 9574
imp 9575 89
imp 9576 89
imp 303 9577
imp 9578 89
imp 9579 89
all 9580
imp 9581 89
imp 9582 89
all 9583
imp 9584 89
* 274 127
s 9586
+ 9587 1
= 9588 2100
imp 9589 89
all 9590
imp 9591 89
+ 2105 9586
= 17 9593
imp 9594 89
all 9595
imp 9596 89
imp 9597 89
imp 9592 9598
imp 9599 89
imp 9600 89
imp 2097 9601
imp 9602 89
imp 9603 89
imp 303 9604
imp 9605 89
imp 9606 89
all 9607
imp 9608 89
imp 9609 89
all 9610
imp 9611 89
* 1692 263
s 9613
+ 9614 1
= 9615 1770
imp 9616 89
all 9617
imp 9618 89
+ 1775 9613
= 17 9620
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
imp 9619 9625
imp 9626 89
imp 9627 89
imp 1767 9628
imp 9629 89
imp 9630 89
imp 303 9631
imp 9632 89
imp 9633 89
all 9634
imp 9635 89
imp 9636 89
all 9637
imp 9638 89
+ 425 347
= 9640 625
+ 625 425
= 9642 589
* 1657 276
s 9644
+ 9645 1
= 9646 1837
imp 9647 89
all 9648
imp 9649 89
+ 1842 9644
= 17 9651
imp 9652 89
all 9653
imp 9654 89
imp 9655 89
imp 9650 9656
imp 9657 89
imp 9658 89
imp 1834 9659
imp 9660 89
imp 9661 89
imp 303 9662
imp 9663 89
imp 9664 89
all 9665
imp 9666 89
imp 9667 89
all 9668
imp 9669 89
= 424 2100
imp 9671 89
all 9672
imp 9673 89
+ 2105 112
= 17 9675
imp 9676 89
all 9677
imp 9678 89
imp 9679 89
imp 9674 9680
imp 9681 89
imp 9682 89
imp 2097 9683
imp 9684 89
imp 9685 89
imp 303 9686
imp 9687 89
imp 9688 89
all 9689
imp 9690 89
imp 9691 89
all 9692
imp 9693 89
* 9557 1
* 9695 1863
= 9696 9559
= 7554 589
imp 9698 89
all 9699
imp 9700 89
= 1863 0
imp 9701 9702
= 2995 274
imp 9704 89
all 9705
imp 9706 89
+ 1657 112
= 9708 388
= 387 6844
imp 9710 89
all 9711
imp 9712 89
+ 6849 127
= 17 9714
imp 9715 89
all 9716
imp 9717 89
imp 9718 89
imp 9713 9719
imp 9720 89
imp 9721 89
imp 6841 9722
imp 9723 89
imp 9724 89
imp 303 9725
imp 9726 89
imp 9727 89
all 9728
imp 9729 89
imp 9730 89
all 9731
imp 9732 89
+ 273 416
* 59 9734
= 9735 17
imp 9736 89
imp 452 9737
imp 9738 89
imp 9739 89
imp 9733 9740
imp 9741 89
imp 9742 89
imp 7599 9743
imp 9744 89
imp 9745 89
imp 9709 9746
imp 9747 89
imp 9748 89
all 9749
imp 9750 89
imp 9751 89
all 9752
imp 9753 89
imp 9754 89
all 9755
imp 9756 89
imp 9757 89
all 9758
imp 9759 89
imp 9707 9760
imp 9761 89
imp 9703 9762
imp 9763 89
imp 9697 9764
imp 9694 9765
imp 9639 9766
imp 9670 9767
imp 9643 9768
+ 589 625
= 9770 274
* 388 624
s 9772
+ 9773 1
= 9774 6339
imp 9775 89
all 9776
imp 9777 89
+ 6344 9772
= 17 9779
imp 9780 89
all 9781
imp 9782 89
imp 9783 89
imp 9778 9784
imp 9785 89
imp 9786 89
imp 6336 9787
imp 9788 89
imp 9789 89
imp 303 9790
imp 9791 89
imp 9792 89
all 9793
imp 9794 89
imp 9795 89
all 9796
imp 9797 89
= 424 1770
imp 9799 89
all 9800
imp 9801 89
+ 1775 112
= 17 9803
imp 9804 89
all 9805
imp 9806 89
imp 9807 89
imp 9802 9808
imp 9809 89
imp 9810 89
imp 1767 9811
imp 9812 89
imp 9813 89
imp 303 9814
imp 9815 89
imp 9816 89
all 9817
imp 9818 89
imp 9819 89
all 9820
imp 9821 89
= 6426 9586
+ 1768 1
= 9824 274
imp 9825 89
all 9826
imp 9827 89
= 4082 0
imp 9828 9829
= 275 1692
imp 9831 89
all 9832
imp 9833 89
+ 388 112
= 9835 1342
= 169 2399
imp 9837 89
all 9838
imp 9839 89
imp 9840 343
all 9841
all 9842
s 2773
* 9844 5
s 9845
= 348 9846
imp 9847 89
all 9848
imp 9849 89
* 1 9846
+ 9851 263
= 17 9852
imp 9853 89
all 9854
imp 9855 89
imp 9856 89
imp 9850 9857
imp 9858 89
imp 9859 89
imp 9843 9860
imp 9861 89
imp 9862 89
imp 303 9863
imp 9864 89
imp 9865 89
all 9866
imp 9867 89
imp 9868 89
all 9869
imp 9870 89
= 387 7574
imp 9872 89
all 9873
imp 9874 89
+ 7579 127
= 17 9876
imp 9877 89
all 9878
imp 9879 89
imp 9880 89
imp 9875 9881
imp 9882 89
imp 9883 89
imp 7571 9884
imp 9885 89
imp 9886 89
imp 303 9887
imp 9888 89
imp 9889 89
all 9890
imp 9891 89
imp 9892 89
all 9893
imp 9894 89
+ 508 273
* 59 9896
= 9897 17
imp 9898 89
imp 452 9899
imp 9900 89
imp 9901 89
imp 9895 9902
imp 9903 89
imp 9904 89
imp 9871 9905
imp 9906 89
imp 9907 89
imp 9836 9908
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
imp 9919 89
all 9920
imp 9921 89
imp 9834 9922
imp 9923 89
imp 9830 9924
imp 9925 89
imp 9823 9926
imp 9822 9927
imp 6664 9928
imp 9798 9929
imp 9771 9930
all 9931
+ 274 589
= 9933 1692
= 424 1837
imp 9935 89
all 9936
imp 9937 89
+ 1842 112
= 17 9939
imp 9940 89
all 9941
imp 9942 89
imp 9943 89
imp 9938 9944
imp 9945 89
imp 9946 89
imp 1834 9947
imp 9948 89
imp 9949 89
imp 303 9950
imp 9951 89
imp 9952 89
all 9953
imp 9954 89
imp 9955 89
all 9956
imp 9957 89
+ 1835 1
= 9959 1692
imp 9960 89
all 9961
imp 9962 89
= 4197 0
imp 9963 9964
= 2754 1657
imp 9966 89
all 9967
imp 9968 89
+ 1342 112
= 9970 3013
= 169 3192
imp 9972 89
all 9973
imp 9974 89
imp 9975 343
all 9976
all 9977
s 2623
* 9979 5
s 9980
= 348 9981
imp 9982 89
all 9983
imp 9984 89
* 1 9981
+ 9986 263
= 17 9987
imp 9988 89
all 9989
imp 9990 89
imp 9991 89
imp 9985 9992
imp 9993 89
imp 9994 89
imp 9978 9995
imp 9996 89
imp 9997 89
imp 303 9998
imp 9999 89
imp 10000 89
all 10001
imp 10002 89
imp 10003 89
all 10004
imp 10005 89
= 387 9846
imp 10007 89
all 10008
imp 10009 89
+ 9851 127
= 17 10011
imp 10012 89
all 10013
imp 10014 89
imp 10015 89
imp 10010 10016
imp 10017 89
imp 10018 89
imp 9843 10019
imp 10020 89
imp 10021 89
imp 303 10022
imp 10023 89
imp 10024 89
all 10025
imp 10026 89
imp 10027 89
all 10028
imp 10029 89
+ 1263 508
* 59 10031
= 10032 17
imp 10033 89
imp 452 10034
imp 10035 89
imp 10036 89
imp 10030 10037
imp 10038 89
imp 10039 89
imp 10006 10040
imp 10041 89
imp 10042 89
imp 9971 10043
imp 10044 89
imp 10045 89
all 10046
imp 10047 89
imp 10048 89
all 10049
imp 10050 89
imp 10051 89
all 10052
imp 10053 89
imp 10054 89
all 10055
imp 10056 89
imp 9969 10057
imp 10058 89
imp 9965 10059
imp 10060 89
imp 9494 10061
imp 9958 10062
imp 7303 10063
imp 6734 10064
imp 9934 10065
all 10066
all 10067
+ 6337 1
= 10069 1657
imp 10070 89
all 10071
imp 10072 89
= 4230 0
imp 10073 10074
= 2604 388
imp 10076 89
all 10077
imp 10078 89
+ 3013 112
= 10080 350
= 169 3483
imp 10082 89
all 10083
imp 10084 89
imp 10085 343
all 10086
all 10087
s 2399
* 10089 5
s 10090
= 348 10091
imp 10092 89
all 10093
imp 10094 89
* 1 10091
+ 10096 263
= 17 10097
imp 10098 89
all 10099
imp 10100 89
imp 10101 89
imp 10095 10102
imp 10103 89
imp 10104 89
imp 10088 10105
imp 10106 89
imp 10107 89
imp 303 10108
imp 10109 89
imp 10110 89
all 10111
imp 10112 89
imp 10113 89
all 10114
imp 10115 89
= 387 9981
imp 10117 89
all 10118
imp 10119 89
+ 9986 127
= 17 10121
imp 10122 89
all 10123
imp 10124 89
imp 10125 89
imp 10120 10126
imp 10127 89
imp 10128 89
imp 9978 10129
imp 10130 89
imp 10131 89
imp 303 10132
imp 10133 89
imp 10134 89
all 10135
imp 10136 89
imp 10137 89
all 10138
imp 10139 89
+ 288 1263
* 59 10141
= 10142 17
imp 10143 89
imp 452 10144
imp 10145 89
imp 10146 89
imp 10140 10147
imp 10148 89
imp 10149 89
imp 10116 10150
imp 10151 89
imp 10152 89
imp 10081 10153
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
imp 10079 10167
imp 10168 89
imp 10075 10169
imp 10170 89
imp 9525 10171
imp 452 10172
imp 7427 10173
imp 6869 10174
imp 7461 10175
all 10176
all 10177
all 10178
+ 6707 1
= 10180 388
imp 10181 89
all 10182
imp 10183 89
imp 10184 1327
= 2379 1342
imp 10186 89
all 10187
imp 10188 89
+ 350 112
= 10190 2773
= 169 3746
imp 10192 89
all 10193
imp 10194 89
imp 10195 343
all 10196
all 10197
s 3192
* 10199 5
s 10200
= 348 10201
imp 10202 89
all 10203
imp 10204 89
* 1 10201
+ 10206 263
= 17 10207
imp 10208 89
all 10209
imp 10210 89
imp 10211 89
imp 10205 10212
imp 10213 89
imp 10214 89
imp 10198 10215
imp 10216 89
imp 10217 89
imp 303 10218
imp 10219 89
imp 10220 89
all 10221
imp 10222 89
imp 10223 89
all 10224
imp 10225 89
= 387 10091
imp 10227 89
all 10228
imp 10229 89
+ 10096 127
= 17 10231
imp 10232 89
all 10233
imp 10234 89
imp 10235 89
imp 10230 10236
imp 10237 89
imp 10238 89
imp 10088 10239
imp 10240 89
imp 10241 89
imp 303 10242
imp 10243 89
imp 10244 89
all 10245
imp 10246 89
imp 10247 89
all 10248
imp 10249 89
imp 10250 1375
imp 10251 89
imp 10252 89
imp 10226 10253
imp 10254 89
imp 10255 89
imp 10191 10256
imp 10257 89
imp 10258 89
all 10259
imp 10260 89
imp 10261 89
all 10262
imp 10263 89
imp 10264 89
all 10265
imp 10266 89
imp 10267 89
all 10268
imp 10269 89
imp 10189 10270
imp 10271 89
imp 10185 10272
imp 10273 89
imp 454 10274
imp 452 10275
imp 9733 10276
imp 7599 10277
imp 9709 10278
all 10279
all 10280
all 10281
all 10282
= 1261 1342
+ 6842 1
= 10285 276
imp 10286 89
all 10287
imp 10288 89
imp 10289 1327
= 282 3013
imp 10291 89
all 10292
imp 10293 89
= 287 2623
= 169 4268
imp 10296 89
all 10297
imp 10298 89
imp 10299 343
all 10300
all 10301
s 3483
* 10303 5
s 10304
= 348 10305
imp 10306 89
all 10307
imp 10308 89
* 1 10305
+ 10310 263
= 17 10311
imp 10312 89
all 10313
imp 10314 89
imp 10315 89
imp 10309 10316
imp 10317 89
imp 10318 89
imp 10302 10319
imp 10320 89
imp 10321 89
imp 303 10322
imp 10323 89
imp 10324 89
all 10325
imp 10326 89
imp 10327 89
all 10328
imp 10329 89
imp 10330 1378
imp 10331 89
imp 10332 89
imp 10295 10333
imp 10334 89
imp 10335 89
all 10336
imp 10337 89
imp 10338 89
all 10339
imp 10340 89
imp 10341 89
all 10342
imp 10343 89
imp 10344 89
all 10345
imp 10346 89
imp 10294 10347
imp 10348 89
imp 10290 10349
imp 10350 89
imp 454 10351
imp 452 10352
imp 1321 10353
imp 9871 10354
imp 10284 10355
all 10356
all 10357
all 10358
all 10359
all 10360
spec 1410 625 2882
spec 10361 425 10362
spec 10283 580 10363
spec 10179 347 10364
spec 10068 9557 10365
spec 9932 426 10366
spec 9769 9554 10367
= 9642 1
+ 425 263
s 10370
+ 625 276
s 10372
= 10373 193
refl 10371
law 10375
subst 10374 10370 624 2882 10376
+ 263 276
+ 51 10378
+ 51 10379
= 1 10373
= 10373 1
+ 10379 51
+ 276 624
+ 51 10384
+ 10385 51
= 10386 1
+ 10378 51
+ 51 10388
+ 10384 51
+ 51 10390
= 10391 231
= 10390 1
+ 51 276
+ 263 10394
+ 276 231
+ 51 282
= 10396 10397
+ 624 8
+ 5 3336
= 10399 10400
all 10401
spec 34 263 2882
spec 10402 51 10403
spec 10398 276 10404
+ 276 51
+ 263 10406
+ 624 51
+ 276 10408
= 10409 282
+ 1 624
= 3336 10411
spec 15 276 2882
spec 10412 51 10413
refl 10407
law 10415
subst 10410 10406 10394 10414 10416
+ 10384 1
+ 276 3336
= 10418 10419
+ 624 5
+ 10421 1
= 10422 10399
all 10423
spec 23 263 2882
spec 10424 276 10425
spec 10420 51 10426
subst 10393 10407 10395 10417 10427
subst 10393 10395 10379 10405 10428
refl 10389
law 10430
subst 10392 10388 10379 10429 10431
+ 10385 1
+ 51 10418
= 10433 10434
+ 51 5
+ 10436 1
+ 51 8
= 10437 10438
all 10439
spec 23 51 2882
spec 10440 10378 10441
spec 10435 51 10442
subst 10387 10389 10380 10432 10443
s 10379
= 1 10386
+ 10379 0
s 10447
+ 10385 0
s 10449
= 10450 193
add0 10379
law 10452
refl 10448
law 10454
subst 10451 10447 10379 10453 10455
addS 10379 0
law 10457
subst 10387 10448 10445 10456 10458
refl 10383
law 10460
subst 10446 10383 10445 10459 10461
= 10372 1
+ 10394 263
+ 51 624
+ 10465 276
= 10466 1
+ 51 4082
+ 51 4197
= 10469 231
spec 10412 263 10413
refl 10468
law 10472
subst 10470 4082 10378 10471 10473
+ 10465 1
+ 51 3336
= 10475 10476
spec 10440 276 10441
spec 10477 263 10478
subst 10467 10468 10379 10474 10479
+ 1 276
= 10372 10481
= 625 1
= 1 10408
= 10408 1
+ 276 0
s 10486
+ 624 0
s 10488
= 10489 193
add0 276
law 10491
refl 10487
law 10493
subst 10490 10486 276 10492 10494
addS 276 0
law 10496
subst 10485 10487 425 10495 10497
refl 10406
law 10499
subst 10484 10406 425 10498 10500
subst 10483 10406 10394 10414 10501
refl 10370
law 10503
subst 10482 425 10394 10502 10504
subst 10463 10464 10379 10480 10505
subst 10374 10370 10379 10506 10376
subst 10382 10445 10383 10462 10507
subst 10382 10383 10380 10444 10508
subst 10381 10371 10380 10509 10376
+ 51 263
+ 10394 10511
+ 10465 10394
= 10513 1
+ 276 10511
+ 51 10515
+ 624 10394
+ 51 10517
= 10518 231
= 10517 1
+ 624 231
= 10521 10476
+ 416 8
+ 5 3593
= 10523 10524
all 10525
spec 34 276 2882
spec 10526 51 10527
spec 10522 263 10528
subst 10520 10468 10379 10474 10529
refl 10516
law 10531
subst 10519 10515 10379 10530 10532
spec 10477 10511 10478
subst 10514 10516 10380 10533 10534
+ 10394 347
+ 10465 425
= 10537 10475
= 425 1
+ 263 51
= 282 10481
spec 15 263 2882
spec 10541 51 10542
= 1 10406
= 10406 1
+ 263 0
s 10546
= 10487 193
add0 263
law 10549
refl 10547
law 10551
subst 10548 10546 263 10550 10552
addS 263 0
law 10554
subst 10545 10547 347 10553 10555
refl 10540
law 10557
subst 10544 10540 347 10556 10558
subst 10539 10540 10511 10543 10559
refl 10536
law 10561
subst 10538 347 10511 10560 10562
+ 1 425
= 9642 10564
refl 9640
law 10566
subst 10565 425 10394 10502 10567
subst 10369 10536 10512 10563 10568
subst 10369 10512 10380 10535 10569
subst 10369 10380 10371 10510 10570
subst 10369 10371 625 10377 10571
mp 9641 10368 10572
= 424 1659
imp 10574 89
all 10575
imp 10576 89
+ 1664 112
= 17 10578
imp 10579 89
all 10580
imp 10581 89
imp 10582 89
imp 10577 10583
imp 10584 89
imp 10585 89
imp 1656 10586
imp 10587 89
imp 10588 89
imp 303 10589
imp 10590 89
imp 10591 89
all 10592
imp 10593 89
imp 10594 89
all 10595
imp 10596 89
* 1657 112
s 10598
+ 10599 1
= 10600 1837
imp 10601 89
all 10602
imp 10603 89
+ 1842 10598
= 17 10605
imp 10606 89
all 10607
imp 10608 89
imp 10609 89
imp 10604 10610
imp 10611 89
imp 10612 89
imp 1834 10613
imp 10614 89
imp 10615 89
imp 303 10616
imp 10617 89
imp 10618 89
all 10619
imp 10620 89
imp 10621 89
all 10622
imp 10623 89
imp 10597 10624
spec 1255 624 2882
spec 10625 17 10626
mp 1973 10627 2882
mp 9639 10573 10628
* 1692 112
s 10630
+ 10631 1
= 10632 1770
imp 10633 89
all 10634
imp 10635 89
+ 1775 10630
= 17 10637
imp 10638 89
all 10639
imp 10640 89
imp 10641 89
imp 10636 10642
imp 10643 89
imp 10644 89
imp 1767 10645
imp 10646 89
imp 10647 89
imp 303 10648
imp 10649 89
imp 10650 89
all 10651
imp 10652 89
imp 10653 89
all 10654
imp 10655 89
imp 8470 10656
spec 1255 276 2882
spec 10657 5 10658
mp 1997 10659 2882
mp 9612 10629 10660
+ 5023 1
= 10662 2100
imp 10663 89
all 10664
imp 10665 89
+ 2105 5022
= 17 10667
imp 10668 89
all 10669
imp 10670 89
imp 10671 89
imp 10666 10672
imp 10673 89
imp 10674 89
imp 2097 10675
imp 10676 89
imp 10677 89
imp 303 10678
imp 10679 89
imp 10680 89
all 10681
imp 10682 89
imp 10683 89
all 10684
imp 10685 89
imp 8896 10686
spec 1255 263 2882
spec 10687 1 10688
mp 8420 10689 2882
mp 9585 10661 10690
* 9557 426
* 10692 1863
= 10693 1
* 5 9554
* 10695 127
* 425 10696
* 426 1
* 10698 112
* 347 10699
+ 10697 10700
* 17 426
* 10702 263
* 625 10703
* 9557 5
* 10705 127
* 425 10706
+ 10704 10707
= 10708 1
* 425 17
* 347 17
+ 10710 10711
* 625 112
* 425 112
+ 10713 10714
* 193 112
= 10715 10716
= 1 416
= 1 10372
subst 10719 10370 624 2882 10504
refl 624
law 10721
subst 10718 624 10370 10720 10722
= 10715 1
+ 8540 8564
+ 17 10725
+ 17 10726
* 10371 17
* 10373 112
= 1 10729
= 10729 1
* 10380 17
+ 51 10385
* 10733 112
= 10734 1
* 10379 17
+ 4446 10736
* 10385 112
+ 4408 10738
= 10739 1
+ 17 10736
+ 112 10738
= 10742 113
= 10738 1
* 10378 17
+ 4446 10745
* 10384 112
+ 4408 10747
= 10748 1
+ 17 10745
+ 112 10747
= 10751 113
= 10747 1
+ 8550 8577
+ 8552 9250
= 10755 1
+ 8540 8577
* 112 276
+ 10758 9250
+ 10758 1
= 10759 10760
refl 10757
law 10762
subst 10761 8577 8564 9255 10763
+ 1 9250
= 10755 10765
refl 10754
law 10767
subst 10766 8550 8540 8558 10768
subst 10756 10757 10725 10764 10769
* 10384 1
+ 8528 8527
= 10771 10772
* 10421 1
+ 8527 59
= 10774 10775
all 10776
spec 80 263 2882
spec 10777 276 10778
spec 10773 17 10779
subst 10753 10754 10725 10770 10780
refl 10750
law 10782
subst 10752 10745 10725 10781 10783
+ 1 10747
= 10748 10785
spec 56 17 2882
refl 10746
law 10788
subst 10786 4446 17 10787 10789
subst 10749 10750 10726 10784 10790
* 10385 1
+ 55 10771
= 10792 10793
* 10436 1
+ 55 59
= 10795 10796
all 10797
spec 80 51 2882
spec 10798 10378 10799
spec 10794 17 10800
subst 10744 10746 10726 10791 10801
refl 10741
law 10803
subst 10743 10736 10726 10802 10804
+ 1 10738
= 10739 10806
refl 10737
law 10808
subst 10807 4446 17 10787 10809
subst 10740 10741 10727 10805 10810
* 10733 1
+ 55 10792
= 10812 10813
spec 10798 10379 10799
spec 10814 17 10815
subst 10735 10737 10727 10811 10816
= 10729 8579
refl 10728
law 10819
subst 10818 10371 10380 10509 10820
subst 10731 10732 10727 10817 10821
subst 10730 10728 10727 10822 10820
+ 17 8564
+ 17 8540
+ 10824 10825
* 112 624
+ 112 10827
+ 112 10758
+ 10828 10829
= 10830 1
+ 8564 10825
+ 17 10832
+ 10827 10829
+ 112 10834
= 10835 113
= 10834 1
+ 8564 8540
+ 17 10838
+ 10827 10758
+ 112 10840
= 10841 113
+ 10827 1
+ 1 10827
= 10843 10844
spec 15 8564 2882
spec 10845 8540 10846
refl 10839
law 10848
subst 10842 10838 10725 10847 10849
+ 10827 113
+ 112 10843
= 10851 10852
* 127 416
+ 10854 8
+ 10854 1
+ 5 10856
= 10855 10857
all 10858
spec 34 8564 2882
spec 10859 17 10860
spec 10853 8540 10861
subst 10837 10839 10726 10850 10862
refl 10833
law 10864
subst 10836 10832 10726 10863 10865
+ 10828 1
= 10867 10852
+ 127 5
+ 10869 1
+ 127 8
= 10870 10871
all 10872
spec 23 17 2882
spec 10873 8564 10874
spec 10868 10825 10875
subst 10831 10833 10727 10866 10876
+ 10824 10711
+ 10828 10714
= 10879 10867
= 10714 1
* 10511 17
* 10394 112
= 10883 1
+ 4446 8550
+ 4408 8552
= 10886 1
+ 17 8550
+ 112 8552
= 10889 113
refl 10888
law 10891
subst 10890 8550 8540 8558 10892
+ 1 8552
= 10886 10894
refl 10885
law 10896
subst 10895 4446 17 10787 10897
subst 10887 10888 10825 10893 10898
* 10394 1
+ 55 8528
= 10900 10901
spec 10798 263 10799
spec 10902 17 10903
subst 10884 10885 10825 10899 10904
= 10714 8579
refl 10711
law 10907
subst 10906 347 10511 10560 10908
subst 10881 10882 10825 10905 10909
refl 10878
law 10911
subst 10880 10711 10825 10910 10912
+ 1 10714
= 10715 10914
= 10713 1
* 10394 17
* 10465 112
= 10918 1
+ 4446 8577
+ 4408 9250
= 10921 1
+ 17 8577
+ 112 9250
= 10924 113
refl 10923
law 10926
subst 10925 8577 8564 9255 10927
= 10921 10765
refl 10920
law 10930
subst 10929 4446 17 10787 10931
subst 10922 10923 10824 10928 10932
* 10465 1
+ 55 8527
= 10934 10935
spec 10798 276 10799
spec 10936 17 10937
subst 10919 10920 10824 10933 10938
= 10713 8579
refl 10710
law 10941
subst 10940 425 10394 10502 10942
subst 10916 10917 10824 10939 10943
refl 10712
law 10945
subst 10915 10710 10824 10944 10946
subst 10724 10878 10826 10913 10947
subst 10724 10826 10727 10877 10948
subst 10724 10727 10728 10823 10949
subst 10717 10370 624 10723 10950
* 625 1
+ 10952 10707
= 10953 10715
= 1 10703
+ 276 347
= 10956 624
imp 3334 1327
imp 3040 8293
imp 10959 89
imp 10960 89
imp 3342 10961
imp 10962 89
imp 10963 89
all 10964
imp 10965 89
imp 10966 89
all 10967
imp 10968 89
imp 10969 89
all 10970
imp 10971 89
imp 10972 89
all 10973
imp 10974 89
imp 3340 10975
imp 10976 89
imp 10958 10977
imp 10978 89
+ 624 425
= 10980 416
* 70 263
= 10982 112
imp 9694 10983
imp 1973 10984
imp 8646 10985
imp 10981 10986
imp 8679 10987
+ 416 625
= 10989 273
= 6492 127
imp 9822 10991
imp 2301 10992
imp 8772 10993
imp 10990 10994
imp 8746 10995
all 10996
+ 273 589
= 10998 508
imp 9958 7137
imp 415 11000
imp 1369 11001
imp 10999 11002
imp 8846 11003
all 11004
all 11005
imp 452 1371
imp 3366 11007
imp 3040 11008
imp 3342 11009
imp 8935 11010
all 11011
all 11012
all 11013
imp 5040 1327
imp 5072 1375
imp 11016 89
imp 11017 89
imp 3219 11018
imp 11019 89
imp 11020 89
imp 5048 11021
imp 11022 89
imp 11023 89
all 11024
imp 11025 89
imp 11026 89
all 11027
imp 11028 89
imp 11029 89
all 11030
imp 11031 89
imp 11032 89
all 11033
imp 11034 89
imp 5046 11035
imp 11036 89
imp 11015 11037
imp 11038 89
imp 3623 1624
imp 377 11040
imp 3599 11041
imp 11039 11042
all 11043
all 11044
all 11045
all 11046
imp 3468 1327
imp 3510 1378
imp 11049 89
imp 11050 89
imp 3474 11051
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
imp 11062 89
all 11063
imp 11064 89
imp 3473 11065
imp 11066 89
imp 11048 11067
imp 11068 89
= 1261 1341
imp 2800 1625
imp 11070 11071
imp 11069 11072
all 11073
all 11074
all 11075
all 11076
all 11077
spec 1634 624 2882
spec 11078 276 11079
spec 11047 127 11080
spec 11014 347 11081
spec 11006 17 11082
spec 10997 5 11083
spec 10988 9554 11084
mp 10979 11085 2882
= 10980 1
subst 10719 10370 10379 10506 10504
= 10980 3336
refl 10956
law 11090
subst 11089 347 10511 10560 11091
subst 11087 10515 10379 10530 11092
subst 11087 10379 10370 11088 11093
subst 11087 10370 624 2882 11094
mp 10957 11086 11095
mp 1973 11096 2882
mp 1997 11097 2882
mp 9585 11098 10690
refl 10696
law 11100
subst 10955 10696 17 11099 11101
* 425 1
+ 10713 11103
= 11104 10715
= 1 10706
= 10370 624
imp 7396 5713
imp 7427 7141
imp 11109 89
imp 11110 89
imp 3040 11111
imp 11112 89
imp 11113 89
imp 7403 11114
imp 11115 89
imp 11116 89
all 11117
imp 11118 89
imp 11119 89
all 11120
imp 11121 89
imp 11122 89
all 11123
imp 11124 89
imp 11125 89
all 11126
imp 11127 89
imp 7401 11128
imp 11129 89
imp 11108 11130
imp 11131 89
= 275 589
imp 11133 89
all 11134
imp 11135 89
imp 11136 1327
= 2995 273
imp 11138 89
all 11139
imp 11140 89
= 9708 288
imp 9733 1375
imp 11143 89
imp 11144 89
imp 377 11145
imp 11146 89
imp 11147 89
imp 11142 11148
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
imp 11159 89
all 11160
imp 11161 89
imp 11141 11162
imp 11163 89
imp 11137 11164
imp 11165 89
= 10372 416
* 9695 127
= 11168 112
imp 8896 11169
imp 9639 11170
imp 8646 11171
imp 11167 11172
imp 11166 11173
= 2754 274
imp 11175 89
all 11176
imp 11177 89
imp 11178 8648
= 275 508
imp 11180 89
all 11181
imp 11182 89
= 9835 1341
imp 9895 8655
imp 11185 89
imp 11186 89
imp 2800 11187
imp 11188 89
imp 11189 89
imp 11184 11190
imp 11191 89
imp 11192 89
all 11193
imp 11194 89
imp 11195 89
all 11196
imp 11197 89
imp 11198 89
all 11199
imp 11200 89
imp 11201 89
all 11202
imp 11203 89
imp 11183 11204
imp 11205 89
imp 11179 11206
imp 11207 89
+ 589 624
= 11209 273
= 1720 127
imp 8470 11211
imp 6664 11212
imp 8772 11213
imp 11210 11214
imp 11208 11215
all 11216
= 2604 1692
imp 11218 89
all 11219
imp 11220 89
imp 11221 8684
= 2754 1263
imp 11223 89
all 11224
imp 11225 89
= 9970 378
imp 10030 8722
imp 11228 89
imp 11229 89
imp 2650 11230
imp 11231 89
imp 11232 89
imp 11227 11233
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
imp 11226 11247
imp 11248 89
imp 11222 11249
imp 11250 89
+ 274 416
= 11252 508
imp 10597 6493
imp 7303 11254
imp 1369 11255
imp 11253 11256
imp 11251 11257
all 11258
all 11259
= 2379 1657
imp 11261 89
all 11262
imp 11263 89
imp 11264 8784
= 2604 288
imp 11266 89
all 11267
imp 11268 89
= 10080 349
imp 10140 8822
imp 11271 89
imp 11272 89
imp 2426 11273
imp 11274 89
imp 11275 89
imp 11270 11276
imp 11277 89
imp 11278 89
all 11279
imp 11280 89
imp 11281 89
all 11282
imp 11283 89
imp 11284 89
all 11285
imp 11286 89
imp 11287 89
all 11288
imp 11289 89
imp 11269 11290
imp 11291 89
imp 11265 11292
imp 11293 89
imp 452 7137
imp 7427 11295
imp 3040 11296
imp 7403 11297
imp 11294 11298
all 11299
all 11300
all 11301
= 3173 388
imp 11303 89
all 11304
imp 11305 89
imp 11306 1327
= 2379 1341
imp 11308 89
all 11309
imp 11310 89
= 10190 2772
imp 3219 10253
imp 11313 89
imp 11314 89
imp 11312 11315
imp 11316 89
imp 11317 89
all 11318
imp 11319 89
imp 11320 89
all 11321
imp 11322 89
imp 11323 89
all 11324
imp 11325 89
imp 11326 89
all 11327
imp 11328 89
imp 11311 11329
imp 11330 89
imp 11307 11331
imp 11332 89
imp 9733 1624
imp 377 11334
imp 11142 11335
imp 11333 11336
all 11337
all 11338
all 11339
all 11340
spec 11078 425 11079
spec 11341 112 11342
spec 11302 263 11343
spec 11260 17 11344
spec 11217 426 11345
spec 11174 1 11346
mp 11132 11347 2882
mp 11107 11348 2882
mp 1973 11349 2882
mp 9612 11350 10660
mp 8420 11351 2882
refl 10699
law 11353
subst 11106 10699 17 11352 11354
subst 11105 17 10699 11355 10946
subst 10954 17 10696 11102 11356
subst 10709 10712 9557 10951 11357
* 5 112
* 1 11359
* 112 263
* 5 11361
* 1 11362
* 263 276
* 112 11364
* 5 11365
* 1 11366
* 5 10758
* 1 11368
* 5 127
* 1 11370
* 127 263
* 5 11372
* 1 11373
* 127 11364
* 5 11375
* 1 11376
* 127 276
* 5 11378
* 1 11379
+ 11377 11380
+ 11374 11381
+ 11371 11382
+ 11369 11383
+ 11367 11384
+ 11363 11385
+ 11360 11386
= 1 10708
+ 11367 11369
+ 11363 11389
+ 11360 11390
+ 11383 11391
* 17 11364
* 5 11393
* 276 624
* 263 11395
* 17 11396
* 5 11397
* 263 624
* 17 11399
* 5 11400
+ 11398 11401
+ 11394 11402
+ 8541 11403
* 17 127
* 5 11405
* 17 11378
* 5 11407
* 127 11395
* 17 11409
* 5 11410
* 127 624
* 17 11412
* 5 11413
+ 11411 11414
+ 11408 11415
+ 11406 11416
+ 11404 11417
= 11418 1
+ 11369 11382
+ 11367 11420
+ 11363 11421
+ 11360 11422
+ 11371 11423
+ 11414 11403
+ 11411 11425
+ 11408 11426
+ 11406 11427
+ 8541 11428
= 11429 1
+ 11371 11422
+ 11360 11431
+ 8541 11427
+ 11406 11433
+ 11406 1
= 11434 11435
= 11433 1
+ 11371 11421
+ 11363 11438
+ 8541 11426
+ 11408 11440
+ 11408 1
= 11441 11442
= 11440 1
+ 11371 11420
+ 11367 11445
+ 8541 11425
+ 11411 11447
+ 11411 1
= 11448 11449
+ 11414 1
+ 8541 11451
+ 8541 1
+ 11414 11453
= 11452 11454
* 17 10758
+ 11456 8
+ 11456 1
+ 5 11458
= 11457 11459
all 11460
spec 34 11371 2882
spec 11461 11369 11462
spec 11455 11382 11463
refl 11446
law 11465
subst 11450 11445 11384 11464 11466
+ 8541 11449
+ 11411 11453
= 11468 11469
spec 11461 11367 11462
spec 11470 11420 11471
subst 11444 11446 11385 11467 11472
refl 11439
law 11474
subst 11443 11438 11385 11473 11475
+ 8541 11442
+ 11408 11453
= 11477 11478
spec 11461 11363 11462
spec 11479 11421 11480
subst 11437 11439 11386 11476 11481
refl 11432
law 11483
subst 11436 11431 11386 11482 11484
+ 8541 11435
+ 11406 11453
= 11486 11487
spec 11461 11360 11462
spec 11488 11422 11489
subst 11430 11432 11387 11485 11490
+ 11382 11391
+ 11371 11492
+ 11403 11417
+ 8541 11494
= 11495 11453
= 11494 1
+ 11369 11381
+ 11367 11498
+ 11363 11499
+ 11360 11500
+ 11374 11501
+ 11414 11402
+ 11411 11503
+ 11408 11504
+ 11406 11505
+ 11394 11506
= 11507 1
+ 11374 11500
+ 11360 11509
+ 11394 11505
+ 11406 11511
= 11512 11435
= 11511 1
+ 11374 11499
+ 11363 11515
+ 11394 11504
+ 11408 11517
= 11518 11442
= 11517 1
+ 11374 11498
+ 11367 11521
+ 11394 11503
+ 11411 11523
= 11524 11449
+ 11394 11451
+ 11394 1
+ 11414 11527
= 11526 11528
* 112 11395
* 17 11530
+ 11531 8
+ 11531 1
+ 5 11533
= 11532 11534
all 11535
spec 34 11374 2882
spec 11536 11369 11537
spec 11529 11381 11538
refl 11522
law 11540
subst 11525 11521 11420 11539 11541
+ 11394 11449
+ 11411 11527
= 11543 11544
spec 11536 11367 11537
spec 11545 11498 11546
subst 11520 11522 11421 11542 11547
refl 11516
law 11549
subst 11519 11515 11421 11548 11550
+ 11394 11442
+ 11408 11527
= 11552 11553
spec 11536 11363 11537
spec 11554 11499 11555
subst 11514 11516 11422 11551 11556
refl 11510
law 11558
subst 11513 11509 11422 11557 11559
+ 11394 11435
+ 11406 11527
= 11561 11562
spec 11536 11360 11537
spec 11563 11500 11564
subst 11508 11510 11423 11560 11565
+ 11381 11391
+ 11374 11567
+ 11402 11417
+ 11394 11569
= 11570 11527
= 11569 1
+ 11369 11380
+ 11367 11573
+ 11363 11574
+ 11360 11575
+ 11377 11576
+ 11414 11401
+ 11411 11578
+ 11408 11579
+ 11406 11580
+ 11398 11581
= 11582 1
+ 11377 11575
+ 11360 11584
+ 11398 11580
+ 11406 11586
= 11587 11435
= 11586 1
+ 11377 11574
+ 11363 11590
+ 11398 11579
+ 11408 11592
= 11593 11442
= 11592 1
+ 11377 11573
+ 11367 11596
+ 11398 11578
+ 11411 11598
= 11599 11449
+ 11398 11451
+ 11398 1
+ 11414 11602
= 11601 11603
* 624 416
* 276 11605
* 112 11606
* 17 11607
+ 11608 8
+ 11608 1
+ 5 11610
= 11609 11611
all 11612
spec 34 11377 2882
spec 11613 11369 11614
spec 11604 11380 11615
refl 11597
law 11617
subst 11600 11596 11498 11616 11618
+ 11398 11449
+ 11411 11602
= 11620 11621
spec 11613 11367 11614
spec 11622 11573 11623
subst 11595 11597 11499 11619 11624
refl 11591
law 11626
subst 11594 11590 11499 11625 11627
+ 11398 11442
+ 11408 11602
= 11629 11630
spec 11613 11363 11614
spec 11631 11574 11632
subst 11589 11591 11500 11628 11633
refl 11585
law 11635
subst 11588 11584 11500 11634 11636
+ 11398 11435
+ 11406 11602
= 11638 11639
spec 11613 11360 11614
spec 11640 11575 11641
subst 11583 11585 11501 11637 11642
+ 11380 11391
+ 11377 11644
+ 11401 11417
+ 11398 11646
= 11647 11602
= 11646 1
+ 11380 11390
+ 11360 11650
+ 11401 11416
+ 11406 11652
= 11653 11435
= 11652 1
+ 11380 11389
+ 11363 11656
+ 11401 11415
+ 11408 11658
= 11659 11442
= 11658 1
+ 11380 11369
+ 11367 11662
+ 11401 11414
+ 11411 11664
= 11665 11449
+ 11401 1
+ 1 11401
= 11667 11668
spec 15 11380 2882
spec 11669 11369 11670
refl 11663
law 11672
subst 11666 11662 11573 11671 11673
+ 11401 11449
+ 11411 11667
= 11675 11676
* 276 416
* 112 11678
* 17 11679
+ 11680 8
+ 11680 1
+ 5 11682
= 11681 11683
all 11684
spec 34 11380 2882
spec 11685 11367 11686
spec 11677 11369 11687
subst 11661 11663 11574 11674 11688
refl 11657
law 11690
subst 11660 11656 11574 11689 11691
+ 11401 11442
+ 11408 11667
= 11693 11694
spec 11685 11363 11686
spec 11695 11389 11696
subst 11655 11657 11575 11692 11697
refl 11651
law 11699
subst 11654 11650 11575 11698 11700
+ 11401 11435
+ 11406 11667
= 11702 11703
spec 11685 11360 11686
spec 11704 11390 11705
subst 11649 11651 11576 11701 11706
refl 11645
law 11708
subst 11648 11644 11576 11707 11709
+ 11402 1
+ 11398 11667
= 11711 11712
+ 11608 5
+ 11714 1
= 11715 11609
all 11716
spec 23 11377 2882
spec 11717 11380 11718
spec 11713 11391 11719
subst 11572 11645 11577 11710 11720
subst 11572 11577 11501 11643 11721
refl 11568
law 11723
subst 11571 11567 11501 11722 11724
+ 11403 1
+ 11394 11711
= 11726 11727
+ 11531 5
+ 11729 1
= 11730 11532
all 11731
spec 23 11374 2882
spec 11732 11381 11733
spec 11728 11391 11734
subst 11497 11568 11502 11725 11735
subst 11497 11502 11423 11566 11736
refl 11493
law 11738
subst 11496 11492 11423 11737 11739
+ 11404 1
+ 8541 11726
= 11741 11742
+ 11456 5
+ 11744 1
= 11745 11457
all 11746
spec 23 11371 2882
spec 11747 11382 11748
spec 11743 11391 11749
subst 11419 11493 11424 11740 11750
subst 11419 11424 11387 11491 11751
+ 11383 10700
+ 11404 10707
= 11754 11741
= 10707 1
+ 11360 11369
* 10511 11757
+ 11406 11414
* 10394 11759
= 11760 1
+ 11363 11367
+ 11757 11762
+ 11408 11411
+ 11759 11764
= 11765 1
+ 11369 11762
+ 11360 11767
+ 11414 11764
+ 11406 11769
= 11770 11435
= 11769 1
+ 11369 11367
+ 11363 11773
+ 11414 11411
+ 11408 11775
= 11776 11442
+ 1 11414
= 11451 11778
spec 15 11369 2882
spec 11779 11367 11780
refl 11774
law 11782
subst 11777 11773 11389 11781 11783
+ 11414 11442
+ 11408 11451
= 11785 11786
* 263 416
* 112 11788
* 17 11789
+ 11790 8
+ 11790 1
+ 5 11792
= 11791 11793
all 11794
spec 34 11369 2882
spec 11795 11363 11796
spec 11787 11367 11797
subst 11772 11774 11390 11784 11798
refl 11768
law 11800
subst 11771 11767 11390 11799 11801
+ 11759 1
+ 11406 11451
= 11803 11804
* 17 11361
+ 11806 5
+ 11807 1
+ 11806 8
= 11808 11809
all 11810
spec 23 11360 2882
spec 11811 11369 11812
spec 11805 11762 11813
subst 11766 11768 11391 11802 11814
* 51 11757
* 263 11757
+ 11816 11817
* 51 11759
* 276 11759
+ 11819 11820
= 11821 1
+ 11757 11817
+ 11759 11820
= 11824 11803
= 11820 1
* 263 11360
* 263 11369
+ 11827 11828
* 276 11406
* 276 11414
+ 11830 11831
= 11832 1
+ 11363 11828
+ 11408 11831
= 11835 11442
= 11831 1
* 263 11368
* 1 11838
* 276 11413
* 5 11840
= 11841 59
= 11840 1
* 263 10758
* 5 11844
* 276 11412
* 17 11846
= 11847 70
= 11846 1
* 11361 276
* 11378 1
* 127 8528
= 11851 11852
* 8575 1
* 263 59
= 11854 11855
all 11856
spec 86 112 2882
spec 11857 263 11858
spec 11853 276 11859
* 263 112
* 11861 276
* 276 127
* 11863 624
= 11864 9239
spec 8556 112 8557
refl 11862
law 11867
subst 11865 11861 11361 11866 11868
= 1 11864
* 11863 1
* 127 1
* 276 11872
= 11871 11873
spec 8593 112 8594
spec 11874 276 11875
subst 11870 11862 11844 11876 11868
subst 11849 11862 11850 11869 11877
subst 11849 11850 11365 11860 11878
refl 11845
law 11880
subst 11848 11844 11365 11879 11881
* 8562 10758
spec 8567 10758 8573
* 8575 10758
* 8577 11412
* 1 11412
= 11886 11887
refl 11885
law 11889
subst 11888 8575 8562 8581 11890
= 1 11886
spec 8588 10758 8595
subst 11892 11885 11838 11893 11890
subst 11843 11885 11883 11891 11894
subst 11843 11883 11845 11884 11895
subst 11843 11845 11366 11882 11896
refl 11839
law 11898
subst 11842 11838 11366 11897 11899
* 1 263
* 11901 11368
* 9259 1
* 5 8528
= 11903 11904
spec 86 1 2882
spec 85 263 11906
spec 11905 11368 11907
* 263 1
* 11909 11368
* 9267 11413
* 1 11413
= 11911 11912
spec 8556 1 8557
refl 11910
law 11915
subst 11913 11909 11901 11914 11916
= 1 11911
* 9267 1
* 276 59
= 11919 11920
spec 8593 1 8594
spec 11921 11368 11922
subst 11918 11910 11828 11923 11916
subst 11837 11910 11902 11917 11924
subst 11837 11902 11839 11908 11925
subst 11837 11839 11367 11900 11926
refl 11834
law 11928
subst 11836 11828 11367 11927 11929
+ 1 11831
= 11832 11931
= 11830 1
* 263 11359
* 1 11934
* 276 11405
* 5 11936
= 11937 59
= 11936 1
* 5 11861
* 17 11863
= 11941 70
refl 11940
law 11943
subst 11942 11861 11361 11866 11944
* 8562 112
spec 8567 112 8573
* 8575 112
* 8577 127
* 1 127
= 11949 11950
refl 11948
law 11952
subst 11951 8575 8562 8581 11953
= 1 11949
spec 8588 112 8595
subst 11955 11948 11934 11956 11953
subst 11939 11948 11946 11954 11957
subst 11939 11946 11940 11947 11958
subst 11939 11940 11362 11945 11959
refl 11935
law 11961
subst 11938 11934 11362 11960 11962
* 11901 11359
spec 11905 11359 11907
* 11909 11359
* 9267 11405
* 1 11405
= 11967 11968
refl 11966
law 11970
subst 11969 11909 11901 11914 11971
= 1 11967
spec 11921 11359 11922
subst 11973 11966 11827 11974 11971
subst 11933 11966 11964 11972 11975
subst 11933 11964 11935 11965 11976
subst 11933 11935 11363 11963 11977
refl 11829
law 11979
subst 11932 11827 11363 11978 11980
subst 11833 11834 11762 11930 11981
* 276 11435
+ 11830 8528
= 11983 11984
* 624 8
+ 8589 8527
= 11986 11987
all 11988
spec 74 263 2882
spec 11989 11360 11990
spec 11985 11369 11991
subst 11826 11829 11762 11982 11992
refl 11823
law 11994
subst 11825 11817 11762 11993 11995
+ 1 11820
= 11821 11997
= 11819 1
* 51 11360
* 51 11369
+ 12000 12001
* 51 11406
* 51 11414
+ 12003 12004
= 12005 1
+ 11360 12001
+ 11406 12004
= 12008 11435
spec 56 11369 2882
refl 12007
law 12011
subst 12009 12001 11369 12010 12012
+ 1 12004
= 12005 12014
spec 56 11360 2882
refl 12002
law 12017
subst 12015 12000 11360 12016 12018
subst 12006 12007 11757 12013 12019
* 51 11435
+ 12003 55
= 12021 12022
* 51 8
+ 237 55
= 12024 12025
all 12026
spec 74 51 2882
spec 12027 11360 12028
spec 12023 11369 12029
subst 11999 12002 11757 12020 12030
refl 11818
law 12032
subst 11998 11816 11757 12031 12033
subst 11822 11823 11763 11996 12034
spec 10902 11757 10903
subst 11761 11818 11763 12035 12036
subst 11761 11763 11391 11815 12037
* 10511 10699
* 10394 10706
= 12040 10900
= 10706 1
* 1 9259
+ 64 12043
* 12044 112
* 5 9261
+ 8545 12046
* 12047 127
= 12048 1
* 64 112
* 12043 112
+ 12050 12051
* 8545 127
* 12046 127
+ 12053 12054
= 12055 1
+ 11360 12051
+ 11406 12054
= 12058 11435
= 12054 1
* 9259 112
* 1 12061
* 9261 127
* 5 12063
= 12064 59
= 12063 1
* 5 8552
* 624 127
* 17 12068
= 12069 70
spec 9253 112 9254
refl 12067
law 12072
subst 12070 8552 10758 12071 12073
spec 9264 112 9265
subst 12066 12067 11368 12074 12075
refl 12062
law 12077
subst 12065 12061 11368 12076 12078
* 12046 1
* 5 9262
= 12080 12081
spec 85 9259 11906
spec 12082 112 12083
subst 12060 12062 11369 12079 12084
refl 12057
law 12086
subst 12059 12051 11369 12085 12087
+ 1 12054
= 12055 12089
* 8545 1
* 5 70
= 12091 12092
spec 85 5 11906
spec 12093 112 12094
refl 12052
law 12096
subst 12090 12050 11360 12095 12097
subst 12056 12057 11757 12088 12098
* 12047 1
+ 12091 12080
= 12100 12101
+ 8547 5
* 12103 1
+ 8611 59
= 12104 12105
all 12106
spec 80 64 2882
spec 12107 12043 12108
spec 12102 112 12109
subst 12049 12052 11757 12099 12110
= 10706 11950
= 10705 1
+ 5 9259
* 12114 1
+ 17 9261
* 12116 5
= 12117 1
+ 59 11903
* 9261 5
+ 69 12120
= 12121 1
+ 64 11903
+ 8545 12120
+ 8545 1
= 12124 12125
= 12120 1
* 5 8555
* 5 624
* 17 12129
= 12130 1
* 64 276
spec 12093 276 12094
* 69 624
= 12134 9239
* 1 17
= 70 12136
spec 66 5 2882
spec 12137 1 12138
refl 6492
law 12140
subst 12135 59 64 12139 12141
= 1 12134
spec 8571 1 8572
spec 84 276 12144
subst 12143 6492 12128 12145 12141
subst 12131 6492 12132 12142 12146
subst 12131 12132 12043 12133 12147
* 17 8589
= 12149 70
spec 9253 1 9254
refl 11904
law 12152
subst 12150 8528 8555 12151 12153
spec 9264 1 9265
subst 12127 11904 12128 12154 12155
subst 12127 12128 12043 12148 12156
refl 12123
law 12158
subst 12126 11903 12043 12157 12159
+ 1 12120
= 12121 12161
refl 12119
law 12163
subst 12162 59 64 12139 12164
subst 12122 12123 12044 12160 12165
* 12116 1
+ 70 9262
= 12167 12168
* 135 1
+ 721 59
= 12170 12171
all 12172
spec 80 5 2882
spec 12173 9259 12174
spec 12169 1 12175
subst 12118 12119 12044 12166 12176
= 10705 64
= 9557 1
* 10394 5
* 10465 17
= 12181 1
+ 237 9267
+ 4446 9269
= 12184 1
+ 5 9267
+ 17 9269
= 12187 25
refl 12186
law 12189
subst 12188 9267 9259 9272 12190
+ 1 9269
= 12184 12192
spec 56 5 2882
refl 12183
law 12195
subst 12193 237 5 12194 12196
subst 12185 12186 12114 12191 12197
spec 10936 5 10937
subst 12182 12183 12114 12198 12199
= 9557 12136
refl 426
law 12202
subst 12201 425 10394 10502 12203
subst 12179 12180 12114 12200 12204
refl 10698
law 12206
subst 12178 426 12114 12205 12207
subst 12113 12115 12044 12177 12208
subst 12112 10698 12044 12209 11354
subst 12042 12045 11757 12111 12210
refl 12039
law 12212
subst 12041 10699 11757 12211 12213
* 1 10706
= 10707 12215
refl 10700
law 12217
subst 12216 347 10511 10560 12218
subst 11756 12039 11758 12214 12219
subst 11756 11758 11391 12038 12220
refl 11753
law 12222
subst 11755 10700 11391 12221 12223
+ 1 10707
= 10708 12225
= 10704 1
+ 11371 11374
* 10394 12228
+ 8541 11394
* 10465 12230
= 12231 1
+ 12228 11381
+ 12230 1
+ 8541 11527
= 12234 12235
spec 11747 11374 11748
spec 12236 11381 12237
* 51 12228
* 276 12228
+ 12239 12240
* 51 12230
* 624 12230
+ 12242 12243
= 12244 1
+ 12228 12240
+ 12230 12243
= 12247 12234
= 12243 1
+ 11380 11377
spec 11669 11377 11670
* 276 11371
* 276 11374
+ 12252 12253
* 624 8541
* 624 11394
+ 12255 12256
= 12257 1
+ 11380 12253
+ 11401 12256
= 12260 11667
= 12256 1
* 276 11373
* 1 12263
* 624 11393
* 5 12265
= 12266 59
= 12265 1
* 276 11372
* 5 12269
* 624 11364
* 17 12271
= 12272 70
= 12271 1
* 276 263
* 127 12275
* 624 276
* 263 12277
= 12278 11909
spec 9253 263 9254
refl 12276
law 12281
subst 12279 12275 11364 12280 12282
* 11378 263
* 11399 1
* 263 8527
= 12285 12286
all 11921
spec 86 127 2882
spec 12288 276 12289
spec 12287 263 12290
* 11863 263
* 624 263
* 12293 276
= 12294 8555
spec 9253 127 9254
refl 12292
law 12297
subst 12295 11863 11378 12296 12298
= 1 12294
* 12293 1
* 624 11909
= 12301 12302
spec 9284 127 9285
spec 12303 263 12304
subst 12300 12292 12269 12305 12298
subst 12274 12292 12284 12299 12306
subst 12274 12284 12276 12291 12307
subst 12274 12276 11375 12283 12308
refl 12270
law 12310
subst 12273 12269 11375 12309 12311
* 9259 11372
spec 9264 11372 9265
* 9267 11372
* 9269 11364
* 1 11364
= 12316 12317
refl 12315
law 12319
subst 12318 9267 9259 9272 12320
= 1 12316
spec 9279 11372 9286
subst 12322 12315 12263 12323 12320
subst 12268 12315 12313 12321 12324
subst 12268 12313 12270 12314 12325
subst 12268 12270 11376 12312 12326
refl 12264
law 12328
subst 12267 12263 11376 12327 12329
* 8555 11373
* 12129 1
* 5 8527
= 12332 12333
spec 85 276 11906
spec 12334 11373 12335
* 8528 11373
* 8589 11393
* 1 11393
= 12338 12339
refl 12337
law 12341
subst 12340 8528 8555 12151 12342
= 1 12338
spec 9284 1 9285
spec 8592 11373 12345
subst 12344 12337 12253 12346 12342
subst 12262 12337 12331 12343 12347
subst 12262 12331 12264 12336 12348
subst 12262 12264 11377 12330 12349
refl 12259
law 12351
subst 12261 12253 11377 12350 12352
+ 1 12256
= 12257 12354
= 12255 1
* 276 11370
* 1 12357
* 624 8540
* 5 12359
= 12360 59
= 12359 1
* 5 11863
* 17 12293
= 12364 70
refl 12363
law 12366
subst 12365 11863 11378 12296 12367
* 9259 127
spec 9264 127 9265
* 9267 127
* 9269 263
= 12372 11901
refl 12371
law 12374
subst 12373 9267 9259 9272 12375
= 1 12372
spec 9279 127 9286
subst 12377 12371 12357 12378 12375
subst 12362 12371 12369 12376 12379
subst 12362 12369 12363 12370 12380
subst 12362 12363 11379 12368 12381
refl 12358
law 12383
subst 12361 12357 11379 12382 12384
* 8555 11370
spec 12334 11370 12335
* 8528 11370
* 8589 8540
* 1 8540
= 12389 12390
refl 12388
law 12392
subst 12391 8528 8555 12151 12393
= 1 12389
spec 8592 11370 12345
subst 12395 12388 12252 12396 12393
subst 12356 12388 12386 12394 12397
subst 12356 12386 12358 12387 12398
subst 12356 12358 11380 12385 12399
refl 12254
law 12401
subst 12355 12252 11380 12400 12402
subst 12258 12259 12250 12353 12403
* 624 11453
+ 12255 8527
= 12405 12406
* 416 8
* 416 1
+ 9280 12409
= 12408 12410
all 12411
spec 74 276 2882
spec 12412 11371 12413
spec 12407 11374 12414
subst 12249 12254 12250 12404 12415
subst 12249 12250 11381 12251 12416
refl 12246
law 12418
subst 12248 12240 11381 12417 12419
+ 1 12243
= 12244 12421
= 12242 1
* 51 11371
* 51 11374
+ 12424 12425
* 51 8541
* 51 11394
+ 12427 12428
= 12429 1
+ 11371 12425
+ 8541 12428
= 12432 11453
spec 56 11374 2882
refl 12431
law 12435
subst 12433 12425 11374 12434 12436
+ 1 12428
= 12429 12438
spec 56 11371 2882
refl 12426
law 12441
subst 12439 12424 11371 12440 12442
subst 12430 12431 12228 12437 12443
* 51 11453
+ 12427 55
= 12445 12446
spec 12027 11371 12028
spec 12447 11374 12448
subst 12423 12426 12228 12444 12449
refl 12241
law 12451
subst 12422 12239 12228 12450 12452
subst 12245 12246 12233 12420 12453
spec 10936 12228 10937
subst 12232 12241 12233 12454 12455
subst 12232 12233 11383 12238 12456
* 10394 10696
* 10465 10703
= 12459 10934
= 10703 1
* 1 8562
+ 64 12462
* 12463 127
+ 8545 9235
* 12465 263
= 12466 1
* 64 127
* 12462 127
+ 12468 12469
* 9235 263
+ 8610 12471
= 12472 1
+ 11371 12469
+ 8541 12471
= 12475 11453
= 12471 1
* 8562 127
* 1 12478
* 8564 263
* 5 12480
= 12481 59
= 12480 1
* 263 127
* 5 12484
* 17 12275
= 12486 70
spec 8556 127 8557
refl 12485
law 12489
subst 12487 12484 11372 12488 12490
spec 8567 127 8573
subst 12483 12485 11373 12491 12492
refl 12479
law 12494
subst 12482 12478 11373 12493 12495
* 9235 1
* 5 8565
= 12497 12498
spec 85 8562 11906
spec 12499 127 12500
subst 12477 12479 11374 12496 12501
refl 12474
law 12503
subst 12476 12469 11374 12502 12504
+ 1 12471
= 12472 12506
spec 12093 127 12094
refl 12470
law 12509
subst 12507 12468 11371 12508 12510
subst 12473 12474 12228 12505 12511
* 12465 1
+ 12091 12497
= 12513 12514
spec 12107 12462 12108
spec 12515 127 12516
subst 12467 12470 12228 12512 12517
= 10703 11901
= 10702 1
+ 1 11901
* 5 12521
* 17 12114
= 12523 1
* 5 11901
+ 59 12525
* 17 9259
+ 69 12527
= 12528 1
+ 64 12525
+ 8545 12527
= 12531 12125
= 12527 1
* 64 263
spec 12093 263 12094
= 8532 8555
refl 1720
law 12537
subst 12536 59 64 12139 12538
= 1 8532
spec 84 263 12144
subst 12540 1720 12525 12541 12538
subst 12533 1720 12534 12539 12542
subst 12533 12534 12462 12535 12543
refl 12530
law 12545
subst 12532 12525 12462 12544 12546
+ 1 12527
= 12528 12548
refl 12526
law 12550
subst 12549 59 64 12139 12551
subst 12529 12530 12463 12547 12552
* 112 8
+ 148 721
= 12554 12555
all 12556
spec 74 5 2882
spec 12557 1 12558
spec 72 11901 12559
subst 12524 12526 12463 12553 12560
= 10702 70
= 426 1
* 10511 1
= 12180 1
+ 55 11909
= 12183 1
+ 1 11909
= 12186 8
refl 12568
law 12570
subst 12569 11909 11901 11914 12571
+ 1 9267
= 12183 12573
spec 56 1 2882
refl 12566
law 12576
subst 12574 55 1 12575 12577
subst 12567 12568 12521 12572 12578
spec 10902 1 10903
subst 12565 12566 12521 12579 12580
= 426 64
refl 9554
law 12583
subst 12582 347 10511 10560 12584
subst 12563 12564 12521 12581 12585
refl 10695
law 12587
subst 12562 9554 12521 12586 12588
subst 12520 12522 12463 12561 12589
subst 12519 10695 12463 12590 11101
subst 12461 12464 12228 12518 12591
refl 12458
law 12593
subst 12460 10696 12228 12592 12594
* 1 10703
= 10704 12596
refl 10697
law 12598
subst 12597 425 10394 10502 12599
subst 12227 12458 12229 12595 12600
subst 12227 12229 11383 12457 12601
refl 10701
law 12603
subst 12226 10697 11383 12602 12604
subst 10709 11753 11392 12224 12605
subst 10709 11392 11387 11752 12606
subst 11388 10701 11387 12607 12604
* 5 11364
* 1 12609
+ 12610 12043
+ 12462 12611
+ 64 12612
+ 112 127
* 12613 12614
* 17 11395
* 5 12616
+ 12617 12046
+ 9235 12618
+ 8545 12619
+ 127 263
* 12620 12621
= 12622 1
+ 11360 11371
+ 12624 11422
+ 11406 8541
+ 12626 11427
= 12627 1
+ 12626 1
= 12629 11487
spec 11811 11371 11812
spec 12630 11422 12631
subst 12628 11432 11387 11485 12632
* 64 12614
* 12612 12614
+ 12634 12635
* 8545 12621
* 12619 12621
+ 12637 12638
= 12639 1
+ 12624 12635
+ 12626 12638
= 12642 12629
= 12638 1
+ 11363 11374
+ 12645 11499
+ 11408 11394
+ 12647 11504
= 12648 1
+ 12647 1
= 12650 11553
* 112 11399
* 17 12652
+ 12653 5
+ 12654 1
+ 12653 8
= 12655 12656
all 12657
spec 23 11363 2882
spec 12658 11374 12659
spec 12651 11499 12660
subst 12649 11516 11422 11551 12661
* 12462 12614
* 12611 12614
+ 12663 12664
* 9235 12621
* 12618 12621
+ 12666 12667
= 12668 1
+ 12645 12664
+ 12647 12667
= 12671 12650
= 12667 1
+ 11367 11377
+ 12674 11573
+ 11411 11398
+ 12676 11578
= 12677 1
+ 12676 1
= 12679 11621
* 263 11605
* 112 12681
* 17 12682
+ 12683 5
+ 12684 1
+ 12683 8
= 12685 12686
all 12687
spec 23 11367 2882
spec 12688 11377 12689
spec 12680 11573 12690
subst 12678 11597 11499 11619 12691
* 12610 12614
* 12043 12614
+ 12693 12694
* 12617 12621
* 12046 12621
+ 12696 12697
= 12698 1
+ 12674 12694
+ 12676 12697
= 12701 12679
= 12697 1
* 12043 127
+ 12051 12704
* 12046 263
+ 12054 12706
= 12707 1
+ 11369 12704
+ 11414 12706
= 12710 11451
= 12706 1
* 1 12369
* 9261 263
* 5 12714
= 12715 59
= 12714 1
subst 12717 12363 11379 12368 12370
refl 12713
law 12719
subst 12716 12369 11379 12718 12720
spec 12082 127 12083
subst 12712 12713 11380 12721 12722
refl 12709
law 12724
subst 12711 12704 11380 12723 12725
+ 1 12706
= 12707 12727
refl 12705
law 12729
subst 12728 12051 11369 12085 12730
subst 12708 12709 11573 12726 12731
* 12046 128
+ 12054 12080
= 12733 12734
* 112 416
* 17 12736
* 12737 8
* 12737 5
* 12737 1
+ 12739 12740
= 12738 12741
all 12742
spec 74 12043 2882
spec 12743 112 12744
spec 12735 127 12745
subst 12703 12705 11573 12732 12746
refl 12700
law 12748
subst 12702 12694 11573 12747 12749
+ 1 12697
= 12698 12751
= 12696 1
* 12610 112
* 12610 127
+ 12754 12755
* 12617 127
* 12617 263
+ 12757 12758
= 12759 1
+ 11367 12755
+ 11411 12758
= 12762 11449
= 12758 1
* 12609 127
* 1 12765
* 12616 263
* 5 12767
= 12768 59
= 12767 1
* 11364 127
* 5 12771
* 11395 263
* 17 12773
= 12774 70
= 12773 1
* 263 11378
* 276 11399
= 12778 1
* 11372 276
* 11364 1
* 263 8528
= 12781 12782
spec 12288 263 12289
spec 12783 276 12784
* 12484 276
* 12275 624
= 12787 9239
refl 12786
law 12789
subst 12788 12484 11372 12488 12790
= 1 12787
* 12275 1
* 276 11909
= 12793 12794
spec 8593 127 8594
spec 12795 276 12796
subst 12792 12786 12777 12797 12790
subst 12779 12786 12780 12791 12798
subst 12779 12780 11375 12785 12799
* 263 11863
* 276 12293
= 12802 8528
refl 12801
law 12804
subst 12803 11863 11378 12296 12805
* 11395 1
* 276 8527
= 12807 12808
spec 8593 276 8594
spec 12809 127 12810
subst 12776 12801 12777 12806 12811
subst 12776 12777 11375 12800 12812
refl 12772
law 12814
subst 12775 12771 11375 12813 12815
* 12616 1
* 17 12807
= 12817 12818
spec 8571 11364 8572
spec 12819 127 12820
subst 12770 12772 11376 12816 12821
refl 12766
law 12823
subst 12769 12765 11376 12822 12824
* 12617 1
* 5 12817
= 12826 12827
spec 85 12609 11906
spec 12828 127 12829
subst 12764 12766 11377 12825 12830
refl 12761
law 12832
subst 12763 12755 11377 12831 12833
+ 1 12758
= 12759 12835
= 12757 1
* 12609 112
* 1 12838
* 12616 127
* 5 12840
= 12841 59
= 12840 1
* 11364 112
* 5 12844
* 11395 127
* 17 12846
= 12847 70
= 12846 1
* 263 8552
* 276 12068
= 12851 8528
refl 12850
law 12853
subst 12852 8552 10758 12071 12854
spec 12809 112 12810
subst 12849 12850 11844 12855 12856
subst 12849 11844 11365 11879 12857
refl 12845
law 12859
subst 12848 12844 11365 12858 12860
spec 12819 112 12820
subst 12843 12845 11366 12861 12862
refl 12839
law 12864
subst 12842 12838 11366 12863 12865
spec 12828 112 12829
subst 12837 12839 11367 12866 12867
refl 12756
law 12869
subst 12836 12754 11367 12868 12870
subst 12760 12761 12674 12834 12871
* 12617 128
+ 12757 12826
= 12873 12874
* 112 11605
* 17 12876
* 12877 8
* 12877 5
* 12877 1
+ 12879 12880
= 12878 12881
all 12882
spec 74 12610 2882
spec 12883 112 12884
spec 12875 127 12885
subst 12753 12756 12674 12872 12886
refl 12695
law 12888
subst 12752 12693 12674 12887 12889
subst 12699 12700 12675 12750 12890
* 12618 1
+ 12826 12080
= 12892 12893
+ 12877 5
* 12895 1
+ 12880 59
= 12896 12897
all 12898
spec 80 12610 2882
spec 12899 12043 12900
spec 12894 12614 12901
subst 12673 12695 12675 12891 12902
subst 12673 12675 11499 12692 12903
refl 12670
law 12905
subst 12672 12664 11499 12904 12906
+ 1 12667
= 12668 12908
= 12666 1
* 12462 112
+ 12911 12469
* 9235 127
+ 12913 12471
= 12914 1
+ 11363 12469
+ 11408 12471
= 12917 11442
refl 12916
law 12919
subst 12918 12469 11374 12502 12920
= 12914 12506
= 12913 1
* 1 11946
* 8564 127
* 5 12925
= 12926 59
= 12925 1
subst 12928 11940 11362 11945 11947
refl 12924
law 12930
subst 12927 11946 11362 12929 12931
spec 12499 112 12500
subst 12923 12924 11363 12932 12933
refl 12912
law 12935
subst 12922 12911 11363 12934 12936
subst 12915 12916 12645 12921 12937
* 9235 128
+ 12913 12497
= 12939 12940
* 17 10827
* 12942 8
* 12942 5
* 12942 1
+ 12944 12945
= 12943 12946
all 12947
spec 74 12462 2882
spec 12948 112 12949
spec 12941 127 12950
subst 12910 12912 12645 12938 12951
refl 12665
law 12953
subst 12909 12663 12645 12952 12954
subst 12669 12670 12646 12907 12955
* 12619 1
+ 12497 12892
= 12957 12958
+ 12942 5
* 12960 1
+ 12945 59
= 12961 12962
all 12963
spec 80 12462 2882
spec 12964 12611 12965
spec 12959 12614 12966
subst 12644 12665 12646 12956 12967
subst 12644 12646 11422 12662 12968
refl 12641
law 12970
subst 12643 12635 11422 12969 12971
+ 1 12638
= 12639 12973
= 12637 1
+ 12050 12468
+ 12053 8610
= 12977 1
+ 11360 12468
+ 11406 8610
= 12980 11435
refl 12979
law 12982
subst 12981 12468 11371 12508 12983
+ 1 8610
= 12977 12985
refl 12976
law 12987
subst 12986 12050 11360 12095 12988
subst 12978 12979 12624 12984 12989
* 8545 128
+ 12053 12091
= 12991 12992
* 8547 8
* 8547 5
+ 12995 8611
= 12994 12996
all 12997
spec 74 64 2882
spec 12998 112 12999
spec 12993 127 13000
subst 12975 12976 12624 12990 13001
refl 12636
law 13003
subst 12974 12634 12624 13002 13004
subst 12640 12641 12625 12972 13005
* 12620 1
+ 12091 12957
= 13007 13008
spec 12107 12612 12108
spec 13009 12614 13010
subst 12623 12636 12625 13006 13011
subst 12623 12625 11387 12633 13012
* 12613 580
* 12620 1863
= 13015 13007
+ 1 263
= 2247 13017
spec 15 127 2882
spec 13018 112 13019
refl 13014
law 13021
subst 13016 580 12614 13020 13022
* 1 1863
= 10693 13024
= 10692 1
* 12114 12521
* 12116 12114
= 13028 1
+ 12463 12611
+ 12465 1
+ 9235 1
+ 8545 13032
= 13031 13033
+ 12103 1
+ 8547 8
= 13035 13036
all 13037
spec 23 64 2882
spec 13038 12462 13039
spec 13034 12611 13040
* 9259 12521
+ 12522 13042
* 9261 12114
+ 12523 13044
= 13045 1
+ 12463 13042
+ 12465 13044
= 13048 13031
= 13044 1
+ 12043 12610
+ 12046 1
+ 1 12046
= 13052 13053
spec 15 12043 2882
spec 13054 12610 13055
* 9259 11901
+ 11903 13057
* 9261 9259
+ 12120 13059
= 13060 1
+ 12043 13057
+ 12046 13059
= 13063 13052
= 13059 1
* 5 12317
* 5 11395
* 17 13067
= 13068 1
* 64 11364
spec 12093 11364 12094
* 59 11364
* 69 11395
* 1 11395
= 13073 13074
refl 13072
law 13076
subst 13075 59 64 12139 13077
= 1 13073
spec 84 11364 12144
subst 13079 13072 13066 13080 13077
subst 13069 13072 13070 13078 13081
subst 13069 13070 12610 13071 13082
* 276 11901
* 5 13084
* 624 9259
* 17 13086
= 13087 70
= 13086 1
* 1 12275
* 5 12277
= 13091 59
refl 13090
law 13093
subst 13092 12275 11364 12280 13094
* 8555 263
spec 12334 263 12335
* 8528 263
* 8589 276
= 13099 8555
refl 13098
law 13101
subst 13100 8528 8555 12151 13102
= 1 13099
spec 8592 263 12345
subst 13104 13098 13084 13105 13102
subst 13089 13098 13096 13103 13106
subst 13089 13096 13090 13097 13107
subst 13089 13090 12317 13095 13108
refl 13085
law 13110
subst 13088 13084 12317 13109 13111
spec 9264 11901 9265
subst 13065 13085 13066 13112 13113
subst 13065 13066 12610 13083 13114
refl 13062
law 13116
subst 13064 13057 12610 13115 13117
+ 1 13059
= 13060 13119
refl 13058
law 13121
subst 13120 11903 12043 12157 13122
subst 13061 13062 13051 13118 13123
* 9261 8
+ 12120 9262
= 13125 13126
* 12736 8
* 12736 5
* 12736 1
+ 13129 13130
= 13128 13131
all 13132
spec 74 9259 2882
spec 13133 1 13134
spec 13127 11901 13135
subst 13050 13058 13051 13124 13136
subst 13050 13051 12611 13056 13137
refl 13047
law 13139
subst 13049 13042 12611 13138 13140
+ 1 13044
= 13045 13142
refl 13043
law 13144
subst 13143 12522 12463 12561 13145
subst 13046 13047 13030 13141 13146
spec 12169 12521 12175
subst 13029 13043 13030 13147 13148
subst 13029 13030 12613 13041 13149
* 12114 9554
* 12116 426
= 13152 12167
refl 13151
law 13154
subst 13153 9554 12521 12586 13155
* 1 426
= 10692 13157
refl 9555
law 13159
subst 13158 426 12114 12205 13160
subst 13026 13151 13027 13156 13161
subst 13026 13027 12613 13150 13162
refl 9556
law 13164
subst 13025 9555 12613 13163 13165
subst 10694 13014 12615 13023 13166
subst 10694 12615 11387 13013 13167
subst 10694 11387 10701 12608 13168
subst 10694 10701 9557 11358 13169
mp 9558 10691 13170
mp 9553 2882 13171
intro 13172
gen 13173
mp 8422 8423 13174
intro 13175
dne 13176
mp 9522 2882 13177
intro 13178
gen 13179
mp 8422 8423 13180
intro 13181
dne 13182
mp 9490 2882 13183
intro 13184
gen 13185
mp 8422 8423 13186
intro 13187
dne 13188
intro 13189
intro 13190
intro 13191
gen 13192
gen 13193
gen 13194
gen 13195
gen 13196
mp 1901 9465 13197
intro 13198
mp 1396 2882 2882
intro 13200
intro 13201
mp 1398 2882 13202
intro 13203
dne 13204
spec 1330 112 2882
mp 1262 13206 2882
intro 13207
mp 1332 13205 13208
= 8537 112
= 8538 127
* 127 112
* 13212 624
= 13213 263
* 12484 416
= 13215 276
* 12275 273
= 13217 1
= 275 1344
imp 13219 89
all 13220
imp 13221 89
+ 1349 273
= 17 13223
imp 13224 89
all 13225
imp 13226 89
imp 13227 89
imp 13222 13228
imp 13229 89
imp 13230 89
imp 1340 13231
imp 13232 89
imp 13233 89
imp 303 13234
imp 13235 89
imp 13236 89
all 13237
imp 13238 89
imp 13239 89
all 13240
imp 13241 89
= 2754 3015
imp 13243 89
all 13244
imp 13245 89
+ 3020 508
= 17 13247
imp 13248 89
all 13249
imp 13250 89
imp 13251 89
imp 13246 13252
imp 13253 89
imp 13254 89
imp 3012 13255
imp 13256 89
imp 13257 89
imp 303 13258
imp 13259 89
imp 13260 89
all 13261
imp 13262 89
imp 13263 89
all 13264
imp 13265 89
= 424 3015
imp 13267 89
all 13268
imp 13269 89
+ 3020 112
= 17 13271
imp 13272 89
all 13273
imp 13274 89
imp 13275 89
imp 13270 13276
imp 13277 89
imp 13278 89
imp 3012 13279
imp 13280 89
imp 13281 89
imp 303 13282
imp 13283 89
imp 13284 89
all 13285
imp 13286 89
imp 13287 89
all 13288
imp 13289 89
= 624 1
imp 13290 13291
imp 13266 13292
= 424 352
imp 13294 89
all 13295
imp 13296 89
+ 357 112
= 17 13298
imp 13299 89
all 13300
imp 13301 89
imp 13302 89
imp 13297 13303
imp 13304 89
imp 13305 89
imp 346 13306
imp 13307 89
imp 13308 89
imp 303 13309
imp 13310 89
imp 13311 89
all 13312
imp 13313 89
imp 13314 89
all 13315
imp 13316 89
imp 13317 104
imp 8716 13318
all 13319
spec 1622 508 2882
spec 13320 276 13321
spec 13293 17 13322
mp 13242 13323 2882
mp 1369 13324 2882
refl 276
law 13326
subst 4470 276 17 13325 13327
* 11901 273
= 13329 112
= 1 276
= 2995 390
imp 13332 89
all 13333
imp 13334 89
+ 395 416
= 17 13336
imp 13337 89
all 13338
imp 13339 89
imp 13340 89
imp 13335 13341
imp 13342 89
imp 13343 89
imp 385 13344
imp 13345 89
imp 13346 89
imp 303 13347
imp 13348 89
imp 13349 89
all 13350
imp 13351 89
imp 13352 89
all 13353
imp 13354 89
= 424 1344
imp 13356 89
all 13357
imp 13358 89
+ 1349 112
= 17 13360
imp 13361 89
all 13362
imp 13363 89
imp 13364 89
imp 13359 13365
imp 13366 89
imp 13367 89
imp 1340 13368
imp 13369 89
imp 13370 89
imp 303 13371
imp 13372 89
imp 13373 89
all 13374
imp 13375 89
imp 13376 89
all 13377
imp 13378 89
= 276 1
imp 13379 13380
imp 13242 13381
imp 13290 104
imp 3623 13383
all 13384
spec 1622 273 2882
spec 13385 263 13386
spec 13382 5 13387
mp 13355 13388 2882
mp 415 13389 2882
refl 263
law 13391
subst 13331 263 5 13390 13392
* 70 273
= 13394 112
= 1 263
= 1322 1694
imp 13397 89
all 13398
imp 13399 89
+ 1699 624
= 17 13401
imp 13402 89
all 13403
imp 13404 89
imp 13405 89
imp 13400 13406
imp 13407 89
imp 13408 89
imp 1691 13409
imp 13410 89
imp 13411 89
imp 303 13412
imp 13413 89
imp 13414 89
all 13415
imp 13416 89
imp 13417 89
all 13418
imp 13419 89
= 2995 1659
imp 13421 89
all 13422
imp 13423 89
+ 1664 416
= 17 13425
imp 13426 89
all 13427
imp 13428 89
imp 13429 89
imp 13424 13430
imp 13431 89
imp 13432 89
imp 1656 13433
imp 13434 89
imp 13435 89
imp 303 13436
imp 13437 89
imp 13438 89
all 13439
imp 13440 89
imp 13441 89
all 13442
imp 13443 89
= 263 1
imp 10597 13445
imp 13444 13446
= 424 390
imp 13448 89
all 13449
imp 13450 89
+ 395 112
= 17 13452
imp 13453 89
all 13454
imp 13455 89
imp 13456 89
imp 13451 13457
imp 13458 89
imp 13459 89
imp 385 13460
imp 13461 89
imp 13462 89
imp 303 13463
imp 13464 89
imp 13465 89
all 13466
imp 13467 89
imp 13468 89
all 13469
imp 13470 89
imp 13471 104
imp 415 13472
all 13473
spec 1622 624 2882
spec 13474 127 13475
spec 13447 1 13476
mp 13420 13477 2882
imp 962 343
all 13479
all 13480
* 256 5
s 13482
= 387 13483
imp 13484 89
all 13485
imp 13486 89
* 1 13483
+ 13488 127
= 17 13489
imp 13490 89
all 13491
imp 13492 89
imp 13493 89
imp 13487 13494
imp 13495 89
imp 13496 89
imp 13481 13497
imp 13498 89
imp 13499 89
imp 303 13500
imp 13501 89
imp 13502 89
all 13503
imp 13504 89
imp 13505 89
all 13506
imp 13507 89
+ 273 624
= 287 13509
+ 1 127
+ 1 416
= 13511 13512
= 127 416
imp 13513 13514
= 13017 13
= 263 5
imp 13516 13517
all 13518
spec 46 112 2882
spec 13519 624 13520
spec 13515 273 13521
+ 508 127
= 13523 1
+ 508 416
= 1 13525
refl 13509
law 13527
subst 13526 13509 508 2882 13528
subst 13524 508 13509 13529 2882
mp 13510 13522 13530
subst 13508 112 624 13531 2882
mp 8470 13478 13532
refl 127
law 13534
subst 13396 127 1 13533 13535
subst 13395 1 127 13536 2882
subst 13330 5 263 13393 13537
subst 13218 17 276 13328 13538
intro 13539
mp 1371 2882 2882
intro 13541
intro 13542
mp 1373 2882 13543
intro 13544
dne 13545
mp 1371 13540 13546
intro 13547
mp 452 2882 2882
intro 13549
intro 13550
mp 1373 2882 13551
intro 13552
dne 13553
mp 452 13548 13554
intro 13555
mp 1374 2882 2882
intro 13557
intro 13558
mp 1376 2882 13559
intro 13560
dne 13561
mp 1374 13556 13562
intro 13563
mp 415 2882 2882
intro 13565
intro 13566
mp 1376 2882 13567
intro 13568
dne 13569
mp 415 13564 13570
intro 13571
mp 1377 2882 2882
intro 13573
intro 13574
mp 1379 2882 13575
intro 13576
dne 13577
mp 1377 13572 13578
intro 13579
mp 1369 2882 2882
intro 13581
intro 13582
mp 1379 2882 13583
intro 13584
dne 13585
mp 1369 13580 13586
intro 13587
mp 1380 2882 2882
intro 13589
intro 13590
mp 1382 2882 13591
intro 13592
dne 13593
mp 1380 13588 13594
intro 13595
mp 1333 2882 2882
intro 13597
intro 13598
mp 1382 2882 13599
intro 13600
dne 13601
mp 1333 13596 13602
intro 13603
mp 1383 13604 2882
mp 13216 2882 13605
intro 13606
gen 13607
mp 1385 2882 13608
intro 13609
dne 13610
mp 13214 2882 13611
intro 13612
gen 13613
mp 1388 2882 13614
intro 13615
dne 13616
mp 13211 2882 13617
intro 13618
gen 13619
mp 1391 2882 13620
intro 13621
dne 13622
mp 13210 2882 13623
intro 13624
gen 13625
mp 1394 13209 13626
intro 13627
dne 13628
intro 13629
intro 13630
intro 13631
intro 13632
intro 13633
gen 13634
gen 13635
gen 13636
gen 13637
gen 13638
gen 13639
gen 13640
mp 1635 13199 13641
intro 13642
= 387 2560
imp 13644 89
all 13645
imp 13646 89
+ 2565 127
= 17 13648
imp 13649 89
all 13650
imp 13651 89
imp 13652 89
imp 13647 13653
imp 13654 89
imp 13655 89
imp 9387 13656
imp 13657 89
imp 13658 89
imp 303 13659
imp 13660 89
imp 13661 89
all 13662
imp 13663 89
imp 13664 89
all 13665
imp 13666 89
imp 9399 104
imp 13667 13668
all 13669
all 13670
imp 1622 13671
all 13672
imp 1522 104
imp 1463 13674
all 13675
all 13676
ind 1622
spec 1524 5 2882
mp 1463 13679 2882
subst 489 51 1 9375 13680
intro 13681
intro 13682
gen 13683
gen 13684
mp 13677 13678 13685
= 17 770
imp 13687 89
imp 452 13688
imp 13689 89
imp 13690 89
all 13691
= 169 589
imp 13693 89
all 13694
imp 13695 89
imp 13696 343
all 13697
all 13698
imp 3168 89
imp 13699 13700
imp 13701 89
imp 13702 89
imp 303 13703
imp 13704 89
imp 13705 89
all 13706
imp 13707 89
imp 13708 89
all 13709
imp 13710 89
= 5 1017
imp 13712 89
imp 8499 13713
imp 13714 89
imp 13715 89
all 13716
imp 13717 89
imp 13711 13718
spec 1593 17 2882
spec 13719 5 13720
mp 13667 13721 2882
= 17 1017
imp 13723 89
imp 8499 13724
imp 13725 89
imp 13726 89
all 13727
= 387 3155
imp 13729 89
all 13730
imp 13731 89
+ 3160 127
= 17 13733
imp 13734 89
all 13735
imp 13736 89
imp 13737 89
imp 13732 13738
imp 13739 89
imp 13740 89
imp 13699 13741
imp 13742 89
imp 13743 89
imp 303 13744
imp 13745 89
imp 13746 89
all 13747
imp 13748 89
imp 13749 89
all 13750
imp 13751 89
imp 4111 343
all 13753
all 13754
= 424 3692
imp 13756 89
all 13757
imp 13758 89
+ 3697 112
= 17 13760
imp 13761 89
all 13762
imp 13763 89
imp 13764 89
imp 13759 13765
imp 13766 89
imp 13767 89
imp 13755 13768
imp 13769 89
imp 13770 89
imp 303 13771
imp 13772 89
imp 13773 89
all 13774
imp 13775 89
imp 13776 89
all 13777
imp 13778 89
= 5 9554
imp 13780 89
imp 8420 13781
imp 13782 89
imp 13783 89
all 13784
imp 13785 89
imp 13779 13786
spec 1593 112 2882
spec 13787 5 13788
mp 13752 13789 2882
= 10711 1
mp 13723 2882 2882
intro 13792
intro 13793
mp 13725 2882 13794
intro 13795
dne 13796
subst 7054 17 1017 13797 7056
= 10711 9554
imp 8420 489
imp 616 13800
imp 8896 104
imp 1997 13802
all 13803
spec 13804 5 2882
spec 13801 1 13805
= 112 1014
imp 13807 89
imp 652 13808
mp 652 2882 2882
intro 13810
intro 13811
mp 13809 2882 13812
intro 13813
dne 13814
mp 652 13806 13815
mp 8499 2882 2882
intro 13817
intro 13818
mp 13725 2882 13819
intro 13820
dne 13821
mp 8499 13816 13822
refl 1014
law 13824
subst 13799 5 1 13823 13825
subst 13791 1017 17 13798 13826
mp 13807 2882 2882
intro 13828
intro 13829
mp 13809 2882 13830
intro 13831
dne 13832
subst 8536 1014 17 13827 13833
mp 7031 2882 13834
intro 13835
gen 13836
mp 13728 13790 13837
intro 13838
dne 13839
mp 37 2882 13840
intro 13841
gen 13842
mp 13692 13722 13843
intro 13844
dne 13845
intro 13846
intro 13847
gen 13848
gen 13849
intro 13850
gen 13851
mp 13673 13686 13852
mp 1623 13643 13853
intro 13854
imp 13692 89
= 112 1017
imp 13857 89
imp 8499 13858
imp 13859 89
imp 13860 89
all 13861
imp 13862 89
s 10711
= 7 13864
imp 13865 89
all 13866
imp 13867 89
* 1 13864
+ 13869 5
= 112 13870
imp 13871 89
all 13872
imp 13873 89
imp 13874 89
imp 13868 13875
imp 13876 89
imp 13877 89
all 13878
= 263 316
imp 13880 89
all 13881
imp 13882 89
imp 13883 89
imp 314 13884
imp 13885 89
imp 13886 89
all 13887
imp 13888 89
all 13889
spec 802 5 2882
spec 13890 1 13891
spec 800 112 13892
= 127 9554
imp 13894 89
imp 8420 13895
imp 13896 89
imp 13897 89
all 13898
imp 13899 89
spec 13898 1 2882
= 127 296
imp 13902 89
all 13903
imp 13904 89
imp 13905 89
imp 295 13906
imp 13907 89
= 276 316
imp 13909 89
all 13910
imp 13911 89
imp 13912 89
imp 314 13913
imp 13914 89
= 276 335
imp 13916 89
all 13917
imp 13918 89
imp 13919 89
imp 333 13920
imp 13921 89
imp 13915 13922
imp 420 13923
all 13924
all 13925
= 169 427
imp 13927 89
all 13928
imp 13929 89
+ 432 17
= 127 13931
imp 13932 89
all 13933
imp 13934 89
imp 13935 89
imp 13930 13936
imp 13937 89
imp 13938 89
imp 13926 13939
imp 13940 89
imp 13941 89
imp 13908 13942
imp 13943 89
imp 13944 89
all 13945
imp 13946 89
spec 8497 17 2882
= 291 4447
imp 13949 89
all 13950
imp 13951 89
+ 4452 51
= 112 13953
imp 13954 89
all 13955
imp 13956 89
imp 13957 89
imp 13952 13958
imp 13959 89
* 327 127
s 13961
= 326 13962
imp 13963 89
all 13964
imp 13965 89
* 1 13962
+ 13967 324
= 263 13968
imp 13969 89
all 13970
imp 13971 89
imp 13972 89
imp 13966 13973
imp 13974 89
imp 1190 13975
imp 1553 13976
all 13977
all 13978
imp 13979 13878
imp 13980 89
imp 13981 89
imp 13960 13982
imp 13983 89
spec 13945 5 2882
mp 13960 2882 2882
+ 13483 1
= 13987 4992
imp 13988 89
all 13989
imp 13990 89
+ 4997 13482
= 276 13992
imp 13993 89
all 13994
imp 13995 89
imp 13996 89
imp 13991 13997
imp 13998 89
imp 5674 13999
imp 6833 14000
* 327 276
s 14002
= 326 14003
imp 14004 89
all 14005
imp 14006 89
* 1 14003
+ 14008 324
= 624 14009
imp 14010 89
all 14011
imp 14012 89
imp 14013 89
imp 14007 14014
imp 14015 89
imp 977 14016
imp 4111 14017
all 14018
spec 14019 5 2882
spec 14001 1 14020
= 3336 625
imp 14022 89
all 14023
imp 14024 89
= 3593 5
imp 14026 89
all 14027
imp 14028 89
= 424 5
imp 14030 89
all 14031
imp 14032 89
imp 14029 14033
imp 6801 14034
imp 108 4899
imp 5819 14036
all 14037
spec 125 6 2882
spec 14038 276 14039
spec 14035 425 14040
mp 1553 14041 2882
spec 102 276 2882
mp 14025 14042 14043
mp 9384 14021 14044
mp 1190 14045 2882
intro 14046
intro 14047
gen 14048
gen 14049
mp 13979 2882 14050
mp 13877 14051 2882
intro 14052
mp 13981 13986 14053
intro 14054
mp 13984 13985 14055
intro 14056
mp 13947 13948 14057
intro 14058
mp 8499 2882 14059
+ 1558 1
* 1820 17
s 14062
= 14061 14063
imp 14064 89
all 14065
imp 14066 89
* 1 14063
+ 14068 1557
= 112 14069
imp 14070 89
all 14071
imp 14072 89
imp 14073 89
imp 14067 14074
imp 14075 89
= 387 14063
imp 14077 89
all 14078
imp 14079 89
+ 14068 127
= 112 14081
imp 14082 89
all 14083
imp 14084 89
imp 14085 89
imp 14080 14086
imp 14087 89
* 3153 112
s 14089
= 348 14090
imp 14091 89
all 14092
imp 14093 89
* 1 14090
+ 14095 263
= 127 14096
imp 14097 89
all 14098
imp 14099 89
imp 14100 89
imp 14094 14101
imp 14102 89
= 7 14090
imp 14104 89
all 14105
imp 14106 89
+ 14095 5
= 127 14108
imp 14109 89
all 14110
imp 14111 89
imp 14112 89
imp 14107 14113
imp 14114 89
imp 14115 8536
imp 14103 14116
* 3690 127
s 14118
= 169 14119
imp 14120 89
all 14121
imp 14122 89
* 1 14119
+ 14124 17
= 263 14125
imp 14126 89
all 14127
imp 14128 89
imp 14129 89
imp 14123 14130
imp 14131 89
= 7 14119
imp 14133 89
all 14134
imp 14135 89
+ 14124 5
= 263 14137
imp 14138 89
all 14139
imp 14140 89
imp 14141 89
imp 14136 14142
imp 14143 89
imp 14144 104
imp 14132 14145
all 14146
imp 5674 104
imp 4990 14148
all 14149
all 14150
= 624 265
imp 14152 89
all 14153
imp 14154 89
imp 14155 89
imp 262 14156
imp 14157 89
= 624 1063
imp 14159 89
all 14160
imp 14161 89
imp 14162 89
imp 1062 14163
imp 14164 89
imp 14165 104
imp 14158 14166
all 14167
all 14168
all 14169
spec 1076 17 2882
spec 14170 5 14171
spec 14151 386 14172
spec 14147 112 14173
spec 14117 1017 14174
mp 14088 14175 2882
= 348 347
imp 14177 89
all 14178
imp 14179 89
= 2241 425
imp 14181 89
all 14182
imp 14183 89
s 10714
= 7 14185
imp 14186 89
all 14187
imp 14188 89
* 1 14185
+ 14190 5
= 127 14191
imp 14192 89
all 14193
imp 14194 89
imp 14195 89
imp 14189 14196
imp 14197 89
+ 427 1
= 14199 14090
imp 14200 89
all 14201
imp 14202 89
+ 14095 426
= 127 14204
imp 14205 89
all 14206
imp 14207 89
imp 14208 89
imp 14203 14209
imp 14210 89
imp 14198 14211
imp 14184 14212
imp 9384 13976
all 14214
spec 14215 127 2882
spec 14213 1 14216
spec 92 386 2882
mp 14180 14217 14218
mp 13877 14219 2882
mp 14076 14176 14220
mp 13857 14060 14221
intro 14222
mp 13860 13901 14223
intro 14224
mp 13900 2882 14225
intro 14226
gen 14227
mp 13879 13893 14228
intro 14229
dne 14230
intro 14231
mp 1537 2882 2882
intro 14233
intro 14234
mp 1539 2882 14235
intro 14236
dne 14237
mp 1537 14232 14238
intro 14239
mp 1222 2882 2882
intro 14241
intro 14242
mp 1539 2882 14243
intro 14244
dne 14245
mp 1222 14240 14246
intro 14247
mp 1540 2882 2882
intro 14249
intro 14250
mp 1542 2882 14251
intro 14252
dne 14253
mp 1540 14248 14254
intro 14255
mp 303 2882 2882
intro 14257
intro 14258
mp 1542 2882 14259
intro 14260
dne 14261
mp 303 14256 14262
intro 14263
mp 1543 14264 2882
mp 13863 2882 14265
intro 14266
gen 14267
mp 1545 2882 14268
intro 14269
dne 14270
mp 13856 2882 14271
intro 14272
gen 14273
mp 1548 2882 14274
intro 14275
dne 14276
intro 14277
gen 14278
gen 14279
mp 1594 13855 14280
intro 14281
= 5 51
= 17 51
= 387 4447
imp 14285 89
all 14286
imp 14287 89
+ 4452 127
= 112 14289
imp 14290 89
all 14291
imp 14292 89
imp 14293 89
imp 14288 14294
imp 14295 89
imp 4460 5711
imp 14296 14297
= 169 4409
imp 14299 89
all 14300
imp 14301 89
+ 4414 17
= 127 14303
imp 14304 89
all 14305
imp 14306 89
imp 14307 89
imp 14302 14308
imp 14309 89
= 7 4409
imp 14311 89
all 14312
imp 14313 89
+ 4414 5
= 127 14315
imp 14316 89
all 14317
imp 14318 89
imp 14319 89
imp 14314 14320
imp 14321 89
imp 14322 104
imp 14310 14323
all 14324
= 276 1063
imp 14326 89
all 14327
imp 14328 89
imp 14329 89
imp 1062 14330
imp 14331 89
imp 14332 104
imp 4375 14333
all 14334
all 14335
all 14336
spec 1076 5 2882
spec 14337 1 14338
spec 1074 0 14339
spec 14325 17 14340
spec 14298 51 14341
mp 1510 14342 2882
mp 303 14343 2882
intro 14344
mp 1510 2882 2882
intro 14346
intro 14347
mp 1512 2882 14348
intro 14349
dne 14350
mp 1510 14345 14351
intro 14352
mp 692 2882 2882
intro 14354
intro 14355
mp 1512 2882 14356
intro 14357
dne 14358
mp 692 14353 14359
intro 14360
mp 1513 2882 2882
intro 14362
intro 14363
mp 1515 2882 14364
intro 14365
dne 14366
mp 1513 14361 14367
intro 14368
mp 1515 2882 14259
intro 14370
dne 14371
mp 303 14369 14372
intro 14373
mp 1516 14374 2882
mp 14284 2882 14375
intro 14376
gen 14377
mp 1518 2882 14378
intro 14379
dne 14380
mp 14283 2882 14381
intro 14382
gen 14383
mp 1521 2882 14384
intro 14385
dne 14386
intro 14387
gen 14388
mp 1525 14282 14389
intro 14390
imp 204 89
spec 1008 1 2882
spec 1007 5 14393
mp 14392 14394 2882
mp 186 2882 14395
intro 14396
dne 14397
intro 14398
gen 14399
gen 14400
mp 1498 14391 14401
intro 14402
imp 689 1412
= 2 17
imp 14405 89
all 14406
imp 14407 89
= 1414 263
imp 616 1472
imp 14410 89
imp 14411 89
imp 14409 14412
imp 14413 89
imp 14414 89
all 14415
imp 14416 89
imp 14417 89
all 14418
imp 14419 89
imp 14420 89
all 14421
imp 14422 89
imp 14423 89
all 14424
imp 14425 89
imp 14408 14426
imp 14427 89
imp 14404 14428
imp 14429 89
* 55 51
= 14431 1
+ 0 5
= 14433 5
+ 0 17
= 14435 17
= 14431 5
= 424 0
imp 14438 89
all 14439
imp 14440 89
imp 14441 1412
= 2 112
imp 14443 89
all 14444
imp 14445 89
= 1414 276
imp 1297 1472
imp 14448 89
imp 14449 89
imp 14447 14450
imp 14451 89
imp 14452 89
all 14453
imp 14454 89
imp 14455 89
all 14456
imp 14457 89
imp 14458 89
all 14459
imp 14460 89
imp 14461 89
all 14462
imp 14463 89
imp 14446 14464
imp 14465 89
imp 14442 14466
imp 14467 89
imp 14437 14468
imp 1583 14469
imp 704 14470
imp 1618 14471
imp 14436 14472
= 1414 112
= 387 0
imp 14475 89
all 14476
imp 14477 89
imp 14478 1412
= 2 127
imp 14480 89
all 14481
imp 14482 89
= 1414 624
imp 1973 1472
imp 14485 89
imp 14486 89
imp 14484 14487
imp 14488 89
imp 14489 89
all 14490
imp 14491 89
imp 14492 89
all 14493
imp 14494 89
imp 14495 89
all 14496
imp 14497 89
imp 14498 89
all 14499
imp 14500 89
imp 14483 14501
imp 14502 89
imp 14479 14503
imp 14504 89
imp 1465 14505
imp 452 14506
imp 1463 14507
imp 8149 14508
imp 14474 14509
all 14510
+ 0 127
= 14512 127
= 348 0
imp 14514 89
all 14515
imp 14516 89
imp 14517 1412
= 2 263
imp 14519 89
all 14520
imp 14521 89
= 1414 416
imp 1684 1472
imp 14524 89
imp 14525 89
imp 14523 14526
imp 14527 89
imp 14528 89
all 14529
imp 14530 89
imp 14531 89
all 14532
imp 14533 89
imp 14534 89
all 14535
imp 14536 89
imp 14537 89
all 14538
imp 14539 89
imp 14522 14540
imp 14541 89
imp 14518 14542
imp 14543 89
imp 1465 14544
imp 8499 14545
imp 1463 14546
imp 1439 14547
imp 14513 14548
all 14549
all 14550
= 2241 0
imp 14552 89
all 14553
imp 14554 89
imp 14555 1412
= 2 276
imp 14557 89
all 14558
imp 14559 89
= 1414 273
imp 2277 1472
imp 14562 89
imp 14563 89
imp 14561 14564
imp 14565 89
imp 14566 89
all 14567
imp 14568 89
imp 14569 89
all 14570
imp 14571 89
imp 14572 89
all 14573
imp 14574 89
imp 14575 89
all 14576
imp 14577 89
imp 14560 14578
imp 14579 89
imp 14556 14580
imp 14581 89
imp 1465 14582
imp 452 14583
imp 1463 14584
imp 616 14585
imp 14409 14586
all 14587
all 14588
all 14589
= 1322 0
imp 14591 89
all 14592
imp 14593 89
imp 14594 1327
= 2 624
imp 14596 89
all 14597
imp 14598 89
= 1414 508
imp 1463 1375
imp 14601 89
imp 14602 89
imp 1369 14603
imp 14604 89
imp 14605 89
imp 14600 14606
imp 14607 89
imp 14608 89
all 14609
imp 14610 89
imp 14611 89
all 14612
imp 14613 89
imp 14614 89
all 14615
imp 14616 89
imp 14617 89
all 14618
imp 14619 89
imp 14599 14620
imp 14621 89
imp 14595 14622
imp 14623 89
imp 454 14624
imp 452 14625
imp 1463 14626
imp 1297 14627
imp 14447 14628
all 14629
all 14630
all 14631
all 14632
spec 8364 0 8365
spec 14633 51 14634
spec 14590 5 14635
spec 14551 1 14636
spec 14511 51 14637
spec 14473 1 14638
spec 3 5 2882
mp 14434 14639 14640
mp 1215 14641 2882
mp 704 14642 2882
mp 1215 14643 2882
* 237 51
= 14645 1
= 14645 52
refl 14431
law 14648
subst 14647 55 1 12575 14649
subst 14646 52 1 8381 14650
mp 14432 14644 14651
mp 14430 2882 14652
intro 14653
gen 14654
mp 1258 8089 14655
intro 14656
dne 14657
gen 14658
mp 1494 14403 14659
intro 14660
spec 181 276 2882
= 3336 5
imp 14663 89
all 14664
imp 14665 89
= 2995 5
imp 14667 89
all 14668
imp 14669 89
imp 14666 14670
imp 3334 14671
= 275 17
imp 14673 89
all 14674
imp 14675 89
= 275 5
imp 14677 89
all 14678
imp 14679 89
imp 108 14680
imp 14676 14681
all 14682
spec 125 425 2882
spec 14683 263 14684
spec 14672 276 14685
mp 1326 14686 2882
mp 1332 14687 13208
mp 8284 14662 14688
intro 14689
dne 14690
intro 14691
mp 1328 2882 14692
+ 416 276
= 14694 273
imp 8896 7138
imp 14696 89
imp 14697 89
imp 2301 14698
imp 14699 89
imp 14700 89
imp 2277 14701
imp 14702 89
imp 14703 89
imp 14695 14704
imp 14705 89
imp 14706 89
all 14707
imp 14708 89
imp 14709 89
all 14710
imp 14711 89
imp 14712 89
all 14713
imp 14714 89
spec 1393 112 2882
+ 624 263
= 14717 416
= 1322 1659
imp 14719 89
all 14720
imp 14721 89
+ 1664 624
= 17 14723
imp 14724 89
all 14725
imp 14726 89
imp 14727 89
imp 14722 14728
imp 14729 89
imp 14730 89
imp 1656 14731
imp 14732 89
imp 14733 89
imp 303 14734
imp 14735 89
imp 14736 89
all 14737
imp 14738 89
imp 14739 89
all 14740
imp 14741 89
imp 10991 89
imp 8420 14743
imp 14744 89
imp 14745 89
imp 1719 14746
imp 14747 89
imp 14748 89
imp 14742 14749
imp 14750 89
imp 14751 89
imp 14718 14752
imp 14753 89
imp 14754 89
all 14755
imp 14756 89
imp 14757 89
all 14758
imp 14759 89
spec 14713 17 2882
= 6563 624
= 2241 1694
imp 14763 89
all 14764
imp 14765 89
+ 1699 276
= 17 14767
imp 14768 89
all 14769
imp 14770 89
imp 14771 89
imp 14766 14772
imp 14773 89
imp 14774 89
imp 1691 14775
imp 14776 89
imp 14777 89
imp 303 14778
imp 14779 89
imp 14780 89
all 14781
imp 14782 89
imp 14783 89
all 14784
imp 14785 89
imp 10983 89
imp 8499 14787
imp 14788 89
imp 14789 89
imp 1297 14790
imp 14791 89
imp 14792 89
imp 14786 14793
imp 14794 89
imp 14795 89
imp 14762 14796
imp 14797 89
imp 14798 89
all 14799
imp 14800 89
spec 14758 5 2882
spec 14799 1 2882
mp 1262 2882 2882
mp 1297 2882 2882
mp 1321 2882 2882
mp 454 13549 2882
intro 14807
mp 457 14806 14808
intro 14809
mp 1911 14805 14810
intro 14811
mp 1914 14804 14812
intro 14813
mp 1917 14803 14814
intro 14815
mp 14801 14802 14816
intro 14817
mp 14760 14761 14818
intro 14819
mp 14715 14716 14820
intro 14821
intro 14822
mp 1396 14693 14823
intro 14824
intro 14825
intro 14826
intro 14827
intro 14828
intro 14829
gen 14830
gen 14831
gen 14832
gen 14833
gen 14834
gen 14835
gen 14836
mp 1411 14661 14837
intro 14838
imp 1549 89
all 14840
imp 14841 89
imp 1259 14842
all 14843
imp 1522 89
all 14845
imp 14846 89
ind 1259
spec 14845 51 2882
mp 704 14849 2882
intro 14850
mp 14847 14848 14851
imp 9399 89
all 14853
imp 14854 89
spec 14853 58 2882
* 347 112
s 14857
+ 14858 1
= 14859 2560
imp 14860 89
all 14861
imp 14862 89
+ 2565 14857
= 17 14864
imp 14865 89
all 14866
imp 14867 89
imp 14868 89
imp 14863 14869
imp 14870 89
imp 14871 89
imp 9387 14872
imp 14873 89
imp 14874 89
imp 303 14875
imp 14876 89
imp 14877 89
all 14878
imp 14879 89
imp 14880 89
all 14881
imp 14882 89
imp 1583 14883
spec 1255 5 2882
spec 14884 1 14885
mp 1215 14886 2882
mp 1253 14856 14887
intro 14888
mp 14855 2882 14889
intro 14890
gen 14891
mp 1258 2882 14892
intro 14893
dne 14894
intro 14895
gen 14896
mp 14844 14852 14897
mp 1260 14839 14898
intro 14899
* 347 127
s 14901
+ 14902 1
= 14903 2560
imp 14904 89
all 14905
imp 14906 89
+ 2565 14901
= 17 14908
imp 14909 89
all 14910
imp 14911 89
imp 14912 89
imp 14907 14913
imp 14914 89
imp 14915 89
imp 9387 14916
imp 14917 89
imp 14918 89
imp 303 14919
imp 14920 89
imp 14921 89
all 14922
imp 14923 89
imp 14924 89
all 14925
imp 14926 89
* 425 263
s 14928
+ 14929 1
= 14930 3155
imp 14931 89
all 14932
imp 14933 89
+ 3160 14928
= 17 14935
imp 14936 89
all 14937
imp 14938 89
imp 14939 89
imp 14934 14940
imp 14941 89
imp 14942 89
imp 13699 14943
imp 14944 89
imp 14945 89
imp 303 14946
imp 14947 89
imp 14948 89
all 14949
imp 14950 89
imp 14951 89
all 14952
imp 14953 89
imp 13696 4125
all 14955
all 14956
imp 14957 89
imp 14942 14958
imp 14959 89
imp 14960 89
all 14961
imp 14962 89
imp 14963 89
all 14964
imp 4111 4157
all 14966
all 14967
imp 14968 89
imp 13767 14969
imp 14970 89
imp 14971 89
all 14972
imp 14973 89
imp 14974 89
all 14975
imp 14976 89
* 256 17
spec 1157 256 4194
spec 14977 14978 14979
* 625 276
s 14981
+ 14982 1
= 14983 3692
imp 14984 89
all 14985
imp 14986 89
+ 3697 14981
= 17 14988
imp 14989 89
all 14990
imp 14991 89
imp 14992 89
imp 14987 14993
imp 14994 89
imp 14995 89
imp 13755 14996
imp 14997 89
imp 14998 89
imp 303 14999
imp 15000 89
imp 15001 89
all 15002
imp 15003 89
imp 15004 89
all 15005
imp 15006 89
* 589 624
s 15008
+ 15009 1
= 15010 4139
imp 15011 89
all 15012
imp 15013 89
+ 4144 15008
= 17 15015
imp 15016 89
all 15017
imp 15018 89
imp 15019 89
imp 15014 15020
imp 15021 89
imp 15022 89
imp 6937 15023
imp 15024 89
imp 15025 89
imp 303 15026
imp 15027 89
imp 15028 89
all 15029
imp 15030 89
imp 15031 89
all 15032
imp 15033 89
= 112 296
imp 15035 89
all 15036
imp 15037 89
imp 15038 89
imp 295 15039
imp 15040 89
= 263 335
imp 15042 89
all 15043
imp 15044 89
imp 15045 89
imp 333 15046
imp 15047 89
imp 13886 15048
imp 4111 15049
all 15050
all 15051
= 112 14988
imp 15053 89
all 15054
imp 15055 89
imp 15056 89
imp 14987 15057
imp 15058 89
imp 15059 89
imp 15052 15060
imp 15061 89
imp 15062 89
imp 15041 15063
imp 15064 89
imp 15065 89
all 15066
imp 15067 89
spec 15032 5 2882
spec 15066 1 2882
= 291 4409
imp 15071 89
all 15072
imp 15073 89
+ 4414 51
= 127 15075
imp 15076 89
all 15077
imp 15078 89
imp 15079 89
imp 15074 15080
imp 15081 89
= 231 425
imp 15083 89
all 15084
imp 15085 89
imp 4426 4461
spec 14956 0 2882
spec 15087 51 15088
spec 235 263 2882
mp 15086 15089 15090
mp 15082 15091 2882
mp 303 2882 15092
= 5 624
imp 15094 89
* 327 263
s 15096
= 326 15097
imp 15098 89
all 15099
imp 15100 89
* 1 15097
+ 15102 324
= 276 15103
imp 15104 89
all 15105
imp 15106 89
imp 15107 89
imp 15101 15108
imp 15109 89
= 6924 589
imp 15111 89
all 15112
imp 15113 89
= 4852 274
imp 15115 89
all 15116
imp 15117 89
= 7 4488
imp 15119 89
all 15120
imp 15121 89
+ 4493 5
= 624 15123
imp 15124 89
all 15125
imp 15126 89
imp 15127 89
imp 15122 15128
imp 15129 89
= 7 535
imp 15131 89
all 15132
imp 15133 89
+ 540 5
= 263 15135
imp 15136 89
all 15137
imp 15138 89
imp 15139 89
imp 15134 15140
imp 15141 89
imp 15130 15142
imp 15118 15143
imp 1143 4124
imp 4156 15145
all 15146
spec 15147 6 2882
spec 15144 58 15148
= 4852 6
imp 15150 89
all 15151
imp 15152 89
imp 14033 15153
spec 175 6 2882
spec 15154 624 15155
mp 420 15156 2882
mp 15114 15149 15157
= 424 273
imp 15159 89
all 15160
imp 15161 89
= 7 4473
imp 15163 89
all 15164
imp 15165 89
+ 4478 5
= 624 15167
imp 15168 89
all 15169
imp 15170 89
imp 15171 89
imp 15166 15172
imp 15173 89
= 13987 4488
imp 15175 89
all 15176
imp 15177 89
+ 4493 13482
= 624 15179
imp 15180 89
all 15181
imp 15182 89
imp 15183 89
imp 15178 15184
imp 15185 89
imp 15174 15186
imp 15162 15187
* 327 624
s 15189
= 326 15190
imp 15191 89
all 15192
imp 15193 89
* 1 15190
+ 15195 324
= 416 15196
imp 15197 89
all 15198
imp 15199 89
imp 15200 89
imp 15194 15201
imp 15202 89
imp 1143 15203
imp 585 15204
all 15205
spec 15206 5 2882
spec 15188 1 15207
mp 420 15208 2882
all 15147
imp 2094 1176
all 15211
all 15212
= 424 274
imp 15214 89
all 15215
imp 15216 89
imp 1070 15174
imp 15217 15218
imp 15213 15219
* 168 273
s 15221
= 7 15222
imp 15223 89
all 15224
imp 15225 89
* 1 15222
+ 15227 5
= 508 15228
imp 15229 89
all 15230
imp 15231 89
imp 15232 89
imp 15226 15233
imp 15234 89
imp 15235 1143
imp 1764 15236
all 15237
all 15238
imp 4124 1143
imp 4156 15240
imp 15239 15241
all 15242
* 168 508
s 15244
= 7 15245
imp 15246 89
all 15247
imp 15248 89
* 1 15245
+ 15250 5
= 1263 15251
imp 15252 89
all 15253
imp 15254 89
imp 15255 89
imp 15249 15256
imp 15257 89
imp 15258 1175
imp 962 15259
all 15260
all 15261
imp 977 1175
imp 1183 15263
imp 15262 15264
all 15265
all 15266
* 168 1263
s 15268
= 7 15269
imp 15270 89
all 15271
imp 15272 89
* 1 15269
+ 15274 5
= 288 15275
imp 15276 89
all 15277
imp 15278 89
imp 15279 89
imp 15273 15280
imp 15281 89
= 508 970
imp 15283 89
all 15284
imp 15285 89
imp 15286 89
imp 968 15287
imp 15288 89
imp 15282 15289
imp 962 15290
all 15291
all 15292
= 416 1089
imp 15294 89
all 15295
imp 15296 89
imp 15297 89
imp 1087 15298
imp 15299 89
imp 15300 15235
imp 1183 15301
imp 15293 15302
all 15303
all 15304
all 15305
* 168 288
s 15307
= 7 15308
imp 15309 89
all 15310
imp 15311 89
* 1 15308
+ 15313 5
= 1341 15314
imp 15315 89
all 15316
imp 15317 89
imp 15318 89
imp 15312 15319
imp 15320 89
imp 15321 977
imp 962 15322
all 15323
all 15324
imp 1190 15258
imp 1183 15326
imp 15325 15327
all 15328
all 15329
all 15330
all 15331
= 378 1168
imp 15333 89
all 15334
imp 15335 89
imp 15336 89
imp 1166 15337
imp 15338 89
imp 15339 977
imp 962 15340
all 15341
all 15342
= 288 970
imp 15344 89
all 15345
imp 15346 89
imp 15347 89
imp 968 15348
imp 15349 89
imp 1190 15350
imp 1183 15351
imp 15343 15352
all 15353
all 15354
all 15355
all 15356
all 15357
spec 1199 263 2882
spec 15358 127 15359
spec 15332 112 15360
spec 15306 17 15361
spec 15267 625 15362
spec 15243 5 15363
spec 15220 1 15364
mp 15210 15365 2882
mp 13696 15366 2882
mp 323 15367 2882
mp 4124 15209 15368
mp 15110 15158 15369
intro 15370
= 25 416
imp 15372 89
all 15373
imp 15374 89
imp 489 89
imp 15376 14033
imp 121 15377
spec 210 5 2882
spec 15378 624 15379
= 424 6
imp 15381 89
all 15382
imp 15383 89
imp 15384 121
spec 735 5 2882
spec 15385 624 15386
mp 13696 15387 2882
mp 15375 15380 15388
mp 15095 15389 2882
mp 420 15371 15390
mp 342 2882 15391
intro 15392
* 6 17
s 15394
+ 15395 1
s 6
* 15397 127
s 15398
= 15396 15399
imp 15400 89
all 15401
imp 15402 89
* 1 15399
+ 15404 15394
= 263 15405
imp 15406 89
all 15407
imp 15408 89
imp 15409 89
imp 15403 15410
imp 15411 89
subst 7667 5 624 2882 7928
+ 1272 1
* 2098 127
s 15415
= 15414 15416
imp 15417 89
all 15418
imp 15419 89
* 1 15416
+ 15421 1271
= 263 15422
imp 15423 89
all 15424
imp 15425 89
imp 15426 89
imp 15420 15427
imp 15428 89
= 7 9560
imp 15430 89
all 15431
imp 15432 89
* 1 9560
+ 15434 5
= 127 15435
imp 15436 89
all 15437
imp 15438 89
imp 15439 89
imp 15433 15440
imp 15441 89
= 1322 9560
imp 15443 89
all 15444
imp 15445 89
+ 15434 624
= 127 15447
imp 15448 89
all 15449
imp 15450 89
imp 15451 89
imp 15446 15452
imp 15453 89
= 2995 9587
imp 15455 89
all 15456
imp 15457 89
* 1 9587
+ 15459 416
= 263 15460
imp 15461 89
all 15462
imp 15463 89
imp 15464 89
imp 15458 15465
imp 15466 89
= 7 9587
imp 15468 89
all 15469
imp 15470 89
+ 15459 5
= 263 15472
imp 15473 89
all 15474
imp 15475 89
imp 15476 89
imp 15471 15477
imp 15478 89
imp 15479 13291
imp 15467 15480
= 169 9614
imp 15482 89
all 15483
imp 15484 89
* 1 9614
+ 15486 17
= 276 15487
imp 15488 89
all 15489
imp 15490 89
imp 15491 89
imp 15485 15492
imp 15493 89
= 7 9614
imp 15495 89
all 15496
imp 15497 89
+ 15486 5
= 276 15499
imp 15500 89
all 15501
imp 15502 89
imp 15503 89
imp 15498 15504
imp 15505 89
imp 15506 104
imp 15494 15507
all 15508
imp 15174 104
imp 4486 15510
all 15511
all 15512
= 416 265
imp 15514 89
all 15515
imp 15516 89
imp 15517 89
imp 262 15518
imp 15519 89
= 416 1063
imp 15521 89
all 15522
imp 15523 89
imp 15524 89
imp 1062 15525
imp 15526 89
imp 15527 104
imp 15520 15528
all 15529
all 15530
all 15531
spec 1076 112 2882
spec 15532 17 15533
spec 15513 624 15534
spec 15509 276 15535
spec 15481 1 15536
* 589 263
s 15538
= 1322 15539
imp 15540 89
all 15541
imp 15542 89
* 1 15539
+ 15544 624
= 276 15545
imp 15546 89
all 15547
imp 15548 89
imp 15549 89
imp 15543 15550
imp 15551 89
* 274 276
s 15553
= 7 15554
imp 15555 89
all 15556
imp 15557 89
* 1 15554
+ 15559 5
= 624 15560
imp 15561 89
all 15562
imp 15563 89
imp 15564 89
imp 15558 15565
imp 15566 89
imp 15567 15479
imp 5472 15568
spec 15147 624 2882
spec 15569 276 15570
mp 5468 15571 5507
mp 15552 15572 2882
mp 15454 15537 15573
= 169 891
imp 15575 89
all 15576
imp 15577 89
* 1 891
+ 15579 17
= 263 15580
imp 15581 89
all 15582
imp 15583 89
imp 15584 89
imp 15578 15585
imp 15586 89
subst 15587 5 624 2882 2882
mp 15442 15574 15588
subst 15429 276 1 15589 2882
subst 15412 624 5 15413 15590
mp 342 2882 15591
intro 15592
mp 15095 15393 15593
intro 15594
dne 15595
intro 15596
intro 15597
gen 15598
gen 15599
mp 13699 2882 15600
mp 14942 15601 2882
intro 15602
mp 14945 15093 15603
intro 15604
mp 14948 15070 15605
intro 15606
mp 15068 15069 15607
intro 15608
intro 15609
mp 14957 2882 2882
intro 15611
intro 15612
mp 14959 2882 15613
intro 15614
dne 15615
mp 14957 15610 15616
intro 15617
mp 14942 2882 2882
intro 15619
intro 15620
mp 14959 2882 15621
intro 15622
dne 15623
mp 14942 15618 15624
intro 15625
mp 14960 15626 2882
mp 15034 2882 15627
intro 15628
gen 15629
mp 14962 2882 15630
intro 15631
dne 15632
mp 15007 2882 15633
intro 15634
gen 15635
mp 14965 14980 15636
intro 15637
dne 15638
intro 15639
mp 1124 2882 2882
intro 15641
intro 15642
mp 1205 2882 15643
intro 15644
dne 15645
mp 1124 15640 15646
intro 15647
mp 1203 2882 2882
intro 15649
intro 15650
mp 1205 2882 15651
intro 15652
dne 15653
mp 1203 15648 15654
intro 15655
mp 1206 2882 2882
intro 15657
intro 15658
mp 1208 2882 15659
intro 15660
dne 15661
mp 1206 15656 15662
intro 15663
mp 1208 2882 14259
intro 15665
dne 15666
mp 303 15664 15667
intro 15668
mp 1209 15669 2882
mp 14954 2882 15670
intro 15671
gen 15672
mp 1211 2882 15673
intro 15674
dne 15675
mp 14927 2882 15676
intro 15677
gen 15678
mp 1214 2882 15679
intro 15680
dne 15681
intro 15682
gen 15683
gen 15684
mp 1256 14900 15685
intro 15686
= 7 4518
imp 15688 89
all 15689
imp 15690 89
+ 4523 5
= 416 15692
imp 15693 89
all 15694
imp 15695 89
imp 15696 89
imp 15691 15697
imp 15698 89
imp 15699 89
all 15700
imp 1175 89
all 15702
imp 15703 89
= 508 316
imp 15705 89
all 15706
imp 15707 89
imp 15708 89
imp 314 15709
imp 15710 89
imp 15711 89
all 15712
imp 15713 89
all 15714
spec 802 276 2882
spec 15715 263 15716
spec 15704 5 15717
= 169 2343
imp 15719 89
all 15720
imp 15721 89
+ 2348 17
= 624 15723
imp 15724 89
all 15725
imp 15726 89
imp 15727 89
imp 15722 15728
imp 15729 89
imp 2356 104
imp 15730 15731
= 169 2532
imp 15733 89
all 15734
imp 15735 89
+ 2537 17
= 416 15737
imp 15738 89
all 15739
imp 15740 89
imp 15741 89
imp 15736 15742
imp 15743 89
imp 2545 104
imp 15744 15745
all 15746
* 256 416
s 15748
= 169 15749
imp 15750 89
all 15751
imp 15752 89
* 1 15749
+ 15754 17
= 273 15755
imp 15756 89
all 15757
imp 15758 89
imp 15759 89
imp 15753 15760
imp 15761 89
= 7 15749
imp 15763 89
all 15764
imp 15765 89
+ 15754 5
= 273 15767
imp 15768 89
all 15769
imp 15770 89
imp 15771 89
imp 15766 15772
imp 15773 89
imp 15774 104
imp 15762 15775
all 15776
all 15777
= 508 265
imp 15779 89
all 15780
imp 15781 89
imp 15782 89
imp 262 15783
imp 15784 89
= 508 1063
imp 15786 89
all 15787
imp 15788 89
imp 15789 89
imp 1062 15790
imp 15791 89
imp 15792 104
imp 15785 15793
all 15794
all 15795
all 15796
spec 1076 263 2882
spec 15797 127 15798
spec 15778 17 15799
spec 15747 1 15800
spec 15732 5 15801
imp 3081 2356
imp 1758 15803
imp 1128 15236
all 15805
spec 15806 17 2882
spec 15804 1 15807
mp 2088 15808 2882
mp 15699 15809 2882
mp 5674 15802 15810
mp 4990 15811 2882
subst 3081 1 5 15812 2882
mp 4531 2882 15813
intro 15814
gen 15815
mp 15701 15718 15816
intro 15817
dne 15818
intro 15819
intro 15820
intro 15821
gen 15822
gen 15823
gen 15824
gen 15825
gen 15826
gen 15827
gen 15828
mp 1200 15687 15829
intro 15830
imp 830 751
imp 712 15832
all 15833
+ 263 17
+ 15835 1
= 15836 5
imp 15837 89
all 15838
imp 15839 89
imp 15840 89
imp 15834 15841
imp 15842 89
imp 15843 89
imp 712 15844
imp 15845 89
imp 15846 89
all 15847
+ 1948 1
= 15849 5
imp 15850 89
all 15851
imp 15852 89
imp 15853 89
imp 754 15854
imp 15855 89
imp 15856 89
imp 712 15857
imp 15858 89
imp 15859 89
all 15860
imp 15861 89
spec 764 113 2882
spec 15862 5 15863
imp 1175 323
imp 1553 15865
all 15866
all 15867
imp 15868 89
imp 1606 15869
imp 15870 89
imp 15871 89
all 15872
imp 15873 89
imp 15874 89
all 15875
imp 15876 89
imp 1143 1096
imp 1128 15878
all 15879
all 15880
imp 15881 89
all 15882
= 2247 5
imp 15884 89
all 15885
imp 15886 89
imp 7048 751
imp 712 15888
all 15889
= 282 5
imp 15891 89
all 15892
imp 15893 89
imp 1175 1096
imp 1553 15895
all 15896
all 15897
imp 15898 89
all 15899
imp 15900 89
imp 15894 15901
imp 15890 15902
imp 712 15903
imp 15235 1096
imp 962 15905
all 15906
all 15907
imp 15908 89
all 15909
imp 15910 89
imp 14666 15911
imp 754 15912
imp 712 15913
all 15914
= 1263 970
imp 15916 89
all 15917
imp 15918 89
imp 15919 89
imp 968 15920
imp 15921 89
imp 15922 1096
imp 962 15923
all 15924
all 15925
imp 15926 89
all 15927
imp 15928 89
imp 14029 15929
imp 754 15930
imp 712 15931
all 15932
all 15933
spec 1109 127 2882
spec 15934 112 15935
spec 15915 17 15936
spec 15904 1 15937
mp 712 15938 2882
mp 15834 15939 2882
= 2247 15835
imp 15941 89
all 15942
imp 15943 89
= 282 1948
imp 15945 89
all 15946
imp 15947 89
imp 15853 15894
imp 15948 15949
= 3336 17
imp 15951 89
all 15952
imp 15953 89
imp 108 14666
imp 15954 15955
all 15956
spec 125 127 2882
spec 15957 10869 15958
spec 15950 1 15959
= 10869 10869
spec 15942 5 2882
refl 10869
law 15963
mp 15961 15962 15964
intro 15965
mp 15944 15960 15966
mp 15840 15967 2882
mp 15887 15940 15968
imp 15235 323
imp 420 15970
all 15971
all 15972
imp 15973 89
imp 3312 15974
imp 15975 89
imp 15976 89
all 15977
imp 15978 89
imp 15979 89
all 15980
imp 15981 89
= 387 14858
imp 15983 89
all 15984
imp 15985 89
* 1 14858
+ 15987 127
= 5 15988
imp 15989 89
all 15990
imp 15991 89
imp 15992 89
imp 15986 15993
imp 15994 89
= 127 4117
imp 15996 89
all 15997
imp 15998 89
imp 15999 89
imp 4115 16000
imp 16001 89
= 112 4117
imp 16003 89
all 16004
imp 16005 89
imp 16006 89
imp 4115 16007
imp 16008 89
imp 16002 16009
imp 1553 16010
all 16011
all 16012
imp 16013 89
imp 15995 16014
imp 16015 89
imp 16016 89
all 16017
imp 7048 882
imp 712 16019
all 16020
= 8 276
imp 16022 89
all 16023
imp 16024 89
imp 16025 948
imp 712 16026
all 16027
* 425 127
s 16029
= 169 16030
imp 16031 89
all 16032
imp 16033 89
* 1 16030
+ 16035 17
= 5 16036
imp 16037 89
all 16038
imp 16039 89
imp 16040 89
imp 16034 16041
imp 16042 89
= 263 970
imp 16044 89
all 16045
imp 16046 89
imp 16047 89
imp 968 16048
imp 16049 89
imp 16050 984
imp 420 16051
all 16052
all 16053
imp 16054 89
imp 16043 16055
imp 16056 89
imp 16057 89
all 16058
imp 16059 89
imp 747 16060
imp 16028 16061
imp 944 16062
imp 747 834
imp 712 16064
all 16065
= 5 4983
imp 16067 89
all 16068
imp 16069 89
imp 16070 89
imp 4981 16071
imp 16072 89
= 276 1136
imp 16074 89
all 16075
imp 16076 89
imp 16077 89
imp 1134 16078
imp 16079 89
= 112 1136
imp 16081 89
all 16082
imp 16083 89
imp 16084 89
imp 1134 16085
imp 16086 89
imp 16080 16087
imp 962 16088
all 16089
all 16090
imp 16091 89
imp 16073 16092
imp 16093 89
imp 16094 89
all 16095
imp 16096 89
imp 830 16097
imp 16066 16098
imp 826 16099
all 16100
spec 1000 1 2882
spec 999 5 16102
spec 16101 112 16103
spec 16063 17 16104
mp 708 16105 2882
mp 16021 16106 2882
= 15849 17
imp 16108 89
all 16109
imp 16110 89
= 113 1948
imp 16112 89
all 16113
imp 16114 89
= 128 7208
imp 16116 89
all 16117
imp 16118 89
+ 7208 1
= 16120 5
imp 16121 89
all 16122
imp 16123 89
imp 16124 1081
imp 16119 16125
= 2247 17
imp 16127 89
all 16128
imp 16129 89
imp 108 15887
imp 16130 16131
all 16132
spec 125 17 2882
spec 16133 15835 16134
spec 16126 5 16135
+ 17 263
= 16137 15835
spec 16113 263 2882
+ 1 112
= 113 16140
spec 15 17 2882
spec 16141 263 16142
mp 16138 16139 16143
intro 16144
mp 16115 16136 16145
mp 16111 16146 2882
mp 117 16107 16147
= 2241 627
imp 16149 89
all 16150
imp 16151 89
+ 632 276
= 17 16153
imp 16154 89
all 16155
imp 16156 89
imp 16157 89
imp 16152 16158
imp 16159 89
imp 15258 323
imp 620 16161
all 16162
all 16163
imp 16164 89
imp 16160 16165
imp 16166 89
imp 16167 89
all 16168
imp 16169 89
imp 16170 89
all 16171
imp 16172 89
spec 16171 1 2882
imp 1175 16009
imp 1553 16175
all 16176
all 16177
imp 16178 89
imp 15995 16179
imp 16180 89
spec 15977 17 2882
mp 15995 2882 2882
= 263 15167
imp 16184 89
all 16185
imp 16186 89
imp 16187 89
imp 15166 16188
imp 16189 89
= 127 15167
imp 16191 89
all 16192
imp 16193 89
imp 16194 89
imp 15166 16195
imp 16196 89
imp 16190 16197
imp 6801 16198
= 263 1136
imp 16200 89
all 16201
imp 16202 89
imp 16203 89
imp 1134 16204
imp 16205 89
imp 16080 16206
imp 620 16207
all 16208
spec 16209 5 2882
spec 16199 1 16210
mp 1553 16211 2882
* 256 273
s 16213
= 7 16214
imp 16215 89
all 16216
imp 16217 89
* 1 16214
+ 16219 5
= 508 16220
imp 16221 89
all 16222
imp 16223 89
imp 16224 89
imp 16218 16225
imp 16226 89
imp 16227 16190
imp 6801 16228
imp 15258 16080
imp 620 16230
all 16231
spec 16232 5 2882
spec 16229 1 16233
mp 1553 16234 2882
mp 1175 16235 2882
mp 16002 16212 16236
intro 16237
intro 16238
gen 16239
gen 16240
mp 16178 16183 16241
intro 16242
mp 16181 16182 16243
intro 16244
mp 15979 16174 16245
intro 16246
intro 16247
mp 16013 2882 2882
intro 16249
intro 16250
mp 16015 2882 16251
intro 16252
dne 16253
mp 16013 16248 16254
intro 16255
intro 16183
intro 16257
mp 16015 2882 16258
intro 16259
dne 16260
mp 15995 16256 16261
intro 16262
mp 16016 16263 2882
mp 16173 2882 16264
intro 16265
gen 16266
mp 16018 16148 16267
intro 16268
dne 16269
mp 15982 2882 16270
intro 16271
gen 16272
mp 15883 15969 16273
intro 16274
dne 16275
intro 16276
mp 15840 2882 2882
intro 16278
intro 16279
mp 15842 2882 16280
intro 16281
dne 16282
mp 15840 16277 16283
intro 16284
mp 15834 2882 2882
intro 16286
intro 16287
mp 15842 2882 16288
intro 16289
dne 16290
mp 15834 16285 16291
intro 16292
mp 15843 2882 2882
intro 16294
intro 16295
mp 15845 2882 16296
intro 16297
dne 16298
mp 15843 16293 16299
intro 16300
mp 712 2882 2882
intro 16302
intro 16303
mp 15845 2882 16304
intro 16305
dne 16306
mp 712 16301 16307
intro 16308
mp 15846 16309 2882
mp 15877 2882 16310
intro 16311
gen 16312
mp 15848 15864 16313
intro 16314
dne 16315
gen 16316
gen 16317
gen 16318
gen 16319
mp 1160 15831 16320
intro 16321
= 169 127
imp 16323 89
all 16324
imp 16325 89
imp 1143 16009
imp 16326 16327
all 16328
all 16329
imp 16330 89
all 16331
imp 16332 89
imp 747 16333
all 16334
spec 16334 5 2882
spec 92 5 2882
mp 8098 16336 16337
intro 16338
= 169 386
imp 16340 89
all 16341
imp 16342 89
imp 16343 16327
all 16344
all 16345
imp 16346 89
all 16347
imp 16348 89
imp 889 16349
imp 16334 16350
all 16351
imp 689 1097
all 16353
all 16354
imp 16355 89
all 16356
imp 16357 89
imp 14408 16358
ind 16334
= 0 316
imp 16361 89
all 16362
imp 16363 89
imp 16364 89
imp 314 16365
imp 16366 89
imp 4124 16367
imp 689 16368
all 16369
all 16370
spec 16356 0 2882
spec 181 5 2882
imp 97 14033
imp 14441 16374
spec 14038 0 14039
spec 16375 5 16376
mp 689 16377 2882
spec 97 5 2882
mp 14408 16378 16379
mp 8093 16373 16380
intro 16381
dne 16382
intro 16383
intro 16384
gen 16385
gen 16386
mp 16371 16372 16387
intro 16388
intro 16389
mp 16359 16360 16390
mp 747 2882 2882
= 169 347
imp 16393 89
all 16394
imp 16395 89
imp 1175 984
imp 16396 16397
all 16398
all 16399
imp 16400 89
all 16401
imp 16402 89
imp 15174 89
all 16404
imp 1143 89
all 16406
imp 16407 89
= 273 316
imp 16409 89
all 16410
imp 16411 89
imp 16412 89
imp 314 16413
imp 16414 89
imp 16415 89
all 16416
imp 16417 89
all 16418
spec 802 263 2882
spec 16419 127 16420
spec 16408 5 16421
imp 15235 16087
imp 1219 16423
all 16424
all 16425
imp 16426 89
all 16427
imp 16428 89
= 5 4569
imp 16430 89
all 16431
imp 16432 89
imp 16433 89
imp 4567 16434
imp 16435 89
imp 16206 16087
imp 1128 16437
all 16438
all 16439
imp 16440 89
imp 16436 16441
imp 16442 89
imp 16443 89
all 16444
= 231 263
imp 16446 89
all 16447
imp 16448 89
= 59 276
imp 16450 89
all 16451
imp 16452 89
imp 7048 16453
imp 712 16454
all 16455
= 5 4673
imp 16457 89
all 16458
imp 16459 89
imp 16460 89
imp 4671 16461
imp 16462 89
= 276 1168
imp 16464 89
all 16465
imp 16466 89
imp 16467 89
imp 1166 16468
imp 16469 89
= 112 1168
imp 16471 89
all 16472
imp 16473 89
imp 16474 89
imp 1166 16475
imp 16476 89
imp 16470 16477
imp 1553 16478
all 16479
all 16480
imp 16481 89
imp 16463 16482
imp 16483 89
imp 16484 89
all 16485
imp 16486 89
imp 7048 16487
imp 16456 16488
imp 16449 16489
= 231 276
imp 16491 89
all 16492
imp 16493 89
= 59 624
imp 16495 89
all 16496
imp 16497 89
imp 747 16498
imp 712 16499
all 16500
= 5 4524
imp 16502 89
all 16503
imp 16504 89
imp 16505 89
imp 4522 16506
imp 16507 89
= 624 15228
imp 16509 89
all 16510
imp 16511 89
imp 16512 89
imp 15226 16513
imp 16514 89
= 112 15228
imp 16516 89
all 16517
imp 16518 89
imp 16519 89
imp 15226 16520
imp 16521 89
imp 16515 16522
imp 962 16523
all 16524
all 16525
imp 16526 89
imp 16508 16527
imp 16528 89
imp 16529 89
all 16530
imp 16531 89
imp 16025 16532
imp 16501 16533
imp 16494 16534
all 16535
= 416 970
imp 16537 89
all 16538
imp 16539 89
imp 16540 89
imp 968 16541
imp 16542 89
imp 16543 984
imp 962 16544
all 16545
all 16546
imp 16547 89
imp 958 16548
imp 16549 89
imp 16550 89
all 16551
imp 16552 89
imp 747 16553
imp 951 16554
imp 944 16555
all 16556
all 16557
spec 1000 5 2882
spec 16558 112 16559
spec 16536 17 16560
spec 16490 1 16561
mp 826 16562 2882
= 8 624
imp 16564 89
all 16565
imp 16566 89
imp 16567 16453
imp 712 16568
spec 16569 1 2882
mp 712 16570 2882
imp 15887 108
imp 6190 16572
spec 125 1 2882
spec 124 112 16574
spec 16573 263 16575
mp 830 16576 2882
mp 6490 16577 2882
mp 16025 16571 16578
intro 16579
intro 16580
gen 16581
mp 837 16563 16582
= 3336 127
imp 16584 89
all 16585
imp 16586 89
imp 14029 108
imp 15375 16588
spec 124 276 16574
spec 16589 112 16590
imp 4829 4967
= 8 273
imp 16593 89
all 16594
imp 16595 89
imp 1175 16596
all 16597
= 8 508
imp 16599 89
all 16600
imp 16601 89
imp 15711 16602
all 16603
all 16604
spec 1005 276 2882
spec 16605 263 16606
spec 16598 17 16607
spec 16592 1 16608
mp 15174 16609 2882
mp 16567 16591 16610
mp 16587 16611 2882
mp 830 16583 16612
imp 15258 16477
imp 9384 16614
all 16615
all 16616
imp 16617 89
all 16618
imp 16619 89
spec 16618 1 2882
= 5 263
imp 16622 89
= 424 624
imp 16624 89
all 16625
imp 16626 89
= 276 15767
imp 16628 89
all 16629
imp 16630 89
imp 16631 89
imp 15766 16632
imp 16633 89
= 127 15767
imp 16635 89
all 16636
imp 16637 89
imp 16638 89
imp 15766 16639
imp 16640 89
imp 16634 16641
imp 16627 16642
= 263 15228
imp 16644 89
all 16645
imp 16646 89
imp 16647 89
imp 15226 16648
imp 16649 89
imp 16515 16650
imp 420 16651
all 16652
spec 16653 5 2882
spec 16643 1 16654
mp 1128 16655 2882
* 256 508
s 16657
= 7 16658
imp 16659 89
all 16660
imp 16661 89
* 1 16658
+ 16663 5
= 1263 16664
imp 16665 89
all 16666
imp 16667 89
imp 16668 89
imp 16662 16669
imp 16670 89
imp 16671 16634
imp 16627 16672
imp 15282 16515
imp 420 16674
all 16675
spec 16676 5 2882
spec 16673 1 16677
mp 1128 16678 2882
mp 15235 16679 2882
mp 16206 16656 16680
intro 16681
spec 15378 263 15379
spec 15385 263 15386
mp 1219 16684 2882
mp 6292 16683 16685
mp 16623 16686 2882
mp 1128 16682 16687
mp 16087 2882 16688
intro 16689
* 6 416
s 16691
= 169 16692
imp 16693 89
all 16694
imp 16695 89
* 1 16692
+ 16697 17
= 127 16698
imp 16699 89
all 16700
imp 16701 89
imp 16702 89
imp 16696 16703
imp 16704 89
subst 7667 5 263 2882 7928
* 425 273
s 16707
= 7 16708
imp 16709 89
all 16710
imp 16711 89
* 1 16708
+ 16713 5
= 508 16714
imp 16715 89
all 16716
imp 16717 89
imp 16718 89
imp 16712 16719
imp 16720 89
* 625 416
s 16722
= 7 16723
imp 16724 89
all 16725
imp 16726 89
* 1 16723
+ 16728 5
= 127 16729
imp 16730 89
all 16731
imp 16732 89
imp 16733 89
imp 16727 16734
imp 16735 89
= 387 16708
imp 16737 89
all 16738
imp 16739 89
+ 16713 127
= 508 16741
imp 16742 89
all 16743
imp 16744 89
imp 16745 89
imp 16740 16746
imp 16747 89
* 625 508
s 16749
= 348 16750
imp 16751 89
all 16752
imp 16753 89
* 1 16750
+ 16755 263
= 1263 16756
imp 16757 89
all 16758
imp 16759 89
imp 16760 89
imp 16754 16761
imp 16762 89
= 7 16750
imp 16764 89
all 16765
imp 16766 89
+ 16755 5
= 1263 16768
imp 16769 89
all 16770
imp 16771 89
imp 16772 89
imp 16767 16773
imp 16774 89
imp 16775 8536
imp 16763 16776
* 589 1263
s 16778
= 169 16779
imp 16780 89
all 16781
imp 16782 89
* 1 16779
+ 16784 17
= 288 16785
imp 16786 89
all 16787
imp 16788 89
imp 16789 89
imp 16783 16790
imp 16791 89
= 7 16779
imp 16793 89
all 16794
imp 16795 89
+ 16784 5
= 288 16797
imp 16798 89
all 16799
imp 16800 89
imp 16801 89
imp 16796 16802
imp 16803 89
imp 16804 104
imp 16792 16805
all 16806
* 256 288
s 16808
= 169 16809
imp 16810 89
all 16811
imp 16812 89
* 1 16809
+ 16814 17
= 1341 16815
imp 16816 89
all 16817
imp 16818 89
imp 16819 89
imp 16813 16820
imp 16821 89
= 7 16809
imp 16823 89
all 16824
imp 16825 89
+ 16814 5
= 1341 16827
imp 16828 89
all 16829
imp 16830 89
imp 16831 89
imp 16826 16832
imp 16833 89
imp 16834 104
imp 16822 16835
all 16836
all 16837
= 378 265
imp 16839 89
all 16840
imp 16841 89
imp 16842 89
imp 262 16843
imp 16844 89
= 378 1063
imp 16846 89
all 16847
imp 16848 89
imp 16849 89
imp 1062 16850
imp 16851 89
imp 16852 104
imp 16845 16853
all 16854
all 16855
all 16856
spec 1076 273 2882
spec 16857 416 16858
spec 16838 263 16859
spec 16807 112 16860
spec 16777 1 16861
mp 16748 16862 2882
mp 16721 16863 2882
subst 16736 112 1 16864 2882
intro 16865
* 6 508
s 16867
= 169 16868
imp 16869 89
all 16870
imp 16871 89
* 1 16868
+ 16873 17
= 1263 16874
imp 16875 89
all 16876
imp 16877 89
imp 16878 89
imp 16872 16879
imp 16880 89
subst 13331 263 5 16706 13392
subst 16881 5 263 16882 2882
mp 16721 16866 16883
subst 16705 263 5 16706 16884
mp 16087 2882 16885
intro 16886
mp 16623 16690 16887
intro 16888
dne 16889
intro 16890
intro 16891
gen 16892
gen 16893
mp 16426 16621 16894
intro 16895
intro 16896
mp 16440 2882 2882
intro 16898
intro 16899
mp 16442 2882 16900
intro 16901
dne 16902
mp 16440 16897 16903
intro 16904
mp 16436 2882 2882
intro 16906
intro 16907
mp 16442 2882 16908
intro 16909
dne 16910
mp 16436 16905 16911
intro 16912
mp 16443 16913 2882
mp 16620 2882 16914
intro 16915
gen 16916
mp 16445 16613 16917
intro 16918
dne 16919
mp 16429 2882 16920
intro 16921
gen 16922
mp 16405 16422 16923
intro 16924
dne 16925
mp 16403 2882 16926
intro 16927
gen 16928
mp 16332 16392 16929
intro 16930
dne 16931
intro 16932
= 25 168
imp 16934 89
all 16935
imp 16936 89
imp 186 108
imp 16937 16938
spec 124 193 16574
spec 16939 17 16940
spec 102 1 2882
mp 102 16941 16942
mp 889 16943 2882
mp 747 16933 16944
intro 16945
intro 16946
gen 16947
mp 16352 16391 16948
mp 16335 16339 16949
intro 16950
intro 16951
intro 16952
gen 16953
gen 16954
gen 16955
gen 16956
mp 1110 16322 16957
intro 16958
+ 921 5
= 16960 263
imp 16961 89
all 16962
imp 16963 89
imp 16964 89
imp 1062 16965
imp 16966 89
+ 921 17
= 16968 263
imp 16969 89
all 16970
imp 16971 89
imp 16972 89
imp 262 16973
imp 16974 89
* 4563 1
+ 16976 112
= 16977 276
imp 16978 89
all 16979
imp 16980 89
imp 16981 89
imp 4773 16982
imp 16983 89
+ 16976 5
= 16985 276
imp 16986 89
all 16987
imp 16988 89
imp 16989 89
imp 4833 16990
imp 16991 89
imp 16992 489
imp 16984 16993
* 4667 1
+ 16995 17
= 16996 624
imp 16997 89
all 16998
imp 16999 89
imp 17000 89
imp 4671 17001
imp 17002 89
= 7 4667
imp 17004 89
all 17005
imp 17006 89
+ 16995 5
= 17008 624
imp 17009 89
all 17010
imp 17011 89
imp 17012 89
imp 17007 17013
imp 17014 89
imp 17015 104
imp 17003 17016
all 17017
= 1033 416
imp 17019 89
all 17020
imp 17021 89
imp 17022 89
imp 1032 17023
imp 17024 89
= 771 416
imp 17026 89
all 17027
imp 17028 89
imp 17029 89
imp 769 17030
imp 17031 89
imp 17032 104
imp 17025 17033
all 17034
all 17035
spec 1052 127 2882
spec 17036 309 17037
spec 17018 5 17038
spec 16994 1 17039
imp 4841 16992
* 964 1
+ 17042 5
= 17043 624
imp 17044 89
all 17045
imp 17046 89
imp 17047 89
imp 968 17048
imp 17049 89
imp 977 17050
all 17051
= 785 416
imp 17053 89
all 17054
imp 17055 89
imp 17056 89
imp 314 17057
imp 17058 89
imp 5686 17059
all 17060
all 17061
spec 1057 127 2882
spec 17062 112 17063
spec 17052 17 17064
spec 17041 5 17065
mp 272 17066 2882
mp 16975 17040 17067
spec 17041 1 17065
mp 1070 17069 2882
mp 16967 17068 17070
intro 17071
intro 17072
gen 17073
gen 17074
gen 17075
gen 17076
gen 17077
mp 1077 16959 17078
intro 17079
mp 314 2882 2882
intro 17081
intro 17082
mp 322 2882 17083
intro 17084
dne 17085
mp 314 2882 17086
mp 320 2882 2882
intro 17088
intro 17089
mp 322 2882 17090
intro 17091
dne 17092
spec 16970 1 2882
* 258 5
+ 17095 17
= 17096 1
subst 13396 127 316 2882 13535
= 17096 42
= 921 264
spec 66 310 2882
spec 17100 1 17101
refl 785
law 17103
subst 17099 784 315 17102 17104
subst 17097 316 127 17098 17105
mp 786 17094 17106
intro 17107
mp 16972 2882 17108
intro 17109
gen 17110
mp 319 17093 17111
intro 17112
dne 17113
mp 789 17087 17114
intro 17115
intro 17116
gen 17117
gen 17118
gen 17119
gen 17120
mp 1058 17080 17121
intro 17122
imp 1019 89
all 17124
+ 1014 17
= 1015 17126
= 13511 16140
imp 17128 8424
spec 13519 17 13520
spec 17129 1014 17130
+ 10711 127
= 17132 1
+ 9554 112
+ 10711 112
= 17134 17135
imp 747 489
imp 121 17137
spec 214 5 2882
spec 17138 1 17139
= 424 347
imp 17141 89
all 17142
imp 17143 89
+ 1557 112
= 17145 276
+ 9554 127
= 17147 276
imp 17148 204
imp 17146 17149
imp 6561 17150
+ 426 127
= 17152 624
+ 11103 263
= 17154 624
imp 17155 204
imp 17153 17156
imp 6698 17157
all 17158
= 2241 589
imp 17160 89
all 17161
imp 17162 89
+ 626 263
= 17164 416
+ 10952 17
= 17166 416
imp 17167 204
imp 17165 17168
imp 17163 17169
all 17170
all 17171
+ 590 112
= 17173 273
* 589 1
+ 17175 17
= 17176 273
imp 17177 204
imp 17174 17178
imp 7563 17179
all 17180
all 17181
all 17182
= 1015 508
= 1018 508
imp 17185 204
imp 17184 17186
imp 1013 17187
all 17188
all 17189
all 17190
all 17191
spec 1027 263 2882
spec 17192 127 17193
spec 17183 17 17194
spec 17172 112 17195
spec 17159 1 17196
spec 17151 5 17197
mp 17144 17198 2882
mp 1019 17199 2882
mp 1016 17200 2882
mp 108 17140 17201
= 17132 276
= 17134 276
imp 17204 747
imp 17203 17205
imp 7206 17206
+ 426 263
= 17208 624
+ 11103 127
= 17210 624
imp 17211 204
imp 17209 17212
imp 7336 17213
all 17214
+ 626 276
= 17216 416
imp 17217 17168
imp 7460 17218
all 17219
all 17220
spec 17183 112 17194
spec 17221 17 17222
spec 17215 5 17223
spec 17207 1 17224
mp 1013 17225 2882
mp 1016 17226 2882
mp 1019 17227 2882
mp 204 17202 17228
subst 7667 5 1 17229 7928
subst 5018 1 5 17230 5020
refl 17126
law 17232
subst 17136 5 1 17231 17233
= 1 17145
refl 1018
law 17236
subst 17235 1018 263 2882 17237
subst 13380 1018 17126 17234 17238
subst 17133 263 17126 17239 2882
mp 17127 17131 17240
mp 7031 2882 17241
intro 17242
gen 17243
mp 17125 2882 17244
intro 17245
dne 17246
mp 37 2882 17247
intro 17248
gen 17249
mp 1036 2882 17250
intro 17251
dne 17252
intro 17253
mp 1044 2882 2882
intro 17255
intro 17256
mp 1046 2882 17257
intro 17258
dne 17259
mp 1044 17254 17260
intro 17261
mp 769 2882 2882
intro 17263
intro 17264
mp 1046 2882 17265
intro 17266
dne 17267
mp 769 17262 17268
intro 17269
mp 1047 17270 2882
intro 17271
mp 1037 2882 2882
intro 17273
intro 17274
mp 1039 2882 17275
intro 17276
dne 17277
mp 1037 17272 17278
intro 17279
mp 1032 2882 2882
intro 17281
intro 17282
mp 1039 2882 17283
intro 17284
dne 17285
mp 1032 17280 17286
intro 17287
mp 1040 17288 2882
intro 17289
intro 17290
gen 17291
gen 17292
gen 17293
gen 17294
mp 1053 17123 17295
intro 17296
s 17132
+ 17298 1
= 17299 17132
imp 17300 89
all 17301
imp 17302 89
spec 181 1015 2882
+ 17145 1
= 17305 17132
imp 17306 89
all 17307
imp 17308 89
= 17299 17145
imp 17310 89
all 17311
imp 17312 89
+ 10714 263
s 17314
+ 17315 1
+ 10710 127
= 17316 17317
imp 17318 89
all 17319
imp 17320 89
+ 17317 1
= 17322 5
imp 17323 89
all 17324
imp 17325 89
= 17316 5
imp 17327 89
all 17328
imp 17329 89
imp 17326 17330
imp 17321 17331
* 625 127
+ 17333 276
s 17334
+ 17335 1
= 17336 17
imp 17337 89
all 17338
imp 17339 89
= 17336 5
imp 17341 89
all 17342
imp 17343 89
imp 108 17344
imp 17340 17345
all 17346
s 1015
spec 125 17348 2882
spec 17347 1018 17349
spec 17332 1015 17350
+ 10711 347
+ 17352 1
= 17353 17145
imp 17354 89
all 17355
imp 17356 89
= 17299 17352
imp 17358 89
all 17359
imp 17360 89
+ 10714 425
= 17316 17362
imp 17363 89
all 17364
imp 17365 89
+ 17362 1
= 17367 5
imp 17368 89
all 17369
imp 17370 89
imp 17371 17330
imp 17366 17372
+ 1014 386
spec 17347 17374 17349
spec 17373 1018 17375
+ 10711 386
+ 17377 1
= 17378 17352
imp 17379 89
all 17380
imp 17381 89
= 17299 17377
imp 17383 89
all 17384
imp 17385 89
+ 10714 347
= 17316 17387
imp 17388 89
all 17389
imp 17390 89
+ 17387 1
= 17392 5
imp 17393 89
all 17394
imp 17395 89
imp 17396 17330
imp 17391 17397
+ 1014 256
spec 17347 17399 17349
spec 17398 17374 17400
= 17348 17399
= 17298 1
imp 17403 17330
spec 110 17348 2882
spec 17404 17399 17405
= 1 17377
addS 1014 112
law 17408
refl 17399
law 17410
subst 17407 17399 17348 17409 17411
mp 17402 17406 17412
mp 17386 17401 17413
+ 10711 1
= 17415 10711
imp 17416 89
all 17417
imp 17418 89
+ 10714 1
= 17420 10714
imp 17421 89
all 17422
imp 17423 89
+ 10714 5
= 17392 17425
imp 17426 89
all 17427
imp 17428 89
imp 7043 17429
imp 17424 17430
+ 17333 1
= 17432 17333
imp 17433 89
all 17434
imp 17435 89
+ 17333 17
+ 17437 1
+ 17333 5
= 17438 17439
imp 17440 89
all 17441
imp 17442 89
imp 108 17443
imp 17436 17444
all 17445
+ 15538 1
= 17447 112
imp 17448 89
all 17449
imp 17450 89
+ 15538 17
+ 17452 1
= 17453 135
imp 17454 89
all 17455
imp 17456 89
imp 108 17457
imp 17451 17458
all 17459
all 17460
spec 144 1014 2882
spec 17461 1014 17462
spec 17446 256 17463
spec 17431 386 17464
spec 92 1014 2882
mp 17419 17465 17466
mp 1013 17467 2882
mp 17382 17414 17468
mp 17361 17376 17469
+ 1557 1
= 17471 17145
imp 17472 89
all 17473
imp 17474 89
= 17353 1557
imp 17476 89
all 17477
imp 17478 89
= 17367 10710
imp 17480 89
all 17481
imp 17482 89
+ 10710 1
= 17484 5
imp 17485 89
all 17486
imp 17487 89
imp 17488 17371
imp 17483 17489
+ 17333 625
+ 17491 1
= 17492 17
imp 17493 89
all 17494
imp 17495 89
= 17492 5
imp 17497 89
all 17498
imp 17499 89
imp 108 17500
imp 17496 17501
all 17502
spec 125 17374 2882
spec 17503 1017 17504
spec 17490 1018 17505
* 347 168
+ 17507 1
= 17508 1557
imp 17509 89
all 17510
imp 17511 89
= 17353 17507
imp 17513 89
all 17514
imp 17515 89
* 425 256
= 17367 17517
imp 17518 89
all 17519
imp 17520 89
+ 17517 1
= 17522 5
imp 17523 89
all 17524
imp 17525 89
imp 17526 17371
imp 17521 17527
* 386 6
spec 17503 17529 17504
spec 17528 1017 17530
= 17374 17529
= 17352 1
imp 17533 17371
spec 110 17374 2882
spec 17534 17529 17535
= 1 17507
mulS 386 5
law 17538
refl 17529
law 17540
subst 17537 17529 17374 17539 17541
mp 17532 17536 17542
mp 17516 17531 17543
= 17522 426
imp 17545 89
all 17546
imp 17547 89
imp 14033 17548
imp 14184 17549
= 1322 625
imp 17551 89
all 17552
imp 17553 89
+ 9557 1
= 17555 626
imp 17556 89
all 17557
imp 17558 89
imp 108 17559
imp 17554 17560
all 17561
+ 5309 1
= 17563 148
imp 17564 89
all 17565
imp 17566 89
imp 108 17567
imp 6765 17568
all 17569
all 17570
spec 157 386 2882
spec 17571 386 17572
spec 17562 6 17573
spec 17550 1 17574
mp 14180 17575 14218
mp 186 17576 2882
mp 17512 17544 17577
mp 17479 17506 17578
= 1018 1018
spec 17473 17 2882
mp 17580 17581 17237
intro 17582
mp 17475 17579 17583
mp 17357 17470 17584
mp 17313 17351 17585
= 1018 1015
= 17145 1
imp 17588 17326
spec 110 1018 2882
spec 17589 1015 17590
= 1 17132
refl 1015
law 17593
subst 17592 1015 263 2882 17594
subst 17588 263 1015 17595 2882
mp 17587 17591 17596
mp 17309 17586 17597
mp 17303 17304 17598
intro 17599
mp 186 17600 14395
intro 17601
dne 17602
intro 17603
intro 17604
intro 17605
gen 17606
gen 17607
gen 17608
gen 17609
gen 17610
gen 17611
mp 1028 17297 17612
intro 17613
imp 5018 89
spec 209 5 4968
imp 755 747
spec 206 5 2882
spec 17617 1 17618
mp 200 17619 2882
mp 204 17616 17620
imp 489 121
spec 110 5 2882
spec 17622 1 17623
subst 5018 1 5 2882 5020
mp 104 17624 17625
mp 108 2882 17626
intro 17627
mp 17615 17621 17628
intro 17629
gen 17630
gen 17631
mp 1009 17614 17632
intro 17633
+ 5 315
= 17635 127
spec 6188 315 2882
* 5 258
+ 17 17638
= 17639 1
= 25 42
spec 15 5 2882
spec 17641 315 17642
subst 17640 316 127 17098 17643
mp 17636 17637 17644
intro 17645
mp 6190 2882 17646
intro 17647
gen 17648
mp 319 17093 17649
intro 17650
dne 17651
intro 17652
gen 17653
gen 17654
gen 17655
gen 17656
mp 1006 17634 17657
intro 17658
* 6 263
s 17660
* 17661 1
* 4563 17
s 17663
= 17662 17664
imp 17665 89
all 17666
imp 17667 89
imp 7899 17668
all 17669
imp 17670 89
all 17671
imp 204 834
imp 712 17673
all 17674
* 6 276
s 17676
* 17677 1
* 4473 17
s 17679
= 17678 17680
imp 17681 89
all 17682
imp 17683 89
imp 889 17684
all 17685
imp 17686 89
all 17687
imp 17688 89
imp 17675 17689
imp 826 17690
spec 906 17 2882
spec 17691 5 17692
mp 944 17693 2882
mp 951 17694 2882
= 5 4774
imp 17696 89
all 17697
imp 17698 89
imp 17699 89
imp 4773 17700
imp 17701 89
imp 1143 16087
imp 1128 17703
all 17704
all 17705
imp 17706 89
imp 17702 17707
imp 17708 89
imp 17709 89
all 17710
imp 17711 89
s 17095
* 257 263
+ 17714 17
* 17713 17715
+ 263 17716
= 17717 265
imp 17718 89
all 17719
imp 17720 89
imp 17721 89
imp 262 17722
imp 17723 89
* 4667 112
s 17725
* 4666 624
+ 17727 127
* 17726 17728
+ 624 17729
= 17730 970
imp 17731 89
all 17732
imp 17733 89
imp 17734 89
imp 968 17735
imp 17736 89
imp 977 17737
imp 962 17738
all 17739
all 17740
imp 17741 89
imp 17724 17742
imp 17743 89
s 784
* 309 127
+ 17746 5
* 17745 17747
+ 127 17748
spec 17710 17749 2882
= 25 257
imp 17751 89
all 17752
imp 17753 89
imp 121 15384
spec 175 5 2882
spec 17755 309 17756
= 128 257
imp 17758 89
all 17759
imp 17760 89
imp 15887 121
imp 5629 17762
= 128 17
imp 17764 89
all 17765
imp 17766 89
imp 108 1081
imp 17767 17768
all 17769
spec 125 5 2882
spec 17770 112 17771
spec 17763 309 17772
mp 5824 17773 2882
+ 4431 1
= 17775 257
imp 17776 89
all 17777
imp 17778 89
= 128 4431
imp 17780 89
all 17781
imp 17782 89
* 51 263
= 2247 17784
imp 17785 89
all 17786
imp 17787 89
+ 17784 1
= 17789 5
imp 17790 89
all 17791
imp 17792 89
imp 17793 15887
imp 17788 17794
= 282 17
imp 17796 89
all 17797
imp 17798 89
imp 108 15894
imp 17799 17800
all 17801
spec 125 112 2882
spec 17802 4408 17803
spec 17795 309 17804
= 112 4408
imp 8536 15887
spec 110 112 2882
spec 17807 4408 17808
= 1 4431
spec 56 112 2882
refl 4408
law 17812
subst 17810 4408 112 17811 17813
mp 17806 17809 17814
mp 17783 17805 17815
= 17789 1014
imp 17817 89
all 17818
imp 17819 89
imp 15887 17820
imp 9419 17821
= 231 347
imp 17823 89
all 17824
imp 17825 89
+ 4446 1
= 17827 1557
imp 17828 89
all 17829
imp 17830 89
imp 108 17831
imp 17826 17832
all 17833
= 17827 148
imp 17835 89
all 17836
imp 17837 89
imp 108 17838
imp 944 17839
all 17840
all 17841
spec 157 51 2882
spec 17842 168 17843
spec 17834 112 17844
spec 17822 112 17845
mp 9415 17846 9428
spec 92 112 2882
mp 7732 17847 17848
mp 17779 17816 17849
mp 17761 17774 17850
mp 17754 17757 17851
mp 262 2882 17852
* 1 17747
+ 17854 127
* 17855 310
+ 17856 5
= 17749 17857
spec 17719 17855 2882
s 921
* 17860 17715
+ 263 17861
* 1 17715
+ 17863 263
* 17864 258
+ 17865 17
= 17862 17866
s 16976
* 4562 276
+ 17869 5
* 17868 17870
+ 276 17871
* 1 17870
+ 17873 276
* 17874 4563
+ 17875 5
= 17872 17876
all 17877
s 16995
* 4666 17
+ 17880 5
* 17879 17881
+ 17 17882
* 1 17881
+ 17884 17
* 17885 4667
+ 17886 5
= 17883 17887
all 17888
all 17889
spec 919 309 2882
spec 17890 127 17891
spec 17878 5 17892
spec 17867 1 17893
mp 17858 17859 17894
intro 17895
mp 17721 17853 17896
intro 17897
mp 17724 2882 17898
= 17042 17729
imp 17900 89
all 17901
imp 17902 89
* 4518 1
= 17904 5
imp 17905 89
all 17906
imp 17907 89
= 5139 4524
imp 17909 89
all 17910
imp 17911 89
imp 17912 89
imp 4522 17913
imp 17914 89
imp 17908 17915
imp 4531 17916
+ 17869 112
* 17664 17918
= 169 3068
imp 17920 89
all 17921
imp 17922 89
+ 3073 17
= 273 17924
imp 17925 89
all 17926
imp 17927 89
imp 17928 89
imp 17923 17929
imp 17930 89
* 3068 1
= 17932 5
imp 17933 89
all 17934
imp 17935 89
+ 273 5
= 17937 17924
imp 17938 89
all 17939
imp 17940 89
imp 17941 89
imp 17923 17942
imp 17943 89
imp 17936 17944
imp 17931 17945
all 17946
= 169 16214
imp 17948 89
all 17949
imp 17950 89
+ 16219 17
= 508 17952
imp 17953 89
all 17954
imp 17955 89
imp 17956 89
imp 17951 17957
imp 17958 89
* 16214 1
= 17960 5
imp 17961 89
all 17962
imp 17963 89
+ 508 5
= 17965 17952
imp 17966 89
all 17967
imp 17968 89
imp 17969 89
imp 17951 17970
imp 17971 89
imp 17964 17972
imp 17959 17973
all 17974
all 17975
= 1263 265
imp 17977 89
all 17978
imp 17979 89
imp 17980 89
imp 262 17981
imp 17982 89
+ 1263 5
= 17984 265
imp 17985 89
all 17986
imp 17987 89
imp 17988 89
imp 262 17989
imp 17990 89
imp 925 17991
imp 17983 17992
all 17993
all 17994
all 17995
spec 939 276 2882
spec 17996 263 17997
spec 17976 5 17998
spec 17947 1 17999
spec 17917 17919 18000
mp 977 18001 2882
= 17042 17726
imp 18003 89
all 18004
imp 18005 89
* 425 624
s 18007
* 18008 127
s 18009
= 17904 18010
imp 18011 89
all 18012
imp 18013 89
* 18010 5
= 17904 18015
imp 18016 89
all 18017
imp 18018 89
imp 18014 18019
= 17932 17
imp 18021 89
all 18022
imp 18023 89
= 17932 69
imp 18025 89
all 18026
imp 18027 89
imp 18024 18028
all 18029
spec 732 17661 2882
spec 18030 17664 18031
spec 18020 17918 18032
* 6 624
s 18034
* 18035 1
= 18036 18010
imp 18037 89
all 18038
imp 18039 89
imp 2378 18040
spec 18041 5 2882
mp 962 18042 2882
mp 18006 18033 18043
mp 17903 18002 18044
intro 18045
intro 18046
gen 18047
gen 18048
mp 17741 17899 18049
intro 18050
mp 17744 17750 18051
intro 18052
mp 17712 2882 18053
intro 18054
gen 18055
mp 17672 17695 18056
intro 18057
dne 18058
intro 18059
intro 18060
intro 18061
gen 18062
gen 18063
gen 18064
gen 18065
mp 1001 17659 18066
intro 18067
mp 262 2882 2882
intro 18069
intro 18070
mp 271 2882 18071
intro 18072
dne 18073
mp 262 2882 18074
mp 269 2882 2882
intro 18076
intro 18077
mp 271 2882 18078
intro 18079
dne 18080
+ 276 17
= 18082 4774
imp 18083 89
all 18084
imp 18085 89
= 16976 17
imp 18087 89
all 18088
+ 4672 127
= 1648 18090
imp 18091 89
all 18092
imp 18093 89
* 8 4563
+ 18095 112
= 18082 18096
spec 18092 8 2882
* 18 4667
+ 18099 127
= 16140 18100
* 5 4563
+ 18102 112
subst 4470 276 18103 2882 13327
* 17 4667
+ 18105 127
+ 18106 1
= 18107 18100
* 4667 5
= 1 18109
refl 16976
law 18111
subst 18110 16976 17 2882 18112
subst 7054 17 16976 18113 7056
+ 18106 18109
= 18115 1
* 1 11372
+ 8562 112
+ 11373 18118
+ 5 18119
+ 11901 18120
+ 18117 18121
+ 1 18122
= 1 18100
= 18100 1
+ 11373 8562
+ 5 18126
+ 11901 18127
+ 18117 18128
+ 1 18129
+ 18130 112
+ 11393 8564
+ 17 18132
+ 9259 18133
+ 12609 18134
+ 5 18135
+ 18136 127
= 18137 1
+ 18129 112
+ 1 18139
+ 18135 127
+ 5 18141
= 18142 8
= 18141 1
+ 18128 112
+ 18117 18145
+ 18134 127
+ 12609 18147
+ 12609 1
= 18148 18149
= 18147 1
+ 18127 112
+ 11901 18152
+ 18133 127
+ 9259 18154
+ 9259 1
= 18155 18156
= 18154 1
+ 18126 112
+ 5 18159
+ 18132 127
+ 17 18161
= 18162 25
+ 18132 1
+ 8564 1
+ 11393 18165
= 18164 18166
+ 11530 5
+ 18168 1
+ 11530 8
= 18169 18170
all 18171
spec 23 11373 2882
spec 18172 8562 18173
spec 18167 112 18174
refl 18160
law 18176
subst 18163 18159 18119 18175 18177
+ 18133 1
+ 17 18164
= 18179 18180
+ 112 8
= 159 18182
all 18183
spec 23 5 2882
spec 18184 18126 18185
spec 18181 112 18186
subst 18158 18160 18120 18178 18187
refl 18153
law 18189
subst 18157 18152 18120 18188 18190
+ 18134 1
+ 9259 18179
= 18192 18193
+ 9261 5
+ 18195 1
+ 9261 8
= 18196 18197
all 18198
spec 23 11901 2882
spec 18199 18127 18200
spec 18194 112 18201
subst 18151 18153 18121 18191 18202
refl 18146
law 18204
subst 18150 18145 18121 18203 18205
+ 18135 1
+ 12609 18192
= 18207 18208
+ 12616 5
+ 18210 1
+ 12616 8
= 18211 18212
all 18213
spec 23 18117 2882
spec 18214 18128 18215
spec 18209 112 18216
subst 18144 18146 18122 18206 18217
refl 18140
law 18219
subst 18143 18139 18122 18218 18220
+ 18136 1
+ 5 18207
= 18222 18223
spec 23 1 2882
spec 22 18129 18225
spec 18224 112 18226
subst 18138 18140 18123 18221 18227
= 18100 13511
= 18099 1
+ 11372 263
+ 51 18231
* 13 18232
+ 5 17
+ 11364 276
+ 51 18235
* 18234 18236
= 18237 1
+ 18117 11901
+ 1 18239
+ 18240 18127
+ 12609 9259
+ 5 18242
+ 18243 18133
= 18244 1
+ 18239 18127
+ 1 18246
+ 18242 18133
+ 5 18248
= 18249 8
+ 18242 1
+ 12609 18156
= 18251 18252
spec 18214 11901 18215
spec 18253 18127 18254
refl 18247
law 18256
subst 18250 18246 18129 18255 18257
+ 18243 1
+ 5 18251
= 18259 18260
spec 22 18239 18225
spec 18261 18127 18262
subst 18245 18247 18130 18258 18263
* 1 18232
* 5 18232
+ 18265 18266
* 5 18236
* 17 18236
+ 18268 18269
= 18270 1
+ 18240 18266
+ 18243 18269
= 18273 18259
= 18269 1
* 5 18231
+ 8378 18276
* 17 51
* 17 18235
+ 18278 18279
= 18280 1
+ 5 18276
+ 17 18279
= 18283 25
+ 11364 1
* 17 18285
+ 11393 70
= 18286 18287
spec 12557 11372 12558
spec 18288 263 18289
refl 18282
law 18291
subst 18284 18276 18126 18290 18292
+ 1 18279
= 18280 18294
spec 53 5 2882
refl 18277
law 18297
subst 18295 8378 5 18296 18298
subst 18281 18282 18127 18293 18299
* 17 231
+ 18278 70
= 18301 18302
spec 12557 51 12558
spec 18303 18231 18304
subst 18275 18277 18127 18300 18305
refl 18272
law 18307
subst 18274 18266 18127 18306 18308
+ 1 18269
= 18270 18310
= 18268 1
* 1 18231
+ 52 18313
* 5 18235
+ 8378 18315
= 18316 1
+ 1 18313
+ 5 18315
= 18319 8
* 5 18285
+ 12609 59
= 18321 18322
spec 74 1 2882
spec 73 11372 18324
spec 18323 263 18325
refl 18318
law 18327
subst 18320 18313 18239 18326 18328
+ 1 18315
= 18316 18330
refl 18314
law 18332
subst 18331 52 1 8381 18333
subst 18317 18318 18240 18329 18334
* 5 231
+ 8378 59
= 18336 18337
spec 73 51 18324
spec 18338 18231 18339
subst 18312 18314 18240 18335 18340
refl 18267
law 18342
subst 18311 18265 18240 18341 18343
subst 18271 18272 18241 18309 18344
* 18234 1
+ 59 70
= 18346 18347
spec 80 1 2882
spec 79 5 18349
spec 18348 18232 18350
subst 18238 18267 18241 18345 18351
subst 18238 18241 18130 18264 18352
* 13 4563
* 18234 4667
= 18355 18346
= 4667 1
+ 18231 51
+ 18235 51
= 18359 1
+ 11372 10511
+ 11364 231
+ 51 18285
= 18362 18363
+ 11395 8
+ 11395 1
+ 5 18366
= 18365 18367
all 18368
spec 34 11372 2882
spec 18369 51 18370
spec 18364 263 18371
+ 11372 10540
+ 11364 10406
= 18374 18285
refl 18373
law 18376
subst 18375 10540 10511 10543 18377
+ 18235 1
+ 11364 282
= 18379 18380
+ 11395 5
+ 18382 1
= 18383 18365
all 18384
spec 23 11372 2882
spec 18385 263 18386
spec 18381 51 18387
subst 18360 18373 18361 18378 18388
subst 18360 18361 18232 18372 18389
s 18231
= 1 18359
+ 18231 0
s 18393
+ 18235 0
s 18395
= 18396 193
add0 18231
law 18398
refl 18394
law 18400
subst 18397 18393 18231 18399 18401
addS 18231 0
law 18403
subst 18360 18394 18391 18402 18404
refl 18358
law 18406
subst 18392 18358 18391 18405 18407
= 4667 193
= 4666 1
+ 51 127
* 18411 263
* 10511 276
= 18413 1
+ 263 11372
spec 10541 11372 10542
+ 17784 11372
* 51 276
+ 18418 11364
+ 1 11364
= 18419 18420
spec 56 263 2882
refl 18417
law 18423
subst 18421 17784 263 18422 18424
= 12564 12566
spec 10798 127 10799
spec 18426 263 18427
subst 18414 18417 18415 18425 18428
subst 18414 18415 18231 18416 18429
= 4666 8555
= 347 1
+ 127 51
spec 13018 51 13019
= 1 10540
= 10540 1
s 8205
= 10547 193
add0 127
law 18439
refl 18437
law 18441
subst 18438 8205 127 18440 18442
addS 127 0
law 18444
subst 18436 18437 386 18443 18445
refl 18433
law 18447
subst 18435 18433 386 18446 18448
subst 18432 18433 18411 18434 18449
refl 4562
law 18451
subst 18431 386 18411 18450 18452
subst 18410 18412 18231 18430 18453
refl 4563
law 18455
subst 18409 4562 18231 18454 18456
subst 18357 18391 18358 18408 18457
subst 18357 18358 18232 18390 18458
refl 18354
law 18460
subst 18356 4563 18232 18459 18461
= 18099 4672
spec 17641 1 17642
refl 18095
law 18465
subst 18463 8 13 18464 18466
subst 18230 18354 18233 18462 18467
subst 18230 18233 18130 18353 18468
refl 18096
law 18470
subst 18229 18095 18130 18469 18471
subst 18125 18131 18123 18228 18472
subst 18124 18096 18123 18473 18471
+ 18120 18240
+ 8564 127
+ 11393 18476
+ 17 18477
+ 18478 18243
= 18479 1
+ 11901 18119
+ 18117 18481
+ 1 18482
+ 5 18483
+ 9259 18477
+ 12609 18485
+ 5 18486
+ 17 18487
= 18488 1
+ 5 18482
+ 1 18490
+ 17 18486
+ 5 18492
= 18493 8
= 18492 1
+ 5 18481
+ 18117 18496
+ 17 18485
+ 12609 18498
= 18499 18149
+ 17 18156
+ 9259 25
= 18501 18502
+ 5 113
= 18182 18504
all 18505
spec 34 5 2882
spec 18506 11901 18507
spec 18503 18119 18508
refl 18497
law 18510
subst 18500 18496 18121 18509 18511
+ 17 18149
+ 12609 25
= 18513 18514
spec 18506 18117 18507
spec 18515 18481 18516
subst 18495 18497 18122 18512 18517
refl 18491
law 18519
subst 18494 18490 18122 18518 18520
spec 18506 1 18507
spec 32 18482 18522
subst 18489 18491 18123 18521 18523
+ 18119 18240
+ 5 18525
+ 18477 18243
+ 17 18527
= 18528 25
= 18527 1
+ 11901 18118
+ 18117 18531
+ 1 18532
+ 11373 18533
+ 9259 18476
+ 12609 18535
+ 5 18536
+ 11393 18537
= 18538 1
+ 11373 18532
+ 1 18540
+ 11393 18536
+ 5 18542
= 18543 8
= 18542 1
+ 11373 18531
+ 18117 18546
+ 11393 18535
+ 12609 18548
= 18549 18149
+ 11393 18156
+ 11393 1
+ 9259 18552
= 18551 18553
+ 11530 1
+ 5 18555
= 18170 18556
all 18557
spec 34 11373 2882
spec 18558 11901 18559
spec 18554 18118 18560
refl 18547
law 18562
subst 18550 18546 18481 18561 18563
+ 11393 18149
+ 12609 18552
= 18565 18566
spec 18558 18117 18559
spec 18567 18531 18568
subst 18545 18547 18482 18564 18569
refl 18541
law 18571
subst 18544 18540 18482 18570 18572
+ 11393 8
+ 5 18552
= 18574 18575
spec 18558 1 18559
spec 18576 18532 18577
subst 18539 18541 18483 18573 18578
+ 18118 18240
+ 11373 18580
+ 18476 18243
+ 11393 18582
= 18583 18552
= 18582 1
+ 11901 112
+ 18117 18586
+ 1 18587
+ 8562 18588
+ 9259 127
+ 12609 18590
+ 5 18591
+ 8564 18592
= 18593 1
+ 8562 18587
+ 1 18595
+ 8564 18591
+ 5 18597
= 18598 8
= 18597 1
+ 8562 18586
+ 18117 18601
+ 8564 18590
+ 12609 18603
= 18604 18149
+ 8564 18156
+ 9259 18165
= 18606 18607
+ 10827 8
+ 5 10843
= 18609 18610
all 18611
spec 34 8562 2882
spec 18612 11901 18613
spec 18608 112 18614
refl 18602
law 18616
subst 18605 18601 18531 18615 18617
+ 8564 18149
+ 12609 18165
= 18619 18620
spec 18612 18117 18613
spec 18621 18586 18622
subst 18600 18602 18532 18618 18623
refl 18596
law 18625
subst 18599 18595 18532 18624 18626
+ 8564 8
+ 5 18165
= 18628 18629
spec 18612 1 18613
spec 18630 18587 18631
subst 18594 18596 18533 18627 18632
+ 112 18240
+ 8562 18634
+ 127 18243
+ 8564 18636
= 18637 18165
= 18636 1
+ 112 18239
+ 1 18640
+ 127 18242
+ 5 18642
= 18643 8
= 18642 1
+ 112 11901
+ 18117 18646
+ 127 9259
+ 12609 18648
= 18649 18149
= 128 13511
spec 15 112 2882
spec 18651 11901 18652
refl 18647
law 18654
subst 18650 18646 18586 18653 18655
+ 127 18149
+ 12609 128
= 18657 18658
+ 263 8
+ 5 2247
= 18660 18661
all 18662
spec 34 112 2882
spec 18663 18117 18664
spec 18659 11901 18665
subst 18645 18647 18587 18656 18666
refl 18641
law 18668
subst 18644 18640 18587 18667 18669
+ 5 128
= 10871 18671
spec 18663 1 18664
spec 18672 18239 18673
subst 18639 18641 18588 18670 18674
refl 18635
law 18676
subst 18638 18634 18588 18675 18677
+ 18476 1
+ 8564 128
= 18679 18680
+ 10827 5
+ 18682 1
= 18683 18609
all 18684
spec 23 8562 2882
spec 18685 112 18686
spec 18681 18240 18687
subst 18585 18635 18589 18678 18688
subst 18585 18589 18533 18633 18689
refl 18581
law 18691
subst 18584 18580 18533 18690 18692
+ 18477 1
+ 11393 18679
= 18694 18695
spec 18172 18118 18173
spec 18696 18240 18697
subst 18530 18581 18534 18693 18698
subst 18530 18534 18483 18579 18699
refl 18526
law 18701
subst 18529 18525 18483 18700 18702
+ 18478 1
+ 17 18694
= 18704 18705
spec 18184 18119 18185
spec 18706 18240 18707
subst 18480 18526 18484 18703 18708
subst 18480 18484 18123 18524 18709
+ 18120 16976
+ 18478 18109
= 18712 18704
= 18109 1
* 18232 1
* 18236 5
= 18716 1
* 18231 1
+ 55 18718
* 18235 5
+ 237 18720
= 18721 1
+ 1 18718
+ 5 18720
= 18724 8
= 18720 1
* 11372 1
+ 18727 11909
* 11364 5
+ 18729 9267
= 18730 1
+ 18117 11909
+ 12609 9267
= 18733 18149
refl 18732
law 18735
subst 18734 11909 11901 11914 18736
= 18730 12573
= 18729 1
* 127 11901
* 263 9259
= 18741 1
* 11950 263
* 8562 1
* 5 11909
= 18744 18745
spec 85 127 11906
spec 18746 263 18747
* 11872 263
* 8575 276
= 18750 8555
= 11909 11901
spec 66 127 2882
spec 18752 1 18753
refl 18749
law 18755
subst 18751 11872 11950 18754 18756
= 1 18750
spec 12288 1 12289
spec 11856 263 18759
subst 18758 18749 18740 18760 18756
subst 18742 18749 18743 18757 18761
subst 18742 18743 18117 18748 18762
* 127 11909
* 263 9267
= 18765 11909
refl 18764
law 18767
subst 18766 11909 11901 11914 18768
spec 12783 1 12784
subst 18739 18764 18740 18769 18770
subst 18739 18740 18117 18763 18771
refl 18728
law 18773
subst 18738 18727 18117 18772 18774
subst 18731 18732 18239 18737 18775
* 18235 1
+ 12781 8528
= 18777 18778
* 18382 1
+ 12807 59
= 18780 18781
all 18782
spec 80 11372 2882
spec 18783 263 18784
spec 18779 1 18785
subst 18726 18728 18239 18776 18786
refl 18723
law 18788
subst 18725 18718 18239 18787 18789
+ 1 18720
= 18721 18791
refl 18719
law 18793
subst 18792 55 1 12575 18794
subst 18722 18723 18240 18790 18795
* 18236 1
+ 55 18777
= 18797 18798
spec 10798 18231 10799
spec 18799 1 18800
subst 18717 18719 18240 18796 18801
= 18109 64
subst 18803 4563 18232 18459 18112
subst 18714 18715 18240 18802 18804
refl 18711
law 18806
subst 18713 16976 18240 18805 18807
+ 1 18109
= 18115 18809
= 18106 1
= 18106 13511
= 18105 1
= 18105 70
refl 18102
law 18815
subst 18814 4563 18232 18459 18816
subst 18813 18266 18127 18306 18817
refl 18103
law 18819
subst 18812 18102 18127 18818 18820
subst 18811 18152 18120 18188 18821
+ 18103 16976
refl 18823
law 18824
subst 18810 18103 18120 18822 18825
subst 18116 18711 18475 18808 18826
subst 18116 18475 18123 18710 18827
subst 18116 18123 18096 18474 18828
subst 18108 16976 17 18114 18829
subst 18101 18103 276 18104 18830
mp 18097 18098 18831
intro 18832
mp 18094 2882 18833
intro 18834
gen 18835
mp 18089 2882 18836
intro 18837
dne 18838
mp 18086 2882 18839
intro 18840
gen 18841
mp 268 18081 18842
intro 18843
dne 18844
mp 930 18075 18845
intro 18846
intro 18847
intro 18848
gen 18849
gen 18850
gen 18851
gen 18852
gen 18853
mp 940 18068 18854
intro 18855
+ 13212 17
* 1111 18857
+ 112 18858
= 18859 1
* 1 8547
* 112 112
* 17 18862
* 1 18863
+ 17 8547
+ 5 18865
+ 18864 18866
+ 18861 18867
+ 11360 18868
+ 64 18869
* 5 18857
+ 18871 112
* 18872 386
+ 18873 17
= 1 18874
= 18874 1
+ 18864 18865
+ 18861 18877
+ 11360 18878
+ 64 18879
+ 18880 5
* 112 127
* 5 18882
* 127 127
* 112 18884
* 5 18885
+ 112 18882
+ 18886 18887
+ 18883 18888
+ 11406 18889
+ 8545 18890
+ 18891 17
= 18892 1
+ 18879 5
+ 64 18894
+ 18890 17
+ 8545 18896
= 18897 12125
= 18896 1
+ 18878 5
+ 11360 18900
+ 18889 17
+ 11406 18902
= 18903 11435
= 18902 1
+ 18877 5
+ 18861 18906
+ 18888 17
+ 18883 18908
+ 18883 1
= 18909 18910
= 18908 1
+ 18865 5
+ 18864 18913
+ 18887 17
+ 18886 18915
+ 18886 1
= 18916 18917
= 18915 1
+ 5 8547
+ 17 18920
+ 112 25
+ 17 113
= 18922 18923
all 18672
spec 34 17 2882
spec 18925 5 18926
spec 18924 8547 18927
+ 17 12103
+ 18882 17
+ 112 18930
= 18931 113
+ 18882 1
+ 1 18882
= 18933 18934
spec 15 8547 2882
spec 18935 5 18936
refl 18929
law 18938
subst 18932 12103 18920 18937 18939
+ 18887 1
+ 112 18933
= 18941 18942
spec 10873 8547 10874
spec 18943 5 18944
subst 18919 18929 18921 18940 18945
subst 18919 18921 18866 18928 18946
refl 18914
law 18948
subst 18918 18913 18866 18947 18949
+ 18888 1
+ 18886 18941
= 18951 18952
* 263 263
* 127 18954
* 17 18955
+ 18956 5
+ 18957 1
+ 18956 8
= 18958 18959
all 18960
spec 23 18864 2882
spec 18961 18865 18962
spec 18953 5 18963
subst 18912 18914 18867 18950 18964
refl 18907
law 18966
subst 18911 18906 18867 18965 18967
+ 18889 1
+ 18883 18951
= 18969 18970
* 17 11372
+ 18972 5
+ 18973 1
+ 18972 8
= 18974 18975
all 18976
spec 23 18861 2882
spec 18977 18877 18978
spec 18971 5 18979
subst 18905 18907 18868 18968 18980
refl 18901
law 18982
subst 18904 18900 18868 18981 18983
+ 18890 1
+ 11406 18969
= 18985 18986
spec 11811 18878 11812
spec 18987 5 18988
subst 18899 18901 18869 18984 18989
refl 18895
law 18991
subst 18898 18894 18869 18990 18992
+ 18891 1
+ 8545 18985
= 18994 18995
spec 13038 18879 13039
spec 18996 5 18997
subst 18893 18895 18870 18993 18998
= 18874 42
= 18873 1
+ 18861 17
+ 64 19002
+ 51 112
* 19003 19004
+ 18883 112
+ 8545 19006
* 19007 18411
= 19008 1
+ 64 11360
+ 19010 18878
+ 8545 11406
+ 19012 1
+ 8545 11435
= 19013 19014
spec 13038 11360 13039
spec 19015 18878 19016
* 64 19004
* 19002 19004
+ 19018 19019
* 8545 18411
* 19006 18411
+ 19021 19022
= 19023 1
+ 19010 19019
+ 19012 19022
= 19026 19013
= 19022 1
+ 18861 18864
+ 19029 18865
+ 18883 18886
+ 19031 1
+ 18883 18917
= 19032 19033
spec 18977 18864 18978
spec 19034 18865 19035
* 18861 19004
* 17 19004
+ 19037 19038
* 18883 18411
* 112 18411
+ 19040 19041
= 19042 1
+ 19029 19038
+ 19031 19041
= 19045 19032
= 19041 1
+ 18278 8547
* 112 51
+ 19049 18882
= 19050 18934
spec 53 17 2882
refl 19048
law 19053
subst 19051 18278 17 19052 19054
* 112 231
+ 19049 721
= 19056 19057
* 127 8
* 127 5
+ 19060 11872
= 19059 19061
all 19062
spec 74 17 2882
spec 19063 51 19064
spec 19058 112 19065
subst 19047 19048 18865 19055 19066
refl 19044
law 19068
subst 19046 19038 18865 19067 19069
+ 1 19041
= 19042 19071
= 19040 1
* 18861 51
* 18861 112
+ 19074 19075
* 18883 51
* 18883 127
+ 19077 19078
= 19079 1
+ 18861 19075
+ 18883 19078
= 19082 18910
= 19078 1
* 8547 112
* 1 19085
* 18882 127
* 5 19087
= 19088 59
* 18882 1
* 112 11872
= 19090 19091
* 19060 1
* 127 59
= 19093 19094
all 19095
spec 86 17 2882
spec 19096 112 19097
spec 19092 112 19098
refl 19086
law 19100
subst 19089 19085 18863 19099 19101
* 18883 1
* 5 19090
= 19103 19104
spec 85 8547 11906
spec 19105 112 19106
subst 19084 19086 18864 19102 19107
refl 19081
law 19109
subst 19083 19075 18864 19108 19110
+ 1 19078
= 19079 19112
spec 53 18861 2882
refl 19076
law 19115
subst 19113 19074 18861 19114 19116
subst 19080 19081 19029 19111 19117
* 18883 231
+ 19077 19103
= 19119 19120
* 18972 8
* 18972 5
* 18972 1
+ 19123 19124
= 19122 19125
all 19126
spec 74 18861 2882
spec 19127 51 19128
spec 19121 112 19129
subst 19073 19076 19029 19118 19130
refl 19039
law 19132
subst 19072 19037 19029 19131 19133
subst 19043 19044 19030 19070 19134
* 19006 1
+ 19103 721
= 19136 19137
* 18973 1
+ 19124 59
= 19139 19140
all 19141
spec 80 18861 2882
spec 19142 17 19143
spec 19138 19004 19144
subst 19028 19039 19030 19135 19145
subst 19028 19030 18878 19036 19146
refl 19025
law 19148
subst 19027 19019 18878 19147 19149
+ 1 19022
= 19023 19151
= 19021 1
* 64 51
+ 19154 12050
* 8545 51
+ 19156 12053
= 19157 1
+ 64 12050
+ 8545 12053
= 19160 12125
refl 19159
law 19162
subst 19161 12050 11360 12095 19163
+ 1 12053
= 19157 19165
spec 53 64 2882
refl 19155
law 19168
subst 19166 19154 64 19167 19169
subst 19158 19159 19010 19164 19170
* 8545 231
+ 19156 12091
= 19172 19173
spec 12998 51 12999
spec 19174 112 19175
subst 19153 19155 19010 19171 19176
refl 19020
law 19178
subst 19152 19018 19010 19177 19179
subst 19024 19025 19011 19150 19180
* 19007 1
+ 12091 19136
= 19182 19183
spec 12107 19002 12108
spec 19184 19004 19185
subst 19009 19020 19011 19181 19186
subst 19009 19011 18880 19017 19187
* 19003 256
* 19007 386
= 19190 19182
= 386 1
+ 112 51
spec 18651 51 18652
= 1 18433
= 18433 1
s 8136
= 18437 193
add0 112
law 19199
refl 19197
law 19201
subst 19198 8136 112 19200 19202
addS 112 0
law 19204
subst 19196 19197 256 19203 19205
refl 19193
law 19207
subst 19195 19193 256 19206 19208
subst 19192 19193 19004 19194 19209
refl 19189
law 19211
subst 19191 256 19004 19210 19212
* 1 386
= 18873 19214
= 18872 1
+ 64 18861
+ 19217 17
+ 8545 18883
+ 19219 1
+ 8545 18910
= 19220 19221
spec 13038 18861 13039
spec 19222 17 19223
= 18872 16140
= 18871 1
* 1 18920
* 5 25
+ 8545 59
= 19228 19229
spec 73 5 18324
spec 19230 8547 19231
= 18871 59
= 18857 1
= 18857 42
= 11872 11950
spec 66 112 2882
spec 19236 17 19237
refl 909
law 19239
subst 19235 815 8547 19238 19240
subst 19234 12103 18920 18937 19241
refl 912
law 19243
subst 19233 909 18920 19242 19244
subst 19226 19227 19217 19232 19245
refl 913
law 19247
subst 19225 912 19217 19246 19248
subst 19216 19218 19003 19224 19249
refl 914
law 19251
subst 19215 913 19003 19250 19252
subst 19001 19189 19005 19213 19253
subst 19001 19005 18880 19188 19254
refl 915
law 19256
subst 19000 914 18880 19255 19257
subst 18876 18881 18870 18999 19258
subst 18875 915 18870 19259 19257
+ 18864 18920
+ 18861 19261
+ 11360 19262
+ 64 19263
+ 17 19264
+ 17 18882
+ 18886 19266
+ 18883 19267
+ 11406 19268
+ 8545 19269
+ 112 19270
= 19271 1
+ 17 19263
+ 64 19273
+ 112 19269
+ 8545 19275
= 19276 12125
= 19275 1
+ 17 19262
+ 11360 19279
+ 112 19268
+ 11406 19281
= 19282 11435
= 19281 1
+ 17 19261
+ 18861 19285
+ 112 19267
+ 18883 19287
= 19288 18910
= 19287 1
+ 18864 18921
+ 112 19266
+ 18886 19292
= 19293 18917
refl 19291
law 19295
subst 19294 18921 18866 18928 19296
+ 112 18917
+ 18886 113
= 19298 19299
spec 18925 18864 18926
spec 19300 18920 19301
subst 19290 19291 18867 19297 19302
refl 19286
law 19304
subst 19289 19285 18867 19303 19305
+ 112 18910
+ 18883 113
= 19307 19308
spec 18925 18861 18926
spec 19309 19261 19310
subst 19284 19286 18868 19306 19311
refl 19280
law 19313
subst 19283 19279 18868 19312 19314
+ 112 11435
+ 11406 113
= 19316 19317
spec 18925 11360 18926
spec 19318 19262 19319
subst 19278 19280 18869 19315 19320
refl 19274
law 19322
subst 19277 19273 18869 19321 19323
+ 112 12125
+ 8545 113
= 19325 19326
spec 18925 64 18926
spec 19327 19263 19328
subst 19272 19274 18870 19324 19329
= 18859 113
= 18858 1
+ 1 8579
+ 51 19333
* 19334 18920
+ 5 11370
+ 51 19336
* 19337 19266
= 19338 1
+ 11360 19029
+ 64 19340
+ 18920 19341
+ 11406 19031
+ 8545 19343
+ 19266 19344
= 19345 1
+ 18864 8547
+ 18861 19347
+ 11360 19348
+ 64 19349
+ 5 19350
+ 18886 18882
+ 18883 19352
+ 11406 19353
+ 8545 19354
+ 17 19355
= 19356 1
+ 5 19349
+ 64 19358
+ 17 19354
+ 8545 19360
= 19361 12125
= 19360 1
+ 5 19348
+ 11360 19364
+ 17 19353
+ 11406 19366
= 19367 11435
= 19366 1
+ 5 19347
+ 18861 19370
+ 17 19352
+ 18883 19372
= 19373 18910
+ 17 18917
+ 18886 25
= 19375 19376
spec 18506 18864 18507
spec 19377 8547 19378
refl 19371
law 19380
subst 19374 19370 19261 19379 19381
+ 17 18910
+ 18883 25
= 19383 19384
spec 18506 18861 18507
spec 19385 19347 19386
subst 19369 19371 19262 19382 19387
refl 19365
law 19389
subst 19368 19364 19262 19388 19390
+ 17 11435
+ 11406 25
= 19392 19393
spec 18506 11360 18507
spec 19394 19348 19395
subst 19363 19365 19263 19391 19396
refl 19359
law 19398
subst 19362 19358 19263 19397 19399
+ 17 12125
+ 8545 25
= 19401 19402
spec 18506 64 18507
spec 19403 19349 19404
subst 19357 19359 19264 19400 19405
+ 8547 19341
+ 5 19407
+ 18882 19344
+ 17 19409
= 19410 25
= 19409 1
+ 8547 19340
+ 64 19413
+ 18882 19343
+ 8545 19415
= 19416 12125
= 19415 1
+ 8547 19029
+ 11360 19419
+ 18882 19031
+ 11406 19421
= 19422 11435
= 19421 1
+ 8547 18864
+ 18861 19425
+ 18882 18886
+ 18883 19427
= 19428 18910
spec 18935 18864 18936
refl 19426
law 19431
subst 19429 19425 19347 19430 19432
+ 18882 18910
+ 18883 18933
= 19434 19435
+ 11372 8
+ 11372 1
+ 5 19438
= 19437 19439
all 19440
spec 34 8547 2882
spec 19441 18861 19442
spec 19436 18864 19443
subst 19424 19426 19348 19433 19444
refl 19420
law 19446
subst 19423 19419 19348 19445 19447
+ 18882 11435
+ 11406 18933
= 19449 19450
spec 19441 11360 19442
spec 19451 19029 19452
subst 19418 19420 19349 19448 19453
refl 19414
law 19455
subst 19417 19413 19349 19454 19456
+ 18882 12125
+ 8545 18933
= 19458 19459
spec 19441 64 19442
spec 19460 19340 19461
subst 19412 19414 19350 19457 19462
refl 19408
law 19464
subst 19411 19407 19350 19463 19465
+ 19266 1
+ 17 18933
= 19467 19468
spec 18184 8547 18185
spec 19469 19341 19470
subst 19346 19408 19351 19466 19471
subst 19346 19351 19264 19406 19472
* 51 18920
* 19333 18920
+ 19474 19475
* 51 19266
* 19336 19266
+ 19477 19478
= 19479 1
+ 18920 19475
+ 19266 19478
= 19482 19467
= 19478 1
+ 11360 18864
+ 19217 19485
+ 11406 18886
+ 19219 19487
= 19488 1
+ 18861 19485
+ 64 19490
+ 18883 19487
+ 8545 19492
= 19493 12125
+ 18883 11435
+ 11406 18910
= 19495 19496
+ 18972 1
+ 5 19498
= 18975 19499
all 19500
spec 34 18861 2882
spec 19501 11360 19502
spec 19497 18864 19503
refl 19491
law 19505
subst 19494 19490 19340 19504 19506
spec 19222 19485 19223
subst 19489 19491 19341 19507 19508
* 8579 18920
+ 19227 19510
* 5 19266
* 11370 19266
+ 19512 19513
= 19514 1
+ 19217 19510
+ 19219 19513
= 19517 19220
= 19513 1
* 8579 5
* 8579 8547
+ 19520 19521
* 11370 17
* 11370 18882
+ 19523 19524
= 19525 1
+ 11360 19521
+ 11406 19524
= 19528 11435
= 19524 1
* 112 8547
* 1 19531
* 127 18882
* 5 19533
= 19534 59
= 19533 1
* 815 112
* 13212 127
= 19538 11950
refl 19537
law 19540
subst 19539 815 8547 19238 19541
= 1 19538
* 13212 1
* 127 721
= 19544 19545
spec 11857 17 11858
spec 19546 112 19547
subst 19543 19537 19531 19548 19541
subst 19536 19537 19085 19542 19549
subst 19536 19085 18863 19099 19550
refl 19532
law 19552
subst 19535 19531 18863 19551 19553
* 11370 1
* 5 11872
= 19555 19556
spec 85 112 11906
spec 19557 8547 19558
subst 19530 19532 18864 19554 19559
refl 19527
law 19561
subst 19529 19521 18864 19560 19562
+ 1 19524
= 19525 19564
= 19523 1
* 1 148
* 5 146
= 19568 59
spec 19236 5 19237
refl 19567
law 19571
subst 19569 148 11359 19570 19572
spec 19557 5 19558
subst 19566 19567 11360 19573 19574
refl 19522
law 19576
subst 19565 19520 11360 19575 19577
subst 19526 19527 19485 19563 19578
* 11370 25
+ 19523 19555
= 19580 19581
* 8540 8
* 8540 5
* 8540 1
+ 19584 19585
= 19583 19586
all 19587
spec 74 8579 2882
spec 19588 5 19589
spec 19582 8547 19590
subst 19519 19522 19485 19579 19591
refl 19516
law 19593
subst 19518 19510 19485 19592 19594
+ 1 19513
= 19514 19596
refl 19511
law 19598
subst 19597 19227 19217 19232 19599
subst 19515 19516 19486 19595 19600
* 19336 1
+ 59 19555
= 19602 19603
spec 79 8579 18349
spec 19604 18920 19605
subst 19484 19511 19486 19601 19606
subst 19484 19486 19341 19509 19607
refl 19481
law 19609
subst 19483 19475 19341 19608 19610
+ 1 19478
= 19479 19612
= 19477 1
* 51 8547
+ 237 19615
* 51 18882
+ 4446 19617
= 19618 1
+ 5 19615
+ 17 19617
= 19621 25
spec 56 8547 2882
refl 19620
law 19624
subst 19622 19615 8547 19623 19625
+ 1 19617
= 19618 19627
refl 19616
law 19629
subst 19628 237 5 12194 19630
subst 19619 19620 18920 19626 19631
* 51 25
+ 4446 55
= 19633 19634
spec 12027 5 12028
spec 19635 8547 19636
subst 19614 19616 18920 19632 19637
refl 19476
law 19639
subst 19613 19474 18920 19638 19640
subst 19480 19481 19342 19611 19641
* 19337 1
+ 55 19602
= 19643 19644
spec 10798 19333 10799
spec 19645 18920 19646
subst 19339 19476 19342 19642 19647
subst 19339 19342 19264 19473 19648
* 19334 909
* 19337 18857
= 19651 19643
refl 19650
law 19653
subst 19652 909 18920 19242 19654
* 1 18857
= 18858 19656
= 1111 1
+ 19333 51
+ 19336 51
= 19660 1
+ 51 8579
+ 1 19662
+ 5 231
= 19664 10438
spec 34 1 2882
spec 33 51 19666
spec 19665 8579 19667
+ 8579 51
+ 1 19669
+ 11370 51
+ 5 19671
= 19672 8
+ 11370 1
+ 1 11370
= 19674 19675
spec 15 8579 2882
spec 19676 51 19677
refl 19670
law 19679
subst 19673 19669 19662 19678 19680
+ 19336 1
+ 5 19674
= 19682 19683
spec 22 8579 18225
spec 19684 51 19685
subst 19661 19670 19663 19681 19686
subst 19661 19663 19334 19668 19687
s 19333
= 1 19660
+ 19333 0
s 19691
+ 19336 0
s 19693
= 19694 193
add0 19333
law 19696
refl 19692
law 19698
subst 19695 19691 19333 19697 19699
addS 19333 0
law 19701
subst 19661 19692 19689 19700 19702
refl 19659
law 19704
subst 19690 19659 19689 19703 19705
= 1111 193
= 1014 1
* 19004 1
* 18411 5
= 19710 1
+ 55 721
+ 237 19060
= 19713 1
+ 1 721
+ 5 19060
= 19716 8
spec 19236 1 19237
refl 19715
law 19719
subst 19717 721 8579 19718 19720
+ 1 19060
= 19713 19722
refl 19712
law 19724
subst 19723 55 1 12575 19725
subst 19714 19715 19333 19721 19726
* 18411 1
+ 55 11872
= 19728 19729
spec 10798 112 10799
spec 19730 1 19731
subst 19711 19712 19333 19727 19732
= 1014 64
refl 770
law 19735
subst 19734 256 19004 19210 19736
subst 19708 19709 19333 19733 19737
refl 908
law 19739
subst 19707 770 19333 19738 19740
subst 19658 19689 19659 19706 19741
subst 19658 19659 19334 19688 19742
refl 910
law 19744
subst 19657 908 19334 19743 19745
subst 19332 19650 19335 19655 19746
subst 19332 19335 19264 19649 19747
refl 911
law 19749
subst 19331 910 19264 19748 19750
subst 18860 19265 18870 19330 19751
subst 18860 18870 915 19260 19752
gen 19753
gen 19754
gen 19755
gen 19756
mp 920 18856 19757
intro 19758
imp 889 17668
all 19760
imp 19761 89
all 19762
imp 19763 89
imp 204 19764
all 19765
spec 19765 1 2882
spec 92 1 2882
mp 92 19767 19768
intro 19769
imp 769 17668
all 19771
imp 19772 89
all 19773
imp 19774 89
imp 845 19775
imp 19765 19776
all 19777
imp 255 898
all 19779
imp 19780 89
all 19781
imp 19782 89
imp 97 19783
ind 19765
* 6 112
s 19786
* 19787 1
* 310 0
s 19789
= 19788 19790
imp 19791 89
all 19792
imp 19793 89
imp 255 19794
all 19795
spec 19781 0 2882
spec 181 1 2882
imp 97 186
imp 689 19799
imp 108 14033
imp 1908 19801
all 19802
spec 125 193 2882
spec 19803 0 19804
spec 19800 1 19805
mp 255 19806 2882
mp 97 19807 6100
mp 180 19798 19808
intro 19809
dne 19810
intro 19811
gen 19812
mp 19796 19797 19813
intro 19814
intro 19815
mp 19784 19785 19816
spec 16939 5 16940
mp 102 19818 16942
mp 845 19819 2882
mp 204 2882 19820
* 4667 17
s 19822
= 17678 19823
imp 19824 89
all 19825
imp 19826 89
imp 7942 19827
all 19828
imp 19829 89
all 19830
imp 19831 89
* 850 5
= 19833 17868
imp 19834 89
all 19835
imp 19836 89
imp 19837 89
all 19838
* 964 5
= 19840 17879
imp 19841 89
all 19842
imp 19843 89
imp 19844 89
all 19845
imp 19846 89
imp 7899 19847
imp 7732 19848
imp 16456 19849
imp 16449 19850
imp 16025 16498
imp 712 19852
all 19853
* 1130 5
s 17904
= 19855 19856
imp 19857 89
all 19858
imp 19859 89
imp 19860 89
all 19861
imp 19862 89
imp 845 19863
imp 6190 19864
imp 19854 19865
imp 16494 19866
all 19867
= 231 624
imp 19869 89
all 19870
imp 19871 89
= 59 416
imp 19873 89
all 19874
imp 19875 89
imp 830 19876
imp 712 19877
all 19878
* 1162 5
* 15749 1
s 19881
= 19880 19882
imp 19883 89
all 19884
imp 19885 89
imp 19886 89
all 19887
imp 19888 89
imp 845 19889
imp 841 19890
imp 19879 19891
imp 19872 19892
all 19893
all 19894
spec 866 112 2882
spec 19895 17 19896
spec 19868 17 19897
spec 19851 5 19898
mp 826 19899 2882
mp 837 19900 2882
spec 92 17 2882
mp 7676 19901 19902
mp 1183 19903 2882
* 18008 17
s 19905
= 18036 19906
imp 19907 89
all 19908
imp 19909 89
imp 2734 19910
all 19911
imp 19912 89
all 19913
imp 19914 89
* 16692 1
* 16723 17
s 19917
= 19916 19918
imp 19919 89
all 19920
imp 19921 89
imp 2577 19922
all 19923
imp 19924 89
all 19925
imp 19926 89
* 127 19906
+ 19928 17
* 18008 19929
s 19930
= 18036 19931
imp 19932 89
all 19933
imp 19934 89
imp 2734 19935
all 19936
* 17 17868
+ 19938 1
spec 19925 19939 2882
* 1162 1
= 19941 5
imp 19942 89
all 19943
imp 19944 89
s 18109
* 17726 19946
* 112 19946
+ 19948 5
* 4667 19949
s 19950
= 1 19931
* 18008 1
s 19953
* 127 19954
+ 19955 1
* 18008 19956
s 19957
* 18010 19954
= 19958 19959
* 16723 1
s 19961
* 5 19962
+ 19963 1
* 16723 19964
s 19965
* 16723 5
s 19967
* 19968 19962
= 19966 19969
all 19970
spec 877 4667 2882
spec 19971 112 19972
spec 19960 5 19973
refl 19951
law 19975
subst 19952 19951 19947 19974 19976
imp 6456 89
* 18010 19906
= 18036 19979
imp 19980 89
all 19981
imp 19982 89
* 16723 263
s 19984
= 19941 19985
imp 19986 89
all 19987
imp 19988 89
* 19985 5
= 19941 19990
imp 19991 89
all 19992
imp 19993 89
imp 19989 19994
= 17960 17
imp 19996 89
all 19997
imp 19998 89
= 17960 69
imp 20000 89
all 20001
imp 20002 89
imp 19999 20003
all 20004
* 193 276
s 20006
spec 732 20007 2882
spec 20005 17726 20008
spec 19995 19946 20009
= 19916 19985
imp 20011 89
all 20012
imp 20013 89
imp 2378 20014
spec 20015 1 2882
spec 209 127 4968
spec 734 127 4970
mp 2734 20018 2882
mp 7048 20017 20019
mp 19978 20020 2882
mp 2603 20016 20021
mp 18040 20010 20022
mp 19983 2882 20023
intro 20024
* 16723 112
s 20026
* 19985 20027
= 19916 20028
imp 20029 89
all 20030
imp 20031 89
subst 5018 1 127 2882 5020
* 3408 1
= 20034 5
imp 20035 89
all 20036
imp 20037 89
* 19946 17726
= 1 19979
* 18010 1
* 1 18010
= 20041 20042
spec 66 17726 2882
spec 20043 19946 20044
refl 19947
law 20046
subst 20040 19947 20039 20045 20047
* 2532 1
= 20049 19906
imp 20050 89
all 20051
imp 20052 89
= 20034 20027
imp 20054 89
all 20055
imp 20056 89
* 20027 5
= 20034 20058
imp 20059 89
all 20060
imp 20061 89
imp 20057 20062
* 3665 1
= 20064 17
imp 20065 89
all 20066
imp 20067 89
= 20064 69
imp 20069 89
all 20070
imp 20071 89
imp 20068 20072
all 20073
spec 732 2343 2882
spec 20074 19946 20075
spec 20063 17726 20076
* 2343 17
= 20078 19946
spec 20051 17 2882
mp 20079 20080 2882
intro 20081
mp 20053 20077 20082
subst 20038 20039 19947 20048 20083
subst 20032 127 1 20033 20084
mp 19983 2882 20085
intro 20086
mp 19978 20025 20087
intro 20088
dne 20089
subst 19945 19947 19951 19977 20090
intro 20091
gen 20092
mp 19937 19940 20093
intro 20094
mp 19927 2882 20095
intro 20096
gen 20097
mp 19836 2882 20098
intro 20099
dne 20100
mp 19915 2882 20101
intro 20102
gen 20103
mp 19839 19904 20104
intro 20105
dne 20106
mp 19832 2882 20107
intro 20108
gen 20109
mp 19763 19821 20110
intro 20111
dne 20112
intro 20113
intro 20114
gen 20115
mp 19778 19817 20116
mp 19766 19770 20117
intro 20118
intro 20119
gen 20120
gen 20121
mp 907 19759 20122
intro 20123
s 148
* 17 20125
+ 20126 5
* 112 20127
s 20128
= 20129 1
* 17 17
* 5 20131
* 1 20132
+ 12136 8545
+ 20133 20134
+ 51 20135
s 815
* 20137 20125
= 1 20138
= 20138 1
+ 51 8545
+ 51 12136
* 20141 20142
+ 51 8547
+ 51 11359
* 20144 20145
= 20146 1
+ 20133 8545
+ 20142 20148
* 5 18863
+ 20150 8547
+ 20145 20151
= 20152 1
+ 12136 20148
+ 51 20154
+ 11359 20151
+ 51 20156
= 20157 231
+ 20150 1
+ 11359 20159
+ 11359 1
+ 20150 20161
= 20160 20162
+ 11405 8
+ 11405 1
+ 5 20165
= 20164 20166
all 20167
spec 34 12136 2882
spec 20168 20133 20169
spec 20163 8545 20170
refl 20155
law 20172
subst 20158 20154 20135 20171 20173
+ 20145 1
+ 51 20161
= 20175 20176
spec 10440 12136 10441
spec 20177 20148 20178
subst 20153 20155 20136 20174 20179
* 51 20142
* 8545 20142
+ 20181 20182
* 51 20145
* 8547 20145
+ 20184 20185
= 20186 1
+ 20142 20182
+ 20145 20185
= 20189 20175
= 20185 1
+ 8545 20133
+ 8547 1
+ 1 8547
= 20193 20194
spec 15 8545 2882
spec 20195 20133 20196
* 8545 12136
+ 19156 20198
* 8547 51
* 8547 11359
+ 20200 20201
= 20202 1
+ 8545 20198
+ 8547 20201
= 20205 20193
= 20201 1
* 1 20131
* 5 20208
* 5 18862
* 17 20210
= 20211 1
* 64 20131
spec 12093 20131 12094
* 59 20131
* 69 18862
* 1 18862
= 20216 20217
refl 20215
law 20219
subst 20218 59 64 12139 20220
= 1 20216
spec 84 20131 12144
subst 20222 20215 20209 20223 20220
subst 20212 20215 20213 20221 20224
subst 20212 20213 20133 20214 20225
* 17 12136
* 5 20227
* 112 11359
* 17 20229
= 20230 70
= 20229 1
* 12136 17
* 11359 1
* 5 721
= 20234 20235
spec 85 17 11906
spec 20236 17 20237
* 70 17
* 148 112
= 20240 8579
spec 8602 1 8603
refl 20239
law 20243
subst 20241 70 12136 20242 20244
= 1 20240
spec 19096 1 19097
spec 8570 17 20247
subst 20246 20239 20227 20248 20244
subst 20232 20239 20233 20245 20249
subst 20232 20233 20208 20238 20250
refl 20228
law 20252
subst 20231 20227 20208 20251 20253
spec 8613 12136 8614
subst 20207 20228 20209 20254 20255
subst 20207 20209 20133 20226 20256
refl 20204
law 20258
subst 20206 20198 20133 20257 20259
+ 1 20201
= 20202 20261
spec 53 8545 2882
refl 20199
law 20264
subst 20262 19156 8545 20263 20265
subst 20203 20204 20192 20260 20266
* 8547 231
+ 20200 8611
= 20268 20269
* 18882 8
* 18882 5
+ 20272 19090
= 20271 20273
all 20274
spec 74 8545 2882
spec 20275 51 20276
spec 20270 12136 20277
subst 20191 20199 20192 20267 20278
subst 20191 20192 20148 20197 20279
refl 20188
law 20281
subst 20190 20182 20148 20280 20282
+ 1 20185
= 20186 20284
= 20184 1
* 51 51
* 51 12136
+ 20287 20288
* 51 11359
+ 20287 20290
= 20291 1
+ 51 20288
+ 51 20290
= 20294 231
spec 56 12136 2882
refl 20293
law 20297
subst 20295 20288 12136 20296 20298
+ 1 20290
= 20291 20300
spec 56 51 2882
refl 20289
law 20303
subst 20301 20287 51 20302 20304
subst 20292 20293 20142 20299 20305
* 51 231
+ 20287 55
= 20307 20308
spec 12027 51 12028
spec 20309 12136 20310
subst 20286 20289 20142 20306 20311
refl 20183
law 20313
subst 20285 20181 20142 20312 20314
subst 20187 20188 20149 20283 20315
* 20144 1
+ 55 8611
= 20317 20318
spec 10798 8545 10799
spec 20319 20142 20320
subst 20147 20183 20149 20316 20321
subst 20147 20149 20136 20180 20322
* 20141 868
* 20144 20125
= 20325 20317
= 20125 1
+ 12136 51
+ 1 11359
= 20161 20329
spec 15 12136 2882
spec 20330 51 20331
s 12136
+ 11359 51
= 1 20334
= 20334 1
+ 12136 0
s 20337
+ 11359 0
s 20339
= 20340 193
add0 12136
law 20342
refl 20338
law 20344
subst 20341 20337 12136 20343 20345
addS 12136 0
law 20347
subst 20336 20338 20333 20346 20348
refl 20328
law 20350
subst 20335 20328 20333 20349 20351
= 20125 193
refl 868
law 20354
subst 20353 70 12136 20242 20355
subst 20327 20333 20328 20352 20356
subst 20327 20328 20142 20332 20357
refl 20324
law 20359
subst 20326 868 20142 20358 20360
* 1 20125
= 20138 20362
= 20137 1
+ 8545 51
spec 20195 51 20196
s 8545
+ 8547 51
= 1 20368
= 20368 1
+ 8545 0
s 20371
+ 8547 0
s 20373
= 20374 193
add0 8545
law 20376
refl 20372
law 20378
subst 20375 20371 8545 20377 20379
addS 8545 0
law 20381
subst 20370 20372 20367 20380 20382
refl 20365
law 20384
subst 20369 20365 20367 20383 20385
= 20137 193
refl 873
law 20388
subst 20387 69 8545 8604 20389
subst 20364 20367 20365 20386 20390
subst 20364 20365 20141 20366 20391
refl 874
law 20393
subst 20363 873 20141 20392 20394
subst 20140 20324 20143 20361 20395
subst 20140 20143 20136 20323 20396
subst 20139 874 20136 20397 20394
+ 20135 51
+ 11359 8547
+ 20150 20400
+ 20401 51
= 20402 1
+ 51 20134
+ 20133 20404
+ 20150 231
+ 51 20159
= 20406 20407
* 17 18885
+ 20409 8
+ 20409 1
+ 5 20411
= 20410 20412
all 20413
spec 34 20133 2882
spec 20414 51 20415
spec 20408 20134 20416
+ 20134 51
+ 20133 20418
+ 20400 51
+ 20150 20420
= 20421 20159
= 20420 1
+ 12136 20141
+ 11359 231
= 20425 20176
spec 20168 51 20169
spec 20426 8545 20427
+ 12136 20365
+ 11359 20368
= 20430 20161
refl 20429
law 20432
subst 20431 20365 20141 20366 20433
+ 20400 1
+ 11359 20193
= 20435 20436
+ 11405 5
+ 20438 1
= 20439 20164
all 20440
spec 23 12136 2882
spec 20441 8545 20442
spec 20437 51 20443
subst 20423 20429 20424 20434 20444
subst 20423 20424 20404 20428 20445
refl 20419
law 20447
subst 20422 20418 20404 20446 20448
+ 20401 1
+ 20150 20435
= 20450 20451
+ 20409 5
+ 20453 1
= 20454 20410
all 20455
spec 23 20133 2882
spec 20456 20134 20457
spec 20452 51 20458
subst 20403 20419 20405 20449 20459
subst 20403 20405 20136 20417 20460
s 20135
= 1 20402
+ 20135 0
s 20464
+ 20401 0
s 20466
= 20467 193
add0 20135
law 20469
refl 20465
law 20471
subst 20468 20464 20135 20470 20472
addS 20135 0
law 20474
subst 20403 20465 20462 20473 20475
refl 20399
law 20477
subst 20463 20399 20462 20476 20478
= 20129 193
= 20128 1
* 1 8545
+ 20482 5
+ 1 20483
* 17 20484
* 5 8547
+ 20486 17
+ 5 20487
* 112 20488
= 20489 1
* 17 20483
+ 70 20491
* 112 20487
+ 148 20493
= 20494 1
+ 12136 20491
+ 11359 20493
= 20497 20161
= 20493 1
* 17 20482
+ 20500 69
* 112 20486
+ 20502 815
= 20503 1
+ 20133 69
+ 20150 815
= 20506 20159
refl 20505
law 20508
subst 20507 69 8545 8604 20509
+ 1 815
= 20503 20511
= 20502 1
* 17 8545
* 1 20514
* 5 19531
= 20516 59
= 19531 1
* 8545 17
spec 8613 17 8614
* 69 17
= 19537 8579
refl 20521
law 20523
subst 20522 69 8545 8604 20524
= 1 19537
* 815 1
* 112 70
= 20527 20528
spec 19096 5 19097
spec 20529 17 20530
subst 20526 20521 20514 20531 20524
subst 20518 20521 20519 20525 20532
subst 20518 20519 20132 20520 20533
refl 20515
law 20535
subst 20517 20514 20132 20534 20536
* 12136 8545
spec 20236 8545 20237
* 70 8545
* 148 8547
= 20541 18861
refl 20540
law 20543
subst 20542 70 12136 20242 20544
= 1 20541
spec 8570 8545 20247
subst 20546 20540 20500 20547 20544
subst 20513 20540 20538 20545 20548
subst 20513 20538 20515 20539 20549
subst 20513 20515 20133 20537 20550
refl 20501
law 20552
subst 20512 20500 20133 20551 20553
subst 20504 20505 20148 20510 20554
+ 20486 1
* 112 20556
+ 20502 721
= 20557 20558
spec 19063 20482 19064
spec 20559 5 20560
subst 20499 20501 20148 20555 20561
refl 20496
law 20563
subst 20498 20491 20148 20562 20564
+ 1 20493
= 20494 20566
refl 20492
law 20568
subst 20567 70 12136 20242 20569
subst 20495 20496 20154 20565 20570
spec 19063 1 19064
spec 12556 20483 20572
subst 20490 20492 20154 20571 20573
subst 20490 20154 20135 20171 20574
= 20128 721
= 20127 1
+ 20483 1
+ 20487 5
= 20579 1
+ 20482 13
+ 20486 8
+ 5 20556
= 20582 20583
* 17 18882
+ 20585 8
+ 20585 1
+ 5 20587
= 20586 20588
all 20589
spec 34 20482 2882
spec 20590 1 20591
spec 20584 5 20592
+ 20482 8
+ 20486 18
= 20595 20556
refl 20594
law 20597
subst 20596 8 13 18464 20598
+ 20487 1
+ 20486 25
= 20600 20601
+ 20585 5
+ 20603 1
= 20604 20586
all 20605
spec 23 20482 2882
spec 20606 5 20607
spec 20602 1 20608
subst 20580 20594 20581 20599 20609
subst 20580 20581 20484 20593 20610
= 20127 13
= 20126 1
* 5 20142
* 17 20145
= 20615 1
+ 5 20482
spec 17641 20482 17642
* 5 12136
+ 8378 20619
* 17 11359
+ 18278 20621
= 20622 1
+ 5 20619
+ 17 20621
= 20625 25
= 20621 1
* 64 17
spec 12093 17 12094
* 59 17
* 69 112
= 20631 8579
refl 20630
law 20633
subst 20632 59 64 12139 20634
= 1 20631
spec 84 17 12144
subst 20636 20630 20619 20637 20634
subst 20627 20630 20628 20635 20638
subst 20627 20628 20482 20629 20639
refl 20624
law 20641
subst 20626 20619 20482 20640 20642
+ 1 20621
= 20622 20644
refl 20620
law 20646
subst 20645 8378 5 18296 20647
subst 20623 20624 20617 20643 20648
spec 18303 12136 18304
subst 20616 20620 20617 20649 20650
subst 20616 20617 20483 20618 20651
= 20126 70
refl 869
law 20654
subst 20653 868 20142 20358 20655
subst 20613 20614 20483 20652 20656
refl 870
law 20658
subst 20612 869 20483 20657 20659
subst 20577 20578 20484 20611 20660
refl 871
law 20662
subst 20576 870 20484 20661 20663
subst 20481 20485 20135 20575 20664
refl 872
law 20666
subst 20480 871 20135 20665 20667
subst 20130 20462 20399 20479 20668
subst 20130 20399 20136 20461 20669
subst 20130 20136 874 20398 20670
gen 20671
gen 20672
gen 20673
mp 878 20124 20674
intro 20675
* 4473 5
* 2343 1
s 20678
= 20677 20679
imp 20680 89
all 20681
imp 20682 89
imp 20683 89
all 20684
imp 20685 89
= 58 263
imp 20687 89
all 20688
spec 16455 193 2882
spec 235 1 2882
mp 235 20690 20691
imp 1081 186
imp 16326 20693
spec 19803 17 19804
spec 20694 112 20695
+ 193 5
= 20697 17
spec 887 5 2882
+ 6 17
= 20700 1
+ 51 13
+ 168 5
= 1 20703
= 20703 1
+ 51 17
+ 20706 5
= 20707 1
+ 51 18
= 20709 231
refl 10438
law 20711
subst 20710 8 13 18464 20712
+ 20706 1
+ 51 25
= 20714 20715
spec 10440 5 10441
spec 20716 1 20717
subst 20708 10438 20702 20713 20718
= 20703 13
= 168 1
+ 5 51
spec 17641 51 17642
+ 17 51
= 1 20724
= 20724 1
s 8126
s 8128
= 20728 193
refl 20727
law 20730
subst 20729 8126 5 8373 20731
addS 5 0
law 20733
subst 20726 20727 6 20732 20734
refl 20722
law 20736
subst 20725 20722 6 20735 20737
subst 20721 20722 10436 20723 20738
refl 7
law 20740
subst 20720 6 10436 20739 20741
subst 20705 10437 20702 20719 20742
subst 20704 7 20702 20743 20741
+ 231 5
spec 10440 1 10441
spec 10439 5 20746
= 20700 42
= 6 1
+ 1 51
spec 15 1 2882
spec 14 51 20751
= 1 20722
= 20722 1
+ 1 0
s 20755
= 20727 193
add0 1
law 20758
refl 20756
law 20760
subst 20757 20755 1 20759 20761
addS 1 0
law 20763
subst 20754 20756 193 20762 20764
refl 20750
law 20766
subst 20753 20750 193 20765 20767
subst 20749 20750 231 20752 20768
refl 20697
law 20770
subst 20748 193 231 20769 20771
subst 20701 20745 20702 20747 20772
subst 20701 20702 7 20744 20773
subst 20701 7 17 2882 20774
mp 20698 20699 20775
intro 20776
mp 889 20696 20777
mp 1947 20778 2882
mp 7899 20692 20779
* 4816 5
s 20049
= 20781 20782
imp 20783 89
all 20784
imp 20785 89
imp 20786 89
all 20787
imp 20788 89
* 4473 1
* 4472 4472
* 4472 20791
s 20792
= 20790 20793
imp 20794 89
all 20795
= 231 4472
imp 20797 89
all 20798
imp 20799 89
spec 813 846 2882
spec 9425 263 9426
mp 9415 20802 9428
mp 16494 20803 2882
mp 20800 20801 20804
* 347 416
s 20806
* 20807 5
s 20034
= 20808 20809
imp 20810 89
all 20811
imp 20812 89
imp 20813 89
all 20814
imp 20815 89
* 386 17
* 386 4815
* 20817 20818
+ 20819 5
* 4816 20820
= 20821 20782
imp 20822 89
all 20823
imp 20824 89
* 256 4472
* 13482 20826
+ 20827 1
spec 20814 20828 2882
* 4473 20828
* 2343 20827
s 20831
= 20830 20832
spec 20823 20827 2882
= 20821 1
* 4473 20827
+ 20836 20790
* 4816 20819
+ 20838 20781
= 20839 1
+ 20836 20793
* 4815 4815
* 4815 20842
s 20843
+ 20838 20844
= 20845 1
* 963 20827
s 20847
+ 20836 20848
* 4517 20819
s 20850
+ 20838 20851
= 20852 1
+ 4473 963
* 20854 20827
s 20855
+ 4816 4517
* 20857 20819
s 20858
* 1 20819
s 20860
= 20859 20861
= 1 2532
= 2532 1
+ 256 168
* 20865 276
s 20866
+ 386 256
* 20868 624
s 20869
= 20870 1
+ 4472 963
s 20872
= 1 20857
+ 4816 1
+ 4815 1
s 20876
= 20875 20877
spec 11 4472 2882
spec 20878 963 20879
refl 20854
law 20881
subst 20874 20854 20873 20880 20882
= 20870 193
* 20868 1
+ 1017 770
= 20885 20886
+ 347 5
* 20888 1
+ 9554 59
= 20889 20890
all 20891
spec 80 256 2882
spec 20892 168 20893
spec 20887 276 20894
refl 20867
law 20896
subst 20884 20866 20872 20895 20897
subst 20871 20873 20854 20883 20898
s 9239
= 2532 20900
s 1636
= 1 20868
addS 256 17
law 20904
refl 20865
law 20906
subst 20903 20865 20902 20905 20907
= 347 193
+ 386 112
= 1 20910
refl 1636
law 20912
subst 20911 1636 127 2882 20913
refl 386
law 20915
subst 20909 127 1636 20914 20916
subst 18432 20902 20865 20908 20917
refl 2343
law 20919
subst 20901 386 20865 20918 20920
subst 20864 20867 20854 20899 20921
subst 20863 2343 20854 20922 20920
refl 20856
law 20924
subst 20862 20854 2343 20923 20925
+ 20836 20847
s 20927
+ 20838 20850
s 20929
= 20930 193
= 1 20858
* 20857 1
* 4816 1
* 4517 1
+ 20934 20935
= 20933 20936
+ 20807 5
* 20938 1
* 20807 1
+ 20940 59
= 20939 20941
all 20942
spec 80 4473 2882
spec 20943 963 20944
spec 20937 20827 20945
refl 20855
law 20947
subst 20932 20855 20927 20946 20948
refl 20928
law 20950
subst 20931 20927 20855 20949 20951
addS 20836 20847
law 20953
subst 20853 20928 20856 20952 20954
subst 20853 20856 20832 20926 20955
+ 20838 193
= 20845 20957
= 1 20850
= 20850 1
* 168 13482
* 276 20826
* 20961 20962
* 624 20818
* 1 20964
= 20965 20843
* 256 20817
= 1 20967
= 20967 1
* 256 324
* 386 14978
= 20971 1017
refl 20970
law 20973
subst 20972 324 276 2882 20974
+ 20486 11359
+ 8545 20976
+ 5 20977
= 1 20971
= 20971 1
+ 5 8545
* 19004 20981
* 18411 18865
= 20983 1
+ 20981 20976
+ 18865 1
+ 17 20193
= 20986 20987
spec 18184 8545 18185
spec 20988 20976 20989
* 51 20981
* 112 20981
+ 20991 20992
* 51 18865
* 127 18865
+ 20994 20995
= 20996 1
+ 20981 20992
+ 18865 20995
= 20999 20986
= 20995 1
+ 11359 20486
+ 1 11405
= 20165 21003
spec 15 11359 2882
spec 21004 20486 21005
* 112 8545
+ 148 21007
* 127 8547
+ 146 21009
= 21010 1
+ 11359 21007
+ 11405 21009
= 21013 20165
= 21009 1
* 5 815
* 17 13212
= 21017 70
refl 21016
law 21019
subst 21018 815 8547 19238 21020
* 11359 17
* 11405 1
* 17 11872
= 21023 21024
spec 8571 112 8572
spec 21025 17 21026
* 148 17
* 146 112
= 21029 8579
refl 21028
law 21031
subst 21030 148 11359 19570 21032
= 1 21029
* 146 1
* 127 70
= 21035 21036
spec 11857 5 11858
spec 21037 17 21038
subst 21034 21028 21007 21039 21032
subst 21015 21028 21022 21033 21040
subst 21015 21022 21016 21027 21041
subst 21015 21016 20486 21021 21042
refl 21012
law 21044
subst 21014 21007 20486 21043 21045
+ 1 21009
= 21010 21047
refl 21008
law 21049
subst 21048 148 11359 19570 21050
subst 21011 21012 21002 21046 21051
* 127 25
+ 146 11872
= 21053 21054
* 263 8
+ 8575 11909
= 21056 21057
all 21058
spec 74 112 2882
spec 21059 5 21060
spec 21055 8545 21061
subst 21001 21008 21002 21052 21062
subst 21001 21002 20976 21006 21063
refl 20998
law 21065
subst 21000 20992 20976 21064 21066
+ 1 20995
= 20996 21068
= 20994 1
* 51 8545
+ 237 21071
+ 4446 19615
= 21073 1
+ 5 21071
+ 17 19615
= 21076 25
spec 56 8545 2882
refl 21075
law 21079
subst 21077 21071 8545 21078 21080
+ 1 19615
= 21073 21082
refl 21072
law 21084
subst 21083 237 5 12194 21085
subst 21074 21075 20981 21081 21086
spec 19635 8545 19636
subst 21070 21072 20981 21087 21088
refl 20993
law 21090
subst 21069 20991 20981 21089 21091
subst 20997 20998 20985 21067 21092
spec 19730 20981 19731
subst 20984 20993 20985 21093 21094
subst 20984 20985 20978 20990 21095
* 19004 324
* 18411 14978
= 21098 19728
= 14978 1
* 20706 5
* 19004 17
= 21102 1
+ 237 69
+ 4446 815
= 21105 1
+ 5 69
+ 17 815
= 21108 25
refl 21107
law 21110
subst 21109 69 8545 8604 21111
= 21105 20511
refl 21104
law 21114
subst 21113 237 5 12194 21115
subst 21106 21107 20981 21112 21116
= 19709 19712
spec 10798 17 10799
spec 21118 5 21119
subst 21103 21104 20981 21117 21120
= 14978 12136
= 256 1
spec 16141 51 16142
= 1 19193
= 19193 1
= 19197 193
add0 17
law 21128
refl 20728
law 21130
subst 21127 8128 17 21129 21131
addS 17 0
law 21133
subst 21126 20728 168 21132 21134
refl 20724
law 21136
subst 21125 20724 168 21135 21137
subst 21123 20724 20706 21124 21138
refl 324
law 21140
subst 21122 168 20706 21139 21141
subst 21100 21101 20981 21121 21142
refl 21097
law 21144
subst 21099 324 20981 21143 21145
* 1 14978
= 20971 21147
subst 21148 256 19004 19210 20974
subst 20980 21097 20982 21146 21149
subst 20980 20982 20978 21096 21150
subst 20979 20970 20978 21151 20974
+ 5 11359
* 20706 21153
+ 17 11405
* 19004 21155
= 21156 1
+ 8545 20486
+ 21153 21158
+ 8547 20585
+ 21155 21160
= 21161 1
+ 11359 21158
+ 5 21163
+ 11405 21160
+ 17 21165
= 21166 25
= 21165 1
+ 8545 21002
+ 11405 20585
+ 8547 21170
= 21171 20193
refl 21169
law 21173
subst 21172 21002 20976 21006 21174
+ 11405 20193
+ 8547 20165
= 21176 21177
+ 11361 8
+ 11361 1
+ 5 21180
= 21179 21181
all 21182
spec 34 11359 2882
spec 21183 8545 21184
spec 21178 20486 21185
subst 21168 21169 20977 21175 21186
refl 21164
law 21188
subst 21167 21163 20977 21187 21189
+ 21155 1
+ 17 20165
= 21191 21192
spec 18184 11359 18185
spec 21193 21158 21194
subst 21162 21164 20978 21190 21195
* 51 21153
* 17 21153
+ 21197 21198
* 51 21155
* 112 21155
+ 21200 21201
= 21202 1
+ 21153 21198
+ 21155 21201
= 21205 21191
= 21201 1
+ 69 20621
* 112 11405
+ 815 21209
= 21210 1
+ 8545 20621
+ 8547 21209
= 21213 20193
= 21209 1
* 8545 112
spec 8613 112 8614
* 815 127
= 21218 11950
refl 20631
law 21220
subst 21219 69 8545 8604 21221
= 1 21218
spec 20529 112 20530
subst 21223 20631 20621 21224 21221
subst 21215 20631 21216 21222 21225
subst 21215 21216 20486 21217 21226
refl 21212
law 21228
subst 21214 20621 20486 21227 21229
+ 1 21209
= 21210 21231
refl 21208
law 21233
subst 21232 69 8545 8604 21234
subst 21211 21212 21158 21230 21235
* 112 25
+ 815 721
= 21237 21238
spec 19063 5 19064
spec 21239 11359 21240
subst 21207 21208 21158 21236 21241
refl 21204
law 21243
subst 21206 21198 21158 21242 21244
+ 1 21201
= 21202 21246
= 21200 1
+ 237 20290
* 51 11405
+ 4446 21250
= 21251 1
+ 5 20290
+ 17 21250
= 21254 25
spec 56 11359 2882
refl 21253
law 21257
subst 21255 20290 11359 21256 21258
+ 1 21250
= 21251 21260
refl 21249
law 21262
subst 21261 237 5 12194 21263
subst 21252 21253 21153 21259 21264
spec 19635 11359 19636
subst 21248 21249 21153 21265 21266
refl 21199
law 21268
subst 21247 21197 21153 21267 21269
subst 21203 21204 21159 21245 21270
spec 21118 21153 21119
subst 21157 21199 21159 21271 21272
subst 21157 21159 20978 21196 21273
* 20706 13482
* 19004 20817
= 21276 19709
= 20817 1
* 19004 5
* 18411 17
= 21280 1
+ 237 148
+ 4446 146
= 21283 1
+ 5 148
+ 17 146
= 21286 25
refl 21285
law 21288
subst 21287 148 11359 19570 21289
+ 1 146
= 21283 21291
refl 21282
law 21293
subst 21292 237 5 12194 21294
subst 21284 21285 21153 21290 21295
spec 19730 5 19731
subst 21281 21282 21153 21296 21297
= 20817 12136
refl 13482
law 21300
subst 21299 256 19004 19210 21301
subst 21278 21279 21153 21298 21302
refl 21275
law 21304
subst 21277 13482 21153 21303 21305
* 1 20817
= 20967 21307
refl 20961
law 21309
subst 21308 168 20706 21139 21310
subst 20969 21275 21154 21306 21311
subst 20969 21154 20978 21274 21312
subst 20969 20978 20970 21152 21313
subst 20969 20970 4472 20975 21314
subst 20968 20961 4472 21315 21310
* 4815 1
= 21317 20843
= 1 20964
= 20964 1
* 276 256
* 21321 4472
* 624 386
* 21323 4815
* 1 4815
= 21324 21325
spec 9253 256 9254
refl 21322
law 21328
subst 21326 21321 4472 21327 21329
= 1 21324
* 21323 1
* 624 1017
= 21332 21333
spec 9284 256 9285
spec 21334 4472 21335
subst 21331 21322 20962 21336 21329
subst 21320 21322 20791 21330 21337
refl 20962
law 21339
subst 21319 20962 20791 21338 21340
refl 20792
law 21342
subst 21318 20791 20962 21341 21343
subst 20966 4472 20961 21316 21344
* 20817 1
* 4517 21346
* 20967 8527
= 21347 21348
* 3067 59
* 1014 12409
= 21350 21351
all 21352
* 10711 59
* 1557 70
= 21354 21355
all 21356
all 21357
spec 821 168 2882
spec 21358 276 21359
spec 21353 13482 21360
spec 21349 20826 21361
subst 20960 20963 20792 21345 21362
refl 20847
law 21364
subst 20959 20847 20792 21363 21365
refl 20841
law 21367
subst 20958 20792 20847 21366 21368
subst 20846 20849 20832 20956 21369
+ 20838 1
= 20839 21371
refl 20837
law 21373
subst 21372 20790 20793 2882 21374
subst 20840 20841 20832 21370 21375
+ 20819 1
* 4816 21377
+ 20838 20934
= 21378 21379
* 20807 8
+ 20808 20940
= 21381 21382
all 21383
spec 74 4473 2882
spec 21384 20827 21385
spec 21380 1 21386
subst 20835 20837 20832 21376 21387
mp 20833 20834 21388
intro 21389
mp 20825 20829 21390
intro 21391
mp 20816 2882 21392
intro 21393
gen 21394
mp 20796 20805 21395
intro 21396
dne 21397
mp 20789 2882 21398
intro 21399
gen 21400
mp 20689 20780 21401
intro 21402
dne 21403
mp 20686 2882 21404
intro 21405
gen 21406
mp 844 2882 21407
intro 21408
dne 21409
intro 21410
intro 21411
intro 21412
intro 21413
gen 21414
gen 21415
gen 21416
gen 21417
mp 867 20676 21418
intro 21419
* 13212 69
= 21421 1
* 112 83
* 112 69
* 127 21424
= 21425 1
* 112 12092
* 146 148
= 1 21428
spec 21037 70 21038
refl 817
law 21431
subst 21429 817 21427 21430 21432
= 21425 11872
= 21424 1
* 17 148
= 1 21436
= 21436 1
= 21436 70
refl 12092
law 21440
subst 21439 70 12136 20242 21441
subst 21438 20619 20482 20640 21442
subst 21437 12092 20482 21443 21441
* 17 64
= 21007 1
* 1 69
= 21016 59
refl 21447
law 21449
subst 21448 69 8545 8604 21450
* 12136 5
spec 20236 5 20237
* 70 5
= 21028 12136
refl 21454
law 21456
subst 21455 70 12136 20242 21457
= 1 21028
spec 8570 5 20247
subst 21459 21454 21445 21460 21457
subst 21446 21454 21452 21458 21461
subst 21446 21452 21447 21453 21462
subst 21446 21447 20482 21451 21463
= 21424 721
refl 83
law 21466
subst 21465 59 64 12139 21467
subst 21435 21445 20482 21464 21468
subst 21435 20482 12092 21444 21469
refl 21423
law 21471
subst 21434 83 12092 21470 21472
subst 21426 21427 817 21433 21473
spec 19546 59 19547
subst 21422 21423 817 21474 21475
gen 21476
gen 21477
gen 21478
gen 21479
mp 822 21420 21480
intro 21481
spec 804 1 2882
mp 712 21483 2882
* 17 20131
s 21485
= 1584 21486
imp 21487 89
all 21488
imp 21489 89
s 59
* 6 21491
= 21492 808
spec 21488 21491 2882
s 64
* 193 21495
* 1 1
* 1 21497
s 21498
= 21496 21499
subst 7667 5 193 2882 7928
* 6 5
s 21502
* 15397 21503
= 21504 1
+ 21497 21498
+ 21497 21506
+ 21497 21507
+ 1 21508
+ 1 21509
+ 1 21510
+ 51 21511
+ 51 21512
* 193 193
* 193 21514
s 21515
* 6 6
* 6 21517
s 21518
= 1 21519
= 21519 1
+ 21512 51
+ 806 807
+ 806 21523
+ 806 21524
+ 5 21525
+ 5 21526
+ 5 21527
+ 51 21528
+ 21529 51
= 21530 1
+ 21511 51
+ 51 21532
+ 21528 51
+ 51 21534
= 21535 231
= 21534 1
+ 51 21510
+ 1 21538
spec 19665 21510 19667
+ 21510 51
+ 1 21541
+ 21527 51
+ 5 21543
= 21544 8
= 21543 1
+ 51 21509
+ 1 21547
spec 19665 21509 19667
+ 21509 51
+ 1 21550
+ 21526 51
+ 5 21552
= 21553 8
= 21552 1
+ 51 21508
+ 1 21556
spec 19665 21508 19667
+ 21508 51
+ 1 21559
+ 21525 51
+ 5 21561
= 21562 8
= 21561 1
+ 51 21507
+ 21497 21565
+ 806 231
+ 806 1
+ 51 21568
= 21567 21569
+ 20131 8
+ 20131 1
+ 5 21572
= 21571 21573
all 21574
spec 34 21497 2882
spec 21575 51 21576
spec 21570 21507 21577
+ 21507 51
+ 21497 21579
+ 21524 51
+ 806 21581
= 21582 21568
= 21581 1
+ 51 21506
+ 21497 21585
spec 21570 21506 21577
+ 21506 51
+ 21497 21588
+ 21523 51
+ 806 21590
= 21591 21568
= 21590 1
+ 51 21498
+ 21497 21594
spec 21570 21498 21577
+ 21498 51
+ 21497 21597
+ 807 51
+ 806 21599
= 21600 21568
+ 807 1
+ 1 807
= 21602 21603
spec 15 21498 2882
spec 21604 51 21605
refl 21598
law 21607
subst 21601 21597 21594 21606 21608
+ 21523 1
+ 806 21602
= 21610 21611
+ 20131 5
+ 21613 1
= 21614 21571
all 21615
spec 23 21497 2882
spec 21616 21498 21617
spec 21612 51 21618
subst 21593 21598 21595 21609 21619
subst 21593 21595 21585 21596 21620
refl 21589
law 21622
subst 21592 21588 21585 21621 21623
+ 21524 1
+ 806 21610
= 21625 21626
spec 21616 21506 21617
spec 21627 51 21628
subst 21584 21589 21586 21624 21629
subst 21584 21586 21565 21587 21630
refl 21580
law 21632
subst 21583 21579 21565 21631 21633
+ 21525 1
+ 806 21625
= 21635 21636
spec 21616 21507 21617
spec 21637 51 21638
subst 21564 21580 21566 21634 21639
subst 21564 21566 21556 21578 21640
refl 21560
law 21642
subst 21563 21559 21556 21641 21643
+ 21526 1
+ 5 21635
= 21645 21646
spec 22 21508 18225
spec 21647 51 21648
subst 21555 21560 21557 21644 21649
subst 21555 21557 21547 21558 21650
refl 21551
law 21652
subst 21554 21550 21547 21651 21653
+ 21527 1
+ 5 21645
= 21655 21656
spec 22 21509 18225
spec 21657 51 21658
subst 21546 21551 21548 21654 21659
subst 21546 21548 21538 21549 21660
refl 21542
law 21662
subst 21545 21541 21538 21661 21663
+ 21528 1
+ 5 21655
= 21665 21666
spec 22 21510 18225
spec 21667 51 21668
subst 21537 21542 21539 21664 21669
subst 21537 21539 21512 21540 21670
refl 21533
law 21672
subst 21536 21532 21512 21671 21673
+ 21529 1
+ 51 21665
= 21675 21676
spec 10440 21511 10441
spec 21677 51 21678
subst 21531 21533 21513 21674 21679
s 21512
= 1 21530
+ 21512 0
s 21683
+ 21529 0
s 21685
= 21686 193
add0 21512
law 21688
refl 21684
law 21690
subst 21687 21683 21512 21689 21691
addS 21512 0
law 21693
subst 21531 21684 21681 21692 21694
refl 21522
law 21696
subst 21682 21522 21681 21695 21697
= 21519 193
= 21518 1
+ 1 21497
+ 1 21701
+ 51 21702
* 231 21703
+ 5 806
+ 5 21705
+ 51 21706
* 10436 21707
= 21708 1
+ 1 21507
+ 21703 21710
+ 5 21524
+ 21707 21712
= 21713 1
+ 21702 21710
+ 51 21715
+ 21706 21712
+ 51 21717
= 21718 231
= 21717 1
+ 21701 21710
+ 1 21721
+ 21705 21712
+ 5 21723
= 21724 8
= 21723 1
+ 21497 21710
+ 1 21727
+ 806 21712
+ 5 21729
= 21730 8
+ 806 8
+ 5 21568
= 21732 21733
spec 21575 1 21576
spec 21734 21507 21735
refl 21728
law 21737
subst 21731 21727 21509 21736 21738
+ 21705 1
= 21740 21733
spec 22 21497 18225
spec 21741 21710 21742
subst 21726 21728 21510 21739 21743
refl 21722
law 21745
subst 21725 21721 21510 21744 21746
+ 21706 1
+ 5 21740
= 21748 21749
spec 22 21701 18225
spec 21750 21710 21751
subst 21720 21722 21511 21747 21752
refl 21716
law 21754
subst 21719 21715 21511 21753 21755
+ 21707 1
+ 51 21748
= 21757 21758
spec 10440 21702 10441
spec 21759 21710 21760
subst 21714 21716 21512 21756 21761
* 51 21703
* 1 21703
+ 21763 21764
* 51 21707
* 5 21707
+ 21766 21767
= 21768 1
+ 21703 21764
+ 21707 21767
= 21771 21757
= 21767 1
* 1 21702
+ 52 21774
* 5 21706
+ 8378 21776
= 21777 1
+ 1 21774
+ 5 21776
= 21780 8
= 21776 1
* 1 21701
+ 21497 21783
* 5 21705
+ 806 21785
= 21786 21568
* 5 8
+ 806 59
= 21788 21789
spec 73 1 18324
spec 21790 21497 21791
refl 21784
law 21793
subst 21787 21783 21506 21792 21794
spec 21790 21701 21791
subst 21782 21784 21507 21795 21796
refl 21779
law 21798
subst 21781 21774 21507 21797 21799
+ 1 21776
= 21777 21801
refl 21775
law 21803
subst 21802 52 1 8381 21804
subst 21778 21779 21710 21800 21805
spec 18338 21702 18339
subst 21773 21775 21710 21806 21807
refl 21770
law 21809
subst 21772 21764 21710 21808 21810
+ 1 21767
= 21768 21812
= 21766 1
* 51 21702
+ 20287 21815
* 51 21706
+ 20287 21817
= 21818 1
+ 51 21815
+ 51 21817
= 21821 231
= 21817 1
* 51 21701
+ 55 21824
* 51 21705
+ 237 21826
= 21827 1
+ 1 21824
+ 5 21826
= 21830 8
= 21826 1
* 51 21497
+ 55 21833
* 51 806
+ 237 21835
= 21836 1
+ 1 21833
+ 5 21835
= 21839 8
spec 56 21497 2882
refl 21838
law 21842
subst 21840 21833 21497 21841 21843
+ 1 21835
= 21836 21845
refl 21834
law 21847
subst 21846 55 1 12575 21848
subst 21837 21838 21701 21844 21849
spec 12027 1 12028
spec 12026 21497 21851
subst 21832 21834 21701 21850 21852
refl 21829
law 21854
subst 21831 21824 21701 21853 21855
+ 1 21826
= 21827 21857
refl 21825
law 21859
subst 21858 55 1 12575 21860
subst 21828 21829 21702 21856 21861
spec 12026 21701 21851
subst 21823 21825 21702 21862 21863
refl 21820
law 21865
subst 21822 21815 21702 21864 21866
+ 1 21817
= 21818 21868
refl 21816
law 21870
subst 21869 20287 51 20302 21871
subst 21819 21820 21703 21867 21872
spec 20309 21702 20310
subst 21814 21816 21703 21873 21874
refl 21765
law 21876
subst 21813 21763 21703 21875 21877
subst 21769 21770 21711 21811 21878
spec 10798 1 10799
spec 10797 21703 21880
subst 21709 21765 21711 21879 21881
subst 21709 21711 21512 21762 21882
* 231 21514
* 10436 21517
= 21885 10795
= 21517 1
* 231 231
* 10436 10436
= 21889 1
+ 231 21701
spec 10439 21701 20746
* 1 231
+ 20307 21893
* 51 10436
* 5 10436
+ 21895 21896
= 21897 1
+ 231 21893
+ 10436 21896
= 21900 10437
= 21896 1
+ 52 21497
+ 8378 806
+ 1 806
= 21904 21905
refl 21903
law 21907
subst 21906 52 1 8381 21908
spec 18338 1 18339
subst 21902 21903 21701 21909 21910
refl 21899
law 21912
subst 21901 21893 21701 21911 21913
+ 1 21896
= 21897 21915
= 21895 1
+ 20287 237
= 21918 1
+ 51 55
+ 51 237
= 21921 231
refl 21920
law 21923
subst 21922 55 1 12575 21924
+ 1 237
= 21918 21926
refl 20308
law 21928
subst 21927 20287 51 20302 21929
subst 21919 21920 231 21925 21930
spec 20309 1 20310
subst 21917 20308 231 21931 21932
refl 21894
law 21934
subst 21916 20307 231 21933 21935
subst 21898 21899 21891 21914 21936
spec 10797 231 21880
subst 21890 21894 21891 21937 21938
subst 21890 21891 21703 21892 21939
* 231 193
* 10436 6
= 21942 10795
refl 21941
law 21944
subst 21943 193 231 20769 21945
* 1 6
= 21517 21947
refl 21514
law 21949
subst 21948 193 231 20769 21950
subst 21887 21941 21888 21946 21951
subst 21887 21888 21703 21940 21952
refl 21884
law 21954
subst 21886 21514 21703 21953 21955
* 1 21517
= 21518 21957
refl 21515
law 21959
subst 21958 193 231 20769 21960
subst 21700 21884 21704 21956 21961
subst 21700 21704 21512 21883 21962
refl 21516
law 21964
subst 21699 21515 21512 21963 21965
subst 21521 21681 21522 21698 21966
subst 21521 21522 21513 21680 21967
subst 21520 21516 21513 21968 21965
+ 51 231
+ 51 21701
* 21970 21971
+ 51 10436
+ 51 21705
* 21973 21974
= 21975 1
+ 1 21710
+ 51 21977
+ 21971 21978
+ 5 21712
+ 51 21980
+ 21974 21981
= 21982 1
+ 21701 21978
+ 51 21984
+ 21705 21981
+ 51 21986
= 21987 231
= 21986 1
+ 21497 21978
+ 1 21990
+ 806 21981
+ 5 21992
= 21993 8
= 21992 1
+ 21497 21977
+ 51 21996
+ 806 21980
+ 51 21998
= 21999 231
= 21998 1
spec 21734 21710 21735
subst 22001 21728 21510 21739 22002
refl 21997
law 22004
subst 22000 21996 21510 22003 22005
spec 21570 21977 21577
subst 21995 21997 21538 22006 22007
refl 21991
law 22009
subst 21994 21990 21538 22008 22010
spec 21741 21978 21742
subst 21989 21991 21539 22011 22012
subst 21989 21539 21512 21540 22013
refl 21985
law 22015
subst 21988 21984 21512 22014 22016
+ 21974 1
+ 51 21740
= 22018 22019
spec 10440 21701 10441
spec 22020 21978 22021
subst 21983 21985 21513 22017 22022
* 51 21971
* 231 21971
+ 22024 22025
* 51 21974
* 10436 21974
+ 22027 22028
= 22029 1
+ 21971 22025
+ 21974 22028
= 22032 22018
= 22028 1
+ 1 21506
+ 21971 22035
+ 5 21523
+ 21974 22037
= 22038 1
+ 21701 22035
+ 51 22040
+ 21705 22037
+ 51 22042
= 22043 231
= 22042 1
+ 21497 22035
+ 1 22046
+ 806 22037
+ 5 22048
= 22049 8
spec 21734 21506 21735
refl 22047
law 22052
subst 22050 22046 21710 22051 22053
spec 21741 22035 21742
subst 22045 22047 21977 22054 22055
refl 22041
law 22057
subst 22044 22040 21977 22056 22058
spec 22020 22035 22021
subst 22039 22041 21978 22059 22060
* 1 21971
+ 22024 22062
* 5 21974
+ 22027 22064
= 22065 1
+ 21971 22062
+ 21974 22064
= 22068 22018
= 22064 1
+ 52 21783
+ 8378 21785
= 22072 1
+ 1 21783
+ 5 21785
= 22075 8
refl 22074
law 22077
subst 22076 21783 21506 21792 22078
+ 1 21785
= 22072 22080
refl 22071
law 22082
subst 22081 52 1 8381 22083
subst 22073 22074 22035 22079 22084
spec 18338 21701 18339
subst 22070 22071 22035 22085 22086
refl 22067
law 22088
subst 22069 22062 22035 22087 22089
+ 1 22064
= 22065 22091
= 22027 1
+ 20287 21824
+ 20287 21826
= 22095 1
+ 51 21824
+ 51 21826
= 22098 231
refl 22097
law 22100
subst 22099 21824 21701 21853 22101
= 22095 21857
refl 22094
law 22104
subst 22103 20287 51 20302 22105
subst 22096 22097 21971 22102 22106
spec 20309 21701 20310
subst 22093 22094 21971 22107 22108
refl 22063
law 22110
subst 22092 22024 21971 22109 22111
subst 22066 22067 22036 22090 22112
spec 10797 21971 21880
subst 22034 22063 22036 22113 22114
subst 22034 22036 21978 22061 22115
refl 22031
law 22117
subst 22033 22025 21978 22116 22118
+ 1 22028
= 22029 22120
refl 22026
law 22122
subst 22121 22024 21971 22109 22123
subst 22030 22031 21979 22119 22124
* 21973 1
+ 55 10795
= 22126 22127
spec 10798 231 10799
spec 22128 21971 22129
subst 21976 22026 21979 22125 22130
subst 21976 21979 21513 22023 22131
* 193 1
s 22133
* 21970 22134
* 21973 21503
= 22136 22126
= 21503 1
+ 21701 51
+ 21705 51
= 22140 1
+ 51 21497
+ 1 22142
spec 19665 21497 19667
+ 21497 51
+ 1 22145
+ 806 51
+ 5 22147
= 22148 8
= 21568 21905
spec 15 21497 2882
spec 22150 51 22151
refl 22146
law 22153
subst 22149 22145 22142 22152 22154
spec 21741 51 21742
subst 22141 22146 22143 22155 22156
subst 22141 22143 21971 22144 22157
s 21701
= 1 22140
+ 21701 0
s 22161
+ 21705 0
s 22163
= 22164 193
add0 21701
law 22166
refl 22162
law 22168
subst 22165 22161 21701 22167 22169
addS 21701 0
law 22171
subst 22141 22162 22159 22170 22172
refl 22139
law 22174
subst 22160 22139 22159 22173 22175
= 21503 193
= 21502 1
* 231 1
* 10436 5
= 22180 1
+ 55 21497
+ 237 806
= 22183 21905
refl 22182
law 22185
subst 22184 55 1 12575 22186
spec 10797 1 21880
subst 22181 22182 21701 22187 22188
= 21502 64
refl 22133
law 22191
subst 22190 193 231 20769 22192
subst 22178 22179 21701 22189 22193
refl 22134
law 22195
subst 22177 22133 21701 22194 22196
subst 22138 22159 22139 22176 22197
subst 22138 22139 21971 22158 22198
refl 22135
law 22200
subst 22137 22134 21971 22199 22201
* 1 21503
= 21504 22203
s 193
= 15397 1
+ 231 51
+ 10436 51
= 22208 1
+ 51 20750
+ 51 20722
= 22211 231
refl 22210
law 22213
subst 22212 20750 231 20752 22214
spec 10439 51 20746
subst 22209 22210 21970 22215 22216
s 231
= 1 22208
+ 231 0
s 22220
+ 10436 0
s 22222
= 22223 193
add0 231
law 22225
refl 22221
law 22227
subst 22224 22220 231 22226 22228
addS 231 0
law 22230
subst 22209 22221 22218 22229 22231
refl 22207
law 22233
subst 22219 22207 22218 22232 22234
= 15397 193
refl 22205
law 22237
subst 22236 193 231 20769 22238
subst 22206 22218 22207 22235 22239
subst 22206 22207 21970 22217 22240
* 22205 22134
refl 22242
law 22243
subst 22204 22205 21970 22241 22244
subst 21505 22135 21972 22202 22245
subst 21505 21972 21513 22132 22246
subst 21505 21513 21516 21969 22247
subst 21500 193 5 21501 22248
mp 21493 21494 22249
intro 22250
mp 21490 2882 22251
intro 22252
gen 22253
mp 196 21484 22254
intro 22255
dne 22256
intro 22257
gen 22258
mp 814 21482 22259
intro 22260
spec 8436 1 8437
mp 712 22262 2882
mp 5899 22263 6134
intro 22264
mp 192 6146 22265
intro 22266
gen 22267
mp 805 22261 22268
intro 22269
imp 792 89
all 22271
= 16960 17
imp 22273 89
all 22274
imp 22275 89
imp 22276 89
imp 1062 22277
imp 22278 89
imp 22279 89
all 22280
imp 22281 89
* 193 5
spec 782 22283 2882
spec 22282 17 22284
imp 1070 89
all 22286
imp 22287 89
spec 22286 1 2882
imp 16967 1070
* 847 1
+ 22291 5
= 22292 276
imp 22293 89
all 22294
imp 22295 89
imp 22296 89
imp 4115 22297
imp 22298 89
imp 22299 4124
all 22300
= 785 624
imp 22302 89
all 22303
imp 22304 89
imp 22305 89
imp 314 22306
imp 22307 89
= 624 316
imp 22309 89
all 22310
imp 22311 89
imp 22312 89
imp 314 22313
imp 22314 89
imp 22308 22315
all 22316
all 22317
spec 796 112 2882
spec 22318 17 22319
spec 22301 5 22320
spec 22290 1 22321
mp 792 22322 2882
mp 323 22289 22323
intro 22324
mp 22288 2882 22325
intro 22326
gen 22327
mp 22272 22285 22328
intro 22329
dne 22330
gen 22331
gen 22332
gen 22333
mp 803 22270 22334
intro 22335
mp 791 2882 17083
intro 22337
dne 22338
mp 314 2882 22339
mp 789 2882 2882
intro 22341
intro 22342
mp 791 2882 22343
intro 22344
dne 22345
spec 267 1 2882
= 1 17096
subst 22348 785 127 2882 17104
subst 13445 785 316 17105 22349
mp 317 22347 22350
intro 22351
mp 269 2882 22352
intro 22353
gen 22354
mp 788 22346 22355
intro 22356
dne 22357
mp 320 22340 22358
intro 22359
intro 22360
gen 22361
gen 22362
gen 22363
gen 22364
mp 797 22336 22365
intro 22366
= 771 168
imp 22368 89
all 22369
imp 22370 89
imp 22371 89
imp 769 22372
imp 22373 89
imp 22374 89
all 22375
imp 22376 89
imp 781 22377
all 22378
= 7 168
imp 22380 89
all 22381
imp 22382 89
+ 1584 5
= 22384 0
imp 22385 89
all 22386
imp 22387 89
imp 22388 89
imp 22383 22389
imp 22390 89
imp 22391 89
all 22392
imp 22393 89
ind 781
+ 58 0
= 22396 0
imp 22397 89
all 22398
imp 22399 89
imp 22400 89
imp 235 22401
imp 22402 89
spec 22392 0 2882
mp 235 2882 20691
* 193 0
+ 22406 0
= 22407 0
spec 22398 0 2882
* 6 0
+ 22410 0
= 22411 1
mul0 193
law 22413
add0 22406
law 22415
subst 22412 22406 0 22414 22416
mp 22408 22409 22417
intro 22418
mp 22400 22405 22419
intro 22420
mp 22403 22404 22421
intro 22422
mp 22394 22395 22423
+ 1017 5
= 22425 256
imp 22426 89
all 22427
imp 22428 89
imp 22429 89
imp 7942 22430
imp 22431 89
imp 22432 89
all 22433
imp 22434 89
mp 775 2882 2882
intro 22436
intro 22437
mp 777 2882 22438
intro 22439
dne 22440
+ 9554 5
= 22442 386
imp 22443 89
all 22444
imp 22445 89
imp 22446 89
imp 2734 22447
imp 22448 89
imp 22449 89
all 22450
imp 22451 89
= 6 256
imp 22453 89
= 6924 386
imp 22455 89
all 22456
imp 22457 89
+ 1017 168
= 22459 256
imp 22460 89
all 22461
imp 22462 89
imp 22463 89
imp 22458 22464
imp 22465 89
spec 22450 6 2882
imp 20721 89
imp 22468 6987
imp 14033 22469
spec 210 6 2882
spec 22470 256 22471
mp 16343 22472 2882
mp 22454 22473 2882
mp 22458 2882 22474
+ 770 6
= 22476 168
spec 22461 1 2882
+ 1014 168
= 22479 1
s 771
s 17126
= 22482 193
refl 22481
law 22484
subst 22483 771 17 2882 22485
addS 770 5
law 22487
subst 22480 22481 168 22486 22488
mp 22477 22478 22489
intro 22490
mp 22463 22475 22491
intro 22492
mp 22466 22467 22493
intro 22494
mp 22452 2882 22495
intro 22496
+ 1017 0
= 22498 256
imp 22499 89
all 22500
imp 22501 89
imp 22502 89
imp 9419 22503
imp 22504 89
spec 22450 0 2882
spec 235 112 2882
mp 9419 2882 22507
* 256 193
+ 22509 0
= 22510 168
spec 22500 193 2882
+ 17529 0
= 22513 1
+ 770 256
= 17374 1
+ 64 1
+ 64 168
= 22517 22518
= 1 386
= 1 168
refl 6
law 22522
subst 22521 6 256 2882 22523
refl 256
law 22525
subst 22520 256 6 22524 22526
+ 58 6
refl 22528
law 22529
subst 22519 6 256 22527 22530
subst 22516 22476 168 22489 22531
mulS 256 1
law 22533
add0 22509
law 22535
subst 22514 22509 22515 22534 22536
subst 22514 22515 168 22532 22537
mp 22511 22512 22538
intro 22539
mp 22502 22508 22540
intro 22541
mp 22505 22506 22542
intro 22543
mp 22452 2882 22544
intro 22545
mp 22454 22497 22546
intro 22547
dne 22548
mp 22452 2882 22549
intro 22550
gen 22551
mp 774 22441 22552
intro 22553
dne 22554
intro 22555
mp 777 2882 17265
intro 22557
dne 22558
mp 769 22556 22559
mp 22435 2882 22560
intro 22561
gen 22562
mp 780 2882 22563
intro 22564
dne 22565
intro 22566
gen 22567
mp 22379 22424 22568
gen 22569
mp 783 22367 22570
intro 22571
imp 6992 751
imp 712 22573
all 22574
imp 22575 755
imp 22576 89
imp 22577 89
imp 712 22578
imp 22579 89
imp 22580 89
all 22581
imp 22582 89
imp 763 22583
all 22584
imp 6068 751
imp 712 22586
all 22587
imp 22588 200
imp 22589 89
imp 22590 89
imp 712 22591
imp 22592 89
imp 22593 89
all 22594
imp 22595 89
ind 763
= 59 168
imp 22598 89
all 22599
imp 22600 89
imp 6068 22601
imp 712 22602
all 22603
imp 102 89
imp 22604 22605
imp 22606 89
imp 22607 89
imp 235 22608
imp 22609 89
spec 22594 193 2882
= 231 0
imp 22612 89
all 22613
imp 22614 89
spec 181 0 2882
imp 108 712
imp 708 22617
all 22618
spec 125 51 2882
spec 22619 1 22620
spec 22618 0 22621
mp 712 22622 2882
mp 6068 22623 2882
mp 22615 22616 22624
intro 22625
dne 22626
intro 22627
intro 22628
gen 22629
mp 22604 2882 22630
mp 102 22631 16942
intro 22632
mp 22607 22405 22633
intro 22634
mp 22610 22611 22635
intro 22636
mp 22596 22597 22637
= 8 386
imp 22639 89
all 22640
imp 22641 89
imp 22642 751
imp 712 22643
all 22644
imp 1081 89
imp 22645 22646
imp 22647 89
imp 22648 89
imp 712 22649
imp 22650 89
imp 22651 89
all 22652
imp 22653 89
* 5 168
= 231 22655
imp 22656 89
all 22657
imp 22658 89
* 17 256
= 59 22660
imp 22661 89
all 22662
imp 22663 89
imp 6992 22664
imp 712 22665
all 22666
= 113 22655
imp 22668 89
all 22669
imp 22670 89
imp 22671 89
imp 22667 22672
imp 22673 89
imp 22674 89
imp 22659 22675
imp 22676 89
spec 22652 21947 2882
= 231 168
imp 22679 89
all 22680
imp 22681 89
spec 719 1 2882
spec 718 6 22683
mp 712 22684 2882
spec 235 5 2882
mp 22682 22685 22686
mp 22659 2882 22687
imp 22521 89
= 70 112
imp 22690 89
all 22691
imp 22692 89
= 70 148
imp 22694 89
all 22695
imp 22696 89
imp 22693 22697
spec 732 1 2882
spec 731 5 22699
spec 22698 168 22700
imp 830 882
imp 712 22702
spec 22703 1 2882
mp 712 22704 2882
spec 734 17 4970
spec 209 168 4968
mp 6992 22707 2882
mp 22689 22708 2882
mp 769 22706 22709
mp 747 22705 22710
mp 751 22701 22711
mp 22664 2882 22712
intro 22713
= 64 22655
spec 22662 5 2882
= 12136 22660
subst 5018 1 168 2882 5020
* 1 256
= 770 22719
spec 66 168 2882
spec 22720 5 22721
subst 22717 168 1 22718 22722
mp 22715 22716 22723
intro 22724
mp 22664 2882 22725
intro 22726
mp 22689 22714 22727
intro 22728
dne 22729
intro 22730
intro 22731
gen 22732
mp 22667 2882 22733
= 8 22655
imp 22735 89
all 22736
imp 22737 89
spec 16133 1 16134
spec 17769 21947 22739
mp 121 22740 2882
spec 742 1 2882
spec 741 6 22742
mp 22682 22743 22686
mp 22738 22741 22744
mp 22671 22734 22745
intro 22746
mp 22674 22688 22747
intro 22748
mp 22677 22678 22749
intro 22750
intro 22751
mp 121 2882 2882
intro 22753
intro 22754
mp 756 2882 22755
intro 22756
dne 22757
mp 121 22752 22758
intro 22759
mp 754 2882 2882
intro 22761
intro 22762
mp 756 2882 22763
intro 22764
dne 22765
mp 754 22760 22766
intro 22767
mp 757 2882 2882
intro 22769
intro 22770
mp 759 2882 22771
intro 22772
dne 22773
mp 757 22768 22774
intro 22775
mp 759 2882 16304
intro 22777
dne 22778
mp 712 22776 22779
intro 22780
mp 760 22781 2882
mp 22654 2882 22782
intro 22783
gen 22784
mp 762 2882 22785
intro 22786
dne 22787
intro 22788
gen 22789
mp 22585 22638 22790
gen 22791
mp 765 22572 22792
intro 22793
+ 18278 1
= 22795 69
imp 22796 89
all 22797
imp 22798 89
= 25 18278
imp 22800 89
all 22801
imp 22802 89
= 113 19049
imp 22804 89
all 22805
imp 22806 89
+ 19049 1
= 22808 5
imp 22809 89
all 22810
imp 22811 89
imp 22812 121
imp 22807 22813
spec 17770 8378 17771
spec 22814 59 22815
= 5 8378
spec 17622 8378 17623
= 1 18278
refl 8378
law 22820
subst 22819 8378 5 18296 22821
mp 22817 22818 22822
mp 22803 22816 22823
= 22808 148
imp 22825 89
all 22826
imp 22827 89
imp 712 22828
imp 7676 22829
= 147 19060
imp 22831 89
all 22832
imp 22833 89
imp 108 22834
imp 7732 22835
all 22836
= 2247 112
imp 22838 89
all 22839
imp 22840 89
+ 8550 1
= 22842 148
imp 22843 89
all 22844
imp 22845 89
imp 108 22846
imp 22841 22847
all 22848
all 22849
spec 157 5 2882
spec 22850 5 22851
spec 22837 51 22852
spec 22830 1 22853
mp 8098 22854 16337
mp 712 22855 2882
mp 22799 22824 22856
intro 22857
gen 22858
gen 22859
mp 743 22794 22860
intro 22861
+ 20724 1
= 22863 20722
imp 22864 89
all 22865
imp 22866 89
= 10870 18
imp 22868 89
all 22869
imp 22870 89
imp 22871 17767
all 22872
spec 166 5 2882
spec 22873 1 22874
spec 164 51 22875
= 169 20722
imp 22877 89
all 22878
imp 22879 89
= 22863 168
imp 22881 89
all 22882
imp 22883 89
+ 19193 1
= 22885 256
imp 22886 89
all 22887
imp 22888 89
= 22885 5
imp 22890 89
all 22891
imp 22892 89
imp 14033 22893
imp 22889 22894
+ 18433 1
= 22896 17
imp 22897 89
all 22898
imp 22899 89
= 22896 5
imp 22901 89
all 22902
imp 22903 89
imp 108 22904
imp 22900 22905
all 22906
spec 125 20722 2882
spec 22907 6 22908
spec 22895 20750 22909
= 20722 6
imp 20726 22893
spec 110 20722 2882
spec 22912 6 22913
subst 22521 6 10436 20739 22523
subst 20726 10436 6 22915 20723
mp 22911 22914 22916
mp 22884 22910 22917
= 7 20722
imp 22919 89
all 22920
imp 22921 89
= 424 168
imp 22923 89
all 22924
imp 22925 89
imp 186 14033
imp 22926 22927
spec 14038 193 14039
spec 22928 20750 22929
mp 173 22930 2882
= 193 20750
imp 20749 186
spec 110 193 2882
spec 22933 20750 22934
subst 20753 20750 231 20752 20767
subst 20749 231 20750 22936 20769
mp 22932 22935 22937
mp 22922 22931 22938
mp 22880 22918 22939
mp 22867 22876 22940
intro 22941
gen 22942
gen 22943
mp 736 22862 22944
intro 22945
= 11872 815
imp 22947 89
all 22948
imp 22949 89
* 112 64
= 22951 69
spec 22948 64 2882
* 127 8545
= 22954 1
* 721 5
* 19060 17
= 22957 12136
refl 22956
law 22959
subst 22958 721 17 2882 22960
= 1 22957
spec 11857 1 11858
spec 19095 5 22963
subst 22962 22956 22951 22964 22960
subst 22955 22956 69 22961 22965
mp 22952 22953 22966
intro 22967
mp 22950 2882 22968
intro 22969
gen 22970
mp 724 2882 22971
intro 22972
dne 22973
intro 22974
gen 22975
gen 22976
gen 22977
mp 733 22946 22978
intro 22979
+ 20287 1
= 22981 69
imp 22982 89
all 22983
imp 22984 89
= 231 20287
imp 22986 89
all 22987
imp 22988 89
= 22981 5
imp 22990 89
all 22991
imp 22992 89
imp 22993 712
imp 22989 22994
spec 22619 20287 22620
spec 22995 59 22996
= 51 20287
= 51 1
imp 22999 712
spec 110 51 2882
spec 23000 20287 23001
= 1 20287
refl 20287
law 23004
subst 23003 20287 51 20302 23005
mp 22998 23002 23006
mp 22989 22997 23007
= 22981 148
imp 23009 89
all 23010
imp 23011 89
imp 712 23012
imp 944 23013
= 17827 19060
imp 23015 89
all 23016
imp 23017 89
imp 108 23018
imp 826 23019
all 23020
spec 17842 5 17843
spec 23021 51 23022
spec 23014 1 23023
mp 708 23024 2882
mp 712 23025 2882
mp 22985 23008 23026
intro 23027
intro 23028
gen 23029
gen 23030
mp 720 22980 23031
intro 23032
= 51 296
imp 23034 89
all 23035
imp 23036 89
imp 23037 89
imp 295 23038
imp 23039 89
= 51 316
imp 23041 89
all 23042
imp 23043 89
imp 23044 89
imp 314 23045
imp 23046 89
= 51 335
imp 23048 89
all 23049
imp 23050 89
imp 23051 89
imp 333 23052
imp 23053 89
imp 23047 23054
imp 689 23055
all 23056
all 23057
imp 23040 89
imp 23058 23059
imp 23060 89
imp 23061 89
imp 23040 23062
imp 23063 89
imp 23064 89
all 23065
imp 23066 89
spec 702 51 2882
s 20287
= 291 23069
imp 23070 89
all 23071
imp 23072 89
* 1 23069
+ 23074 51
= 51 23075
imp 23076 89
all 23077
imp 23078 89
imp 23079 89
imp 23073 23080
imp 23081 89
* 168 51
s 23083
= 7 23084
imp 23085 89
all 23086
imp 23087 89
* 1 23084
+ 23089 5
= 51 23090
imp 23091 89
all 23092
imp 23093 89
imp 23094 89
imp 23088 23095
imp 23096 89
* 327 51
s 23098
= 326 23099
imp 23100 89
all 23101
imp 23102 89
* 1 23099
+ 23104 324
= 51 23105
imp 23106 89
all 23107
imp 23108 89
imp 23109 89
imp 23103 23110
imp 23111 89
imp 23097 23112
imp 689 23113
all 23114
all 23115
imp 23082 89
imp 23116 23117
imp 23118 89
imp 23119 89
imp 23082 23120
imp 23121 89
spec 23065 51 2882
+ 290 0
= 23124 23069
spec 23071 0 2882
= 23124 1
+ 51 51
= 1 23069
= 23069 1
= 1 23128
= 23128 1
+ 51 0
s 23133
= 23134 193
refl 23134
law 23136
subst 23135 23133 51 7950 23137
addS 51 0
law 23139
subst 23132 23134 290 23138 23140
refl 23128
law 23142
subst 23131 23128 290 23141 23143
= 23069 193
refl 23069
law 23146
subst 23145 20287 51 20302 23147
subst 23130 290 23128 23144 23148
subst 23129 23069 23128 23149 23147
+ 23128 0
add0 23128
law 23152
= 23124 20755
refl 23124
law 23155
subst 23154 290 23128 23144 23156
subst 23127 23151 23128 23153 23157
subst 23127 23128 23069 23150 23158
mp 23125 23126 23159
intro 23160
mp 23073 2882 23161
* 0 23069
+ 23163 51
= 51 23164
spec 23077 0 2882
= 1 23164
= 23164 1
+ 0 51
spec 3 51 2882
= 23164 20750
= 23163 1
* 0 23128
spec 49 23128 2882
= 23163 48
refl 23163
law 23176
subst 23175 23069 23128 23149 23177
subst 23172 23173 0 23174 23178
refl 23164
law 23180
subst 23171 23163 0 23179 23181
subst 23168 23169 51 23170 23182
subst 23167 23164 51 23183 23181
mp 23165 23166 23184
intro 23185
mp 23079 23162 23186
intro 23187
mp 23082 2882 23188
mp 23116 2882 16387
mp 23082 23190 23188
intro 23191
mp 23119 23189 23192
intro 23193
mp 23122 23123 23194
intro 23195
mp 23067 23068 23196
intro 23197
mp 704 23033 23198
intro 23199
mp 579 2882 5924
spec 14038 1 14039
spec 19802 5 23202
mp 186 23203 2882
mp 204 23204 2882
mp 8093 16373 23205
intro 23206
dne 23207
intro 23208
mp 679 23201 23209
intro 23210
intro 23211
gen 23212
gen 23213
mp 685 23200 23214
intro 23215
= 0 244
imp 23217 89
all 23218
imp 23219 89
imp 23220 89
imp 242 23221
imp 23222 89
= 0 265
imp 23224 89
all 23225
imp 23226 89
imp 23227 89
imp 262 23228
imp 23229 89
imp 8327 191
imp 3040 461
imp 23232 89
imp 23233 89
imp 8333 23234
imp 23235 89
imp 23236 89
all 23237
imp 23238 89
imp 23239 89
all 23240
imp 23241 89
imp 23242 89
all 23243
imp 23244 89
imp 23245 89
all 23246
imp 23247 89
imp 8332 23248
imp 23249 89
imp 23231 23250
imp 23251 89
imp 23252 496
imp 23253 89
imp 23254 89
all 23255
imp 23256 89
= 7 20807
imp 23258 89
all 23259
imp 23260 89
* 1 20807
+ 23262 5
= 273 23263
imp 23264 89
all 23265
imp 23266 89
imp 23267 89
imp 23261 23268
imp 23269 89
imp 23270 519
imp 23271 89
imp 23272 89
imp 23257 23273
imp 23274 89
imp 23275 89
all 23276
imp 23277 89
imp 23278 89
all 23279
imp 23280 89
= 0 541
imp 23282 89
all 23283
imp 23284 89
imp 23285 89
imp 539 23286
imp 23287 89
imp 23288 89
imp 23281 23289
imp 23290 89
imp 23291 89
imp 23230 23292
imp 23293 89
imp 23294 89
all 23295
imp 23296 89
imp 23297 89
all 23298
imp 23299 89
imp 255 23300
all 23301
imp 23302 89
imp 23223 23303
imp 23304 89
imp 23305 89
imp 23223 23306
imp 23307 89
imp 23308 89
all 23309
imp 23310 89
spec 572 0 2882
* 51 0
s 23313
= 231 23314
imp 23315 89
all 23316
imp 23317 89
* 1 23314
+ 23319 0
= 0 23320
imp 23321 89
all 23322
imp 23323 89
imp 23324 89
imp 23318 23325
imp 23326 89
* 256 0
s 23328
= 169 23329
imp 23330 89
all 23331
imp 23332 89
* 1 23329
+ 23334 17
= 0 23335
imp 23336 89
all 23337
imp 23338 89
imp 23339 89
imp 23333 23340
imp 23341 89
* 533 0
s 23343
= 532 23344
imp 23345 89
all 23346
imp 23347 89
* 1 23344
+ 23349 18
= 0 23350
imp 23351 89
all 23352
imp 23353 89
imp 23354 89
imp 23348 23355
imp 23356 89
imp 23357 89
imp 2556 23358
imp 23359 89
imp 23360 89
imp 23342 23361
imp 23362 89
imp 23363 89
all 23364
imp 23365 89
imp 23366 89
all 23367
imp 23368 89
imp 255 23369
all 23370
imp 23371 89
imp 23327 23372
imp 23373 89
imp 23374 89
imp 23327 23375
imp 23376 89
spec 23309 0 2882
spec 235 23313 2882
mp 23318 2882 23379
* 0 23314
+ 23381 0
= 0 23382
spec 23322 0 2882
= 1 23382
= 23382 1
+ 0 0
= 23382 20755
= 23381 1
* 0 51
spec 49 51 2882
= 23381 48
= 23314 193
mul0 51
law 23394
refl 23314
law 23396
subst 23393 23313 0 23395 23397
refl 23381
law 23399
subst 23392 23314 51 23398 23400
subst 23389 23390 0 23391 23401
refl 23382
law 23403
subst 23388 23381 0 23402 23404
subst 23386 23387 0 8028 23405
subst 23385 23382 0 23406 23404
mp 23383 23384 23407
intro 23408
mp 23324 23380 23409
intro 23410
mp 23327 2882 23411
mp 23371 23412 19813
intro 23413
mp 23374 23412 23414
intro 23415
mp 23377 23378 23416
intro 23417
mp 23311 23312 23418
intro 23419
gen 23420
gen 23421
gen 23422
mp 577 23216 23423
intro 23424
imp 97 235
spec 175 0 2882
spec 23426 1 23427
mp 97 23428 6100
gen 23429
mp 236 23425 23430
intro 23431
imp 117 89
= 221 220
* 112 193
= 220 23435
imp 23436 7033
imp 1947 23437
= 23435 221
= 112 5
imp 23439 23440
imp 17767 23441
all 23442
spec 226 5 2882
spec 23443 17 23444
spec 23438 1 23445
imp 22646 830
spec 206 17 2882
spec 23447 5 23448
mp 23433 23449 2882
mp 841 23446 23450
* 112 6
= 1 23452
refl 220
law 23454
subst 23453 220 221 2882 23455
mp 23434 23451 23456
subst 7667 5 17 23457 7928
mp 37 2882 23458
intro 23459
= 23435 220
imp 23461 7031
imp 132 23462
* 127 193
= 23464 221
= 127 5
imp 23465 23466
imp 16130 23467
all 23468
spec 226 17 2882
spec 23469 5 23470
spec 23463 1 23471
mp 117 23472 2882
mp 222 23473 2882
mp 37 2882 23474
intro 23475
mp 23433 23460 23476
intro 23477
dne 23478
intro 23479
gen 23480
gen 23481
gen 23482
mp 230 23432 23483
intro 23484
= 21947 0
= 127 128
= 1 8205
refl 8136
law 23489
subst 23488 8136 112 19200 23490
subst 23487 0 1 6134 23491
subst 8536 113 17 2882 23492
intro 23493
= 22517 0
= 12125 0
imp 23496 191
spec 218 64 2882
spec 23497 1 23498
+ 8545 5
= 23500 1
= 1 22655
mulS 1 5
law 23503
refl 21947
law 23505
subst 23502 21947 22517 23504 23506
subst 23501 21947 0 2882 23507
mp 23495 23499 23508
mp 191 23494 23509
intro 23510
+ 23452 21947
+ 23452 0
= 23512 23513
+ 1 22655
= 23515 20755
= 22655 0
imp 23516 23517
+ 1 22660
= 23519 13
= 22660 5
imp 23520 23521
all 23522
spec 46 21947 2882
spec 23523 0 23524
spec 23518 23452 23525
* 127 168
+ 23527 22655
= 23528 1
* 113 6
* 10869 168
= 23531 1
* 17 6
* 112 168
= 23534 1
+ 23527 0
= 1 23536
add0 23452
law 23538
refl 23513
law 23540
subst 23537 23513 23452 23539 23541
= 1 23527
refl 23452
law 23544
subst 23543 23452 23533 2882 23545
subst 23535 23452 23513 23542 23546
* 1 168
= 23531 23548
refl 23530
law 23550
subst 23549 113 17 2882 23551
subst 23532 23533 23513 23547 23552
+ 11359 112
+ 64 23554
+ 1 23555
= 1 23531
* 16140 10436
+ 5 127
* 23559 20706
= 23560 1
+ 1 64
+ 23562 23554
+ 20981 1
+ 5 12125
= 23564 23565
spec 22 64 18225
spec 23566 23554 23567
* 1 10436
* 112 10436
+ 23569 23570
* 5 20706
* 127 20706
+ 23572 23573
= 23574 1
+ 23562 23570
+ 20981 23573
= 23577 23564
= 23573 1
+ 112 11359
spec 18651 11359 18652
+ 19049 148
* 127 51
+ 23583 146
= 23584 1
+ 112 148
+ 127 146
= 23587 128
refl 23586
law 23589
subst 23588 148 11359 19570 23590
= 23584 21291
spec 53 112 2882
refl 23582
law 23594
subst 23592 19049 112 23593 23595
subst 23585 23586 23580 23591 23596
* 127 231
+ 23583 11872
= 23598 23599
spec 21059 51 21060
spec 23600 5 23601
subst 23579 23582 23580 23597 23602
subst 23579 23580 23554 23581 23603
refl 23576
law 23605
subst 23578 23570 23554 23604 23606
+ 1 23573
= 23574 23608
= 23572 1
+ 52 64
+ 8378 8545
+ 1 8545
= 23612 23613
refl 23611
law 23615
subst 23614 52 1 8381 23616
spec 18338 5 18339
subst 23610 23611 23562 23617 23618
refl 23571
law 23620
subst 23609 23569 23562 23619 23621
subst 23575 23576 23563 23607 23622
* 23559 1
+ 59 11872
= 23624 23625
spec 79 112 18349
spec 23626 10436 23627
subst 23561 23571 23563 23623 23628
subst 23561 23563 23556 23568 23629
* 16140 6
* 23559 168
= 23632 23624
refl 23631
law 23634
subst 23633 6 10436 20739 23635
spec 18651 1 18652
subst 23549 113 16140 23637 23551
subst 23532 23631 23558 23636 23638
subst 23532 23558 23556 23630 23639
subst 23557 23530 23556 23640 23551
+ 23554 23562
+ 11405 127
+ 23643 20981
= 23644 1
+ 64 112
+ 1 23646
+ 11359 23647
+ 8545 127
+ 5 23649
+ 11405 23650
= 23651 1
+ 11359 23646
+ 1 23653
+ 11405 23649
+ 5 23655
= 23656 8
+ 11405 12125
+ 8545 20165
= 23658 23659
spec 21183 64 21184
spec 23660 112 23661
refl 23654
law 23663
subst 23657 23653 23555 23662 23664
spec 21183 1 21184
spec 20167 23646 23666
subst 23652 23654 23556 23665 23667
+ 112 23562
+ 11359 23669
+ 127 20981
+ 11405 23671
= 23672 20165
= 23671 1
+ 112 64
+ 1 23675
+ 127 8545
+ 5 23677
= 23678 8
spec 18651 64 18652
refl 23676
law 23681
subst 23679 23675 23646 23680 23682
spec 18672 64 18673
subst 23674 23676 23647 23683 23684
refl 23670
law 23686
subst 23673 23669 23647 23685 23687
+ 23643 1
+ 11405 128
= 23689 23690
+ 11361 5
+ 23692 1
= 23693 21179
all 23694
spec 23 11359 2882
spec 23695 112 23696
spec 23691 23562 23697
subst 23645 23670 23648 23688 23698
subst 23645 23648 23556 23668 23699
+ 23554 21947
+ 23643 22655
= 23702 23689
= 22655 1
= 22655 59
subst 23705 6 10436 20739 23506
subst 23704 23569 23562 23619 23706
refl 23701
law 23708
subst 23703 21947 23562 23707 23709
= 23528 23515
= 23527 1
= 23527 11872
subst 23713 6 10436 20739 23545
subst 23712 23570 23554 23604 23714
refl 23512
law 23716
subst 23711 23452 23554 23715 23717
subst 23529 23701 23642 23710 23718
subst 23529 23642 23556 23700 23719
subst 23529 23556 23530 23641 23720
subst 23529 23530 23513 23553 23721
mp 23514 23526 23722
mp 23486 23511 23723
mp 7031 2882 23724
intro 23725
gen 23726
mp 116 2882 23727
intro 23728
dne 23729
intro 23730
intro 23731
gen 23732
gen 23733
gen 23734
mp 227 23485 23735
intro 23736
+ 5 193
= 23738 0
= 193 0
imp 23739 23740
imp 217 23741
all 23742
= 20755 0
imp 23744 578
ind 217
mp 23745 23746 5924
= 9 0
nz 8
law 23749
= 531 1
+ 17 6
= 1 23752
addS 5 1
law 23754
refl 23738
law 23756
subst 23753 23738 9 23755 23757
subst 23751 23738 0 2882 23758
mp 23748 23750 23759
intro 23760
dne 23761
intro 23762
intro 23763
gen 23764
mp 23743 23747 23765
gen 23766
mp 219 23737 23767
intro 23768
spec 15378 1 15379
mp 108 23770 2882
mp 187 23771 2882
mp 186 23203 23772
mp 204 23773 2882
mp 8093 16373 23774
intro 23775
dne 23776
intro 23777
intro 23778
gen 23779
gen 23780
mp 215 23769 23781
intro 23782
spec 1940 1 2882
= 7133 1
= 1 133
refl 135
law 23787
subst 23786 135 17 2882 23788
subst 7054 17 135 23789 7056
= 7133 128
+ 51 16140
+ 112 193
+ 127 6
= 1 23794
= 23794 1
+ 112 231
+ 127 10436
= 23798 1
+ 51 113
+ 51 10869
= 23801 231
refl 23800
law 23803
subst 23802 113 16140 23637 23804
+ 127 231
+ 51 128
= 23806 23807
spec 18663 51 18664
spec 23808 1 23809
subst 23799 23800 23792 23805 23810
= 23794 128
refl 23793
law 23813
subst 23812 193 231 20769 23814
subst 23796 23797 23792 23811 23815
subst 23795 23793 23792 23816 23814
+ 19004 1
+ 18411 5
= 23819 1
+ 18411 1
= 23821 23807
spec 10440 112 10441
spec 23822 1 23823
subst 23820 23800 23792 23805 23824
= 7133 13
refl 424
law 23827
subst 23826 256 19004 19210 23828
subst 23785 23818 23792 23825 23829
subst 23785 23792 23793 23817 23830
subst 23791 193 5 21501 23831
subst 23785 135 17 23790 23832
mp 1905 23784 23833
intro 23834
mp 1942 2882 23835
intro 23836
gen 23837
mp 196 6147 23838
intro 23839
dne 23840
mp 1908 2882 23841
intro 23842
= 112 113
= 1 8136
refl 8128
law 23846
subst 23845 8128 17 21129 23847
subst 23844 0 1 6134 23848
subst 5711 25 5 2882 23849
mp 37 2882 23850
intro 23851
dne 23852
mp 1908 2882 23853
intro 23854
mp 192 23843 23855
intro 23856
dne 23857
mp 1908 2882 23858
intro 23859
gen 23860
mp 107 2882 23861
intro 23862
dne 23863
intro 23864
intro 23865
gen 23866
gen 23867
mp 211 23783 23868
intro 23869
imp 1495 6933
all 23871
imp 206 23872
all 23873
imp 97 89
imp 23875 6068
all 23876
ind 206
mp 97 2882 6100
intro 23879
dne 23880
intro 23881
gen 23882
mp 23877 23878 23883
spec 175 1 2882
spec 174 17 23885
spec 23447 1 2882
= 387 6
imp 23888 89
all 23889
imp 23890 89
imp 1081 23891
spec 175 17 2882
spec 23892 1 23893
mp 121 23894 2882
subst 4899 193 5 21501 23895
mp 1908 2882 23896
intro 23897
mp 755 23887 23898
mp 747 23886 23899
subst 22642 193 5 21501 23900
mp 5956 2882 23901
intro 23902
gen 23903
mp 196 6147 23904
intro 23905
dne 23906
mp 6933 2882 23907
intro 23908
spec 97 6 2882
subst 6992 0 1 6134 23910
mp 6933 2882 23911
intro 23912
mp 192 23909 23913
intro 23914
dne 23915
intro 23916
gen 23917
intro 23918
gen 23919
mp 23874 23884 23920
mp 207 23870 23921
intro 23922
imp 23740 89
= 6 193
imp 23925 89
all 23926
imp 23927 89
imp 23924 23928
imp 198 23929
all 23930
imp 578 89
= 0 193
imp 23933 89
all 23934
imp 23935 89
imp 23932 23936
ind 198
mp 578 2882 5923
intro 23939
dne 23940
intro 23941
mp 23937 23938 23942
= 193 193
spec 23926 1 2882
refl 193
law 23946
mp 23944 23945 23947
intro 23948
intro 23949
intro 23950
gen 23951
mp 23931 23943 23952
mp 199 23923 23953
intro 23954
spec 110 1 2882
spec 109 5 23956
subst 7667 5 1 2882 7928
mp 5018 23957 23958
mp 204 23204 23959
mp 8093 16373 23960
intro 23961
intro 23962
gen 23963
gen 23964
mp 190 23955 23965
intro 23966
nz 1
law 23968
= 23738 8126
+ 1 6
= 23971 20755
= 6 0
imp 23972 23973
+ 1 168
= 23975 13
= 168 5
imp 23976 23977
all 23978
spec 46 193 2882
spec 23979 0 23980
spec 23974 5 23981
= 23752 1
= 1 8128
refl 8126
law 23985
subst 23984 8126 5 8373 23986
subst 20705 5 8126 23987 2882
+ 17 10436
= 23989 1
+ 17 231
= 23991 20715
spec 18506 51 18507
spec 23992 1 23993
subst 23990 10438 20702 20713 23994
= 23752 25
subst 23996 193 231 20769 23757
subst 23983 19664 20702 23995 23997
subst 23983 20702 7 20744 23998
subst 23983 7 8126 23988 23999
mp 23970 23982 24000
mp 23740 23969 24001
mp 89 2882 24002
intro 24003
gen 24004
mp 179 2882 24005
intro 24006
dne 24007
intro 24008
gen 24009
mp 182 23967 24010
intro 24011
spec 22924 1 2882
+ 256 5
= 24014 193
= 1 135
refl 25
law 24017
subst 24016 25 5 2882 24018
subst 7667 5 25 24019 7928
= 24014 1
+ 51 42
s 25
= 1 4782
= 4782 1
+ 42 51
+ 5 112
+ 24027 51
= 24028 1
+ 1 20706
spec 19665 17 19667
+ 1 20724
+ 5 19193
= 24033 8
refl 24032
law 24035
subst 24034 20724 20706 21124 24036
+ 24027 1
= 24038 18504
spec 22 17 18225
spec 24039 51 24040
subst 24029 24032 24030 24037 24041
subst 24029 24030 24022 24031 24042
s 42
= 1 24028
+ 42 0
s 24046
+ 24027 0
s 24048
= 24049 193
add0 42
law 24051
refl 24047
law 24053
subst 24050 24046 42 24052 24054
addS 42 0
law 24056
subst 24029 24047 24044 24055 24057
refl 24026
law 24059
subst 24045 24026 24044 24058 24060
= 4782 193
spec 16141 1 16142
refl 24023
law 24064
subst 24062 25 42 24063 24065
subst 24025 24044 24026 24061 24066
subst 24025 24026 24022 24043 24067
subst 24024 24023 24022 24068 24065
+ 19004 5
= 24070 1
+ 51 135
= 24072 231
refl 20715
law 24074
subst 24073 25 42 24063 24075
= 23818 23800
spec 10440 17 10441
spec 24077 1 24078
subst 24071 20715 24022 24076 24079
= 24014 13
refl 169
law 24082
subst 24081 168 20706 21139 24083
subst 24021 20714 24022 24080 24084
subst 24021 24022 24023 24069 24085
subst 24015 25 5 24020 24086
mp 170 24013 24087
intro 24088
mp 22926 2882 24089
intro 24090
gen 24091
mp 107 2882 24092
intro 24093
dne 24094
intro 24095
gen 24096
gen 24097
mp 176 24012 24098
intro 24099
spec 130 1 2882
+ 113 5
= 24102 18
= 10870 113
= 10869 112
imp 24104 24105
= 15836 8
= 15835 5
imp 24107 24108
all 24109
spec 40 113 2882
spec 24110 17 24111
spec 24106 5 24112
+ 10869 17
= 24114 1
+ 1 24027
+ 133 5
= 1 24117
= 24117 1
+ 17 127
+ 24120 5
= 24121 1
+ 5 16140
spec 32 112 18522
+ 17 10869
= 24125 25
refl 18504
law 24127
subst 24126 113 16140 23637 24128
+ 24120 1
+ 17 128
= 24130 24131
spec 18184 112 18185
spec 24132 1 24133
subst 24122 18504 24123 24129 24134
subst 24122 24123 24116 24124 24135
= 24117 13
spec 18651 5 18652
refl 159
law 24139
subst 24137 135 24027 24138 24140
subst 24119 24038 24116 24136 24141
subst 24118 159 24116 24142 24140
+ 16140 5
+ 23559 17
= 24145 1
+ 1 135
+ 5 133
= 24148 8
refl 24147
law 24150
subst 24149 135 24027 24138 24151
+ 23559 1
= 24153 18671
spec 22 112 18225
spec 24154 5 24155
subst 24146 24147 24116 24152 24156
= 24114 42
refl 24102
law 24159
subst 24158 113 16140 23637 24160
subst 24115 24144 24116 24157 24161
subst 24115 24116 159 24143 24162
subst 24115 159 18 2882 24163
mp 24103 24113 24164
mp 114 24101 24165
intro 24166
mp 132 2882 24167
intro 24168
gen 24169
mp 162 2882 24170
intro 24171
dne 24172
intro 24173
gen 24174
gen 24175
gen 24176
mp 167 24100 24177
intro 24178
+ 11861 1
= 24180 146
imp 24181 89
all 24182
imp 24183 89
+ 11863 1
= 24185 11861
imp 24186 89
all 24187
imp 24188 89
+ 11359 11872
+ 11861 24190
= 24191 146
spec 24187 24190 2882
+ 11405 64
+ 11863 24194
= 24195 8579
= 1 18082
refl 926
law 24198
subst 24197 926 127 2882 24199
subst 13396 127 926 24200 13535
* 18082 5
+ 11405 24202
+ 11863 24203
* 18082 1
= 24204 24205
= 1 10869
refl 113
law 24208
subst 24207 113 17 2882 24209
subst 7054 17 113 24210 7056
= 24204 1
+ 11359 11361
+ 11901 24213
+ 64 24214
* 926 113
* 18082 10869
= 1 24217
= 24217 1
+ 5 263
* 24220 16140
+ 17 276
* 24222 23559
= 24223 1
+ 64 11359
+ 11901 11361
+ 24225 24226
+ 8545 11405
+ 9259 11378
+ 24228 24229
= 24230 1
+ 11359 24226
+ 64 24232
+ 11405 24229
+ 8545 24234
= 24235 12125
+ 11405 18156
+ 9259 20165
= 24237 24238
spec 21183 11901 21184
spec 24239 11361 24240
refl 24233
law 24242
subst 24236 24232 24214 24241 24243
+ 24228 1
= 24245 23659
spec 13038 11359 13039
spec 24246 24226 24247
subst 24231 24233 24215 24244 24248
* 5 16140
* 263 16140
+ 24250 24251
* 17 23559
* 276 23559
+ 24253 24254
= 24255 1
+ 24225 24251
+ 24228 24254
= 24258 24245
= 24254 1
+ 11909 11861
+ 9267 11863
= 24262 1
+ 11901 11861
+ 9259 11863
= 24265 18156
refl 24264
law 24267
subst 24266 11861 11361 11866 24268
+ 1 11863
= 24262 24270
refl 24261
law 24272
subst 24271 11909 11901 11914 24273
subst 24263 24264 24226 24269 24274
* 276 8
+ 9267 8528
= 24276 24277
spec 11989 1 11990
spec 24278 112 24279
subst 24260 24261 24226 24275 24280
refl 24257
law 24282
subst 24259 24251 24226 24281 24283
+ 1 24254
= 24255 24285
= 24253 1
+ 59 11359
+ 69 11405
= 24289 21003
refl 24288
law 24291
subst 24290 59 64 12139 24292
spec 72 112 12559
subst 24287 24288 24225 24293 24294
refl 24252
law 24296
subst 24286 24250 24225 24295 24297
subst 24256 24257 24227 24284 24298
* 24222 1
+ 70 8528
= 24300 24301
spec 12173 263 12174
spec 24302 16140 24303
subst 24224 24252 24227 24299 24304
subst 24224 24227 24215 24249 24305
* 24220 113
* 24222 10869
= 24308 24300
refl 24307
law 24310
subst 24309 113 16140 23637 24311
* 1 10869
= 24217 24313
spec 10541 5 10542
refl 24216
law 24316
subst 24314 926 24220 24315 24317
subst 24219 24307 24221 24312 24318
subst 24219 24221 24215 24306 24319
subst 24218 24216 24215 24320 24317
+ 11901 11359
+ 64 24322
+ 11361 24323
+ 9259 11405
+ 8545 24325
+ 11378 24326
= 24327 1
+ 11361 24322
+ 64 24329
+ 11378 24325
+ 8545 24331
= 24332 12125
= 24331 1
+ 11361 11359
+ 11901 24335
+ 11378 11405
+ 9259 24337
= 24338 18156
+ 11378 1
+ 1 11378
= 24340 24341
spec 15 11361 2882
spec 24342 11359 24343
refl 24336
law 24345
subst 24339 24335 24213 24344 24346
+ 11378 18156
+ 9259 24340
= 24348 24349
+ 11399 8
+ 11399 1
+ 5 24352
= 24351 24353
all 24354
spec 34 11361 2882
spec 24355 11901 24356
spec 24350 11359 24357
subst 24334 24336 24214 24347 24358
refl 24330
law 24360
subst 24333 24329 24214 24359 24361
+ 11378 12125
+ 8545 24340
= 24363 24364
spec 24355 64 24356
spec 24365 24322 24366
subst 24328 24330 24215 24362 24367
* 926 1
+ 11359 24369
+ 11361 24370
+ 11378 24203
= 24372 24340
= 24203 1
+ 64 11901
+ 11359 24375
+ 8545 9259
+ 11405 24377
= 24378 1
+ 11359 11901
+ 64 24380
+ 11405 9259
+ 8545 24382
= 24383 12125
spec 21004 11901 21005
refl 24381
law 24386
subst 24384 24380 24322 24385 24387
spec 23660 11901 23661
subst 24379 24381 24323 24388 24389
= 24203 20165
= 24202 1
* 24220 1
* 24222 5
= 24394 1
+ 59 11909
+ 69 9267
= 24397 1
+ 64 11909
+ 8545 9267
= 24400 12125
refl 24399
law 24402
subst 24401 11909 11901 11914 24403
= 24397 12573
refl 24396
law 24406
subst 24405 59 64 12139 24407
subst 24398 24399 24375 24404 24408
spec 24302 1 24303
subst 24395 24396 24375 24409 24410
= 24202 64
refl 24369
law 24413
subst 24412 926 24220 24315 24414
subst 24392 24393 24375 24411 24415
refl 24370
law 24417
subst 24391 24369 24375 24416 24418
subst 24374 24376 24323 24390 24419
refl 24371
law 24421
subst 24373 24370 24323 24420 24422
+ 1 24203
= 24204 24424
+ 11861 24370
refl 24426
law 24427
subst 24425 11861 11361 11866 24428
subst 24212 24371 24324 24423 24429
subst 24212 24324 24215 24368 24430
subst 24212 24215 24216 24321 24431
subst 24206 113 17 24211 24432
subst 24196 926 127 24201 24433
mp 24192 24193 24434
intro 24435
mp 24189 2882 24436
intro 24437
gen 24438
mp 116 2882 24439
intro 24440
dne 24441
mp 24184 2882 24442
intro 24443
gen 24444
mp 131 2882 24445
intro 24446
dne 24447
intro 24448
intro 24449
gen 24450
gen 24451
gen 24452
gen 24453
mp 158 24179 24454
intro 24455
+ 1261 1
= 24457 133
imp 24458 89
all 24459
imp 24460 89
+ 6563 1
= 24462 1261
imp 24463 89
all 24464
imp 24465 89
+ 1261 8
= 24467 133
spec 24464 8 2882
+ 6563 18
= 24470 16140
+ 18082 1
= 24470 24472
= 24470 1
+ 112 263
+ 5 24475
+ 1 24476
+ 926 113
+ 18082 10869
= 1 24479
= 24479 1
+ 24220 16140
+ 24222 23559
= 24483 1
+ 1 24475
+ 5 24485
spec 32 24475 18522
+ 263 16140
+ 5 24488
+ 276 23559
+ 17 24490
= 24491 25
= 24490 1
+ 1 1261
+ 5 6563
= 24495 8
spec 10541 112 10542
refl 24494
law 24498
subst 24496 1261 24475 24497 24499
+ 276 8
+ 5 282
= 24501 24502
spec 10402 1 10403
spec 24503 112 24504
subst 24493 24494 24485 24500 24505
refl 24489
law 24507
subst 24492 24488 24485 24506 24508
+ 24222 1
+ 17 282
= 24510 24511
spec 18184 263 18185
spec 24512 16140 24513
subst 24484 24489 24486 24509 24514
subst 24484 24486 24477 24487 24515
+ 24220 113
+ 24222 10869
= 24518 24510
refl 24517
law 24520
subst 24519 113 16140 23637 24521
+ 1 10869
= 24479 24523
refl 24478
law 24525
subst 24524 926 24220 24315 24526
subst 24481 24517 24482 24522 24527
subst 24481 24482 24477 24516 24528
subst 24480 24478 24477 24529 24526
+ 24475 13
+ 127 276
+ 24532 18234
= 24533 1
+ 1 24220
+ 112 24535
+ 5 24222
+ 127 24537
= 24538 1
+ 112 24220
+ 1 24540
+ 127 24222
+ 5 24542
= 24543 8
+ 127 25
= 24545 24131
spec 18663 5 18664
spec 24546 263 24547
refl 24541
law 24549
subst 24544 24540 24476 24548 24550
spec 18672 24220 18673
subst 24539 24541 24477 24551 24552
+ 263 13
+ 112 24554
+ 276 18234
+ 127 24556
= 24557 128
= 24556 1
+ 1 926
+ 5 18082
= 24561 8
refl 24560
law 24563
subst 24562 926 24220 24315 24564
spec 24503 5 24504
subst 24559 24560 24535 24565 24566
refl 24555
law 24568
subst 24558 24554 24535 24567 24569
+ 24532 1
+ 127 282
= 24571 24572
+ 926 1
= 24574 18660
all 24575
spec 23 112 2882
spec 24576 263 24577
spec 24573 13 24578
subst 24534 24555 24536 24570 24579
subst 24534 24536 24477 24553 24580
+ 24475 8
+ 24532 18
= 24583 24571
refl 24582
law 24585
subst 24584 8 13 18464 24586
+ 1 18
= 24470 24588
refl 24467
law 24590
subst 24589 1261 24475 24497 24591
subst 24474 24582 24531 24587 24592
subst 24474 24531 24477 24581 24593
subst 24474 24477 24478 24530 24594
subst 24473 113 17 24211 24595
subst 24471 926 127 24201 24596
mp 24468 24469 24597
intro 24598
mp 24466 2882 24599
intro 24600
gen 24601
mp 116 2882 24602
intro 24603
dne 24604
mp 24461 2882 24605
intro 24606
gen 24607
mp 131 2882 24608
intro 24609
dne 24610
intro 24611
intro 24612
gen 24613
gen 24614
gen 24615
gen 24616
mp 145 24456 24617
intro 24618
= 10871 17
spec 22839 8 2882
+ 263 18
= 24622 1
= 24622 13
= 1 15835
subst 24625 10869 112 2882 15964
subst 6456 112 10869 24626 6458
+ 1 23559
+ 15835 5
= 1 24629
= 24629 1
+ 16137 5
= 24632 1
+ 5 13511
spec 32 127 18522
+ 17 926
= 24636 25
spec 13018 1 13019
refl 18671
law 24639
subst 24637 128 13511 24638 24640
+ 16137 1
+ 17 2247
= 24642 24643
spec 18184 127 18185
spec 24644 1 24645
subst 24633 18671 24634 24641 24646
subst 24633 24634 24628 24635 24647
= 24629 13
spec 13018 5 13019
refl 10870
law 24651
subst 24649 10869 23559 24650 24652
subst 24631 24153 24628 24648 24653
subst 24630 10870 24628 24654 24652
+ 127 13
+ 263 18234
= 24657 1
+ 5 15835
= 24659 8
refl 24523
law 24661
subst 24660 10869 23559 24650 24662
all 24503
spec 34 127 2882
spec 24664 1 24665
spec 18662 5 24666
subst 24658 24523 24628 24663 24667
= 24622 2247
refl 10871
law 24670
subst 24669 8 13 18464 24671
subst 24623 24656 24628 24668 24672
subst 24623 24628 10870 24655 24673
subst 24624 10869 112 24627 24674
subst 24623 113 17 24211 24675
mp 24620 24621 24676
intro 24677
mp 22841 2882 24678
intro 24679
gen 24680
mp 116 2882 24681
intro 24682
dne 24683
mp 17767 2882 24684
intro 24685
gen 24686
mp 116 2882 24687
intro 24688
dne 24689
intro 24690
intro 24691
gen 24692
gen 24693
gen 24694
mp 126 24619 24695
intro 24696
= 8126 1
spec 106 0 2882
= 8128 1
subst 24700 5 1 2882 8373
mp 24698 24699 24701
intro 24702
intro 24703
gen 24704
gen 24705
mp 111 24697 24706
intro 24707
= 20750 193
spec 100 51 2882
= 1 6
subst 24711 193 231 20769 23947
subst 20754 231 193 24712 20752
mp 24709 24710 24713
intro 24714
gen 24715
mp 103 24708 24716
intro 24717
spec 95 1 2882
spec 3 1 2882
mp 3 24719 24720
intro 24721
gen 24722
mp 98 24718 24723
intro 24724
= 20755 1
spec 90 0 2882
mp 24726 24727 20759
intro 24728
gen 24729
mp 93 24725 24730
intro 24731
* 69 193
* 17 221
= 24733 24734
imp 84 24735
all 24736
* 1 0
* 5 24738
= 653 24739
ind 84
* 69 0
= 24742 1
* 5 0
* 17 0
= 24745 70
= 1 24744
mul0 1
law 24748
refl 24738
law 24750
subst 24747 24738 0 24749 24751
refl 24744
law 24753
subst 24746 0 24738 24752 24754
= 1 24745
mul0 5
law 24757
subst 24756 24744 0 24758 24754
subst 5899 24744 24739 24755 24759
mul0 59
law 24761
subst 24743 0 24739 24760 24762
mp 24740 24741 24763
* 815 6
= 24765 1
+ 82 69
* 815 5
+ 24768 815
= 24769 1
+ 83 69
+ 21424 815
= 24772 1
+ 59 5
* 17 24774
+ 69 17
* 112 24776
= 24777 721
= 1 23533
mulS 5 1
law 24780
refl 221
law 24782
subst 24779 221 24774 24781 24783
refl 24775
law 24785
subst 24778 24774 221 24784 24786
= 1 24777
+ 69 1
* 112 24789
+ 21424 721
= 24790 24791
spec 19063 59 19064
spec 24792 5 24793
subst 24788 24775 24771 24794 24786
subst 24773 24775 24734 24787 24795
= 24769 20511
refl 24767
law 24798
subst 24797 82 83 2882 24799
subst 24770 24771 24734 24796 24800
mulS 69 1
law 24802
subst 24766 24767 24734 24801 24803
intro 24804
gen 24805
mp 24737 24764 24806
gen 24807
gen 24808
mp 87 24732 24809
intro 24810
* 4170 5
= 24812 1
* 1 18
* 5 4170
= 24815 1
+ 12136 64
+ 11359 8545
= 24818 1
+ 70 64
+ 148 8545
+ 148 1
= 24821 24822
spec 66 1 2882
spec 65 5 24824
refl 24820
law 24826
subst 24823 64 59 24825 24827
= 24818 23613
spec 65 17 24824
refl 24817
law 24831
subst 24829 12136 70 24830 24832
subst 24819 24820 77 24828 24833
* 5 113
+ 11359 59
= 24835 24836
spec 73 17 18324
spec 24837 5 24838
subst 24816 24817 77 24834 24839
* 4170 1
* 1 4170
= 24841 24842
spec 66 18 2882
spec 24843 1 24844
subst 24813 24814 77 24840 24845
gen 24846
gen 24847
gen 24848
mp 81 24811 24849
intro 24850
* 17 23738
+ 69 220
= 24852 24853
imp 72 24854
all 24855
* 5 20755
+ 59 24744
= 24857 24858
ind 72
* 17 8126
= 24861 1
= 69 1
+ 59 0
+ 69 0
= 24865 24789
refl 24864
law 24867
subst 24866 0 24744 24759 24868
= 1 24865
add0 59
law 24871
subst 24870 24864 59 24872 24868
subst 24863 24864 24858 24869 24873
= 24861 70
refl 24857
law 24876
subst 24875 20755 1 20759 24877
subst 24862 59 24858 24874 24878
mp 24859 24860 24879
* 112 23752
= 24881 1
* 17 9
* 112 531
= 24884 1
+ 68 17
* 112 18
+ 24887 112
= 24888 1
+ 71 17
+ 815 148
+ 24891 112
= 24892 1
+ 70 17
+ 69 24894
+ 148 112
+ 815 24896
+ 815 1
= 24897 24898
mulS 17 1
law 24900
subst 23453 220 24894 24901 23455
refl 24895
law 24903
subst 24899 24894 220 24902 24904
+ 24891 1
+ 815 24822
= 24906 24907
+ 13212 5
+ 24909 1
+ 13212 8
= 24910 24911
all 24912
spec 23 69 2882
spec 24913 70 24914
spec 24908 17 24915
subst 24893 24895 24853 24905 24916
= 24888 16140
refl 24886
law 24919
subst 24918 68 71 2882 24920
subst 24889 24890 24853 24917 24921
mulS 17 8
law 24923
subst 24885 24886 24853 24922 24924
= 24881 721
refl 24852
law 24927
subst 24926 23738 9 23755 24928
subst 24882 24883 24853 24925 24929
intro 24930
gen 24931
mp 24856 24880 24932
gen 24933
gen 24934
mp 75 24851 24935
intro 24936
= 221 22283
imp 65 24938
all 24939
= 24738 48
ind 65
= 24744 1
* 0 5
= 1 24944
spec 49 1 2882
refl 48
law 24947
subst 24945 48 0 24946 24948
subst 24943 0 48 24949 24749
mp 24941 24942 24950
= 23533 1
= 24776 1
+ 64 5
= 1 15394
spec 62 1 2882
spec 61 5 24956
refl 22283
law 24958
subst 24955 22283 24954 24957 24959
= 24776 42
refl 24774
law 24962
subst 24961 59 64 2882 24963
subst 24953 24954 22283 24960 24964
subst 24952 24774 22283 24965 24781
intro 24966
gen 24967
mp 24940 24951 24968
gen 24969
mp 67 24937 24970
intro 24971
* 6 193
+ 221 193
= 24973 24974
imp 61 24975
all 24976
+ 24738 0
= 22406 24978
ind 61
= 22410 1
+ 24744 0
= 1 24982
add0 24738
law 24984
refl 24978
law 24986
subst 24983 24978 24738 24985 24987
subst 5899 24738 24978 24988 24752
subst 24981 0 24978 24989 22414
mp 24979 24980 24990
* 168 6
= 24992 1
+ 324 168
= 24994 1
+ 60 6
+ 69 5
+ 24997 168
= 24998 1
+ 60 5
s 25000
+ 24997 17
s 25002
= 25003 1
+ 24774 1
s 25005
+ 24776 5
s 25007
= 25008 1
+ 24774 193
+ 24776 6
= 25011 23971
refl 25010
law 25013
subst 25012 24774 221 24784 25014
= 1 25011
addS 24774 1
law 25017
subst 25016 25010 25006 25018 25014
subst 25009 25010 24974 25015 25019
= 25003 193
+ 24997 1
+ 24789 5
= 25022 25023
+ 909 1
+ 24898 5
= 25025 25026
all 25027
spec 29 59 2882
spec 25028 1 25029
spec 25024 5 25030
refl 25001
law 25032
subst 25021 25000 25005 25031 25033
subst 25004 25006 24974 25020 25034
addS 60 5
law 25036
subst 24999 25001 24974 25035 25037
= 24994 23975
subst 25039 58 60 2882 22530
subst 24995 24996 24974 25038 25040
mulS 6 1
law 25042
subst 24993 22528 24974 25041 25043
intro 25044
gen 25045
mp 24977 24991 25046
gen 25047
mp 63 24972 25048
intro 25049
* 51 193
= 25051 193
imp 56 25052
all 25053
= 23313 0
ind 56
mp 25055 25056 23395
* 51 6
= 25058 1
+ 55 51
+ 237 51
= 25061 1
+ 55 0
s 25063
+ 237 0
s 25065
= 25066 1
s 55
= 238 193
refl 25068
law 25070
subst 25069 55 1 2882 25071
= 25066 193
add0 55
law 25074
refl 25064
law 25076
subst 25073 25063 55 25075 25077
subst 25067 25068 193 25072 25078
addS 55 0
law 25080
subst 25062 25064 193 25079 25081
mulS 51 1
law 25083
subst 25059 25060 193 25082 25084
intro 25085
gen 25086
mp 25054 25057 25087
mp 57 25050 25088
intro 25089
= 8378 1
+ 24738 1
+ 24744 5
= 25093 1
= 25093 13
refl 25092
law 25096
subst 25095 24738 0 24749 25097
subst 25094 2 1 24720 25098
mulS 1 0
law 25100
subst 25091 25092 1 25099 25101
gen 25102
mp 54 25090 25103
intro 25104
* 0 193
= 25106 0
imp 49 25107
all 25108
* 0 0
= 25110 0
ind 49
mul0 0
law 25113
mp 25111 25112 25114
* 0 6
= 25116 1
+ 48 0
+ 24944 0
= 25119 1
add0 48
law 25121
subst 25120 48 0 2882 25122
mulS 0 1
law 25124
subst 25117 25118 0 25123 25125
intro 25126
gen 25127
mp 25109 25115 25128
mp 50 25105 25129
intro 25130
= 113 25
imp 25132 7031
= 128 8
imp 25134 23466
all 25135
spec 40 17 2882
spec 25136 5 25137
spec 25133 1 25138
= 135 1
= 24027 1
spec 14 5 20751
subst 25141 13 8 25142 2882
subst 25140 42 8 25143 24063
mp 36 25139 25144
intro 25145
gen 25146
gen 25147
gen 25148
mp 47 25131 25149
intro 25150
+ 17 193
= 25152 23738
imp 25153 37
imp 38 25154
all 25155
= 8126 20755
imp 25157 104
ind 38
subst 24700 20755 1 20759 2882
subst 489 8126 1 25160 23987
intro 25161
mp 25158 25159 25162
= 24023 9
inj 25 8
law 25165
+ 112 6
= 25167 1
subst 25168 23738 9 23755 2882
= 1 25167
addS 17 1
law 25171
refl 25152
law 25173
subst 25170 25152 24023 25172 25174
subst 24025 25152 9 25169 25175
mp 25164 25166 25176
mp 36 2882 25177
intro 25178
intro 25179
gen 25180
mp 25156 25163 25181
gen 25182
gen 25183
mp 41 25151 25184
intro 25185
+ 112 18
= 25187 1
+ 4170 5
= 25189 1
+ 18234 1
+ 17 112
+ 25192 1
= 25193 18923
spec 18184 17 18185
spec 25194 1 25195
= 25189 13
spec 16141 5 16142
refl 19
law 25199
subst 25197 18 18234 25198 25200
subst 25190 25191 31 25196 25201
= 1 25189
+ 4170 1
= 25204 18922
spec 10873 5 10874
spec 25205 1 25206
subst 25203 19 20 25207 25200
subst 25188 19 31 25202 25208
gen 25209
gen 25210
gen 25211
mp 35 25186 25212
intro 25213
+ 17 13
+ 135 17
= 1 25216
spec 10873 1 10874
spec 18183 5 25218
refl 26
law 25220
subst 25217 26 25215 25219 25221
= 25187 113
refl 20
law 25224
subst 25223 8 13 18464 25225
subst 25188 25215 26 25222 25226
subst 25190 20 26 25227 25207
gen 25228
gen 25229
gen 25230
mp 30 25214 25231
intro 25232
+ 18 193
+ 17 23738
= 25234 25235
imp 21 25236
all 25237
+ 8 0
+ 5 20755
= 25239 25240
ind 21
+ 18 0
= 25243 1
= 18 25
= 1 8126
refl 20755
law 25247
subst 25246 20755 1 20759 25248
subst 25245 1 20755 25249 7954
add0 8
law 25251
subst 25244 8 25240 25250 25252
mp 25241 25242 25253
+ 4170 6
= 25255 1
s 19
s 25189
= 25258 1
s 20
s 25187
= 25261 1
+ 17 9
+ 112 531
= 25264 113
refl 25263
law 25266
subst 25265 9 23738 23758 25267
= 1 25264
addS 17 8
law 25270
subst 25269 25263 25260 25271 25267
subst 25262 25263 25235 25268 25272
= 25258 193
refl 25257
law 25275
subst 25274 19 20 2882 25276
subst 25259 25260 25235 25273 25277
addS 18 1
law 25279
subst 25256 25257 25235 25278 25280
intro 25281
gen 25282
mp 25238 25254 25283
gen 25284
gen 25285
mp 24 25233 25286
intro 25287
= 23738 20697
imp 14 25289
all 25290
= 20755 2
ind 14
= 1 14433
refl 2
law 25295
subst 25294 2 1 24720 25296
subst 24698 1 2 25297 20759
mp 25292 25293 25298
s 13
= 1 20700
spec 11 1 2882
spec 10 5 25302
subst 25301 20697 25300 25303 20771
= 531 193
refl 9
law 25306
subst 25305 8 13 2882 25307
subst 23751 25300 20697 25304 25308
subst 23983 9 20697 25309 23755
intro 25310
gen 25311
mp 25291 25299 25312
gen 25313
mp 16 25288 25314
intro 25315
+ 6 193
s 23738
= 25317 25318
imp 10 25319
all 25320
+ 193 0
= 25322 20756
ind 10
+ 6 0
= 25325 1
subst 23925 1 20755 25249 23947
add0 193
law 25328
subst 25326 193 20756 25327 25329
mp 25323 25324 25330
+ 168 6
= 25332 1
s 7
s 20703
= 25335 1
s 9
s 531
= 25338 193
refl 25337
law 25340
subst 25339 9 23738 23758 25341
= 25335 193
refl 25334
law 25344
subst 25343 7 9 2882 25345
subst 25336 25337 25318 25342 25346
addS 6 1
law 25348
subst 25333 25334 25318 25347 25349
intro 25350
gen 25351
mp 25321 25331 25352
gen 25353
mp 12 25316 25354
intro 25355
+ 0 193
= 25357 193
imp 3 25358
all 25359
= 23387 0
ind 3
mp 25361 25362 8028
+ 0 6
= 25364 1
s 2
s 14433
= 25367 193
refl 25366
law 25369
subst 25368 2 1 2882 25370
addS 0 1
law 25372
subst 25365 25366 193 25371 25373
intro 25374
gen 25375
mp 25360 25363 25376
mp 4 25356 25377"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((∀ n12 : Nat, ((((((((∀ n13 : Nat, ((((Nat.succ n2) + n13) = n7) → False)) → False) → (n12 = 0)) → ((((∀ n13 : Nat, (((n7 + n13) = n2) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((n7 + n13) = n2) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n2) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n2) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n2) * n18))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n7) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n7) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n7) * n18))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n13) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n15 * n16) * n12) = n14) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n13 : Nat, ((n7 = (n13 + n13)) → False)) → False) → False) → (n10 = n12)) → ((((∀ n13 : Nat, ((n7 = (n13 + n13)) → False)) → False) → (n10 = 0)) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n11)) → False)) → False) → False)) → False) → ((n9 = (n10 * n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n3)) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, ((∃ n12 : Nat, ((((∃ n13 : Nat, (((Nat.succ n2) + n13) = n7)) → (n12 = 0)) ∧ ((∃ n13 : Nat, ((n7 + n13) = n2)) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n7 + n13) = n2) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n2)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n2) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n2) * n18))) + n14)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n7)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n7) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n7) * n18))) + n15)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n13)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)))))))) ∧ (((n15 * n16) * n12) = n14))))))))))) ∧ ((((∃ n13 : Nat, (n7 = (n13 + n13))) → False) → (n10 = n12)) ∧ ((∃ n13 : Nat, (n7 = (n13 + n13))) → (n10 = 0))))) ∧ (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n11)))) ∧ (n9 = (n10 * n11)))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9)))))))))))))))))))) :=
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
