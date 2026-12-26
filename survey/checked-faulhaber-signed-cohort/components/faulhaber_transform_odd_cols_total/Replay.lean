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
v n8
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
+ 83 22
v n22
= 103 104
s 1
+ 106 2
= 107 6
imp 108 8
all 109
imp 110 8
+ 13 1
= 12 112
imp 113 8
all 114
imp 115 8
imp 116 8
imp 111 117
imp 118 8
v n27
= 50 120
imp 121 8
all 122
imp 123 8
* 49 22
s 125
= 43 126
imp 127 8
all 128
imp 129 8
* 2 126
+ 131 4
= 25 132
imp 133 8
all 134
imp 135 8
imp 136 8
imp 130 137
imp 138 8
* 49 4
s 140
+ 141 2
s 49
* 143 22
s 144
= 142 145
imp 146 8
all 147
imp 148 8
* 2 145
+ 150 140
= 25 151
imp 152 8
all 153
imp 154 8
imp 155 8
imp 149 156
imp 157 8
imp 139 158
imp 124 159
all 160
all 161
s 44
+ 163 2
v n25
s 165
* 166 4
s 167
= 164 168
imp 169 8
all 170
imp 171 8
* 2 168
+ 173 44
= 12 174
imp 175 8
all 176
imp 177 8
imp 178 8
imp 172 179
imp 180 8
imp 181 8
imp 162 182
imp 183 8
imp 184 8
imp 119 185
imp 186 8
imp 187 8
all 188
imp 189 8
imp 190 8
all 191
imp 192 8
v n16
= 50 194
imp 195 8
all 196
imp 197 8
imp 198 159
all 199
all 200
+ 26 2
v n14
s 203
* 204 4
s 205
= 202 206
imp 207 8
all 208
imp 209 8
* 2 206
+ 211 25
= 12 212
imp 213 8
all 214
imp 215 8
imp 216 8
imp 210 217
imp 218 8
imp 219 8
imp 201 220
imp 221 8
imp 222 8
imp 119 223
imp 224 8
imp 225 8
all 226
imp 227 8
imp 228 8
all 229
imp 230 8
= 50 91
imp 232 8
all 233
imp 234 8
imp 235 159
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
imp 119 259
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
imp 231 274
imp 275 8
imp 276 8
imp 193 277
imp 278 8
imp 279 8
imp 105 280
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
imp 303 8
= 12 2
imp 304 305
= 12 0
imp 303 307
imp 308 8
imp 306 309
imp 310 8
imp 311 8
imp 298 312
imp 313 8
imp 314 8
all 315
imp 316 8
v n7
s 318
+ 319 2
v n12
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
v n15
+ 332 22
= 333 66
= 50 332
imp 335 8
all 336
imp 337 8
imp 338 159
all 339
all 340
v n13
s 342
* 343 4
s 344
= 164 345
imp 346 8
all 347
imp 348 8
* 2 345
+ 350 44
= 12 351
imp 352 8
all 353
imp 354 8
imp 355 8
imp 349 356
imp 357 8
imp 358 8
imp 341 359
imp 360 8
imp 361 8
imp 119 362
imp 363 8
imp 364 8
all 365
imp 366 8
imp 367 8
all 368
imp 369 8
v n20
= 50 371
imp 372 8
all 373
imp 374 8
imp 375 159
all 376
all 377
v n18
s 379
* 380 4
s 381
= 202 382
imp 383 8
all 384
imp 385 8
* 2 382
+ 387 25
= 12 388
imp 389 8
all 390
imp 391 8
imp 392 8
imp 386 393
imp 394 8
imp 395 8
imp 378 396
imp 397 8
imp 398 8
imp 119 399
imp 400 8
imp 401 8
all 402
imp 403 8
imp 404 8
all 405
imp 406 8
imp 407 274
imp 408 8
imp 409 8
imp 370 410
imp 411 8
imp 412 8
imp 334 413
imp 414 8
imp 415 8
all 416
imp 417 8
imp 418 8
all 419
imp 420 8
imp 421 8
all 422
imp 423 8
imp 424 8
all 425
imp 426 8
imp 331 427
imp 428 8
imp 326 429
imp 430 8
= 22 268
imp 432 8
imp 431 433
imp 434 8
imp 435 8
imp 317 436
imp 437 8
imp 438 8
all 439
imp 440 8
imp 441 8
all 442
imp 443 8
v n17
* 67 445
s 446
= 43 447
imp 448 8
all 449
imp 450 8
* 2 447
+ 452 4
= 379 453
imp 454 8
all 455
imp 456 8
imp 457 8
imp 451 458
imp 459 8
= 12 268
imp 461 8
imp 460 462
imp 463 8
imp 464 8
imp 444 465
imp 466 8
imp 467 8
all 468
imp 469 8
imp 470 8
all 471
imp 472 8
+ 12 4
s 474
+ 475 2
s 23
* 477 25
s 478
= 476 479
imp 480 8
all 481
imp 482 8
* 2 479
+ 484 474
= 44 485
imp 486 8
all 487
imp 488 8
imp 489 8
imp 483 490
imp 491 8
imp 492 8
imp 473 493
imp 494 8
imp 495 8
imp 65 496
imp 497 8
imp 498 8
all 499
imp 500 8
imp 501 8
all 502
imp 503 8
imp 87 504
all 505
imp 506 8
imp 82 507
imp 508 8
imp 509 8
imp 21 510
imp 511 8
imp 512 8
all 513
imp 514 8
imp 515 8
all 516
imp 517 8
imp 518 493
imp 519 8
imp 520 8
imp 65 521
imp 522 8
imp 523 8
all 524
imp 525 8
imp 526 8
all 527
imp 528 8
imp 48 529
all 530
imp 531 8
imp 41 532
imp 533 8
imp 534 8
imp 21 535
imp 536 8
imp 537 8
all 538
imp 539 8
imp 540 8
all 541
imp 542 8
imp 543 8
all 544
imp 545 8
all 546
all 547
all 548
all 549
all 550"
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
= 298 274
imp 299 89
all 300
imp 301 89
imp 302 191
+ 274 1
= 304 296
imp 305 89
all 306
imp 307 89
v n11
+ 309 112
v n20
= 310 311
s 51
+ 313 1
= 314 238
imp 315 89
all 316
imp 317 89
+ 243 51
= 17 319
imp 320 89
all 321
imp 322 89
imp 323 89
imp 318 324
imp 325 89
v n25
= 169 327
imp 328 89
all 329
imp 330 89
* 168 112
s 332
= 7 333
imp 334 89
all 335
imp 336 89
* 1 333
+ 338 5
= 127 339
imp 340 89
all 341
imp 342 89
imp 343 89
imp 337 344
imp 345 89
* 168 5
s 347
+ 348 1
s 168
* 350 112
s 351
= 349 352
imp 353 89
all 354
imp 355 89
* 1 352
+ 357 347
= 127 358
imp 359 89
all 360
imp 361 89
imp 362 89
imp 356 363
imp 364 89
imp 346 365
imp 331 366
all 367
all 368
s 263
+ 370 1
v n23
s 372
* 373 5
s 374
= 371 375
imp 376 89
all 377
imp 378 89
* 1 375
+ 380 263
= 17 381
imp 382 89
all 383
imp 384 89
imp 385 89
imp 379 386
imp 387 89
imp 388 89
imp 369 389
imp 390 89
imp 391 89
imp 326 392
imp 393 89
imp 394 89
all 395
imp 396 89
imp 397 89
all 398
imp 399 89
v n16
= 169 401
imp 402 89
all 403
imp 404 89
imp 405 366
all 406
all 407
s 127
+ 409 1
v n14
s 411
* 412 5
s 413
= 410 414
imp 415 89
all 416
imp 417 89
* 1 414
+ 419 127
= 17 420
imp 421 89
all 422
imp 423 89
imp 424 89
imp 418 425
imp 426 89
imp 427 89
imp 408 428
imp 429 89
imp 430 89
imp 326 431
imp 432 89
imp 433 89
all 434
imp 435 89
imp 436 89
all 437
imp 438 89
= 169 274
imp 440 89
all 441
imp 442 89
imp 443 366
all 444
all 445
v n6
s 447
* 448 5
s 449
= 273 450
imp 451 89
all 452
imp 453 89
* 1 450
+ 455 112
= 17 456
imp 457 89
all 458
imp 459 89
imp 460 89
imp 454 461
imp 462 89
imp 463 89
imp 446 464
imp 465 89
imp 466 89
imp 326 467
imp 468 89
imp 469 89
all 470
imp 471 89
imp 472 89
all 473
imp 474 89
* 59 127
= 476 17
imp 477 89
imp 475 478
imp 479 89
imp 480 89
imp 439 481
imp 482 89
imp 483 89
imp 400 484
imp 485 89
imp 486 89
imp 312 487
imp 488 89
imp 489 89
all 490
imp 491 89
imp 492 89
all 493
imp 494 89
imp 495 89
all 496
imp 497 89
imp 498 89
all 499
imp 500 89
imp 308 501
imp 502 89
imp 303 503
imp 504 89
+ 1 1
= 274 506
imp 507 89
all 508
imp 509 89
imp 510 89
= 17 1
imp 511 512
= 17 0
imp 510 514
imp 515 89
imp 513 516
imp 517 89
imp 518 89
imp 505 519
imp 520 89
imp 521 89
all 522
imp 523 89
v n7
s 525
+ 526 1
v n12
= 527 528
imp 529 89
all 530
imp 531 89
imp 532 191
+ 528 1
= 534 525
imp 535 89
all 536
imp 537 89
v n15
+ 539 112
v n10
= 540 541
= 169 539
imp 543 89
all 544
imp 545 89
imp 546 366
all 547
all 548
v n13
s 550
* 551 5
s 552
= 371 553
imp 554 89
all 555
imp 556 89
* 1 553
+ 558 263
= 17 559
imp 560 89
all 561
imp 562 89
imp 563 89
imp 557 564
imp 565 89
imp 566 89
imp 549 567
imp 568 89
imp 569 89
imp 326 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 575 89
all 576
imp 577 89
= 169 311
imp 579 89
all 580
imp 581 89
imp 582 366
all 583
all 584
v n18
s 586
* 587 5
s 588
= 410 589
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
imp 585 603
imp 604 89
imp 605 89
imp 326 606
imp 607 89
imp 608 89
all 609
imp 610 89
imp 611 89
all 612
imp 613 89
imp 614 481
imp 615 89
imp 616 89
imp 578 617
imp 618 89
imp 619 89
imp 542 620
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
imp 538 634
imp 635 89
imp 533 636
imp 637 89
= 112 59
imp 639 89
imp 638 640
imp 641 89
imp 642 89
imp 524 643
imp 644 89
imp 645 89
all 646
imp 647 89
imp 648 89
all 649
imp 650 89
s 541
* 652 539
s 653
= 7 654
imp 655 89
all 656
imp 657 89
* 1 654
+ 659 5
= 401 660
imp 661 89
all 662
imp 663 89
imp 664 89
imp 658 665
imp 666 89
= 17 59
imp 668 89
imp 667 669
imp 670 89
imp 671 89
imp 651 672
imp 673 89
imp 674 89
all 675
imp 676 89
imp 677 89
all 678
imp 679 89
s 18
+ 681 1
s 256
* 683 127
s 684
= 682 685
imp 686 89
all 687
imp 688 89
* 1 685
+ 690 18
= 263 691
imp 692 89
all 693
imp 694 89
imp 695 89
imp 689 696
imp 697 89
imp 698 89
imp 680 699
imp 700 89
imp 701 89
imp 272 702
imp 703 89
imp 704 89
all 705
imp 706 89
imp 707 89
all 708
imp 709 89
imp 295 710
all 711
imp 712 89
imp 290 713
imp 714 89
imp 715 89
imp 251 716
imp 717 89
imp 718 89
all 719
imp 720 89
imp 721 89
all 722
imp 723 89
imp 724 699
imp 725 89
imp 726 89
imp 272 727
imp 728 89
imp 729 89
all 730
imp 731 89
imp 732 89
all 733
imp 734 89
imp 255 735
all 736
imp 737 89
imp 251 738
imp 739 89
imp 740 89
imp 251 741
imp 742 89
imp 743 89
all 744
imp 745 89
imp 746 89
all 747
imp 748 89
all 749
all 750
all 751
all 752
s 528
+ 754 1
= 755 274
imp 756 89
all 757
imp 758 89
imp 759 191
= 304 528
imp 761 89
all 762
imp 763 89
= 310 539
= 371 589
imp 766 89
all 767
imp 768 89
+ 594 263
= 17 770
imp 771 89
all 772
imp 773 89
imp 774 89
imp 769 775
imp 776 89
imp 777 89
imp 585 778
imp 779 89
imp 780 89
imp 326 781
imp 782 89
imp 783 89
all 784
imp 785 89
imp 786 89
all 787
imp 788 89
imp 789 484
imp 790 89
imp 791 89
imp 765 792
imp 793 89
imp 794 89
all 795
imp 796 89
imp 797 89
all 798
imp 799 89
imp 800 89
all 801
imp 802 89
imp 803 89
all 804
imp 805 89
imp 764 806
imp 807 89
imp 760 808
imp 809 89
imp 810 519
imp 811 89
imp 812 89
all 813
imp 814 89
= 527 541
imp 816 89
all 817
imp 818 89
imp 819 191
+ 541 1
= 821 525
imp 822 89
all 823
imp 824 89
+ 550 112
= 826 541
= 169 586
imp 828 89
all 829
imp 830 89
imp 831 366
all 832
all 833
s 401
* 835 5
s 836
= 410 837
imp 838 89
all 839
imp 840 89
* 1 837
+ 842 127
= 17 843
imp 844 89
all 845
imp 846 89
imp 847 89
imp 841 848
imp 849 89
imp 850 89
imp 834 851
imp 852 89
imp 853 89
imp 326 854
imp 855 89
imp 856 89
all 857
imp 858 89
imp 859 89
all 860
imp 861 89
imp 862 481
imp 863 89
imp 864 89
imp 578 865
imp 866 89
imp 867 89
imp 827 868
imp 869 89
imp 870 89
all 871
imp 872 89
imp 873 89
all 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
imp 825 882
imp 883 89
imp 820 884
imp 885 89
imp 886 640
imp 887 89
imp 888 89
imp 815 889
imp 890 89
imp 891 89
all 892
imp 893 89
imp 894 89
all 895
imp 896 89
* 275 541
s 898
= 7 899
imp 900 89
all 901
imp 902 89
* 1 899
+ 904 5
= 309 905
imp 906 89
all 907
imp 908 89
imp 909 89
imp 903 910
imp 911 89
imp 912 669
imp 913 89
imp 914 89
imp 897 915
imp 916 89
imp 917 89
all 918
imp 919 89
imp 920 89
all 921
imp 922 89
imp 923 699
imp 924 89
imp 925 89
imp 272 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 931 89
all 932
imp 933 89
imp 255 934
all 935
imp 936 89
imp 251 937
imp 938 89
imp 939 89
imp 251 940
imp 941 89
imp 942 89
all 943
imp 944 89
imp 945 89
all 946
imp 947 89
all 948
all 949
all 950
all 951
= 0 0
imp 186 953
+ 127 112
= 955 263
= 169 541
imp 957 89
all 958
imp 959 89
imp 960 366
all 961
all 962
= 371 277
imp 964 89
all 965
imp 966 89
+ 282 263
= 17 968
imp 969 89
all 970
imp 971 89
imp 972 89
imp 967 973
imp 974 89
imp 975 89
imp 963 976
imp 977 89
imp 978 89
imp 326 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 984 89
all 985
imp 986 89
= 169 291
imp 988 89
all 989
imp 990 89
imp 991 366
all 992
all 993
* 526 5
s 995
= 410 996
imp 997 89
all 998
imp 999 89
* 1 996
+ 1001 127
= 17 1002
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
imp 1000 1007
imp 1008 89
imp 1009 89
imp 994 1010
imp 1011 89
imp 1012 89
imp 326 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
imp 1018 89
all 1019
imp 1020 89
* 59 0
= 1022 17
imp 1023 89
imp 475 1024
imp 1025 89
imp 1026 89
imp 1021 1027
imp 1028 89
imp 1029 89
imp 987 1030
imp 1031 89
imp 1032 89
imp 956 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 204 1047
imp 1048 89
imp 954 1049
imp 1050 89
imp 186 1051
all 1052
all 1053
= 169 0
imp 1055 89
all 1056
imp 1057 89
imp 1058 366
all 1059
all 1060
imp 326 89
imp 1061 1062
imp 1063 89
imp 1064 89
imp 326 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
all 1071
imp 1072 89
= 231 17
imp 1074 89
all 1075
imp 1076 89
= 231 5
imp 1078 89
all 1079
imp 1080 89
= 231 69
imp 1082 89
all 1083
imp 1084 89
imp 1081 1085
imp 1077 1086
all 1087
all 1088
* 112 1
= 1090 17
imp 1091 89
all 1092
imp 1093 89
= 1090 69
imp 1095 89
all 1096
imp 1097 89
imp 1094 1098
all 1099
all 1100
all 1101
imp 173 108
all 1103
all 1104
= 25 69
imp 1106 89
all 1107
imp 1108 89
imp 1081 1109
all 1110
all 1111
= 8 112
imp 1113 89
all 1114
imp 1115 89
= 59 17
imp 1117 89
all 1118
imp 1119 89
imp 1116 1120
imp 1081 1121
all 1122
imp 121 89
imp 1123 1124
imp 1125 89
imp 1126 89
imp 1081 1127
imp 1128 89
imp 1129 89
all 1130
imp 1131 89
all 1132
all 1133
= 7 256
imp 1135 89
all 1136
imp 1137 89
* 256 1
+ 1139 5
= 1140 17
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
imp 1138 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
all 1150
all 1151
* 333 1
+ 1153 5
= 1154 127
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
imp 337 1159
imp 1160 89
imp 1161 346
all 1162
all 1163
all 1164
all 1165
imp 346 89
all 1167
imp 1168 89
all 1169
all 1170
all 1171
imp 1081 197
all 1173
* 5 5
* 5 1175
s 1176
= 58 1177
imp 1178 89
all 1179
imp 1180 89
imp 1081 1181
all 1182
* 112 17
* 1184 59
* 148 70
= 1185 1186
all 1187
all 1188
all 1189
all 1190
= 231 127
imp 1192 89
all 1193
imp 1194 89
= 8 127
imp 1196 89
all 1197
imp 1198 89
= 59 263
imp 1200 89
all 1201
imp 1202 89
imp 1199 1203
imp 1081 1204
all 1205
= 25 112
imp 1207 89
all 1208
imp 1209 89
= 7 17
imp 1211 89
all 1212
imp 1213 89
* 168 263
s 1215
* 1216 5
* 256 263
s 1218
* 1219 1
s 1220
= 1217 1221
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1214 1228
imp 1210 1229
imp 1206 1230
imp 1195 1231
all 1232
all 1233
all 1234
all 1235
s 70
* 5 1237
+ 1238 1
* 17 1239
s 1240
s 69
* 1242 1237
= 1241 1243
all 1244
all 1245
all 1246
= 59 112
imp 1248 89
all 1249
imp 1250 89
imp 204 1251
imp 1081 1252
all 1253
= 7 112
imp 1255 89
all 1256
imp 1257 89
* 6 127
s 1259
* 1260 1
* 258 17
s 1262
= 1261 1263
imp 1264 89
all 1265
imp 1266 89
imp 1258 1267
all 1268
imp 1269 89
all 1270
imp 1271 89
imp 1254 1272
imp 1077 1273
all 1274
all 1275
s 1139
+ 1184 5
* 1277 1278
+ 17 1279
* 1 1278
+ 1281 17
* 1282 256
+ 1283 5
= 1280 1284
all 1285
all 1286
all 1287
all 1288
* 258 1
= 1290 5
imp 1291 89
all 1292
imp 1293 89
+ 263 5
= 1295 265
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
imp 262 1300
imp 1301 89
imp 1294 1302
imp 272 1303
all 1304
all 1305
all 1306
all 1307
all 1308
= 231 112
imp 1310 89
all 1311
imp 1312 89
= 59 127
imp 1314 89
all 1315
imp 1316 89
imp 1116 1317
imp 1081 1318
all 1319
= 5 265
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
imp 262 1325
imp 1326 89
= 169 263
imp 1328 89
all 1329
imp 1330 89
* 168 447
s 1332
= 7 1333
imp 1334 89
all 1335
imp 1336 89
* 1 1333
+ 1338 5
= 525 1339
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
imp 1337 1344
imp 1345 89
= 112 1339
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
imp 1337 1351
imp 1352 89
imp 1346 1353
imp 1331 1354
all 1355
all 1356
imp 1357 89
imp 1327 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
imp 1116 1363
imp 1320 1364
imp 1313 1365
all 1366
all 1367
all 1368
all 1369
imp 346 1199
all 1371
all 1372
all 1373
all 1374
imp 200 1214
all 1376
all 1377
= 410 370
imp 1379 89
all 1380
imp 1381 89
* 409 5
+ 1383 112
= 1384 263
* 409 1
+ 1386 17
= 1387 263
imp 1388 204
imp 1385 1389
imp 1382 1390
all 1391
all 1392
all 1393
all 1394
all 1395
all 1396
= 169 256
imp 1398 89
all 1399
imp 1400 89
+ 1139 17
= 1402 127
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
imp 1401 1407
imp 1408 89
= 1140 127
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
imp 1138 1414
imp 1415 89
imp 1416 104
imp 1409 1417
all 1418
all 1419
all 1420
all 1421
imp 346 1161
all 1423
all 1424
all 1425
all 1426
= 7 258
imp 1428 89
all 1429
imp 1430 89
+ 264 5
= 263 1432
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
imp 1431 1437
imp 1438 89
imp 1439 104
imp 272 1440
all 1441
all 1442
all 1443
all 1444
all 1445
= 128 5
imp 1447 89
all 1448
imp 1449 89
* 168 127
s 1451
= 7 1452
imp 1453 89
all 1454
imp 1455 89
* 1 1452
+ 1457 5
= 112 1458
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
imp 1456 1463
imp 1464 89
imp 1346 1465
imp 1331 1466
all 1467
all 1468
imp 1469 89
all 1470
imp 1471 89
imp 1450 1472
imp 1123 1473
imp 1081 1474
all 1475
all 1476
all 1477
all 1478
s 1383
= 273 1480
imp 1481 89
all 1482
imp 1483 89
* 1 1480
+ 1485 112
= 17 1486
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
imp 1484 1491
imp 1492 89
= 169 447
imp 1494 89
all 1495
imp 1496 89
* 168 525
s 1498
= 7 1499
imp 1500 89
all 1501
imp 1502 89
* 1 1499
+ 1504 5
= 274 1505
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
imp 1503 1510
imp 1511 89
imp 1512 346
imp 1497 1513
all 1514
all 1515
imp 1516 89
imp 1493 1517
imp 1518 89
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
all 1525
all 1526
all 1527
all 1528
* 168 274
s 1530
= 7 1531
imp 1532 89
all 1533
imp 1534 89
* 1 1531
+ 1536 5
= 291 1537
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
imp 1535 1542
imp 1543 89
imp 1544 1346
imp 1331 1545
all 1546
all 1547
= 169 112
imp 1549 89
all 1550
imp 1551 89
= 263 1458
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
imp 1456 1557
imp 1558 89
imp 1559 1346
imp 1552 1560
imp 1548 1561
all 1562
all 1563
all 1564
all 1565
all 1566
all 1567
all 1568
imp 1497 366
all 1570
all 1571
imp 1493 89
imp 1572 1573
imp 1574 89
imp 1575 89
imp 326 1576
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
= 169 448
imp 1585 89
all 1586
imp 1587 89
imp 1588 366
all 1589
all 1590
* 409 112
s 1592
+ 1593 1
s 409
* 1595 5
s 1596
= 1594 1597
imp 1598 89
all 1599
imp 1600 89
* 1 1597
+ 1602 1592
= 17 1603
imp 1604 89
all 1605
imp 1606 89
imp 1607 89
imp 1601 1608
imp 1609 89
imp 1610 89
imp 1591 1611
imp 1612 89
imp 1613 89
imp 326 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
imp 1584 1622
all 1623
all 1624
imp 1584 89
all 1626
imp 1627 89
all 1628
+ 263 112
= 1630 447
= 169 309
imp 1632 89
all 1633
imp 1634 89
imp 1635 366
all 1636
all 1637
s 291
* 1639 5
s 1640
= 371 1641
imp 1642 89
all 1643
imp 1644 89
* 1 1641
+ 1646 263
= 17 1647
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
imp 1645 1652
imp 1653 89
imp 1654 89
imp 1638 1655
imp 1656 89
imp 1657 89
imp 326 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
= 410 277
imp 1667 89
all 1668
imp 1669 89
+ 282 127
= 17 1671
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
imp 1670 1676
imp 1677 89
imp 1678 89
imp 963 1679
imp 1680 89
imp 1681 89
imp 326 1682
imp 1683 89
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
= 527 447
imp 1691 89
all 1692
imp 1693 89
= 127 0
imp 1694 1695
+ 447 1
= 1697 525
imp 1698 89
all 1699
imp 1700 89
+ 291 112
= 1702 541
= 169 411
imp 1704 89
all 1705
imp 1706 89
imp 1707 366
all 1708
all 1709
* 754 5
s 1711
= 410 1712
imp 1713 89
all 1714
imp 1715 89
* 1 1712
+ 1717 127
= 17 1718
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
imp 1716 1723
imp 1724 89
imp 1725 89
imp 1710 1726
imp 1727 89
imp 1728 89
imp 326 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
* 59 274
= 1738 17
imp 1739 89
imp 475 1740
imp 1741 89
imp 1742 89
imp 1737 1743
imp 1744 89
imp 1745 89
imp 578 1746
imp 1747 89
imp 1748 89
imp 1703 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
imp 1760 89
all 1761
imp 1762 89
imp 1701 1763
imp 1764 89
imp 1696 1765
imp 1766 89
imp 477 1767
imp 475 1768
imp 1690 1769
imp 1666 1770
imp 1631 1771
all 1772
all 1773
all 1774
all 1775
all 1776
all 1777
all 1778
= 51 0
imp 255 1780
+ 0 112
= 1782 127
= 371 996
imp 1784 89
all 1785
imp 1786 89
+ 1001 263
= 17 1788
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
imp 1787 1793
imp 1794 89
imp 1795 89
imp 994 1796
imp 1797 89
imp 1798 89
imp 326 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
= 410 238
imp 1808 89
all 1809
imp 1810 89
+ 243 127
= 17 1812
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
imp 1811 1817
imp 1818 89
imp 1819 89
imp 1061 1820
imp 1821 89
imp 1822 89
imp 326 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
* 59 51
= 1832 17
imp 1833 89
imp 475 1834
imp 1835 89
imp 1836 89
imp 1831 1837
imp 1838 89
imp 1839 89
imp 1807 1840
imp 1841 89
imp 1842 89
imp 1783 1843
imp 1844 89
imp 1845 89
all 1846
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
imp 97 1857
imp 1858 89
imp 1781 1859
imp 1860 89
all 1861
imp 186 89
imp 1863 204
all 1864
all 1865
= 273 238
imp 1867 89
all 1868
imp 1869 89
+ 243 112
= 17 1871
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
imp 1870 1876
imp 1877 89
imp 1878 89
imp 1061 1879
imp 1880 89
imp 1881 89
imp 326 1882
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
= 1 51
imp 1890 1891
all 1892
= 273 1597
imp 1894 89
all 1895
imp 1896 89
+ 1602 112
= 17 1898
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
imp 1897 1903
imp 1904 89
imp 1905 89
imp 1591 1906
imp 1907 89
imp 1908 89
imp 326 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
= 169 525
imp 1918 89
all 1919
imp 1920 89
imp 1921 366
all 1922
all 1923
* 370 5
s 1925
= 273 1926
imp 1927 89
all 1928
imp 1929 89
* 1 1926
+ 1931 112
= 17 1932
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 1930 1937
imp 1938 89
imp 1939 89
imp 1924 1940
imp 1941 89
imp 1942 89
imp 326 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
* 168 1
= 5 1952
imp 1953 89
imp 1951 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1917 1959
all 1960
all 1961
= 410 1926
imp 1963 89
all 1964
imp 1965 89
+ 1931 127
= 17 1967
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
imp 1966 1972
imp 1973 89
imp 1974 89
imp 1924 1975
imp 1976 89
imp 1977 89
imp 326 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
imp 1951 104
imp 1986 1987
all 1988
all 1989
all 1990
imp 475 477
imp 1690 1992
imp 1666 1993
imp 1631 1994
imp 1767 1995
all 1996
all 1997
all 1998
all 1999
all 2000
all 2001
all 2002
+ 256 17
= 2004 127
= 371 127
imp 2006 89
all 2007
imp 2008 89
= 5 0
imp 2009 2010
= 128 263
imp 2012 89
all 2013
imp 2014 89
+ 525 112
= 2016 274
= 169 550
imp 2018 89
all 2019
imp 2020 89
imp 2021 366
all 2022
all 2023
s 309
* 2025 5
s 2026
= 371 2027
imp 2028 89
all 2029
imp 2030 89
* 1 2027
+ 2032 263
= 17 2033
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
imp 2031 2038
imp 2039 89
imp 2040 89
imp 2024 2041
imp 2042 89
imp 2043 89
imp 326 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
= 169 528
imp 2053 89
all 2054
imp 2055 89
imp 2056 366
all 2057
all 2058
* 652 5
s 2060
= 410 2061
imp 2062 89
all 2063
imp 2064 89
* 1 2061
+ 2066 127
= 17 2067
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
imp 2065 2072
imp 2073 89
imp 2074 89
imp 2059 2075
imp 2076 89
imp 2077 89
imp 326 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
all 2084
imp 2085 89
* 59 263
= 2087 17
imp 2088 89
imp 475 2089
imp 2090 89
imp 2091 89
imp 2086 2092
imp 2093 89
imp 2094 89
imp 2052 2095
imp 2096 89
imp 2097 89
imp 2017 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 2015 2112
imp 2113 89
imp 2011 2114
imp 2115 89
= 371 409
imp 2117 89
all 2118
imp 2119 89
imp 2120 191
= 410 263
imp 2122 89
all 2123
imp 2124 89
+ 526 112
= 2126 274
= 169 754
imp 2128 89
all 2129
imp 2130 89
imp 2131 366
all 2132
all 2133
s 652
* 2135 5
s 2136
= 410 2137
imp 2138 89
all 2139
imp 2140 89
* 1 2137
+ 2142 127
= 17 2143
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
imp 2141 2148
imp 2149 89
imp 2150 89
imp 2134 2151
imp 2152 89
imp 2153 89
imp 326 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2162 481
imp 2163 89
imp 2164 89
imp 2052 2165
imp 2166 89
imp 2167 89
imp 2127 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
imp 2125 2182
imp 2183 89
imp 2121 2184
imp 2185 89
s 370
+ 2187 1
= 2188 409
imp 2189 89
all 2190
imp 2191 89
imp 2192 216
= 2126 275
= 169 551
imp 2195 89
all 2196
imp 2197 89
imp 2198 366
all 2199
all 2200
s 2025
* 2202 5
s 2203
= 371 2204
imp 2205 89
all 2206
imp 2207 89
* 1 2204
+ 2209 263
= 17 2210
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 2208 2215
imp 2216 89
imp 2217 89
imp 2201 2218
imp 2219 89
imp 2220 89
imp 326 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
+ 263 127
* 59 2230
= 2231 17
imp 2232 89
imp 475 2233
imp 2234 89
imp 2235 89
imp 2162 2236
imp 2237 89
imp 2238 89
imp 2229 2239
imp 2240 89
imp 2241 89
imp 2194 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
imp 1382 2256
imp 2257 89
imp 2193 2258
imp 2259 89
imp 2186 2260
imp 2116 2261
imp 2005 2262
all 2263
all 2264
all 2265
all 2266
all 2267
imp 1584 1081
all 2269
all 2270
= 273 17
imp 2272 89
all 2273
imp 2274 89
imp 2275 191
imp 1690 481
imp 2277 89
imp 2278 89
imp 1666 2279
imp 2280 89
imp 2281 89
imp 1631 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 1210 2296
imp 2297 89
imp 2276 2298
imp 2299 89
imp 2300 191
imp 2275 2301
all 2302
all 2303
all 2304
= 410 112
imp 2306 89
all 2307
imp 2308 89
imp 2309 2010
= 113 127
imp 2311 89
all 2312
imp 2313 89
+ 447 112
= 2315 525
= 371 2061
imp 2317 89
all 2318
imp 2319 89
+ 2066 263
= 17 2321
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
imp 2320 2326
imp 2327 89
imp 2328 89
imp 2059 2329
imp 2330 89
imp 2331 89
imp 326 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
= 410 1641
imp 2341 89
all 2342
imp 2343 89
+ 1646 127
= 17 2345
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
imp 2344 2350
imp 2351 89
imp 2352 89
imp 1638 2353
imp 2354 89
imp 2355 89
imp 326 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 2092
imp 2365 89
imp 2366 89
imp 2340 2367
imp 2368 89
imp 2369 89
imp 2316 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
imp 2314 2384
imp 2385 89
imp 2310 2386
imp 2387 89
imp 2309 191
imp 2364 481
imp 2390 89
imp 2391 89
imp 2340 2392
imp 2393 89
imp 2394 89
imp 2316 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2314 2409
imp 2410 89
imp 2389 2411
imp 2412 89
imp 2413 104
imp 2388 2414
all 2415
all 2416
all 2417
all 2418
imp 180 1780
= 955 127
imp 1021 1837
imp 2422 89
imp 2423 89
imp 1807 2424
imp 2425 89
imp 2426 89
imp 2421 2427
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
imp 92 2441
imp 2442 89
imp 2420 2443
imp 2444 89
all 2445
= 410 256
imp 2447 89
all 2448
imp 2449 89
imp 2450 191
= 273 127
imp 2452 89
all 2453
imp 2454 89
+ 448 112
= 2456 525
= 169 2025
imp 2458 89
all 2459
imp 2460 89
imp 2461 366
all 2462
all 2463
s 1639
* 2465 5
s 2466
= 410 2467
imp 2468 89
all 2469
imp 2470 89
* 1 2467
+ 2472 127
= 17 2473
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
imp 2471 2478
imp 2479 89
imp 2480 89
imp 2464 2481
imp 2482 89
imp 2483 89
imp 326 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
imp 2492 481
imp 2493 89
imp 2494 89
imp 2340 2495
imp 2496 89
imp 2497 89
imp 2457 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
imp 2455 2512
imp 2513 89
imp 2451 2514
imp 2515 89
+ 1595 1
= 2517 256
imp 2518 89
all 2519
imp 2520 89
imp 2521 216
= 273 409
imp 2523 89
all 2524
imp 2525 89
= 2456 526
= 371 2137
imp 2528 89
all 2529
imp 2530 89
+ 2142 263
= 17 2532
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
imp 2531 2537
imp 2538 89
imp 2539 89
imp 2134 2540
imp 2541 89
imp 2542 89
imp 326 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2492 2236
imp 2552 89
imp 2553 89
imp 2551 2554
imp 2555 89
imp 2556 89
imp 2527 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 2526 2571
imp 2572 89
imp 2522 2573
imp 2574 89
imp 2516 2575
imp 2388 2576
all 2577
all 2578
all 2579
all 2580
imp 2300 89
all 2582
imp 2583 89
all 2584
all 2585
= 112 506
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
imp 2591 104
imp 2590 2010
imp 2593 89
imp 2592 2594
imp 2595 89
imp 2596 89
imp 2413 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
all 2605
all 2606
= 527 263
imp 2608 89
all 2609
imp 2610 89
imp 2611 191
+ 263 1
= 2613 525
imp 2614 89
all 2615
imp 2616 89
+ 274 112
= 2618 541
= 410 2027
imp 2620 89
all 2621
imp 2622 89
+ 2032 127
= 17 2624
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
imp 2623 2629
imp 2630 89
imp 2631 89
imp 2024 2632
imp 2633 89
imp 2634 89
imp 326 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 2643 481
imp 2644 89
imp 2645 89
imp 578 2646
imp 2647 89
imp 2648 89
imp 2619 2649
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
imp 2660 89
all 2661
imp 2662 89
imp 2617 2663
imp 2664 89
imp 2612 2665
imp 2666 89
= 263 506
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
imp 2672 512
imp 2671 514
imp 2674 89
imp 2673 2675
imp 2676 89
imp 2677 89
imp 2667 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2125 191
= 2613 127
imp 2685 89
all 2686
imp 2687 89
= 2618 525
imp 2340 2646
imp 2690 89
imp 2691 89
imp 2689 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
imp 2688 2706
imp 2707 89
imp 2684 2708
imp 2709 89
imp 2710 669
imp 2711 89
imp 2712 89
imp 2683 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
all 2724
all 2725
all 2726
+ 1639 1
= 2728 274
imp 2729 89
all 2730
imp 2731 89
imp 2732 191
= 304 291
imp 2734 89
all 2735
imp 2736 89
= 310 528
= 169 296
imp 2739 89
all 2740
imp 2741 89
imp 2742 366
all 2743
all 2744
s 539
* 2746 5
s 2747
= 371 2748
imp 2749 89
all 2750
imp 2751 89
* 1 2748
+ 2753 263
= 17 2754
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
imp 2752 2759
imp 2760 89
imp 2761 89
imp 2745 2762
imp 2763 89
imp 2764 89
imp 326 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
imp 2773 484
imp 2774 89
imp 2775 89
imp 2738 2776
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
imp 2737 2790
imp 2791 89
imp 2733 2792
imp 2793 89
imp 2794 519
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 1694 191
imp 1737 481
imp 2801 89
imp 2802 89
imp 578 2803
imp 2804 89
imp 2805 89
imp 1703 2806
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
imp 2817 89
all 2818
imp 2819 89
imp 1701 2820
imp 2821 89
imp 2800 2822
imp 2823 89
imp 2824 640
imp 2825 89
imp 2826 89
imp 2799 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
* 409 525
s 2836
= 7 2837
imp 2838 89
all 2839
imp 2840 89
* 1 2837
+ 2842 5
= 274 2843
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
imp 2841 2848
imp 2849 89
imp 2850 669
imp 2851 89
imp 2852 89
imp 2835 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
all 2864
all 2865
all 2866
all 2867
all 2868
= 7 447
imp 2870 89
all 2871
imp 2872 89
+ 2746 1
= 2874 274
imp 2875 89
all 2876
imp 2877 89
imp 2878 191
= 304 539
imp 2880 89
all 2881
imp 2882 89
= 310 586
= 169 372
imp 2885 89
all 2886
imp 2887 89
imp 2888 366
all 2889
all 2890
v n21
s 2892
* 2893 5
s 2894
= 371 2895
imp 2896 89
all 2897
imp 2898 89
* 1 2895
+ 2900 263
= 17 2901
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
imp 2899 2906
imp 2907 89
imp 2908 89
imp 2891 2909
imp 2910 89
imp 2911 89
imp 326 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2920 484
imp 2921 89
imp 2922 89
imp 2884 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 2883 2937
imp 2938 89
imp 2879 2939
imp 2940 89
imp 2941 519
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
= 527 550
imp 2947 89
all 2948
imp 2949 89
imp 2950 191
+ 550 1
= 2952 525
imp 2953 89
all 2954
imp 2955 89
+ 401 112
= 2957 541
= 169 2892
imp 2959 89
all 2960
imp 2961 89
imp 2962 366
all 2963
all 2964
v n19
s 2966
* 2967 5
s 2968
= 410 2969
imp 2970 89
all 2971
imp 2972 89
* 1 2969
+ 2974 127
= 17 2975
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
imp 2973 2980
imp 2981 89
imp 2982 89
imp 2965 2983
imp 2984 89
imp 2985 89
imp 326 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 2994 481
imp 2995 89
imp 2996 89
imp 578 2997
imp 2998 89
imp 2999 89
imp 2958 3000
imp 3001 89
imp 3002 89
all 3003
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
imp 2956 3014
imp 3015 89
imp 2951 3016
imp 3017 89
imp 3018 640
imp 3019 89
imp 3020 89
imp 2946 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
* 2025 550
s 3030
= 7 3031
imp 3032 89
all 3033
imp 3034 89
* 1 3031
+ 3036 5
= 411 3037
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
imp 3035 3042
imp 3043 89
imp 3044 669
imp 3045 89
imp 3046 89
imp 3029 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 3055 699
imp 3056 89
imp 3057 89
imp 272 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
imp 2873 3066
all 3067
imp 3068 89
imp 1974 3069
imp 3070 89
imp 3071 89
imp 251 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
+ 652 1
= 3081 274
imp 3082 89
all 3083
imp 3084 89
imp 3085 191
= 304 541
imp 3087 89
all 3088
imp 3089 89
= 310 550
= 371 837
imp 3092 89
all 3093
imp 3094 89
+ 842 263
= 17 3096
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
imp 3095 3101
imp 3102 89
imp 3103 89
imp 834 3104
imp 3105 89
imp 3106 89
imp 326 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 3115 484
imp 3116 89
imp 3117 89
imp 3091 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 3090 3132
imp 3133 89
imp 3086 3134
imp 3135 89
imp 3136 519
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
= 527 274
imp 3142 89
all 3143
imp 3144 89
imp 3145 191
= 304 525
imp 3147 89
all 3148
imp 3149 89
= 310 541
imp 578 484
imp 3152 89
imp 3153 89
imp 3151 3154
imp 3155 89
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 3150 3168
imp 3169 89
imp 3146 3170
imp 3171 89
imp 3172 640
imp 3173 89
imp 3174 89
imp 3141 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
* 448 274
s 3184
= 7 3185
imp 3186 89
all 3187
imp 3188 89
* 1 3185
+ 3190 5
= 291 3191
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
imp 3189 3196
imp 3197 89
imp 3198 669
imp 3199 89
imp 3200 89
imp 3183 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
s 955
+ 3210 1
* 2187 5
s 3212
= 3211 3213
imp 3214 89
all 3215
imp 3216 89
* 1 3213
+ 3218 955
= 17 3219
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
imp 3217 3224
imp 3225 89
= 7 448
imp 3227 89
all 3228
imp 3229 89
imp 3230 3066
all 3231
imp 3232 89
imp 3226 3233
imp 3234 89
imp 3235 89
imp 251 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3209 3244
imp 3080 3245
all 3246
all 3247
all 3248
all 3249
all 3250
all 3251
all 3252
= 7 263
imp 3254 89
all 3255
imp 3256 89
+ 412 1
= 3258 274
imp 3259 89
all 3260
imp 3261 89
imp 3262 191
= 304 411
imp 3264 89
all 3265
imp 3266 89
= 310 296
v n22
= 169 3269
imp 3270 89
all 3271
imp 3272 89
imp 3273 366
all 3274
all 3275
s 311
* 3277 5
s 3278
= 371 3279
imp 3280 89
all 3281
imp 3282 89
* 1 3279
+ 3284 263
= 17 3285
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
imp 3283 3290
imp 3291 89
imp 3292 89
imp 3276 3293
imp 3294 89
imp 3295 89
imp 326 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
imp 3304 484
imp 3305 89
imp 3306 89
imp 3268 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
all 3319
imp 3320 89
imp 3267 3321
imp 3322 89
imp 3263 3323
imp 3324 89
imp 3325 519
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
imp 3330 643
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
* 652 528
s 3339
= 7 3340
imp 3341 89
all 3342
imp 3343 89
* 1 3340
+ 3345 5
= 550 3346
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
imp 3344 3351
imp 3352 89
imp 3353 669
imp 3354 89
imp 3355 89
imp 3338 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3364 699
imp 3365 89
imp 3366 89
imp 272 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3257 3375
all 3376
imp 3377 89
imp 1493 3378
imp 3379 89
imp 3380 89
imp 251 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
all 3392
all 3393
all 3394
all 3395
all 3396
= 273 2027
imp 3398 89
all 3399
imp 3400 89
+ 2032 112
= 17 3402
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
imp 3401 3407
imp 3408 89
= 7 528
imp 3410 89
all 3411
imp 3412 89
+ 3277 1
= 3414 274
imp 3415 89
all 3416
imp 3417 89
imp 3418 191
= 304 311
imp 3420 89
all 3421
imp 3422 89
= 310 372
v n28
= 169 3425
imp 3426 89
all 3427
imp 3428 89
imp 3429 366
all 3430
all 3431
v n26
s 3433
* 3434 5
s 3435
= 371 3436
imp 3437 89
all 3438
imp 3439 89
* 1 3436
+ 3441 263
= 17 3442
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
imp 3440 3447
imp 3448 89
imp 3449 89
imp 3432 3450
imp 3451 89
imp 3452 89
imp 326 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3461 484
imp 3462 89
imp 3463 89
imp 3424 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 3423 3478
imp 3479 89
imp 3419 3480
imp 3481 89
imp 3482 519
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3487 643
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
* 652 586
s 3496
= 7 3497
imp 3498 89
all 3499
imp 3500 89
* 1 3497
+ 3502 5
= 2966 3503
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
imp 3501 3508
imp 3509 89
imp 3510 669
imp 3511 89
imp 3512 89
imp 3495 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 3521 699
imp 3522 89
imp 3523 89
imp 272 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 3413 3532
all 3533
imp 3534 89
imp 3409 3535
imp 3536 89
imp 3537 89
imp 251 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 3546 699
imp 3547 89
imp 3548 89
imp 272 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 2873 3557
all 3558
imp 3559 89
imp 1974 3560
imp 3561 89
imp 3562 89
imp 251 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
= 7 525
imp 3572 89
all 3573
imp 3574 89
imp 2946 643
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
* 652 550
s 3584
= 7 3585
imp 3586 89
all 3587
imp 3588 89
* 1 3585
+ 3590 5
= 411 3591
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
imp 3589 3596
imp 3597 89
imp 3598 669
imp 3599 89
imp 3600 89
imp 3583 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3609 699
imp 3610 89
imp 3611 89
imp 272 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3575 3620
all 3621
imp 3622 89
imp 463 3623
imp 3624 89
imp 3625 89
imp 251 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 3230 3557
all 3635
imp 3636 89
imp 3226 3637
imp 3638 89
imp 3639 89
imp 251 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3634 3648
imp 3571 3649
all 3650
all 3651
all 3652
all 3653
all 3654
all 3655
all 3656
= 273 2061
imp 3658 89
all 3659
imp 3660 89
+ 2066 112
= 17 3662
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
imp 3661 3667
imp 3668 89
= 7 309
imp 3670 89
all 3671
imp 3672 89
+ 2967 1
= 3674 274
imp 3675 89
all 3676
imp 3677 89
imp 3678 191
= 304 2966
imp 3680 89
all 3681
imp 3682 89
= 310 3269
v n27
= 169 3685
imp 3686 89
all 3687
imp 3688 89
imp 3689 366
all 3690
all 3691
s 327
* 3693 5
s 3694
= 371 3695
imp 3696 89
all 3697
imp 3698 89
* 1 3695
+ 3700 263
= 17 3701
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
imp 3699 3706
imp 3707 89
imp 3708 89
imp 3692 3709
imp 3710 89
imp 3711 89
imp 326 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
imp 3720 484
imp 3721 89
imp 3722 89
imp 3684 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 3683 3737
imp 3738 89
imp 3679 3739
imp 3740 89
imp 3741 519
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3746 643
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
* 652 296
s 3755
= 7 3756
imp 3757 89
all 3758
imp 3759 89
* 1 3756
+ 3761 5
= 586 3762
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
imp 3760 3767
imp 3768 89
imp 3769 669
imp 3770 89
imp 3771 89
imp 3754 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3780 699
imp 3781 89
imp 3782 89
imp 272 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3673 3791
all 3792
imp 3793 89
imp 3669 3794
imp 3795 89
imp 3796 89
imp 251 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
imp 3805 699
imp 3806 89
imp 3807 89
imp 272 3808
imp 3809 89
imp 3810 89
all 3811
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
imp 3257 3816
all 3817
imp 3818 89
imp 1493 3819
imp 3820 89
imp 3821 89
imp 251 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
= 7 370
imp 3834 89
all 3835
imp 3836 89
imp 3837 3816
all 3838
imp 3839 89
imp 1905 3840
imp 3841 89
imp 3842 89
imp 251 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
imp 3833 3854
all 3855
= 273 1641
imp 3857 89
all 3858
imp 3859 89
+ 1646 112
= 17 3861
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
imp 3860 3866
imp 3867 89
= 7 541
imp 3869 89
all 3870
imp 3871 89
+ 587 1
= 3873 274
imp 3874 89
all 3875
imp 3876 89
imp 3877 191
= 304 586
imp 3879 89
all 3880
imp 3881 89
= 310 2892
= 169 3433
imp 3884 89
all 3885
imp 3886 89
imp 3887 366
all 3888
all 3889
v n24
s 3891
* 3892 5
s 3893
= 371 3894
imp 3895 89
all 3896
imp 3897 89
* 1 3894
+ 3899 263
= 17 3900
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
imp 3898 3905
imp 3906 89
imp 3907 89
imp 3890 3908
imp 3909 89
imp 3910 89
imp 326 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 3919 484
imp 3920 89
imp 3921 89
imp 3883 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3882 3936
imp 3937 89
imp 3878 3938
imp 3939 89
imp 3940 519
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 3945 643
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
* 652 401
s 3954
= 7 3955
imp 3956 89
all 3957
imp 3958 89
* 1 3955
+ 3960 5
= 296 3961
imp 3962 89
all 3963
imp 3964 89
imp 3965 89
imp 3959 3966
imp 3967 89
imp 3968 669
imp 3969 89
imp 3970 89
imp 3953 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
imp 3979 699
imp 3980 89
imp 3981 89
imp 272 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
imp 3872 3990
all 3991
imp 3992 89
imp 3868 3993
imp 3994 89
imp 3995 89
imp 251 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 4004 699
imp 4005 89
imp 4006 89
imp 272 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
imp 255 4015
all 4016
imp 4017 89
imp 1878 4018
imp 4019 89
imp 4020 89
imp 251 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
ind 3833
hyp
spec 4030 0 4034
imp 295 3990
all 4036
imp 4037 89
imp 290 4038
imp 4039 89
imp 4040 89
imp 251 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
imp 4049 699
imp 4050 89
imp 4051 89
imp 272 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
imp 255 4060
all 4061
imp 4062 89
imp 251 4063
imp 4064 89
imp 4065 89
imp 251 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 651 3772
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
imp 4082 699
imp 4083 89
imp 4084 89
imp 272 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
imp 295 4093
all 4094
imp 4095 89
imp 290 4096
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
imp 4107 699
imp 4108 89
imp 4109 89
imp 272 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 255 4118
all 4119
imp 4120 89
imp 251 4121
imp 4122 89
imp 4123 89
imp 251 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
all 4130
imp 4131 89
all 4132
= 2966 660
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
imp 658 4138
imp 4139 89
imp 4140 669
imp 4141 89
imp 4142 89
imp 651 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4151 699
imp 4152 89
imp 4153 89
imp 272 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 295 4162
all 4163
imp 4164 89
imp 290 4165
imp 4166 89
imp 4167 89
imp 251 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4176 699
imp 4177 89
imp 4178 89
imp 272 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
imp 255 4187
all 4188
imp 4189 89
imp 251 4190
imp 4191 89
imp 4192 89
imp 251 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
all 4201
all 4202
spec 752 112 4034
spec 4203 17 4204
spec 4133 5 4205
spec 4074 1 4206
mp 749 4035 4207
intro 4208
mp 4032 4033 4209
= 273 3213
imp 4211 89
all 4212
imp 4213 89
+ 3218 112
= 17 4215
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
imp 4214 4220
imp 4221 89
imp 4222 3637
imp 4223 89
imp 4224 89
imp 251 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 3634 89
all 4237
+ 835 1
= 4239 274
imp 4240 89
all 4241
imp 4242 89
imp 4243 191
= 304 401
imp 4245 89
all 4246
imp 4247 89
= 310 2966
= 169 3891
imp 4250 89
all 4251
imp 4252 89
imp 4253 366
all 4254
all 4255
s 3269
* 4257 5
s 4258
= 371 4259
imp 4260 89
all 4261
imp 4262 89
* 1 4259
+ 4264 263
= 17 4265
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
imp 4263 4270
imp 4271 89
imp 4272 89
imp 4256 4273
imp 4274 89
imp 4275 89
imp 326 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 484
imp 4285 89
imp 4286 89
imp 4249 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 4248 4301
imp 4302 89
imp 4244 4303
imp 4304 89
imp 4305 519
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4310 3021
imp 4311 89
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
* 2025 411
s 4319
= 7 4320
imp 4321 89
all 4322
imp 4323 89
* 1 4320
+ 4325 5
= 539 4326
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
imp 4324 4331
imp 4332 89
imp 4333 669
imp 4334 89
imp 4335 89
imp 4318 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 4344 699
imp 4345 89
imp 4346 89
imp 272 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
imp 3257 4355
all 4356
imp 4357 89
imp 1493 4358
imp 4359 89
imp 4360 89
imp 251 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 3257 710
all 4373
imp 4374 89
imp 1493 4375
imp 4376 89
imp 4377 89
imp 251 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
all 4389
imp 3338 3971
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 4398 699
imp 4399 89
imp 4400 89
imp 272 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 3257 4409
all 4410
imp 4411 89
imp 1493 4412
imp 4413 89
imp 4414 89
imp 251 4415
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
all 4426
all 4427
= 586 3346
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
imp 3344 4433
imp 4434 89
imp 4435 669
imp 4436 89
imp 4437 89
imp 3338 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 4446 699
imp 4447 89
imp 4448 89
imp 272 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
imp 3257 4457
all 4458
imp 4459 89
imp 1493 4460
imp 4461 89
imp 4462 89
imp 251 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
all 4474
all 4475
all 4476
spec 3396 263 4034
spec 4477 127 4478
spec 4428 112 4479
spec 4390 5 4480
spec 4372 17 4481
s 448
* 4483 5
s 4484
= 273 4485
imp 4486 89
all 4487
imp 4488 89
* 1 4485
+ 4490 112
= 17 4491
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
imp 4489 4496
imp 4497 89
= 7 526
imp 4499 89
all 4500
imp 4501 89
= 273 1712
imp 4503 89
all 4504
imp 4505 89
+ 1717 112
= 17 4507
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
imp 4506 4512
imp 4513 89
= 7 550
imp 4515 89
all 4516
imp 4517 89
+ 2893 1
= 4519 274
imp 4520 89
all 4521
imp 4522 89
imp 4523 191
= 304 2892
imp 4525 89
all 4526
imp 4527 89
= 310 3891
v n29
= 169 4530
imp 4531 89
all 4532
imp 4533 89
imp 4534 366
all 4535
all 4536
s 3685
* 4538 5
s 4539
= 371 4540
imp 4541 89
all 4542
imp 4543 89
* 1 4540
+ 4545 263
= 17 4546
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
imp 4544 4551
imp 4552 89
imp 4553 89
imp 4537 4554
imp 4555 89
imp 4556 89
imp 326 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
imp 4565 484
imp 4566 89
imp 4567 89
imp 4529 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
imp 4528 4582
imp 4583 89
imp 4524 4584
imp 4585 89
imp 4586 519
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
imp 4591 643
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
* 652 2966
s 4600
= 7 4601
imp 4602 89
all 4603
imp 4604 89
* 1 4601
+ 4606 5
= 311 4607
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
imp 4605 4612
imp 4613 89
imp 4614 669
imp 4615 89
imp 4616 89
imp 4599 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 4625 699
imp 4626 89
imp 4627 89
imp 272 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 4518 4636
all 4637
imp 4638 89
imp 4514 4639
imp 4640 89
imp 4641 89
imp 251 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
imp 4650 699
imp 4651 89
imp 4652 89
imp 272 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
imp 4502 4661
all 4662
imp 4663 89
imp 4498 4664
imp 4665 89
imp 4666 89
imp 251 4667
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
spec 4676 8 4034
= 371 450
imp 4680 89
all 4681
imp 4682 89
+ 455 263
= 17 4684
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
imp 4683 4689
imp 4690 89
imp 3575 4661
all 4692
imp 4693 89
imp 4691 4694
imp 4695 89
imp 4696 89
imp 251 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
= 273 996
imp 4706 89
all 4707
imp 4708 89
+ 1001 112
= 17 4710
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
imp 4709 4715
imp 4716 89
= 7 274
imp 4718 89
all 4719
imp 4720 89
imp 4721 4355
all 4722
imp 4723 89
imp 4717 4724
imp 4725 89
imp 4726 89
imp 251 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
s 1630
+ 4736 1
= 4737 4485
imp 4738 89
all 4739
imp 4740 89
+ 4490 1630
= 17 4742
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
imp 4741 4747
imp 4748 89
imp 4749 4664
imp 4750 89
imp 4751 89
imp 251 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
imp 4735 4760
imp 4705 4761
= 273 553
imp 4763 89
all 4764
imp 4765 89
+ 558 112
= 17 4767
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
imp 4766 4772
imp 4773 89
= 7 411
imp 4775 89
all 4776
imp 4777 89
+ 4257 1
= 4779 274
imp 4780 89
all 4781
imp 4782 89
imp 4783 191
= 304 3269
imp 4785 89
all 4786
imp 4787 89
= 310 327
v n30
= 169 4790
imp 4791 89
all 4792
imp 4793 89
imp 4794 366
all 4795
all 4796
s 3425
* 4798 5
s 4799
= 371 4800
imp 4801 89
all 4802
imp 4803 89
* 1 4800
+ 4805 263
= 17 4806
imp 4807 89
all 4808
imp 4809 89
imp 4810 89
imp 4804 4811
imp 4812 89
imp 4813 89
imp 4797 4814
imp 4815 89
imp 4816 89
imp 326 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
imp 4825 484
imp 4826 89
imp 4827 89
imp 4789 4828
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
imp 4839 89
all 4840
imp 4841 89
imp 4788 4842
imp 4843 89
imp 4784 4844
imp 4845 89
imp 4846 519
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 4851 643
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
* 652 311
s 4860
= 7 4861
imp 4862 89
all 4863
imp 4864 89
* 1 4861
+ 4866 5
= 2892 4867
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
imp 4865 4872
imp 4873 89
imp 4874 669
imp 4875 89
imp 4876 89
imp 4859 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
imp 4885 699
imp 4886 89
imp 4887 89
imp 272 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
imp 4778 4896
all 4897
imp 4898 89
imp 4774 4899
imp 4900 89
imp 4901 89
imp 251 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
imp 4907 89
all 4908
imp 4909 89
imp 4910 699
imp 4911 89
imp 4912 89
imp 272 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4721 4921
all 4922
imp 4923 89
imp 1009 4924
imp 4925 89
imp 4926 89
imp 251 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
= 527 411
imp 4936 89
all 4937
imp 4938 89
imp 4939 191
+ 411 1
= 4941 525
imp 4942 89
all 4943
imp 4944 89
+ 296 112
= 4946 541
= 410 3279
imp 4948 89
all 4949
imp 4950 89
+ 3284 127
= 17 4952
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
imp 4951 4957
imp 4958 89
imp 4959 89
imp 3276 4960
imp 4961 89
imp 4962 89
imp 326 4963
imp 4964 89
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
imp 4971 481
imp 4972 89
imp 4973 89
imp 578 4974
imp 4975 89
imp 4976 89
imp 4947 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
imp 4945 4991
imp 4992 89
imp 4940 4993
imp 4994 89
imp 4995 640
imp 4996 89
imp 4997 89
imp 524 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
* 754 539
s 5007
= 7 5008
imp 5009 89
all 5010
imp 5011 89
* 1 5008
+ 5013 5
= 401 5014
imp 5015 89
all 5016
imp 5017 89
imp 5018 89
imp 5012 5019
imp 5020 89
imp 5021 669
imp 5022 89
imp 5023 89
imp 5006 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
imp 5032 699
imp 5033 89
imp 5034 89
imp 272 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
imp 295 5043
all 5044
imp 5045 89
imp 290 5046
imp 5047 89
imp 5048 89
imp 251 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
s 526
* 5058 5
s 5059
= 3211 5060
imp 5061 89
all 5062
imp 5063 89
* 1 5060
+ 5065 955
= 17 5066
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
imp 5064 5071
imp 5072 89
= 7 275
imp 5074 89
all 5075
imp 5076 89
imp 5077 4921
all 5078
imp 5079 89
imp 5073 5080
imp 5081 89
imp 5082 89
imp 251 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 5057 5091
imp 4935 5092
all 5093
= 273 414
imp 5095 89
all 5096
imp 5097 89
+ 419 112
= 17 5099
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
imp 5098 5104
imp 5105 89
= 7 539
imp 5107 89
all 5108
imp 5109 89
+ 373 1
= 5111 274
imp 5112 89
all 5113
imp 5114 89
imp 5115 191
= 304 372
imp 5117 89
all 5118
imp 5119 89
= 310 3433
v n31
= 169 5122
imp 5123 89
all 5124
imp 5125 89
imp 5126 366
all 5127
all 5128
s 4530
* 5130 5
s 5131
= 371 5132
imp 5133 89
all 5134
imp 5135 89
* 1 5132
+ 5137 263
= 17 5138
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
imp 5136 5143
imp 5144 89
imp 5145 89
imp 5129 5146
imp 5147 89
imp 5148 89
imp 326 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 5157 484
imp 5158 89
imp 5159 89
imp 5121 5160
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
imp 5171 89
all 5172
imp 5173 89
imp 5120 5174
imp 5175 89
imp 5116 5176
imp 5177 89
imp 5178 519
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
imp 5183 643
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
* 652 2892
s 5192
= 7 5193
imp 5194 89
all 5195
imp 5196 89
* 1 5193
+ 5198 5
= 3269 5199
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
imp 5197 5204
imp 5205 89
imp 5206 669
imp 5207 89
imp 5208 89
imp 5191 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 5217 699
imp 5218 89
imp 5219 89
imp 272 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
imp 5110 5228
all 5229
imp 5230 89
imp 5106 5231
imp 5232 89
imp 5233 89
imp 251 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 5242 699
imp 5243 89
imp 5244 89
imp 272 5245
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
imp 2873 5253
all 5254
imp 5255 89
imp 1974 5256
imp 5257 89
imp 5258 89
imp 251 5259
imp 5260 89
imp 5261 89
all 5262
imp 5263 89
imp 5264 89
all 5265
imp 5266 89
imp 3230 5253
all 5268
imp 5269 89
imp 3226 5270
imp 5271 89
imp 5272 89
imp 251 5273
imp 5274 89
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
imp 4004 5281
imp 5267 5282
all 5283
all 5284
+ 3892 1
= 5286 274
imp 5287 89
all 5288
imp 5289 89
imp 5290 191
= 304 3891
imp 5292 89
all 5293
imp 5294 89
= 310 3685
v n32
= 169 5297
imp 5298 89
all 5299
imp 5300 89
imp 5301 366
all 5302
all 5303
s 4790
* 5305 5
s 5306
= 371 5307
imp 5308 89
all 5309
imp 5310 89
* 1 5307
+ 5312 263
= 17 5313
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
imp 5311 5318
imp 5319 89
imp 5320 89
imp 5304 5321
imp 5322 89
imp 5323 89
imp 326 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 5332 484
imp 5333 89
imp 5334 89
imp 5296 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
imp 5295 5349
imp 5350 89
imp 5291 5351
imp 5352 89
imp 5353 519
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
imp 5358 643
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
* 652 3269
s 5367
= 7 5368
imp 5369 89
all 5370
imp 5371 89
* 1 5368
+ 5373 5
= 372 5374
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
imp 5372 5379
imp 5380 89
imp 5381 669
imp 5382 89
imp 5383 89
imp 5366 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
imp 5392 699
imp 5393 89
imp 5394 89
imp 272 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
imp 3413 5403
all 5404
imp 5405 89
imp 3409 5406
imp 5407 89
imp 5408 89
imp 251 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
all 5415
imp 5416 89
imp 5417 699
imp 5418 89
imp 5419 89
imp 272 5420
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
imp 5425 89
all 5426
imp 5427 89
imp 2873 5428
all 5429
imp 5430 89
imp 1974 5431
imp 5432 89
imp 5433 89
imp 251 5434
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 3575 3791
all 5443
imp 5444 89
imp 463 5445
imp 5446 89
imp 5447 89
imp 251 5448
imp 5449 89
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
imp 3230 5428
all 5457
imp 5458 89
imp 3226 5459
imp 5460 89
imp 5461 89
imp 251 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 5456 5470
imp 5442 5471
all 5472
all 5473
all 5474
* 652 372
s 5476
= 7 5477
imp 5478 89
all 5479
imp 5480 89
* 1 5477
+ 5482 5
= 3891 5483
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
imp 5481 5488
imp 5489 89
imp 5490 669
imp 5491 89
imp 5492 89
imp 3495 5493
imp 5494 89
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
imp 5501 699
imp 5502 89
imp 5503 89
imp 272 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
all 5510
imp 5511 89
imp 3413 5512
all 5513
imp 5514 89
imp 3409 5515
imp 5516 89
imp 5517 89
imp 251 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
imp 5526 699
imp 5527 89
imp 5528 89
imp 272 5529
imp 5530 89
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
all 5535
imp 5536 89
imp 2873 5537
all 5538
imp 5539 89
imp 1974 5540
imp 5541 89
imp 5542 89
imp 251 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
imp 3583 3513
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
imp 5559 699
imp 5560 89
imp 5561 89
imp 272 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 3575 5570
all 5571
imp 5572 89
imp 463 5573
imp 5574 89
imp 5575 89
imp 251 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
imp 3230 5537
all 5585
imp 5586 89
imp 3226 5587
imp 5588 89
imp 5589 89
imp 251 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5584 5598
imp 5551 5599
all 5600
all 5601
all 5602
all 5603
= 327 3503
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
imp 3501 5609
imp 5610 89
imp 5611 669
imp 5612 89
imp 5613 89
imp 3495 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
imp 5622 699
imp 5623 89
imp 5624 89
imp 272 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
imp 3413 5633
all 5634
imp 5635 89
imp 3409 5636
imp 5637 89
imp 5638 89
imp 251 5639
imp 5640 89
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
all 5645
imp 5646 89
imp 5647 699
imp 5648 89
imp 5649 89
imp 272 5650
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
imp 2873 5658
all 5659
imp 5660 89
imp 1974 5661
imp 5662 89
imp 5663 89
imp 251 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
= 311 3591
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
imp 3589 5677
imp 5678 89
imp 5679 669
imp 5680 89
imp 5681 89
imp 3583 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
imp 5690 699
imp 5691 89
imp 5692 89
imp 272 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
imp 3575 5701
all 5702
imp 5703 89
imp 463 5704
imp 5705 89
imp 5706 89
imp 251 5707
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
imp 3230 5658
all 5716
imp 5717 89
imp 3226 5718
imp 5719 89
imp 5720 89
imp 251 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
imp 5715 5729
imp 5672 5730
all 5731
all 5732
all 5733
all 5734
all 5735
spec 3656 447 4034
spec 5736 263 5737
spec 5604 127 5738
spec 5475 112 5739
spec 5285 17 5740
spec 5094 5 5741
spec 4762 1 5742
mp 3571 5743 4034
mp 3634 5744 4034
mp 3648 4679 5745
intro 5746
mp 4678 4034 5747
intro 5748
gen 5749
mp 4238 4482 5750
intro 5751
dne 5752
mp 4236 4034 5753
intro 5754
gen 5755
mp 3832 4034 5756
intro 5757
dne 5758
intro 5759
gen 5760
mp 3856 4210 5761
gen 5762
gen 5763
gen 5764
gen 5765
intro 5766
s 2230
+ 5768 1
= 5769 4485
imp 5770 89
all 5771
imp 5772 89
+ 4490 2230
= 17 5774
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
imp 5773 5779
imp 5780 89
imp 5781 4664
imp 5782 89
imp 5783 89
imp 251 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
+ 447 263
s 5793
+ 5794 1
= 5795 5060
imp 5796 89
all 5797
imp 5798 89
+ 5065 5793
= 17 5800
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
imp 5799 5805
imp 5806 89
imp 5807 5080
imp 5808 89
imp 5809 89
imp 251 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
= 169 1639
imp 5819 89
all 5820
imp 5821 89
= 7 1216
imp 5823 89
all 5824
imp 5825 89
* 1 1216
+ 5827 5
= 447 5828
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
imp 5826 5833
imp 5834 89
imp 5835 346
imp 5822 5836
all 5837
all 5838
imp 5839 89
imp 5807 5840
imp 5841 89
imp 5842 89
all 5843
imp 5844 89
imp 5845 89
all 5846
s 275
* 5848 5
s 5849
= 273 5850
imp 5851 89
all 5852
imp 5853 89
* 1 5850
+ 5855 112
= 17 5856
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
imp 5854 5861
imp 5862 89
= 169 652
imp 5864 89
all 5865
imp 5866 89
imp 1346 346
imp 5867 5868
all 5869
all 5870
imp 5871 89
imp 5863 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
+ 112 17
= 291 1505
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
imp 1503 5886
imp 5887 89
imp 5888 346
imp 1497 5889
all 5890
all 5891
imp 5892 89
imp 1493 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
all 5901
all 5902
spec 1528 5 4034
spec 5903 1 5904
spec 1526 409 5905
spec 5880 5881 5906
+ 525 447
s 5908
+ 5909 1
= 5910 5850
imp 5911 89
all 5912
imp 5913 89
+ 5855 5908
= 17 5915
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
imp 5914 5920
imp 5921 89
= 7 1639
imp 5923 89
all 5924
imp 5925 89
imp 5926 5253
all 5927
imp 5928 89
imp 5922 5929
imp 5930 89
imp 5931 89
imp 251 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
+ 274 525
s 5941
+ 5942 1
= 5943 2467
imp 5944 89
all 5945
imp 5946 89
+ 2472 5941
= 17 5948
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
imp 5947 5953
imp 5954 89
= 7 652
imp 5956 89
all 5957
imp 5958 89
= 273 2748
imp 5960 89
all 5961
imp 5962 89
+ 2753 112
= 17 5964
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
imp 5963 5969
imp 5970 89
= 7 401
imp 5972 89
all 5973
imp 5974 89
imp 5975 5403
all 5976
imp 5977 89
imp 5971 5978
imp 5979 89
imp 5980 89
imp 251 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
imp 5989 699
imp 5990 89
imp 5991 89
imp 272 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
imp 5959 6000
all 6001
imp 6002 89
imp 5955 6003
imp 6004 89
imp 6005 89
imp 251 6006
imp 6007 89
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
all 6012
imp 6013 89
= 112 244
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
imp 242 6019
imp 6020 89
= 112 5915
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
imp 5914 6026
imp 6027 89
= 447 265
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
imp 262 6033
imp 6034 89
= 447 691
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
imp 689 6040
imp 6041 89
imp 6042 89
imp 5242 6043
imp 6044 89
imp 6045 89
imp 6035 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
imp 5926 6054
all 6055
imp 6056 89
imp 6028 6057
imp 6058 89
imp 6059 89
imp 6021 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
spec 6012 5 4034
spec 6063 1 4034
* 51 112
s 6068
= 231 6069
imp 6070 89
all 6071
imp 6072 89
* 1 6069
+ 6074 0
= 127 6075
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
imp 6073 6080
imp 6081 89
= 231 526
imp 6083 89
all 6084
imp 6085 89
= 231 275
imp 6087 89
all 6088
imp 6089 89
* 51 127
s 6091
= 7 6092
imp 6093 89
all 6094
imp 6095 89
* 1 6092
+ 6097 5
= 263 6098
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
imp 6096 6103
imp 6104 89
* 51 17
s 6106
= 7 6107
imp 6108 89
all 6109
imp 6110 89
* 1 6107
+ 6112 5
= 112 6113
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
imp 6111 6118
imp 6119 89
imp 6105 6120
imp 6090 6121
spec 5838 0 4034
spec 6122 0 6123
spec 235 447 4034
mp 6086 6124 6125
mp 6082 6126 4034
mp 251 4034 6127
mp 5807 4034 4034
= 1 525
imp 6130 89
* 256 447
s 6132
= 169 6133
imp 6134 89
all 6135
imp 6136 89
* 1 6133
+ 6138 17
= 525 6139
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
imp 6137 6144
imp 6145 89
* 683 447
s 6147
= 682 6148
imp 6149 89
all 6150
imp 6151 89
* 1 6148
+ 6153 18
= 525 6154
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
imp 6152 6159
imp 6160 89
imp 6161 89
imp 4910 6162
imp 6163 89
imp 6164 89
imp 6146 6165
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
all 6171
* 256 525
s 6173
= 169 6174
imp 6175 89
all 6176
imp 6177 89
* 1 6174
+ 6179 17
= 274 6180
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
imp 6178 6185
imp 6186 89
* 683 525
s 6188
= 682 6189
imp 6190 89
all 6191
imp 6192 89
* 1 6189
+ 6194 18
= 274 6195
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
imp 6193 6200
imp 6201 89
imp 6202 89
imp 5242 6203
imp 6204 89
imp 6205 89
imp 6187 6206
imp 6207 89
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
all 6212
imp 6213 89
imp 295 6214
spec 6215 1 4034
mp 4721 6216 4034
* 409 263
s 6218
= 169 6219
imp 6220 89
all 6221
imp 6222 89
* 1 6219
+ 6224 17
= 447 6225
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
imp 6223 6230
imp 6231 89
imp 5183 3021
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
* 2025 2892
s 6241
= 7 6242
imp 6243 89
all 6244
imp 6245 89
* 1 6242
+ 6247 5
= 3269 6248
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
imp 6246 6253
imp 6254 89
imp 6255 669
imp 6256 89
imp 6257 89
imp 6240 6258
imp 6259 89
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
all 6264
imp 6265 89
imp 6266 699
imp 6267 89
imp 6268 89
imp 272 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
imp 6274 89
all 6275
imp 6276 89
imp 5110 6277
all 6278
imp 6279 89
imp 5106 6280
imp 6281 89
imp 6282 89
imp 251 6283
imp 6284 89
imp 6285 89
all 6286
imp 6287 89
imp 6288 89
all 6289
imp 6290 89
* 1595 263
s 6292
= 682 6293
imp 6294 89
all 6295
imp 6296 89
* 1 6293
+ 6298 18
= 447 6299
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
imp 6297 6304
imp 6305 89
imp 6306 89
imp 6291 6307
imp 6308 89
imp 6309 89
imp 6232 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
* 370 447
s 6319
= 169 6320
imp 6321 89
all 6322
imp 6323 89
* 1 6320
+ 6325 17
= 525 6326
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
imp 6324 6331
imp 6332 89
imp 5358 4998
imp 6334 89
imp 6335 89
all 6336
imp 6337 89
imp 6338 89
all 6339
imp 6340 89
* 754 3269
s 6342
= 7 6343
imp 6344 89
all 6345
imp 6346 89
* 1 6343
+ 6348 5
= 372 6349
imp 6350 89
all 6351
imp 6352 89
imp 6353 89
imp 6347 6354
imp 6355 89
imp 6356 669
imp 6357 89
imp 6358 89
imp 6341 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
imp 6364 89
all 6365
imp 6366 89
imp 6367 699
imp 6368 89
imp 6369 89
imp 272 6370
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
all 6376
imp 6377 89
imp 5975 6378
all 6379
imp 6380 89
imp 5971 6381
imp 6382 89
imp 6383 89
imp 251 6384
imp 6385 89
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
* 2187 447
s 6393
= 682 6394
imp 6395 89
all 6396
imp 6397 89
* 1 6394
+ 6399 18
= 525 6400
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
imp 6398 6405
imp 6406 89
imp 6407 89
imp 6392 6408
imp 6409 89
imp 6410 89
imp 6333 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
= 273 6219
imp 6420 89
all 6421
imp 6422 89
+ 6224 112
= 447 6424
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
imp 6423 6429
imp 6430 89
s 135
+ 6432 1
= 6433 6293
imp 6434 89
all 6435
imp 6436 89
+ 6298 135
= 447 6438
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
imp 6437 6443
imp 6444 89
imp 6445 89
imp 6291 6446
imp 6447 89
imp 6448 89
imp 6431 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
spec 6417 5 4034
spec 6452 1 4034
= 273 652
imp 6457 89
all 6458
imp 6459 89
= 410 2025
imp 6461 89
all 6462
imp 6463 89
= 7 6219
imp 6465 89
all 6466
imp 6467 89
+ 6224 5
= 447 6469
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
imp 6468 6474
imp 6475 89
imp 2850 6476
imp 6464 6477
imp 2131 1545
all 6479
spec 6480 17 4034
spec 6478 5 6481
mp 6460 6482 4034
mp 6146 6483 4034
mp 272 4034 6484
mp 4910 4034 4034
+ 683 1
= 6487 652
imp 6488 89
all 6489
imp 6490 89
= 2517 2025
imp 6492 89
all 6493
imp 6494 89
* 1595 525
s 6496
= 7 6497
imp 6498 89
all 6499
imp 6500 89
* 1 6497
+ 6502 5
= 274 6503
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
imp 6501 6508
imp 6509 89
= 7 6293
imp 6511 89
all 6512
imp 6513 89
+ 6298 5
= 447 6515
imp 6516 89
all 6517
imp 6518 89
imp 6519 89
imp 6514 6520
imp 6521 89
imp 6510 6522
imp 6495 6523
spec 6480 168 4034
spec 6524 8 6525
= 273 541
imp 6527 89
all 6528
imp 6529 89
= 410 5
imp 6531 89
all 6532
imp 6533 89
= 2517 6
imp 6535 89
all 6536
imp 6537 89
imp 6534 6538
spec 175 168 4034
spec 6539 291 6540
mp 6530 6541 4034
mp 6491 6526 6542
mp 6161 6543 4034
mp 698 6486 6544
intro 6545
mp 4912 6485 6546
intro 6547
mp 4915 6456 6548
intro 6549
mp 6454 6455 6550
intro 6551
intro 6552
mp 6161 4034 4034
intro 6554
intro 6555
mp 6163 4034 6556
intro 6557
dne 6558
mp 6161 6553 6559
intro 6560
intro 6486
intro 6562
mp 6163 4034 6563
intro 6564
dne 6565
mp 4910 6561 6566
intro 6567
mp 6164 4034 4034
intro 6569
intro 6570
mp 6166 4034 6571
intro 6572
dne 6573
mp 6164 6568 6574
intro 6575
mp 6146 4034 4034
intro 6577
intro 6578
mp 6166 4034 6579
intro 6580
dne 6581
mp 6146 6576 6582
intro 6583
mp 6167 6584 4034
mp 6419 4034 6585
intro 6586
gen 6587
mp 6169 4034 6588
intro 6589
dne 6590
mp 6318 4034 6591
intro 6592
gen 6593
mp 6172 6217 6594
intro 6595
dne 6596
intro 6597
= 8 274
imp 6599 89
all 6600
imp 6601 89
spec 210 1 4034
spec 209 525 6603
spec 1104 1 4034
spec 1103 525 6605
mp 5077 6606 4034
mp 6602 6604 6607
mp 6131 6608 4034
mp 4721 6598 6609
mp 4921 4034 6610
intro 6611
= 169 1219
imp 6613 89
all 6614
imp 6615 89
* 1 1219
+ 6617 17
= 447 6618
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
imp 6616 6623
imp 6624 89
* 683 263
s 6626
= 682 6627
imp 6628 89
all 6629
imp 6630 89
* 1 6627
+ 6632 18
= 447 6633
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
imp 6631 6638
imp 6639 89
imp 6640 89
imp 5242 6641
imp 6642 89
imp 6643 89
imp 6625 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
all 6650
imp 6651 89
= 1 5
refl 1
law 6654
subst 6653 1 525 4034 6655
+ 275 1
* 1639 112
s 6658
= 6657 6659
imp 6660 89
all 6661
imp 6662 89
* 1 6659
+ 6664 274
= 127 6665
imp 6666 89
all 6667
imp 6668 89
imp 6669 89
imp 6663 6670
imp 6671 89
= 527 586
imp 6673 89
all 6674
imp 6675 89
imp 6676 191
+ 586 1
= 6678 525
imp 6679 89
all 6680
imp 6681 89
+ 2892 112
= 6683 541
= 410 3894
imp 6685 89
all 6686
imp 6687 89
+ 3899 127
= 17 6689
imp 6690 89
all 6691
imp 6692 89
imp 6693 89
imp 6688 6694
imp 6695 89
imp 6696 89
imp 3890 6697
imp 6698 89
imp 6699 89
imp 326 6700
imp 6701 89
imp 6702 89
all 6703
imp 6704 89
imp 6705 89
all 6706
imp 6707 89
imp 6708 481
imp 6709 89
imp 6710 89
imp 578 6711
imp 6712 89
imp 6713 89
imp 6684 6714
imp 6715 89
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
imp 6682 6728
imp 6729 89
imp 6677 6730
imp 6731 89
imp 6732 640
imp 6733 89
imp 6734 89
imp 4591 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
imp 6740 89
all 6741
imp 6742 89
* 835 2966
s 6744
= 7 6745
imp 6746 89
all 6747
imp 6748 89
* 1 6745
+ 6750 5
= 311 6751
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
imp 6749 6756
imp 6757 89
imp 6758 669
imp 6759 89
imp 6760 89
imp 6743 6761
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
imp 6769 699
imp 6770 89
imp 6771 89
imp 272 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
all 6778
imp 6779 89
imp 4518 6780
all 6781
imp 6782 89
imp 4514 6783
imp 6784 89
imp 6785 89
imp 251 6786
imp 6787 89
imp 6788 89
all 6789
imp 6790 89
imp 6791 89
all 6792
imp 6793 89
+ 274 5
s 6795
+ 6796 1
* 2465 112
s 6798
= 6797 6799
imp 6800 89
all 6801
imp 6802 89
* 1 6799
+ 6804 6795
= 127 6805
imp 6806 89
all 6807
imp 6808 89
imp 6809 89
imp 6803 6810
imp 6811 89
imp 6812 89
imp 6794 6813
imp 6814 89
imp 6815 89
imp 6672 6816
imp 6817 89
imp 6818 89
all 6819
imp 6820 89
* 652 127
s 6822
= 169 6823
imp 6824 89
all 6825
imp 6826 89
* 1 6823
+ 6828 17
= 263 6829
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
imp 6827 6834
imp 6835 89
= 527 2966
imp 6837 89
all 6838
imp 6839 89
imp 6840 191
+ 2966 1
= 6842 525
imp 6843 89
all 6844
imp 6845 89
+ 3269 112
= 6847 541
= 410 3695
imp 6849 89
all 6850
imp 6851 89
+ 3700 127
= 17 6853
imp 6854 89
all 6855
imp 6856 89
imp 6857 89
imp 6852 6858
imp 6859 89
imp 6860 89
imp 3692 6861
imp 6862 89
imp 6863 89
imp 326 6864
imp 6865 89
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
imp 6872 481
imp 6873 89
imp 6874 89
imp 578 6875
imp 6876 89
imp 6877 89
imp 6848 6878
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
imp 6889 89
all 6890
imp 6891 89
imp 6846 6892
imp 6893 89
imp 6841 6894
imp 6895 89
imp 6896 640
imp 6897 89
imp 6898 89
imp 4851 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
* 297 311
s 6908
= 7 6909
imp 6910 89
all 6911
imp 6912 89
* 1 6909
+ 6914 5
= 2892 6915
imp 6916 89
all 6917
imp 6918 89
imp 6919 89
imp 6913 6920
imp 6921 89
imp 6922 669
imp 6923 89
imp 6924 89
imp 6907 6925
imp 6926 89
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
all 6931
imp 6932 89
imp 6933 699
imp 6934 89
imp 6935 89
imp 272 6936
imp 6937 89
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
imp 4778 6944
all 6945
imp 6946 89
imp 4774 6947
imp 6948 89
imp 6949 89
imp 251 6950
imp 6951 89
imp 6952 89
all 6953
imp 6954 89
imp 6955 89
all 6956
imp 6957 89
* 2135 127
s 6959
= 682 6960
imp 6961 89
all 6962
imp 6963 89
* 1 6960
+ 6965 18
= 263 6966
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
imp 6964 6971
imp 6972 89
imp 6973 89
imp 6958 6974
imp 6975 89
imp 6976 89
imp 6836 6977
imp 6978 89
imp 6979 89
all 6980
imp 6981 89
imp 6982 89
spec 6983 447 4034
* 275 17
s 6985
= 527 6986
imp 6987 89
all 6988
imp 6989 89
* 1 6986
+ 6991 525
= 112 6992
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
imp 6990 6997
imp 6998 89
= 6657 2027
imp 7000 89
all 7001
imp 7002 89
+ 2032 274
= 17 7004
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
imp 7003 7009
imp 7010 89
= 527 296
imp 7012 89
all 7013
imp 7014 89
imp 7015 191
+ 296 1
= 7017 525
imp 7018 89
all 7019
imp 7020 89
+ 311 112
= 7022 541
= 410 375
imp 7024 89
all 7025
imp 7026 89
+ 380 127
= 17 7028
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
imp 7027 7033
imp 7034 89
imp 7035 89
imp 369 7036
imp 7037 89
imp 7038 89
imp 326 7039
imp 7040 89
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
imp 7047 481
imp 7048 89
imp 7049 89
imp 578 7050
imp 7051 89
imp 7052 89
imp 7023 7053
imp 7054 89
imp 7055 89
all 7056
imp 7057 89
imp 7058 89
all 7059
imp 7060 89
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
all 7065
imp 7066 89
imp 7021 7067
imp 7068 89
imp 7016 7069
imp 7070 89
imp 7071 640
imp 7072 89
imp 7073 89
imp 3487 7074
imp 7075 89
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
all 7080
imp 7081 89
* 2746 586
s 7083
= 7 7084
imp 7085 89
all 7086
imp 7087 89
* 1 7084
+ 7089 5
= 2966 7090
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
imp 7088 7095
imp 7096 89
imp 7097 669
imp 7098 89
imp 7099 89
imp 7082 7100
imp 7101 89
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
all 7106
imp 7107 89
imp 7108 699
imp 7109 89
imp 7110 89
imp 272 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 3413 7119
all 7120
imp 7121 89
imp 7011 7122
imp 7123 89
imp 7124 89
imp 251 7125
imp 7126 89
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
all 7131
imp 7132 89
* 5848 17
s 7134
= 5910 7135
imp 7136 89
all 7137
imp 7138 89
* 1 7135
+ 7140 5908
= 112 7141
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
imp 7139 7146
imp 7147 89
imp 7148 89
imp 7133 7149
imp 7150 89
imp 7151 89
imp 6999 7152
imp 7153 89
spec 6819 263 4034
* 275 127
s 7156
= 527 7157
imp 7158 89
all 7159
imp 7160 89
* 1 7157
+ 7162 525
= 263 7163
imp 7164 89
all 7165
imp 7166 89
imp 7167 89
imp 7161 7168
imp 7169 89
= 6657 275
imp 7171 89
all 7172
imp 7173 89
= 2728 1639
imp 7175 89
all 7176
imp 7177 89
* 1639 263
s 7179
= 7 7180
imp 7181 89
all 7182
imp 7183 89
* 1 7180
+ 7185 5
= 447 7186
imp 7187 89
all 7188
imp 7189 89
imp 7190 89
imp 7184 7191
imp 7192 89
= 7 6659
imp 7194 89
all 7195
imp 7196 89
+ 6664 5
= 127 7198
imp 7199 89
all 7200
imp 7201 89
imp 7202 89
imp 7197 7203
imp 7204 89
imp 7193 7205
imp 7178 7206
imp 1346 1559
imp 5867 7208
all 7209
spec 7210 525 4034
spec 7207 447 7211
spec 92 526 4034
mp 7174 7212 7213
mp 7170 7214 4034
mp 6999 4034 7215
mp 7133 4034 4034
mp 7148 7217 4034
intro 7218
mp 7151 7216 7219
intro 7220
mp 7154 7155 7221
intro 7222
mp 6821 6984 7223
intro 7224
subst 6652 525 1 6656 7225
mp 4921 4034 7226
intro 7227
mp 6131 6612 7228
intro 7229
dne 7230
intro 7231
gen 7232
mp 5079 6129 7233
intro 7234
mp 5809 6128 7235
intro 7236
mp 5812 6067 7237
intro 7238
mp 6065 6066 7239
intro 7240
intro 7241
mp 5839 4034 4034
intro 7243
intro 7244
mp 5841 4034 7245
intro 7246
dne 7247
mp 5839 7242 7248
intro 7249
intro 6129
intro 7251
mp 5841 4034 7252
intro 7253
dne 7254
mp 5807 7250 7255
intro 7256
mp 5842 7257 4034
mp 6014 4034 7258
intro 7259
gen 7260
mp 5844 4034 7261
intro 7262
dne 7263
mp 5940 4034 7264
intro 7265
gen 7266
mp 5847 5907 7267
intro 7268
dne 7269
intro 7270
mp 3559 4034 4034
intro 7272
intro 7273
mp 3561 4034 7274
intro 7275
dne 7276
mp 3559 7271 7277
intro 7278
mp 1974 4034 4034
intro 7280
intro 7281
mp 3561 4034 7282
intro 7283
dne 7284
mp 1974 7279 7285
intro 7286
mp 3562 4034 4034
intro 7288
intro 7289
mp 3564 4034 7290
intro 7291
dne 7292
mp 3562 7287 7293
intro 7294
mp 251 4034 4034
intro 7296
intro 7297
mp 3564 4034 7298
intro 7299
dne 7300
mp 251 7295 7301
intro 7302
mp 3565 7303 4034
mp 5818 4034 7304
intro 7305
gen 7306
mp 3567 4034 7307
intro 7308
dne 7309
mp 5792 4034 7310
intro 7311
gen 7312
mp 3570 4034 7313
intro 7314
dne 7315
intro 7316
intro 7317
gen 7318
gen 7319
gen 7320
gen 7321
gen 7322
gen 7323
gen 7324
mp 3657 5767 7325
intro 7326
imp 3837 3375
all 7328
imp 7329 89
imp 1905 7330
imp 7331 89
imp 7332 89
imp 251 7333
imp 7334 89
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
all 7339
imp 7340 89
imp 7341 89
all 7342
imp 7343 89
imp 3392 7344
all 7345
+ 551 1
= 7347 274
imp 7348 89
all 7349
imp 7350 89
imp 7351 191
= 304 550
imp 7353 89
all 7354
imp 7355 89
= 310 401
= 371 2969
imp 7358 89
all 7359
imp 7360 89
+ 2974 263
= 17 7362
imp 7363 89
all 7364
imp 7365 89
imp 7366 89
imp 7361 7367
imp 7368 89
imp 7369 89
imp 2965 7370
imp 7371 89
imp 7372 89
imp 326 7373
imp 7374 89
imp 7375 89
all 7376
imp 7377 89
imp 7378 89
all 7379
imp 7380 89
imp 7381 484
imp 7382 89
imp 7383 89
imp 7357 7384
imp 7385 89
imp 7386 89
all 7387
imp 7388 89
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
imp 7356 7398
imp 7399 89
imp 7352 7400
imp 7401 89
imp 7402 519
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
= 527 309
imp 7408 89
all 7409
imp 7410 89
imp 7411 191
+ 309 1
= 7413 525
imp 7414 89
all 7415
imp 7416 89
+ 411 112
= 7418 541
= 169 2966
imp 7420 89
all 7421
imp 7422 89
imp 7423 366
all 7424
all 7425
* 297 5
s 7427
= 410 7428
imp 7429 89
all 7430
imp 7431 89
* 1 7428
+ 7433 127
= 17 7434
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
imp 7432 7439
imp 7440 89
imp 7441 89
imp 7426 7442
imp 7443 89
imp 7444 89
imp 326 7445
imp 7446 89
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
all 7451
imp 7452 89
imp 7453 481
imp 7454 89
imp 7455 89
imp 578 7456
imp 7457 89
imp 7458 89
imp 7419 7459
imp 7460 89
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
all 7465
imp 7466 89
imp 7467 89
all 7468
imp 7469 89
imp 7470 89
all 7471
imp 7472 89
imp 7417 7473
imp 7474 89
imp 7412 7475
imp 7476 89
imp 7477 640
imp 7478 89
imp 7479 89
imp 7407 7480
imp 7481 89
imp 7482 89
all 7483
imp 7484 89
imp 7485 89
all 7486
imp 7487 89
* 1639 309
s 7489
= 7 7490
imp 7491 89
all 7492
imp 7493 89
* 1 7490
+ 7495 5
= 528 7496
imp 7497 89
all 7498
imp 7499 89
imp 7500 89
imp 7494 7501
imp 7502 89
imp 7503 669
imp 7504 89
imp 7505 89
imp 7488 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
all 7512
imp 7513 89
imp 7514 699
imp 7515 89
imp 7516 89
imp 272 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
all 7523
imp 7524 89
imp 255 7525
all 7526
imp 7527 89
imp 1878 7528
imp 7529 89
imp 7530 89
imp 251 7531
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
all 7540
imp 7541 89
ind 3392
spec 7540 0 4034
imp 7407 889
imp 7545 89
imp 7546 89
all 7547
imp 7548 89
imp 7549 89
all 7550
imp 7551 89
* 275 309
s 7553
= 7 7554
imp 7555 89
all 7556
imp 7557 89
* 1 7554
+ 7559 5
= 528 7560
imp 7561 89
all 7562
imp 7563 89
imp 7564 89
imp 7558 7565
imp 7566 89
imp 7567 669
imp 7568 89
imp 7569 89
imp 7552 7570
imp 7571 89
imp 7572 89
all 7573
imp 7574 89
imp 7575 89
all 7576
imp 7577 89
imp 7578 699
imp 7579 89
imp 7580 89
imp 272 7581
imp 7582 89
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
all 7587
imp 7588 89
imp 255 7589
all 7590
imp 7591 89
imp 251 7592
imp 7593 89
imp 7594 89
imp 251 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
imp 7600 89
all 7601
imp 7602 89
* 275 528
s 7604
= 7 7605
imp 7606 89
all 7607
imp 7608 89
* 1 7605
+ 7610 5
= 550 7611
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
imp 7609 7616
imp 7617 89
imp 7618 669
imp 7619 89
imp 7620 89
imp 897 7621
imp 7622 89
imp 7623 89
all 7624
imp 7625 89
imp 7626 89
all 7627
imp 7628 89
imp 7629 699
imp 7630 89
imp 7631 89
imp 272 7632
imp 7633 89
imp 7634 89
all 7635
imp 7636 89
imp 7637 89
all 7638
imp 7639 89
imp 255 7640
all 7641
imp 7642 89
imp 251 7643
imp 7644 89
imp 7645 89
imp 251 7646
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
imp 7651 89
all 7652
imp 7653 89
all 7654
= 411 905
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
imp 903 7660
imp 7661 89
imp 7662 669
imp 7663 89
imp 7664 89
imp 897 7665
imp 7666 89
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
all 7671
imp 7672 89
imp 7673 699
imp 7674 89
imp 7675 89
imp 272 7676
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
all 7682
imp 7683 89
imp 255 7684
all 7685
imp 7686 89
imp 251 7687
imp 7688 89
imp 7689 89
imp 251 7690
imp 7691 89
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
all 7698
all 7699
spec 951 112 4034
spec 7700 17 7701
spec 7655 5 7702
spec 7603 1 7703
mp 948 7544 7704
intro 7705
mp 7542 7543 7706
imp 4222 3233
imp 7708 89
imp 7709 89
imp 251 7710
imp 7711 89
imp 7712 89
all 7713
imp 7714 89
imp 7715 89
all 7716
imp 7717 89
imp 7718 89
all 7719
imp 7720 89
imp 3209 89
all 7722
+ 2025 1
= 7724 291
imp 7725 89
all 7726
imp 7727 89
imp 7728 191
+ 291 1
= 7730 309
imp 7731 89
all 7732
imp 7733 89
+ 528 112
= 7735 411
= 371 7428
imp 7737 89
all 7738
imp 7739 89
+ 7433 263
= 17 7741
imp 7742 89
all 7743
imp 7744 89
imp 7745 89
imp 7740 7746
imp 7747 89
imp 7748 89
imp 7426 7749
imp 7750 89
imp 7751 89
imp 326 7752
imp 7753 89
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
= 410 2748
imp 7761 89
all 7762
imp 7763 89
+ 2753 127
= 17 7765
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
imp 7764 7770
imp 7771 89
imp 7772 89
imp 2745 7773
imp 7774 89
imp 7775 89
imp 326 7776
imp 7777 89
imp 7778 89
all 7779
imp 7780 89
imp 7781 89
all 7782
imp 7783 89
imp 7784 481
imp 7785 89
imp 7786 89
imp 7760 7787
imp 7788 89
imp 7789 89
imp 7736 7790
imp 7791 89
imp 7792 89
all 7793
imp 7794 89
imp 7795 89
all 7796
imp 7797 89
imp 7798 89
all 7799
imp 7800 89
imp 7801 89
all 7802
imp 7803 89
imp 7734 7804
imp 7805 89
imp 7729 7806
imp 7807 89
= 291 506
imp 7809 89
all 7810
imp 7811 89
imp 7812 89
imp 7813 512
imp 7812 514
imp 7815 89
imp 7814 7816
imp 7817 89
imp 7818 89
imp 7808 7819
imp 7820 89
imp 7821 89
all 7822
imp 7823 89
= 6657 447
imp 7825 89
all 7826
imp 7827 89
imp 7828 191
= 1697 274
imp 7830 89
all 7831
imp 7832 89
= 1702 309
= 371 414
imp 7835 89
all 7836
imp 7837 89
+ 419 263
= 17 7839
imp 7840 89
all 7841
imp 7842 89
imp 7843 89
imp 7838 7844
imp 7845 89
imp 7846 89
imp 408 7847
imp 7848 89
imp 7849 89
imp 326 7850
imp 7851 89
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
imp 7858 2803
imp 7859 89
imp 7860 89
imp 7834 7861
imp 7862 89
imp 7863 89
all 7864
imp 7865 89
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
all 7870
imp 7871 89
imp 7872 89
all 7873
imp 7874 89
imp 7833 7875
imp 7876 89
imp 7829 7877
imp 7878 89
imp 7879 640
imp 7880 89
imp 7881 89
imp 7824 7882
imp 7883 89
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
all 7888
imp 7889 89
* 409 291
s 7891
= 7 7892
imp 7893 89
all 7894
imp 7895 89
* 1 7892
+ 7897 5
= 541 7898
imp 7899 89
all 7900
imp 7901 89
imp 7902 89
imp 7896 7903
imp 7904 89
imp 7905 669
imp 7906 89
imp 7907 89
imp 7890 7908
imp 7909 89
imp 7910 89
all 7911
imp 7912 89
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
all 7917
imp 7918 89
imp 815 2827
imp 7920 89
imp 7921 89
all 7922
imp 7923 89
imp 7924 89
all 7925
imp 7926 89
* 409 541
s 7928
= 7 7929
imp 7930 89
all 7931
imp 7932 89
* 1 7929
+ 7934 5
= 309 7935
imp 7936 89
all 7937
imp 7938 89
imp 7939 89
imp 7933 7940
imp 7941 89
imp 7942 669
imp 7943 89
imp 7944 89
imp 7927 7945
imp 7946 89
imp 7947 89
all 7948
imp 7949 89
imp 7950 89
all 7951
imp 7952 89
imp 7953 89
all 7954
imp 7955 89
all 7956
* 409 309
s 7958
= 7 7959
imp 7960 89
all 7961
imp 7962 89
* 1 7959
+ 7964 5
= 528 7965
imp 7966 89
all 7967
imp 7968 89
imp 7969 89
imp 7963 7970
imp 7971 89
imp 7972 669
imp 7973 89
imp 7974 89
imp 2835 7975
imp 7976 89
imp 7977 89
all 7978
imp 7979 89
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
all 7986
all 7987
= 550 2843
imp 7989 89
all 7990
imp 7991 89
imp 7992 89
imp 2841 7993
imp 7994 89
imp 7995 669
imp 7996 89
imp 7997 89
imp 2835 7998
imp 7999 89
imp 8000 89
all 8001
imp 8002 89
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
all 8007
imp 8008 89
all 8009
all 8010
all 8011
spec 2868 263 4034
spec 8012 127 8013
spec 7988 112 8014
spec 7957 5 8015
spec 7919 17 8016
imp 4310 4998
imp 8018 89
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
all 8023
imp 8024 89
* 754 411
s 8026
= 7 8027
imp 8028 89
all 8029
imp 8030 89
* 1 8027
+ 8032 5
= 539 8033
imp 8034 89
all 8035
imp 8036 89
imp 8037 89
imp 8031 8038
imp 8039 89
imp 8040 669
imp 8041 89
imp 8042 89
imp 8025 8043
imp 8044 89
imp 8045 89
all 8046
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
imp 8051 699
imp 8052 89
imp 8053 89
imp 272 8054
imp 8055 89
imp 8056 89
all 8057
imp 8058 89
imp 8059 89
all 8060
imp 8061 89
imp 4502 8062
all 8063
imp 8064 89
imp 4498 8065
imp 8066 89
imp 8067 89
imp 251 8068
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
imp 8073 89
all 8074
imp 8075 89
imp 8076 89
all 8077
imp 8078 89
spec 8077 8 4034
imp 3575 8062
all 8081
imp 8082 89
imp 4691 8083
imp 8084 89
imp 8085 89
imp 251 8086
imp 8087 89
imp 8088 89
all 8089
imp 8090 89
imp 8091 89
all 8092
imp 8093 89
= 6657 291
imp 8095 89
all 8096
imp 8097 89
imp 8098 191
= 7730 274
imp 8100 89
all 8101
imp 8102 89
= 7735 309
imp 7858 7787
imp 8105 89
imp 8106 89
imp 8104 8107
imp 8108 89
imp 8109 89
all 8110
imp 8111 89
imp 8112 89
all 8113
imp 8114 89
imp 8115 89
all 8116
imp 8117 89
imp 8118 89
all 8119
imp 8120 89
imp 8103 8121
imp 8122 89
imp 8099 8123
imp 8124 89
imp 8125 640
imp 8126 89
imp 8127 89
imp 7824 8128
imp 8129 89
imp 8130 89
all 8131
imp 8132 89
imp 8133 89
all 8134
imp 8135 89
* 526 291
s 8137
= 7 8138
imp 8139 89
all 8140
imp 8141 89
* 1 8138
+ 8143 5
= 541 8144
imp 8145 89
all 8146
imp 8147 89
imp 8148 89
imp 8142 8149
imp 8150 89
imp 8151 669
imp 8152 89
imp 8153 89
imp 8136 8154
imp 8155 89
imp 8156 89
all 8157
imp 8158 89
imp 8159 89
all 8160
imp 8161 89
imp 4749 8065
imp 8163 89
imp 8164 89
imp 251 8165
imp 8166 89
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
imp 8162 8173
imp 8094 8174
= 527 539
imp 8176 89
all 8177
imp 8178 89
imp 8179 191
+ 539 1
= 8181 525
imp 8182 89
all 8183
imp 8184 89
+ 586 112
= 8186 541
= 410 2895
imp 8188 89
all 8189
imp 8190 89
+ 2900 127
= 17 8192
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
imp 8191 8197
imp 8198 89
imp 8199 89
imp 2891 8200
imp 8201 89
imp 8202 89
imp 326 8203
imp 8204 89
imp 8205 89
all 8206
imp 8207 89
imp 8208 89
all 8209
imp 8210 89
imp 8211 481
imp 8212 89
imp 8213 89
imp 578 8214
imp 8215 89
imp 8216 89
imp 8187 8217
imp 8218 89
imp 8219 89
all 8220
imp 8221 89
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
all 8229
imp 8230 89
imp 8185 8231
imp 8232 89
imp 8180 8233
imp 8234 89
imp 8235 640
imp 8236 89
imp 8237 89
imp 524 8238
imp 8239 89
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
all 8244
imp 8245 89
* 551 539
s 8247
= 7 8248
imp 8249 89
all 8250
imp 8251 89
* 1 8248
+ 8253 5
= 401 8254
imp 8255 89
all 8256
imp 8257 89
imp 8258 89
imp 8252 8259
imp 8260 89
imp 8261 669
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
imp 8272 699
imp 8273 89
imp 8274 89
imp 272 8275
imp 8276 89
imp 8277 89
all 8278
imp 8279 89
imp 8280 89
all 8281
imp 8282 89
imp 4721 8283
all 8284
imp 8285 89
imp 1009 8286
imp 8287 89
imp 8288 89
imp 251 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
all 8295
imp 8296 89
= 755 541
imp 8298 89
all 8299
imp 8300 89
imp 8301 191
= 821 528
imp 8303 89
all 8304
imp 8305 89
= 826 539
imp 789 865
imp 8308 89
imp 8309 89
imp 8307 8310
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
imp 8306 8324
imp 8325 89
imp 8302 8326
imp 8327 89
= 541 506
imp 8329 89
all 8330
imp 8331 89
imp 8332 89
imp 8333 512
imp 8332 514
imp 8335 89
imp 8334 8336
imp 8337 89
imp 8338 89
imp 8328 8339
imp 8340 89
imp 8341 89
all 8342
imp 8343 89
= 2728 541
imp 8345 89
all 8346
imp 8347 89
imp 8348 191
= 821 291
imp 8350 89
all 8351
imp 8352 89
= 826 528
imp 2773 865
imp 8355 89
imp 8356 89
imp 8354 8357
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
imp 8368 89
all 8369
imp 8370 89
imp 8353 8371
imp 8372 89
imp 8349 8373
imp 8374 89
imp 8375 640
imp 8376 89
imp 8377 89
imp 8344 8378
imp 8379 89
imp 8380 89
all 8381
imp 8382 89
imp 8383 89
all 8384
imp 8385 89
imp 8386 915
imp 8387 89
imp 8388 89
all 8389
imp 8390 89
imp 8391 89
all 8392
imp 8393 89
imp 5077 8283
all 8395
imp 8396 89
imp 5073 8397
imp 8398 89
imp 8399 89
imp 251 8400
imp 8401 89
imp 8402 89
all 8403
imp 8404 89
imp 8405 89
all 8406
imp 8407 89
imp 8394 8408
imp 8297 8409
all 8410
= 527 401
imp 8412 89
all 8413
imp 8414 89
imp 8415 191
+ 401 1
= 8417 525
imp 8418 89
all 8419
imp 8420 89
+ 2966 112
= 8422 541
= 410 4259
imp 8424 89
all 8425
imp 8426 89
+ 4264 127
= 17 8428
imp 8429 89
all 8430
imp 8431 89
imp 8432 89
imp 8427 8433
imp 8434 89
imp 8435 89
imp 4256 8436
imp 8437 89
imp 8438 89
imp 326 8439
imp 8440 89
imp 8441 89
all 8442
imp 8443 89
imp 8444 89
all 8445
imp 8446 89
imp 8447 481
imp 8448 89
imp 8449 89
imp 578 8450
imp 8451 89
imp 8452 89
imp 8423 8453
imp 8454 89
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
all 8459
imp 8460 89
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
all 8465
imp 8466 89
imp 8421 8467
imp 8468 89
imp 8416 8469
imp 8470 89
imp 8471 640
imp 8472 89
imp 8473 89
imp 3945 8474
imp 8475 89
imp 8476 89
all 8477
imp 8478 89
imp 8479 89
all 8480
imp 8481 89
* 412 401
s 8483
= 7 8484
imp 8485 89
all 8486
imp 8487 89
* 1 8484
+ 8489 5
= 296 8490
imp 8491 89
all 8492
imp 8493 89
imp 8494 89
imp 8488 8495
imp 8496 89
imp 8497 669
imp 8498 89
imp 8499 89
imp 8482 8500
imp 8501 89
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
all 8506
imp 8507 89
imp 8508 699
imp 8509 89
imp 8510 89
imp 272 8511
imp 8512 89
imp 8513 89
all 8514
imp 8515 89
imp 8516 89
all 8517
imp 8518 89
imp 2873 8519
all 8520
imp 8521 89
imp 1974 8522
imp 8523 89
imp 8524 89
imp 251 8525
imp 8526 89
imp 8527 89
all 8528
imp 8529 89
imp 8530 89
all 8531
imp 8532 89
imp 3230 8519
all 8534
imp 8535 89
imp 3226 8536
imp 8537 89
imp 8538 89
imp 251 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
all 8545
imp 8546 89
imp 7514 8547
imp 8533 8548
all 8549
all 8550
imp 3746 3021
imp 8552 89
imp 8553 89
all 8554
imp 8555 89
imp 8556 89
all 8557
imp 8558 89
* 2025 296
s 8560
= 7 8561
imp 8562 89
all 8563
imp 8564 89
* 1 8561
+ 8566 5
= 586 8567
imp 8568 89
all 8569
imp 8570 89
imp 8571 89
imp 8565 8572
imp 8573 89
imp 8574 669
imp 8575 89
imp 8576 89
imp 8559 8577
imp 8578 89
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
all 8583
imp 8584 89
imp 8585 699
imp 8586 89
imp 8587 89
imp 272 8588
imp 8589 89
imp 8590 89
all 8591
imp 8592 89
imp 8593 89
all 8594
imp 8595 89
imp 2873 8596
all 8597
imp 8598 89
imp 1974 8599
imp 8600 89
imp 8601 89
imp 251 8602
imp 8603 89
imp 8604 89
all 8605
imp 8606 89
imp 8607 89
all 8608
imp 8609 89
imp 3330 3175
imp 8611 89
imp 8612 89
all 8613
imp 8614 89
imp 8615 89
all 8616
imp 8617 89
* 448 528
s 8619
= 7 8620
imp 8621 89
all 8622
imp 8623 89
* 1 8620
+ 8625 5
= 550 8626
imp 8627 89
all 8628
imp 8629 89
imp 8630 89
imp 8624 8631
imp 8632 89
imp 8633 669
imp 8634 89
imp 8635 89
imp 8618 8636
imp 8637 89
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
all 8642
imp 8643 89
imp 3230 8596
all 8645
imp 8646 89
imp 3226 8647
imp 8648 89
imp 8649 89
imp 251 8650
imp 8651 89
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
all 8656
imp 8657 89
imp 8644 8658
imp 8610 8659
all 8660
all 8661
all 8662
* 2025 586
s 8664
= 7 8665
imp 8666 89
all 8667
imp 8668 89
* 1 8665
+ 8670 5
= 2966 8671
imp 8672 89
all 8673
imp 8674 89
imp 8675 89
imp 8669 8676
imp 8677 89
imp 8678 669
imp 8679 89
imp 8680 89
imp 3029 8681
imp 8682 89
imp 8683 89
all 8684
imp 8685 89
imp 8686 89
all 8687
imp 8688 89
imp 8689 699
imp 8690 89
imp 8691 89
imp 272 8692
imp 8693 89
imp 8694 89
all 8695
imp 8696 89
imp 8697 89
all 8698
imp 8699 89
imp 2873 8700
all 8701
imp 8702 89
imp 1974 8703
imp 8704 89
imp 8705 89
imp 251 8706
imp 8707 89
imp 8708 89
all 8709
imp 8710 89
imp 8711 89
all 8712
imp 8713 89
* 448 550
s 8715
= 7 8716
imp 8717 89
all 8718
imp 8719 89
* 1 8716
+ 8721 5
= 411 8722
imp 8723 89
all 8724
imp 8725 89
imp 8726 89
imp 8720 8727
imp 8728 89
imp 8729 669
imp 8730 89
imp 8731 89
imp 3183 8732
imp 8733 89
imp 8734 89
all 8735
imp 8736 89
imp 8737 89
all 8738
imp 8739 89
imp 3230 8700
all 8741
imp 8742 89
imp 3226 8743
imp 8744 89
imp 8745 89
imp 251 8746
imp 8747 89
imp 8748 89
all 8749
imp 8750 89
imp 8751 89
all 8752
imp 8753 89
imp 8740 8754
imp 8714 8755
all 8756
all 8757
all 8758
all 8759
= 311 3037
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
imp 3035 8765
imp 8766 89
imp 8767 669
imp 8768 89
imp 8769 89
imp 3029 8770
imp 8771 89
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
all 8776
imp 8777 89
imp 8778 699
imp 8779 89
imp 8780 89
imp 272 8781
imp 8782 89
imp 8783 89
all 8784
imp 8785 89
imp 8786 89
all 8787
imp 8788 89
imp 2873 8789
all 8790
imp 8791 89
imp 1974 8792
imp 8793 89
imp 8794 89
imp 251 8795
imp 8796 89
imp 8797 89
all 8798
imp 8799 89
imp 8800 89
all 8801
imp 8802 89
= 539 3191
imp 8804 89
all 8805
imp 8806 89
imp 8807 89
imp 3189 8808
imp 8809 89
imp 8810 669
imp 8811 89
imp 8812 89
imp 3183 8813
imp 8814 89
imp 8815 89
all 8816
imp 8817 89
imp 8818 89
all 8819
imp 8820 89
imp 3230 8789
all 8822
imp 8823 89
imp 3226 8824
imp 8825 89
imp 8826 89
imp 251 8827
imp 8828 89
imp 8829 89
all 8830
imp 8831 89
imp 8832 89
all 8833
imp 8834 89
imp 8821 8835
imp 8803 8836
all 8837
all 8838
all 8839
all 8840
all 8841
spec 3252 447 4034
spec 8842 263 8843
spec 8760 127 8844
spec 8663 112 8845
spec 8551 17 8846
spec 8411 5 8847
spec 8175 1 8848
mp 3080 8849 4034
mp 3209 8850 4034
mp 3244 8080 8851
intro 8852
mp 8079 4034 8853
intro 8854
gen 8855
mp 7723 8017 8856
intro 8857
dne 8858
mp 7721 4034 8859
intro 8860
gen 8861
mp 3391 4034 8862
intro 8863
dne 8864
intro 8865
gen 8866
mp 7346 7707 8867
gen 8868
gen 8869
gen 8870
gen 8871
mp 3397 7327 8872
intro 8873
imp 5781 8065
imp 8875 89
imp 8876 89
imp 251 8877
imp 8878 89
imp 8879 89
all 8880
imp 8881 89
imp 8882 89
all 8883
imp 8884 89
imp 5807 8397
imp 8886 89
imp 8887 89
imp 251 8888
imp 8889 89
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
all 8894
imp 8895 89
imp 5926 8519
all 8897
imp 8898 89
imp 5922 8899
imp 8900 89
imp 8901 89
imp 251 8902
imp 8903 89
imp 8904 89
all 8905
imp 8906 89
imp 8907 89
all 8908
imp 8909 89
imp 3746 7074
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
all 8916
imp 8917 89
* 2746 296
s 8919
= 7 8920
imp 8921 89
all 8922
imp 8923 89
* 1 8920
+ 8925 5
= 586 8926
imp 8927 89
all 8928
imp 8929 89
imp 8930 89
imp 8924 8931
imp 8932 89
imp 8933 669
imp 8934 89
imp 8935 89
imp 8918 8936
imp 8937 89
imp 8938 89
all 8939
imp 8940 89
imp 8941 89
all 8942
imp 8943 89
imp 8944 699
imp 8945 89
imp 8946 89
imp 272 8947
imp 8948 89
imp 8949 89
all 8950
imp 8951 89
imp 8952 89
all 8953
imp 8954 89
imp 5959 8955
all 8956
imp 8957 89
imp 5955 8958
imp 8959 89
imp 8960 89
imp 251 8961
imp 8962 89
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
all 8967
imp 8968 89
imp 8508 6043
imp 8970 89
imp 8971 89
imp 6035 8972
imp 8973 89
imp 8974 89
all 8975
imp 8976 89
imp 8977 89
all 8978
imp 8979 89
imp 5926 8980
all 8981
imp 8982 89
imp 6028 8983
imp 8984 89
imp 8985 89
imp 6021 8986
imp 8987 89
imp 8988 89
all 8989
imp 8990 89
spec 8967 5 4034
spec 8989 1 4034
imp 8272 6162
imp 8994 89
imp 8995 89
imp 6146 8996
imp 8997 89
imp 8998 89
all 8999
imp 9000 89
imp 9001 89
all 9002
imp 8508 6203
imp 9004 89
imp 9005 89
imp 6187 9006
imp 9007 89
imp 9008 89
all 9009
imp 9010 89
imp 9011 89
all 9012
imp 9013 89
imp 295 9014
spec 9015 1 4034
mp 4721 9016 4034
= 3873 291
imp 9018 89
all 9019
imp 9020 89
imp 9021 191
= 7730 586
imp 9023 89
all 9024
imp 9025 89
= 7735 2892
imp 3919 7787
imp 9028 89
imp 9029 89
imp 9027 9030
imp 9031 89
imp 9032 89
all 9033
imp 9034 89
imp 9035 89
all 9036
imp 9037 89
imp 9038 89
all 9039
imp 9040 89
imp 9041 89
all 9042
imp 9043 89
imp 9026 9044
imp 9045 89
imp 9022 9046
imp 9047 89
imp 9048 7819
imp 9049 89
imp 9050 89
all 9051
imp 9052 89
= 6657 401
imp 9054 89
all 9055
imp 9056 89
imp 9057 191
= 8417 274
imp 9059 89
all 9060
imp 9061 89
= 8422 309
imp 7858 8450
imp 9064 89
imp 9065 89
imp 9063 9066
imp 9067 89
imp 9068 89
all 9069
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
imp 9062 9080
imp 9081 89
imp 9058 9082
imp 9083 89
imp 9084 640
imp 9085 89
imp 9086 89
imp 9053 9087
imp 9088 89
imp 9089 89
all 9090
imp 9091 89
imp 9092 89
all 9093
imp 9094 89
imp 9095 8500
imp 9096 89
imp 9097 89
all 9098
imp 9099 89
imp 9100 89
all 9101
imp 9102 89
imp 9103 6307
imp 9104 89
imp 9105 89
imp 6232 9106
imp 9107 89
imp 9108 89
all 9109
imp 9110 89
imp 9111 89
all 9112
imp 9113 89
= 3674 541
imp 9115 89
all 9116
imp 9117 89
imp 9118 191
= 821 2966
imp 9120 89
all 9121
imp 9122 89
= 826 3269
imp 3720 865
imp 9125 89
imp 9126 89
imp 9124 9127
imp 9128 89
imp 9129 89
all 9130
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
imp 9123 9141
imp 9142 89
imp 9119 9143
imp 9144 89
imp 9145 8339
imp 9146 89
imp 9147 89
all 9148
imp 9149 89
= 2728 296
imp 9151 89
all 9152
imp 9153 89
imp 9154 191
= 7017 291
imp 9156 89
all 9157
imp 9158 89
= 7022 528
imp 2773 7050
imp 9161 89
imp 9162 89
imp 9160 9163
imp 9164 89
imp 9165 89
all 9166
imp 9167 89
imp 9168 89
all 9169
imp 9170 89
imp 9171 89
all 9172
imp 9173 89
imp 9174 89
all 9175
imp 9176 89
imp 9159 9177
imp 9178 89
imp 9155 9179
imp 9180 89
imp 9181 640
imp 9182 89
imp 9183 89
imp 9150 9184
imp 9185 89
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
all 9190
imp 9191 89
imp 9192 8936
imp 9193 89
imp 9194 89
all 9195
imp 9196 89
imp 9197 89
all 9198
imp 9199 89
imp 9200 6408
imp 9201 89
imp 9202 89
imp 6333 9203
imp 9204 89
imp 9205 89
all 9206
imp 9207 89
imp 9208 89
all 9209
imp 9210 89
imp 9103 6446
imp 9212 89
imp 9213 89
imp 6431 9214
imp 9215 89
imp 9216 89
all 9217
imp 9218 89
spec 9209 5 4034
spec 9217 1 4034
mp 8272 4034 4034
mp 698 9222 6544
intro 9223
mp 8274 6485 9224
intro 9225
mp 8277 9221 9226
intro 9227
mp 9219 9220 9228
intro 9229
intro 9230
mp 8994 4034 6556
intro 9232
dne 9233
mp 6161 9231 9234
intro 9235
intro 9222
intro 9237
mp 8994 4034 9238
intro 9239
dne 9240
mp 8272 9236 9241
intro 9242
mp 8995 4034 4034
intro 9244
intro 9245
mp 8997 4034 9246
intro 9247
dne 9248
mp 8995 9243 9249
intro 9250
mp 8997 4034 6579
intro 9252
dne 9253
mp 6146 9251 9254
intro 9255
mp 8998 9256 4034
mp 9211 4034 9257
intro 9258
gen 9259
mp 9000 4034 9260
intro 9261
dne 9262
mp 9114 4034 9263
intro 9264
gen 9265
mp 9003 9017 9266
intro 9267
dne 9268
intro 9269
mp 4721 9270 6609
mp 8283 4034 9271
intro 9272
imp 8508 6641
imp 9274 89
imp 9275 89
imp 6625 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
= 4239 411
imp 9285 89
all 9286
imp 9287 89
imp 9288 191
= 4941 401
imp 9290 89
all 9291
imp 9292 89
= 4946 2966
imp 4284 4974
imp 9295 89
imp 9296 89
imp 9294 9297
imp 9298 89
imp 9299 89
all 9300
imp 9301 89
imp 9302 89
all 9303
imp 9304 89
imp 9305 89
all 9306
imp 9307 89
imp 9308 89
all 9309
imp 9310 89
imp 9293 9311
imp 9312 89
imp 9289 9313
imp 9314 89
= 411 506
imp 9316 89
all 9317
imp 9318 89
imp 9319 89
imp 9320 512
imp 9319 514
imp 9322 89
imp 9321 9323
imp 9324 89
imp 9325 89
imp 9315 9326
imp 9327 89
imp 9328 89
all 9329
imp 9330 89
= 7347 411
imp 9332 89
all 9333
imp 9334 89
imp 9335 191
= 4941 550
imp 9337 89
all 9338
imp 9339 89
= 4946 401
imp 7381 4974
imp 9342 89
imp 9343 89
imp 9341 9344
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
imp 9340 9358
imp 9359 89
imp 9336 9360
imp 9361 89
imp 9362 640
imp 9363 89
imp 9364 89
imp 9331 9365
imp 9366 89
imp 9367 89
all 9368
imp 9369 89
imp 9370 89
all 9371
imp 9372 89
imp 9373 8043
imp 9374 89
imp 9375 89
all 9376
imp 9377 89
imp 9378 89
all 9379
imp 9380 89
imp 9381 6813
imp 9382 89
imp 9383 89
imp 6672 9384
imp 9385 89
imp 9386 89
all 9387
imp 9388 89
= 298 539
imp 9390 89
all 9391
imp 9392 89
imp 9393 191
= 8181 296
imp 9395 89
all 9396
imp 9397 89
= 8186 311
imp 400 8214
imp 9400 89
imp 9401 89
imp 9399 9402
imp 9403 89
imp 9404 89
all 9405
imp 9406 89
imp 9407 89
all 9408
imp 9409 89
imp 9410 89
all 9411
imp 9412 89
imp 9413 89
all 9414
imp 9415 89
imp 9398 9416
imp 9417 89
imp 9394 9418
imp 9419 89
= 539 506
imp 9421 89
all 9422
imp 9423 89
imp 9424 89
imp 9425 512
imp 9424 514
imp 9427 89
imp 9426 9428
imp 9429 89
imp 9430 89
imp 9420 9431
imp 9432 89
imp 9433 89
all 9434
imp 9435 89
= 3258 539
imp 9437 89
all 9438
imp 9439 89
imp 9440 191
= 8181 411
imp 9442 89
all 9443
imp 9444 89
= 8186 296
imp 3304 8214
imp 9447 89
imp 9448 89
imp 9446 9449
imp 9450 89
imp 9451 89
all 9452
imp 9453 89
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
imp 9460 89
all 9461
imp 9462 89
imp 9445 9463
imp 9464 89
imp 9441 9465
imp 9466 89
imp 9467 640
imp 9468 89
imp 9469 89
imp 9436 9470
imp 9471 89
imp 9472 89
all 9473
imp 9474 89
imp 9475 89
all 9476
imp 9477 89
imp 9478 8264
imp 9479 89
imp 9480 89
all 9481
imp 9482 89
imp 9483 89
all 9484
imp 9485 89
imp 9486 6974
imp 9487 89
imp 9488 89
imp 6836 9489
imp 9490 89
imp 9491 89
all 9492
imp 9493 89
imp 9494 89
spec 9495 447 4034
= 2874 550
imp 9497 89
all 9498
imp 9499 89
imp 9500 191
= 2952 539
imp 9502 89
all 9503
imp 9504 89
= 2957 586
imp 2920 2997
imp 9507 89
imp 9508 89
imp 9506 9509
imp 9510 89
imp 9511 89
all 9512
imp 9513 89
imp 9514 89
all 9515
imp 9516 89
imp 9517 89
all 9518
imp 9519 89
imp 9520 89
all 9521
imp 9522 89
imp 9505 9523
imp 9524 89
imp 9501 9525
imp 9526 89
= 550 506
imp 9528 89
all 9529
imp 9530 89
imp 9531 89
imp 9532 512
imp 9531 514
imp 9534 89
imp 9533 9535
imp 9536 89
imp 9537 89
imp 9527 9538
imp 9539 89
imp 9540 89
all 9541
imp 9542 89
= 755 550
imp 9544 89
all 9545
imp 9546 89
imp 9547 191
= 2952 528
imp 9549 89
all 9550
imp 9551 89
= 2957 539
imp 789 2997
imp 9554 89
imp 9555 89
imp 9553 9556
imp 9557 89
imp 9558 89
all 9559
imp 9560 89
imp 9561 89
all 9562
imp 9563 89
imp 9564 89
all 9565
imp 9566 89
imp 9567 89
all 9568
imp 9569 89
imp 9552 9570
imp 9571 89
imp 9548 9572
imp 9573 89
imp 9574 640
imp 9575 89
imp 9576 89
imp 9543 9577
imp 9578 89
imp 9579 89
all 9580
imp 9581 89
imp 9582 89
all 9583
imp 9584 89
= 525 59
imp 9586 89
imp 3044 9587
imp 9588 89
imp 9589 89
imp 9585 9590
imp 9591 89
imp 9592 89
all 9593
imp 9594 89
imp 9595 89
all 9596
imp 9597 89
imp 9598 7149
imp 9599 89
imp 9600 89
imp 6999 9601
imp 9602 89
spec 9387 263 4034
mp 9598 4034 4034
mp 7148 9605 4034
intro 9606
mp 9600 7216 9607
intro 9608
mp 9603 9604 9609
intro 9610
mp 9389 9496 9611
intro 9612
subst 9284 525 1 6656 9613
mp 8283 4034 9614
intro 9615
mp 6131 9273 9616
intro 9617
dne 9618
intro 9619
gen 9620
mp 8396 6129 9621
intro 9622
mp 8887 6128 9623
intro 9624
mp 8890 8993 9625
intro 9626
mp 8991 8992 9627
intro 9628
intro 9629
mp 5839 9630 7248
intro 9631
mp 5807 9632 7255
intro 9633
mp 5842 9634 4034
mp 8969 4034 9635
intro 9636
gen 9637
mp 5844 4034 9638
intro 9639
dne 9640
mp 8910 4034 9641
intro 9642
gen 9643
mp 5847 5907 9644
intro 9645
dne 9646
intro 9647
mp 3068 4034 4034
intro 9649
intro 9650
mp 3070 4034 9651
intro 9652
dne 9653
mp 3068 9648 9654
intro 9655
mp 3070 4034 7282
intro 9657
dne 9658
mp 1974 9656 9659
intro 9660
mp 3071 4034 4034
intro 9662
intro 9663
mp 3073 4034 9664
intro 9665
dne 9666
mp 3071 9661 9667
intro 9668
mp 3073 4034 7298
intro 9670
dne 9671
mp 251 9669 9672
intro 9673
mp 3074 9674 4034
mp 8896 4034 9675
intro 9676
gen 9677
mp 3076 4034 9678
intro 9679
dne 9680
mp 8885 4034 9681
intro 9682
gen 9683
mp 3079 4034 9684
intro 9685
dne 9686
intro 9687
intro 9688
gen 9689
gen 9690
gen 9691
gen 9692
gen 9693
gen 9694
gen 9695
mp 3253 8874 9696
intro 9697
= 447 506
imp 9699 89
all 9700
imp 9701 89
imp 9702 89
imp 9703 512
imp 9702 514
imp 9705 89
imp 9704 9706
imp 9707 89
imp 9708 89
imp 2824 9709
imp 9710 89
imp 9711 89
all 9712
imp 9713 89
imp 2009 191
imp 2086 481
imp 9716 89
imp 9717 89
imp 2052 9718
imp 9719 89
imp 9720 89
imp 2017 9721
imp 9722 89
imp 9723 89
all 9724
imp 9725 89
imp 9726 89
all 9727
imp 9728 89
imp 9729 89
all 9730
imp 9731 89
imp 9732 89
all 9733
imp 9734 89
imp 2015 9735
imp 9736 89
imp 9715 9737
imp 9738 89
imp 9739 669
imp 9740 89
imp 9741 89
imp 9714 9742
imp 9743 89
imp 9744 89
all 9745
imp 9746 89
imp 9747 89
all 9748
imp 9749 89
imp 9750 89
all 9751
= 6657 263
imp 9753 89
all 9754
imp 9755 89
imp 9756 191
= 2613 274
imp 9758 89
all 9759
imp 9760 89
= 2618 309
imp 7858 2646
imp 9763 89
imp 9764 89
imp 9762 9765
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
imp 9761 9779
imp 9780 89
imp 9757 9781
imp 9782 89
imp 9783 2678
imp 9784 89
imp 9785 89
all 9786
imp 9787 89
imp 9788 2713
imp 9789 89
imp 9790 89
all 9791
imp 9792 89
imp 9793 89
all 9794
imp 9795 89
imp 9796 89
all 9797
imp 9798 89
= 2728 263
imp 9800 89
all 9801
imp 9802 89
imp 9803 191
= 2613 291
imp 9805 89
all 9806
imp 9807 89
= 2618 528
imp 2773 2646
imp 9810 89
imp 9811 89
imp 9809 9812
imp 9813 89
imp 9814 89
all 9815
imp 9816 89
imp 9817 89
all 9818
imp 9819 89
imp 9820 89
all 9821
imp 9822 89
imp 9823 89
all 9824
imp 9825 89
imp 9808 9826
imp 9827 89
imp 9804 9828
imp 9829 89
imp 9830 2678
imp 9831 89
imp 9832 89
all 9833
imp 9834 89
imp 9835 2713
imp 9836 89
imp 9837 89
all 9838
imp 9839 89
imp 9840 89
all 9841
imp 9842 89
imp 9843 89
all 9844
imp 9845 89
all 9846
spec 2726 17 4034
spec 9847 1 9848
spec 9799 5 9849
= 3081 291
imp 9851 89
all 9852
imp 9853 89
imp 9854 191
= 7730 541
imp 9856 89
all 9857
imp 9858 89
= 7735 550
imp 3115 7787
imp 9861 89
imp 9862 89
imp 9860 9863
imp 9864 89
imp 9865 89
all 9866
imp 9867 89
imp 9868 89
all 9869
imp 9870 89
imp 9871 89
all 9872
imp 9873 89
imp 9874 89
all 9875
imp 9876 89
imp 9859 9877
imp 9878 89
imp 9855 9879
imp 9880 89
imp 9881 7819
imp 9882 89
imp 9883 89
all 9884
imp 9885 89
= 6657 525
imp 9887 89
all 9888
imp 9889 89
imp 9890 191
+ 525 1
= 9892 274
imp 9893 89
all 9894
imp 9895 89
+ 541 112
= 9897 309
= 410 553
imp 9899 89
all 9900
imp 9901 89
+ 558 127
= 17 9903
imp 9904 89
all 9905
imp 9906 89
imp 9907 89
imp 9902 9908
imp 9909 89
imp 9910 89
imp 549 9911
imp 9912 89
imp 9913 89
imp 326 9914
imp 9915 89
imp 9916 89
all 9917
imp 9918 89
imp 9919 89
all 9920
imp 9921 89
imp 9922 481
imp 9923 89
imp 9924 89
imp 7858 9925
imp 9926 89
imp 9927 89
imp 9898 9928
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
imp 9939 89
all 9940
imp 9941 89
imp 9896 9942
imp 9943 89
imp 9891 9944
imp 9945 89
imp 9946 640
imp 9947 89
imp 9948 89
imp 9886 9949
imp 9950 89
imp 9951 89
all 9952
imp 9953 89
imp 9954 89
all 9955
imp 9956 89
* 370 274
s 9958
= 7 9959
imp 9960 89
all 9961
imp 9962 89
* 1 9959
+ 9964 5
= 291 9965
imp 9966 89
all 9967
imp 9968 89
imp 9969 89
imp 9963 9970
imp 9971 89
imp 9972 669
imp 9973 89
imp 9974 89
imp 9957 9975
imp 9976 89
imp 9977 89
all 9978
imp 9979 89
imp 9980 89
all 9981
imp 9982 89
imp 9983 89
all 9984
imp 9985 89
= 7 6133
imp 9987 89
all 9988
imp 9989 89
+ 6138 5
= 525 9991
imp 9992 89
all 9993
imp 9994 89
imp 9995 89
imp 9990 9996
imp 9997 89
imp 9998 89
all 9999
imp 1512 89
all 10001
imp 10002 89
= 291 339
imp 10004 89
all 10005
imp 10006 89
imp 10007 89
imp 337 10008
imp 10009 89
imp 10010 89
all 10011
imp 10012 89
all 10013
spec 1171 263 4034
spec 10014 127 10015
spec 10003 5 10016
= 7724 541
imp 10018 89
all 10019
imp 10020 89
imp 10021 191
= 821 309
imp 10023 89
all 10024
imp 10025 89
= 826 411
imp 7760 865
imp 10028 89
imp 10029 89
imp 10027 10030
imp 10031 89
imp 10032 89
all 10033
imp 10034 89
imp 10035 89
all 10036
imp 10037 89
imp 10038 89
all 10039
imp 10040 89
imp 10041 89
all 10042
imp 10043 89
imp 10026 10044
imp 10045 89
imp 10022 10046
imp 10047 89
imp 10048 8339
imp 10049 89
imp 10050 89
all 10051
imp 10052 89
imp 2794 640
imp 10054 89
imp 10055 89
imp 10053 10056
imp 10057 89
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
* 448 291
s 10065
= 7 10066
imp 10067 89
all 10068
imp 10069 89
* 1 10066
+ 10071 5
= 541 10072
imp 10073 89
all 10074
imp 10075 89
imp 10076 89
imp 10070 10077
imp 10078 89
imp 10079 669
imp 10080 89
imp 10081 89
imp 10064 10082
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
= 1184 59
imp 10094 89
imp 9972 10095
imp 10096 89
imp 10097 89
imp 9957 10098
imp 10099 89
imp 10100 89
all 10101
imp 10102 89
imp 10103 89
all 10104
imp 10105 89
spec 10091 59 4034
= 127 59
imp 10108 89
imp 2824 10109
imp 10110 89
imp 10111 89
imp 2799 10112
imp 10113 89
imp 10114 89
all 10115
imp 10116 89
imp 10117 89
all 10118
imp 10119 89
= 69 70
imp 10121 89
imp 2850 10122
imp 10123 89
imp 10124 89
imp 10120 10125
imp 10126 89
imp 10127 89
all 10128
imp 10129 89
spec 10104 5 4034
= 525 506
imp 10132 89
all 10133
imp 10134 89
imp 10135 89
imp 10136 512
imp 10135 514
imp 10138 89
imp 10137 10139
imp 10140 89
imp 10141 89
imp 9946 10142
imp 10143 89
imp 10144 89
all 10145
imp 10146 89
+ 448 1
= 10148 263
imp 10149 89
all 10150
imp 10151 89
imp 10152 191
= 2613 447
imp 10154 89
all 10155
imp 10156 89
= 2618 291
= 371 1712
imp 10159 89
all 10160
imp 10161 89
+ 1717 263
= 17 10163
imp 10164 89
all 10165
imp 10166 89
imp 10167 89
imp 10162 10168
imp 10169 89
imp 10170 89
imp 1710 10171
imp 10172 89
imp 10173 89
imp 326 10174
imp 10175 89
imp 10176 89
all 10177
imp 10178 89
imp 10179 89
all 10180
imp 10181 89
imp 10182 2646
imp 10183 89
imp 10184 89
imp 10158 10185
imp 10186 89
imp 10187 89
all 10188
imp 10189 89
imp 10190 89
all 10191
imp 10192 89
imp 10193 89
all 10194
imp 10195 89
imp 10196 89
all 10197
imp 10198 89
imp 10157 10199
imp 10200 89
imp 10153 10201
imp 10202 89
imp 10203 640
imp 10204 89
imp 10205 89
imp 10147 10206
imp 10207 89
imp 10208 89
all 10209
imp 10210 89
imp 10211 89
all 10212
imp 10213 89
= 59 59
imp 10215 89
imp 9998 10216
imp 10217 89
imp 10218 89
imp 10214 10219
imp 10220 89
spec 10128 1 4034
mp 10214 4034 4034
mp 9998 4034 4034
refl 59
law 10225
mp 10215 10224 10226
intro 10227
mp 10218 10223 10228
intro 10229
mp 10221 10222 10230
intro 10231
mp 10130 10131 10232
intro 10233
mp 10106 10107 10234
intro 10235
mp 10093 4034 10236
intro 10237
gen 10238
mp 10000 10017 10239
intro 10240
dne 10241
mp 9986 4034 10242
intro 10243
gen 10244
mp 9752 9850 10245
intro 10246
dne 10247
gen 10248
gen 10249
gen 10250
gen 10251
gen 10252
mp 2869 9698 10253
intro 10254
= 371 112
imp 10256 89
all 10257
imp 10258 89
imp 10259 191
= 113 263
imp 10261 89
all 10262
imp 10263 89
= 2315 274
imp 2052 2392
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
imp 10286 2597
imp 10287 89
imp 10288 89
all 10289
imp 10290 89
imp 10291 89
all 10292
= 10148 112
imp 10294 89
all 10295
imp 10296 89
imp 10297 191
= 113 447
imp 10299 89
all 10300
imp 10301 89
= 2315 291
imp 10182 2392
imp 10304 89
imp 10305 89
imp 10303 10306
imp 10307 89
imp 10308 89
all 10309
imp 10310 89
imp 10311 89
all 10312
imp 10313 89
imp 10314 89
all 10315
imp 10316 89
imp 10317 89
all 10318
imp 10319 89
imp 10302 10320
imp 10321 89
imp 10298 10322
imp 10323 89
imp 10324 2597
imp 10325 89
imp 10326 89
all 10327
imp 10328 89
imp 10329 89
all 10330
imp 10331 89
spec 2606 17 4034
spec 10332 1 10333
imp 7879 9709
imp 10335 89
imp 10336 89
all 10337
imp 10338 89
= 371 447
imp 10340 89
all 10341
imp 10342 89
imp 10343 191
= 1697 263
imp 10345 89
all 10346
imp 10347 89
= 1702 274
imp 2052 2803
imp 10350 89
imp 10351 89
imp 10349 10352
imp 10353 89
imp 10354 89
all 10355
imp 10356 89
imp 10357 89
all 10358
imp 10359 89
imp 10360 89
all 10361
imp 10362 89
imp 10363 89
all 10364
imp 10365 89
imp 10348 10366
imp 10367 89
imp 10344 10368
imp 10369 89
imp 10370 669
imp 10371 89
imp 10372 89
imp 10339 10373
imp 10374 89
imp 10375 89
all 10376
imp 10377 89
imp 10378 89
all 10379
imp 10380 89
imp 10381 89
all 10382
imp 10383 89
imp 2455 191
= 2016 447
imp 1666 9718
imp 10387 89
imp 10388 89
imp 10386 10389
imp 10390 89
imp 10391 89
all 10392
imp 10393 89
imp 10394 89
all 10395
imp 10396 89
imp 10397 89
all 10398
imp 10399 89
imp 10400 89
all 10401
imp 10402 89
imp 132 10403
imp 10404 89
imp 10385 10405
imp 10406 89
imp 10407 89
all 10408
= 410 17
imp 10410 89
all 10411
imp 10412 89
imp 10413 191
= 25 127
imp 10415 89
all 10416
imp 10417 89
= 1630 525
imp 2340 2279
imp 10420 89
imp 10421 89
imp 10419 10422
imp 10423 89
imp 10424 89
all 10425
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
imp 10418 10436
imp 10437 89
imp 10414 10438
imp 10439 89
imp 10440 89
all 10441
imp 10442 89
spec 2585 5 4034
spec 10443 17 10444
= 2728 525
imp 10446 89
all 10447
imp 10448 89
imp 10449 191
= 9892 291
imp 10451 89
all 10452
imp 10453 89
= 9897 528
imp 2773 9925
imp 10456 89
imp 10457 89
imp 10455 10458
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
imp 10454 10472
imp 10473 89
imp 10450 10474
imp 10475 89
imp 10476 10142
imp 10477 89
imp 10478 89
all 10479
imp 10480 89
= 10148 525
imp 10482 89
all 10483
imp 10484 89
imp 10485 191
= 9892 447
imp 10487 89
all 10488
imp 10489 89
= 9897 291
imp 10182 9925
imp 10492 89
imp 10493 89
imp 10491 10494
imp 10495 89
imp 10496 89
all 10497
imp 10498 89
imp 10499 89
all 10500
imp 10501 89
imp 10502 89
all 10503
imp 10504 89
imp 10505 89
all 10506
imp 10507 89
imp 10490 10508
imp 10509 89
imp 10486 10510
imp 10511 89
imp 10512 669
imp 10513 89
imp 10514 89
imp 10481 10515
imp 10516 89
imp 10517 89
all 10518
imp 10519 89
imp 10520 89
all 10521
imp 10522 89
imp 10523 89
all 10524
imp 10525 89
imp 10370 10095
imp 10527 89
imp 10528 89
imp 10339 10529
imp 10530 89
imp 10531 89
all 10532
imp 10533 89
imp 10534 89
all 10535
imp 10536 89
spec 10524 59 4034
= 112 1
imp 2672 10539
= 112 0
imp 2671 10541
imp 10542 89
imp 10540 10543
imp 10544 89
imp 10545 89
imp 2667 10546
imp 10547 89
imp 10548 89
all 10549
imp 10550 89
imp 2710 10122
imp 10552 89
imp 10553 89
imp 10551 10554
imp 10555 89
imp 10556 89
all 10557
imp 10558 89
spec 10535 5 4034
= 10148 127
imp 10561 89
all 10562
imp 10563 89
imp 10564 191
= 128 447
imp 10566 89
all 10567
imp 10568 89
= 2016 291
imp 10182 9718
imp 10571 89
imp 10572 89
imp 10570 10573
imp 10574 89
imp 10575 89
all 10576
imp 10577 89
imp 10578 89
all 10579
imp 10580 89
imp 10581 89
all 10582
imp 10583 89
imp 10584 89
all 10585
imp 10586 89
imp 10569 10587
imp 10588 89
imp 10565 10589
imp 10590 89
= 127 506
imp 10592 89
all 10593
imp 10594 89
imp 10595 89
imp 10596 512
imp 10595 514
imp 10598 89
imp 10597 10599
imp 10600 89
imp 10601 89
imp 10591 10602
imp 10603 89
imp 10604 89
all 10605
imp 10606 89
imp 10407 10216
imp 10608 89
imp 10609 89
imp 10607 10610
imp 10611 89
spec 10557 1 4034
mp 10607 4034 4034
mp 10407 4034 4034
mp 10215 10615 10226
intro 10616
mp 10609 10614 10617
intro 10618
mp 10612 10613 10619
intro 10620
mp 10559 10560 10621
intro 10622
mp 10537 10538 10623
intro 10624
mp 10526 4034 10625
intro 10626
gen 10627
mp 10409 10445 10628
intro 10629
dne 10630
mp 10384 4034 10631
intro 10632
gen 10633
mp 10293 10334 10634
intro 10635
dne 10636
gen 10637
gen 10638
gen 10639
mp 2727 10255 10640
intro 10641
spec 10443 1 10444
imp 10596 104
imp 10595 2010
imp 10645 89
imp 10644 10646
imp 10647 89
imp 10648 89
imp 9739 10649
imp 10650 89
imp 10651 89
all 10652
imp 10653 89
imp 10654 89
all 10655
imp 10656 89
= 17 506
imp 10658 89
all 10659
imp 10660 89
imp 10661 89
spec 10655 1 4034
= 1 1
imp 10662 10664
imp 10661 191
imp 10666 89
imp 10665 10667
imp 10668 89
imp 10669 89
imp 2300 10670
imp 10671 89
spec 2600 1 4034
mp 2300 4034 4034
intro 6655
mp 10665 4034 10675
mp 10661 4034 4034
intro 10677
dne 10678
intro 10679
mp 10666 10676 10680
intro 10681
mp 10669 10674 10682
intro 10683
mp 10672 10673 10684
intro 10685
mp 2602 10663 10686
intro 10687
mp 10657 4034 10688
intro 10689
= 0 1
imp 2591 10691
imp 2590 953
imp 10693 89
imp 10692 10694
imp 10695 89
imp 10696 89
imp 2413 10697
imp 10698 89
imp 10699 89
all 10700
imp 10701 89
spec 10655 0 4034
imp 10662 10691
imp 10661 953
imp 10705 89
imp 10704 10706
imp 10707 89
imp 10708 89
imp 2300 10709
imp 10710 89
spec 10700 1 4034
mp 10704 4034 10680
refl 0
law 10714
intro 10715
mp 10705 10713 10716
intro 10717
mp 10708 10674 10718
intro 10719
mp 10711 10712 10720
intro 10721
mp 10702 10703 10722
intro 10723
mp 10657 4034 10724
intro 10725
mp 10662 10690 10726
intro 10727
dne 10728
mp 10657 4034 10729
intro 10730
gen 10731
mp 2583 10643 10732
intro 10733
dne 10734
gen 10735
gen 10736
mp 2607 10642 10737
intro 10738
= 6487 17
imp 10740 89
all 10741
imp 10742 89
imp 10743 191
= 25 256
imp 10745 89
all 10746
imp 10747 89
= 1630 448
= 371 2467
imp 10750 89
all 10751
imp 10752 89
+ 2472 263
= 17 10754
imp 10755 89
all 10756
imp 10757 89
imp 10758 89
imp 10753 10759
imp 10760 89
imp 10761 89
imp 2464 10762
imp 10763 89
imp 10764 89
imp 326 10765
imp 10766 89
imp 10767 89
all 10768
imp 10769 89
imp 10770 89
all 10771
imp 10772 89
imp 10773 2279
imp 10774 89
imp 10775 89
imp 10749 10776
imp 10777 89
imp 10778 89
all 10779
imp 10780 89
imp 10781 89
all 10782
imp 10783 89
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
all 10788
imp 10789 89
imp 10748 10790
imp 10791 89
imp 10744 10792
imp 10793 89
imp 10794 89
all 10795
imp 10796 89
all 10797
imp 2585 10798
all 10799
imp 1077 191
= 25 0
imp 10802 89
all 10803
imp 10804 89
= 1630 0
= 371 238
imp 10807 89
all 10808
imp 10809 89
+ 243 263
= 17 10811
imp 10812 89
all 10813
imp 10814 89
imp 10815 89
imp 10810 10816
imp 10817 89
imp 10818 89
imp 1061 10819
imp 10820 89
imp 10821 89
imp 326 10822
imp 10823 89
imp 10824 89
all 10825
imp 10826 89
imp 10827 89
all 10828
imp 10829 89
imp 10830 2279
imp 10831 89
imp 10832 89
imp 10806 10833
imp 10834 89
imp 10835 89
all 10836
imp 10837 89
imp 10838 89
all 10839
imp 10840 89
imp 10841 89
all 10842
imp 10843 89
imp 10844 89
all 10845
imp 10846 89
imp 10805 10847
imp 10848 89
imp 10801 10849
imp 10850 89
imp 10851 89
all 10852
imp 10853 89
all 10854
ind 2585
imp 1081 953
imp 216 89
all 10858
imp 10859 89
= 955 0
imp 10830 1030
imp 10862 89
imp 10863 89
imp 10861 10864
imp 10865 89
imp 10866 89
all 10867
imp 10868 89
imp 10869 89
all 10870
imp 10871 89
imp 10872 89
all 10873
imp 10874 89
imp 10875 89
all 10876
imp 10877 89
imp 10860 10878
imp 10879 89
imp 10857 10880
imp 10881 89
spec 10852 0 4034
imp 1081 10882
spec 1053 0 4034
spec 10884 1 10885
imp 10691 89
imp 10887 1081
imp 97 10888
spec 210 0 4034
spec 10889 1 10890
spec 97 1 4034
mp 97 10891 10892
subst 191 0 1 4034 10715
mp 191 4034 10894
intro 10895
mp 10887 10893 10896
mp 1081 10886 10897
mp 10882 10883 10898
intro 10899
mp 10854 4034 10900
intro 10901
imp 1081 1780
imp 10830 2424
imp 10904 89
imp 10905 89
imp 10861 10906
imp 10907 89
imp 10908 89
all 10909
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
imp 10860 10920
imp 10921 89
imp 10903 10922
imp 10923 89
spec 10852 51 4034
subst 6653 1 0 4034 6655
spec 1861 0 4034
subst 10924 0 1 10926 10927
mp 10924 10925 10928
intro 10929
mp 10854 4034 10930
intro 10931
mp 192 10902 10932
intro 10933
dne 10934
gen 10935
mp 10855 10856 10936
spec 198 1 4034
mp 192 10938 4034
= 2517 112
imp 10940 89
all 10941
imp 10942 89
imp 10943 191
= 113 409
imp 10945 89
all 10946
imp 10947 89
= 2315 526
imp 2551 2392
imp 10950 89
imp 10951 89
imp 10949 10952
imp 10953 89
imp 10954 89
all 10955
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
imp 10948 10966
imp 10967 89
imp 10944 10968
imp 10969 89
imp 10970 89
all 10971
imp 10972 89
= 371 17
imp 10974 89
all 10975
imp 10976 89
imp 10977 191
= 25 263
imp 10979 89
all 10980
imp 10981 89
= 1630 274
imp 2052 2279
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
imp 11004 89
all 11005
imp 11006 89
spec 11007 1 4034
= 2188 127
imp 11009 89
all 11010
imp 11011 89
imp 11012 191
= 128 370
imp 11014 89
all 11015
imp 11016 89
= 2016 275
imp 2229 9718
imp 11019 89
imp 11020 89
imp 11018 11021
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
imp 11017 11035
imp 11036 89
imp 11013 11037
imp 11038 89
imp 11039 89
all 11040
imp 11041 89
= 371 256
imp 11043 89
all 11044
imp 11045 89
imp 11046 191
= 273 263
imp 11048 89
all 11049
imp 11050 89
= 2456 274
imp 2052 2495
imp 11053 89
imp 11054 89
imp 11052 11055
imp 11056 89
imp 11057 89
all 11058
imp 11059 89
imp 11060 89
all 11061
imp 11062 89
imp 11063 89
all 11064
imp 11065 89
imp 11066 89
all 11067
imp 11068 89
imp 11051 11069
imp 11070 89
imp 11047 11071
imp 11072 89
imp 11073 89
all 11074
= 10148 17
imp 11076 89
all 11077
imp 11078 89
imp 11079 191
= 25 447
imp 11081 89
all 11082
imp 11083 89
= 1630 291
imp 10182 2279
imp 11086 89
imp 11087 89
imp 11085 11088
imp 11089 89
imp 11090 89
all 11091
imp 11092 89
imp 11093 89
all 11094
imp 11095 89
imp 11096 89
all 11097
imp 11098 89
imp 11099 89
all 11100
imp 11101 89
imp 11084 11102
imp 11103 89
imp 11080 11104
imp 11105 89
imp 11106 89
all 11107
imp 11108 89
spec 11109 6 4034
+ 4483 1
= 11111 263
imp 11112 89
all 11113
imp 11114 89
imp 11115 191
= 2613 448
imp 11117 89
all 11118
imp 11119 89
= 2618 1639
= 169 412
imp 11122 89
all 11123
imp 11124 89
imp 11125 366
all 11126
all 11127
s 754
* 11129 5
s 11130
= 371 11131
imp 11132 89
all 11133
imp 11134 89
* 1 11131
+ 11136 263
= 17 11137
imp 11138 89
all 11139
imp 11140 89
imp 11141 89
imp 11135 11142
imp 11143 89
imp 11144 89
imp 11128 11145
imp 11146 89
imp 11147 89
imp 326 11148
imp 11149 89
imp 11150 89
all 11151
imp 11152 89
imp 11153 89
all 11154
imp 11155 89
imp 11156 2646
imp 11157 89
imp 11158 89
imp 11121 11159
imp 11160 89
imp 11161 89
all 11162
imp 11163 89
imp 11164 89
all 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
imp 11170 89
all 11171
imp 11172 89
imp 11120 11173
imp 11174 89
imp 11116 11175
imp 11176 89
imp 11177 89
all 11178
imp 11179 89
imp 11012 216
imp 2086 2236
imp 11182 89
imp 11183 89
imp 2229 11184
imp 11185 89
imp 11186 89
imp 11018 11187
imp 11188 89
imp 11189 89
all 11190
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
imp 11017 11201
imp 11202 89
imp 11181 11203
imp 11204 89
spec 11178 8 4034
= 11111 5
imp 11207 89
all 11208
imp 11209 89
= 18 0
imp 11210 11211
= 8 448
imp 11213 89
all 11214
imp 11215 89
= 955 1639
* 59 5793
= 11218 17
imp 11219 89
imp 475 11220
imp 11221 89
imp 11222 89
imp 1021 11223
imp 11224 89
imp 11225 89
imp 11156 11226
imp 11227 89
imp 11228 89
imp 11217 11229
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
imp 11240 89
all 11241
imp 11242 89
imp 11216 11243
imp 11244 89
imp 11212 11245
imp 11246 89
= 1 127
refl 112
law 11249
subst 11248 112 168 4034 11250
imp 10259 2010
imp 2052 2367
imp 11253 89
imp 11254 89
imp 10265 11255
imp 11256 89
imp 11257 89
all 11258
imp 11259 89
imp 11260 89
all 11261
imp 11262 89
imp 11263 89
all 11264
imp 11265 89
imp 11266 89
all 11267
imp 11268 89
imp 10264 11269
imp 11270 89
imp 11252 11271
imp 11272 89
imp 10564 514
* 59 447
= 11275 17
imp 11276 89
imp 475 11277
imp 11278 89
imp 11279 89
imp 2086 11280
imp 11281 89
imp 11282 89
imp 10182 11283
imp 11284 89
imp 11285 89
imp 10570 11286
imp 11287 89
imp 11288 89
all 11289
imp 11290 89
imp 11291 89
all 11292
imp 11293 89
imp 11294 89
all 11295
imp 11296 89
imp 11297 89
all 11298
imp 11299 89
imp 10569 11300
imp 11301 89
imp 11274 11302
imp 11303 89
= 10148 409
imp 11305 89
all 11306
imp 11307 89
imp 11308 191
= 410 447
imp 11310 89
all 11311
imp 11312 89
= 2126 291
imp 10182 2165
imp 11315 89
imp 11316 89
imp 11314 11317
imp 11318 89
imp 11319 89
all 11320
imp 11321 89
imp 11322 89
all 11323
imp 11324 89
imp 11325 89
all 11326
imp 11327 89
imp 11328 89
all 11329
imp 11330 89
imp 11313 11331
imp 11332 89
imp 11309 11333
imp 11334 89
= 11111 409
imp 11336 89
all 11337
imp 11338 89
imp 11339 10802
= 410 448
imp 11341 89
all 11342
imp 11343 89
= 2126 1639
+ 447 127
* 59 11346
= 11347 17
imp 11348 89
imp 475 11349
imp 11350 89
imp 11351 89
imp 2162 11352
imp 11353 89
imp 11354 89
imp 11156 11355
imp 11356 89
imp 11357 89
imp 11345 11358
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
imp 11344 11372
imp 11373 89
imp 11340 11374
imp 11375 89
imp 11335 11376
imp 11304 11377
imp 2611 2010
imp 2643 2092
imp 11380 89
imp 11381 89
imp 578 11382
imp 11383 89
imp 11384 89
imp 2619 11385
imp 11386 89
imp 11387 89
all 11388
imp 11389 89
imp 11390 89
all 11391
imp 11392 89
imp 11393 89
all 11394
imp 11395 89
imp 11396 89
all 11397
imp 11398 89
imp 2617 11399
imp 11400 89
imp 11379 11401
imp 11402 89
= 527 370
imp 11404 89
all 11405
imp 11406 89
imp 11407 191
= 371 525
imp 11409 89
all 11410
imp 11411 89
+ 275 112
= 11413 541
= 410 2204
imp 11415 89
all 11416
imp 11417 89
+ 2209 127
= 17 11419
imp 11420 89
all 11421
imp 11422 89
imp 11423 89
imp 11418 11424
imp 11425 89
imp 11426 89
imp 2201 11427
imp 11428 89
imp 11429 89
imp 326 11430
imp 11431 89
imp 11432 89
all 11433
imp 11434 89
imp 11435 89
all 11436
imp 11437 89
imp 11438 481
imp 11439 89
imp 11440 89
imp 578 11441
imp 11442 89
imp 11443 89
imp 11414 11444
imp 11445 89
imp 11446 89
all 11447
imp 11448 89
imp 11449 89
all 11450
imp 11451 89
imp 11452 89
all 11453
imp 11454 89
imp 11455 89
all 11456
imp 11457 89
imp 11412 11458
imp 11459 89
imp 11408 11460
imp 11461 89
+ 5058 1
= 11463 370
imp 11464 89
all 11465
imp 11466 89
imp 11467 216
= 371 526
imp 11469 89
all 11470
imp 11471 89
= 11413 652
= 169 2746
imp 11474 89
all 11475
imp 11476 89
imp 11477 366
all 11478
all 11479
s 551
* 11481 5
s 11482
= 371 11483
imp 11484 89
all 11485
imp 11486 89
* 1 11483
+ 11488 263
= 17 11489
imp 11490 89
all 11491
imp 11492 89
imp 11493 89
imp 11487 11494
imp 11495 89
imp 11496 89
imp 11480 11497
imp 11498 89
imp 11499 89
imp 326 11500
imp 11501 89
imp 11502 89
all 11503
imp 11504 89
imp 11505 89
all 11506
imp 11507 89
imp 11438 2236
imp 11509 89
imp 11510 89
imp 11508 11511
imp 11512 89
imp 11513 89
imp 11473 11514
imp 11515 89
imp 11516 89
all 11517
imp 11518 89
imp 11519 89
all 11520
imp 11521 89
imp 11522 89
all 11523
imp 11524 89
imp 11525 89
all 11526
imp 11527 89
imp 11472 11528
imp 11529 89
imp 11468 11530
imp 11531 89
imp 11462 11532
imp 11403 11533
all 11534
= 6657 112
imp 11536 89
all 11537
imp 11538 89
imp 11539 2010
= 113 274
imp 11541 89
all 11542
imp 11543 89
= 2315 309
imp 7858 2367
imp 11546 89
imp 11547 89
imp 11545 11548
imp 11549 89
imp 11550 89
all 11551
imp 11552 89
imp 11553 89
all 11554
imp 11555 89
imp 11556 89
all 11557
imp 11558 89
imp 11559 89
all 11560
imp 11561 89
imp 11544 11562
imp 11563 89
imp 11540 11564
imp 11565 89
= 6657 256
imp 11567 89
all 11568
imp 11569 89
imp 11570 191
= 273 274
imp 11572 89
all 11573
imp 11574 89
= 2456 309
imp 7858 2495
imp 11577 89
imp 11578 89
imp 11576 11579
imp 11580 89
imp 11581 89
all 11582
imp 11583 89
imp 11584 89
all 11585
imp 11586 89
imp 11587 89
all 11588
imp 11589 89
imp 11590 89
all 11591
imp 11592 89
imp 11575 11593
imp 11594 89
imp 11571 11595
imp 11596 89
+ 5848 1
= 11598 256
imp 11599 89
all 11600
imp 11601 89
imp 11602 216
= 273 275
imp 11604 89
all 11605
imp 11606 89
= 2456 2025
= 169 835
imp 11609 89
all 11610
imp 11611 89
imp 11612 366
all 11613
all 11614
s 412
* 11616 5
s 11617
= 371 11618
imp 11619 89
all 11620
imp 11621 89
* 1 11618
+ 11623 263
= 17 11624
imp 11625 89
all 11626
imp 11627 89
imp 11628 89
imp 11622 11629
imp 11630 89
imp 11631 89
imp 11615 11632
imp 11633 89
imp 11634 89
imp 326 11635
imp 11636 89
imp 11637 89
all 11638
imp 11639 89
imp 11640 89
all 11641
imp 11642 89
imp 11643 2554
imp 11644 89
imp 11645 89
imp 11608 11646
imp 11647 89
imp 11648 89
all 11649
imp 11650 89
imp 11651 89
all 11652
imp 11653 89
imp 11654 89
all 11655
imp 11656 89
imp 11657 89
all 11658
imp 11659 89
imp 11607 11660
imp 11661 89
imp 11603 11662
imp 11663 89
imp 11597 11664
imp 11566 11665
all 11666
all 11667
spec 2580 127 4034
spec 11668 17 11669
spec 11535 5 11670
spec 11378 1 11671
mp 11273 11672 4034
mp 11073 11673 4034
subst 11247 168 112 11251 11674
mp 11205 11206 11675
intro 11676
mp 11180 4034 11677
intro 11678
gen 11679
mp 11075 11110 11680
intro 11681
dne 11682
mp 11042 4034 11683
intro 11684
gen 11685
mp 10442 11008 11686
intro 11687
dne 11688
mp 10973 4034 11689
intro 11690
gen 11691
mp 196 10939 11692
intro 11693
dne 11694
mp 10797 4034 11695
intro 11696
+ 350 1
= 11698 5
imp 11699 89
all 11700
imp 11701 89
imp 11702 1780
= 8 168
imp 11704 89
all 11705
imp 11706 89
= 955 370
imp 5867 366
all 11709
all 11710
= 371 5850
imp 11712 89
all 11713
imp 11714 89
+ 5855 263
= 17 11716
imp 11717 89
all 11718
imp 11719 89
imp 11720 89
imp 11715 11721
imp 11722 89
imp 11723 89
imp 11711 11724
imp 11725 89
imp 11726 89
imp 326 11727
imp 11728 89
imp 11729 89
all 11730
imp 11731 89
imp 11732 89
all 11733
imp 11734 89
imp 11735 2424
imp 11736 89
imp 11737 89
imp 11708 11738
imp 11739 89
imp 11740 89
all 11741
imp 11742 89
imp 11743 89
all 11744
imp 11745 89
imp 11746 89
all 11747
imp 11748 89
imp 11749 89
all 11750
imp 11751 89
imp 11707 11752
imp 11753 89
imp 11703 11754
imp 11755 89
spec 10795 51 4034
= 6487 5
imp 11758 89
all 11759
imp 11760 89
imp 11761 1780
= 8 256
imp 11763 89
all 11764
imp 11765 89
= 955 448
imp 10773 2424
imp 11768 89
imp 11769 89
imp 11767 11770
imp 11771 89
imp 11772 89
all 11773
imp 11774 89
imp 11775 89
all 11776
imp 11777 89
imp 11778 89
all 11779
imp 11780 89
imp 11781 89
all 11782
imp 11783 89
imp 11766 11784
imp 11785 89
imp 11762 11786
imp 11787 89
spec 1861 6 4034
subst 11788 0 1 10926 11789
mp 11756 11757 11790
intro 11791
mp 10797 4034 11792
intro 11793
mp 192 11697 11794
intro 11795
dne 11796
gen 11797
intro 11798
gen 11799
mp 10800 10937 11800
mp 2586 10739 11801
intro 11802
imp 2309 89
= 112 17
imp 11805 89
= 17 112
imp 11807 89
imp 10539 89
imp 11809 6534
imp 1450 11810
spec 210 17 4034
spec 11811 112 11812
= 371 5
imp 11814 89
all 11815
imp 11816 89
imp 11817 89
= 8 263
imp 11819 89
all 11820
imp 11821 89
imp 11818 11822
spec 1865 112 4034
spec 11823 17 11824
mp 11804 11825 4034
mp 2314 11813 11826
= 1 112
refl 17
law 11829
subst 11828 17 112 4034 11830
mp 11805 4034 11831
intro 11832
mp 11808 11827 11833
imp 2192 11211
imp 2162 11223
imp 11836 89
imp 11837 89
imp 2229 11838
imp 11839 89
imp 11840 89
imp 2194 11841
imp 11842 89
imp 11843 89
all 11844
imp 11845 89
imp 11846 89
all 11847
imp 11848 89
imp 11849 89
all 11850
imp 11851 89
imp 11852 89
all 11853
imp 11854 89
imp 1382 11855
imp 11856 89
imp 11835 11857
imp 11858 89
imp 2120 2010
imp 2162 2092
imp 11861 89
imp 11862 89
imp 2052 11863
imp 11864 89
imp 11865 89
imp 2127 11866
imp 11867 89
imp 11868 89
all 11869
imp 11870 89
imp 11871 89
all 11872
imp 11873 89
imp 11874 89
all 11875
imp 11876 89
imp 11877 89
all 11878
imp 11879 89
imp 2125 11880
imp 11881 89
imp 11860 11882
imp 11883 89
imp 2009 514
imp 2052 11283
imp 11886 89
imp 11887 89
imp 2017 11888
imp 11889 89
imp 11890 89
all 11891
imp 11892 89
imp 11893 89
all 11894
imp 11895 89
imp 11896 89
all 11897
imp 11898 89
imp 11899 89
all 11900
imp 11901 89
imp 2015 11902
imp 11903 89
imp 11885 11904
imp 11905 89
+ 409 5
= 11907 263
imp 10152 10541
* 59 525
= 11910 17
imp 11911 89
imp 475 11912
imp 11913 89
imp 11914 89
imp 2643 11915
imp 11916 89
imp 11917 89
imp 10182 11918
imp 11919 89
imp 11920 89
imp 10158 11921
imp 11922 89
imp 11923 89
all 11924
imp 11925 89
imp 11926 89
all 11927
imp 11928 89
imp 11929 89
all 11930
imp 11931 89
imp 11932 89
all 11933
imp 11934 89
imp 10157 11935
imp 11936 89
imp 11909 11937
imp 11938 89
= 10148 370
imp 11940 89
all 11941
imp 11942 89
imp 11943 191
= 11413 291
imp 10182 11441
imp 11946 89
imp 11947 89
imp 11945 11948
imp 11949 89
imp 11950 89
all 11951
imp 11952 89
imp 11953 89
all 11954
imp 11955 89
imp 11956 89
all 11957
imp 11958 89
imp 11959 89
all 11960
imp 11961 89
imp 10343 11962
imp 11963 89
imp 11944 11964
imp 11965 89
= 11111 370
imp 11967 89
all 11968
imp 11969 89
= 113 0
imp 11970 11971
= 371 448
imp 11973 89
all 11974
imp 11975 89
= 11413 1639
+ 525 127
* 59 11978
= 11979 17
imp 11980 89
imp 475 11981
imp 11982 89
imp 11983 89
imp 11438 11984
imp 11985 89
imp 11986 89
imp 11156 11987
imp 11988 89
imp 11989 89
imp 11977 11990
imp 11991 89
imp 11992 89
all 11993
imp 11994 89
imp 11995 89
all 11996
imp 11997 89
imp 11998 89
all 11999
imp 12000 89
imp 12001 89
all 12002
imp 12003 89
imp 11976 12004
imp 12005 89
imp 11972 12006
imp 12007 89
imp 11966 12008
imp 11939 12009
imp 11908 12010
+ 370 17
= 12012 447
imp 1694 2010
imp 1737 2092
imp 12015 89
imp 12016 89
imp 578 12017
imp 12018 89
imp 12019 89
imp 1703 12020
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
imp 12031 89
all 12032
imp 12033 89
imp 1701 12034
imp 12035 89
imp 12014 12036
imp 12037 89
= 527 448
imp 12039 89
all 12040
imp 12041 89
imp 12042 191
+ 1639 112
= 12044 541
= 410 11131
imp 12046 89
all 12047
imp 12048 89
+ 11136 127
= 17 12050
imp 12051 89
all 12052
imp 12053 89
imp 12054 89
imp 12049 12055
imp 12056 89
imp 12057 89
imp 11128 12058
imp 12059 89
imp 12060 89
imp 326 12061
imp 12062 89
imp 12063 89
all 12064
imp 12065 89
imp 12066 89
all 12067
imp 12068 89
imp 12069 481
imp 12070 89
imp 12071 89
imp 578 12072
imp 12073 89
imp 12074 89
imp 12045 12075
imp 12076 89
imp 12077 89
all 12078
imp 12079 89
imp 12080 89
all 12081
imp 12082 89
imp 12083 89
all 12084
imp 12085 89
imp 12086 89
all 12087
imp 12088 89
imp 10485 12089
imp 12090 89
imp 12043 12091
imp 12092 89
= 11463 448
imp 12094 89
all 12095
imp 12096 89
imp 12097 216
= 10148 526
imp 12099 89
all 12100
imp 12101 89
= 12044 652
imp 12069 2236
imp 12104 89
imp 12105 89
imp 11508 12106
imp 12107 89
imp 12108 89
imp 12103 12109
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
imp 12120 89
all 12121
imp 12122 89
imp 12102 12123
imp 12124 89
imp 12098 12125
imp 12126 89
imp 12093 12127
imp 12038 12128
imp 12013 12129
all 12130
+ 448 17
= 12132 525
imp 9890 2010
imp 9922 2092
imp 12135 89
imp 12136 89
imp 7858 12137
imp 12138 89
imp 12139 89
imp 9898 12140
imp 12141 89
imp 12142 89
all 12143
imp 12144 89
imp 12145 89
all 12146
imp 12147 89
imp 12148 89
all 12149
imp 12150 89
imp 12151 89
all 12152
imp 12153 89
imp 9896 12154
imp 12155 89
imp 12134 12156
imp 12157 89
= 6657 526
imp 12159 89
all 12160
imp 12161 89
imp 12162 191
+ 652 112
= 12164 309
= 410 11483
imp 12166 89
all 12167
imp 12168 89
+ 11488 127
= 17 12170
imp 12171 89
all 12172
imp 12173 89
imp 12174 89
imp 12169 12175
imp 12176 89
imp 12177 89
imp 11480 12178
imp 12179 89
imp 12180 89
imp 326 12181
imp 12182 89
imp 12183 89
all 12184
imp 12185 89
imp 12186 89
all 12187
imp 12188 89
imp 12189 481
imp 12190 89
imp 12191 89
imp 7858 12192
imp 12193 89
imp 12194 89
imp 12165 12195
imp 12196 89
imp 12197 89
all 12198
imp 12199 89
imp 12200 89
all 12201
imp 12202 89
imp 12203 89
all 12204
imp 12205 89
imp 12206 89
all 12207
imp 12208 89
imp 3145 12209
imp 12210 89
imp 12163 12211
imp 12212 89
= 11598 526
imp 12214 89
all 12215
imp 12216 89
imp 12217 216
= 527 275
imp 12219 89
all 12220
imp 12221 89
= 12164 2025
imp 12189 2236
imp 12224 89
imp 12225 89
imp 11643 12226
imp 12227 89
imp 12228 89
imp 12223 12229
imp 12230 89
imp 12231 89
all 12232
imp 12233 89
imp 12234 89
all 12235
imp 12236 89
imp 12237 89
all 12238
imp 12239 89
imp 12240 89
all 12241
imp 12242 89
imp 12222 12243
imp 12244 89
imp 12218 12245
imp 12246 89
imp 12213 12247
imp 12158 12248
imp 12133 12249
all 12250
all 12251
= 2004 274
= 2728 127
imp 12254 89
all 12255
imp 12256 89
imp 12257 2010
= 128 291
imp 12259 89
all 12260
imp 12261 89
= 2016 528
imp 2773 2095
imp 12264 89
imp 12265 89
imp 12263 12266
imp 12267 89
imp 12268 89
all 12269
imp 12270 89
imp 12271 89
all 12272
imp 12273 89
imp 12274 89
all 12275
imp 12276 89
imp 12277 89
all 12278
imp 12279 89
imp 12262 12280
imp 12281 89
imp 12258 12282
imp 12283 89
= 2728 409
imp 12285 89
all 12286
imp 12287 89
imp 12288 191
= 410 291
imp 12290 89
all 12291
imp 12292 89
= 2126 528
imp 2773 2165
imp 12295 89
imp 12296 89
imp 12294 12297
imp 12298 89
imp 12299 89
all 12300
imp 12301 89
imp 12302 89
all 12303
imp 12304 89
imp 12305 89
all 12306
imp 12307 89
imp 12308 89
all 12309
imp 12310 89
imp 12293 12311
imp 12312 89
imp 12289 12313
imp 12314 89
+ 2465 1
= 12316 409
imp 12317 89
all 12318
imp 12319 89
imp 12320 216
= 410 1639
imp 12322 89
all 12323
imp 12324 89
= 2126 754
= 169 297
imp 12327 89
all 12328
imp 12329 89
imp 12330 366
all 12331
all 12332
s 2746
* 12334 5
s 12335
= 371 12336
imp 12337 89
all 12338
imp 12339 89
* 1 12336
+ 12341 263
= 17 12342
imp 12343 89
all 12344
imp 12345 89
imp 12346 89
imp 12340 12347
imp 12348 89
imp 12349 89
imp 12333 12350
imp 12351 89
imp 12352 89
imp 326 12353
imp 12354 89
imp 12355 89
all 12356
imp 12357 89
imp 12358 89
all 12359
imp 12360 89
imp 12361 2239
imp 12362 89
imp 12363 89
imp 12326 12364
imp 12365 89
imp 12366 89
all 12367
imp 12368 89
imp 12369 89
all 12370
imp 12371 89
imp 12372 89
all 12373
imp 12374 89
imp 12375 89
all 12376
imp 12377 89
imp 12325 12378
imp 12379 89
imp 12321 12380
imp 12381 89
imp 12315 12382
imp 12284 12383
imp 12253 12384
all 12385
all 12386
all 12387
spec 2267 127 4034
spec 12388 112 12389
spec 12252 1 12390
spec 12131 17 12391
spec 12011 5 12392
mp 2452 12393 4034
mp 11906 12394 4034
mp 11884 12395 4034
mp 11859 4034 12396
intro 12397
gen 12398
mp 2454 11834 12399
intro 12400
dne 12401
mp 2575 4034 12402
intro 12403
imp 2192 191
imp 2229 2165
imp 12406 89
imp 12407 89
imp 2194 12408
imp 12409 89
imp 12410 89
all 12411
imp 12412 89
imp 12413 89
all 12414
imp 12415 89
imp 12416 89
all 12417
imp 12418 89
imp 12419 89
all 12420
imp 12421 89
imp 1382 12422
imp 12423 89
imp 12405 12424
imp 12425 89
= 1 18
= 13 51
= 1 17
= 273 112
imp 12430 89
all 12431
imp 12432 89
imp 12433 1780
= 113 112
imp 12435 89
all 12436
imp 12437 89
= 2315 447
imp 2364 1837
imp 12440 89
imp 12441 89
imp 1666 12442
imp 12443 89
imp 12444 89
imp 12439 12445
imp 12446 89
imp 12447 89
all 12448
imp 12449 89
imp 12450 89
all 12451
imp 12452 89
imp 12453 89
all 12454
imp 12455 89
imp 12456 89
all 12457
imp 12458 89
imp 12438 12459
imp 12460 89
imp 12434 12461
imp 12462 89
imp 12433 2010
imp 1666 2367
imp 12465 89
imp 12466 89
imp 12439 12467
imp 12468 89
imp 12469 89
all 12470
imp 12471 89
imp 12472 89
all 12473
imp 12474 89
imp 12475 89
all 12476
imp 12477 89
imp 12478 89
all 12479
imp 12480 89
imp 12438 12481
imp 12482 89
imp 12464 12483
imp 12484 89
= 410 127
imp 12486 89
all 12487
imp 12488 89
imp 12489 514
= 128 127
imp 12491 89
all 12492
imp 12493 89
= 2016 525
imp 2340 11283
imp 12496 89
imp 12497 89
imp 12495 12498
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
imp 12509 89
all 12510
imp 12511 89
imp 12494 12512
imp 12513 89
imp 12490 12514
imp 12515 89
imp 12489 191
imp 2340 9718
imp 12518 89
imp 12519 89
imp 12495 12520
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
imp 12494 12534
imp 12535 89
imp 12517 12536
imp 12537 89
imp 12538 512
imp 12516 12539
= 371 263
imp 12541 89
all 12542
imp 12543 89
imp 12544 2010
= 2613 263
imp 12546 89
all 12547
imp 12548 89
= 2618 274
imp 2052 11382
imp 12551 89
imp 12552 89
imp 12550 12553
imp 12554 89
imp 12555 89
all 12556
imp 12557 89
imp 12558 89
all 12559
imp 12560 89
imp 12561 89
all 12562
imp 12563 89
imp 12564 89
all 12565
imp 12566 89
imp 12549 12567
imp 12568 89
imp 12545 12569
imp 12570 89
imp 12544 191
imp 2052 2646
imp 12573 89
imp 12574 89
imp 12550 12575
imp 12576 89
imp 12577 89
all 12578
imp 12579 89
imp 12580 89
all 12581
imp 12582 89
imp 12583 89
all 12584
imp 12585 89
imp 12586 89
all 12587
imp 12588 89
imp 12549 12589
imp 12590 89
imp 12572 12591
imp 12592 89
imp 12593 104
imp 12571 12594
all 12595
imp 10297 2010
imp 10182 2367
imp 12598 89
imp 12599 89
imp 10303 12600
imp 12601 89
imp 12602 89
all 12603
imp 12604 89
imp 12605 89
all 12606
imp 12607 89
imp 12608 89
all 12609
imp 12610 89
imp 12611 89
all 12612
imp 12613 89
imp 10302 12614
imp 12615 89
imp 12597 12616
imp 12617 89
imp 10324 104
imp 12618 12619
all 12620
all 12621
spec 2418 17 4034
spec 12622 17 12623
spec 12596 5 12624
spec 12540 51 12625
= 7 127
imp 12627 89
all 12628
imp 12629 89
imp 12630 514
= 2016 127
imp 1807 11283
imp 12633 89
imp 12634 89
imp 12632 12635
imp 12636 89
imp 12637 89
all 12638
imp 12639 89
imp 12640 89
all 12641
imp 12642 89
imp 12643 89
all 12644
imp 12645 89
imp 12646 89
all 12647
imp 12648 89
imp 1450 12649
imp 12650 89
imp 12631 12651
imp 12652 89
subst 12653 112 17 4034 4034
mp 12485 12626 12654
spec 2445 17 4034
mp 12463 12655 12656
refl 5
law 12658
subst 12429 5 51 12657 12659
= 231 51
imp 2186 191
imp 2120 12662
imp 11106 191
imp 11079 12664
all 12665
spec 2304 112 4034
spec 12666 168 12667
spec 12663 1 12668
= 7 409
imp 12670 89
all 12671
imp 12672 89
subst 11248 112 17 4034 11250
spec 92 168 4034
subst 12673 17 112 12674 12675
mp 2450 12669 12676
mp 2516 12677 4034
subst 6653 1 0 12678 6655
add0 51
law 12680
subst 12661 0 1 12679 12681
subst 12428 51 5 12660 12682
refl 8
law 12684
subst 12427 8 51 12683 12685
imp 12673 1780
= 2126 127
imp 2162 1837
imp 12689 89
imp 12690 89
imp 1807 12691
imp 12692 89
imp 12693 89
imp 12688 12694
imp 12695 89
imp 12696 89
all 12697
imp 12698 89
imp 12699 89
all 12700
imp 12701 89
imp 12702 89
all 12703
imp 12704 89
imp 12705 89
all 12706
imp 12707 89
imp 6534 12708
imp 12709 89
imp 12687 12710
imp 12711 89
= 256 193
refl 168
law 12714
subst 12713 17 112 12674 12715
spec 2445 168 4034
subst 12712 168 256 12716 12717
subst 12426 51 8 12686 12718
mp 2575 4034 12719
intro 12720
mp 11806 12404 12721
intro 12722
dne 12723
mp 2575 4034 12724
intro 12725
= 13 0
imp 9739 191
imp 2009 12728
spec 12666 17 12667
spec 12729 5 12730
mp 2309 12731 4034
mp 2388 12732 4034
subst 12429 5 0 12733 12659
= 2 0
= 113 256
imp 12736 89
all 12737
imp 12738 89
imp 1450 11817
imp 2009 12740
= 10148 5
imp 12742 89
all 12743
imp 12744 89
imp 108 12745
imp 11079 12746
all 12747
spec 125 256 4034
spec 12748 17 12749
spec 12741 168 12750
mp 2309 12751 4034
spec 102 17 4034
mp 12739 12752 12753
mp 2450 12669 12754
mp 2516 12755 4034
subst 6653 1 0 12756 6655
add0 0
law 12758
subst 12735 0 1 12757 12759
subst 12727 0 5 12734 12760
subst 12427 8 0 12761 12685
= 2188 5
imp 12763 89
all 12764
imp 12765 89
imp 12766 953
= 8 370
imp 12768 89
all 12769
imp 12770 89
= 955 275
imp 2229 1030
imp 12773 89
imp 12774 89
imp 12772 12775
imp 12776 89
imp 12777 89
all 12778
imp 12779 89
imp 12780 89
all 12781
imp 12782 89
imp 12783 89
all 12784
imp 12785 89
imp 12786 89
all 12787
imp 12788 89
imp 12771 12789
imp 12790 89
imp 12767 12791
imp 12792 89
imp 12766 12793
spec 1053 256 4034
spec 12794 168 12795
= 2188 6
imp 12797 89
all 12798
imp 12799 89
imp 11817 12800
spec 175 256 4034
spec 12801 17 12802
mp 2309 12803 4034
mp 2521 12796 12804
subst 12426 0 8 12762 12805
mp 2575 4034 12806
intro 12807
mp 11804 12726 12808
intro 12809
dne 12810
intro 12811
intro 12812
gen 12813
gen 12814
gen 12815
gen 12816
mp 2581 11803 12817
intro 12818
spec 1628 1 4034
= 169 17
imp 12821 89
all 12822
imp 12823 89
imp 12824 1780
= 25 17
imp 12826 89
all 12827
imp 12828 89
= 1630 263
imp 1690 1837
imp 12831 89
imp 12832 89
imp 987 12833
imp 12834 89
imp 12835 89
imp 12830 12836
imp 12837 89
imp 12838 89
all 12839
imp 12840 89
imp 12841 89
all 12842
imp 12843 89
imp 12844 89
all 12845
imp 12846 89
imp 12847 89
all 12848
imp 12849 89
imp 12829 12850
imp 12851 89
imp 12825 12852
imp 12853 89
* 52 51
= 12855 1
+ 5 0
= 12857 5
+ 17 0
= 12859 17
= 1832 5
imp 12861 12463
imp 1890 12862
imp 1986 12863
imp 1986 12864
imp 12860 12865
+ 112 0
= 12867 112
imp 4691 89
imp 446 12869
imp 12870 89
imp 12871 89
imp 326 12872
imp 12873 89
imp 12874 89
all 12875
imp 12876 89
imp 12877 89
all 12878
imp 12879 89
= 410 450
imp 12881 89
all 12882
imp 12883 89
+ 455 127
= 17 12885
imp 12886 89
all 12887
imp 12888 89
imp 12889 89
imp 12884 12890
imp 12891 89
imp 12892 89
imp 446 12893
imp 12894 89
imp 12895 89
imp 326 12896
imp 12897 89
imp 12898 89
all 12899
imp 12900 89
imp 12901 89
all 12902
imp 12903 89
imp 12489 1780
imp 2086 1837
imp 12906 89
imp 12907 89
imp 2340 12908
imp 12909 89
imp 12910 89
imp 12495 12911
imp 12912 89
imp 12913 89
all 12914
imp 12915 89
imp 12916 89
all 12917
imp 12918 89
imp 12919 89
all 12920
imp 12921 89
imp 12922 89
all 12923
imp 12924 89
imp 12494 12925
imp 12926 89
imp 12905 12927
imp 12928 89
imp 1833 12929
imp 1890 12930
imp 12904 12931
imp 12880 12932
imp 12868 12933
all 12934
+ 127 0
= 12936 127
imp 12544 1780
imp 2643 1837
imp 12939 89
imp 12940 89
imp 2052 12941
imp 12942 89
imp 12943 89
imp 12550 12944
imp 12945 89
imp 12946 89
all 12947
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
imp 12549 12958
imp 12959 89
imp 12938 12960
imp 12961 89
imp 1833 12962
imp 1890 12963
imp 1021 12964
imp 1807 12965
imp 12937 12966
all 12967
all 12968
= 10148 447
imp 12970 89
all 12971
imp 12972 89
imp 12973 1780
= 1697 447
imp 12975 89
all 12976
imp 12977 89
= 1702 291
imp 1737 1837
imp 12980 89
imp 12981 89
imp 10182 12982
imp 12983 89
imp 12984 89
imp 12979 12985
imp 12986 89
imp 12987 89
all 12988
imp 12989 89
imp 12990 89
all 12991
imp 12992 89
imp 12993 89
all 12994
imp 12995 89
imp 12996 89
all 12997
imp 12998 89
imp 12978 12999
imp 13000 89
imp 12974 13001
imp 13002 89
imp 1833 13003
imp 475 13004
imp 1690 13005
imp 987 13006
imp 12830 13007
all 13008
all 13009
all 13010
= 527 525
imp 13012 89
all 13013
imp 13014 89
imp 13015 1695
= 9892 525
imp 13017 89
all 13018
imp 13019 89
= 9897 541
imp 9922 1743
imp 13022 89
imp 13023 89
imp 578 13024
imp 13025 89
imp 13026 89
imp 13021 13027
imp 13028 89
imp 13029 89
all 13030
imp 13031 89
imp 13032 89
all 13033
imp 13034 89
imp 13035 89
all 13036
imp 13037 89
imp 13038 89
all 13039
imp 13040 89
imp 13020 13041
imp 13042 89
imp 13016 13043
imp 13044 89
imp 477 13045
imp 475 13046
imp 2364 13047
imp 1666 13048
imp 12439 13049
all 13050
all 13051
all 13052
all 13053
imp 7828 1695
imp 7858 1746
imp 13056 89
imp 13057 89
imp 7834 13058
imp 13059 89
imp 13060 89
all 13061
imp 13062 89
imp 13063 89
all 13064
imp 13065 89
imp 13066 89
all 13067
imp 13068 89
imp 13069 89
all 13070
imp 13071 89
imp 7833 13072
imp 13073 89
imp 13055 13074
imp 13075 89
imp 477 13076
imp 475 13077
imp 1690 13078
imp 2340 13079
imp 10419 13080
all 13081
all 13082
all 13083
all 13084
all 13085
spec 1778 5 4034
spec 13086 5 13087
spec 13054 51 13088
spec 13011 0 13089
spec 12969 1 13090
spec 12935 1 13091
spec 12866 51 13092
add0 5
law 13094
mp 12858 13093 13095
mp 1584 13096 4034
mp 1584 13097 4034
mp 1073 13098 4034
* 5 51
* 13100 51
= 13101 1
spec 53 1 4034
= 13101 52
refl 12855
law 13105
subst 13104 52 1 13103 13106
subst 13102 52 1 13103 13107
mp 12856 13099 13108
mp 12854 4034 13109
intro 13110
gen 13111
mp 1627 12820 13112
intro 13113
dne 13114
gen 13115
mp 2446 12819 13116
intro 13117
imp 290 89
imp 963 13119
imp 13120 89
imp 13121 89
imp 326 13122
imp 13123 89
imp 13124 89
all 13125
imp 13126 89
imp 13127 89
all 13128
imp 13129 89
imp 13130 89
all 13131
spec 1628 127 4034
= 127 112
imp 475 89
all 13135
spec 1628 17 4034
= 263 127
= 69 193
imp 13139 89
all 13140
= 59 0
imp 13142 89
spec 198 59 4034
= 0 59
imp 1081 10887
spec 189 0 4034
spec 13146 59 13147
= 231 148
imp 13149 89
all 13150
imp 13151 89
imp 1081 13152
imp 1313 13153
spec 1088 5 4034
spec 13154 1 13155
imp 3669 89
imp 2059 13157
imp 13158 89
imp 13159 89
imp 326 13160
imp 13161 89
imp 13162 89
all 13163
imp 13164 89
imp 13165 89
all 13166
imp 13167 89
imp 13168 1081
spec 2270 447 4034
spec 13169 5 13170
mp 2364 13171 4034
mp 1077 13156 13172
imp 4717 89
imp 994 13174
imp 13175 89
imp 13176 89
imp 326 13177
imp 13178 89
imp 13179 89
all 13180
imp 13181 89
imp 13182 89
all 13183
imp 13184 89
imp 13185 1081
spec 2270 112 4034
spec 13186 1 13187
mp 475 13188 4034
mp 1081 13173 13189
mp 1085 13148 13190
= 1 69
subst 13192 59 0 4034 10226
mp 13145 13191 13193
intro 13194
mp 13143 13144 13195
= 447 263
* 447 193
* 263 193
= 13198 13199
* 525 193
= 13201 13198
= 525 447
imp 13202 13203
* 274 193
= 13205 221
= 274 5
imp 13206 13207
all 13208
spec 229 447 4034
spec 13209 263 13210
spec 13204 1 13211
* 525 1
* 447 1
= 13213 13214
* 525 1184
= 13216 1
* 69 447
* 263 69
* 1184 525
= 13220 1
= 127 1
* 69 263
* 1184 447
= 13224 1
* 17 263
* 5 13226
* 447 1184
= 1 13228
= 13228 1
* 5 17
* 263 13231
* 17 112
* 447 13233
= 13234 1
* 263 17
* 5 13236
* 447 112
* 17 13238
= 13239 70
* 1 447
= 13214 13241
spec 66 263 4034
spec 13242 17 13243
refl 13237
law 13245
subst 13240 13236 13226 13244 13246
* 5 263
* 13248 17
* 17 447
* 13250 1
* 17 13214
= 13251 13252
* 148 1
* 112 59
= 13254 13255
all 13256
spec 86 5 4034
spec 13257 263 13258
spec 13253 17 13259
* 263 5
* 13261 17
* 447 17
* 13263 112
* 1 112
= 13264 13265
spec 13242 5 13243
refl 13262
law 13268
subst 13266 13261 13248 13267 13269
= 1 13264
* 13263 1
* 447 70
= 13272 13273
* 525 5
* 13275 1
* 525 59
= 13276 13277
all 13278
spec 86 263 4034
spec 13279 5 13280
spec 13274 17 13281
subst 13271 13262 13232 13282 13269
subst 13235 13262 13249 13270 13283
subst 13235 13249 13237 13260 13284
subst 13235 13237 13227 13247 13285
= 13228 13214
= 1090 13265
spec 66 17 4034
spec 13288 5 13289
refl 13219
law 13291
subst 13287 69 13231 13290 13292
subst 13230 13232 13227 13286 13293
subst 13229 13219 13227 13294 13292
* 13231 263
* 13233 1
* 17 1090
= 13297 13298
spec 13257 17 13258
spec 13299 263 13300
= 13224 13241
refl 13223
law 13303
subst 13302 69 13231 13290 13304
subst 13225 13296 13227 13301 13305
subst 13225 13227 13219 13295 13306
= 1 13224
= 10148 2027
imp 13309 89
all 13310
imp 13311 89
+ 2032 447
= 17 13313
imp 13314 89
all 13315
imp 13316 89
imp 13317 89
imp 13312 13318
imp 13319 89
imp 13320 89
imp 2024 13321
imp 13322 89
imp 13323 89
imp 326 13324
imp 13325 89
imp 13326 89
all 13327
imp 13328 89
imp 13329 89
all 13330
imp 13331 89
= 11978 274
= 263 0
imp 2732 13334
* 59 291
= 13336 17
imp 13337 89
imp 475 13338
imp 13339 89
imp 13340 89
imp 439 13341
imp 13342 89
imp 13343 89
imp 2773 13344
imp 13345 89
imp 13346 89
imp 2738 13347
imp 13348 89
imp 13349 89
all 13350
imp 13351 89
imp 13352 89
all 13353
imp 13354 89
imp 13355 89
all 13356
imp 13357 89
imp 13358 89
all 13359
imp 13360 89
imp 2737 13361
imp 13362 89
imp 13335 13363
imp 13364 89
= 447 0
imp 9854 13366
* 59 541
= 13368 17
imp 13369 89
imp 475 13370
imp 13371 89
imp 13372 89
imp 7784 13373
imp 13374 89
imp 13375 89
imp 3115 13376
imp 13377 89
imp 13378 89
imp 9860 13379
imp 13380 89
imp 13381 89
all 13382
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
imp 9859 13393
imp 13394 89
imp 13367 13395
imp 13396 89
+ 274 263
= 13398 291
= 527 1712
imp 13400 89
all 13401
imp 13402 89
+ 1717 525
= 17 13404
imp 13405 89
all 13406
imp 13407 89
imp 13408 89
imp 13403 13409
imp 13410 89
imp 13411 89
imp 1710 13412
imp 13413 89
imp 13414 89
imp 326 13415
imp 13416 89
imp 13417 89
all 13418
imp 13419 89
imp 13420 89
all 13421
imp 13422 89
* 1090 447
= 13424 127
imp 13130 13425
imp 13332 13426
imp 13423 13427
imp 13399 13428
imp 13397 13429
= 525 0
imp 10021 13431
* 59 309
= 13433 17
imp 13434 89
imp 475 13435
imp 13436 89
imp 13437 89
imp 862 13438
imp 13439 89
imp 13440 89
imp 7760 13441
imp 13442 89
imp 13443 89
imp 10027 13444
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
imp 13455 89
all 13456
imp 13457 89
imp 10026 13458
imp 13459 89
imp 13432 13460
imp 13461 89
+ 291 447
= 13463 541
= 6657 553
imp 13465 89
all 13466
imp 13467 89
+ 558 274
= 17 13469
imp 13470 89
all 13471
imp 13472 89
imp 13473 89
imp 13468 13474
imp 13475 89
imp 13476 89
imp 549 13477
imp 13478 89
imp 13479 89
imp 326 13480
imp 13481 89
imp 13482 89
all 13483
imp 13484 89
imp 13485 89
all 13486
imp 13487 89
imp 3868 89
imp 1638 13489
imp 13490 89
imp 13491 89
imp 326 13492
imp 13493 89
imp 13494 89
all 13495
imp 13496 89
imp 13497 89
all 13498
imp 13499 89
= 11910 263
imp 13500 13501
imp 1737 13502
imp 13488 13503
imp 13464 13504
imp 13462 13505
all 13506
= 755 309
imp 13508 89
all 13509
imp 13510 89
= 274 0
imp 13511 13512
= 7413 528
imp 13514 89
all 13515
imp 13516 89
= 7418 539
* 59 528
= 13519 17
imp 13520 89
imp 475 13521
imp 13522 89
imp 13523 89
imp 7453 13524
imp 13525 89
imp 13526 89
imp 789 13527
imp 13528 89
imp 13529 89
imp 13518 13530
imp 13531 89
imp 13532 89
all 13533
imp 13534 89
imp 13535 89
all 13536
imp 13537 89
imp 13538 89
all 13539
imp 13540 89
imp 13541 89
all 13542
imp 13543 89
imp 13517 13544
imp 13545 89
imp 13513 13546
imp 13547 89
+ 541 525
= 13549 309
imp 13168 1739
imp 9922 13551
imp 7858 13552
imp 13550 13553
imp 13548 13554
all 13555
all 13556
= 7347 528
imp 13558 89
all 13559
imp 13560 89
= 291 0
imp 13561 13562
= 534 550
imp 13564 89
all 13565
imp 13566 89
= 540 401
* 59 550
= 13569 17
imp 13570 89
imp 475 13571
imp 13572 89
imp 13573 89
imp 614 13574
imp 13575 89
imp 13576 89
imp 7381 13577
imp 13578 89
imp 13579 89
imp 13568 13580
imp 13581 89
imp 13582 89
all 13583
imp 13584 89
imp 13585 89
all 13586
imp 13587 89
imp 13588 89
all 13589
imp 13590 89
imp 13591 89
all 13592
imp 13593 89
imp 13567 13594
imp 13595 89
imp 13563 13596
imp 13597 89
imp 475 13337
imp 439 13599
imp 2773 13600
imp 2738 13601
imp 13598 13602
all 13603
all 13604
all 13605
= 3258 550
imp 13607 89
all 13608
imp 13609 89
imp 13610 1695
= 2952 411
imp 13612 89
all 13613
imp 13614 89
= 2957 296
imp 2994 1743
imp 13617 89
imp 13618 89
imp 3304 13619
imp 13620 89
imp 13621 89
imp 13616 13622
imp 13623 89
imp 13624 89
all 13625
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
imp 13615 13636
imp 13637 89
imp 13611 13638
imp 13639 89
imp 7784 1992
imp 3115 13641
imp 9860 13642
imp 13640 13643
all 13644
all 13645
all 13646
all 13647
= 2874 447
imp 13649 89
all 13650
imp 13651 89
imp 13652 1695
= 1697 539
imp 13654 89
all 13655
imp 13656 89
= 1702 586
imp 2920 1746
imp 13659 89
imp 13660 89
imp 13658 13661
imp 13662 89
imp 13663 89
all 13664
imp 13665 89
imp 13666 89
all 13667
imp 13668 89
imp 13669 89
all 13670
imp 13671 89
imp 13672 89
all 13673
imp 13674 89
imp 13657 13675
imp 13676 89
imp 13653 13677
imp 13678 89
= 1630 411
imp 7760 1993
imp 13680 13681
imp 13679 13682
all 13683
all 13684
all 13685
all 13686
all 13687
spec 2002 274 4034
spec 13688 525 13689
spec 13648 263 13690
spec 13606 127 13691
spec 13557 112 13692
spec 13507 17 13693
spec 13430 5 13694
mp 13365 13695 4034
mp 13333 13696 4034
mp 13332 13697 4034
mp 2340 13698 4034
mp 1021 13699 4034
subst 13308 13223 112 13700 13304
subst 13222 13223 13219 13307 13701
imp 2732 13366
imp 439 13373
imp 13704 89
imp 13705 89
imp 2773 13706
imp 13707 89
imp 13708 89
imp 2738 13709
imp 13710 89
imp 13711 89
all 13712
imp 13713 89
imp 13714 89
all 13715
imp 13716 89
imp 13717 89
all 13718
imp 13719 89
imp 13720 89
all 13721
imp 13722 89
imp 2737 13723
imp 13724 89
imp 13703 13725
imp 13726 89
imp 9854 13431
imp 7784 13438
imp 13729 89
imp 13730 89
imp 3115 13731
imp 13732 89
imp 13733 89
imp 9860 13734
imp 13735 89
imp 13736 89
all 13737
imp 13738 89
imp 13739 89
all 13740
imp 13741 89
imp 13742 89
all 13743
imp 13744 89
imp 13745 89
all 13746
imp 13747 89
imp 9859 13748
imp 13749 89
imp 13728 13750
imp 13751 89
* 1090 525
= 13753 127
imp 13130 13754
imp 13332 13755
imp 13423 13756
imp 13399 13757
imp 13752 13758
imp 10021 13512
imp 862 13524
imp 13761 89
imp 13762 89
imp 7760 13763
imp 13764 89
imp 13765 89
imp 10027 13766
imp 13767 89
imp 13768 89
all 13769
imp 13770 89
imp 13771 89
all 13772
imp 13773 89
imp 13774 89
all 13775
imp 13776 89
imp 13777 89
all 13778
imp 13779 89
imp 10026 13780
imp 13781 89
imp 13760 13782
imp 13783 89
= 1738 263
imp 13500 13785
imp 1737 13786
imp 13488 13787
imp 13464 13788
imp 13784 13789
all 13790
imp 13511 13562
imp 7453 13574
imp 13793 89
imp 13794 89
imp 789 13795
imp 13796 89
imp 13797 89
imp 13518 13798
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
imp 13517 13812
imp 13813 89
imp 13792 13814
imp 13815 89
imp 13168 13337
imp 9922 13817
imp 7858 13818
imp 13550 13819
imp 13816 13820
all 13821
all 13822
= 541 0
imp 13561 13824
* 59 411
= 13826 17
imp 13827 89
imp 475 13828
imp 13829 89
imp 13830 89
imp 614 13831
imp 13832 89
imp 13833 89
imp 7381 13834
imp 13835 89
imp 13836 89
imp 13568 13837
imp 13838 89
imp 13839 89
all 13840
imp 13841 89
imp 13842 89
all 13843
imp 13844 89
imp 13845 89
all 13846
imp 13847 89
imp 13848 89
all 13849
imp 13850 89
imp 13567 13851
imp 13852 89
imp 13825 13853
imp 13854 89
imp 475 13369
imp 439 13856
imp 2773 13857
imp 2738 13858
imp 13855 13859
all 13860
all 13861
all 13862
spec 13648 447 13690
spec 13863 127 13864
spec 13823 112 13865
spec 13791 17 13866
spec 13759 5 13867
mp 13727 13868 4034
mp 13333 13869 4034
mp 13332 13870 4034
mp 2340 13871 4034
mp 1021 13872 4034
subst 13221 112 13219 13702 13873
* 5 13250
= 1 13220
* 13231 447
spec 13299 447 13300
* 1 525
= 13220 13879
refl 13218
law 13881
subst 13880 69 13231 13290 13882
subst 13221 13877 13875 13878 13883
subst 13876 13218 13875 13884 13882
* 447 13231
* 525 13233
= 13887 1
* 5 13263
* 525 112
* 17 13890
= 13891 70
= 13213 13879
spec 66 447 4034
spec 13893 17 13894
refl 13889
law 13896
subst 13892 13263 13250 13895 13897
* 5 447
* 13899 17
* 17 525
* 13901 1
* 17 13213
= 13902 13903
spec 13257 447 13258
spec 13904 17 13905
* 447 5
* 13907 17
* 525 17
* 13909 112
= 13910 13265
spec 13893 5 13894
refl 13908
law 13913
subst 13911 13907 13899 13912 13914
= 1 13910
* 13909 1
* 525 70
= 13917 13918
* 274 5
* 13920 1
* 274 59
= 13921 13922
all 13923
spec 86 447 4034
spec 13924 5 13925
spec 13919 17 13926
subst 13916 13908 13886 13927 13914
subst 13888 13908 13900 13915 13928
subst 13888 13900 13889 13906 13929
subst 13888 13889 13875 13898 13930
= 13216 13213
* 447 69
refl 13933
law 13934
subst 13932 69 13231 13290 13935
subst 13217 13886 13875 13931 13936
subst 13217 13875 13218 13885 13937
subst 13217 13218 13219 13874 13938
subst 13215 69 193 4034 13939
mp 13200 13212 13940
mp 13197 4034 13941
intro 13942
gen 13943
mp 13141 13196 13944
intro 13945
dne 13946
mp 13138 4034 13947
intro 13948
gen 13949
mp 13136 13137 13950
intro 13951
dne 13952
mp 13134 4034 13953
intro 13954
gen 13955
mp 13132 13133 13956
intro 13957
dne 13958
mp 11805 4034 13959
intro 13960
gen 13961
mp 13132 13133 13962
intro 13963
dne 13964
mp 37 4034 13965
intro 13966
gen 13967
mp 2313 11826 13968
intro 13969
dne 13970
mp 104 4034 13971
intro 13972
spec 12729 1 12730
mp 2309 13974 4034
mp 2413 13975 4034
subst 6653 1 0 13976 6655
subst 512 0 1 13977 12733
mp 104 4034 13978
intro 13979
mp 11804 13973 13980
intro 13981
dne 13982
intro 13983
intro 13984
gen 13985
gen 13986
gen 13987
gen 13988
mp 2419 13118 13989
intro 13990
mp 2276 4034 4034
intro 13992
intro 13993
mp 2299 4034 13994
intro 13995
dne 13996
mp 2275 13997 4034
intro 13998
intro 13999
gen 14000
gen 14001
gen 14002
mp 2305 13991 14003
intro 14004
imp 1917 1081
all 14006
imp 2270 14007
all 14008
imp 1890 1081
all 14010
ind 2270
spec 1892 1 4034
mp 1890 14013 4034
subst 6653 1 51 14014 6655
spec 235 0 4034
subst 1081 51 1 14015 14016
intro 14017
gen 14018
mp 14011 14012 14019
= 169 526
imp 14021 89
all 14022
imp 14023 89
imp 14024 366
all 14025
all 14026
imp 4222 89
imp 14027 14028
imp 14029 89
imp 14030 89
imp 326 14031
imp 14032 89
imp 14033 89
all 14034
imp 14035 89
imp 14036 89
all 14037
imp 14038 89
= 5 1139
imp 14040 89
imp 475 14041
imp 14042 89
imp 14043 89
all 14044
imp 14045 89
imp 14039 14046
spec 1961 5 4034
spec 14047 1 14048
mp 1917 14049 4034
subst 12429 5 1952 4034 12659
= 231 256
imp 14052 89
all 14053
imp 14054 89
= 231 409
imp 14056 89
all 14057
imp 14058 89
= 231 1383
imp 14060 89
all 14061
imp 14062 89
imp 1081 14063
imp 14059 14064
spec 1088 168 4034
spec 14065 1 14066
spec 235 17 4034
mp 14055 14067 14068
imp 475 1081
spec 14070 1 4034
mp 1951 14071 4034
mp 1081 14069 14072
subst 1081 1952 5 14051 14073
intro 14074
mp 1953 4034 4034
intro 14076
intro 14077
mp 1955 4034 14078
intro 14079
dne 14080
mp 1953 14075 14081
intro 14082
mp 1951 4034 4034
intro 14084
intro 14085
mp 1955 4034 14086
intro 14087
dne 14088
mp 1951 14083 14089
intro 14090
mp 1956 14091 4034
mp 1077 4034 14092
intro 14093
gen 14094
mp 1958 14050 14095
intro 14096
dne 14097
intro 14098
gen 14099
intro 14100
gen 14101
mp 14009 14020 14102
mp 2271 14005 14103
intro 14104
imp 11970 11211
imp 11438 11223
imp 14107 89
imp 14108 89
imp 11156 14109
imp 14110 89
imp 14111 89
imp 11977 14112
imp 14113 89
imp 14114 89
all 14115
imp 14116 89
imp 14117 89
all 14118
imp 14119 89
imp 14120 89
all 14121
imp 14122 89
imp 14123 89
all 14124
imp 14125 89
imp 11976 14126
imp 14127 89
imp 14106 14128
imp 14129 89
= 5881 0
imp 12097 14131
* 59 5908
= 14133 17
imp 14134 89
imp 475 14135
imp 14136 89
imp 14137 89
imp 12069 14138
imp 14139 89
imp 14140 89
imp 11508 14141
imp 14142 89
imp 14143 89
imp 12103 14144
imp 14145 89
imp 14146 89
all 14147
imp 14148 89
imp 14149 89
all 14150
imp 14151 89
imp 14152 89
all 14153
imp 14154 89
imp 14155 89
all 14156
imp 14157 89
imp 12102 14158
imp 14159 89
imp 14132 14160
imp 14161 89
imp 12217 10861
* 59 5941
= 14164 17
imp 14165 89
imp 475 14166
imp 14167 89
imp 14168 89
imp 12189 14169
imp 14170 89
imp 14171 89
imp 11643 14172
imp 14173 89
imp 14174 89
imp 12223 14175
imp 14176 89
imp 14177 89
all 14178
imp 14179 89
imp 14180 89
all 14181
imp 14182 89
imp 14183 89
all 14184
imp 14185 89
imp 14186 89
all 14187
imp 14188 89
imp 12222 14189
imp 14190 89
imp 14163 14191
imp 14192 89
* 370 1
* 449 14194
* 14195 955
* 526 17
= 14196 14197
* 275 112
s 14199
+ 14200 1
= 14201 5850
imp 14202 89
all 14203
imp 14204 89
+ 5855 14199
= 17 14206
imp 14207 89
all 14208
imp 14209 89
imp 14210 89
imp 14205 14211
imp 14212 89
imp 14213 89
imp 11711 14214
imp 14215 89
imp 14216 89
imp 326 14217
imp 14218 89
imp 14219 89
all 14220
imp 14221 89
imp 14222 89
all 14223
imp 14224 89
* 1639 127
s 14226
+ 14227 1
= 14228 2467
imp 14229 89
all 14230
imp 14231 89
+ 2472 14226
= 17 14233
imp 14234 89
all 14235
imp 14236 89
imp 14237 89
imp 14232 14238
imp 14239 89
imp 14240 89
imp 2464 14241
imp 14242 89
imp 14243 89
imp 326 14244
imp 14245 89
imp 14246 89
all 14247
imp 14248 89
imp 14249 89
all 14250
imp 14251 89
* 652 263
s 14253
+ 14254 1
= 14255 2137
imp 14256 89
all 14257
imp 14258 89
+ 2142 14253
= 17 14260
imp 14261 89
all 14262
imp 14263 89
imp 14264 89
imp 14259 14265
imp 14266 89
imp 14267 89
imp 2134 14268
imp 14269 89
imp 14270 89
imp 326 14271
imp 14272 89
imp 14273 89
all 14274
imp 14275 89
imp 14276 89
all 14277
imp 14278 89
+ 448 370
= 14280 526
+ 526 448
= 14282 275
* 2025 447
s 14284
+ 14285 1
= 14286 2204
imp 14287 89
all 14288
imp 14289 89
+ 2209 14284
= 17 14291
imp 14292 89
all 14293
imp 14294 89
imp 14295 89
imp 14290 14296
imp 14297 89
imp 14298 89
imp 2201 14299
imp 14300 89
imp 14301 89
imp 326 14302
imp 14303 89
imp 14304 89
all 14305
imp 14306 89
imp 14307 89
all 14308
imp 14309 89
= 273 2467
imp 14311 89
all 14312
imp 14313 89
+ 2472 112
= 17 14315
imp 14316 89
all 14317
imp 14318 89
imp 14319 89
imp 14314 14320
imp 14321 89
imp 14322 89
imp 2464 14323
imp 14324 89
imp 14325 89
imp 326 14326
imp 14327 89
imp 14328 89
all 14329
imp 14330 89
imp 14331 89
all 14332
imp 14333 89
* 14197 1
* 14335 2230
= 14336 14199
= 12316 275
imp 14338 89
all 14339
imp 14340 89
= 2230 0
imp 14341 14342
= 6657 1639
imp 14344 89
all 14345
imp 14346 89
+ 2025 112
= 14348 754
= 410 11618
imp 14350 89
all 14351
imp 14352 89
+ 11623 127
= 17 14354
imp 14355 89
all 14356
imp 14357 89
imp 14358 89
imp 14353 14359
imp 14360 89
imp 14361 89
imp 11615 14362
imp 14363 89
imp 14364 89
imp 326 14365
imp 14366 89
imp 14367 89
all 14368
imp 14369 89
imp 14370 89
all 14371
imp 14372 89
+ 291 274
* 59 14374
= 14375 17
imp 14376 89
imp 475 14377
imp 14378 89
imp 14379 89
imp 14373 14380
imp 14381 89
imp 14382 89
imp 12361 14383
imp 14384 89
imp 14385 89
imp 14349 14386
imp 14387 89
imp 14388 89
all 14389
imp 14390 89
imp 14391 89
all 14392
imp 14393 89
imp 14394 89
all 14395
imp 14396 89
imp 14397 89
all 14398
imp 14399 89
imp 14347 14400
imp 14401 89
imp 14343 14402
imp 14403 89
imp 14337 14404
imp 14334 14405
imp 14279 14406
imp 14310 14407
imp 14283 14408
+ 275 526
= 14410 1639
* 754 525
s 14412
+ 14413 1
= 14414 11131
imp 14415 89
all 14416
imp 14417 89
+ 11136 14412
= 17 14419
imp 14420 89
all 14421
imp 14422 89
imp 14423 89
imp 14418 14424
imp 14425 89
imp 14426 89
imp 11128 14427
imp 14428 89
imp 14429 89
imp 326 14430
imp 14431 89
imp 14432 89
all 14433
imp 14434 89
imp 14435 89
all 14436
imp 14437 89
= 273 2137
imp 14439 89
all 14440
imp 14441 89
+ 2142 112
= 17 14443
imp 14444 89
all 14445
imp 14446 89
imp 14447 89
imp 14442 14448
imp 14449 89
imp 14450 89
imp 2134 14451
imp 14452 89
imp 14453 89
imp 326 14454
imp 14455 89
imp 14456 89
all 14457
imp 14458 89
imp 14459 89
all 14460
imp 14461 89
= 11218 14226
+ 2135 1
= 14464 1639
imp 14465 89
all 14466
imp 14467 89
= 5793 0
imp 14468 14469
= 2728 652
imp 14471 89
all 14472
imp 14473 89
+ 754 112
= 14475 551
= 169 587
imp 14477 89
all 14478
imp 14479 89
imp 14480 366
all 14481
all 14482
s 835
* 14484 5
s 14485
= 371 14486
imp 14487 89
all 14488
imp 14489 89
* 1 14486
+ 14491 263
= 17 14492
imp 14493 89
all 14494
imp 14495 89
imp 14496 89
imp 14490 14497
imp 14498 89
imp 14499 89
imp 14483 14500
imp 14501 89
imp 14502 89
imp 326 14503
imp 14504 89
imp 14505 89
all 14506
imp 14507 89
imp 14508 89
all 14509
imp 14510 89
= 410 12336
imp 14512 89
all 14513
imp 14514 89
+ 12341 127
= 17 14516
imp 14517 89
all 14518
imp 14519 89
imp 14520 89
imp 14515 14521
imp 14522 89
imp 14523 89
imp 12333 14524
imp 14525 89
imp 14526 89
imp 326 14527
imp 14528 89
imp 14529 89
all 14530
imp 14531 89
imp 14532 89
all 14533
imp 14534 89
+ 541 291
* 59 14536
= 14537 17
imp 14538 89
imp 475 14539
imp 14540 89
imp 14541 89
imp 14535 14542
imp 14543 89
imp 14544 89
imp 14511 14545
imp 14546 89
imp 14547 89
imp 14476 14548
imp 14549 89
imp 14550 89
all 14551
imp 14552 89
imp 14553 89
all 14554
imp 14555 89
imp 14556 89
all 14557
imp 14558 89
imp 14559 89
all 14560
imp 14561 89
imp 14474 14562
imp 14563 89
imp 14470 14564
imp 14565 89
imp 14463 14566
imp 14462 14567
imp 11438 14568
imp 14438 14569
imp 14411 14570
all 14571
+ 1639 275
= 14573 652
= 273 2204
imp 14575 89
all 14576
imp 14577 89
+ 2209 112
= 17 14579
imp 14580 89
all 14581
imp 14582 89
imp 14583 89
imp 14578 14584
imp 14585 89
imp 14586 89
imp 2201 14587
imp 14588 89
imp 14589 89
imp 326 14590
imp 14591 89
imp 14592 89
all 14593
imp 14594 89
imp 14595 89
all 14596
imp 14597 89
+ 2202 1
= 14599 652
imp 14600 89
all 14601
imp 14602 89
= 5908 0
imp 14603 14604
= 3081 2025
imp 14606 89
all 14607
imp 14608 89
+ 551 112
= 14610 412
= 169 2967
imp 14612 89
all 14613
imp 14614 89
imp 14615 366
all 14616
all 14617
s 297
* 14619 5
s 14620
= 371 14621
imp 14622 89
all 14623
imp 14624 89
* 1 14621
+ 14626 263
= 17 14627
imp 14628 89
all 14629
imp 14630 89
imp 14631 89
imp 14625 14632
imp 14633 89
imp 14634 89
imp 14618 14635
imp 14636 89
imp 14637 89
imp 326 14638
imp 14639 89
imp 14640 89
all 14641
imp 14642 89
imp 14643 89
all 14644
imp 14645 89
= 410 14486
imp 14647 89
all 14648
imp 14649 89
+ 14491 127
= 17 14651
imp 14652 89
all 14653
imp 14654 89
imp 14655 89
imp 14650 14656
imp 14657 89
imp 14658 89
imp 14483 14659
imp 14660 89
imp 14661 89
imp 326 14662
imp 14663 89
imp 14664 89
all 14665
imp 14666 89
imp 14667 89
all 14668
imp 14669 89
+ 309 541
* 59 14671
= 14672 17
imp 14673 89
imp 475 14674
imp 14675 89
imp 14676 89
imp 14670 14677
imp 14678 89
imp 14679 89
imp 14646 14680
imp 14681 89
imp 14682 89
imp 14611 14683
imp 14684 89
imp 14685 89
all 14686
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
imp 14609 14697
imp 14698 89
imp 14605 14699
imp 14700 89
imp 14134 14701
imp 14598 14702
imp 12069 14703
imp 11508 14704
imp 14574 14705
all 14706
all 14707
+ 11129 1
= 14709 2025
imp 14710 89
all 14711
imp 14712 89
= 5941 0
imp 14713 14714
= 7724 754
imp 14716 89
all 14717
imp 14718 89
+ 412 112
= 14720 2746
= 169 3277
imp 14722 89
all 14723
imp 14724 89
imp 14725 366
all 14726
all 14727
s 587
* 14729 5
s 14730
= 371 14731
imp 14732 89
all 14733
imp 14734 89
* 1 14731
+ 14736 263
= 17 14737
imp 14738 89
all 14739
imp 14740 89
imp 14741 89
imp 14735 14742
imp 14743 89
imp 14744 89
imp 14728 14745
imp 14746 89
imp 14747 89
imp 326 14748
imp 14749 89
imp 14750 89
all 14751
imp 14752 89
imp 14753 89
all 14754
imp 14755 89
= 410 14621
imp 14757 89
all 14758
imp 14759 89
+ 14626 127
= 17 14761
imp 14762 89
all 14763
imp 14764 89
imp 14765 89
imp 14760 14766
imp 14767 89
imp 14768 89
imp 14618 14769
imp 14770 89
imp 14771 89
imp 326 14772
imp 14773 89
imp 14774 89
all 14775
imp 14776 89
imp 14777 89
all 14778
imp 14779 89
+ 528 309
* 59 14781
= 14782 17
imp 14783 89
imp 475 14784
imp 14785 89
imp 14786 89
imp 14780 14787
imp 14788 89
imp 14789 89
imp 14756 14790
imp 14791 89
imp 14792 89
imp 14721 14793
imp 14794 89
imp 14795 89
all 14796
imp 14797 89
imp 14798 89
all 14799
imp 14800 89
imp 14801 89
all 14802
imp 14803 89
imp 14804 89
all 14805
imp 14806 89
imp 14719 14807
imp 14808 89
imp 14715 14809
imp 14810 89
imp 14165 14811
imp 475 14812
imp 12189 14813
imp 11643 14814
imp 12223 14815
all 14816
all 14817
all 14818
+ 11481 1
= 14820 754
imp 14821 89
all 14822
imp 14823 89
imp 14824 1695
= 755 551
imp 14826 89
all 14827
imp 14828 89
+ 2746 112
= 14830 835
= 169 2893
imp 14832 89
all 14833
imp 14834 89
imp 14835 366
all 14836
all 14837
s 2967
* 14839 5
s 14840
= 371 14841
imp 14842 89
all 14843
imp 14844 89
* 1 14841
+ 14846 263
= 17 14847
imp 14848 89
all 14849
imp 14850 89
imp 14851 89
imp 14845 14852
imp 14853 89
imp 14854 89
imp 14838 14855
imp 14856 89
imp 14857 89
imp 326 14858
imp 14859 89
imp 14860 89
all 14861
imp 14862 89
imp 14863 89
all 14864
imp 14865 89
= 410 14731
imp 14867 89
all 14868
imp 14869 89
+ 14736 127
= 17 14871
imp 14872 89
all 14873
imp 14874 89
imp 14875 89
imp 14870 14876
imp 14877 89
imp 14878 89
imp 14728 14879
imp 14880 89
imp 14881 89
imp 326 14882
imp 14883 89
imp 14884 89
all 14885
imp 14886 89
imp 14887 89
all 14888
imp 14889 89
imp 14890 1743
imp 14891 89
imp 14892 89
imp 14866 14893
imp 14894 89
imp 14895 89
imp 14831 14896
imp 14897 89
imp 14898 89
all 14899
imp 14900 89
imp 14901 89
all 14902
imp 14903 89
imp 14904 89
all 14905
imp 14906 89
imp 14907 89
all 14908
imp 14909 89
imp 14829 14910
imp 14911 89
imp 14825 14912
imp 14913 89
imp 477 14914
imp 475 14915
imp 14373 14916
imp 12361 14917
imp 14349 14918
all 14919
all 14920
all 14921
all 14922
= 1630 551
+ 11616 1
= 14925 447
imp 14926 89
all 14927
imp 14928 89
imp 14929 1695
= 1697 412
imp 14931 89
all 14932
imp 14933 89
= 1702 297
= 169 4257
imp 14936 89
all 14937
imp 14938 89
imp 14939 366
all 14940
all 14941
s 3277
* 14943 5
s 14944
= 371 14945
imp 14946 89
all 14947
imp 14948 89
* 1 14945
+ 14950 263
= 17 14951
imp 14952 89
all 14953
imp 14954 89
imp 14955 89
imp 14949 14956
imp 14957 89
imp 14958 89
imp 14942 14959
imp 14960 89
imp 14961 89
imp 326 14962
imp 14963 89
imp 14964 89
all 14965
imp 14966 89
imp 14967 89
all 14968
imp 14969 89
imp 14970 1746
imp 14971 89
imp 14972 89
imp 14935 14973
imp 14974 89
imp 14975 89
all 14976
imp 14977 89
imp 14978 89
all 14979
imp 14980 89
imp 14981 89
all 14982
imp 14983 89
imp 14984 89
all 14985
imp 14986 89
imp 14934 14987
imp 14988 89
imp 14930 14989
imp 14990 89
imp 477 14991
imp 475 14992
imp 1690 14993
imp 14511 14994
imp 14924 14995
all 14996
all 14997
all 14998
all 14999
all 15000
spec 1778 526 4034
spec 15001 448 15002
spec 14923 955 15003
spec 14819 370 15004
spec 14708 14197 15005
spec 14572 449 15006
spec 14409 14194 15007
= 14282 1
+ 448 263
s 15010
+ 526 447
s 15012
= 15013 193
refl 15011
law 15015
subst 15014 15010 525 4034 15016
+ 263 447
+ 51 15018
+ 51 15019
= 1 15013
= 15013 1
+ 15019 51
+ 447 525
+ 51 15024
+ 15025 51
= 15026 1
+ 15018 51
+ 51 15028
+ 15024 51
+ 51 15030
= 15031 231
= 15030 1
+ 51 447
+ 263 15034
+ 447 231
+ 51 1697
= 15036 15037
+ 525 8
+ 5 9892
= 15039 15040
all 15041
spec 34 263 4034
spec 15042 51 15043
spec 15038 447 15044
+ 447 51
+ 263 15046
+ 525 51
+ 447 15048
= 15049 1697
+ 1 525
= 9892 15051
spec 15 447 4034
spec 15052 51 15053
refl 15047
law 15055
subst 15050 15046 15034 15054 15056
+ 15024 1
+ 447 9892
= 15058 15059
+ 525 5
+ 15061 1
= 15062 15039
all 15063
spec 23 263 4034
spec 15064 447 15065
spec 15060 51 15066
subst 15033 15047 15035 15057 15067
subst 15033 15035 15019 15045 15068
refl 15029
law 15070
subst 15032 15028 15019 15069 15071
+ 15025 1
+ 51 15058
= 15073 15074
+ 51 5
+ 15076 1
+ 51 8
= 15077 15078
all 15079
spec 23 51 4034
spec 15080 15018 15081
spec 15075 51 15082
subst 15027 15029 15020 15072 15083
s 15019
= 1 15026
+ 15019 0
s 15087
+ 15025 0
s 15089
= 15090 193
add0 15019
law 15092
refl 15088
law 15094
subst 15091 15087 15019 15093 15095
addS 15019 0
law 15097
subst 15027 15088 15085 15096 15098
refl 15023
law 15100
subst 15086 15023 15085 15099 15101
= 15012 1
+ 15034 263
+ 51 525
+ 15105 447
= 15106 1
+ 51 5793
+ 51 5908
= 15109 231
spec 15052 263 15053
refl 15108
law 15112
subst 15110 5793 15018 15111 15113
+ 15105 1
+ 51 9892
= 15115 15116
spec 15080 447 15081
spec 15117 263 15118
subst 15107 15108 15019 15114 15119
+ 1 447
= 15012 15121
= 526 1
= 1 15048
= 15048 1
+ 447 0
s 15126
+ 525 0
s 15128
= 15129 193
add0 447
law 15131
refl 15127
law 15133
subst 15130 15126 447 15132 15134
addS 447 0
law 15136
subst 15125 15127 448 15135 15137
refl 15046
law 15139
subst 15124 15046 448 15138 15140
subst 15123 15046 15034 15054 15141
refl 15010
law 15143
subst 15122 448 15034 15142 15144
subst 15103 15104 15019 15120 15145
subst 15014 15010 15019 15146 15016
subst 15022 15085 15023 15102 15147
subst 15022 15023 15020 15084 15148
subst 15021 15011 15020 15149 15016
+ 51 263
+ 15034 15151
+ 15105 15034
= 15153 1
+ 447 15151
+ 51 15155
+ 525 15034
+ 51 15157
= 15158 231
= 15157 1
+ 525 231
= 15161 15116
+ 274 8
+ 5 304
= 15163 15164
all 15165
spec 34 447 4034
spec 15166 51 15167
spec 15162 263 15168
subst 15160 15108 15019 15114 15169
refl 15156
law 15171
subst 15159 15155 15019 15170 15172
spec 15117 15151 15118
subst 15154 15156 15020 15173 15174
+ 15034 370
+ 15105 448
= 15177 15115
= 448 1
+ 263 51
= 1697 15121
spec 15 263 4034
spec 15181 51 15182
= 1 15046
= 15046 1
+ 263 0
s 15186
= 15127 193
add0 263
law 15189
refl 15187
law 15191
subst 15188 15186 263 15190 15192
addS 263 0
law 15194
subst 15185 15187 370 15193 15195
refl 15180
law 15197
subst 15184 15180 370 15196 15198
subst 15179 15180 15151 15183 15199
refl 15176
law 15201
subst 15178 370 15151 15200 15202
+ 1 448
= 14282 15204
refl 14280
law 15206
subst 15205 448 15034 15142 15207
subst 15009 15176 15152 15203 15208
subst 15009 15152 15020 15175 15209
subst 15009 15020 15011 15150 15210
subst 15009 15011 526 15017 15211
mp 14281 15008 15212
imp 3409 89
imp 2024 15214
imp 15215 89
imp 15216 89
imp 326 15217
imp 15218 89
imp 15219 89
all 15220
imp 15221 89
imp 15222 89
all 15223
imp 15224 89
* 2025 112
s 15226
+ 15227 1
= 15228 2204
imp 15229 89
all 15230
imp 15231 89
+ 2209 15226
= 17 15233
imp 15234 89
all 15235
imp 15236 89
imp 15237 89
imp 15232 15238
imp 15239 89
imp 15240 89
imp 2201 15241
imp 15242 89
imp 15243 89
imp 326 15244
imp 15245 89
imp 15246 89
all 15247
imp 15248 89
imp 15249 89
all 15250
imp 15251 89
imp 15225 15252
spec 1624 525 4034
spec 15253 17 15254
mp 2340 15255 4034
mp 14279 15213 15256
* 652 112
s 15258
+ 15259 1
= 15260 2137
imp 15261 89
all 15262
imp 15263 89
+ 2142 15258
= 17 15265
imp 15266 89
all 15267
imp 15268 89
imp 15269 89
imp 15264 15270
imp 15271 89
imp 15272 89
imp 2134 15273
imp 15274 89
imp 15275 89
imp 326 15276
imp 15277 89
imp 15278 89
all 15279
imp 15280 89
imp 15281 89
all 15282
imp 15283 89
imp 13168 15284
spec 1624 447 4034
spec 15285 5 15286
mp 2364 15287 4034
mp 14252 15257 15288
+ 6659 1
= 15290 2467
imp 15291 89
all 15292
imp 15293 89
+ 2472 6658
= 17 15295
imp 15296 89
all 15297
imp 15298 89
imp 15299 89
imp 15294 15300
imp 15301 89
imp 15302 89
imp 2464 15303
imp 15304 89
imp 15305 89
imp 326 15306
imp 15307 89
imp 15308 89
all 15309
imp 15310 89
imp 15311 89
all 15312
imp 15313 89
imp 13500 15314
spec 1624 263 4034
spec 15315 1 15316
mp 13130 15317 4034
mp 14225 15289 15318
* 14197 449
* 15320 2230
= 15321 1
* 5 14194
* 15323 127
* 448 15324
* 449 1
* 15326 112
* 370 15327
+ 15325 15328
* 17 449
* 15330 263
* 526 15331
* 14197 5
* 15333 127
* 448 15334
+ 15332 15335
= 15336 1
* 448 17
* 370 17
+ 15338 15339
* 526 112
* 448 112
+ 15341 15342
* 193 112
= 15343 15344
= 1 274
= 1 15012
subst 15347 15010 525 4034 15144
refl 525
law 15349
subst 15346 525 15010 15348 15350
= 15343 1
+ 13226 13250
+ 17 15353
+ 17 15354
* 15011 17
* 15013 112
= 1 15357
= 15357 1
* 15020 17
+ 51 15025
* 15361 112
= 15362 1
* 15019 17
+ 6106 15364
* 15025 112
+ 6068 15366
= 15367 1
+ 17 15364
+ 112 15366
= 15370 113
= 15366 1
* 15018 17
+ 6106 15373
* 15024 112
+ 6068 15375
= 15376 1
+ 17 15373
+ 112 15375
= 15379 113
= 15375 1
+ 13236 13263
+ 13238 13890
= 15383 1
+ 13226 13263
* 112 447
+ 15386 13890
+ 15386 1
= 15387 15388
refl 15385
law 15390
subst 15389 13263 13250 13895 15391
+ 1 13890
= 15383 15393
refl 15382
law 15395
subst 15394 13236 13226 13244 15396
subst 15384 15385 15353 15392 15397
* 15024 1
+ 13214 13213
= 15399 15400
* 15061 1
+ 13213 59
= 15402 15403
all 15404
spec 80 263 4034
spec 15405 447 15406
spec 15401 17 15407
subst 15381 15382 15353 15398 15408
refl 15378
law 15410
subst 15380 15373 15353 15409 15411
+ 1 15375
= 15376 15413
spec 56 17 4034
refl 15374
law 15416
subst 15414 6106 17 15415 15417
subst 15377 15378 15354 15412 15418
* 15025 1
+ 55 15399
= 15420 15421
* 15076 1
+ 55 59
= 15423 15424
all 15425
spec 80 51 4034
spec 15426 15018 15427
spec 15422 17 15428
subst 15372 15374 15354 15419 15429
refl 15369
law 15431
subst 15371 15364 15354 15430 15432
+ 1 15366
= 15367 15434
refl 15365
law 15436
subst 15435 6106 17 15415 15437
subst 15368 15369 15355 15433 15438
* 15361 1
+ 55 15420
= 15440 15441
spec 15426 15019 15427
spec 15442 17 15443
subst 15363 15365 15355 15439 15444
= 15357 13265
refl 15356
law 15447
subst 15446 15011 15020 15149 15448
subst 15359 15360 15355 15445 15449
subst 15358 15356 15355 15450 15448
+ 17 13250
+ 17 13226
+ 15452 15453
* 112 525
+ 112 15455
+ 112 15386
+ 15456 15457
= 15458 1
+ 13250 15453
+ 17 15460
+ 15455 15457
+ 112 15462
= 15463 113
= 15462 1
+ 13250 13226
+ 17 15466
+ 15455 15386
+ 112 15468
= 15469 113
+ 15455 1
+ 1 15455
= 15471 15472
spec 15 13250 4034
spec 15473 13226 15474
refl 15467
law 15476
subst 15470 15466 15353 15475 15477
+ 15455 113
+ 112 15471
= 15479 15480
* 127 274
+ 15482 8
+ 15482 1
+ 5 15484
= 15483 15485
all 15486
spec 34 13250 4034
spec 15487 17 15488
spec 15481 13226 15489
subst 15465 15467 15354 15478 15490
refl 15461
law 15492
subst 15464 15460 15354 15491 15493
+ 15456 1
= 15495 15480
+ 127 5
+ 15497 1
+ 127 8
= 15498 15499
all 15500
spec 23 17 4034
spec 15501 13250 15502
spec 15496 15453 15503
subst 15459 15461 15355 15494 15504
+ 15452 15339
+ 15456 15342
= 15507 15495
= 15342 1
* 15151 17
* 15034 112
= 15511 1
+ 6106 13236
+ 6068 13238
= 15514 1
+ 17 13236
+ 112 13238
= 15517 113
refl 15516
law 15519
subst 15518 13236 13226 13244 15520
+ 1 13238
= 15514 15522
refl 15513
law 15524
subst 15523 6106 17 15415 15525
subst 15515 15516 15453 15521 15526
* 15034 1
+ 55 13214
= 15528 15529
spec 15426 263 15427
spec 15530 17 15531
subst 15512 15513 15453 15527 15532
= 15342 13265
refl 15339
law 15535
subst 15534 370 15151 15200 15536
subst 15509 15510 15453 15533 15537
refl 15506
law 15539
subst 15508 15339 15453 15538 15540
+ 1 15342
= 15343 15542
= 15341 1
* 15034 17
* 15105 112
= 15546 1
+ 6106 13263
+ 6068 13890
= 15549 1
+ 17 13263
+ 112 13890
= 15552 113
refl 15551
law 15554
subst 15553 13263 13250 13895 15555
= 15549 15393
refl 15548
law 15558
subst 15557 6106 17 15415 15559
subst 15550 15551 15452 15556 15560
* 15105 1
+ 55 13213
= 15562 15563
spec 15426 447 15427
spec 15564 17 15565
subst 15547 15548 15452 15561 15566
= 15341 13265
refl 15338
law 15569
subst 15568 448 15034 15142 15570
subst 15544 15545 15452 15567 15571
refl 15340
law 15573
subst 15543 15338 15452 15572 15574
subst 15352 15506 15454 15541 15575
subst 15352 15454 15355 15505 15576
subst 15352 15355 15356 15451 15577
subst 15345 15010 525 15351 15578
* 526 1
+ 15580 15335
= 15581 15343
= 1 15331
+ 447 370
= 15584 525
imp 9890 1695
imp 7858 13024
imp 15587 89
imp 15588 89
imp 9898 15589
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
imp 9896 15603
imp 15604 89
imp 15586 15605
imp 15606 89
+ 525 448
= 15608 274
* 70 263
= 15610 112
imp 14334 15611
imp 2340 15612
imp 13332 15613
imp 15609 15614
imp 13365 15615
+ 274 526
= 15617 291
= 11275 127
imp 14462 15619
imp 2643 15620
imp 13423 15621
imp 15618 15622
imp 13397 15623
all 15624
+ 291 275
= 15626 541
imp 14598 11911
imp 1737 15628
imp 578 15629
imp 15627 15630
imp 13462 15631
all 15632
all 15633
imp 475 1739
imp 9922 15635
imp 7858 15636
imp 9898 15637
imp 13548 15638
all 15639
all 15640
all 15641
imp 13561 1695
imp 614 1743
imp 15644 89
imp 15645 89
imp 7381 15646
imp 15647 89
imp 15648 89
imp 13568 15649
imp 15650 89
imp 15651 89
all 15652
imp 15653 89
imp 15654 89
all 15655
imp 15656 89
imp 15657 89
all 15658
imp 15659 89
imp 15660 89
all 15661
imp 15662 89
imp 13567 15663
imp 15664 89
imp 15643 15665
imp 15666 89
imp 439 1992
imp 2773 15668
imp 2738 15669
imp 15667 15670
all 15671
all 15672
all 15673
all 15674
= 3258 447
imp 15676 89
all 15677
imp 15678 89
imp 15679 1695
= 1697 411
imp 15681 89
all 15682
imp 15683 89
= 1702 296
imp 3304 1746
imp 15686 89
imp 15687 89
imp 15685 15688
imp 15689 89
imp 15690 89
all 15691
imp 15692 89
imp 15693 89
all 15694
imp 15695 89
imp 15696 89
all 15697
imp 15698 89
imp 15699 89
all 15700
imp 15701 89
imp 15684 15702
imp 15703 89
imp 15680 15704
imp 15705 89
= 1630 550
imp 3115 1993
imp 15707 15708
imp 15706 15709
all 15710
all 15711
all 15712
all 15713
all 15714
spec 2002 525 4034
spec 15715 447 15716
spec 15675 127 15717
spec 15642 370 15718
spec 15634 17 15719
spec 15625 5 15720
spec 15616 14194 15721
mp 15607 15722 4034
= 15608 1
subst 15347 15010 15019 15146 15144
= 15608 9892
refl 15584
law 15727
subst 15726 370 15151 15200 15728
subst 15724 15155 15019 15170 15729
subst 15724 15019 15010 15725 15730
subst 15724 15010 525 4034 15731
mp 15585 15723 15732
mp 2340 15733 4034
mp 2364 15734 4034
mp 14225 15735 15318
refl 15324
law 15737
subst 15583 15324 17 15736 15738
* 448 1
+ 15341 15740
= 15741 15343
= 1 15334
= 15010 525
imp 12162 10541
imp 12189 11915
imp 15746 89
imp 15747 89
imp 7858 15748
imp 15749 89
imp 15750 89
imp 12165 15751
imp 15752 89
imp 15753 89
all 15754
imp 15755 89
imp 15756 89
all 15757
imp 15758 89
imp 15759 89
all 15760
imp 15761 89
imp 15762 89
all 15763
imp 15764 89
imp 3145 15765
imp 15766 89
imp 15745 15767
imp 15768 89
= 2728 275
imp 15770 89
all 15771
imp 15772 89
imp 15773 1695
= 14348 528
imp 14373 1743
imp 15776 89
imp 15777 89
imp 2773 15778
imp 15779 89
imp 15780 89
imp 15775 15781
imp 15782 89
imp 15783 89
all 15784
imp 15785 89
imp 15786 89
all 15787
imp 15788 89
imp 15789 89
all 15790
imp 15791 89
imp 15792 89
all 15793
imp 15794 89
imp 8098 15795
imp 15796 89
imp 15774 15797
imp 15798 89
= 15012 274
* 14335 127
= 15801 112
imp 13500 15802
imp 14279 15803
imp 13332 15804
imp 15800 15805
imp 15799 15806
= 3081 1639
imp 15808 89
all 15809
imp 15810 89
imp 15811 13334
= 14475 550
imp 14535 13341
imp 15814 89
imp 15815 89
imp 3115 15816
imp 15817 89
imp 15818 89
imp 15813 15819
imp 15820 89
imp 15821 89
all 15822
imp 15823 89
imp 15824 89
all 15825
imp 15826 89
imp 15827 89
all 15828
imp 15829 89
imp 15830 89
all 15831
imp 15832 89
imp 8348 15833
imp 15834 89
imp 15812 15835
imp 15836 89
+ 275 525
= 15838 291
= 2087 127
imp 13168 15840
imp 11438 15841
imp 13423 15842
imp 15839 15843
imp 15837 15844
all 15845
= 7724 652
imp 15847 89
all 15848
imp 15849 89
imp 15850 13366
= 3081 309
imp 15852 89
all 15853
imp 15854 89
= 14610 411
imp 14670 13373
imp 15857 89
imp 15858 89
imp 7760 15859
imp 15860 89
imp 15861 89
imp 15856 15862
imp 15863 89
imp 15864 89
all 15865
imp 15866 89
imp 15867 89
all 15868
imp 15869 89
imp 15870 89
all 15871
imp 15872 89
imp 15873 89
all 15874
imp 15875 89
imp 15855 15876
imp 15877 89
imp 15851 15878
imp 15879 89
+ 1639 274
= 15881 541
imp 15225 11276
imp 12069 15883
imp 578 15884
imp 15882 15885
imp 15880 15886
all 15887
all 15888
= 755 2025
imp 15890 89
all 15891
imp 15892 89
imp 15893 13431
= 7724 528
imp 15895 89
all 15896
imp 15897 89
= 14720 539
imp 14780 13438
imp 15900 89
imp 15901 89
imp 789 15902
imp 15903 89
imp 15904 89
imp 15899 15905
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
imp 15898 15919
imp 15920 89
imp 15894 15921
imp 15922 89
imp 475 11911
imp 12189 15924
imp 7858 15925
imp 12165 15926
imp 15923 15927
all 15928
all 15929
all 15930
= 7347 754
imp 15932 89
all 15933
imp 15934 89
imp 15935 1695
= 14830 401
imp 7381 14893
imp 15938 89
imp 15939 89
imp 15937 15940
imp 15941 89
imp 15942 89
all 15943
imp 15944 89
imp 15945 89
all 15946
imp 15947 89
imp 15948 89
all 15949
imp 15950 89
imp 15951 89
all 15952
imp 15953 89
imp 9547 15954
imp 15955 89
imp 15936 15956
imp 15957 89
imp 14373 1992
imp 2773 15959
imp 15775 15960
imp 15958 15961
all 15962
all 15963
all 15964
all 15965
spec 15715 448 15716
spec 15966 112 15967
spec 15931 263 15968
spec 15889 17 15969
spec 15846 449 15970
spec 15807 1 15971
mp 15769 15972 4034
mp 15744 15973 4034
mp 2340 15974 4034
mp 14252 15975 15288
mp 13130 15976 4034
refl 15327
law 15978
subst 15743 15327 17 15977 15979
subst 15742 17 15327 15980 15574
subst 15582 17 15324 15739 15981
subst 15337 15340 14197 15579 15982
* 5 112
* 1 15984
* 112 263
* 5 15986
* 1 15987
* 263 447
* 112 15989
* 5 15990
* 1 15991
* 5 15386
* 1 15993
* 5 127
* 1 15995
* 127 263
* 5 15997
* 1 15998
* 127 15989
* 5 16000
* 1 16001
* 127 447
* 5 16003
* 1 16004
+ 16002 16005
+ 15999 16006
+ 15996 16007
+ 15994 16008
+ 15992 16009
+ 15988 16010
+ 15985 16011
= 1 15336
+ 15992 15994
+ 15988 16014
+ 15985 16015
+ 16008 16016
* 17 15989
* 5 16018
* 447 525
* 263 16020
* 17 16021
* 5 16022
* 263 525
* 17 16024
* 5 16025
+ 16023 16026
+ 16019 16027
+ 13227 16028
* 17 127
* 5 16030
* 17 16003
* 5 16032
* 127 16020
* 17 16034
* 5 16035
* 127 525
* 17 16037
* 5 16038
+ 16036 16039
+ 16033 16040
+ 16031 16041
+ 16029 16042
= 16043 1
+ 15994 16007
+ 15992 16045
+ 15988 16046
+ 15985 16047
+ 15996 16048
+ 16039 16028
+ 16036 16050
+ 16033 16051
+ 16031 16052
+ 13227 16053
= 16054 1
+ 15996 16047
+ 15985 16056
+ 13227 16052
+ 16031 16058
+ 16031 1
= 16059 16060
= 16058 1
+ 15996 16046
+ 15988 16063
+ 13227 16051
+ 16033 16065
+ 16033 1
= 16066 16067
= 16065 1
+ 15996 16045
+ 15992 16070
+ 13227 16050
+ 16036 16072
+ 16036 1
= 16073 16074
+ 16039 1
+ 13227 16076
+ 13227 1
+ 16039 16078
= 16077 16079
* 17 15386
+ 16081 8
+ 16081 1
+ 5 16083
= 16082 16084
all 16085
spec 34 15996 4034
spec 16086 15994 16087
spec 16080 16007 16088
refl 16071
law 16090
subst 16075 16070 16009 16089 16091
+ 13227 16074
+ 16036 16078
= 16093 16094
spec 16086 15992 16087
spec 16095 16045 16096
subst 16069 16071 16010 16092 16097
refl 16064
law 16099
subst 16068 16063 16010 16098 16100
+ 13227 16067
+ 16033 16078
= 16102 16103
spec 16086 15988 16087
spec 16104 16046 16105
subst 16062 16064 16011 16101 16106
refl 16057
law 16108
subst 16061 16056 16011 16107 16109
+ 13227 16060
+ 16031 16078
= 16111 16112
spec 16086 15985 16087
spec 16113 16047 16114
subst 16055 16057 16012 16110 16115
+ 16007 16016
+ 15996 16117
+ 16028 16042
+ 13227 16119
= 16120 16078
= 16119 1
+ 15994 16006
+ 15992 16123
+ 15988 16124
+ 15985 16125
+ 15999 16126
+ 16039 16027
+ 16036 16128
+ 16033 16129
+ 16031 16130
+ 16019 16131
= 16132 1
+ 15999 16125
+ 15985 16134
+ 16019 16130
+ 16031 16136
= 16137 16060
= 16136 1
+ 15999 16124
+ 15988 16140
+ 16019 16129
+ 16033 16142
= 16143 16067
= 16142 1
+ 15999 16123
+ 15992 16146
+ 16019 16128
+ 16036 16148
= 16149 16074
+ 16019 16076
+ 16019 1
+ 16039 16152
= 16151 16153
* 112 16020
* 17 16155
+ 16156 8
+ 16156 1
+ 5 16158
= 16157 16159
all 16160
spec 34 15999 4034
spec 16161 15994 16162
spec 16154 16006 16163
refl 16147
law 16165
subst 16150 16146 16045 16164 16166
+ 16019 16074
+ 16036 16152
= 16168 16169
spec 16161 15992 16162
spec 16170 16123 16171
subst 16145 16147 16046 16167 16172
refl 16141
law 16174
subst 16144 16140 16046 16173 16175
+ 16019 16067
+ 16033 16152
= 16177 16178
spec 16161 15988 16162
spec 16179 16124 16180
subst 16139 16141 16047 16176 16181
refl 16135
law 16183
subst 16138 16134 16047 16182 16184
+ 16019 16060
+ 16031 16152
= 16186 16187
spec 16161 15985 16162
spec 16188 16125 16189
subst 16133 16135 16048 16185 16190
+ 16006 16016
+ 15999 16192
+ 16027 16042
+ 16019 16194
= 16195 16152
= 16194 1
+ 15994 16005
+ 15992 16198
+ 15988 16199
+ 15985 16200
+ 16002 16201
+ 16039 16026
+ 16036 16203
+ 16033 16204
+ 16031 16205
+ 16023 16206
= 16207 1
+ 16002 16200
+ 15985 16209
+ 16023 16205
+ 16031 16211
= 16212 16060
= 16211 1
+ 16002 16199
+ 15988 16215
+ 16023 16204
+ 16033 16217
= 16218 16067
= 16217 1
+ 16002 16198
+ 15992 16221
+ 16023 16203
+ 16036 16223
= 16224 16074
+ 16023 16076
+ 16023 1
+ 16039 16227
= 16226 16228
* 525 274
* 447 16230
* 112 16231
* 17 16232
+ 16233 8
+ 16233 1
+ 5 16235
= 16234 16236
all 16237
spec 34 16002 4034
spec 16238 15994 16239
spec 16229 16005 16240
refl 16222
law 16242
subst 16225 16221 16123 16241 16243
+ 16023 16074
+ 16036 16227
= 16245 16246
spec 16238 15992 16239
spec 16247 16198 16248
subst 16220 16222 16124 16244 16249
refl 16216
law 16251
subst 16219 16215 16124 16250 16252
+ 16023 16067
+ 16033 16227
= 16254 16255
spec 16238 15988 16239
spec 16256 16199 16257
subst 16214 16216 16125 16253 16258
refl 16210
law 16260
subst 16213 16209 16125 16259 16261
+ 16023 16060
+ 16031 16227
= 16263 16264
spec 16238 15985 16239
spec 16265 16200 16266
subst 16208 16210 16126 16262 16267
+ 16005 16016
+ 16002 16269
+ 16026 16042
+ 16023 16271
= 16272 16227
= 16271 1
+ 16005 16015
+ 15985 16275
+ 16026 16041
+ 16031 16277
= 16278 16060
= 16277 1
+ 16005 16014
+ 15988 16281
+ 16026 16040
+ 16033 16283
= 16284 16067
= 16283 1
+ 16005 15994
+ 15992 16287
+ 16026 16039
+ 16036 16289
= 16290 16074
+ 16026 1
+ 1 16026
= 16292 16293
spec 15 16005 4034
spec 16294 15994 16295
refl 16288
law 16297
subst 16291 16287 16198 16296 16298
+ 16026 16074
+ 16036 16292
= 16300 16301
* 447 274
* 112 16303
* 17 16304
+ 16305 8
+ 16305 1
+ 5 16307
= 16306 16308
all 16309
spec 34 16005 4034
spec 16310 15992 16311
spec 16302 15994 16312
subst 16286 16288 16199 16299 16313
refl 16282
law 16315
subst 16285 16281 16199 16314 16316
+ 16026 16067
+ 16033 16292
= 16318 16319
spec 16310 15988 16311
spec 16320 16014 16321
subst 16280 16282 16200 16317 16322
refl 16276
law 16324
subst 16279 16275 16200 16323 16325
+ 16026 16060
+ 16031 16292
= 16327 16328
spec 16310 15985 16311
spec 16329 16015 16330
subst 16274 16276 16201 16326 16331
refl 16270
law 16333
subst 16273 16269 16201 16332 16334
+ 16027 1
+ 16023 16292
= 16336 16337
+ 16233 5
+ 16339 1
= 16340 16234
all 16341
spec 23 16002 4034
spec 16342 16005 16343
spec 16338 16016 16344
subst 16197 16270 16202 16335 16345
subst 16197 16202 16126 16268 16346
refl 16193
law 16348
subst 16196 16192 16126 16347 16349
+ 16028 1
+ 16019 16336
= 16351 16352
+ 16156 5
+ 16354 1
= 16355 16157
all 16356
spec 23 15999 4034
spec 16357 16006 16358
spec 16353 16016 16359
subst 16122 16193 16127 16350 16360
subst 16122 16127 16048 16191 16361
refl 16118
law 16363
subst 16121 16117 16048 16362 16364
+ 16029 1
+ 13227 16351
= 16366 16367
+ 16081 5
+ 16369 1
= 16370 16082
all 16371
spec 23 15996 4034
spec 16372 16007 16373
spec 16368 16016 16374
subst 16044 16118 16049 16365 16375
subst 16044 16049 16012 16116 16376
+ 16008 15328
+ 16029 15335
= 16379 16366
= 15335 1
+ 15985 15994
* 15151 16382
+ 16031 16039
* 15034 16384
= 16385 1
+ 15988 15992
+ 16382 16387
+ 16033 16036
+ 16384 16389
= 16390 1
+ 15994 16387
+ 15985 16392
+ 16039 16389
+ 16031 16394
= 16395 16060
= 16394 1
+ 15994 15992
+ 15988 16398
+ 16039 16036
+ 16033 16400
= 16401 16067
+ 1 16039
= 16076 16403
spec 15 15994 4034
spec 16404 15992 16405
refl 16399
law 16407
subst 16402 16398 16014 16406 16408
+ 16039 16067
+ 16033 16076
= 16410 16411
* 263 274
* 112 16413
* 17 16414
+ 16415 8
+ 16415 1
+ 5 16417
= 16416 16418
all 16419
spec 34 15994 4034
spec 16420 15988 16421
spec 16412 15992 16422
subst 16397 16399 16015 16409 16423
refl 16393
law 16425
subst 16396 16392 16015 16424 16426
+ 16384 1
+ 16031 16076
= 16428 16429
* 17 15986
+ 16431 5
+ 16432 1
+ 16431 8
= 16433 16434
all 16435
spec 23 15985 4034
spec 16436 15994 16437
spec 16430 16387 16438
subst 16391 16393 16016 16427 16439
* 51 16382
* 263 16382
+ 16441 16442
* 51 16384
* 447 16384
+ 16444 16445
= 16446 1
+ 16382 16442
+ 16384 16445
= 16449 16428
= 16445 1
* 263 15985
* 263 15994
+ 16452 16453
* 447 16031
* 447 16039
+ 16455 16456
= 16457 1
+ 15988 16453
+ 16033 16456
= 16460 16067
= 16456 1
* 263 15993
* 1 16463
* 447 16038
* 5 16465
= 16466 59
= 16465 1
* 263 15386
* 5 16469
* 447 16037
* 17 16471
= 16472 70
= 16471 1
* 15986 447
* 16003 1
* 127 13214
= 16476 16477
* 13261 1
* 263 59
= 16479 16480
all 16481
spec 86 112 4034
spec 16482 263 16483
spec 16478 447 16484
* 263 112
* 16486 447
* 447 127
* 16488 525
= 16489 13879
spec 13242 112 13243
refl 16487
law 16492
subst 16490 16486 15986 16491 16493
= 1 16489
* 16488 1
* 127 1
* 447 16497
= 16496 16498
spec 13279 112 13280
spec 16499 447 16500
subst 16495 16487 16469 16501 16493
subst 16474 16487 16475 16494 16502
subst 16474 16475 15990 16485 16503
refl 16470
law 16505
subst 16473 16469 15990 16504 16506
* 13248 15386
spec 13253 15386 13259
* 13261 15386
* 13263 16037
* 1 16037
= 16511 16512
refl 16510
law 16514
subst 16513 13261 13248 13267 16515
= 1 16511
spec 13274 15386 13281
subst 16517 16510 16463 16518 16515
subst 16468 16510 16508 16516 16519
subst 16468 16508 16470 16509 16520
subst 16468 16470 15991 16507 16521
refl 16464
law 16523
subst 16467 16463 15991 16522 16524
* 1 263
* 16526 15993
* 13899 1
* 5 13214
= 16528 16529
spec 86 1 4034
spec 85 263 16531
spec 16530 15993 16532
* 263 1
* 16534 15993
* 13907 16038
* 1 16038
= 16536 16537
spec 13242 1 13243
refl 16535
law 16540
subst 16538 16534 16526 16539 16541
= 1 16536
* 13907 1
* 447 59
= 16544 16545
spec 13279 1 13280
spec 16546 15993 16547
subst 16543 16535 16453 16548 16541
subst 16462 16535 16527 16542 16549
subst 16462 16527 16464 16533 16550
subst 16462 16464 15992 16525 16551
refl 16459
law 16553
subst 16461 16453 15992 16552 16554
+ 1 16456
= 16457 16556
= 16455 1
* 263 15984
* 1 16559
* 447 16030
* 5 16561
= 16562 59
= 16561 1
* 5 16486
* 17 16488
= 16566 70
refl 16565
law 16568
subst 16567 16486 15986 16491 16569
* 13248 112
spec 13253 112 13259
* 13261 112
* 13263 127
* 1 127
= 16574 16575
refl 16573
law 16577
subst 16576 13261 13248 13267 16578
= 1 16574
spec 13274 112 13281
subst 16580 16573 16559 16581 16578
subst 16564 16573 16571 16579 16582
subst 16564 16571 16565 16572 16583
subst 16564 16565 15987 16570 16584
refl 16560
law 16586
subst 16563 16559 15987 16585 16587
* 16526 15984
spec 16530 15984 16532
* 16534 15984
* 13907 16030
* 1 16030
= 16592 16593
refl 16591
law 16595
subst 16594 16534 16526 16539 16596
= 1 16592
spec 16546 15984 16547
subst 16598 16591 16452 16599 16596
subst 16558 16591 16589 16597 16600
subst 16558 16589 16560 16590 16601
subst 16558 16560 15988 16588 16602
refl 16454
law 16604
subst 16557 16452 15988 16603 16605
subst 16458 16459 16387 16555 16606
* 447 16060
+ 16455 13214
= 16608 16609
* 525 8
+ 13275 13213
= 16611 16612
all 16613
spec 74 263 4034
spec 16614 15985 16615
spec 16610 15994 16616
subst 16451 16454 16387 16607 16617
refl 16448
law 16619
subst 16450 16442 16387 16618 16620
+ 1 16445
= 16446 16622
= 16444 1
* 51 15985
* 51 15994
+ 16625 16626
* 51 16031
* 51 16039
+ 16628 16629
= 16630 1
+ 15985 16626
+ 16031 16629
= 16633 16060
spec 56 15994 4034
refl 16632
law 16636
subst 16634 16626 15994 16635 16637
+ 1 16629
= 16630 16639
spec 56 15985 4034
refl 16627
law 16642
subst 16640 16625 15985 16641 16643
subst 16631 16632 16382 16638 16644
* 51 16060
+ 16628 55
= 16646 16647
* 51 8
+ 237 55
= 16649 16650
all 16651
spec 74 51 4034
spec 16652 15985 16653
spec 16648 15994 16654
subst 16624 16627 16382 16645 16655
refl 16443
law 16657
subst 16623 16441 16382 16656 16658
subst 16447 16448 16388 16621 16659
spec 15530 16382 15531
subst 16386 16443 16388 16660 16661
subst 16386 16388 16016 16440 16662
* 15151 15327
* 15034 15334
= 16665 15528
= 15334 1
* 1 13899
+ 64 16668
* 16669 112
* 5 13901
+ 13231 16671
* 16672 127
= 16673 1
* 64 112
* 16668 112
+ 16675 16676
* 13231 127
* 16671 127
+ 16678 16679
= 16680 1
+ 15985 16676
+ 16031 16679
= 16683 16060
= 16679 1
* 13899 112
* 1 16686
* 13901 127
* 5 16688
= 16689 59
= 16688 1
* 5 13238
* 525 127
* 17 16693
= 16694 70
spec 13893 112 13894
refl 16692
law 16697
subst 16695 13238 15386 16696 16698
spec 13904 112 13905
subst 16691 16692 15993 16699 16700
refl 16687
law 16702
subst 16690 16686 15993 16701 16703
* 16671 1
* 5 13902
= 16705 16706
spec 85 13899 16531
spec 16707 112 16708
subst 16685 16687 15994 16704 16709
refl 16682
law 16711
subst 16684 16676 15994 16710 16712
+ 1 16679
= 16680 16714
* 13231 1
* 5 70
= 16716 16717
spec 85 5 16531
spec 16718 112 16719
refl 16677
law 16721
subst 16715 16675 15985 16720 16722
subst 16681 16682 16382 16713 16723
* 16672 1
+ 16716 16705
= 16725 16726
+ 13233 5
* 16728 1
+ 13297 59
= 16729 16730
all 16731
spec 80 64 4034
spec 16732 16668 16733
spec 16727 112 16734
subst 16674 16677 16382 16724 16735
= 15334 16575
= 15333 1
+ 5 13899
* 16739 1
+ 17 13901
* 16741 5
= 16742 1
+ 59 16528
* 13901 5
+ 69 16745
= 16746 1
+ 64 16528
+ 13231 16745
+ 13231 1
= 16749 16750
= 16745 1
* 5 13241
* 5 525
* 17 16754
= 16755 1
* 64 447
spec 16718 447 16719
* 69 525
= 16759 13879
* 1 17
= 70 16761
spec 66 5 4034
spec 16762 1 16763
refl 11275
law 16765
subst 16760 59 64 16764 16766
= 1 16759
spec 13257 1 13258
spec 84 447 16769
subst 16768 11275 16753 16770 16766
subst 16756 11275 16757 16767 16771
subst 16756 16757 16668 16758 16772
* 17 13275
= 16774 70
spec 13893 1 13894
refl 16529
law 16777
subst 16775 13214 13241 16776 16778
spec 13904 1 13905
subst 16752 16529 16753 16779 16780
subst 16752 16753 16668 16773 16781
refl 16748
law 16783
subst 16751 16528 16668 16782 16784
+ 1 16745
= 16746 16786
refl 16744
law 16788
subst 16787 59 64 16764 16789
subst 16747 16748 16669 16785 16790
* 16741 1
+ 70 13902
= 16792 16793
* 135 1
+ 1090 59
= 16795 16796
all 16797
spec 80 5 4034
spec 16798 13899 16799
spec 16794 1 16800
subst 16743 16744 16669 16791 16801
= 15333 64
= 14197 1
* 15034 5
* 15105 17
= 16806 1
+ 237 13907
+ 6106 13909
= 16809 1
+ 5 13907
+ 17 13909
= 16812 25
refl 16811
law 16814
subst 16813 13907 13899 13912 16815
+ 1 13909
= 16809 16817
spec 56 5 4034
refl 16808
law 16820
subst 16818 237 5 16819 16821
subst 16810 16811 16739 16816 16822
spec 15564 5 15565
subst 16807 16808 16739 16823 16824
= 14197 16761
refl 449
law 16827
subst 16826 448 15034 15142 16828
subst 16804 16805 16739 16825 16829
refl 15326
law 16831
subst 16803 449 16739 16830 16832
subst 16738 16740 16669 16802 16833
subst 16737 15326 16669 16834 15979
subst 16667 16670 16382 16736 16835
refl 16664
law 16837
subst 16666 15327 16382 16836 16838
* 1 15334
= 15335 16840
refl 15328
law 16842
subst 16841 370 15151 15200 16843
subst 16381 16664 16383 16839 16844
subst 16381 16383 16016 16663 16845
refl 16378
law 16847
subst 16380 15328 16016 16846 16848
+ 1 15335
= 15336 16850
= 15332 1
+ 15996 15999
* 15034 16853
+ 13227 16019
* 15105 16855
= 16856 1
+ 16853 16006
+ 16855 1
+ 13227 16152
= 16859 16860
spec 16372 15999 16373
spec 16861 16006 16862
* 51 16853
* 447 16853
+ 16864 16865
* 51 16855
* 525 16855
+ 16867 16868
= 16869 1
+ 16853 16865
+ 16855 16868
= 16872 16859
= 16868 1
+ 16005 16002
spec 16294 16002 16295
* 447 15996
* 447 15999
+ 16877 16878
* 525 13227
* 525 16019
+ 16880 16881
= 16882 1
+ 16005 16878
+ 16026 16881
= 16885 16292
= 16881 1
* 447 15998
* 1 16888
* 525 16018
* 5 16890
= 16891 59
= 16890 1
* 447 15997
* 5 16894
* 525 15989
* 17 16896
= 16897 70
= 16896 1
* 447 263
* 127 16900
* 525 447
* 263 16902
= 16903 16534
spec 13893 263 13894
refl 16901
law 16906
subst 16904 16900 15989 16905 16907
* 16003 263
* 16024 1
* 263 13213
= 16910 16911
all 16546
spec 86 127 4034
spec 16913 447 16914
spec 16912 263 16915
* 16488 263
* 525 263
* 16918 447
= 16919 13241
spec 13893 127 13894
refl 16917
law 16922
subst 16920 16488 16003 16921 16923
= 1 16919
* 16918 1
* 525 16534
= 16926 16927
spec 13924 127 13925
spec 16928 263 16929
subst 16925 16917 16894 16930 16923
subst 16899 16917 16909 16924 16931
subst 16899 16909 16901 16916 16932
subst 16899 16901 16000 16908 16933
refl 16895
law 16935
subst 16898 16894 16000 16934 16936
* 13899 15997
spec 13904 15997 13905
* 13907 15997
* 13909 15989
* 1 15989
= 16941 16942
refl 16940
law 16944
subst 16943 13907 13899 13912 16945
= 1 16941
spec 13919 15997 13926
subst 16947 16940 16888 16948 16945
subst 16893 16940 16938 16946 16949
subst 16893 16938 16895 16939 16950
subst 16893 16895 16001 16937 16951
refl 16889
law 16953
subst 16892 16888 16001 16952 16954
* 13241 15998
* 16754 1
* 5 13213
= 16957 16958
spec 85 447 16531
spec 16959 15998 16960
* 13214 15998
* 13275 16018
* 1 16018
= 16963 16964
refl 16962
law 16966
subst 16965 13214 13241 16776 16967
= 1 16963
spec 13924 1 13925
spec 13278 15998 16970
subst 16969 16962 16878 16971 16967
subst 16887 16962 16956 16968 16972
subst 16887 16956 16889 16961 16973
subst 16887 16889 16002 16955 16974
refl 16884
law 16976
subst 16886 16878 16002 16975 16977
+ 1 16881
= 16882 16979
= 16880 1
* 447 15995
* 1 16982
* 525 13226
* 5 16984
= 16985 59
= 16984 1
* 5 16488
* 17 16918
= 16989 70
refl 16988
law 16991
subst 16990 16488 16003 16921 16992
* 13899 127
spec 13904 127 13905
* 13907 127
* 13909 263
= 16997 16526
refl 16996
law 16999
subst 16998 13907 13899 13912 17000
= 1 16997
spec 13919 127 13926
subst 17002 16996 16982 17003 17000
subst 16987 16996 16994 17001 17004
subst 16987 16994 16988 16995 17005
subst 16987 16988 16004 16993 17006
refl 16983
law 17008
subst 16986 16982 16004 17007 17009
* 13241 15995
spec 16959 15995 16960
* 13214 15995
* 13275 13226
* 1 13226
= 17014 17015
refl 17013
law 17017
subst 17016 13214 13241 16776 17018
= 1 17014
spec 13278 15995 16970
subst 17020 17013 16877 17021 17018
subst 16981 17013 17011 17019 17022
subst 16981 17011 16983 17012 17023
subst 16981 16983 16005 17010 17024
refl 16879
law 17026
subst 16980 16877 16005 17025 17027
subst 16883 16884 16875 16978 17028
* 525 16078
+ 16880 13213
= 17030 17031
* 274 8
* 274 1
+ 13920 17034
= 17033 17035
all 17036
spec 74 447 4034
spec 17037 15996 17038
spec 17032 15999 17039
subst 16874 16879 16875 17029 17040
subst 16874 16875 16006 16876 17041
refl 16871
law 17043
subst 16873 16865 16006 17042 17044
+ 1 16868
= 16869 17046
= 16867 1
* 51 15996
* 51 15999
+ 17049 17050
* 51 13227
* 51 16019
+ 17052 17053
= 17054 1
+ 15996 17050
+ 13227 17053
= 17057 16078
spec 56 15999 4034
refl 17056
law 17060
subst 17058 17050 15999 17059 17061
+ 1 17053
= 17054 17063
spec 56 15996 4034
refl 17051
law 17066
subst 17064 17049 15996 17065 17067
subst 17055 17056 16853 17062 17068
* 51 16078
+ 17052 55
= 17070 17071
spec 16652 15996 16653
spec 17072 15999 17073
subst 17048 17051 16853 17069 17074
refl 16866
law 17076
subst 17047 16864 16853 17075 17077
subst 16870 16871 16858 17045 17078
spec 15564 16853 15565
subst 16857 16866 16858 17079 17080
subst 16857 16858 16008 16863 17081
* 15034 15324
* 15105 15331
= 17084 15562
= 15331 1
* 1 13248
+ 64 17087
* 17088 127
+ 13231 13875
* 17090 263
= 17091 1
* 64 127
* 17087 127
+ 17093 17094
* 13875 263
+ 13296 17096
= 17097 1
+ 15996 17094
+ 13227 17096
= 17100 16078
= 17096 1
* 13248 127
* 1 17103
* 13250 263
* 5 17105
= 17106 59
= 17105 1
* 263 127
* 5 17109
* 17 16900
= 17111 70
spec 13242 127 13243
refl 17110
law 17114
subst 17112 17109 15997 17113 17115
spec 13253 127 13259
subst 17108 17110 15998 17116 17117
refl 17104
law 17119
subst 17107 17103 15998 17118 17120
* 13875 1
* 5 13251
= 17122 17123
spec 85 13248 16531
spec 17124 127 17125
subst 17102 17104 15999 17121 17126
refl 17099
law 17128
subst 17101 17094 15999 17127 17129
+ 1 17096
= 17097 17131
spec 16718 127 16719
refl 17095
law 17134
subst 17132 17093 15996 17133 17135
subst 17098 17099 16853 17130 17136
* 17090 1
+ 16716 17122
= 17138 17139
spec 16732 17087 16733
spec 17140 127 17141
subst 17092 17095 16853 17137 17142
= 15331 16526
= 15330 1
+ 1 16526
* 5 17146
* 17 16739
= 17148 1
* 5 16526
+ 59 17150
* 17 13899
+ 69 17152
= 17153 1
+ 64 17150
+ 13231 17152
= 17156 16750
= 17152 1
* 64 263
spec 16718 263 16719
= 13218 13241
refl 2087
law 17162
subst 17161 59 64 16764 17163
= 1 13218
spec 84 263 16769
subst 17165 2087 17150 17166 17163
subst 17158 2087 17159 17164 17167
subst 17158 17159 17087 17160 17168
refl 17155
law 17170
subst 17157 17150 17087 17169 17171
+ 1 17152
= 17153 17173
refl 17151
law 17175
subst 17174 59 64 16764 17176
subst 17154 17155 17088 17172 17177
* 112 8
+ 148 1090
= 17179 17180
all 17181
spec 74 5 4034
spec 17182 1 17183
spec 72 16526 17184
subst 17149 17151 17088 17178 17185
= 15330 70
= 449 1
* 15151 1
= 16805 1
+ 55 16534
= 16808 1
+ 1 16534
= 16811 8
refl 17193
law 17195
subst 17194 16534 16526 16539 17196
+ 1 13907
= 16808 17198
spec 56 1 4034
refl 17191
law 17201
subst 17199 55 1 17200 17202
subst 17192 17193 17146 17197 17203
spec 15530 1 15531
subst 17190 17191 17146 17204 17205
= 449 64
refl 14194
law 17208
subst 17207 370 15151 15200 17209
subst 17188 17189 17146 17206 17210
refl 15323
law 17212
subst 17187 14194 17146 17211 17213
subst 17145 17147 17088 17186 17214
subst 17144 15323 17088 17215 15738
subst 17086 17089 16853 17143 17216
refl 17083
law 17218
subst 17085 15324 16853 17217 17219
* 1 15331
= 15332 17221
refl 15325
law 17223
subst 17222 448 15034 15142 17224
subst 16852 17083 16854 17220 17225
subst 16852 16854 16008 17082 17226
refl 15329
law 17228
subst 16851 15325 16008 17227 17229
subst 15337 16378 16017 16849 17230
subst 15337 16017 16012 16377 17231
subst 16013 15329 16012 17232 17229
* 5 15989
* 1 17234
+ 17235 16668
+ 17087 17236
+ 64 17237
+ 112 127
* 17238 17239
* 17 16020
* 5 17241
+ 17242 16671
+ 13875 17243
+ 13231 17244
+ 127 263
* 17245 17246
= 17247 1
+ 15985 15996
+ 17249 16047
+ 16031 13227
+ 17251 16052
= 17252 1
+ 17251 1
= 17254 16112
spec 16436 15996 16437
spec 17255 16047 17256
subst 17253 16057 16012 16110 17257
* 64 17239
* 17237 17239
+ 17259 17260
* 13231 17246
* 17244 17246
+ 17262 17263
= 17264 1
+ 17249 17260
+ 17251 17263
= 17267 17254
= 17263 1
+ 15988 15999
+ 17270 16124
+ 16033 16019
+ 17272 16129
= 17273 1
+ 17272 1
= 17275 16178
* 112 16024
* 17 17277
+ 17278 5
+ 17279 1
+ 17278 8
= 17280 17281
all 17282
spec 23 15988 4034
spec 17283 15999 17284
spec 17276 16124 17285
subst 17274 16141 16047 16176 17286
* 17087 17239
* 17236 17239
+ 17288 17289
* 13875 17246
* 17243 17246
+ 17291 17292
= 17293 1
+ 17270 17289
+ 17272 17292
= 17296 17275
= 17292 1
+ 15992 16002
+ 17299 16198
+ 16036 16023
+ 17301 16203
= 17302 1
+ 17301 1
= 17304 16246
* 263 16230
* 112 17306
* 17 17307
+ 17308 5
+ 17309 1
+ 17308 8
= 17310 17311
all 17312
spec 23 15992 4034
spec 17313 16002 17314
spec 17305 16198 17315
subst 17303 16222 16124 16244 17316
* 17235 17239
* 16668 17239
+ 17318 17319
* 17242 17246
* 16671 17246
+ 17321 17322
= 17323 1
+ 17299 17319
+ 17301 17322
= 17326 17304
= 17322 1
* 16668 127
+ 16676 17329
* 16671 263
+ 16679 17331
= 17332 1
+ 15994 17329
+ 16039 17331
= 17335 16076
= 17331 1
* 1 16994
* 13901 263
* 5 17339
= 17340 59
= 17339 1
subst 17342 16988 16004 16993 16995
refl 17338
law 17344
subst 17341 16994 16004 17343 17345
spec 16707 127 16708
subst 17337 17338 16005 17346 17347
refl 17334
law 17349
subst 17336 17329 16005 17348 17350
+ 1 17331
= 17332 17352
refl 17330
law 17354
subst 17353 16676 15994 16710 17355
subst 17333 17334 16198 17351 17356
* 16671 128
+ 16679 16705
= 17358 17359
* 112 274
* 17 17361
* 17362 8
* 17362 5
* 17362 1
+ 17364 17365
= 17363 17366
all 17367
spec 74 16668 4034
spec 17368 112 17369
spec 17360 127 17370
subst 17328 17330 16198 17357 17371
refl 17325
law 17373
subst 17327 17319 16198 17372 17374
+ 1 17322
= 17323 17376
= 17321 1
* 17235 112
* 17235 127
+ 17379 17380
* 17242 127
* 17242 263
+ 17382 17383
= 17384 1
+ 15992 17380
+ 16036 17383
= 17387 16074
= 17383 1
* 17234 127
* 1 17390
* 17241 263
* 5 17392
= 17393 59
= 17392 1
* 15989 127
* 5 17396
* 16020 263
* 17 17398
= 17399 70
= 17398 1
* 263 16003
* 447 16024
= 17403 1
* 15997 447
* 15989 1
* 263 13214
= 17406 17407
spec 16913 263 16914
spec 17408 447 17409
* 17109 447
* 16900 525
= 17412 13879
refl 17411
law 17414
subst 17413 17109 15997 17113 17415
= 1 17412
* 16900 1
* 447 16534
= 17418 17419
spec 13279 127 13280
spec 17420 447 17421
subst 17417 17411 17402 17422 17415
subst 17404 17411 17405 17416 17423
subst 17404 17405 16000 17410 17424
* 263 16488
* 447 16918
= 17427 13214
refl 17426
law 17429
subst 17428 16488 16003 16921 17430
* 16020 1
* 447 13213
= 17432 17433
spec 13279 447 13280
spec 17434 127 17435
subst 17401 17426 17402 17431 17436
subst 17401 17402 16000 17425 17437
refl 17397
law 17439
subst 17400 17396 16000 17438 17440
* 17241 1
* 17 17432
= 17442 17443
spec 13257 15989 13258
spec 17444 127 17445
subst 17395 17397 16001 17441 17446
refl 17391
law 17448
subst 17394 17390 16001 17447 17449
* 17242 1
* 5 17442
= 17451 17452
spec 85 17234 16531
spec 17453 127 17454
subst 17389 17391 16002 17450 17455
refl 17386
law 17457
subst 17388 17380 16002 17456 17458
+ 1 17383
= 17384 17460
= 17382 1
* 17234 112
* 1 17463
* 17241 127
* 5 17465
= 17466 59
= 17465 1
* 15989 112
* 5 17469
* 16020 127
* 17 17471
= 17472 70
= 17471 1
* 263 13238
* 447 16693
= 17476 13214
refl 17475
law 17478
subst 17477 13238 15386 16696 17479
spec 17434 112 17435
subst 17474 17475 16469 17480 17481
subst 17474 16469 15990 16504 17482
refl 17470
law 17484
subst 17473 17469 15990 17483 17485
spec 17444 112 17445
subst 17468 17470 15991 17486 17487
refl 17464
law 17489
subst 17467 17463 15991 17488 17490
spec 17453 112 17454
subst 17462 17464 15992 17491 17492
refl 17381
law 17494
subst 17461 17379 15992 17493 17495
subst 17385 17386 17299 17459 17496
* 17242 128
+ 17382 17451
= 17498 17499
* 112 16230
* 17 17501
* 17502 8
* 17502 5
* 17502 1
+ 17504 17505
= 17503 17506
all 17507
spec 74 17235 4034
spec 17508 112 17509
spec 17500 127 17510
subst 17378 17381 17299 17497 17511
refl 17320
law 17513
subst 17377 17318 17299 17512 17514
subst 17324 17325 17300 17375 17515
* 17243 1
+ 17451 16705
= 17517 17518
+ 17502 5
* 17520 1
+ 17505 59
= 17521 17522
all 17523
spec 80 17235 4034
spec 17524 16668 17525
spec 17519 17239 17526
subst 17298 17320 17300 17516 17527
subst 17298 17300 16124 17317 17528
refl 17295
law 17530
subst 17297 17289 16124 17529 17531
+ 1 17292
= 17293 17533
= 17291 1
* 17087 112
+ 17536 17094
* 13875 127
+ 17538 17096
= 17539 1
+ 15988 17094
+ 16033 17096
= 17542 16067
refl 17541
law 17544
subst 17543 17094 15999 17127 17545
= 17539 17131
= 17538 1
* 1 16571
* 13250 127
* 5 17550
= 17551 59
= 17550 1
subst 17553 16565 15987 16570 16572
refl 17549
law 17555
subst 17552 16571 15987 17554 17556
spec 17124 112 17125
subst 17548 17549 15988 17557 17558
refl 17537
law 17560
subst 17547 17536 15988 17559 17561
subst 17540 17541 17270 17546 17562
* 13875 128
+ 17538 17122
= 17564 17565
* 17 15455
* 17567 8
* 17567 5
* 17567 1
+ 17569 17570
= 17568 17571
all 17572
spec 74 17087 4034
spec 17573 112 17574
spec 17566 127 17575
subst 17535 17537 17270 17563 17576
refl 17290
law 17578
subst 17534 17288 17270 17577 17579
subst 17294 17295 17271 17532 17580
* 17244 1
+ 17122 17517
= 17582 17583
+ 17567 5
* 17585 1
+ 17570 59
= 17586 17587
all 17588
spec 80 17087 4034
spec 17589 17236 17590
spec 17584 17239 17591
subst 17269 17290 17271 17581 17592
subst 17269 17271 16047 17287 17593
refl 17266
law 17595
subst 17268 17260 16047 17594 17596
+ 1 17263
= 17264 17598
= 17262 1
+ 16675 17093
+ 16678 13296
= 17602 1
+ 15985 17093
+ 16031 13296
= 17605 16060
refl 17604
law 17607
subst 17606 17093 15996 17133 17608
+ 1 13296
= 17602 17610
refl 17601
law 17612
subst 17611 16675 15985 16720 17613
subst 17603 17604 17249 17609 17614
* 13231 128
+ 16678 16716
= 17616 17617
* 13233 8
* 13233 5
+ 17620 13297
= 17619 17621
all 17622
spec 74 64 4034
spec 17623 112 17624
spec 17618 127 17625
subst 17600 17601 17249 17615 17626
refl 17261
law 17628
subst 17599 17259 17249 17627 17629
subst 17265 17266 17250 17597 17630
* 17245 1
+ 16716 17582
= 17632 17633
spec 16732 17237 16733
spec 17634 17239 17635
subst 17248 17261 17250 17631 17636
subst 17248 17250 16012 17258 17637
* 17238 955
* 17245 2230
= 17640 17632
+ 1 263
= 2613 17642
spec 15 127 4034
spec 17643 112 17644
refl 17639
law 17646
subst 17641 955 17239 17645 17647
* 1 2230
= 15321 17649
= 15320 1
* 16739 17146
* 16741 16739
= 17653 1
+ 17088 17236
+ 17090 1
+ 13875 1
+ 13231 17657
= 17656 17658
+ 16728 1
+ 13233 8
= 17660 17661
all 17662
spec 23 64 4034
spec 17663 17087 17664
spec 17659 17236 17665
* 13899 17146
+ 17147 17667
* 13901 16739
+ 17148 17669
= 17670 1
+ 17088 17667
+ 17090 17669
= 17673 17656
= 17669 1
+ 16668 17235
+ 16671 1
+ 1 16671
= 17677 17678
spec 15 16668 4034
spec 17679 17235 17680
* 13899 16526
+ 16528 17682
* 13901 13899
+ 16745 17684
= 17685 1
+ 16668 17682
+ 16671 17684
= 17688 17677
= 17684 1
* 5 16942
* 5 16020
* 17 17692
= 17693 1
* 64 15989
spec 16718 15989 16719
* 59 15989
* 69 16020
* 1 16020
= 17698 17699
refl 17697
law 17701
subst 17700 59 64 16764 17702
= 1 17698
spec 84 15989 16769
subst 17704 17697 17691 17705 17702
subst 17694 17697 17695 17703 17706
subst 17694 17695 17235 17696 17707
* 447 16526
* 5 17709
* 525 13899
* 17 17711
= 17712 70
= 17711 1
* 1 16900
* 5 16902
= 17716 59
refl 17715
law 17718
subst 17717 16900 15989 16905 17719
* 13241 263
spec 16959 263 16960
* 13214 263
* 13275 447
= 17724 13241
refl 17723
law 17726
subst 17725 13214 13241 16776 17727
= 1 17724
spec 13278 263 16970
subst 17729 17723 17709 17730 17727
subst 17714 17723 17721 17728 17731
subst 17714 17721 17715 17722 17732
subst 17714 17715 16942 17720 17733
refl 17710
law 17735
subst 17713 17709 16942 17734 17736
spec 13904 16526 13905
subst 17690 17710 17691 17737 17738
subst 17690 17691 17235 17708 17739
refl 17687
law 17741
subst 17689 17682 17235 17740 17742
+ 1 17684
= 17685 17744
refl 17683
law 17746
subst 17745 16528 16668 16782 17747
subst 17686 17687 17676 17743 17748
* 13901 8
+ 16745 13902
= 17750 17751
* 17361 8
* 17361 5
* 17361 1
+ 17754 17755
= 17753 17756
all 17757
spec 74 13899 4034
spec 17758 1 17759
spec 17752 16526 17760
subst 17675 17683 17676 17749 17761
subst 17675 17676 17236 17681 17762
refl 17672
law 17764
subst 17674 17667 17236 17763 17765
+ 1 17669
= 17670 17767
refl 17668
law 17769
subst 17768 17147 17088 17186 17770
subst 17671 17672 17655 17766 17771
spec 16794 17146 16800
subst 17654 17668 17655 17772 17773
subst 17654 17655 17238 17666 17774
* 16739 14194
* 16741 449
= 17777 16792
refl 17776
law 17779
subst 17778 14194 17146 17211 17780
* 1 449
= 15320 17782
refl 14195
law 17784
subst 17783 449 16739 16830 17785
subst 17651 17776 17652 17781 17786
subst 17651 17652 17238 17775 17787
refl 14196
law 17789
subst 17650 14195 17238 17788 17790
subst 15322 17639 17240 17648 17791
subst 15322 17240 16012 17638 17792
subst 15322 16012 15329 17233 17793
subst 15322 15329 14197 15983 17794
mp 14198 15319 17795
mp 14193 4034 17796
intro 17797
gen 17798
mp 13132 13133 17799
intro 17800
dne 17801
mp 14162 4034 17802
intro 17803
gen 17804
mp 13132 13133 17805
intro 17806
dne 17807
mp 14130 4034 17808
intro 17809
gen 17810
mp 13132 13133 17811
intro 17812
dne 17813
intro 17814
intro 17815
intro 17816
gen 17817
gen 17818
gen 17819
gen 17820
gen 17821
mp 2268 14105 17822
intro 17823
mp 1764 4034 4034
intro 17825
intro 17826
mp 1766 4034 17827
intro 17828
dne 17829
spec 1699 112 4034
mp 1631 17831 4034
intro 17832
mp 1701 17830 17833
= 13223 112
= 13224 127
* 127 112
* 17837 525
= 17838 263
* 17109 274
= 17840 447
* 16900 291
= 17842 1
= 2728 553
imp 17844 89
all 17845
imp 17846 89
+ 558 291
= 17 17848
imp 17849 89
all 17850
imp 17851 89
imp 17852 89
imp 17847 17853
imp 17854 89
imp 17855 89
imp 549 17856
imp 17857 89
imp 17858 89
imp 326 17859
imp 17860 89
imp 17861 89
all 17862
imp 17863 89
imp 17864 89
all 17865
imp 17866 89
= 3081 414
imp 17868 89
all 17869
imp 17870 89
+ 419 541
= 17 17872
imp 17873 89
all 17874
imp 17875 89
imp 17876 89
imp 17871 17877
imp 17878 89
imp 17879 89
imp 408 17880
imp 17881 89
imp 17882 89
imp 326 17883
imp 17884 89
imp 17885 89
all 17886
imp 17887 89
imp 17888 89
all 17889
imp 17890 89
imp 5106 89
imp 408 17892
imp 17893 89
imp 17894 89
imp 326 17895
imp 17896 89
imp 17897 89
all 17898
imp 17899 89
imp 17900 89
all 17901
imp 17902 89
= 525 1
imp 17903 17904
imp 17891 17905
imp 5971 89
imp 2745 17907
imp 17908 89
imp 17909 89
imp 326 17910
imp 17911 89
imp 17912 89
all 17913
imp 17914 89
imp 17915 89
all 17916
imp 17917 89
imp 17918 104
imp 7784 17919
all 17920
spec 1990 541 4034
spec 17921 447 17922
spec 17906 17 17923
mp 17867 17924 4034
mp 578 17925 4034
refl 447
law 17927
subst 6130 447 17 17926 17928
* 16526 291
= 17930 112
= 1 447
= 6657 1712
imp 17933 89
all 17934
imp 17935 89
+ 1717 274
= 17 17937
imp 17938 89
all 17939
imp 17940 89
imp 17941 89
imp 17936 17942
imp 17943 89
imp 17944 89
imp 1710 17945
imp 17946 89
imp 17947 89
imp 326 17948
imp 17949 89
imp 17950 89
all 17951
imp 17952 89
imp 17953 89
all 17954
imp 17955 89
imp 4774 89
imp 549 17957
imp 17958 89
imp 17959 89
imp 326 17960
imp 17961 89
imp 17962 89
all 17963
imp 17964 89
imp 17965 89
all 17966
imp 17967 89
= 447 1
imp 17968 17969
imp 17867 17970
imp 17903 104
imp 439 17972
all 17973
spec 1990 291 4034
spec 17974 263 17975
spec 17971 5 17976
mp 17956 17977 4034
mp 1737 17978 4034
refl 263
law 17980
subst 17932 263 5 17979 17981
* 70 291
= 17983 112
= 1 263
= 527 2061
imp 17986 89
all 17987
imp 17988 89
+ 2066 525
= 17 17990
imp 17991 89
all 17992
imp 17993 89
imp 17994 89
imp 17989 17995
imp 17996 89
imp 17997 89
imp 2059 17998
imp 17999 89
imp 18000 89
imp 326 18001
imp 18002 89
imp 18003 89
all 18004
imp 18005 89
imp 18006 89
all 18007
imp 18008 89
imp 7011 89
imp 2024 18010
imp 18011 89
imp 18012 89
imp 326 18013
imp 18014 89
imp 18015 89
all 18016
imp 18017 89
imp 18018 89
all 18019
imp 18020 89
= 263 1
imp 15225 18022
imp 18021 18023
imp 4514 89
imp 1710 18025
imp 18026 89
imp 18027 89
imp 326 18028
imp 18029 89
imp 18030 89
all 18031
imp 18032 89
imp 18033 89
all 18034
imp 18035 89
imp 18036 104
imp 1737 18037
all 18038
spec 1990 525 4034
spec 18039 127 18040
spec 18024 1 18041
mp 18009 18042 4034
imp 1331 366
all 18044
all 18045
* 256 5
s 18047
= 410 18048
imp 18049 89
all 18050
imp 18051 89
* 1 18048
+ 18053 127
= 17 18054
imp 18055 89
all 18056
imp 18057 89
imp 18058 89
imp 18052 18059
imp 18060 89
imp 18061 89
imp 18046 18062
imp 18063 89
imp 18064 89
imp 326 18065
imp 18066 89
imp 18067 89
all 18068
imp 18069 89
imp 18070 89
all 18071
imp 18072 89
+ 291 525
= 1702 18074
+ 1 127
+ 1 274
= 18076 18077
= 127 274
imp 18078 18079
= 17642 13
= 263 5
imp 18081 18082
all 18083
spec 46 112 4034
spec 18084 525 18085
spec 18080 291 18086
+ 541 127
= 18088 1
+ 541 274
= 1 18090
refl 18074
law 18092
subst 18091 18074 541 4034 18093
subst 18089 541 18074 18094 4034
mp 18075 18087 18095
subst 18073 112 525 18096 4034
mp 13168 18043 18097
refl 127
law 18099
subst 17985 127 1 18098 18100
subst 17984 1 127 18101 4034
subst 17931 5 263 17982 18102
subst 17843 17 447 17929 18103
intro 18104
mp 1739 4034 4034
intro 18106
intro 18107
mp 1741 4034 18108
intro 18109
dne 18110
mp 1739 18105 18111
intro 18112
mp 475 4034 4034
intro 18114
intro 18115
mp 1741 4034 18116
intro 18117
dne 18118
mp 475 18113 18119
intro 18120
mp 1742 4034 4034
intro 18122
intro 18123
mp 1744 4034 18124
intro 18125
dne 18126
mp 1742 18121 18127
intro 18128
mp 1737 4034 4034
intro 18130
intro 18131
mp 1744 4034 18132
intro 18133
dne 18134
mp 1737 18129 18135
intro 18136
mp 1745 4034 4034
intro 18138
intro 18139
mp 1747 4034 18140
intro 18141
dne 18142
mp 1745 18137 18143
intro 18144
mp 578 4034 4034
intro 18146
intro 18147
mp 1747 4034 18148
intro 18149
dne 18150
mp 578 18145 18151
intro 18152
mp 1748 4034 4034
intro 18154
intro 18155
mp 1750 4034 18156
intro 18157
dne 18158
mp 1748 18153 18159
intro 18160
mp 1703 4034 4034
intro 18162
intro 18163
mp 1750 4034 18164
intro 18165
dne 18166
mp 1703 18161 18167
intro 18168
mp 1751 18169 4034
mp 17841 4034 18170
intro 18171
gen 18172
mp 1753 4034 18173
intro 18174
dne 18175
mp 17839 4034 18176
intro 18177
gen 18178
mp 1756 4034 18179
intro 18180
dne 18181
mp 17836 4034 18182
intro 18183
gen 18184
mp 1759 4034 18185
intro 18186
dne 18187
mp 17835 4034 18188
intro 18189
gen 18190
mp 1762 17834 18191
intro 18192
dne 18193
intro 18194
intro 18195
intro 18196
intro 18197
intro 18198
gen 18199
gen 18200
gen 18201
gen 18202
gen 18203
gen 18204
gen 18205
mp 2003 17824 18206
intro 18207
= 410 3213
imp 18209 89
all 18210
imp 18211 89
+ 3218 127
= 17 18213
imp 18214 89
all 18215
imp 18216 89
imp 18217 89
imp 18212 18218
imp 18219 89
imp 18220 89
imp 14027 18221
imp 18222 89
imp 18223 89
imp 326 18224
imp 18225 89
imp 18226 89
all 18227
imp 18228 89
imp 18229 89
all 18230
imp 18231 89
imp 14039 104
imp 18232 18233
all 18234
all 18235
imp 1990 18236
all 18237
imp 1890 104
imp 1831 18239
all 18240
all 18241
ind 1990
spec 1892 5 4034
mp 1831 18244 4034
subst 512 51 1 14015 18245
intro 18246
intro 18247
gen 18248
gen 18249
mp 18242 18243 18250
= 17 1139
imp 18252 89
imp 475 18253
imp 18254 89
imp 18255 89
all 18256
= 169 275
imp 18258 89
all 18259
imp 18260 89
imp 18261 366
all 18262
all 18263
imp 4498 89
imp 18264 18265
imp 18266 89
imp 18267 89
imp 326 18268
imp 18269 89
imp 18270 89
all 18271
imp 18272 89
imp 18273 89
all 18274
imp 18275 89
= 5 1386
imp 18277 89
imp 13185 18278
imp 18279 89
imp 18280 89
all 18281
imp 18282 89
imp 18276 18283
spec 1961 17 4034
spec 18284 5 18285
mp 18232 18286 4034
= 17 1386
imp 18288 89
imp 13185 18289
imp 18290 89
imp 18291 89
all 18292
= 410 4485
imp 18294 89
all 18295
imp 18296 89
+ 4490 127
= 17 18298
imp 18299 89
all 18300
imp 18301 89
imp 18302 89
imp 18297 18303
imp 18304 89
imp 18305 89
imp 18264 18306
imp 18307 89
imp 18308 89
imp 326 18309
imp 18310 89
imp 18311 89
all 18312
imp 18313 89
imp 18314 89
all 18315
imp 18316 89
imp 5822 366
all 18318
all 18319
= 273 5060
imp 18321 89
all 18322
imp 18323 89
+ 5065 112
= 17 18325
imp 18326 89
all 18327
imp 18328 89
imp 18329 89
imp 18324 18330
imp 18331 89
imp 18332 89
imp 18320 18333
imp 18334 89
imp 18335 89
imp 326 18336
imp 18337 89
imp 18338 89
all 18339
imp 18340 89
imp 18341 89
all 18342
imp 18343 89
= 5 14194
imp 18345 89
imp 13130 18346
imp 18347 89
imp 18348 89
all 18349
imp 18350 89
imp 18344 18351
spec 1961 112 4034
spec 18352 5 18353
mp 18317 18354 4034
= 15339 1
mp 18288 4034 4034
intro 18357
intro 18358
mp 18290 4034 18359
intro 18360
dne 18361
subst 11828 17 1386 18362 11830
= 15339 14194
imp 13130 512
imp 987 18365
imp 13500 104
imp 2364 18367
all 18368
spec 18369 5 4034
spec 18366 1 18370
= 112 1383
imp 18372 89
imp 1021 18373
mp 1021 4034 4034
intro 18375
intro 18376
mp 18374 4034 18377
intro 18378
dne 18379
mp 1021 18371 18380
mp 13185 4034 4034
intro 18382
intro 18383
mp 18290 4034 18384
intro 18385
dne 18386
mp 13185 18381 18387
refl 1383
law 18389
subst 18364 5 1 18388 18390
subst 18356 1386 17 18363 18391
mp 18372 4034 4034
intro 18393
intro 18394
mp 18374 4034 18395
intro 18396
dne 18397
subst 13222 1383 17 18392 18398
mp 11805 4034 18399
intro 18400
gen 18401
mp 18293 18355 18402
intro 18403
dne 18404
mp 37 4034 18405
intro 18406
gen 18407
mp 18257 18287 18408
intro 18409
dne 18410
intro 18411
intro 18412
gen 18413
gen 18414
intro 18415
gen 18416
mp 18238 18251 18417
mp 1991 18208 18418
intro 18419
imp 18257 89
= 112 1386
imp 18422 89
imp 13185 18423
imp 18424 89
imp 18425 89
all 18426
imp 18427 89
s 15339
= 7 18429
imp 18430 89
all 18431
imp 18432 89
* 1 18429
+ 18434 5
= 112 18435
imp 18436 89
all 18437
imp 18438 89
imp 18439 89
imp 18433 18440
imp 18441 89
imp 18442 89
all 18443
= 263 339
imp 18445 89
all 18446
imp 18447 89
imp 18448 89
imp 337 18449
imp 18450 89
imp 18451 89
all 18452
imp 18453 89
all 18454
spec 1171 5 4034
spec 18455 1 18456
spec 1169 112 18457
= 127 14194
imp 18459 89
imp 13130 18460
imp 18461 89
imp 18462 89
all 18463
imp 18464 89
spec 18463 1 4034
= 127 319
imp 18467 89
all 18468
imp 18469 89
imp 18470 89
imp 318 18471
imp 18472 89
= 447 339
imp 18474 89
all 18475
imp 18476 89
imp 18477 89
imp 337 18478
imp 18479 89
= 447 358
imp 18481 89
all 18482
imp 18483 89
imp 18484 89
imp 356 18485
imp 18486 89
imp 18480 18487
imp 443 18488
all 18489
all 18490
= 169 450
imp 18492 89
all 18493
imp 18494 89
+ 455 17
= 127 18496
imp 18497 89
all 18498
imp 18499 89
imp 18500 89
imp 18495 18501
imp 18502 89
imp 18503 89
imp 18491 18504
imp 18505 89
imp 18506 89
imp 18473 18507
imp 18508 89
imp 18509 89
all 18510
imp 18511 89
spec 13183 17 4034
= 314 6107
imp 18514 89
all 18515
imp 18516 89
+ 6112 51
= 112 18518
imp 18519 89
all 18520
imp 18521 89
imp 18522 89
imp 18517 18523
imp 18524 89
* 350 127
s 18526
= 349 18527
imp 18528 89
all 18529
imp 18530 89
* 1 18527
+ 18532 347
= 263 18533
imp 18534 89
all 18535
imp 18536 89
imp 18537 89
imp 18531 18538
imp 18539 89
imp 1559 18540
imp 1921 18541
all 18542
all 18543
imp 18544 18443
imp 18545 89
imp 18546 89
imp 18525 18547
imp 18548 89
spec 18510 5 4034
mp 18525 4034 4034
= 7 1219
imp 18552 89
all 18553
imp 18554 89
+ 6617 5
= 447 18556
imp 18557 89
all 18558
imp 18559 89
imp 18560 89
imp 18555 18561
imp 18562 89
+ 18048 1
= 18564 6627
imp 18565 89
all 18566
imp 18567 89
+ 6632 18047
= 447 18569
imp 18570 89
all 18571
imp 18572 89
imp 18573 89
imp 18568 18574
imp 18575 89
imp 18563 18576
imp 11607 18577
* 350 447
s 18579
= 349 18580
imp 18581 89
all 18582
imp 18583 89
* 1 18580
+ 18585 347
= 525 18586
imp 18587 89
all 18588
imp 18589 89
imp 18590 89
imp 18584 18591
imp 18592 89
imp 1346 18593
imp 5822 18594
all 18595
spec 18596 5 4034
spec 18578 1 18597
= 9892 526
imp 18599 89
all 18600
imp 18601 89
= 304 5
imp 18603 89
all 18604
imp 18605 89
= 273 5
imp 18607 89
all 18608
imp 18609 89
imp 18606 18610
imp 11575 18611
imp 108 6534
imp 10413 18613
all 18614
spec 125 6 4034
spec 18615 447 18616
spec 18612 448 18617
mp 1921 18618 4034
spec 102 447 4034
mp 18602 18619 18620
mp 14024 18598 18621
mp 1559 18622 4034
intro 18623
intro 18624
gen 18625
gen 18626
mp 18544 4034 18627
mp 18442 18628 4034
intro 18629
mp 18546 18551 18630
intro 18631
mp 18549 18550 18632
intro 18633
mp 18512 18513 18634
intro 18635
mp 13185 4034 18636
+ 1926 1
* 2187 17
s 18639
= 18638 18640
imp 18641 89
all 18642
imp 18643 89
* 1 18640
+ 18645 1925
= 112 18646
imp 18647 89
all 18648
imp 18649 89
imp 18650 89
imp 18644 18651
imp 18652 89
= 410 18640
imp 18654 89
all 18655
imp 18656 89
+ 18645 127
= 112 18658
imp 18659 89
all 18660
imp 18661 89
imp 18662 89
imp 18657 18663
imp 18664 89
* 4483 112
s 18666
= 371 18667
imp 18668 89
all 18669
imp 18670 89
* 1 18667
+ 18672 263
= 127 18673
imp 18674 89
all 18675
imp 18676 89
imp 18677 89
imp 18671 18678
imp 18679 89
= 7 18667
imp 18681 89
all 18682
imp 18683 89
+ 18672 5
= 127 18685
imp 18686 89
all 18687
imp 18688 89
imp 18689 89
imp 18684 18690
imp 18691 89
imp 18692 13222
imp 18680 18693
* 5058 127
s 18695
= 169 18696
imp 18697 89
all 18698
imp 18699 89
* 1 18696
+ 18701 17
= 263 18702
imp 18703 89
all 18704
imp 18705 89
imp 18706 89
imp 18700 18707
imp 18708 89
= 7 18696
imp 18710 89
all 18711
imp 18712 89
+ 18701 5
= 263 18714
imp 18715 89
all 18716
imp 18717 89
imp 18718 89
imp 18713 18719
imp 18720 89
imp 18721 104
imp 18709 18722
all 18723
imp 18563 104
imp 6625 18725
all 18726
all 18727
= 525 265
imp 18729 89
all 18730
imp 18731 89
imp 18732 89
imp 262 18733
imp 18734 89
= 525 1432
imp 18736 89
all 18737
imp 18738 89
imp 18739 89
imp 1431 18740
imp 18741 89
imp 18742 104
imp 18735 18743
all 18744
all 18745
all 18746
spec 1445 17 4034
spec 18747 5 18748
spec 18728 409 18749
spec 18724 112 18750
spec 18694 1386 18751
mp 18665 18752 4034
= 371 370
imp 18754 89
all 18755
imp 18756 89
= 10148 448
imp 18758 89
all 18759
imp 18760 89
s 15342
= 7 18762
imp 18763 89
all 18764
imp 18765 89
* 1 18762
+ 18767 5
= 127 18768
imp 18769 89
all 18770
imp 18771 89
imp 18772 89
imp 18766 18773
imp 18774 89
+ 450 1
= 18776 18667
imp 18777 89
all 18778
imp 18779 89
+ 18672 449
= 127 18781
imp 18782 89
all 18783
imp 18784 89
imp 18785 89
imp 18780 18786
imp 18787 89
imp 18775 18788
imp 18761 18789
imp 14024 18541
all 18791
spec 18792 127 4034
spec 18790 1 18793
spec 92 409 4034
mp 18757 18794 18795
mp 18442 18796 4034
mp 18653 18753 18797
mp 18422 18637 18798
intro 18799
mp 18425 18466 18800
intro 18801
mp 18465 4034 18802
intro 18803
gen 18804
mp 18444 18458 18805
intro 18806
dne 18807
intro 18808
mp 1905 4034 4034
intro 18810
intro 18811
mp 1907 4034 18812
intro 18813
dne 18814
mp 1905 18809 18815
intro 18816
mp 1591 4034 4034
intro 18818
intro 18819
mp 1907 4034 18820
intro 18821
dne 18822
mp 1591 18817 18823
intro 18824
mp 1908 4034 4034
intro 18826
intro 18827
mp 1910 4034 18828
intro 18829
dne 18830
mp 1908 18825 18831
intro 18832
mp 326 4034 4034
intro 18834
intro 18835
mp 1910 4034 18836
intro 18837
dne 18838
mp 326 18833 18839
intro 18840
mp 1911 18841 4034
mp 18428 4034 18842
intro 18843
gen 18844
mp 1913 4034 18845
intro 18846
dne 18847
mp 18421 4034 18848
intro 18849
gen 18850
mp 1916 4034 18851
intro 18852
dne 18853
intro 18854
gen 18855
gen 18856
mp 1962 18420 18857
intro 18858
= 5 51
= 17 51
= 410 6107
imp 18862 89
all 18863
imp 18864 89
+ 6112 127
= 112 18866
imp 18867 89
all 18868
imp 18869 89
imp 18870 89
imp 18865 18871
imp 18872 89
imp 6120 10539
imp 18873 18874
= 169 6069
imp 18876 89
all 18877
imp 18878 89
+ 6074 17
= 127 18880
imp 18881 89
all 18882
imp 18883 89
imp 18884 89
imp 18879 18885
imp 18886 89
= 7 6069
imp 18888 89
all 18889
imp 18890 89
+ 6074 5
= 127 18892
imp 18893 89
all 18894
imp 18895 89
imp 18896 89
imp 18891 18897
imp 18898 89
imp 18899 104
imp 18887 18900
all 18901
= 447 1432
imp 18903 89
all 18904
imp 18905 89
imp 18906 89
imp 1431 18907
imp 18908 89
imp 18909 104
imp 6035 18910
all 18911
all 18912
all 18913
spec 1445 5 4034
spec 18914 1 18915
spec 1443 0 18916
spec 18902 17 18917
spec 18875 51 18918
mp 1878 18919 4034
mp 326 18920 4034
intro 18921
mp 1878 4034 4034
intro 18923
intro 18924
mp 1880 4034 18925
intro 18926
dne 18927
mp 1878 18922 18928
intro 18929
mp 1061 4034 4034
intro 18931
intro 18932
mp 1880 4034 18933
intro 18934
dne 18935
mp 1061 18930 18936
intro 18937
mp 1881 4034 4034
intro 18939
intro 18940
mp 1883 4034 18941
intro 18942
dne 18943
mp 1881 18938 18944
intro 18945
mp 1883 4034 18836
intro 18947
dne 18948
mp 326 18946 18949
intro 18950
mp 1884 18951 4034
mp 18861 4034 18952
intro 18953
gen 18954
mp 1886 4034 18955
intro 18956
dne 18957
mp 18860 4034 18958
intro 18959
gen 18960
mp 1889 4034 18961
intro 18962
dne 18963
intro 18964
gen 18965
mp 1893 18859 18966
intro 18967
imp 204 89
spec 1377 1 4034
spec 1376 5 18970
mp 18969 18971 4034
mp 186 4034 18972
intro 18973
dne 18974
intro 18975
gen 18976
gen 18977
mp 1866 18968 18978
intro 18979
imp 1058 1780
= 2 17
imp 18982 89
all 18983
imp 18984 89
= 1782 263
imp 987 1840
imp 18987 89
imp 18988 89
imp 18986 18989
imp 18990 89
imp 18991 89
all 18992
imp 18993 89
imp 18994 89
all 18995
imp 18996 89
imp 18997 89
all 18998
imp 18999 89
imp 19000 89
all 19001
imp 19002 89
imp 18985 19003
imp 19004 89
imp 18981 19005
imp 19006 89
* 55 51
= 19008 1
+ 0 5
= 19010 5
+ 0 17
= 19012 17
= 19008 5
= 273 0
imp 19015 89
all 19016
imp 19017 89
imp 19018 1780
= 2 112
imp 19020 89
all 19021
imp 19022 89
= 1782 447
imp 1666 1840
imp 19025 89
imp 19026 89
imp 19024 19027
imp 19028 89
imp 19029 89
all 19030
imp 19031 89
imp 19032 89
all 19033
imp 19034 89
imp 19035 89
all 19036
imp 19037 89
imp 19038 89
all 19039
imp 19040 89
imp 19023 19041
imp 19042 89
imp 19019 19043
imp 19044 89
imp 19014 19045
imp 1951 19046
imp 1073 19047
imp 1986 19048
imp 19013 19049
= 1782 112
= 410 0
imp 19052 89
all 19053
imp 19054 89
imp 19055 1780
= 2 127
imp 19057 89
all 19058
imp 19059 89
= 1782 525
imp 2340 1840
imp 19062 89
imp 19063 89
imp 19061 19064
imp 19065 89
imp 19066 89
all 19067
imp 19068 89
imp 19069 89
all 19070
imp 19071 89
imp 19072 89
all 19073
imp 19074 89
imp 19075 89
all 19076
imp 19077 89
imp 19060 19078
imp 19079 89
imp 19056 19080
imp 19081 89
imp 1833 19082
imp 475 19083
imp 1831 19084
imp 12880 19085
imp 19051 19086
all 19087
+ 0 127
= 19089 127
= 371 0
imp 19091 89
all 19092
imp 19093 89
imp 19094 1780
= 2 263
imp 19096 89
all 19097
imp 19098 89
= 1782 274
imp 2052 1840
imp 19101 89
imp 19102 89
imp 19100 19103
imp 19104 89
imp 19105 89
all 19106
imp 19107 89
imp 19108 89
all 19109
imp 19110 89
imp 19111 89
all 19112
imp 19113 89
imp 19114 89
all 19115
imp 19116 89
imp 19099 19117
imp 19118 89
imp 19095 19119
imp 19120 89
imp 1833 19121
imp 13185 19122
imp 1831 19123
imp 1807 19124
imp 19090 19125
all 19126
all 19127
= 10148 0
imp 19129 89
all 19130
imp 19131 89
imp 19132 1780
= 2 447
imp 19134 89
all 19135
imp 19136 89
= 1782 291
imp 10182 1840
imp 19139 89
imp 19140 89
imp 19138 19141
imp 19142 89
imp 19143 89
all 19144
imp 19145 89
imp 19146 89
all 19147
imp 19148 89
imp 19149 89
all 19150
imp 19151 89
imp 19152 89
all 19153
imp 19154 89
imp 19137 19155
imp 19156 89
imp 19133 19157
imp 19158 89
imp 1833 19159
imp 475 19160
imp 1831 19161
imp 987 19162
imp 18986 19163
all 19164
all 19165
all 19166
= 527 0
imp 19168 89
all 19169
imp 19170 89
imp 19171 1695
= 2 525
imp 19173 89
all 19174
imp 19175 89
= 1782 541
imp 1831 1743
imp 19178 89
imp 19179 89
imp 578 19180
imp 19181 89
imp 19182 89
imp 19177 19183
imp 19184 89
imp 19185 89
all 19186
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
imp 19176 19197
imp 19198 89
imp 19172 19199
imp 19200 89
imp 477 19201
imp 475 19202
imp 1831 19203
imp 1666 19204
imp 19024 19205
all 19206
all 19207
all 19208
all 19209
spec 13086 0 13087
spec 19210 51 19211
spec 19167 5 19212
spec 19128 1 19213
spec 19088 51 19214
spec 19050 1 19215
spec 3 5 4034
mp 19011 19216 19217
mp 1584 19218 4034
mp 1073 19219 4034
mp 1584 19220 4034
* 237 51
= 19222 1
= 19222 52
refl 19008
law 19225
subst 19224 55 1 17200 19226
subst 19223 52 1 13103 19227
mp 19009 19221 19228
mp 19007 4034 19229
intro 19230
gen 19231
mp 1627 12820 19232
intro 19233
dne 19234
gen 19235
mp 1862 18980 19236
intro 19237
spec 181 447 4034
= 9892 5
imp 19240 89
all 19241
imp 19242 89
= 6657 5
imp 19244 89
all 19245
imp 19246 89
imp 19243 19247
imp 9890 19248
= 2728 17
imp 19250 89
all 19251
imp 19252 89
= 2728 5
imp 19254 89
all 19255
imp 19256 89
imp 108 19257
imp 19253 19258
all 19259
spec 125 448 4034
spec 19260 263 19261
spec 19249 447 19262
mp 1694 19263 4034
mp 1701 19264 17833
mp 13015 19239 19265
intro 19266
dne 19267
intro 19268
mp 1696 4034 19269
+ 274 447
= 19271 291
imp 13500 11912
imp 19273 89
imp 19274 89
imp 2643 19275
imp 19276 89
imp 19277 89
imp 10182 19278
imp 19279 89
imp 19280 89
imp 19272 19281
imp 19282 89
imp 19283 89
all 19284
imp 19285 89
imp 19286 89
all 19287
imp 19288 89
imp 19289 89
all 19290
imp 19291 89
spec 1761 112 4034
+ 525 263
= 19294 274
= 527 2027
imp 19296 89
all 19297
imp 19298 89
+ 2032 525
= 17 19300
imp 19301 89
all 19302
imp 19303 89
imp 19304 89
imp 19299 19305
imp 19306 89
imp 19307 89
imp 2024 19308
imp 19309 89
imp 19310 89
imp 326 19311
imp 19312 89
imp 19313 89
all 19314
imp 19315 89
imp 19316 89
all 19317
imp 19318 89
imp 15619 89
imp 13130 19320
imp 19321 89
imp 19322 89
imp 2086 19323
imp 19324 89
imp 19325 89
imp 19319 19326
imp 19327 89
imp 19328 89
imp 19295 19329
imp 19330 89
imp 19331 89
all 19332
imp 19333 89
imp 19334 89
all 19335
imp 19336 89
spec 19290 17 4034
= 11346 525
= 10148 2061
imp 19340 89
all 19341
imp 19342 89
+ 2066 447
= 17 19344
imp 19345 89
all 19346
imp 19347 89
imp 19348 89
imp 19343 19349
imp 19350 89
imp 19351 89
imp 2059 19352
imp 19353 89
imp 19354 89
imp 326 19355
imp 19356 89
imp 19357 89
all 19358
imp 19359 89
imp 19360 89
all 19361
imp 19362 89
imp 15611 89
imp 13185 19364
imp 19365 89
imp 19366 89
imp 1666 19367
imp 19368 89
imp 19369 89
imp 19363 19370
imp 19371 89
imp 19372 89
imp 19339 19373
imp 19374 89
imp 19375 89
all 19376
imp 19377 89
spec 19335 5 4034
spec 19376 1 4034
mp 1631 4034 4034
mp 1666 4034 4034
mp 1690 4034 4034
mp 477 18114 4034
intro 19384
mp 480 19383 19385
intro 19386
mp 2278 19382 19387
intro 19388
mp 2281 19381 19389
intro 19390
mp 2284 19380 19391
intro 19392
mp 19378 19379 19393
intro 19394
mp 19337 19338 19395
intro 19396
mp 19292 19293 19397
intro 19398
intro 19399
mp 1764 19270 19400
intro 19401
intro 19402
intro 19403
intro 19404
intro 19405
intro 19406
gen 19407
gen 19408
gen 19409
gen 19410
gen 19411
gen 19412
gen 19413
mp 1779 19238 19414
intro 19415
imp 1917 89
all 19417
imp 19418 89
imp 1628 19419
all 19420
imp 1890 89
all 19422
imp 19423 89
ind 1628
spec 19422 51 4034
mp 1073 19426 4034
intro 19427
mp 19424 19425 19428
imp 14039 89
all 19430
imp 19431 89
spec 19430 58 4034
* 370 112
s 19434
+ 19435 1
= 19436 3213
imp 19437 89
all 19438
imp 19439 89
+ 3218 19434
= 17 19441
imp 19442 89
all 19443
imp 19444 89
imp 19445 89
imp 19440 19446
imp 19447 89
imp 19448 89
imp 14027 19449
imp 19450 89
imp 19451 89
imp 326 19452
imp 19453 89
imp 19454 89
all 19455
imp 19456 89
imp 19457 89
all 19458
imp 19459 89
imp 1951 19460
spec 1624 5 4034
spec 19461 1 19462
mp 1584 19463 4034
mp 1622 19433 19464
intro 19465
mp 19432 4034 19466
intro 19467
gen 19468
mp 1627 4034 19469
intro 19470
dne 19471
intro 19472
gen 19473
mp 19421 19429 19474
mp 1629 19416 19475
intro 19476
* 370 127
s 19478
+ 19479 1
= 19480 3213
imp 19481 89
all 19482
imp 19483 89
+ 3218 19478
= 17 19485
imp 19486 89
all 19487
imp 19488 89
imp 19489 89
imp 19484 19490
imp 19491 89
imp 19492 89
imp 14027 19493
imp 19494 89
imp 19495 89
imp 326 19496
imp 19497 89
imp 19498 89
all 19499
imp 19500 89
imp 19501 89
all 19502
imp 19503 89
* 448 263
s 19505
+ 19506 1
= 19507 4485
imp 19508 89
all 19509
imp 19510 89
+ 4490 19505
= 17 19512
imp 19513 89
all 19514
imp 19515 89
imp 19516 89
imp 19511 19517
imp 19518 89
imp 19519 89
imp 18264 19520
imp 19521 89
imp 19522 89
imp 326 19523
imp 19524 89
imp 19525 89
all 19526
imp 19527 89
imp 19528 89
all 19529
imp 19530 89
imp 18261 5836
all 19532
all 19533
imp 19534 89
imp 19519 19535
imp 19536 89
imp 19537 89
all 19538
imp 19539 89
imp 19540 89
all 19541
imp 5822 5868
all 19543
all 19544
imp 19545 89
imp 18332 19546
imp 19547 89
imp 19548 89
all 19549
imp 19550 89
imp 19551 89
all 19552
imp 19553 89
* 256 17
spec 1526 256 5905
spec 19554 19555 19556
* 526 447
s 19558
+ 19559 1
= 19560 5060
imp 19561 89
all 19562
imp 19563 89
+ 5065 19558
= 17 19565
imp 19566 89
all 19567
imp 19568 89
imp 19569 89
imp 19564 19570
imp 19571 89
imp 19572 89
imp 18320 19573
imp 19574 89
imp 19575 89
imp 326 19576
imp 19577 89
imp 19578 89
all 19579
imp 19580 89
imp 19581 89
all 19582
imp 19583 89
* 275 525
s 19585
+ 19586 1
= 19587 5850
imp 19588 89
all 19589
imp 19590 89
+ 5855 19585
= 17 19592
imp 19593 89
all 19594
imp 19595 89
imp 19596 89
imp 19591 19597
imp 19598 89
imp 19599 89
imp 11711 19600
imp 19601 89
imp 19602 89
imp 326 19603
imp 19604 89
imp 19605 89
all 19606
imp 19607 89
imp 19608 89
all 19609
imp 19610 89
= 112 319
imp 19612 89
all 19613
imp 19614 89
imp 19615 89
imp 318 19616
imp 19617 89
= 263 358
imp 19619 89
all 19620
imp 19621 89
imp 19622 89
imp 356 19623
imp 19624 89
imp 18451 19625
imp 5822 19626
all 19627
all 19628
= 112 19565
imp 19630 89
all 19631
imp 19632 89
imp 19633 89
imp 19564 19634
imp 19635 89
imp 19636 89
imp 19629 19637
imp 19638 89
imp 19639 89
imp 19618 19640
imp 19641 89
imp 19642 89
all 19643
imp 19644 89
spec 19609 5 4034
spec 19643 1 4034
= 314 6069
imp 19648 89
all 19649
imp 19650 89
+ 6074 51
= 127 19652
imp 19653 89
all 19654
imp 19655 89
imp 19656 89
imp 19651 19657
imp 19658 89
= 231 448
imp 19660 89
all 19661
imp 19662 89
imp 6086 6121
spec 19533 0 4034
spec 19664 51 19665
spec 235 263 4034
mp 19663 19666 19667
mp 19659 19668 4034
mp 326 4034 19669
= 5 525
imp 19671 89
* 350 263
s 19673
= 349 19674
imp 19675 89
all 19676
imp 19677 89
* 1 19674
+ 19679 347
= 447 19680
imp 19681 89
all 19682
imp 19683 89
imp 19684 89
imp 19678 19685
imp 19686 89
= 11698 275
imp 19688 89
all 19689
imp 19690 89
= 6487 1639
imp 19692 89
all 19693
imp 19694 89
= 7 6148
imp 19696 89
all 19697
imp 19698 89
+ 6153 5
= 525 19700
imp 19701 89
all 19702
imp 19703 89
imp 19704 89
imp 19699 19705
imp 19706 89
= 7 685
imp 19708 89
all 19709
imp 19710 89
+ 690 5
= 263 19712
imp 19713 89
all 19714
imp 19715 89
imp 19716 89
imp 19711 19717
imp 19718 89
imp 19707 19719
imp 19695 19720
imp 1512 5835
imp 5867 19722
all 19723
spec 19724 6 4034
spec 19721 58 19725
= 6487 6
imp 19727 89
all 19728
imp 19729 89
imp 18610 19730
spec 175 6 4034
spec 19731 525 19732
mp 443 19733 4034
mp 19691 19726 19734
= 273 291
imp 19736 89
all 19737
imp 19738 89
= 18564 6148
imp 19740 89
all 19741
imp 19742 89
+ 6153 18047
= 525 19744
imp 19745 89
all 19746
imp 19747 89
imp 19748 89
imp 19743 19749
imp 19750 89
imp 9998 19751
imp 19739 19752
* 350 525
s 19754
= 349 19755
imp 19756 89
all 19757
imp 19758 89
* 1 19755
+ 19760 347
= 274 19761
imp 19762 89
all 19763
imp 19764 89
imp 19765 89
imp 19759 19766
imp 19767 89
imp 1512 19768
imp 960 19769
all 19770
spec 19771 5 4034
spec 19753 1 19772
mp 443 19773 4034
all 19724
imp 2461 1545
all 19776
all 19777
= 273 1639
imp 19779 89
all 19780
imp 19781 89
imp 1439 9998
imp 19782 19783
imp 19778 19784
* 168 291
s 19786
= 7 19787
imp 19788 89
all 19789
imp 19790 89
* 1 19787
+ 19792 5
= 541 19793
imp 19794 89
all 19795
imp 19796 89
imp 19797 89
imp 19791 19798
imp 19799 89
imp 19800 1512
imp 2131 19801
all 19802
all 19803
imp 5835 1512
imp 5867 19805
imp 19804 19806
all 19807
* 168 541
s 19809
= 7 19810
imp 19811 89
all 19812
imp 19813 89
* 1 19810
+ 19815 5
= 309 19816
imp 19817 89
all 19818
imp 19819 89
imp 19820 89
imp 19814 19821
imp 19822 89
imp 19823 1544
imp 1331 19824
all 19825
all 19826
imp 1346 1544
imp 1552 19828
imp 19827 19829
all 19830
all 19831
* 168 309
s 19833
= 7 19834
imp 19835 89
all 19836
imp 19837 89
* 1 19834
+ 19839 5
= 528 19840
imp 19841 89
all 19842
imp 19843 89
imp 19844 89
imp 19838 19845
imp 19846 89
= 541 1339
imp 19848 89
all 19849
imp 19850 89
imp 19851 89
imp 1337 19852
imp 19853 89
imp 19847 19854
imp 1331 19855
all 19856
all 19857
= 274 1458
imp 19859 89
all 19860
imp 19861 89
imp 19862 89
imp 1456 19863
imp 19864 89
imp 19865 19800
imp 1552 19866
imp 19858 19867
all 19868
all 19869
all 19870
* 168 528
s 19872
= 7 19873
imp 19874 89
all 19875
imp 19876 89
* 1 19873
+ 19878 5
= 550 19879
imp 19880 89
all 19881
imp 19882 89
imp 19883 89
imp 19877 19884
imp 19885 89
imp 19886 1346
imp 1331 19887
all 19888
all 19889
imp 1559 19823
imp 1552 19891
imp 19890 19892
all 19893
all 19894
all 19895
all 19896
= 411 1537
imp 19898 89
all 19899
imp 19900 89
imp 19901 89
imp 1535 19902
imp 19903 89
imp 19904 1346
imp 1331 19905
all 19906
all 19907
= 528 1339
imp 19909 89
all 19910
imp 19911 89
imp 19912 89
imp 1337 19913
imp 19914 89
imp 1559 19915
imp 1552 19916
imp 19908 19917
all 19918
all 19919
all 19920
all 19921
all 19922
spec 1568 263 4034
spec 19923 127 19924
spec 19897 112 19925
spec 19871 17 19926
spec 19832 526 19927
spec 19808 5 19928
spec 19785 1 19929
mp 19775 19930 4034
mp 18261 19931 4034
mp 346 19932 4034
mp 5835 19774 19933
mp 19687 19735 19934
intro 19935
= 25 274
imp 19937 89
all 19938
imp 19939 89
imp 512 89
imp 19941 18610
imp 121 19942
spec 210 5 4034
spec 19943 525 19944
= 273 6
imp 19946 89
all 19947
imp 19948 89
imp 19949 121
spec 1104 5 4034
spec 19950 525 19951
mp 18261 19952 4034
mp 19940 19945 19953
mp 19672 19954 4034
mp 443 19936 19955
mp 365 4034 19956
intro 19957
* 6 17
s 19959
+ 19960 1
s 6
* 19962 127
s 19963
= 19961 19964
imp 19965 89
all 19966
imp 19967 89
* 1 19964
+ 19969 19959
= 263 19970
imp 19971 89
all 19972
imp 19973 89
imp 19974 89
imp 19968 19975
imp 19976 89
subst 12429 5 525 4034 12659
+ 1641 1
* 2465 127
s 19980
= 19979 19981
imp 19982 89
all 19983
imp 19984 89
* 1 19981
+ 19986 1640
= 263 19987
imp 19988 89
all 19989
imp 19990 89
imp 19991 89
imp 19985 19992
imp 19993 89
= 7 14200
imp 19995 89
all 19996
imp 19997 89
* 1 14200
+ 19999 5
= 127 20000
imp 20001 89
all 20002
imp 20003 89
imp 20004 89
imp 19998 20005
imp 20006 89
= 527 14200
imp 20008 89
all 20009
imp 20010 89
+ 19999 525
= 127 20012
imp 20013 89
all 20014
imp 20015 89
imp 20016 89
imp 20011 20017
imp 20018 89
= 6657 14227
imp 20020 89
all 20021
imp 20022 89
* 1 14227
+ 20024 274
= 263 20025
imp 20026 89
all 20027
imp 20028 89
imp 20029 89
imp 20023 20030
imp 20031 89
= 7 14227
imp 20033 89
all 20034
imp 20035 89
+ 20024 5
= 263 20037
imp 20038 89
all 20039
imp 20040 89
imp 20041 89
imp 20036 20042
imp 20043 89
imp 20044 17904
imp 20032 20045
= 169 14254
imp 20047 89
all 20048
imp 20049 89
* 1 14254
+ 20051 17
= 447 20052
imp 20053 89
all 20054
imp 20055 89
imp 20056 89
imp 20050 20057
imp 20058 89
= 7 14254
imp 20060 89
all 20061
imp 20062 89
+ 20051 5
= 447 20064
imp 20065 89
all 20066
imp 20067 89
imp 20068 89
imp 20063 20069
imp 20070 89
imp 20071 104
imp 20059 20072
all 20073
imp 9998 104
imp 6146 20075
all 20076
all 20077
= 274 265
imp 20079 89
all 20080
imp 20081 89
imp 20082 89
imp 262 20083
imp 20084 89
= 274 1432
imp 20086 89
all 20087
imp 20088 89
imp 20089 89
imp 1431 20090
imp 20091 89
imp 20092 104
imp 20085 20093
all 20094
all 20095
all 20096
spec 1445 112 4034
spec 20097 17 20098
spec 20078 525 20099
spec 20074 447 20100
spec 20046 1 20101
* 275 263
s 20103
= 527 20104
imp 20105 89
all 20106
imp 20107 89
* 1 20104
+ 20109 525
= 447 20110
imp 20111 89
all 20112
imp 20113 89
imp 20114 89
imp 20108 20115
imp 20116 89
* 1639 447
s 20118
= 7 20119
imp 20120 89
all 20121
imp 20122 89
* 1 20119
+ 20124 5
= 525 20125
imp 20126 89
all 20127
imp 20128 89
imp 20129 89
imp 20123 20130
imp 20131 89
imp 20132 20044
imp 7178 20133
spec 19724 525 4034
spec 20134 447 20135
mp 7174 20136 7213
mp 20117 20137 4034
mp 20019 20102 20138
= 169 1260
imp 20140 89
all 20141
imp 20142 89
* 1 1260
+ 20144 17
= 263 20145
imp 20146 89
all 20147
imp 20148 89
imp 20149 89
imp 20143 20150
imp 20151 89
subst 20152 5 525 4034 4034
mp 20007 20139 20153
subst 19994 447 1 20154 4034
subst 19977 525 5 19978 20155
mp 365 4034 20156
intro 20157
mp 19672 19958 20158
intro 20159
dne 20160
intro 20161
intro 20162
gen 20163
gen 20164
mp 18264 4034 20165
mp 19519 20166 4034
intro 20167
mp 19522 19670 20168
intro 20169
mp 19525 19647 20170
intro 20171
mp 19645 19646 20172
intro 20173
intro 20174
mp 19534 4034 4034
intro 20176
intro 20177
mp 19536 4034 20178
intro 20179
dne 20180
mp 19534 20175 20181
intro 20182
mp 19519 4034 4034
intro 20184
intro 20185
mp 19536 4034 20186
intro 20187
dne 20188
mp 19519 20183 20189
intro 20190
mp 19537 20191 4034
mp 19611 4034 20192
intro 20193
gen 20194
mp 19539 4034 20195
intro 20196
dne 20197
mp 19584 4034 20198
intro 20199
gen 20200
mp 19542 19557 20201
intro 20202
dne 20203
intro 20204
mp 1493 4034 4034
intro 20206
intro 20207
mp 1574 4034 20208
intro 20209
dne 20210
mp 1493 20205 20211
intro 20212
mp 1572 4034 4034
intro 20214
intro 20215
mp 1574 4034 20216
intro 20217
dne 20218
mp 1572 20213 20219
intro 20220
mp 1575 4034 4034
intro 20222
intro 20223
mp 1577 4034 20224
intro 20225
dne 20226
mp 1575 20221 20227
intro 20228
mp 1577 4034 18836
intro 20230
dne 20231
mp 326 20229 20232
intro 20233
mp 1578 20234 4034
mp 19531 4034 20235
intro 20236
gen 20237
mp 1580 4034 20238
intro 20239
dne 20240
mp 19504 4034 20241
intro 20242
gen 20243
mp 1583 4034 20244
intro 20245
dne 20246
intro 20247
gen 20248
gen 20249
mp 1625 19477 20250
intro 20251
= 7 6174
imp 20253 89
all 20254
imp 20255 89
+ 6179 5
= 274 20257
imp 20258 89
all 20259
imp 20260 89
imp 20261 89
imp 20256 20262
imp 20263 89
imp 20264 89
all 20265
imp 1544 89
all 20267
imp 20268 89
= 541 339
imp 20270 89
all 20271
imp 20272 89
imp 20273 89
imp 337 20274
imp 20275 89
imp 20276 89
all 20277
imp 20278 89
all 20279
spec 1171 447 4034
spec 20280 263 20281
spec 20269 5 20282
* 409 274
s 20284
= 7 20285
imp 20286 89
all 20287
imp 20288 89
* 1 20285
+ 20290 5
= 291 20291
imp 20292 89
all 20293
imp 20294 89
imp 20295 89
imp 20289 20296
imp 20297 89
* 409 447
s 20299
= 169 20300
imp 20301 89
all 20302
imp 20303 89
* 1 20300
+ 20305 17
= 525 20306
imp 20307 89
all 20308
imp 20309 89
imp 20310 89
imp 20304 20311
imp 20312 89
= 7 20300
imp 20314 89
all 20315
imp 20316 89
+ 20305 5
= 525 20318
imp 20319 89
all 20320
imp 20321 89
imp 20322 89
imp 20317 20323
imp 20324 89
imp 20325 104
imp 20313 20326
* 370 525
s 20328
= 169 20329
imp 20330 89
all 20331
imp 20332 89
* 1 20329
+ 20334 17
= 274 20335
imp 20336 89
all 20337
imp 20338 89
imp 20339 89
imp 20333 20340
imp 20341 89
= 7 20329
imp 20343 89
all 20344
imp 20345 89
+ 20334 5
= 274 20347
imp 20348 89
all 20349
imp 20350 89
imp 20351 89
imp 20346 20352
imp 20353 89
imp 20354 104
imp 20342 20355
all 20356
* 256 274
s 20358
= 169 20359
imp 20360 89
all 20361
imp 20362 89
* 1 20359
+ 20364 17
= 291 20365
imp 20366 89
all 20367
imp 20368 89
imp 20369 89
imp 20363 20370
imp 20371 89
= 7 20359
imp 20373 89
all 20374
imp 20375 89
+ 20364 5
= 291 20377
imp 20378 89
all 20379
imp 20380 89
imp 20381 89
imp 20376 20382
imp 20383 89
imp 20384 104
imp 20372 20385
all 20386
all 20387
= 541 265
imp 20389 89
all 20390
imp 20391 89
imp 20392 89
imp 262 20393
imp 20394 89
= 541 1432
imp 20396 89
all 20397
imp 20398 89
imp 20399 89
imp 1431 20400
imp 20401 89
imp 20402 104
imp 20395 20403
all 20404
all 20405
all 20406
spec 1445 263 4034
spec 20407 127 20408
spec 20388 17 20409
spec 20357 1 20410
spec 20327 5 20411
imp 20298 20325
imp 2125 20413
imp 1497 19801
all 20415
spec 20416 17 4034
spec 20414 1 20417
mp 2455 20418 4034
mp 20264 20419 4034
mp 18563 20412 20420
mp 6625 20421 4034
subst 20298 1 5 20422 4034
mp 6187 4034 20423
intro 20424
gen 20425
mp 20266 20283 20426
intro 20427
dne 20428
intro 20429
intro 20430
intro 20431
gen 20432
gen 20433
gen 20434
gen 20435
gen 20436
gen 20437
gen 20438
mp 1569 20252 20439
intro 20440
imp 1199 1120
imp 1081 20442
all 20443
+ 263 17
+ 20445 1
= 20446 5
imp 20447 89
all 20448
imp 20449 89
imp 20450 89
imp 20444 20451
imp 20452 89
imp 20453 89
imp 1081 20454
imp 20455 89
imp 20456 89
all 20457
+ 2315 1
= 20459 5
imp 20460 89
all 20461
imp 20462 89
imp 20463 89
imp 1123 20464
imp 20465 89
imp 20466 89
imp 1081 20467
imp 20468 89
imp 20469 89
all 20470
imp 20471 89
spec 1133 113 4034
spec 20472 5 20473
imp 1544 346
imp 1921 20475
all 20476
all 20477
imp 20478 89
imp 1974 20479
imp 20480 89
imp 20481 89
all 20482
imp 20483 89
imp 20484 89
all 20485
imp 20486 89
imp 1512 1465
imp 1497 20488
all 20489
all 20490
imp 20491 89
all 20492
= 2613 5
imp 20494 89
all 20495
imp 20496 89
imp 11822 1120
imp 1081 20498
all 20499
= 1697 5
imp 20501 89
all 20502
imp 20503 89
imp 1544 1465
imp 1921 20505
all 20506
all 20507
imp 20508 89
all 20509
imp 20510 89
imp 20504 20511
imp 20500 20512
imp 1081 20513
imp 19800 1465
imp 1331 20515
all 20516
all 20517
imp 20518 89
all 20519
imp 20520 89
imp 19243 20521
imp 1123 20522
imp 1081 20523
all 20524
= 309 1339
imp 20526 89
all 20527
imp 20528 89
imp 20529 89
imp 1337 20530
imp 20531 89
imp 20532 1465
imp 1331 20533
all 20534
all 20535
imp 20536 89
all 20537
imp 20538 89
imp 18606 20539
imp 1123 20540
imp 1081 20541
all 20542
all 20543
spec 1478 127 4034
spec 20544 112 20545
spec 20525 17 20546
spec 20514 1 20547
mp 1081 20548 4034
mp 20444 20549 4034
= 2613 20445
imp 20551 89
all 20552
imp 20553 89
= 1697 2315
imp 20555 89
all 20556
imp 20557 89
imp 20463 20504
imp 20558 20559
= 9892 17
imp 20561 89
all 20562
imp 20563 89
imp 108 19243
imp 20564 20565
all 20566
spec 125 127 4034
spec 20567 15497 20568
spec 20560 1 20569
= 15497 15497
spec 20552 5 4034
refl 15497
law 20573
mp 20571 20572 20574
intro 20575
mp 20554 20570 20576
mp 20450 20577 4034
mp 20497 20550 20578
imp 19800 346
imp 443 20580
all 20581
all 20582
imp 20583 89
imp 4691 20584
imp 20585 89
imp 20586 89
all 20587
imp 20588 89
imp 20589 89
all 20590
imp 20591 89
= 410 19435
imp 20593 89
all 20594
imp 20595 89
* 1 19435
+ 20597 127
= 5 20598
imp 20599 89
all 20600
imp 20601 89
imp 20602 89
imp 20596 20603
imp 20604 89
= 127 5828
imp 20606 89
all 20607
imp 20608 89
imp 20609 89
imp 5826 20610
imp 20611 89
= 112 5828
imp 20613 89
all 20614
imp 20615 89
imp 20616 89
imp 5826 20617
imp 20618 89
imp 20612 20619
imp 1921 20620
all 20621
all 20622
imp 20623 89
imp 20605 20624
imp 20625 89
imp 20626 89
all 20627
imp 11822 1251
imp 1081 20629
all 20630
= 8 447
imp 20632 89
all 20633
imp 20634 89
imp 20635 1317
imp 1081 20636
all 20637
* 448 127
s 20639
= 169 20640
imp 20641 89
all 20642
imp 20643 89
* 1 20640
+ 20645 17
= 5 20646
imp 20647 89
all 20648
imp 20649 89
imp 20650 89
imp 20644 20651
imp 20652 89
= 263 1339
imp 20654 89
all 20655
imp 20656 89
imp 20657 89
imp 1337 20658
imp 20659 89
imp 20660 1353
imp 443 20661
all 20662
all 20663
imp 20664 89
imp 20653 20665
imp 20666 89
imp 20667 89
all 20668
imp 20669 89
imp 1116 20670
imp 20638 20671
imp 1313 20672
imp 1116 1203
imp 1081 20674
all 20675
= 5 6618
imp 20677 89
all 20678
imp 20679 89
imp 20680 89
imp 6616 20681
imp 20682 89
= 447 1505
imp 20684 89
all 20685
imp 20686 89
imp 20687 89
imp 1503 20688
imp 20689 89
= 112 1505
imp 20691 89
all 20692
imp 20693 89
imp 20694 89
imp 1503 20695
imp 20696 89
imp 20690 20697
imp 1331 20698
all 20699
all 20700
imp 20701 89
imp 20683 20702
imp 20703 89
imp 20704 89
all 20705
imp 20706 89
imp 1199 20707
imp 20676 20708
imp 1195 20709
all 20710
spec 1369 1 4034
spec 1368 5 20712
spec 20711 112 20713
spec 20673 17 20714
mp 1077 20715 4034
mp 20631 20716 4034
= 20459 17
imp 20718 89
all 20719
imp 20720 89
= 113 2315
imp 20722 89
all 20723
imp 20724 89
= 128 11978
imp 20726 89
all 20727
imp 20728 89
+ 11978 1
= 20730 5
imp 20731 89
all 20732
imp 20733 89
imp 20734 1450
imp 20729 20735
= 2613 17
imp 20737 89
all 20738
imp 20739 89
imp 108 20497
imp 20740 20741
all 20742
spec 125 17 4034
spec 20743 20445 20744
spec 20736 5 20745
+ 17 263
= 20747 20445
spec 20723 263 4034
+ 1 112
= 113 20750
spec 15 17 4034
spec 20751 263 20752
mp 20748 20749 20753
intro 20754
mp 20725 20746 20755
mp 20721 20756 4034
mp 117 20717 20757
= 10148 996
imp 20759 89
all 20760
imp 20761 89
+ 1001 447
= 17 20763
imp 20764 89
all 20765
imp 20766 89
imp 20767 89
imp 20762 20768
imp 20769 89
imp 19823 346
imp 991 20771
all 20772
all 20773
imp 20774 89
imp 20770 20775
imp 20776 89
imp 20777 89
all 20778
imp 20779 89
imp 20780 89
all 20781
imp 20782 89
spec 20781 1 4034
imp 1544 20619
imp 1921 20785
all 20786
all 20787
imp 20788 89
imp 20605 20789
imp 20790 89
spec 20587 17 4034
mp 20605 4034 4034
= 263 9991
imp 20794 89
all 20795
imp 20796 89
imp 20797 89
imp 9990 20798
imp 20799 89
= 127 9991
imp 20801 89
all 20802
imp 20803 89
imp 20804 89
imp 9990 20805
imp 20806 89
imp 20800 20807
imp 11575 20808
= 263 1505
imp 20810 89
all 20811
imp 20812 89
imp 20813 89
imp 1503 20814
imp 20815 89
imp 20690 20816
imp 991 20817
all 20818
spec 20819 5 4034
spec 20809 1 20820
mp 1921 20821 4034
* 256 291
s 20823
= 7 20824
imp 20825 89
all 20826
imp 20827 89
* 1 20824
+ 20829 5
= 541 20830
imp 20831 89
all 20832
imp 20833 89
imp 20834 89
imp 20828 20835
imp 20836 89
imp 20837 20800
imp 11575 20838
imp 19823 20690
imp 991 20840
all 20841
spec 20842 5 4034
spec 20839 1 20843
mp 1921 20844 4034
mp 1544 20845 4034
mp 20612 20822 20846
intro 20847
intro 20848
gen 20849
gen 20850
mp 20788 20793 20851
intro 20852
mp 20791 20792 20853
intro 20854
mp 20589 20784 20855
intro 20856
intro 20857
mp 20623 4034 4034
intro 20859
intro 20860
mp 20625 4034 20861
intro 20862
dne 20863
mp 20623 20858 20864
intro 20865
intro 20793
intro 20867
mp 20625 4034 20868
intro 20869
dne 20870
mp 20605 20866 20871
intro 20872
mp 20626 20873 4034
mp 20783 4034 20874
intro 20875
gen 20876
mp 20628 20758 20877
intro 20878
dne 20879
mp 20592 4034 20880
intro 20881
gen 20882
mp 20493 20579 20883
intro 20884
dne 20885
intro 20886
mp 20450 4034 4034
intro 20888
intro 20889
mp 20452 4034 20890
intro 20891
dne 20892
mp 20450 20887 20893
intro 20894
mp 20444 4034 4034
intro 20896
intro 20897
mp 20452 4034 20898
intro 20899
dne 20900
mp 20444 20895 20901
intro 20902
mp 20453 4034 4034
intro 20904
intro 20905
mp 20455 4034 20906
intro 20907
dne 20908
mp 20453 20903 20909
intro 20910
mp 1081 4034 4034
intro 20912
intro 20913
mp 20455 4034 20914
intro 20915
dne 20916
mp 1081 20911 20917
intro 20918
mp 20456 20919 4034
mp 20487 4034 20920
intro 20921
gen 20922
mp 20458 20474 20923
intro 20924
dne 20925
gen 20926
gen 20927
gen 20928
gen 20929
mp 1529 20441 20930
intro 20931
= 169 127
imp 20933 89
all 20934
imp 20935 89
imp 1512 20619
imp 20936 20937
all 20938
all 20939
imp 20940 89
all 20941
imp 20942 89
imp 1116 20943
all 20944
spec 20944 5 4034
spec 92 5 4034
mp 12829 20946 20947
intro 20948
= 169 409
imp 20950 89
all 20951
imp 20952 89
imp 20953 20937
all 20954
all 20955
imp 20956 89
all 20957
imp 20958 89
imp 1258 20959
imp 20944 20960
all 20961
imp 1058 1466
all 20963
all 20964
imp 20965 89
all 20966
imp 20967 89
imp 18985 20968
ind 20944
= 0 339
imp 20971 89
all 20972
imp 20973 89
imp 20974 89
imp 337 20975
imp 20976 89
imp 5835 20977
imp 1058 20978
all 20979
all 20980
spec 20966 0 4034
spec 181 5 4034
imp 97 18610
imp 19018 20984
spec 18615 0 18616
spec 20985 5 20986
mp 1058 20987 4034
spec 97 5 4034
mp 18985 20988 20989
mp 12824 20983 20990
intro 20991
dne 20992
intro 20993
intro 20994
gen 20995
gen 20996
mp 20981 20982 20997
intro 20998
intro 20999
mp 20969 20970 21000
mp 1116 4034 4034
= 169 370
imp 21003 89
all 21004
imp 21005 89
imp 1544 1353
imp 21006 21007
all 21008
all 21009
imp 21010 89
all 21011
imp 21012 89
imp 19800 20697
imp 1588 21014
all 21015
all 21016
imp 21017 89
all 21018
imp 21019 89
= 5 6225
imp 21021 89
all 21022
imp 21023 89
imp 21024 89
imp 6223 21025
imp 21026 89
imp 20816 20697
imp 1497 21028
all 21029
all 21030
imp 21031 89
imp 21027 21032
imp 21033 89
imp 21034 89
all 21035
= 231 263
imp 21037 89
all 21038
imp 21039 89
= 59 447
imp 21041 89
all 21042
imp 21043 89
imp 11822 21044
imp 1081 21045
all 21046
= 5 6326
imp 21048 89
all 21049
imp 21050 89
imp 21051 89
imp 6324 21052
imp 21053 89
= 447 1537
imp 21055 89
all 21056
imp 21057 89
imp 21058 89
imp 1535 21059
imp 21060 89
= 112 1537
imp 21062 89
all 21063
imp 21064 89
imp 21065 89
imp 1535 21066
imp 21067 89
imp 21061 21068
imp 1921 21069
all 21070
all 21071
imp 21072 89
imp 21054 21073
imp 21074 89
imp 21075 89
all 21076
imp 21077 89
imp 11822 21078
imp 21047 21079
imp 21040 21080
= 231 447
imp 21082 89
all 21083
imp 21084 89
= 59 525
imp 21086 89
all 21087
imp 21088 89
imp 1116 21089
imp 1081 21090
all 21091
= 5 6180
imp 21093 89
all 21094
imp 21095 89
imp 21096 89
imp 6178 21097
imp 21098 89
= 525 19793
imp 21100 89
all 21101
imp 21102 89
imp 21103 89
imp 19791 21104
imp 21105 89
= 112 19793
imp 21107 89
all 21108
imp 21109 89
imp 21110 89
imp 19791 21111
imp 21112 89
imp 21106 21113
imp 1331 21114
all 21115
all 21116
imp 21117 89
imp 21099 21118
imp 21119 89
imp 21120 89
all 21121
imp 21122 89
imp 20635 21123
imp 21092 21124
imp 21085 21125
all 21126
= 274 1339
imp 21128 89
all 21129
imp 21130 89
imp 21131 89
imp 1337 21132
imp 21133 89
imp 21134 1353
imp 1331 21135
all 21136
all 21137
imp 21138 89
imp 1327 21139
imp 21140 89
imp 21141 89
all 21142
imp 21143 89
imp 1116 21144
imp 1320 21145
imp 1313 21146
all 21147
all 21148
spec 1369 5 4034
spec 21149 112 21150
spec 21127 17 21151
spec 21081 1 21152
mp 1195 21153 4034
= 8 525
imp 21155 89
all 21156
imp 21157 89
imp 21158 21044
imp 1081 21159
spec 21160 1 4034
mp 1081 21161 4034
imp 20497 108
imp 10982 21163
spec 125 1 4034
spec 124 112 21165
spec 21164 263 21166
mp 1199 21167 4034
mp 10569 21168 4034
mp 20635 21162 21169
intro 21170
intro 21171
gen 21172
mp 1206 21154 21173
= 9892 127
imp 21175 89
all 21176
imp 21177 89
imp 18606 108
imp 19940 21179
spec 124 447 21165
spec 21180 112 21181
imp 2850 6602
= 8 291
imp 21184 89
all 21185
imp 21186 89
imp 1544 21187
all 21188
= 8 541
imp 21190 89
all 21191
imp 21192 89
imp 20276 21193
all 21194
all 21195
spec 1374 447 4034
spec 21196 263 21197
spec 21189 17 21198
spec 21183 1 21199
mp 9998 21200 4034
mp 21158 21182 21201
mp 21178 21202 4034
mp 1199 21174 21203
imp 19823 21068
imp 14024 21205
all 21206
all 21207
imp 21208 89
all 21209
imp 21210 89
spec 21209 1 4034
= 5 263
imp 21213 89
= 273 525
imp 21215 89
all 21216
imp 21217 89
= 447 20377
imp 21219 89
all 21220
imp 21221 89
imp 21222 89
imp 20376 21223
imp 21224 89
= 127 20377
imp 21226 89
all 21227
imp 21228 89
imp 21229 89
imp 20376 21230
imp 21231 89
imp 21225 21232
imp 21218 21233
= 263 19793
imp 21235 89
all 21236
imp 21237 89
imp 21238 89
imp 19791 21239
imp 21240 89
imp 21106 21241
imp 443 21242
all 21243
spec 21244 5 4034
spec 21234 1 21245
mp 1497 21246 4034
* 256 541
s 21248
= 7 21249
imp 21250 89
all 21251
imp 21252 89
* 1 21249
+ 21254 5
= 309 21255
imp 21256 89
all 21257
imp 21258 89
imp 21259 89
imp 21253 21260
imp 21261 89
imp 21262 21225
imp 21218 21263
imp 19847 21106
imp 443 21265
all 21266
spec 21267 5 4034
spec 21264 1 21268
mp 1497 21269 4034
mp 19800 21270 4034
mp 20816 21247 21271
intro 21272
spec 19943 263 19944
spec 19950 263 19951
mp 1588 21275 4034
mp 11084 21274 21276
mp 21214 21277 4034
mp 1497 21273 21278
mp 20697 4034 21279
intro 21280
* 6 274
s 21282
= 169 21283
imp 21284 89
all 21285
imp 21286 89
* 1 21283
+ 21288 17
= 127 21289
imp 21290 89
all 21291
imp 21292 89
imp 21293 89
imp 21287 21294
imp 21295 89
subst 12429 5 263 4034 12659
* 526 274
s 21298
= 7 21299
imp 21300 89
all 21301
imp 21302 89
* 1 21299
+ 21304 5
= 127 21305
imp 21306 89
all 21307
imp 21308 89
imp 21309 89
imp 21303 21310
imp 21311 89
= 410 10066
imp 21313 89
all 21314
imp 21315 89
+ 10071 127
= 541 21317
imp 21318 89
all 21319
imp 21320 89
imp 21321 89
imp 21316 21322
imp 21323 89
* 526 541
s 21325
= 371 21326
imp 21327 89
all 21328
imp 21329 89
* 1 21326
+ 21331 263
= 309 21332
imp 21333 89
all 21334
imp 21335 89
imp 21336 89
imp 21330 21337
imp 21338 89
= 7 21326
imp 21340 89
all 21341
imp 21342 89
+ 21331 5
= 309 21344
imp 21345 89
all 21346
imp 21347 89
imp 21348 89
imp 21343 21349
imp 21350 89
imp 21351 13222
imp 21339 21352
= 169 7554
imp 21354 89
all 21355
imp 21356 89
+ 7559 17
= 528 21358
imp 21359 89
all 21360
imp 21361 89
imp 21362 89
imp 21357 21363
imp 21364 89
imp 7567 104
imp 21365 21366
all 21367
* 256 528
s 21369
= 169 21370
imp 21371 89
all 21372
imp 21373 89
* 1 21370
+ 21375 17
= 550 21376
imp 21377 89
all 21378
imp 21379 89
imp 21380 89
imp 21374 21381
imp 21382 89
= 7 21370
imp 21384 89
all 21385
imp 21386 89
+ 21375 5
= 550 21388
imp 21389 89
all 21390
imp 21391 89
imp 21392 89
imp 21387 21393
imp 21394 89
imp 21395 104
imp 21383 21396
all 21397
all 21398
= 411 265
imp 21400 89
all 21401
imp 21402 89
imp 21403 89
imp 262 21404
imp 21405 89
= 411 1432
imp 21407 89
all 21408
imp 21409 89
imp 21410 89
imp 1431 21411
imp 21412 89
imp 21413 104
imp 21406 21414
all 21415
all 21416
all 21417
spec 1445 291 4034
spec 21418 274 21419
spec 21399 263 21420
spec 21368 112 21421
spec 21353 1 21422
mp 21324 21423 4034
mp 10079 21424 4034
subst 21312 112 1 21425 4034
intro 21426
* 6 541
s 21428
= 169 21429
imp 21430 89
all 21431
imp 21432 89
* 1 21429
+ 21434 17
= 309 21435
imp 21436 89
all 21437
imp 21438 89
imp 21439 89
imp 21433 21440
imp 21441 89
subst 17932 263 5 21297 17981
subst 21442 5 263 21443 4034
mp 10079 21427 21444
subst 21296 263 5 21297 21445
mp 20697 4034 21446
intro 21447
mp 21214 21281 21448
intro 21449
dne 21450
intro 21451
intro 21452
gen 21453
gen 21454
mp 21017 21212 21455
intro 21456
intro 21457
mp 21031 4034 4034
intro 21459
intro 21460
mp 21033 4034 21461
intro 21462
dne 21463
mp 21031 21458 21464
intro 21465
mp 21027 4034 4034
intro 21467
intro 21468
mp 21033 4034 21469
intro 21470
dne 21471
mp 21027 21466 21472
intro 21473
mp 21034 21474 4034
mp 21211 4034 21475
intro 21476
gen 21477
mp 21036 21204 21478
intro 21479
dne 21480
mp 21020 4034 21481
intro 21482
gen 21483
mp 10000 10017 21484
intro 21485
dne 21486
mp 21013 4034 21487
intro 21488
gen 21489
mp 20942 21002 21490
intro 21491
dne 21492
intro 21493
= 25 168
imp 21495 89
all 21496
imp 21497 89
imp 186 108
imp 21498 21499
spec 124 193 21165
spec 21500 17 21501
spec 102 1 4034
mp 102 21502 21503
mp 1258 21504 4034
mp 1116 21494 21505
intro 21506
intro 21507
gen 21508
mp 20962 21001 21509
mp 20945 20949 21510
intro 21511
intro 21512
intro 21513
gen 21514
gen 21515
gen 21516
gen 21517
mp 1479 20932 21518
intro 21519
+ 1290 5
= 21521 263
imp 21522 89
all 21523
imp 21524 89
imp 21525 89
imp 1431 21526
imp 21527 89
+ 1290 17
= 21529 263
imp 21530 89
all 21531
imp 21532 89
imp 21533 89
imp 262 21534
imp 21535 89
* 6219 1
+ 21537 112
= 21538 447
imp 21539 89
all 21540
imp 21541 89
imp 21542 89
imp 6423 21543
imp 21544 89
+ 21537 5
= 21546 447
imp 21547 89
all 21548
imp 21549 89
imp 21550 89
imp 6468 21551
imp 21552 89
imp 21553 512
imp 21545 21554
* 6320 1
+ 21556 17
= 21557 525
imp 21558 89
all 21559
imp 21560 89
imp 21561 89
imp 6324 21562
imp 21563 89
= 7 6320
imp 21565 89
all 21566
imp 21567 89
+ 21556 5
= 21569 525
imp 21570 89
all 21571
imp 21572 89
imp 21573 89
imp 21568 21574
imp 21575 89
imp 21576 104
imp 21564 21577
all 21578
= 1402 274
imp 21580 89
all 21581
imp 21582 89
imp 21583 89
imp 1401 21584
imp 21585 89
= 1140 274
imp 21587 89
all 21588
imp 21589 89
imp 21590 89
imp 1138 21591
imp 21592 89
imp 21593 104
imp 21586 21594
all 21595
all 21596
spec 1421 127 4034
spec 21597 332 21598
spec 21579 5 21599
spec 21555 1 21600
imp 6476 21553
* 1333 1
+ 21603 5
= 21604 525
imp 21605 89
all 21606
imp 21607 89
imp 21608 89
imp 1337 21609
imp 21610 89
imp 1346 21611
all 21612
= 274 339
imp 21614 89
all 21615
imp 21616 89
imp 21617 89
imp 337 21618
imp 21619 89
= 1154 274
imp 21621 89
all 21622
imp 21623 89
imp 21624 89
imp 337 21625
imp 21626 89
imp 21620 21627
all 21628
all 21629
spec 1426 127 4034
spec 21630 112 21631
spec 21613 17 21632
spec 21602 5 21633
mp 272 21634 4034
mp 21536 21601 21635
spec 21602 1 21633
mp 1439 21637 4034
mp 21528 21636 21638
intro 21639
intro 21640
gen 21641
gen 21642
gen 21643
gen 21644
gen 21645
mp 1446 21520 21646
intro 21647
mp 337 4034 4034
intro 21649
intro 21650
mp 345 4034 21651
intro 21652
dne 21653
mp 337 4034 21654
mp 343 4034 4034
intro 21656
intro 21657
mp 345 4034 21658
intro 21659
dne 21660
spec 21531 1 4034
* 258 5
+ 21663 17
= 21664 1
subst 17985 127 339 4034 18100
= 21664 42
= 1290 264
spec 66 333 4034
spec 21668 1 21669
refl 1154
law 21671
subst 21667 1153 338 21670 21672
subst 21665 339 127 21666 21673
mp 1155 21662 21674
intro 21675
mp 21533 4034 21676
intro 21677
gen 21678
mp 342 21661 21679
intro 21680
dne 21681
mp 1158 21655 21682
intro 21683
intro 21684
gen 21685
gen 21686
gen 21687
gen 21688
mp 1427 21648 21689
intro 21690
imp 1388 89
all 21692
+ 1383 17
= 1384 21694
= 18076 20750
imp 21696 13134
spec 18084 17 18085
spec 21697 1383 21698
+ 15339 127
= 21700 1
+ 14194 112
+ 15339 112
= 21702 21703
imp 1116 512
imp 121 21705
spec 214 5 4034
spec 21706 1 21707
= 273 370
imp 21709 89
all 21710
imp 21711 89
+ 1925 112
= 21713 447
+ 14194 127
= 21715 447
imp 21716 204
imp 21714 21717
imp 11344 21718
+ 449 127
= 21720 525
+ 15740 263
= 21722 525
imp 21723 204
imp 21721 21724
imp 11472 21725
all 21726
= 10148 275
imp 21728 89
all 21729
imp 21730 89
+ 995 263
= 21732 274
+ 15580 17
= 21734 274
imp 21735 204
imp 21733 21736
imp 21731 21737
all 21738
all 21739
+ 276 112
= 21741 291
* 275 1
+ 21743 17
= 21744 291
imp 21745 204
imp 21742 21746
imp 12325 21747
all 21748
all 21749
all 21750
= 1384 541
= 1387 541
imp 21753 204
imp 21752 21754
imp 1382 21755
all 21756
all 21757
all 21758
all 21759
spec 1396 263 4034
spec 21760 127 21761
spec 21751 17 21762
spec 21740 112 21763
spec 21727 1 21764
spec 21719 5 21765
mp 21712 21766 4034
mp 1388 21767 4034
mp 1385 21768 4034
mp 108 21708 21769
= 21700 447
= 21702 447
imp 21772 1116
imp 21771 21773
imp 11976 21774
+ 449 263
= 21776 525
+ 15740 127
= 21778 525
imp 21779 204
imp 21777 21780
imp 12102 21781
all 21782
+ 995 447
= 21784 274
imp 21785 21736
imp 12222 21786
all 21787
all 21788
spec 21751 112 21762
spec 21789 17 21790
spec 21783 5 21791
spec 21775 1 21792
mp 1382 21793 4034
mp 1385 21794 4034
mp 1388 21795 4034
mp 204 21770 21796
subst 12429 5 1 21797 12659
subst 6653 1 5 21798 6655
refl 21694
law 21800
subst 21704 5 1 21799 21801
= 1 21713
refl 1387
law 21804
subst 21803 1387 263 4034 21805
subst 17969 1387 21694 21802 21806
subst 21701 263 21694 21807 4034
mp 21695 21699 21808
mp 11805 4034 21809
intro 21810
gen 21811
mp 21693 4034 21812
intro 21813
dne 21814
mp 37 4034 21815
intro 21816
gen 21817
mp 1405 4034 21818
intro 21819
dne 21820
intro 21821
mp 1413 4034 4034
intro 21823
intro 21824
mp 1415 4034 21825
intro 21826
dne 21827
mp 1413 21822 21828
intro 21829
mp 1138 4034 4034
intro 21831
intro 21832
mp 1415 4034 21833
intro 21834
dne 21835
mp 1138 21830 21836
intro 21837
mp 1416 21838 4034
intro 21839
mp 1406 4034 4034
intro 21841
intro 21842
mp 1408 4034 21843
intro 21844
dne 21845
mp 1406 21840 21846
intro 21847
mp 1401 4034 4034
intro 21849
intro 21850
mp 1408 4034 21851
intro 21852
dne 21853
mp 1401 21848 21854
intro 21855
mp 1409 21856 4034
intro 21857
intro 21858
gen 21859
gen 21860
gen 21861
gen 21862
mp 1422 21691 21863
intro 21864
s 21700
+ 21866 1
= 21867 21700
imp 21868 89
all 21869
imp 21870 89
spec 181 1384 4034
+ 21713 1
= 21873 21700
imp 21874 89
all 21875
imp 21876 89
= 21867 21713
imp 21878 89
all 21879
imp 21880 89
+ 15342 263
s 21882
+ 21883 1
+ 15338 127
= 21884 21885
imp 21886 89
all 21887
imp 21888 89
+ 21885 1
= 21890 5
imp 21891 89
all 21892
imp 21893 89
= 21884 5
imp 21895 89
all 21896
imp 21897 89
imp 21894 21898
imp 21889 21899
* 526 127
+ 21901 447
s 21902
+ 21903 1
= 21904 17
imp 21905 89
all 21906
imp 21907 89
= 21904 5
imp 21909 89
all 21910
imp 21911 89
imp 108 21912
imp 21908 21913
all 21914
s 1384
spec 125 21916 4034
spec 21915 1387 21917
spec 21900 1384 21918
+ 15339 370
+ 21920 1
= 21921 21713
imp 21922 89
all 21923
imp 21924 89
= 21867 21920
imp 21926 89
all 21927
imp 21928 89
+ 15342 448
= 21884 21930
imp 21931 89
all 21932
imp 21933 89
+ 21930 1
= 21935 5
imp 21936 89
all 21937
imp 21938 89
imp 21939 21898
imp 21934 21940
+ 1383 409
spec 21915 21942 21917
spec 21941 1387 21943
+ 15339 409
+ 21945 1
= 21946 21920
imp 21947 89
all 21948
imp 21949 89
= 21867 21945
imp 21951 89
all 21952
imp 21953 89
+ 15342 370
= 21884 21955
imp 21956 89
all 21957
imp 21958 89
+ 21955 1
= 21960 5
imp 21961 89
all 21962
imp 21963 89
imp 21964 21898
imp 21959 21965
+ 1383 256
spec 21915 21967 21917
spec 21966 21942 21968
= 21916 21967
= 21866 1
imp 21971 21898
spec 110 21916 4034
spec 21972 21967 21973
= 1 21945
addS 1383 112
law 21976
refl 21967
law 21978
subst 21975 21967 21916 21977 21979
mp 21970 21974 21980
mp 21954 21969 21981
+ 15339 1
= 21983 15339
imp 21984 89
all 21985
imp 21986 89
+ 15342 1
= 21988 15342
imp 21989 89
all 21990
imp 21991 89
+ 15342 5
= 21960 21993
imp 21994 89
all 21995
imp 21996 89
imp 11817 21997
imp 21992 21998
+ 21901 1
= 22000 21901
imp 22001 89
all 22002
imp 22003 89
+ 21901 17
+ 22005 1
+ 21901 5
= 22006 22007
imp 22008 89
all 22009
imp 22010 89
imp 108 22011
imp 22004 22012
all 22013
+ 20103 1
= 22015 112
imp 22016 89
all 22017
imp 22018 89
+ 20103 17
+ 22020 1
= 22021 135
imp 22022 89
all 22023
imp 22024 89
imp 108 22025
imp 22019 22026
all 22027
all 22028
spec 144 1383 4034
spec 22029 1383 22030
spec 22014 256 22031
spec 21999 409 22032
spec 92 1383 4034
mp 21987 22033 22034
mp 1382 22035 4034
mp 21950 21982 22036
mp 21929 21944 22037
+ 1925 1
= 22039 21713
imp 22040 89
all 22041
imp 22042 89
= 21921 1925
imp 22044 89
all 22045
imp 22046 89
= 21935 15338
imp 22048 89
all 22049
imp 22050 89
+ 15338 1
= 22052 5
imp 22053 89
all 22054
imp 22055 89
imp 22056 21939
imp 22051 22057
+ 21901 526
+ 22059 1
= 22060 17
imp 22061 89
all 22062
imp 22063 89
= 22060 5
imp 22065 89
all 22066
imp 22067 89
imp 108 22068
imp 22064 22069
all 22070
spec 125 21942 4034
spec 22071 1386 22072
spec 22058 1387 22073
* 370 168
+ 22075 1
= 22076 1925
imp 22077 89
all 22078
imp 22079 89
= 21921 22075
imp 22081 89
all 22082
imp 22083 89
* 448 256
= 21935 22085
imp 22086 89
all 22087
imp 22088 89
+ 22085 1
= 22090 5
imp 22091 89
all 22092
imp 22093 89
imp 22094 21939
imp 22089 22095
* 409 6
spec 22071 22097 22072
spec 22096 1386 22098
= 21942 22097
= 21920 1
imp 22101 21939
spec 110 21942 4034
spec 22102 22097 22103
= 1 22075
mulS 409 5
law 22106
refl 22097
law 22108
subst 22105 22097 21942 22107 22109
mp 22100 22104 22110
mp 22084 22099 22111
= 22090 449
imp 22113 89
all 22114
imp 22115 89
imp 18610 22116
imp 18761 22117
= 527 526
imp 22119 89
all 22120
imp 22121 89
+ 14197 1
= 22123 995
imp 22124 89
all 22125
imp 22126 89
imp 108 22127
imp 22122 22128
all 22129
+ 6985 1
= 22131 148
imp 22132 89
all 22133
imp 22134 89
imp 108 22135
imp 11539 22136
all 22137
all 22138
spec 157 409 4034
spec 22139 409 22140
spec 22130 6 22141
spec 22118 1 22142
mp 18757 22143 18795
mp 186 22144 4034
mp 22080 22112 22145
mp 22047 22074 22146
= 1387 1387
spec 22041 17 4034
mp 22148 22149 21805
intro 22150
mp 22043 22147 22151
mp 21925 22038 22152
mp 21881 21919 22153
= 1387 1384
= 21713 1
imp 22156 21894
spec 110 1387 4034
spec 22157 1384 22158
= 1 21700
refl 1384
law 22161
subst 22160 1384 263 4034 22162
subst 22156 263 1384 22163 4034
mp 22155 22159 22164
mp 21877 22154 22165
mp 21871 21872 22166
intro 22167
mp 186 22168 18972
intro 22169
dne 22170
intro 22171
intro 22172
intro 22173
gen 22174
gen 22175
gen 22176
gen 22177
gen 22178
gen 22179
mp 1397 21865 22180
intro 22181
imp 6653 89
spec 209 5 6603
imp 1124 1116
spec 206 5 4034
spec 22185 1 22186
mp 200 22187 4034
mp 204 22184 22188
imp 512 121
spec 110 5 4034
spec 22190 1 22191
subst 6653 1 5 4034 6655
mp 104 22192 22193
mp 108 4034 22194
intro 22195
mp 22183 22189 22196
intro 22197
gen 22198
gen 22199
mp 1378 22182 22200
intro 22201
+ 5 338
= 22203 127
spec 10980 338 4034
* 5 258
+ 17 22206
= 22207 1
= 25 42
spec 15 5 4034
spec 22209 338 22210
subst 22208 339 127 21666 22211
mp 22204 22205 22212
intro 22213
mp 10982 4034 22214
intro 22215
gen 22216
mp 342 21661 22217
intro 22218
dne 22219
intro 22220
gen 22221
gen 22222
gen 22223
gen 22224
mp 1375 22202 22225
intro 22226
* 6 263
s 22228
* 22229 1
* 6219 17
s 22231
= 22230 22232
imp 22233 89
all 22234
imp 22235 89
imp 12630 22236
all 22237
imp 22238 89
all 22239
imp 204 1203
imp 1081 22241
all 22242
* 6 447
s 22244
* 22245 1
* 6133 17
s 22247
= 22246 22248
imp 22249 89
all 22250
imp 22251 89
imp 1258 22252
all 22253
imp 22254 89
all 22255
imp 22256 89
imp 22243 22257
imp 1195 22258
spec 1275 17 4034
spec 22259 5 22260
mp 1313 22261 4034
mp 1320 22262 4034
= 5 6424
imp 22264 89
all 22265
imp 22266 89
imp 22267 89
imp 6423 22268
imp 22269 89
imp 1512 20697
imp 1497 22271
all 22272
all 22273
imp 22274 89
imp 22270 22275
imp 22276 89
imp 22277 89
all 22278
imp 22279 89
s 21663
* 257 263
+ 22282 17
* 22281 22283
+ 263 22284
= 22285 265
imp 22286 89
all 22287
imp 22288 89
imp 22289 89
imp 262 22290
imp 22291 89
* 6320 112
s 22293
* 6319 525
+ 22295 127
* 22294 22296
+ 525 22297
= 22298 1339
imp 22299 89
all 22300
imp 22301 89
imp 22302 89
imp 1337 22303
imp 22304 89
imp 1346 22305
imp 1331 22306
all 22307
all 22308
imp 22309 89
imp 22292 22310
imp 22311 89
s 1153
* 332 127
+ 22314 5
* 22313 22315
+ 127 22316
spec 22278 22317 4034
= 25 257
imp 22319 89
all 22320
imp 22321 89
imp 121 19949
spec 175 5 4034
spec 22323 332 22324
= 128 257
imp 22326 89
all 22327
imp 22328 89
imp 20497 121
imp 10264 22330
= 128 17
imp 22332 89
all 22333
imp 22334 89
imp 108 1450
imp 22335 22336
all 22337
spec 125 5 4034
spec 22338 112 22339
spec 22331 332 22340
mp 10418 22341 4034
+ 6091 1
= 22343 257
imp 22344 89
all 22345
imp 22346 89
= 128 6091
imp 22348 89
all 22349
imp 22350 89
* 51 263
= 2613 22352
imp 22353 89
all 22354
imp 22355 89
+ 22352 1
= 22357 5
imp 22358 89
all 22359
imp 22360 89
imp 22361 20497
imp 22356 22362
= 1697 17
imp 22364 89
all 22365
imp 22366 89
imp 108 20504
imp 22367 22368
all 22369
spec 125 112 4034
spec 22370 6068 22371
spec 22363 332 22372
= 112 6068
imp 13222 20497
spec 110 112 4034
spec 22375 6068 22376
= 1 6091
spec 56 112 4034
refl 6068
law 22380
subst 22378 6068 112 22379 22381
mp 22374 22377 22382
mp 22351 22373 22383
= 22357 1383
imp 22385 89
all 22386
imp 22387 89
imp 20497 22388
imp 14059 22389
= 231 370
imp 22391 89
all 22392
imp 22393 89
+ 6106 1
= 22395 1925
imp 22396 89
all 22397
imp 22398 89
imp 108 22399
imp 22394 22400
all 22401
= 22395 148
imp 22403 89
all 22404
imp 22405 89
imp 108 22406
imp 1313 22407
all 22408
all 22409
spec 157 51 4034
spec 22410 168 22411
spec 22402 112 22412
spec 22390 112 22413
mp 14055 22414 14068
spec 92 112 4034
mp 12494 22415 22416
mp 22347 22384 22417
mp 22329 22342 22418
mp 22322 22325 22419
mp 262 4034 22420
* 1 22315
+ 22422 127
* 22423 333
+ 22424 5
= 22317 22425
spec 22287 22423 4034
s 1290
* 22428 22283
+ 263 22429
* 1 22283
+ 22431 263
* 22432 258
+ 22433 17
= 22430 22434
s 21537
* 6218 447
+ 22437 5
* 22436 22438
+ 447 22439
* 1 22438
+ 22441 447
* 22442 6219
+ 22443 5
= 22440 22444
all 22445
s 21556
* 6319 17
+ 22448 5
* 22447 22449
+ 17 22450
* 1 22449
+ 22452 17
* 22453 6320
+ 22454 5
= 22451 22455
all 22456
all 22457
spec 1288 332 4034
spec 22458 127 22459
spec 22446 5 22460
spec 22435 1 22461
mp 22426 22427 22462
intro 22463
mp 22289 22421 22464
intro 22465
mp 22292 4034 22466
= 21603 22297
imp 22468 89
all 22469
imp 22470 89
* 6174 1
= 22472 5
imp 22473 89
all 22474
imp 22475 89
= 6795 6180
imp 22477 89
all 22478
imp 22479 89
imp 22480 89
imp 6178 22481
imp 22482 89
imp 22476 22483
imp 6187 22484
+ 22437 112
* 22232 22486
= 169 20285
imp 22488 89
all 22489
imp 22490 89
+ 20290 17
= 291 22492
imp 22493 89
all 22494
imp 22495 89
imp 22496 89
imp 22491 22497
imp 22498 89
* 20285 1
= 22500 5
imp 22501 89
all 22502
imp 22503 89
+ 291 5
= 22505 22492
imp 22506 89
all 22507
imp 22508 89
imp 22509 89
imp 22491 22510
imp 22511 89
imp 22504 22512
imp 22499 22513
all 22514
= 169 20824
imp 22516 89
all 22517
imp 22518 89
+ 20829 17
= 541 22520
imp 22521 89
all 22522
imp 22523 89
imp 22524 89
imp 22519 22525
imp 22526 89
* 20824 1
= 22528 5
imp 22529 89
all 22530
imp 22531 89
+ 541 5
= 22533 22520
imp 22534 89
all 22535
imp 22536 89
imp 22537 89
imp 22519 22538
imp 22539 89
imp 22532 22540
imp 22527 22541
all 22542
all 22543
= 309 265
imp 22545 89
all 22546
imp 22547 89
imp 22548 89
imp 262 22549
imp 22550 89
+ 309 5
= 22552 265
imp 22553 89
all 22554
imp 22555 89
imp 22556 89
imp 262 22557
imp 22558 89
imp 1294 22559
imp 22551 22560
all 22561
all 22562
all 22563
spec 1308 447 4034
spec 22564 263 22565
spec 22544 5 22566
spec 22515 1 22567
spec 22485 22487 22568
mp 1346 22569 4034
= 21603 22294
imp 22571 89
all 22572
imp 22573 89
* 448 525
s 22575
* 22576 127
s 22577
= 22472 22578
imp 22579 89
all 22580
imp 22581 89
* 22578 5
= 22472 22583
imp 22584 89
all 22585
imp 22586 89
imp 22582 22587
= 22500 17
imp 22589 89
all 22590
imp 22591 89
= 22500 69
imp 22593 89
all 22594
imp 22595 89
imp 22592 22596
all 22597
spec 1101 22229 4034
spec 22598 22232 22599
spec 22588 22486 22600
* 6 525
s 22602
* 22603 1
= 22604 22578
imp 22605 89
all 22606
imp 22607 89
imp 2873 22608
spec 22609 5 4034
mp 1331 22610 4034
mp 22574 22601 22611
mp 22471 22570 22612
intro 22613
intro 22614
gen 22615
gen 22616
mp 22309 22467 22617
intro 22618
mp 22312 22318 22619
intro 22620
mp 22280 4034 22621
intro 22622
gen 22623
mp 22240 22263 22624
intro 22625
dne 22626
intro 22627
intro 22628
intro 22629
gen 22630
gen 22631
gen 22632
gen 22633
mp 1370 22227 22634
intro 22635
mp 262 4034 4034
intro 22637
intro 22638
mp 271 4034 22639
intro 22640
dne 22641
mp 262 4034 22642
mp 269 4034 4034
intro 22644
intro 22645
mp 271 4034 22646
intro 22647
dne 22648
+ 447 17
= 22650 6424
imp 22651 89
all 22652
imp 22653 89
= 21537 17
imp 22655 89
all 22656
+ 6325 127
= 2016 22658
imp 22659 89
all 22660
imp 22661 89
* 8 6219
+ 22663 112
= 22650 22664
spec 22660 8 4034
* 18 6320
+ 22667 127
= 20750 22668
* 5 6219
+ 22670 112
subst 6130 447 22671 4034 17928
* 17 6320
+ 22673 127
+ 22674 1
= 22675 22668
* 6320 5
= 1 22677
refl 21537
law 22679
subst 22678 21537 17 4034 22680
subst 11828 17 21537 22681 11830
+ 22674 22677
= 22683 1
* 1 15997
+ 13248 112
+ 15998 22686
+ 5 22687
+ 16526 22688
+ 22685 22689
+ 1 22690
= 1 22668
= 22668 1
+ 15998 13248
+ 5 22694
+ 16526 22695
+ 22685 22696
+ 1 22697
+ 22698 112
+ 16018 13250
+ 17 22700
+ 13899 22701
+ 17234 22702
+ 5 22703
+ 22704 127
= 22705 1
+ 22697 112
+ 1 22707
+ 22703 127
+ 5 22709
= 22710 8
= 22709 1
+ 22696 112
+ 22685 22713
+ 22702 127
+ 17234 22715
+ 17234 1
= 22716 22717
= 22715 1
+ 22695 112
+ 16526 22720
+ 22701 127
+ 13899 22722
+ 13899 1
= 22723 22724
= 22722 1
+ 22694 112
+ 5 22727
+ 22700 127
+ 17 22729
= 22730 25
+ 22700 1
+ 13250 1
+ 16018 22733
= 22732 22734
+ 16155 5
+ 22736 1
+ 16155 8
= 22737 22738
all 22739
spec 23 15998 4034
spec 22740 13248 22741
spec 22735 112 22742
refl 22728
law 22744
subst 22731 22727 22687 22743 22745
+ 22701 1
+ 17 22732
= 22747 22748
+ 112 8
= 159 22750
all 22751
spec 23 5 4034
spec 22752 22694 22753
spec 22749 112 22754
subst 22726 22728 22688 22746 22755
refl 22721
law 22757
subst 22725 22720 22688 22756 22758
+ 22702 1
+ 13899 22747
= 22760 22761
+ 13901 5
+ 22763 1
+ 13901 8
= 22764 22765
all 22766
spec 23 16526 4034
spec 22767 22695 22768
spec 22762 112 22769
subst 22719 22721 22689 22759 22770
refl 22714
law 22772
subst 22718 22713 22689 22771 22773
+ 22703 1
+ 17234 22760
= 22775 22776
+ 17241 5
+ 22778 1
+ 17241 8
= 22779 22780
all 22781
spec 23 22685 4034
spec 22782 22696 22783
spec 22777 112 22784
subst 22712 22714 22690 22774 22785
refl 22708
law 22787
subst 22711 22707 22690 22786 22788
+ 22704 1
+ 5 22775
= 22790 22791
spec 23 1 4034
spec 22 22697 22793
spec 22792 112 22794
subst 22706 22708 22691 22789 22795
= 22668 18076
= 22667 1
+ 15997 263
+ 51 22799
* 13 22800
+ 5 17
+ 15989 447
+ 51 22803
* 22802 22804
= 22805 1
+ 22685 16526
+ 1 22807
+ 22808 22695
+ 17234 13899
+ 5 22810
+ 22811 22701
= 22812 1
+ 22807 22695
+ 1 22814
+ 22810 22701
+ 5 22816
= 22817 8
+ 22810 1
+ 17234 22724
= 22819 22820
spec 22782 16526 22783
spec 22821 22695 22822
refl 22815
law 22824
subst 22818 22814 22697 22823 22825
+ 22811 1
+ 5 22819
= 22827 22828
spec 22 22807 22793
spec 22829 22695 22830
subst 22813 22815 22698 22826 22831
* 1 22800
* 5 22800
+ 22833 22834
* 5 22804
* 17 22804
+ 22836 22837
= 22838 1
+ 22808 22834
+ 22811 22837
= 22841 22827
= 22837 1
* 5 22799
+ 13100 22844
* 17 51
* 17 22803
+ 22846 22847
= 22848 1
+ 5 22844
+ 17 22847
= 22851 25
+ 15989 1
* 17 22853
+ 16018 70
= 22854 22855
spec 17182 15997 17183
spec 22856 263 22857
refl 22850
law 22859
subst 22852 22844 22694 22858 22860
+ 1 22847
= 22848 22862
spec 53 5 4034
refl 22845
law 22865
subst 22863 13100 5 22864 22866
subst 22849 22850 22695 22861 22867
* 17 231
+ 22846 70
= 22869 22870
spec 17182 51 17183
spec 22871 22799 22872
subst 22843 22845 22695 22868 22873
refl 22840
law 22875
subst 22842 22834 22695 22874 22876
+ 1 22837
= 22838 22878
= 22836 1
* 1 22799
+ 52 22881
* 5 22803
+ 13100 22883
= 22884 1
+ 1 22881
+ 5 22883
= 22887 8
* 5 22853
+ 17234 59
= 22889 22890
spec 74 1 4034
spec 73 15997 22892
spec 22891 263 22893
refl 22886
law 22895
subst 22888 22881 22807 22894 22896
+ 1 22883
= 22884 22898
refl 22882
law 22900
subst 22899 52 1 13103 22901
subst 22885 22886 22808 22897 22902
* 5 231
+ 13100 59
= 22904 22905
spec 73 51 22892
spec 22906 22799 22907
subst 22880 22882 22808 22903 22908
refl 22835
law 22910
subst 22879 22833 22808 22909 22911
subst 22839 22840 22809 22877 22912
* 22802 1
+ 59 70
= 22914 22915
spec 80 1 4034
spec 79 5 22917
spec 22916 22800 22918
subst 22806 22835 22809 22913 22919
subst 22806 22809 22698 22832 22920
* 13 6219
* 22802 6320
= 22923 22914
= 6320 1
+ 22799 51
+ 22803 51
= 22927 1
+ 15997 15151
+ 15989 231
+ 51 22853
= 22930 22931
+ 16020 8
+ 16020 1
+ 5 22934
= 22933 22935
all 22936
spec 34 15997 4034
spec 22937 51 22938
spec 22932 263 22939
+ 15997 15180
+ 15989 15046
= 22942 22853
refl 22941
law 22944
subst 22943 15180 15151 15183 22945
+ 22803 1
+ 15989 1697
= 22947 22948
+ 16020 5
+ 22950 1
= 22951 22933
all 22952
spec 23 15997 4034
spec 22953 263 22954
spec 22949 51 22955
subst 22928 22941 22929 22946 22956
subst 22928 22929 22800 22940 22957
s 22799
= 1 22927
+ 22799 0
s 22961
+ 22803 0
s 22963
= 22964 193
add0 22799
law 22966
refl 22962
law 22968
subst 22965 22961 22799 22967 22969
addS 22799 0
law 22971
subst 22928 22962 22959 22970 22972
refl 22926
law 22974
subst 22960 22926 22959 22973 22975
= 6320 193
= 6319 1
+ 51 127
* 22979 263
* 15151 447
= 22981 1
+ 263 15997
spec 15181 15997 15182
+ 22352 15997
* 51 447
+ 22986 15989
+ 1 15989
= 22987 22988
spec 56 263 4034
refl 22985
law 22991
subst 22989 22352 263 22990 22992
= 17189 17191
spec 15426 127 15427
spec 22994 263 22995
subst 22982 22985 22983 22993 22996
subst 22982 22983 22799 22984 22997
= 6319 13241
= 370 1
+ 127 51
spec 17643 51 17644
= 1 15180
= 15180 1
s 12936
= 15187 193
add0 127
law 23007
refl 23005
law 23009
subst 23006 12936 127 23008 23010
addS 127 0
law 23012
subst 23004 23005 409 23011 23013
refl 23001
law 23015
subst 23003 23001 409 23014 23016
subst 23000 23001 22979 23002 23017
refl 6218
law 23019
subst 22999 409 22979 23018 23020
subst 22978 22980 22799 22998 23021
refl 6219
law 23023
subst 22977 6218 22799 23022 23024
subst 22925 22959 22926 22976 23025
subst 22925 22926 22800 22958 23026
refl 22922
law 23028
subst 22924 6219 22800 23027 23029
= 22667 6325
spec 22209 1 22210
refl 22663
law 23033
subst 23031 8 13 23032 23034
subst 22798 22922 22801 23030 23035
subst 22798 22801 22698 22921 23036
refl 22664
law 23038
subst 22797 22663 22698 23037 23039
subst 22693 22699 22691 22796 23040
subst 22692 22664 22691 23041 23039
+ 22688 22808
+ 13250 127
+ 16018 23044
+ 17 23045
+ 23046 22811
= 23047 1
+ 16526 22687
+ 22685 23049
+ 1 23050
+ 5 23051
+ 13899 23045
+ 17234 23053
+ 5 23054
+ 17 23055
= 23056 1
+ 5 23050
+ 1 23058
+ 17 23054
+ 5 23060
= 23061 8
= 23060 1
+ 5 23049
+ 22685 23064
+ 17 23053
+ 17234 23066
= 23067 22717
+ 17 22724
+ 13899 25
= 23069 23070
+ 5 113
= 22750 23072
all 23073
spec 34 5 4034
spec 23074 16526 23075
spec 23071 22687 23076
refl 23065
law 23078
subst 23068 23064 22689 23077 23079
+ 17 22717
+ 17234 25
= 23081 23082
spec 23074 22685 23075
spec 23083 23049 23084
subst 23063 23065 22690 23080 23085
refl 23059
law 23087
subst 23062 23058 22690 23086 23088
spec 23074 1 23075
spec 32 23050 23090
subst 23057 23059 22691 23089 23091
+ 22687 22808
+ 5 23093
+ 23045 22811
+ 17 23095
= 23096 25
= 23095 1
+ 16526 22686
+ 22685 23099
+ 1 23100
+ 15998 23101
+ 13899 23044
+ 17234 23103
+ 5 23104
+ 16018 23105
= 23106 1
+ 15998 23100
+ 1 23108
+ 16018 23104
+ 5 23110
= 23111 8
= 23110 1
+ 15998 23099
+ 22685 23114
+ 16018 23103
+ 17234 23116
= 23117 22717
+ 16018 22724
+ 16018 1
+ 13899 23120
= 23119 23121
+ 16155 1
+ 5 23123
= 22738 23124
all 23125
spec 34 15998 4034
spec 23126 16526 23127
spec 23122 22686 23128
refl 23115
law 23130
subst 23118 23114 23049 23129 23131
+ 16018 22717
+ 17234 23120
= 23133 23134
spec 23126 22685 23127
spec 23135 23099 23136
subst 23113 23115 23050 23132 23137
refl 23109
law 23139
subst 23112 23108 23050 23138 23140
+ 16018 8
+ 5 23120
= 23142 23143
spec 23126 1 23127
spec 23144 23100 23145
subst 23107 23109 23051 23141 23146
+ 22686 22808
+ 15998 23148
+ 23044 22811
+ 16018 23150
= 23151 23120
= 23150 1
+ 16526 112
+ 22685 23154
+ 1 23155
+ 13248 23156
+ 13899 127
+ 17234 23158
+ 5 23159
+ 13250 23160
= 23161 1
+ 13248 23155
+ 1 23163
+ 13250 23159
+ 5 23165
= 23166 8
= 23165 1
+ 13248 23154
+ 22685 23169
+ 13250 23158
+ 17234 23171
= 23172 22717
+ 13250 22724
+ 13899 22733
= 23174 23175
+ 15455 8
+ 5 15471
= 23177 23178
all 23179
spec 34 13248 4034
spec 23180 16526 23181
spec 23176 112 23182
refl 23170
law 23184
subst 23173 23169 23099 23183 23185
+ 13250 22717
+ 17234 22733
= 23187 23188
spec 23180 22685 23181
spec 23189 23154 23190
subst 23168 23170 23100 23186 23191
refl 23164
law 23193
subst 23167 23163 23100 23192 23194
+ 13250 8
+ 5 22733
= 23196 23197
spec 23180 1 23181
spec 23198 23155 23199
subst 23162 23164 23101 23195 23200
+ 112 22808
+ 13248 23202
+ 127 22811
+ 13250 23204
= 23205 22733
= 23204 1
+ 112 22807
+ 1 23208
+ 127 22810
+ 5 23210
= 23211 8
= 23210 1
+ 112 16526
+ 22685 23214
+ 127 13899
+ 17234 23216
= 23217 22717
= 128 18076
spec 15 112 4034
spec 23219 16526 23220
refl 23215
law 23222
subst 23218 23214 23154 23221 23223
+ 127 22717
+ 17234 128
= 23225 23226
+ 263 8
+ 5 2613
= 23228 23229
all 23230
spec 34 112 4034
spec 23231 22685 23232
spec 23227 16526 23233
subst 23213 23215 23155 23224 23234
refl 23209
law 23236
subst 23212 23208 23155 23235 23237
+ 5 128
= 15499 23239
spec 23231 1 23232
spec 23240 22807 23241
subst 23207 23209 23156 23238 23242
refl 23203
law 23244
subst 23206 23202 23156 23243 23245
+ 23044 1
+ 13250 128
= 23247 23248
+ 15455 5
+ 23250 1
= 23251 23177
all 23252
spec 23 13248 4034
spec 23253 112 23254
spec 23249 22808 23255
subst 23153 23203 23157 23246 23256
subst 23153 23157 23101 23201 23257
refl 23149
law 23259
subst 23152 23148 23101 23258 23260
+ 23045 1
+ 16018 23247
= 23262 23263
spec 22740 22686 22741
spec 23264 22808 23265
subst 23098 23149 23102 23261 23266
subst 23098 23102 23051 23147 23267
refl 23094
law 23269
subst 23097 23093 23051 23268 23270
+ 23046 1
+ 17 23262
= 23272 23273
spec 22752 22687 22753
spec 23274 22808 23275
subst 23048 23094 23052 23271 23276
subst 23048 23052 22691 23092 23277
+ 22688 21537
+ 23046 22677
= 23280 23272
= 22677 1
* 22800 1
* 22804 5
= 23284 1
* 22799 1
+ 55 23286
* 22803 5
+ 237 23288
= 23289 1
+ 1 23286
+ 5 23288
= 23292 8
= 23288 1
* 15997 1
+ 23295 16534
* 15989 5
+ 23297 13907
= 23298 1
+ 22685 16534
+ 17234 13907
= 23301 22717
refl 23300
law 23303
subst 23302 16534 16526 16539 23304
= 23298 17198
= 23297 1
* 127 16526
* 263 13899
= 23309 1
* 16575 263
* 13248 1
* 5 16534
= 23312 23313
spec 85 127 16531
spec 23314 263 23315
* 16497 263
* 13261 447
= 23318 13241
= 16534 16526
spec 66 127 4034
spec 23320 1 23321
refl 23317
law 23323
subst 23319 16497 16575 23322 23324
= 1 23318
spec 16913 1 16914
spec 16481 263 23327
subst 23326 23317 23308 23328 23324
subst 23310 23317 23311 23325 23329
subst 23310 23311 22685 23316 23330
* 127 16534
* 263 13907
= 23333 16534
refl 23332
law 23335
subst 23334 16534 16526 16539 23336
spec 17408 1 17409
subst 23307 23332 23308 23337 23338
subst 23307 23308 22685 23331 23339
refl 23296
law 23341
subst 23306 23295 22685 23340 23342
subst 23299 23300 22807 23305 23343
* 22803 1
+ 17406 13214
= 23345 23346
* 22950 1
+ 17432 59
= 23348 23349
all 23350
spec 80 15997 4034
spec 23351 263 23352
spec 23347 1 23353
subst 23294 23296 22807 23344 23354
refl 23291
law 23356
subst 23293 23286 22807 23355 23357
+ 1 23288
= 23289 23359
refl 23287
law 23361
subst 23360 55 1 17200 23362
subst 23290 23291 22808 23358 23363
* 22804 1
+ 55 23345
= 23365 23366
spec 15426 22799 15427
spec 23367 1 23368
subst 23285 23287 22808 23364 23369
= 22677 64
subst 23371 6219 22800 23027 22680
subst 23282 23283 22808 23370 23372
refl 23279
law 23374
subst 23281 21537 22808 23373 23375
+ 1 22677
= 22683 23377
= 22674 1
= 22674 18076
= 22673 1
= 22673 70
refl 22670
law 23383
subst 23382 6219 22800 23027 23384
subst 23381 22834 22695 22874 23385
refl 22671
law 23387
subst 23380 22670 22695 23386 23388
subst 23379 22720 22688 22756 23389
+ 22671 21537
refl 23391
law 23392
subst 23378 22671 22688 23390 23393
subst 22684 23279 23043 23376 23394
subst 22684 23043 22691 23278 23395
subst 22684 22691 22664 23042 23396
subst 22676 21537 17 22682 23397
subst 22669 22671 447 22672 23398
mp 22665 22666 23399
intro 23400
mp 22662 4034 23401
intro 23402
gen 23403
mp 22657 4034 23404
intro 23405
dne 23406
mp 22654 4034 23407
intro 23408
gen 23409
mp 268 22649 23410
intro 23411
dne 23412
mp 1299 22643 23413
intro 23414
intro 23415
intro 23416
gen 23417
gen 23418
gen 23419
gen 23420
gen 23421
mp 1309 22636 23422
intro 23423
+ 17837 17
* 1480 23425
+ 112 23426
= 23427 1
* 1 13233
* 112 112
* 17 23430
* 1 23431
+ 17 13233
+ 5 23433
+ 23432 23434
+ 23429 23435
+ 15985 23436
+ 64 23437
* 5 23425
+ 23439 112
* 23440 409
+ 23441 17
= 1 23442
= 23442 1
+ 23432 23433
+ 23429 23445
+ 15985 23446
+ 64 23447
+ 23448 5
* 112 127
* 5 23450
* 127 127
* 112 23452
* 5 23453
+ 112 23450
+ 23454 23455
+ 23451 23456
+ 16031 23457
+ 13231 23458
+ 23459 17
= 23460 1
+ 23447 5
+ 64 23462
+ 23458 17
+ 13231 23464
= 23465 16750
= 23464 1
+ 23446 5
+ 15985 23468
+ 23457 17
+ 16031 23470
= 23471 16060
= 23470 1
+ 23445 5
+ 23429 23474
+ 23456 17
+ 23451 23476
+ 23451 1
= 23477 23478
= 23476 1
+ 23433 5
+ 23432 23481
+ 23455 17
+ 23454 23483
+ 23454 1
= 23484 23485
= 23483 1
+ 5 13233
+ 17 23488
+ 112 25
+ 17 113
= 23490 23491
all 23240
spec 34 17 4034
spec 23493 5 23494
spec 23492 13233 23495
+ 17 16728
+ 23450 17
+ 112 23498
= 23499 113
+ 23450 1
+ 1 23450
= 23501 23502
spec 15 13233 4034
spec 23503 5 23504
refl 23497
law 23506
subst 23500 16728 23488 23505 23507
+ 23455 1
+ 112 23501
= 23509 23510
spec 15501 13233 15502
spec 23511 5 23512
subst 23487 23497 23489 23508 23513
subst 23487 23489 23434 23496 23514
refl 23482
law 23516
subst 23486 23481 23434 23515 23517
+ 23456 1
+ 23454 23509
= 23519 23520
* 263 263
* 127 23522
* 17 23523
+ 23524 5
+ 23525 1
+ 23524 8
= 23526 23527
all 23528
spec 23 23432 4034
spec 23529 23433 23530
spec 23521 5 23531
subst 23480 23482 23435 23518 23532
refl 23475
law 23534
subst 23479 23474 23435 23533 23535
+ 23457 1
+ 23451 23519
= 23537 23538
* 17 15997
+ 23540 5
+ 23541 1
+ 23540 8
= 23542 23543
all 23544
spec 23 23429 4034
spec 23545 23445 23546
spec 23539 5 23547
subst 23473 23475 23436 23536 23548
refl 23469
law 23550
subst 23472 23468 23436 23549 23551
+ 23458 1
+ 16031 23537
= 23553 23554
spec 16436 23446 16437
spec 23555 5 23556
subst 23467 23469 23437 23552 23557
refl 23463
law 23559
subst 23466 23462 23437 23558 23560
+ 23459 1
+ 13231 23553
= 23562 23563
spec 17663 23447 17664
spec 23564 5 23565
subst 23461 23463 23438 23561 23566
= 23442 42
= 23441 1
+ 23429 17
+ 64 23570
+ 51 112
* 23571 23572
+ 23451 112
+ 13231 23574
* 23575 22979
= 23576 1
+ 64 15985
+ 23578 23446
+ 13231 16031
+ 23580 1
+ 13231 16060
= 23581 23582
spec 17663 15985 17664
spec 23583 23446 23584
* 64 23572
* 23570 23572
+ 23586 23587
* 13231 22979
* 23574 22979
+ 23589 23590
= 23591 1
+ 23578 23587
+ 23580 23590
= 23594 23581
= 23590 1
+ 23429 23432
+ 23597 23433
+ 23451 23454
+ 23599 1
+ 23451 23485
= 23600 23601
spec 23545 23432 23546
spec 23602 23433 23603
* 23429 23572
* 17 23572
+ 23605 23606
* 23451 22979
* 112 22979
+ 23608 23609
= 23610 1
+ 23597 23606
+ 23599 23609
= 23613 23600
= 23609 1
+ 22846 13233
* 112 51
+ 23617 23450
= 23618 23502
spec 53 17 4034
refl 23616
law 23621
subst 23619 22846 17 23620 23622
* 112 231
+ 23617 1090
= 23624 23625
* 127 8
* 127 5
+ 23628 16497
= 23627 23629
all 23630
spec 74 17 4034
spec 23631 51 23632
spec 23626 112 23633
subst 23615 23616 23433 23623 23634
refl 23612
law 23636
subst 23614 23606 23433 23635 23637
+ 1 23609
= 23610 23639
= 23608 1
* 23429 51
* 23429 112
+ 23642 23643
* 23451 51
* 23451 127
+ 23645 23646
= 23647 1
+ 23429 23643
+ 23451 23646
= 23650 23478
= 23646 1
* 13233 112
* 1 23653
* 23450 127
* 5 23655
= 23656 59
* 23450 1
* 112 16497
= 23658 23659
* 23628 1
* 127 59
= 23661 23662
all 23663
spec 86 17 4034
spec 23664 112 23665
spec 23660 112 23666
refl 23654
law 23668
subst 23657 23653 23431 23667 23669
* 23451 1
* 5 23658
= 23671 23672
spec 85 13233 16531
spec 23673 112 23674
subst 23652 23654 23432 23670 23675
refl 23649
law 23677
subst 23651 23643 23432 23676 23678
+ 1 23646
= 23647 23680
spec 53 23429 4034
refl 23644
law 23683
subst 23681 23642 23429 23682 23684
subst 23648 23649 23597 23679 23685
* 23451 231
+ 23645 23671
= 23687 23688
* 23540 8
* 23540 5
* 23540 1
+ 23691 23692
= 23690 23693
all 23694
spec 74 23429 4034
spec 23695 51 23696
spec 23689 112 23697
subst 23641 23644 23597 23686 23698
refl 23607
law 23700
subst 23640 23605 23597 23699 23701
subst 23611 23612 23598 23638 23702
* 23574 1
+ 23671 1090
= 23704 23705
* 23541 1
+ 23692 59
= 23707 23708
all 23709
spec 80 23429 4034
spec 23710 17 23711
spec 23706 23572 23712
subst 23596 23607 23598 23703 23713
subst 23596 23598 23446 23604 23714
refl 23593
law 23716
subst 23595 23587 23446 23715 23717
+ 1 23590
= 23591 23719
= 23589 1
* 64 51
+ 23722 16675
* 13231 51
+ 23724 16678
= 23725 1
+ 64 16675
+ 13231 16678
= 23728 16750
refl 23727
law 23730
subst 23729 16675 15985 16720 23731
+ 1 16678
= 23725 23733
spec 53 64 4034
refl 23723
law 23736
subst 23734 23722 64 23735 23737
subst 23726 23727 23578 23732 23738
* 13231 231
+ 23724 16716
= 23740 23741
spec 17623 51 17624
spec 23742 112 23743
subst 23721 23723 23578 23739 23744
refl 23588
law 23746
subst 23720 23586 23578 23745 23747
subst 23592 23593 23579 23718 23748
* 23575 1
+ 16716 23704
= 23750 23751
spec 16732 23570 16733
spec 23752 23572 23753
subst 23577 23588 23579 23749 23754
subst 23577 23579 23448 23585 23755
* 23571 256
* 23575 409
= 23758 23750
= 409 1
+ 112 51
spec 23219 51 23220
= 1 23001
= 23001 1
s 12867
= 23005 193
add0 112
law 23767
refl 23765
law 23769
subst 23766 12867 112 23768 23770
addS 112 0
law 23772
subst 23764 23765 256 23771 23773
refl 23761
law 23775
subst 23763 23761 256 23774 23776
subst 23760 23761 23572 23762 23777
refl 23757
law 23779
subst 23759 256 23572 23778 23780
* 1 409
= 23441 23782
= 23440 1
+ 64 23429
+ 23785 17
+ 13231 23451
+ 23787 1
+ 13231 23478
= 23788 23789
spec 17663 23429 17664
spec 23790 17 23791
= 23440 20750
= 23439 1
* 1 23488
* 5 25
+ 13231 59
= 23796 23797
spec 73 5 22892
spec 23798 13233 23799
= 23439 59
= 23425 1
= 23425 42
= 16497 16575
spec 66 112 4034
spec 23804 17 23805
refl 1278
law 23807
subst 23803 1184 13233 23806 23808
subst 23802 16728 23488 23505 23809
refl 1281
law 23811
subst 23801 1278 23488 23810 23812
subst 23794 23795 23785 23800 23813
refl 1282
law 23815
subst 23793 1281 23785 23814 23816
subst 23784 23786 23571 23792 23817
refl 1283
law 23819
subst 23783 1282 23571 23818 23820
subst 23569 23757 23573 23781 23821
subst 23569 23573 23448 23756 23822
refl 1284
law 23824
subst 23568 1283 23448 23823 23825
subst 23444 23449 23438 23567 23826
subst 23443 1284 23438 23827 23825
+ 23432 23488
+ 23429 23829
+ 15985 23830
+ 64 23831
+ 17 23832
+ 17 23450
+ 23454 23834
+ 23451 23835
+ 16031 23836
+ 13231 23837
+ 112 23838
= 23839 1
+ 17 23831
+ 64 23841
+ 112 23837
+ 13231 23843
= 23844 16750
= 23843 1
+ 17 23830
+ 15985 23847
+ 112 23836
+ 16031 23849
= 23850 16060
= 23849 1
+ 17 23829
+ 23429 23853
+ 112 23835
+ 23451 23855
= 23856 23478
= 23855 1
+ 23432 23489
+ 112 23834
+ 23454 23860
= 23861 23485
refl 23859
law 23863
subst 23862 23489 23434 23496 23864
+ 112 23485
+ 23454 113
= 23866 23867
spec 23493 23432 23494
spec 23868 23488 23869
subst 23858 23859 23435 23865 23870
refl 23854
law 23872
subst 23857 23853 23435 23871 23873
+ 112 23478
+ 23451 113
= 23875 23876
spec 23493 23429 23494
spec 23877 23829 23878
subst 23852 23854 23436 23874 23879
refl 23848
law 23881
subst 23851 23847 23436 23880 23882
+ 112 16060
+ 16031 113
= 23884 23885
spec 23493 15985 23494
spec 23886 23830 23887
subst 23846 23848 23437 23883 23888
refl 23842
law 23890
subst 23845 23841 23437 23889 23891
+ 112 16750
+ 13231 113
= 23893 23894
spec 23493 64 23494
spec 23895 23831 23896
subst 23840 23842 23438 23892 23897
= 23427 113
= 23426 1
+ 1 13265
+ 51 23901
* 23902 23488
+ 5 15995
+ 51 23904
* 23905 23834
= 23906 1
+ 15985 23597
+ 64 23908
+ 23488 23909
+ 16031 23599
+ 13231 23911
+ 23834 23912
= 23913 1
+ 23432 13233
+ 23429 23915
+ 15985 23916
+ 64 23917
+ 5 23918
+ 23454 23450
+ 23451 23920
+ 16031 23921
+ 13231 23922
+ 17 23923
= 23924 1
+ 5 23917
+ 64 23926
+ 17 23922
+ 13231 23928
= 23929 16750
= 23928 1
+ 5 23916
+ 15985 23932
+ 17 23921
+ 16031 23934
= 23935 16060
= 23934 1
+ 5 23915
+ 23429 23938
+ 17 23920
+ 23451 23940
= 23941 23478
+ 17 23485
+ 23454 25
= 23943 23944
spec 23074 23432 23075
spec 23945 13233 23946
refl 23939
law 23948
subst 23942 23938 23829 23947 23949
+ 17 23478
+ 23451 25
= 23951 23952
spec 23074 23429 23075
spec 23953 23915 23954
subst 23937 23939 23830 23950 23955
refl 23933
law 23957
subst 23936 23932 23830 23956 23958
+ 17 16060
+ 16031 25
= 23960 23961
spec 23074 15985 23075
spec 23962 23916 23963
subst 23931 23933 23831 23959 23964
refl 23927
law 23966
subst 23930 23926 23831 23965 23967
+ 17 16750
+ 13231 25
= 23969 23970
spec 23074 64 23075
spec 23971 23917 23972
subst 23925 23927 23832 23968 23973
+ 13233 23909
+ 5 23975
+ 23450 23912
+ 17 23977
= 23978 25
= 23977 1
+ 13233 23908
+ 64 23981
+ 23450 23911
+ 13231 23983
= 23984 16750
= 23983 1
+ 13233 23597
+ 15985 23987
+ 23450 23599
+ 16031 23989
= 23990 16060
= 23989 1
+ 13233 23432
+ 23429 23993
+ 23450 23454
+ 23451 23995
= 23996 23478
spec 23503 23432 23504
refl 23994
law 23999
subst 23997 23993 23915 23998 24000
+ 23450 23478
+ 23451 23501
= 24002 24003
+ 15997 8
+ 15997 1
+ 5 24006
= 24005 24007
all 24008
spec 34 13233 4034
spec 24009 23429 24010
spec 24004 23432 24011
subst 23992 23994 23916 24001 24012
refl 23988
law 24014
subst 23991 23987 23916 24013 24015
+ 23450 16060
+ 16031 23501
= 24017 24018
spec 24009 15985 24010
spec 24019 23597 24020
subst 23986 23988 23917 24016 24021
refl 23982
law 24023
subst 23985 23981 23917 24022 24024
+ 23450 16750
+ 13231 23501
= 24026 24027
spec 24009 64 24010
spec 24028 23908 24029
subst 23980 23982 23918 24025 24030
refl 23976
law 24032
subst 23979 23975 23918 24031 24033
+ 23834 1
+ 17 23501
= 24035 24036
spec 22752 13233 22753
spec 24037 23909 24038
subst 23914 23976 23919 24034 24039
subst 23914 23919 23832 23974 24040
* 51 23488
* 23901 23488
+ 24042 24043
* 51 23834
* 23904 23834
+ 24045 24046
= 24047 1
+ 23488 24043
+ 23834 24046
= 24050 24035
= 24046 1
+ 15985 23432
+ 23785 24053
+ 16031 23454
+ 23787 24055
= 24056 1
+ 23429 24053
+ 64 24058
+ 23451 24055
+ 13231 24060
= 24061 16750
+ 23451 16060
+ 16031 23478
= 24063 24064
+ 23540 1
+ 5 24066
= 23543 24067
all 24068
spec 34 23429 4034
spec 24069 15985 24070
spec 24065 23432 24071
refl 24059
law 24073
subst 24062 24058 23908 24072 24074
spec 23790 24053 23791
subst 24057 24059 23909 24075 24076
* 13265 23488
+ 23795 24078
* 5 23834
* 15995 23834
+ 24080 24081
= 24082 1
+ 23785 24078
+ 23787 24081
= 24085 23788
= 24081 1
* 13265 5
* 13265 13233
+ 24088 24089
* 15995 17
* 15995 23450
+ 24091 24092
= 24093 1
+ 15985 24089
+ 16031 24092
= 24096 16060
= 24092 1
* 112 13233
* 1 24099
* 127 23450
* 5 24101
= 24102 59
= 24101 1
* 1184 112
* 17837 127
= 24106 16575
refl 24105
law 24108
subst 24107 1184 13233 23806 24109
= 1 24106
* 17837 1
* 127 1090
= 24112 24113
spec 16482 17 16483
spec 24114 112 24115
subst 24111 24105 24099 24116 24109
subst 24104 24105 23653 24110 24117
subst 24104 23653 23431 23667 24118
refl 24100
law 24120
subst 24103 24099 23431 24119 24121
* 15995 1
* 5 16497
= 24123 24124
spec 85 112 16531
spec 24125 13233 24126
subst 24098 24100 23432 24122 24127
refl 24095
law 24129
subst 24097 24089 23432 24128 24130
+ 1 24092
= 24093 24132
= 24091 1
* 1 148
* 5 146
= 24136 59
spec 23804 5 23805
refl 24135
law 24139
subst 24137 148 15984 24138 24140
spec 24125 5 24126
subst 24134 24135 15985 24141 24142
refl 24090
law 24144
subst 24133 24088 15985 24143 24145
subst 24094 24095 24053 24131 24146
* 15995 25
+ 24091 24123
= 24148 24149
* 13226 8
* 13226 5
* 13226 1
+ 24152 24153
= 24151 24154
all 24155
spec 74 13265 4034
spec 24156 5 24157
spec 24150 13233 24158
subst 24087 24090 24053 24147 24159
refl 24084
law 24161
subst 24086 24078 24053 24160 24162
+ 1 24081
= 24082 24164
refl 24079
law 24166
subst 24165 23795 23785 23800 24167
subst 24083 24084 24054 24163 24168
* 23904 1
+ 59 24123
= 24170 24171
spec 79 13265 22917
spec 24172 23488 24173
subst 24052 24079 24054 24169 24174
subst 24052 24054 23909 24077 24175
refl 24049
law 24177
subst 24051 24043 23909 24176 24178
+ 1 24046
= 24047 24180
= 24045 1
* 51 13233
+ 237 24183
* 51 23450
+ 6106 24185
= 24186 1
+ 5 24183
+ 17 24185
= 24189 25
spec 56 13233 4034
refl 24188
law 24192
subst 24190 24183 13233 24191 24193
+ 1 24185
= 24186 24195
refl 24184
law 24197
subst 24196 237 5 16819 24198
subst 24187 24188 23488 24194 24199
* 51 25
+ 6106 55
= 24201 24202
spec 16652 5 16653
spec 24203 13233 24204
subst 24182 24184 23488 24200 24205
refl 24044
law 24207
subst 24181 24042 23488 24206 24208
subst 24048 24049 23910 24179 24209
* 23905 1
+ 55 24170
= 24211 24212
spec 15426 23901 15427
spec 24213 23488 24214
subst 23907 24044 23910 24210 24215
subst 23907 23910 23832 24041 24216
* 23902 1278
* 23905 23425
= 24219 24211
refl 24218
law 24221
subst 24220 1278 23488 23810 24222
* 1 23425
= 23426 24224
= 1480 1
+ 23901 51
+ 23904 51
= 24228 1
+ 51 13265
+ 1 24230
+ 5 231
= 24232 15078
spec 34 1 4034
spec 33 51 24234
spec 24233 13265 24235
+ 13265 51
+ 1 24237
+ 15995 51
+ 5 24239
= 24240 8
+ 15995 1
+ 1 15995
= 24242 24243
spec 15 13265 4034
spec 24244 51 24245
refl 24238
law 24247
subst 24241 24237 24230 24246 24248
+ 23904 1
+ 5 24242
= 24250 24251
spec 22 13265 22793
spec 24252 51 24253
subst 24229 24238 24231 24249 24254
subst 24229 24231 23902 24236 24255
s 23901
= 1 24228
+ 23901 0
s 24259
+ 23904 0
s 24261
= 24262 193
add0 23901
law 24264
refl 24260
law 24266
subst 24263 24259 23901 24265 24267
addS 23901 0
law 24269
subst 24229 24260 24257 24268 24270
refl 24227
law 24272
subst 24258 24227 24257 24271 24273
= 1480 193
= 1383 1
* 23572 1
* 22979 5
= 24278 1
+ 55 1090
+ 237 23628
= 24281 1
+ 1 1090
+ 5 23628
= 24284 8
spec 23804 1 23805
refl 24283
law 24287
subst 24285 1090 13265 24286 24288
+ 1 23628
= 24281 24290
refl 24280
law 24292
subst 24291 55 1 17200 24293
subst 24282 24283 23901 24289 24294
* 22979 1
+ 55 16497
= 24296 24297
spec 15426 112 15427
spec 24298 1 24299
subst 24279 24280 23901 24295 24300
= 1383 64
refl 1139
law 24303
subst 24302 256 23572 23778 24304
subst 24276 24277 23901 24301 24305
refl 1277
law 24307
subst 24275 1139 23901 24306 24308
subst 24226 24257 24227 24274 24309
subst 24226 24227 23902 24256 24310
refl 1279
law 24312
subst 24225 1277 23902 24311 24313
subst 23900 24218 23903 24223 24314
subst 23900 23903 23832 24217 24315
refl 1280
law 24317
subst 23899 1279 23832 24316 24318
subst 23428 23833 23438 23898 24319
subst 23428 23438 1284 23828 24320
gen 24321
gen 24322
gen 24323
gen 24324
mp 1289 23424 24325
intro 24326
imp 1258 22236
all 24328
imp 24329 89
all 24330
imp 24331 89
imp 204 24332
all 24333
spec 24333 1 4034
spec 92 1 4034
mp 92 24335 24336
intro 24337
imp 1138 22236
all 24339
imp 24340 89
all 24341
imp 24342 89
imp 1214 24343
imp 24333 24344
all 24345
imp 255 1267
all 24347
imp 24348 89
all 24349
imp 24350 89
imp 97 24351
ind 24333
* 6 112
s 24354
* 24355 1
* 333 0
s 24357
= 24356 24358
imp 24359 89
all 24360
imp 24361 89
imp 255 24362
all 24363
spec 24349 0 4034
spec 181 1 4034
imp 97 186
imp 1058 24367
imp 108 18610
imp 2275 24369
all 24370
spec 125 193 4034
spec 24371 0 24372
spec 24368 1 24373
mp 255 24374 4034
mp 97 24375 10892
mp 180 24366 24376
intro 24377
dne 24378
intro 24379
gen 24380
mp 24364 24365 24381
intro 24382
intro 24383
mp 24352 24353 24384
spec 21500 5 21501
mp 102 24386 21503
mp 1214 24387 4034
mp 204 4034 24388
* 6320 17
s 24390
= 22246 24391
imp 24392 89
all 24393
imp 24394 89
imp 12673 24395
all 24396
imp 24397 89
all 24398
imp 24399 89
* 1219 5
= 24401 22436
imp 24402 89
all 24403
imp 24404 89
imp 24405 89
all 24406
* 1333 5
= 24408 22447
imp 24409 89
all 24410
imp 24411 89
imp 24412 89
all 24413
imp 24414 89
imp 12630 24415
imp 12494 24416
imp 21047 24417
imp 21040 24418
imp 20635 21089
imp 1081 24420
all 24421
* 1499 5
s 22472
= 24423 24424
imp 24425 89
all 24426
imp 24427 89
imp 24428 89
all 24429
imp 24430 89
imp 1214 24431
imp 10982 24432
imp 24422 24433
imp 21085 24434
all 24435
= 231 525
imp 24437 89
all 24438
imp 24439 89
= 59 274
imp 24441 89
all 24442
imp 24443 89
imp 1199 24444
imp 1081 24445
all 24446
* 1531 5
* 20359 1
s 24449
= 24448 24450
imp 24451 89
all 24452
imp 24453 89
imp 24454 89
all 24455
imp 24456 89
imp 1214 24457
imp 1210 24458
imp 24447 24459
imp 24440 24460
all 24461
all 24462
spec 1235 112 4034
spec 24463 17 24464
spec 24436 17 24465
spec 24419 5 24466
mp 1195 24467 4034
mp 1206 24468 4034
spec 92 17 4034
mp 12438 24469 24470
mp 1552 24471 4034
* 22576 17
s 24473
= 22604 24474
imp 24475 89
all 24476
imp 24477 89
imp 3837 24478
all 24479
imp 24480 89
all 24481
imp 24482 89
* 21283 1
* 21299 17
s 24485
= 24484 24486
imp 24487 89
all 24488
imp 24489 89
imp 3230 24490
all 24491
imp 24492 89
all 24493
imp 24494 89
* 127 24474
+ 24496 17
* 22576 24497
s 24498
= 22604 24499
imp 24500 89
all 24501
imp 24502 89
imp 3837 24503
all 24504
* 17 22436
+ 24506 1
spec 24493 24507 4034
* 1531 1
= 24509 5
imp 24510 89
all 24511
imp 24512 89
s 22677
* 22294 24514
* 112 24514
+ 24516 5
* 6320 24517
s 24518
= 1 24499
* 22576 1
s 24521
* 127 24522
+ 24523 1
* 22576 24524
s 24525
* 22578 24522
= 24526 24527
* 21299 1
s 24529
* 5 24530
+ 24531 1
* 21299 24532
s 24533
* 21299 5
s 24535
* 24536 24530
= 24534 24537
all 24538
spec 1246 6320 4034
spec 24539 112 24540
spec 24528 5 24541
refl 24519
law 24543
subst 24520 24519 24515 24542 24544
imp 11248 89
* 22578 24474
= 22604 24547
imp 24548 89
all 24549
imp 24550 89
* 21299 263
s 24552
= 24509 24553
imp 24554 89
all 24555
imp 24556 89
* 24553 5
= 24509 24558
imp 24559 89
all 24560
imp 24561 89
imp 24557 24562
= 22528 17
imp 24564 89
all 24565
imp 24566 89
= 22528 69
imp 24568 89
all 24569
imp 24570 89
imp 24567 24571
all 24572
* 193 447
s 24574
spec 1101 24575 4034
spec 24573 22294 24576
spec 24563 24514 24577
= 24484 24553
imp 24579 89
all 24580
imp 24581 89
imp 2873 24582
spec 24583 1 4034
spec 209 127 6603
spec 1103 127 6605
mp 3837 24586 4034
mp 11822 24585 24587
mp 24546 24588 4034
mp 3257 24584 24589
mp 22608 24578 24590
mp 24551 4034 24591
intro 24592
* 21299 112
s 24594
* 24553 24595
= 24484 24596
imp 24597 89
all 24598
imp 24599 89
subst 6653 1 127 4034 6655
* 3185 1
= 24602 5
imp 24603 89
all 24604
imp 24605 89
* 24514 22294
= 1 24547
* 22578 1
* 1 22578
= 24609 24610
spec 66 22294 4034
spec 24611 24514 24612
refl 24515
law 24614
subst 24608 24515 24607 24613 24615
* 20329 1
= 24617 24474
imp 24618 89
all 24619
imp 24620 89
= 24602 24595
imp 24622 89
all 24623
imp 24624 89
* 24595 5
= 24602 24626
imp 24627 89
all 24628
imp 24629 89
imp 24625 24630
* 8138 1
= 24632 17
imp 24633 89
all 24634
imp 24635 89
= 24632 69
imp 24637 89
all 24638
imp 24639 89
imp 24636 24640
all 24641
spec 1101 20300 4034
spec 24642 24514 24643
spec 24631 22294 24644
* 20300 17
= 24646 24514
spec 24619 17 4034
mp 24647 24648 4034
intro 24649
mp 24621 24645 24650
subst 24606 24607 24515 24616 24651
subst 24600 127 1 24601 24652
mp 24551 4034 24653
intro 24654
mp 24546 24593 24655
intro 24656
dne 24657
subst 24513 24515 24519 24545 24658
intro 24659
gen 24660
mp 24505 24508 24661
intro 24662
mp 24495 4034 24663
intro 24664
gen 24665
mp 24404 4034 24666
intro 24667
dne 24668
mp 24483 4034 24669
intro 24670
gen 24671
mp 24407 24472 24672
intro 24673
dne 24674
mp 24400 4034 24675
intro 24676
gen 24677
mp 24331 24389 24678
intro 24679
dne 24680
intro 24681
intro 24682
gen 24683
mp 24346 24385 24684
mp 24334 24338 24685
intro 24686
intro 24687
gen 24688
gen 24689
mp 1276 24327 24690
intro 24691
s 148
* 17 24693
+ 24694 5
* 112 24695
s 24696
= 24697 1
* 17 17
* 5 24699
* 1 24700
+ 16761 13231
+ 24701 24702
+ 51 24703
s 1184
* 24705 24693
= 1 24706
= 24706 1
+ 51 13231
+ 51 16761
* 24709 24710
+ 51 13233
+ 51 15984
* 24712 24713
= 24714 1
+ 24701 13231
+ 24710 24716
* 5 23431
+ 24718 13233
+ 24713 24719
= 24720 1
+ 16761 24716
+ 51 24722
+ 15984 24719
+ 51 24724
= 24725 231
+ 24718 1
+ 15984 24727
+ 15984 1
+ 24718 24729
= 24728 24730
+ 16030 8
+ 16030 1
+ 5 24733
= 24732 24734
all 24735
spec 34 16761 4034
spec 24736 24701 24737
spec 24731 13231 24738
refl 24723
law 24740
subst 24726 24722 24703 24739 24741
+ 24713 1
+ 51 24729
= 24743 24744
spec 15080 16761 15081
spec 24745 24716 24746
subst 24721 24723 24704 24742 24747
* 51 24710
* 13231 24710
+ 24749 24750
* 51 24713
* 13233 24713
+ 24752 24753
= 24754 1
+ 24710 24750
+ 24713 24753
= 24757 24743
= 24753 1
+ 13231 24701
+ 13233 1
+ 1 13233
= 24761 24762
spec 15 13231 4034
spec 24763 24701 24764
* 13231 16761
+ 23724 24766
* 13233 51
* 13233 15984
+ 24768 24769
= 24770 1
+ 13231 24766
+ 13233 24769
= 24773 24761
= 24769 1
* 1 24699
* 5 24776
* 5 23430
* 17 24778
= 24779 1
* 64 24699
spec 16718 24699 16719
* 59 24699
* 69 23430
* 1 23430
= 24784 24785
refl 24783
law 24787
subst 24786 59 64 16764 24788
= 1 24784
spec 84 24699 16769
subst 24790 24783 24777 24791 24788
subst 24780 24783 24781 24789 24792
subst 24780 24781 24701 24782 24793
* 17 16761
* 5 24795
* 112 15984
* 17 24797
= 24798 70
= 24797 1
* 16761 17
* 15984 1
* 5 1090
= 24802 24803
spec 85 17 16531
spec 24804 17 24805
* 70 17
* 148 112
= 24808 13265
spec 13288 1 13289
refl 24807
law 24811
subst 24809 70 16761 24810 24812
= 1 24808
spec 23664 1 23665
spec 13256 17 24815
subst 24814 24807 24795 24816 24812
subst 24800 24807 24801 24813 24817
subst 24800 24801 24776 24806 24818
refl 24796
law 24820
subst 24799 24795 24776 24819 24821
spec 13299 16761 13300
subst 24775 24796 24777 24822 24823
subst 24775 24777 24701 24794 24824
refl 24772
law 24826
subst 24774 24766 24701 24825 24827
+ 1 24769
= 24770 24829
spec 53 13231 4034
refl 24767
law 24832
subst 24830 23724 13231 24831 24833
subst 24771 24772 24760 24828 24834
* 13233 231
+ 24768 13297
= 24836 24837
* 23450 8
* 23450 5
+ 24840 23658
= 24839 24841
all 24842
spec 74 13231 4034
spec 24843 51 24844
spec 24838 16761 24845
subst 24759 24767 24760 24835 24846
subst 24759 24760 24716 24765 24847
refl 24756
law 24849
subst 24758 24750 24716 24848 24850
+ 1 24753
= 24754 24852
= 24752 1
* 51 51
* 51 16761
+ 24855 24856
* 51 15984
+ 24855 24858
= 24859 1
+ 51 24856
+ 51 24858
= 24862 231
spec 56 16761 4034
refl 24861
law 24865
subst 24863 24856 16761 24864 24866
+ 1 24858
= 24859 24868
spec 56 51 4034
refl 24857
law 24871
subst 24869 24855 51 24870 24872
subst 24860 24861 24710 24867 24873
* 51 231
+ 24855 55
= 24875 24876
spec 16652 51 16653
spec 24877 16761 24878
subst 24854 24857 24710 24874 24879
refl 24751
law 24881
subst 24853 24749 24710 24880 24882
subst 24755 24756 24717 24851 24883
* 24712 1
+ 55 13297
= 24885 24886
spec 15426 13231 15427
spec 24887 24710 24888
subst 24715 24751 24717 24884 24889
subst 24715 24717 24704 24748 24890
* 24709 1237
* 24712 24693
= 24893 24885
= 24693 1
+ 16761 51
+ 1 15984
= 24729 24897
spec 15 16761 4034
spec 24898 51 24899
s 16761
+ 15984 51
= 1 24902
= 24902 1
+ 16761 0
s 24905
+ 15984 0
s 24907
= 24908 193
add0 16761
law 24910
refl 24906
law 24912
subst 24909 24905 16761 24911 24913
addS 16761 0
law 24915
subst 24904 24906 24901 24914 24916
refl 24896
law 24918
subst 24903 24896 24901 24917 24919
= 24693 193
refl 1237
law 24922
subst 24921 70 16761 24810 24923
subst 24895 24901 24896 24920 24924
subst 24895 24896 24710 24900 24925
refl 24892
law 24927
subst 24894 1237 24710 24926 24928
* 1 24693
= 24706 24930
= 24705 1
+ 13231 51
spec 24763 51 24764
s 13231
+ 13233 51
= 1 24936
= 24936 1
+ 13231 0
s 24939
+ 13233 0
s 24941
= 24942 193
add0 13231
law 24944
refl 24940
law 24946
subst 24943 24939 13231 24945 24947
addS 13231 0
law 24949
subst 24938 24940 24935 24948 24950
refl 24933
law 24952
subst 24937 24933 24935 24951 24953
= 24705 193
refl 1242
law 24956
subst 24955 69 13231 13290 24957
subst 24932 24935 24933 24954 24958
subst 24932 24933 24709 24934 24959
refl 1243
law 24961
subst 24931 1242 24709 24960 24962
subst 24708 24892 24711 24929 24963
subst 24708 24711 24704 24891 24964
subst 24707 1243 24704 24965 24962
+ 24703 51
+ 15984 13233
+ 24718 24968
+ 24969 51
= 24970 1
+ 51 24702
+ 24701 24972
+ 24718 231
+ 51 24727
= 24974 24975
* 17 23453
+ 24977 8
+ 24977 1
+ 5 24979
= 24978 24980
all 24981
spec 34 24701 4034
spec 24982 51 24983
spec 24976 24702 24984
+ 24702 51
+ 24701 24986
+ 24968 51
+ 24718 24988
= 24989 24727
= 24988 1
+ 16761 24709
+ 15984 231
= 24993 24744
spec 24736 51 24737
spec 24994 13231 24995
+ 16761 24933
+ 15984 24936
= 24998 24729
refl 24997
law 25000
subst 24999 24933 24709 24934 25001
+ 24968 1
+ 15984 24761
= 25003 25004
+ 16030 5
+ 25006 1
= 25007 24732
all 25008
spec 23 16761 4034
spec 25009 13231 25010
spec 25005 51 25011
subst 24991 24997 24992 25002 25012
subst 24991 24992 24972 24996 25013
refl 24987
law 25015
subst 24990 24986 24972 25014 25016
+ 24969 1
+ 24718 25003
= 25018 25019
+ 24977 5
+ 25021 1
= 25022 24978
all 25023
spec 23 24701 4034
spec 25024 24702 25025
spec 25020 51 25026
subst 24971 24987 24973 25017 25027
subst 24971 24973 24704 24985 25028
s 24703
= 1 24970
+ 24703 0
s 25032
+ 24969 0
s 25034
= 25035 193
add0 24703
law 25037
refl 25033
law 25039
subst 25036 25032 24703 25038 25040
addS 24703 0
law 25042
subst 24971 25033 25030 25041 25043
refl 24967
law 25045
subst 25031 24967 25030 25044 25046
= 24697 193
= 24696 1
* 1 13231
+ 25050 5
+ 1 25051
* 17 25052
* 5 13233
+ 25054 17
+ 5 25055
* 112 25056
= 25057 1
* 17 25051
+ 70 25059
* 112 25055
+ 148 25061
= 25062 1
+ 16761 25059
+ 15984 25061
= 25065 24729
= 25061 1
* 17 25050
+ 25068 69
* 112 25054
+ 25070 1184
= 25071 1
+ 24701 69
+ 24718 1184
= 25074 24727
refl 25073
law 25076
subst 25075 69 13231 13290 25077
+ 1 1184
= 25071 25079
= 25070 1
* 17 13231
* 1 25082
* 5 24099
= 25084 59
= 24099 1
* 13231 17
spec 13299 17 13300
* 69 17
= 24105 13265
refl 25089
law 25091
subst 25090 69 13231 13290 25092
= 1 24105
* 1184 1
* 112 70
= 25095 25096
spec 23664 5 23665
spec 25097 17 25098
subst 25094 25089 25082 25099 25092
subst 25086 25089 25087 25093 25100
subst 25086 25087 24700 25088 25101
refl 25083
law 25103
subst 25085 25082 24700 25102 25104
* 16761 13231
spec 24804 13231 24805
* 70 13231
* 148 13233
= 25109 23429
refl 25108
law 25111
subst 25110 70 16761 24810 25112
= 1 25109
spec 13256 13231 24815
subst 25114 25108 25068 25115 25112
subst 25081 25108 25106 25113 25116
subst 25081 25106 25083 25107 25117
subst 25081 25083 24701 25105 25118
refl 25069
law 25120
subst 25080 25068 24701 25119 25121
subst 25072 25073 24716 25078 25122
+ 25054 1
* 112 25124
+ 25070 1090
= 25125 25126
spec 23631 25050 23632
spec 25127 5 25128
subst 25067 25069 24716 25123 25129
refl 25064
law 25131
subst 25066 25059 24716 25130 25132
+ 1 25061
= 25062 25134
refl 25060
law 25136
subst 25135 70 16761 24810 25137
subst 25063 25064 24722 25133 25138
spec 23631 1 23632
spec 17181 25051 25140
subst 25058 25060 24722 25139 25141
subst 25058 24722 24703 24739 25142
= 24696 1090
= 24695 1
+ 25051 1
+ 25055 5
= 25147 1
+ 25050 13
+ 25054 8
+ 5 25124
= 25150 25151
* 17 23450
+ 25153 8
+ 25153 1
+ 5 25155
= 25154 25156
all 25157
spec 34 25050 4034
spec 25158 1 25159
spec 25152 5 25160
+ 25050 8
+ 25054 18
= 25163 25124
refl 25162
law 25165
subst 25164 8 13 23032 25166
+ 25055 1
+ 25054 25
= 25168 25169
+ 25153 5
+ 25171 1
= 25172 25154
all 25173
spec 23 25050 4034
spec 25174 5 25175
spec 25170 1 25176
subst 25148 25162 25149 25167 25177
subst 25148 25149 25052 25161 25178
= 24695 13
= 24694 1
* 5 24710
* 17 24713
= 25183 1
+ 5 25050
spec 22209 25050 22210
* 5 16761
+ 13100 25187
* 17 15984
+ 22846 25189
= 25190 1
+ 5 25187
+ 17 25189
= 25193 25
= 25189 1
* 64 17
spec 16718 17 16719
* 59 17
* 69 112
= 25199 13265
refl 25198
law 25201
subst 25200 59 64 16764 25202
= 1 25199
spec 84 17 16769
subst 25204 25198 25187 25205 25202
subst 25195 25198 25196 25203 25206
subst 25195 25196 25050 25197 25207
refl 25192
law 25209
subst 25194 25187 25050 25208 25210
+ 1 25189
= 25190 25212
refl 25188
law 25214
subst 25213 13100 5 22864 25215
subst 25191 25192 25185 25211 25216
spec 22871 16761 22872
subst 25184 25188 25185 25217 25218
subst 25184 25185 25051 25186 25219
= 24694 70
refl 1238
law 25222
subst 25221 1237 24710 24926 25223
subst 25181 25182 25051 25220 25224
refl 1239
law 25226
subst 25180 1238 25051 25225 25227
subst 25145 25146 25052 25179 25228
refl 1240
law 25230
subst 25144 1239 25052 25229 25231
subst 25049 25053 24703 25143 25232
refl 1241
law 25234
subst 25048 1240 24703 25233 25235
subst 24698 25030 24967 25047 25236
subst 24698 24967 24704 25029 25237
subst 24698 24704 1243 24966 25238
gen 25239
gen 25240
gen 25241
mp 1247 24692 25242
intro 25243
* 6133 5
* 20300 1
s 25246
= 25245 25247
imp 25248 89
all 25249
imp 25250 89
imp 25251 89
all 25252
imp 25253 89
= 58 263
imp 25255 89
all 25256
spec 21046 193 4034
spec 235 1 4034
mp 235 25258 25259
imp 1450 186
imp 20936 25261
spec 24371 17 24372
spec 25262 112 25263
+ 193 5
= 25265 17
spec 1256 5 4034
+ 6 17
= 25268 1
+ 51 13
+ 168 5
= 1 25271
= 25271 1
+ 51 17
+ 25274 5
= 25275 1
+ 51 18
= 25277 231
refl 15078
law 25279
subst 25278 8 13 23032 25280
+ 25274 1
+ 51 25
= 25282 25283
spec 15080 5 15081
spec 25284 1 25285
subst 25276 15078 25270 25281 25286
= 25271 13
= 168 1
+ 5 51
spec 22209 51 22210
+ 17 51
= 1 25292
= 25292 1
s 12857
s 12859
= 25296 193
refl 25295
law 25298
subst 25297 12857 5 13095 25299
addS 5 0
law 25301
subst 25294 25295 6 25300 25302
refl 25290
law 25304
subst 25293 25290 6 25303 25305
subst 25289 25290 15076 25291 25306
refl 7
law 25308
subst 25288 6 15076 25307 25309
subst 25273 15077 25270 25287 25310
subst 25272 7 25270 25311 25309
+ 231 5
spec 15080 1 15081
spec 15079 5 25314
= 25268 42
= 6 1
+ 1 51
spec 15 1 4034
spec 14 51 25319
= 1 25290
= 25290 1
+ 1 0
s 25323
= 25295 193
add0 1
law 25326
refl 25324
law 25328
subst 25325 25323 1 25327 25329
addS 1 0
law 25331
subst 25322 25324 193 25330 25332
refl 25318
law 25334
subst 25321 25318 193 25333 25335
subst 25317 25318 231 25320 25336
refl 25265
law 25338
subst 25316 193 231 25337 25339
subst 25269 25313 25270 25315 25340
subst 25269 25270 7 25312 25341
subst 25269 7 17 4034 25342
mp 25266 25267 25343
intro 25344
mp 1258 25264 25345
mp 2314 25346 4034
mp 12630 25260 25347
* 2837 5
s 24617
= 25349 25350
imp 25351 89
all 25352
imp 25353 89
imp 25354 89
all 25355
imp 25356 89
* 6133 1
* 6132 6132
* 6132 25359
s 25360
= 25358 25361
imp 25362 89
all 25363
= 231 6132
imp 25365 89
all 25366
imp 25367 89
spec 1182 1215 4034
spec 14065 263 14066
mp 14055 25370 14068
mp 21085 25371 4034
mp 25368 25369 25372
* 9959 5
s 24602
= 25374 25375
imp 25376 89
all 25377
imp 25378 89
imp 25379 89
all 25380
imp 25381 89
* 409 17
* 409 2836
* 25383 25384
+ 25385 5
* 2837 25386
= 25387 25350
imp 25388 89
all 25389
imp 25390 89
* 256 6132
* 18047 25392
+ 25393 1
spec 25380 25394 4034
* 6133 25394
* 20300 25393
s 25397
= 25396 25398
spec 25389 25393 4034
= 25387 1
* 6133 25393
+ 25402 25358
* 2837 25385
+ 25404 25349
= 25405 1
+ 25402 25361
* 2836 2836
* 2836 25408
s 25409
+ 25404 25410
= 25411 1
* 1332 25393
s 25413
+ 25402 25414
* 6173 25385
s 25416
+ 25404 25417
= 25418 1
+ 6133 1332
* 25420 25393
s 25421
+ 2837 6173
* 25423 25385
s 25424
* 1 25385
s 25426
= 25425 25427
= 1 20329
= 20329 1
+ 256 168
* 25431 447
s 25432
+ 409 256
* 25434 525
s 25435
= 25436 1
+ 6132 1332
s 25438
= 1 25423
+ 2837 1
+ 2836 1
s 25442
= 25441 25443
spec 11 6132 4034
spec 25444 1332 25445
refl 25420
law 25447
subst 25440 25420 25439 25446 25448
= 25436 193
* 25434 1
+ 1386 1139
= 25451 25452
+ 370 5
* 25454 1
+ 14194 59
= 25455 25456
all 25457
spec 80 256 4034
spec 25458 168 25459
spec 25453 447 25460
refl 25433
law 25462
subst 25450 25432 25438 25461 25463
subst 25437 25439 25420 25449 25464
s 13879
= 20329 25466
s 2004
= 1 25434
addS 256 17
law 25470
refl 25431
law 25472
subst 25469 25431 25468 25471 25473
= 370 193
+ 409 112
= 1 25476
refl 2004
law 25478
subst 25477 2004 127 4034 25479
refl 409
law 25481
subst 25475 127 2004 25480 25482
subst 23000 25468 25431 25474 25483
refl 20300
law 25485
subst 25467 409 25431 25484 25486
subst 25430 25433 25420 25465 25487
subst 25429 20300 25420 25488 25486
refl 25422
law 25490
subst 25428 25420 20300 25489 25491
+ 25402 25413
s 25493
+ 25404 25416
s 25495
= 25496 193
= 1 25424
* 25423 1
* 2837 1
* 6173 1
+ 25500 25501
= 25499 25502
+ 9959 5
* 25504 1
* 9959 1
+ 25506 59
= 25505 25507
all 25508
spec 80 6133 4034
spec 25509 1332 25510
spec 25503 25393 25511
refl 25421
law 25513
subst 25498 25421 25493 25512 25514
refl 25494
law 25516
subst 25497 25493 25421 25515 25517
addS 25402 25413
law 25519
subst 25419 25494 25422 25518 25520
subst 25419 25422 25398 25492 25521
+ 25404 193
= 25411 25523
= 1 25416
= 25416 1
* 168 18047
* 447 25392
* 25527 25528
* 525 25384
* 1 25530
= 25531 25409
* 256 25383
= 1 25533
= 25533 1
* 256 347
* 409 19555
= 25537 1386
refl 25536
law 25539
subst 25538 347 447 4034 25540
+ 25054 15984
+ 13231 25542
+ 5 25543
= 1 25537
= 25537 1
+ 5 13231
* 23572 25547
* 22979 23433
= 25549 1
+ 25547 25542
+ 23433 1
+ 17 24761
= 25552 25553
spec 22752 13231 22753
spec 25554 25542 25555
* 51 25547
* 112 25547
+ 25557 25558
* 51 23433
* 127 23433
+ 25560 25561
= 25562 1
+ 25547 25558
+ 23433 25561
= 25565 25552
= 25561 1
+ 15984 25054
+ 1 16030
= 24733 25569
spec 15 15984 4034
spec 25570 25054 25571
* 112 13231
+ 148 25573
* 127 13233
+ 146 25575
= 25576 1
+ 15984 25573
+ 16030 25575
= 25579 24733
= 25575 1
* 5 1184
* 17 17837
= 25583 70
refl 25582
law 25585
subst 25584 1184 13233 23806 25586
* 15984 17
* 16030 1
* 17 16497
= 25589 25590
spec 13257 112 13258
spec 25591 17 25592
* 148 17
* 146 112
= 25595 13265
refl 25594
law 25597
subst 25596 148 15984 24138 25598
= 1 25595
* 146 1
* 127 70
= 25601 25602
spec 16482 5 16483
spec 25603 17 25604
subst 25600 25594 25573 25605 25598
subst 25581 25594 25588 25599 25606
subst 25581 25588 25582 25593 25607
subst 25581 25582 25054 25587 25608
refl 25578
law 25610
subst 25580 25573 25054 25609 25611
+ 1 25575
= 25576 25613
refl 25574
law 25615
subst 25614 148 15984 24138 25616
subst 25577 25578 25568 25612 25617
* 127 25
+ 146 16497
= 25619 25620
* 263 8
+ 13261 16534
= 25622 25623
all 25624
spec 74 112 4034
spec 25625 5 25626
spec 25621 13231 25627
subst 25567 25574 25568 25618 25628
subst 25567 25568 25542 25572 25629
refl 25564
law 25631
subst 25566 25558 25542 25630 25632
+ 1 25561
= 25562 25634
= 25560 1
* 51 13231
+ 237 25637
+ 6106 24183
= 25639 1
+ 5 25637
+ 17 24183
= 25642 25
spec 56 13231 4034
refl 25641
law 25645
subst 25643 25637 13231 25644 25646
+ 1 24183
= 25639 25648
refl 25638
law 25650
subst 25649 237 5 16819 25651
subst 25640 25641 25547 25647 25652
spec 24203 13231 24204
subst 25636 25638 25547 25653 25654
refl 25559
law 25656
subst 25635 25557 25547 25655 25657
subst 25563 25564 25551 25633 25658
spec 24298 25547 24299
subst 25550 25559 25551 25659 25660
subst 25550 25551 25544 25556 25661
* 23572 347
* 22979 19555
= 25664 24296
= 19555 1
* 25274 5
* 23572 17
= 25668 1
+ 237 69
+ 6106 1184
= 25671 1
+ 5 69
+ 17 1184
= 25674 25
refl 25673
law 25676
subst 25675 69 13231 13290 25677
= 25671 25079
refl 25670
law 25680
subst 25679 237 5 16819 25681
subst 25672 25673 25547 25678 25682
= 24277 24280
spec 15426 17 15427
spec 25684 5 25685
subst 25669 25670 25547 25683 25686
= 19555 16761
= 256 1
spec 20751 51 20752
= 1 23761
= 23761 1
= 23765 193
add0 17
law 25694
refl 25296
law 25696
subst 25693 12859 17 25695 25697
addS 17 0
law 25699
subst 25692 25296 168 25698 25700
refl 25292
law 25702
subst 25691 25292 168 25701 25703
subst 25689 25292 25274 25690 25704
refl 347
law 25706
subst 25688 168 25274 25705 25707
subst 25666 25667 25547 25687 25708
refl 25663
law 25710
subst 25665 347 25547 25709 25711
* 1 19555
= 25537 25713
subst 25714 256 23572 23778 25540
subst 25546 25663 25548 25712 25715
subst 25546 25548 25544 25662 25716
subst 25545 25536 25544 25717 25540
+ 5 15984
* 25274 25719
+ 17 16030
* 23572 25721
= 25722 1
+ 13231 25054
+ 25719 25724
+ 13233 25153
+ 25721 25726
= 25727 1
+ 15984 25724
+ 5 25729
+ 16030 25726
+ 17 25731
= 25732 25
= 25731 1
+ 13231 25568
+ 16030 25153
+ 13233 25736
= 25737 24761
refl 25735
law 25739
subst 25738 25568 25542 25572 25740
+ 16030 24761
+ 13233 24733
= 25742 25743
+ 15986 8
+ 15986 1
+ 5 25746
= 25745 25747
all 25748
spec 34 15984 4034
spec 25749 13231 25750
spec 25744 25054 25751
subst 25734 25735 25543 25741 25752
refl 25730
law 25754
subst 25733 25729 25543 25753 25755
+ 25721 1
+ 17 24733
= 25757 25758
spec 22752 15984 22753
spec 25759 25724 25760
subst 25728 25730 25544 25756 25761
* 51 25719
* 17 25719
+ 25763 25764
* 51 25721
* 112 25721
+ 25766 25767
= 25768 1
+ 25719 25764
+ 25721 25767
= 25771 25757
= 25767 1
+ 69 25189
* 112 16030
+ 1184 25775
= 25776 1
+ 13231 25189
+ 13233 25775
= 25779 24761
= 25775 1
* 13231 112
spec 13299 112 13300
* 1184 127
= 25784 16575
refl 25199
law 25786
subst 25785 69 13231 13290 25787
= 1 25784
spec 25097 112 25098
subst 25789 25199 25189 25790 25787
subst 25781 25199 25782 25788 25791
subst 25781 25782 25054 25783 25792
refl 25778
law 25794
subst 25780 25189 25054 25793 25795
+ 1 25775
= 25776 25797
refl 25774
law 25799
subst 25798 69 13231 13290 25800
subst 25777 25778 25724 25796 25801
* 112 25
+ 1184 1090
= 25803 25804
spec 23631 5 23632
spec 25805 15984 25806
subst 25773 25774 25724 25802 25807
refl 25770
law 25809
subst 25772 25764 25724 25808 25810
+ 1 25767
= 25768 25812
= 25766 1
+ 237 24858
* 51 16030
+ 6106 25816
= 25817 1
+ 5 24858
+ 17 25816
= 25820 25
spec 56 15984 4034
refl 25819
law 25823
subst 25821 24858 15984 25822 25824
+ 1 25816
= 25817 25826
refl 25815
law 25828
subst 25827 237 5 16819 25829
subst 25818 25819 25719 25825 25830
spec 24203 15984 24204
subst 25814 25815 25719 25831 25832
refl 25765
law 25834
subst 25813 25763 25719 25833 25835
subst 25769 25770 25725 25811 25836
spec 25684 25719 25685
subst 25723 25765 25725 25837 25838
subst 25723 25725 25544 25762 25839
* 25274 18047
* 23572 25383
= 25842 24277
= 25383 1
* 23572 5
* 22979 17
= 25846 1
+ 237 148
+ 6106 146
= 25849 1
+ 5 148
+ 17 146
= 25852 25
refl 25851
law 25854
subst 25853 148 15984 24138 25855
+ 1 146
= 25849 25857
refl 25848
law 25859
subst 25858 237 5 16819 25860
subst 25850 25851 25719 25856 25861
spec 24298 5 24299
subst 25847 25848 25719 25862 25863
= 25383 16761
refl 18047
law 25866
subst 25865 256 23572 23778 25867
subst 25844 25845 25719 25864 25868
refl 25841
law 25870
subst 25843 18047 25719 25869 25871
* 1 25383
= 25533 25873
refl 25527
law 25875
subst 25874 168 25274 25705 25876
subst 25535 25841 25720 25872 25877
subst 25535 25720 25544 25840 25878
subst 25535 25544 25536 25718 25879
subst 25535 25536 6132 25541 25880
subst 25534 25527 6132 25881 25876
* 2836 1
= 25883 25409
= 1 25530
= 25530 1
* 447 256
* 25887 6132
* 525 409
* 25889 2836
* 1 2836
= 25890 25891
spec 13893 256 13894
refl 25888
law 25894
subst 25892 25887 6132 25893 25895
= 1 25890
* 25889 1
* 525 1386
= 25898 25899
spec 13924 256 13925
spec 25900 6132 25901
subst 25897 25888 25528 25902 25895
subst 25886 25888 25359 25896 25903
refl 25528
law 25905
subst 25885 25528 25359 25904 25906
refl 25360
law 25908
subst 25884 25359 25528 25907 25909
subst 25532 6132 25527 25882 25910
* 25383 1
* 6173 25912
* 25533 13213
= 25913 25914
* 20284 59
* 1383 17034
= 25916 25917
all 25918
* 15339 59
* 1925 70
= 25920 25921
all 25922
all 25923
spec 1190 168 4034
spec 25924 447 25925
spec 25919 18047 25926
spec 25915 25392 25927
subst 25526 25529 25360 25911 25928
refl 25413
law 25930
subst 25525 25413 25360 25929 25931
refl 25407
law 25933
subst 25524 25360 25413 25932 25934
subst 25412 25415 25398 25522 25935
+ 25404 1
= 25405 25937
refl 25403
law 25939
subst 25938 25358 25361 4034 25940
subst 25406 25407 25398 25936 25941
+ 25385 1
* 2837 25943
+ 25404 25500
= 25944 25945
* 9959 8
+ 25374 25506
= 25947 25948
all 25949
spec 74 6133 4034
spec 25950 25393 25951
spec 25946 1 25952
subst 25401 25403 25398 25942 25953
mp 25399 25400 25954
intro 25955
mp 25391 25395 25956
intro 25957
mp 25382 4034 25958
intro 25959
gen 25960
mp 25364 25373 25961
intro 25962
dne 25963
mp 25357 4034 25964
intro 25965
gen 25966
mp 25257 25348 25967
intro 25968
dne 25969
mp 25254 4034 25970
intro 25971
gen 25972
mp 1213 4034 25973
intro 25974
dne 25975
intro 25976
intro 25977
intro 25978
intro 25979
gen 25980
gen 25981
gen 25982
gen 25983
mp 1236 25244 25984
intro 25985
* 17837 69
= 25987 1
* 112 83
* 112 69
* 127 25990
= 25991 1
* 112 16717
* 146 148
= 1 25994
spec 25603 70 25604
refl 1186
law 25997
subst 25995 1186 25993 25996 25998
= 25991 16497
= 25990 1
* 17 148
= 1 26002
= 26002 1
= 26002 70
refl 16717
law 26006
subst 26005 70 16761 24810 26007
subst 26004 25187 25050 25208 26008
subst 26003 16717 25050 26009 26007
* 17 64
= 25573 1
* 1 69
= 25582 59
refl 26013
law 26015
subst 26014 69 13231 13290 26016
* 16761 5
spec 24804 5 24805
* 70 5
= 25594 16761
refl 26020
law 26022
subst 26021 70 16761 24810 26023
= 1 25594
spec 13256 5 24815
subst 26025 26020 26011 26026 26023
subst 26012 26020 26018 26024 26027
subst 26012 26018 26013 26019 26028
subst 26012 26013 25050 26017 26029
= 25990 1090
refl 83
law 26032
subst 26031 59 64 16764 26033
subst 26001 26011 25050 26030 26034
subst 26001 25050 16717 26010 26035
refl 25989
law 26037
subst 26000 83 16717 26036 26038
subst 25992 25993 1186 25999 26039
spec 24114 59 24115
subst 25988 25989 1186 26040 26041
gen 26042
gen 26043
gen 26044
gen 26045
mp 1191 25986 26046
intro 26047
spec 1173 1 4034
mp 1081 26049 4034
* 17 24699
s 26051
= 1952 26052
imp 26053 89
all 26054
imp 26055 89
s 59
* 6 26057
= 26058 1177
spec 26054 26057 4034
s 64
* 193 26061
* 1 1
* 1 26063
s 26064
= 26062 26065
subst 12429 5 193 4034 12659
* 6 5
s 26068
* 19962 26069
= 26070 1
+ 26063 26064
+ 26063 26072
+ 26063 26073
+ 1 26074
+ 1 26075
+ 1 26076
+ 51 26077
+ 51 26078
* 193 193
* 193 26080
s 26081
* 6 6
* 6 26083
s 26084
= 1 26085
= 26085 1
+ 26078 51
+ 1175 1176
+ 1175 26089
+ 1175 26090
+ 5 26091
+ 5 26092
+ 5 26093
+ 51 26094
+ 26095 51
= 26096 1
+ 26077 51
+ 51 26098
+ 26094 51
+ 51 26100
= 26101 231
= 26100 1
+ 51 26076
+ 1 26104
spec 24233 26076 24235
+ 26076 51
+ 1 26107
+ 26093 51
+ 5 26109
= 26110 8
= 26109 1
+ 51 26075
+ 1 26113
spec 24233 26075 24235
+ 26075 51
+ 1 26116
+ 26092 51
+ 5 26118
= 26119 8
= 26118 1
+ 51 26074
+ 1 26122
spec 24233 26074 24235
+ 26074 51
+ 1 26125
+ 26091 51
+ 5 26127
= 26128 8
= 26127 1
+ 51 26073
+ 26063 26131
+ 1175 231
+ 1175 1
+ 51 26134
= 26133 26135
+ 24699 8
+ 24699 1
+ 5 26138
= 26137 26139
all 26140
spec 34 26063 4034
spec 26141 51 26142
spec 26136 26073 26143
+ 26073 51
+ 26063 26145
+ 26090 51
+ 1175 26147
= 26148 26134
= 26147 1
+ 51 26072
+ 26063 26151
spec 26136 26072 26143
+ 26072 51
+ 26063 26154
+ 26089 51
+ 1175 26156
= 26157 26134
= 26156 1
+ 51 26064
+ 26063 26160
spec 26136 26064 26143
+ 26064 51
+ 26063 26163
+ 1176 51
+ 1175 26165
= 26166 26134
+ 1176 1
+ 1 1176
= 26168 26169
spec 15 26064 4034
spec 26170 51 26171
refl 26164
law 26173
subst 26167 26163 26160 26172 26174
+ 26089 1
+ 1175 26168
= 26176 26177
+ 24699 5
+ 26179 1
= 26180 26137
all 26181
spec 23 26063 4034
spec 26182 26064 26183
spec 26178 51 26184
subst 26159 26164 26161 26175 26185
subst 26159 26161 26151 26162 26186
refl 26155
law 26188
subst 26158 26154 26151 26187 26189
+ 26090 1
+ 1175 26176
= 26191 26192
spec 26182 26072 26183
spec 26193 51 26194
subst 26150 26155 26152 26190 26195
subst 26150 26152 26131 26153 26196
refl 26146
law 26198
subst 26149 26145 26131 26197 26199
+ 26091 1
+ 1175 26191
= 26201 26202
spec 26182 26073 26183
spec 26203 51 26204
subst 26130 26146 26132 26200 26205
subst 26130 26132 26122 26144 26206
refl 26126
law 26208
subst 26129 26125 26122 26207 26209
+ 26092 1
+ 5 26201
= 26211 26212
spec 22 26074 22793
spec 26213 51 26214
subst 26121 26126 26123 26210 26215
subst 26121 26123 26113 26124 26216
refl 26117
law 26218
subst 26120 26116 26113 26217 26219
+ 26093 1
+ 5 26211
= 26221 26222
spec 22 26075 22793
spec 26223 51 26224
subst 26112 26117 26114 26220 26225
subst 26112 26114 26104 26115 26226
refl 26108
law 26228
subst 26111 26107 26104 26227 26229
+ 26094 1
+ 5 26221
= 26231 26232
spec 22 26076 22793
spec 26233 51 26234
subst 26103 26108 26105 26230 26235
subst 26103 26105 26078 26106 26236
refl 26099
law 26238
subst 26102 26098 26078 26237 26239
+ 26095 1
+ 51 26231
= 26241 26242
spec 15080 26077 15081
spec 26243 51 26244
subst 26097 26099 26079 26240 26245
s 26078
= 1 26096
+ 26078 0
s 26249
+ 26095 0
s 26251
= 26252 193
add0 26078
law 26254
refl 26250
law 26256
subst 26253 26249 26078 26255 26257
addS 26078 0
law 26259
subst 26097 26250 26247 26258 26260
refl 26088
law 26262
subst 26248 26088 26247 26261 26263
= 26085 193
= 26084 1
+ 1 26063
+ 1 26267
+ 51 26268
* 231 26269
+ 5 1175
+ 5 26271
+ 51 26272
* 15076 26273
= 26274 1
+ 1 26073
+ 26269 26276
+ 5 26090
+ 26273 26278
= 26279 1
+ 26268 26276
+ 51 26281
+ 26272 26278
+ 51 26283
= 26284 231
= 26283 1
+ 26267 26276
+ 1 26287
+ 26271 26278
+ 5 26289
= 26290 8
= 26289 1
+ 26063 26276
+ 1 26293
+ 1175 26278
+ 5 26295
= 26296 8
+ 1175 8
+ 5 26134
= 26298 26299
spec 26141 1 26142
spec 26300 26073 26301
refl 26294
law 26303
subst 26297 26293 26075 26302 26304
+ 26271 1
= 26306 26299
spec 22 26063 22793
spec 26307 26276 26308
subst 26292 26294 26076 26305 26309
refl 26288
law 26311
subst 26291 26287 26076 26310 26312
+ 26272 1
+ 5 26306
= 26314 26315
spec 22 26267 22793
spec 26316 26276 26317
subst 26286 26288 26077 26313 26318
refl 26282
law 26320
subst 26285 26281 26077 26319 26321
+ 26273 1
+ 51 26314
= 26323 26324
spec 15080 26268 15081
spec 26325 26276 26326
subst 26280 26282 26078 26322 26327
* 51 26269
* 1 26269
+ 26329 26330
* 51 26273
* 5 26273
+ 26332 26333
= 26334 1
+ 26269 26330
+ 26273 26333
= 26337 26323
= 26333 1
* 1 26268
+ 52 26340
* 5 26272
+ 13100 26342
= 26343 1
+ 1 26340
+ 5 26342
= 26346 8
= 26342 1
* 1 26267
+ 26063 26349
* 5 26271
+ 1175 26351
= 26352 26134
* 5 8
+ 1175 59
= 26354 26355
spec 73 1 22892
spec 26356 26063 26357
refl 26350
law 26359
subst 26353 26349 26072 26358 26360
spec 26356 26267 26357
subst 26348 26350 26073 26361 26362
refl 26345
law 26364
subst 26347 26340 26073 26363 26365
+ 1 26342
= 26343 26367
refl 26341
law 26369
subst 26368 52 1 13103 26370
subst 26344 26345 26276 26366 26371
spec 22906 26268 22907
subst 26339 26341 26276 26372 26373
refl 26336
law 26375
subst 26338 26330 26276 26374 26376
+ 1 26333
= 26334 26378
= 26332 1
* 51 26268
+ 24855 26381
* 51 26272
+ 24855 26383
= 26384 1
+ 51 26381
+ 51 26383
= 26387 231
= 26383 1
* 51 26267
+ 55 26390
* 51 26271
+ 237 26392
= 26393 1
+ 1 26390
+ 5 26392
= 26396 8
= 26392 1
* 51 26063
+ 55 26399
* 51 1175
+ 237 26401
= 26402 1
+ 1 26399
+ 5 26401
= 26405 8
spec 56 26063 4034
refl 26404
law 26408
subst 26406 26399 26063 26407 26409
+ 1 26401
= 26402 26411
refl 26400
law 26413
subst 26412 55 1 17200 26414
subst 26403 26404 26267 26410 26415
spec 16652 1 16653
spec 16651 26063 26417
subst 26398 26400 26267 26416 26418
refl 26395
law 26420
subst 26397 26390 26267 26419 26421
+ 1 26392
= 26393 26423
refl 26391
law 26425
subst 26424 55 1 17200 26426
subst 26394 26395 26268 26422 26427
spec 16651 26267 26417
subst 26389 26391 26268 26428 26429
refl 26386
law 26431
subst 26388 26381 26268 26430 26432
+ 1 26383
= 26384 26434
refl 26382
law 26436
subst 26435 24855 51 24870 26437
subst 26385 26386 26269 26433 26438
spec 24877 26268 24878
subst 26380 26382 26269 26439 26440
refl 26331
law 26442
subst 26379 26329 26269 26441 26443
subst 26335 26336 26277 26377 26444
spec 15426 1 15427
spec 15425 26269 26446
subst 26275 26331 26277 26445 26447
subst 26275 26277 26078 26328 26448
* 231 26080
* 15076 26083
= 26451 15423
= 26083 1
* 231 231
* 15076 15076
= 26455 1
+ 231 26267
spec 15079 26267 25314
* 1 231
+ 24875 26459
* 51 15076
* 5 15076
+ 26461 26462
= 26463 1
+ 231 26459
+ 15076 26462
= 26466 15077
= 26462 1
+ 52 26063
+ 13100 1175
+ 1 1175
= 26470 26471
refl 26469
law 26473
subst 26472 52 1 13103 26474
spec 22906 1 22907
subst 26468 26469 26267 26475 26476
refl 26465
law 26478
subst 26467 26459 26267 26477 26479
+ 1 26462
= 26463 26481
= 26461 1
+ 24855 237
= 26484 1
+ 51 55
+ 51 237
= 26487 231
refl 26486
law 26489
subst 26488 55 1 17200 26490
+ 1 237
= 26484 26492
refl 24876
law 26494
subst 26493 24855 51 24870 26495
subst 26485 26486 231 26491 26496
spec 24877 1 24878
subst 26483 24876 231 26497 26498
refl 26460
law 26500
subst 26482 24875 231 26499 26501
subst 26464 26465 26457 26480 26502
spec 15425 231 26446
subst 26456 26460 26457 26503 26504
subst 26456 26457 26269 26458 26505
* 231 193
* 15076 6
= 26508 15423
refl 26507
law 26510
subst 26509 193 231 25337 26511
* 1 6
= 26083 26513
refl 26080
law 26515
subst 26514 193 231 25337 26516
subst 26453 26507 26454 26512 26517
subst 26453 26454 26269 26506 26518
refl 26450
law 26520
subst 26452 26080 26269 26519 26521
* 1 26083
= 26084 26523
refl 26081
law 26525
subst 26524 193 231 25337 26526
subst 26266 26450 26270 26522 26527
subst 26266 26270 26078 26449 26528
refl 26082
law 26530
subst 26265 26081 26078 26529 26531
subst 26087 26247 26088 26264 26532
subst 26087 26088 26079 26246 26533
subst 26086 26082 26079 26534 26531
+ 51 231
+ 51 26267
* 26536 26537
+ 51 15076
+ 51 26271
* 26539 26540
= 26541 1
+ 1 26276
+ 51 26543
+ 26537 26544
+ 5 26278
+ 51 26546
+ 26540 26547
= 26548 1
+ 26267 26544
+ 51 26550
+ 26271 26547
+ 51 26552
= 26553 231
= 26552 1
+ 26063 26544
+ 1 26556
+ 1175 26547
+ 5 26558
= 26559 8
= 26558 1
+ 26063 26543
+ 51 26562
+ 1175 26546
+ 51 26564
= 26565 231
= 26564 1
spec 26300 26276 26301
subst 26567 26294 26076 26305 26568
refl 26563
law 26570
subst 26566 26562 26076 26569 26571
spec 26136 26543 26143
subst 26561 26563 26104 26572 26573
refl 26557
law 26575
subst 26560 26556 26104 26574 26576
spec 26307 26544 26308
subst 26555 26557 26105 26577 26578
subst 26555 26105 26078 26106 26579
refl 26551
law 26581
subst 26554 26550 26078 26580 26582
+ 26540 1
+ 51 26306
= 26584 26585
spec 15080 26267 15081
spec 26586 26544 26587
subst 26549 26551 26079 26583 26588
* 51 26537
* 231 26537
+ 26590 26591
* 51 26540
* 15076 26540
+ 26593 26594
= 26595 1
+ 26537 26591
+ 26540 26594
= 26598 26584
= 26594 1
+ 1 26072
+ 26537 26601
+ 5 26089
+ 26540 26603
= 26604 1
+ 26267 26601
+ 51 26606
+ 26271 26603
+ 51 26608
= 26609 231
= 26608 1
+ 26063 26601
+ 1 26612
+ 1175 26603
+ 5 26614
= 26615 8
spec 26300 26072 26301
refl 26613
law 26618
subst 26616 26612 26276 26617 26619
spec 26307 26601 26308
subst 26611 26613 26543 26620 26621
refl 26607
law 26623
subst 26610 26606 26543 26622 26624
spec 26586 26601 26587
subst 26605 26607 26544 26625 26626
* 1 26537
+ 26590 26628
* 5 26540
+ 26593 26630
= 26631 1
+ 26537 26628
+ 26540 26630
= 26634 26584
= 26630 1
+ 52 26349
+ 13100 26351
= 26638 1
+ 1 26349
+ 5 26351
= 26641 8
refl 26640
law 26643
subst 26642 26349 26072 26358 26644
+ 1 26351
= 26638 26646
refl 26637
law 26648
subst 26647 52 1 13103 26649
subst 26639 26640 26601 26645 26650
spec 22906 26267 22907
subst 26636 26637 26601 26651 26652
refl 26633
law 26654
subst 26635 26628 26601 26653 26655
+ 1 26630
= 26631 26657
= 26593 1
+ 24855 26390
+ 24855 26392
= 26661 1
+ 51 26390
+ 51 26392
= 26664 231
refl 26663
law 26666
subst 26665 26390 26267 26419 26667
= 26661 26423
refl 26660
law 26670
subst 26669 24855 51 24870 26671
subst 26662 26663 26537 26668 26672
spec 24877 26267 24878
subst 26659 26660 26537 26673 26674
refl 26629
law 26676
subst 26658 26590 26537 26675 26677
subst 26632 26633 26602 26656 26678
spec 15425 26537 26446
subst 26600 26629 26602 26679 26680
subst 26600 26602 26544 26627 26681
refl 26597
law 26683
subst 26599 26591 26544 26682 26684
+ 1 26594
= 26595 26686
refl 26592
law 26688
subst 26687 26590 26537 26675 26689
subst 26596 26597 26545 26685 26690
* 26539 1
+ 55 15423
= 26692 26693
spec 15426 231 15427
spec 26694 26537 26695
subst 26542 26592 26545 26691 26696
subst 26542 26545 26079 26589 26697
* 193 1
s 26699
* 26536 26700
* 26539 26069
= 26702 26692
= 26069 1
+ 26267 51
+ 26271 51
= 26706 1
+ 51 26063
+ 1 26708
spec 24233 26063 24235
+ 26063 51
+ 1 26711
+ 1175 51
+ 5 26713
= 26714 8
= 26134 26471
spec 15 26063 4034
spec 26716 51 26717
refl 26712
law 26719
subst 26715 26711 26708 26718 26720
spec 26307 51 26308
subst 26707 26712 26709 26721 26722
subst 26707 26709 26537 26710 26723
s 26267
= 1 26706
+ 26267 0
s 26727
+ 26271 0
s 26729
= 26730 193
add0 26267
law 26732
refl 26728
law 26734
subst 26731 26727 26267 26733 26735
addS 26267 0
law 26737
subst 26707 26728 26725 26736 26738
refl 26705
law 26740
subst 26726 26705 26725 26739 26741
= 26069 193
= 26068 1
* 231 1
* 15076 5
= 26746 1
+ 55 26063
+ 237 1175
= 26749 26471
refl 26748
law 26751
subst 26750 55 1 17200 26752
spec 15425 1 26446
subst 26747 26748 26267 26753 26754
= 26068 64
refl 26699
law 26757
subst 26756 193 231 25337 26758
subst 26744 26745 26267 26755 26759
refl 26700
law 26761
subst 26743 26699 26267 26760 26762
subst 26704 26725 26705 26742 26763
subst 26704 26705 26537 26724 26764
refl 26701
law 26766
subst 26703 26700 26537 26765 26767
* 1 26069
= 26070 26769
s 193
= 19962 1
+ 231 51
+ 15076 51
= 26774 1
+ 51 25318
+ 51 25290
= 26777 231
refl 26776
law 26779
subst 26778 25318 231 25320 26780
spec 15079 51 25314
subst 26775 26776 26536 26781 26782
s 231
= 1 26774
+ 231 0
s 26786
+ 15076 0
s 26788
= 26789 193
add0 231
law 26791
refl 26787
law 26793
subst 26790 26786 231 26792 26794
addS 231 0
law 26796
subst 26775 26787 26784 26795 26797
refl 26773
law 26799
subst 26785 26773 26784 26798 26800
= 19962 193
refl 26771
law 26803
subst 26802 193 231 25337 26804
subst 26772 26784 26773 26801 26805
subst 26772 26773 26536 26783 26806
* 26771 26700
refl 26808
law 26809
subst 26770 26771 26536 26807 26810
subst 26071 26701 26538 26768 26811
subst 26071 26538 26079 26698 26812
subst 26071 26079 26082 26535 26813
subst 26066 193 5 26067 26814
mp 26059 26060 26815
intro 26816
mp 26056 4034 26817
intro 26818
gen 26819
mp 196 26050 26820
intro 26821
dne 26822
intro 26823
gen 26824
mp 1183 26048 26825
intro 26826
spec 13146 1 13147
mp 1081 26828 4034
mp 10691 26829 10926
intro 26830
mp 192 10938 26831
intro 26832
gen 26833
mp 1174 26827 26834
intro 26835
imp 1161 89
all 26837
= 21521 17
imp 26839 89
all 26840
imp 26841 89
imp 26842 89
imp 1431 26843
imp 26844 89
imp 26845 89
all 26846
imp 26847 89
* 193 5
spec 1151 26849 4034
spec 26848 17 26850
imp 1439 89
all 26852
imp 26853 89
spec 26852 1 4034
imp 21528 1439
* 1216 1
+ 26857 5
= 26858 447
imp 26859 89
all 26860
imp 26861 89
imp 26862 89
imp 5826 26863
imp 26864 89
imp 26865 5835
all 26866
= 1154 525
imp 26868 89
all 26869
imp 26870 89
imp 26871 89
imp 337 26872
imp 26873 89
= 525 339
imp 26875 89
all 26876
imp 26877 89
imp 26878 89
imp 337 26879
imp 26880 89
imp 26874 26881
all 26882
all 26883
spec 1165 112 4034
spec 26884 17 26885
spec 26867 5 26886
spec 26856 1 26887
mp 1161 26888 4034
mp 346 26855 26889
intro 26890
mp 26854 4034 26891
intro 26892
gen 26893
mp 26838 26851 26894
intro 26895
dne 26896
gen 26897
gen 26898
gen 26899
mp 1172 26836 26900
intro 26901
mp 1160 4034 21651
intro 26903
dne 26904
mp 337 4034 26905
mp 1158 4034 4034
intro 26907
intro 26908
mp 1160 4034 26909
intro 26910
dne 26911
spec 267 1 4034
= 1 21664
subst 26914 1154 127 4034 21672
subst 18022 1154 339 21673 26915
mp 340 26913 26916
intro 26917
mp 269 4034 26918
intro 26919
gen 26920
mp 1157 26912 26921
intro 26922
dne 26923
mp 343 26906 26924
intro 26925
intro 26926
gen 26927
gen 26928
gen 26929
gen 26930
mp 1166 26902 26931
intro 26932
= 1140 168
imp 26934 89
all 26935
imp 26936 89
imp 26937 89
imp 1138 26938
imp 26939 89
imp 26940 89
all 26941
imp 26942 89
imp 1150 26943
all 26944
= 7 168
imp 26946 89
all 26947
imp 26948 89
+ 1952 5
= 26950 0
imp 26951 89
all 26952
imp 26953 89
imp 26954 89
imp 26949 26955
imp 26956 89
imp 26957 89
all 26958
imp 26959 89
ind 1150
+ 58 0
= 26962 0
imp 26963 89
all 26964
imp 26965 89
imp 26966 89
imp 235 26967
imp 26968 89
spec 26958 0 4034
mp 235 4034 25259
* 193 0
+ 26972 0
= 26973 0
spec 26964 0 4034
* 6 0
+ 26976 0
= 26977 1
mul0 193
law 26979
add0 26972
law 26981
subst 26978 26972 0 26980 26982
mp 26974 26975 26983
intro 26984
mp 26966 26971 26985
intro 26986
mp 26969 26970 26987
intro 26988
mp 26960 26961 26989
+ 1386 5
= 26991 256
imp 26992 89
all 26993
imp 26994 89
imp 26995 89
imp 12673 26996
imp 26997 89
imp 26998 89
all 26999
imp 27000 89
mp 1144 4034 4034
intro 27002
intro 27003
mp 1146 4034 27004
intro 27005
dne 27006
+ 14194 5
= 27008 409
imp 27009 89
all 27010
imp 27011 89
imp 27012 89
imp 3837 27013
imp 27014 89
imp 27015 89
all 27016
imp 27017 89
= 6 256
imp 27019 89
= 11698 409
imp 27021 89
all 27022
imp 27023 89
+ 1386 168
= 27025 256
imp 27026 89
all 27027
imp 27028 89
imp 27029 89
imp 27024 27030
imp 27031 89
spec 27016 6 4034
imp 25289 89
imp 27034 11761
imp 18610 27035
spec 210 6 4034
spec 27036 256 27037
mp 20953 27038 4034
mp 27020 27039 4034
mp 27024 4034 27040
+ 1139 6
= 27042 168
spec 27027 1 4034
+ 1383 168
= 27045 1
s 1140
s 21694
= 27048 193
refl 27047
law 27050
subst 27049 1140 17 4034 27051
addS 1139 5
law 27053
subst 27046 27047 168 27052 27054
mp 27043 27044 27055
intro 27056
mp 27029 27041 27057
intro 27058
mp 27032 27033 27059
intro 27060
mp 27018 4034 27061
intro 27062
+ 1386 0
= 27064 256
imp 27065 89
all 27066
imp 27067 89
imp 27068 89
imp 14059 27069
imp 27070 89
spec 27016 0 4034
spec 235 112 4034
mp 14059 4034 27073
* 256 193
+ 27075 0
= 27076 168
spec 27066 193 4034
+ 22097 0
= 27079 1
+ 1139 256
= 21942 1
+ 64 1
+ 64 168
= 27083 27084
= 1 409
= 1 168
refl 6
law 27088
subst 27087 6 256 4034 27089
refl 256
law 27091
subst 27086 256 6 27090 27092
+ 58 6
refl 27094
law 27095
subst 27085 6 256 27093 27096
subst 27082 27042 168 27055 27097
mulS 256 1
law 27099
add0 27075
law 27101
subst 27080 27075 27081 27100 27102
subst 27080 27081 168 27098 27103
mp 27077 27078 27104
intro 27105
mp 27068 27074 27106
intro 27107
mp 27071 27072 27108
intro 27109
mp 27018 4034 27110
intro 27111
mp 27020 27063 27112
intro 27113
dne 27114
mp 27018 4034 27115
intro 27116
gen 27117
mp 1143 27007 27118
intro 27119
dne 27120
intro 27121
mp 1146 4034 21833
intro 27123
dne 27124
mp 1138 27122 27125
mp 27001 4034 27126
intro 27127
gen 27128
mp 1149 4034 27129
intro 27130
dne 27131
intro 27132
gen 27133
mp 26945 26990 27134
gen 27135
mp 1152 26933 27136
intro 27137
imp 11766 1120
imp 1081 27139
all 27140
imp 27141 1124
imp 27142 89
imp 27143 89
imp 1081 27144
imp 27145 89
imp 27146 89
all 27147
imp 27148 89
imp 1132 27149
all 27150
imp 10860 1120
imp 1081 27152
all 27153
imp 27154 200
imp 27155 89
imp 27156 89
imp 1081 27157
imp 27158 89
imp 27159 89
all 27160
imp 27161 89
ind 1132
= 59 168
imp 27164 89
all 27165
imp 27166 89
imp 10860 27167
imp 1081 27168
all 27169
imp 102 89
imp 27170 27171
imp 27172 89
imp 27173 89
imp 235 27174
imp 27175 89
spec 27160 193 4034
= 231 0
imp 27178 89
all 27179
imp 27180 89
spec 181 0 4034
imp 108 1081
imp 1077 27183
all 27184
spec 125 51 4034
spec 27185 1 27186
spec 27184 0 27187
mp 1081 27188 4034
mp 10860 27189 4034
mp 27181 27182 27190
intro 27191
dne 27192
intro 27193
intro 27194
gen 27195
mp 27170 4034 27196
mp 102 27197 21503
intro 27198
mp 27173 26971 27199
intro 27200
mp 27176 27177 27201
intro 27202
mp 27162 27163 27203
= 8 409
imp 27205 89
all 27206
imp 27207 89
imp 27208 1120
imp 1081 27209
all 27210
imp 1450 89
imp 27211 27212
imp 27213 89
imp 27214 89
imp 1081 27215
imp 27216 89
imp 27217 89
all 27218
imp 27219 89
* 5 168
= 231 27221
imp 27222 89
all 27223
imp 27224 89
* 17 256
= 59 27226
imp 27227 89
all 27228
imp 27229 89
imp 11766 27230
imp 1081 27231
all 27232
= 113 27221
imp 27234 89
all 27235
imp 27236 89
imp 27237 89
imp 27233 27238
imp 27239 89
imp 27240 89
imp 27225 27241
imp 27242 89
spec 27218 26513 4034
= 231 168
imp 27245 89
all 27246
imp 27247 89
spec 1088 1 4034
spec 1087 6 27249
mp 1081 27250 4034
spec 235 5 4034
mp 27248 27251 27252
mp 27225 4034 27253
imp 27087 89
= 70 112
imp 27256 89
all 27257
imp 27258 89
= 70 148
imp 27260 89
all 27261
imp 27262 89
imp 27259 27263
spec 1101 1 4034
spec 1100 5 27265
spec 27264 168 27266
imp 1199 1251
imp 1081 27268
spec 27269 1 4034
mp 1081 27270 4034
spec 1103 17 6605
spec 209 168 6603
mp 11766 27273 4034
mp 27255 27274 4034
mp 1138 27272 27275
mp 1116 27271 27276
mp 1120 27267 27277
mp 27230 4034 27278
intro 27279
= 64 27221
spec 27228 5 4034
= 16761 27226
subst 6653 1 168 4034 6655
* 1 256
= 1139 27285
spec 66 168 4034
spec 27286 5 27287
subst 27283 168 1 27284 27288
mp 27281 27282 27289
intro 27290
mp 27230 4034 27291
intro 27292
mp 27255 27280 27293
intro 27294
dne 27295
intro 27296
intro 27297
gen 27298
mp 27233 4034 27299
= 8 27221
imp 27301 89
all 27302
imp 27303 89
spec 20743 1 20744
spec 22337 26513 27305
mp 121 27306 4034
spec 1111 1 4034
spec 1110 6 27308
mp 27248 27309 27252
mp 27304 27307 27310
mp 27237 27300 27311
intro 27312
mp 27240 27254 27313
intro 27314
mp 27243 27244 27315
intro 27316
intro 27317
mp 121 4034 4034
intro 27319
intro 27320
mp 1125 4034 27321
intro 27322
dne 27323
mp 121 27318 27324
intro 27325
mp 1123 4034 4034
intro 27327
intro 27328
mp 1125 4034 27329
intro 27330
dne 27331
mp 1123 27326 27332
intro 27333
mp 1126 4034 4034
intro 27335
intro 27336
mp 1128 4034 27337
intro 27338
dne 27339
mp 1126 27334 27340
intro 27341
mp 1128 4034 20914
intro 27343
dne 27344
mp 1081 27342 27345
intro 27346
mp 1129 27347 4034
mp 27220 4034 27348
intro 27349
gen 27350
mp 1131 4034 27351
intro 27352
dne 27353
intro 27354
gen 27355
mp 27151 27204 27356
gen 27357
mp 1134 27138 27358
intro 27359
+ 22846 1
= 27361 69
imp 27362 89
all 27363
imp 27364 89
= 25 22846
imp 27366 89
all 27367
imp 27368 89
= 113 23617
imp 27370 89
all 27371
imp 27372 89
+ 23617 1
= 27374 5
imp 27375 89
all 27376
imp 27377 89
imp 27378 121
imp 27373 27379
spec 22338 13100 22339
spec 27380 59 27381
= 5 13100
spec 22190 13100 22191
= 1 22846
refl 13100
law 27386
subst 27385 13100 5 22864 27387
mp 27383 27384 27388
mp 27369 27382 27389
= 27374 148
imp 27391 89
all 27392
imp 27393 89
imp 1081 27394
imp 12438 27395
= 147 23628
imp 27397 89
all 27398
imp 27399 89
imp 108 27400
imp 12494 27401
all 27402
= 2613 112
imp 27404 89
all 27405
imp 27406 89
+ 13236 1
= 27408 148
imp 27409 89
all 27410
imp 27411 89
imp 108 27412
imp 27407 27413
all 27414
all 27415
spec 157 5 4034
spec 27416 5 27417
spec 27403 51 27418
spec 27396 1 27419
mp 12829 27420 20947
mp 1081 27421 4034
mp 27365 27390 27422
intro 27423
gen 27424
gen 27425
mp 1112 27360 27426
intro 27427
+ 25292 1
= 27429 25290
imp 27430 89
all 27431
imp 27432 89
= 15498 18
imp 27434 89
all 27435
imp 27436 89
imp 27437 22335
all 27438
spec 166 5 4034
spec 27439 1 27440
spec 164 51 27441
= 169 25290
imp 27443 89
all 27444
imp 27445 89
= 27429 168
imp 27447 89
all 27448
imp 27449 89
+ 23761 1
= 27451 256
imp 27452 89
all 27453
imp 27454 89
= 27451 5
imp 27456 89
all 27457
imp 27458 89
imp 18610 27459
imp 27455 27460
+ 23001 1
= 27462 17
imp 27463 89
all 27464
imp 27465 89
= 27462 5
imp 27467 89
all 27468
imp 27469 89
imp 108 27470
imp 27466 27471
all 27472
spec 125 25290 4034
spec 27473 6 27474
spec 27461 25318 27475
= 25290 6
imp 25294 27459
spec 110 25290 4034
spec 27478 6 27479
subst 27087 6 15076 25307 27089
subst 25294 15076 6 27481 25291
mp 27477 27480 27482
mp 27450 27476 27483
= 7 25290
imp 27485 89
all 27486
imp 27487 89
= 273 168
imp 27489 89
all 27490
imp 27491 89
imp 186 18610
imp 27492 27493
spec 18615 193 18616
spec 27494 25318 27495
mp 173 27496 4034
= 193 25318
imp 25317 186
spec 110 193 4034
spec 27499 25318 27500
subst 25321 25318 231 25320 25335
subst 25317 231 25318 27502 25337
mp 27498 27501 27503
mp 27488 27497 27504
mp 27446 27484 27505
mp 27433 27442 27506
intro 27507
gen 27508
gen 27509
mp 1105 27428 27510
intro 27511
= 16497 1184
imp 27513 89
all 27514
imp 27515 89
* 112 64
= 27517 69
spec 27514 64 4034
* 127 13231
= 27520 1
* 1090 5
* 23628 17
= 27523 16761
refl 27522
law 27525
subst 27524 1090 17 4034 27526
= 1 27523
spec 16482 1 16483
spec 23663 5 27529
subst 27528 27522 27517 27530 27526
subst 27521 27522 69 27527 27531
mp 27518 27519 27532
intro 27533
mp 27516 4034 27534
intro 27535
gen 27536
mp 1093 4034 27537
intro 27538
dne 27539
intro 27540
gen 27541
gen 27542
gen 27543
mp 1102 27512 27544
intro 27545
+ 24855 1
= 27547 69
imp 27548 89
all 27549
imp 27550 89
= 231 24855
imp 27552 89
all 27553
imp 27554 89
= 27547 5
imp 27556 89
all 27557
imp 27558 89
imp 27559 1081
imp 27555 27560
spec 27185 24855 27186
spec 27561 59 27562
= 51 24855
= 51 1
imp 27565 1081
spec 110 51 4034
spec 27566 24855 27567
= 1 24855
refl 24855
law 27570
subst 27569 24855 51 24870 27571
mp 27564 27568 27572
mp 27555 27563 27573
= 27547 148
imp 27575 89
all 27576
imp 27577 89
imp 1081 27578
imp 1313 27579
= 22395 23628
imp 27581 89
all 27582
imp 27583 89
imp 108 27584
imp 1195 27585
all 27586
spec 22410 5 22411
spec 27587 51 27588
spec 27580 1 27589
mp 1077 27590 4034
mp 1081 27591 4034
mp 27551 27574 27592
intro 27593
intro 27594
gen 27595
gen 27596
mp 1089 27546 27597
intro 27598
= 51 319
imp 27600 89
all 27601
imp 27602 89
imp 27603 89
imp 318 27604
imp 27605 89
= 51 339
imp 27607 89
all 27608
imp 27609 89
imp 27610 89
imp 337 27611
imp 27612 89
= 51 358
imp 27614 89
all 27615
imp 27616 89
imp 27617 89
imp 356 27618
imp 27619 89
imp 27613 27620
imp 1058 27621
all 27622
all 27623
imp 27606 89
imp 27624 27625
imp 27626 89
imp 27627 89
imp 27606 27628
imp 27629 89
imp 27630 89
all 27631
imp 27632 89
spec 1071 51 4034
s 24855
= 314 27635
imp 27636 89
all 27637
imp 27638 89
* 1 27635
+ 27640 51
= 51 27641
imp 27642 89
all 27643
imp 27644 89
imp 27645 89
imp 27639 27646
imp 27647 89
* 168 51
s 27649
= 7 27650
imp 27651 89
all 27652
imp 27653 89
* 1 27650
+ 27655 5
= 51 27656
imp 27657 89
all 27658
imp 27659 89
imp 27660 89
imp 27654 27661
imp 27662 89
* 350 51
s 27664
= 349 27665
imp 27666 89
all 27667
imp 27668 89
* 1 27665
+ 27670 347
= 51 27671
imp 27672 89
all 27673
imp 27674 89
imp 27675 89
imp 27669 27676
imp 27677 89
imp 27663 27678
imp 1058 27679
all 27680
all 27681
imp 27648 89
imp 27682 27683
imp 27684 89
imp 27685 89
imp 27648 27686
imp 27687 89
spec 27631 51 4034
+ 313 0
= 27690 27635
spec 27637 0 4034
= 27690 1
+ 51 51
= 1 27635
= 27635 1
= 1 27694
= 27694 1
+ 51 0
s 27699
= 27700 193
refl 27700
law 27702
subst 27701 27699 51 12681 27703
addS 51 0
law 27705
subst 27698 27700 313 27704 27706
refl 27694
law 27708
subst 27697 27694 313 27707 27709
= 27635 193
refl 27635
law 27712
subst 27711 24855 51 24870 27713
subst 27696 313 27694 27710 27714
subst 27695 27635 27694 27715 27713
+ 27694 0
add0 27694
law 27718
= 27690 25323
refl 27690
law 27721
subst 27720 313 27694 27710 27722
subst 27693 27717 27694 27719 27723
subst 27693 27694 27635 27716 27724
mp 27691 27692 27725
intro 27726
mp 27639 4034 27727
* 0 27635
+ 27729 51
= 51 27730
spec 27643 0 4034
= 1 27730
= 27730 1
+ 0 51
spec 3 51 4034
= 27730 25318
= 27729 1
* 0 27694
spec 49 27694 4034
= 27729 48
refl 27729
law 27742
subst 27741 27635 27694 27715 27743
subst 27738 27739 0 27740 27744
refl 27730
law 27746
subst 27737 27729 0 27745 27747
subst 27734 27735 51 27736 27748
subst 27733 27730 51 27749 27747
mp 27731 27732 27750
intro 27751
mp 27645 27728 27752
intro 27753
mp 27648 4034 27754
mp 27682 4034 20997
mp 27648 27756 27754
intro 27757
mp 27685 27755 27758
intro 27759
mp 27688 27689 27760
intro 27761
mp 27633 27634 27762
intro 27763
mp 1073 27599 27764
intro 27765
mp 954 4034 10716
spec 18615 1 18616
spec 24370 5 27768
mp 186 27769 4034
mp 204 27770 4034
mp 12824 20983 27771
intro 27772
dne 27773
intro 27774
mp 1048 27767 27775
intro 27776
intro 27777
gen 27778
gen 27779
mp 1054 27766 27780
intro 27781
= 0 244
imp 27783 89
all 27784
imp 27785 89
imp 27786 89
imp 242 27787
imp 27788 89
= 0 265
imp 27790 89
all 27791
imp 27792 89
imp 27793 89
imp 262 27794
imp 27795 89
= 7724 274
imp 27797 89
all 27798
imp 27799 89
imp 27800 191
= 304 309
imp 27802 89
all 27803
imp 27804 89
= 310 411
imp 7760 484
imp 27807 89
imp 27808 89
imp 27806 27809
imp 27810 89
imp 27811 89
all 27812
imp 27813 89
imp 27814 89
all 27815
imp 27816 89
imp 27817 89
all 27818
imp 27819 89
imp 27820 89
all 27821
imp 27822 89
imp 27805 27823
imp 27824 89
imp 27801 27825
imp 27826 89
imp 27827 519
imp 27828 89
imp 27829 89
all 27830
imp 27831 89
= 527 291
imp 27833 89
all 27834
imp 27835 89
imp 27836 191
= 7730 525
imp 27838 89
all 27839
imp 27840 89
= 7735 541
imp 578 7787
imp 27843 89
imp 27844 89
imp 27842 27845
imp 27846 89
imp 27847 89
all 27848
imp 27849 89
imp 27850 89
all 27851
imp 27852 89
imp 27853 89
all 27854
imp 27855 89
imp 27856 89
all 27857
imp 27858 89
imp 27841 27859
imp 27860 89
imp 27837 27861
imp 27862 89
imp 27863 640
imp 27864 89
imp 27865 89
imp 27832 27866
imp 27867 89
imp 27868 89
all 27869
imp 27870 89
imp 27871 89
all 27872
imp 27873 89
imp 27874 8154
imp 27875 89
imp 27876 89
all 27877
imp 27878 89
imp 27879 89
all 27880
imp 27881 89
= 0 691
imp 27883 89
all 27884
imp 27885 89
imp 27886 89
imp 689 27887
imp 27888 89
imp 27889 89
imp 27882 27890
imp 27891 89
imp 27892 89
imp 27796 27893
imp 27894 89
imp 27895 89
all 27896
imp 27897 89
imp 27898 89
all 27899
imp 27900 89
imp 255 27901
all 27902
imp 27903 89
imp 27789 27904
imp 27905 89
imp 27906 89
imp 27789 27907
imp 27908 89
imp 27909 89
all 27910
imp 27911 89
spec 946 0 4034
* 51 0
s 27914
= 231 27915
imp 27916 89
all 27917
imp 27918 89
* 1 27915
+ 27920 0
= 0 27921
imp 27922 89
all 27923
imp 27924 89
imp 27925 89
imp 27919 27926
imp 27927 89
* 256 0
s 27929
= 169 27930
imp 27931 89
all 27932
imp 27933 89
* 1 27930
+ 27935 17
= 0 27936
imp 27937 89
all 27938
imp 27939 89
imp 27940 89
imp 27934 27941
imp 27942 89
* 683 0
s 27944
= 682 27945
imp 27946 89
all 27947
imp 27948 89
* 1 27945
+ 27950 18
= 0 27951
imp 27952 89
all 27953
imp 27954 89
imp 27955 89
imp 27949 27956
imp 27957 89
imp 27958 89
imp 3209 27959
imp 27960 89
imp 27961 89
imp 27943 27962
imp 27963 89
imp 27964 89
all 27965
imp 27966 89
imp 27967 89
all 27968
imp 27969 89
imp 255 27970
all 27971
imp 27972 89
imp 27928 27973
imp 27974 89
imp 27975 89
imp 27928 27976
imp 27977 89
spec 27910 0 4034
spec 235 27914 4034
mp 27919 4034 27980
* 0 27915
+ 27982 0
= 0 27983
spec 27923 0 4034
= 1 27983
= 27983 1
+ 0 0
= 27983 25323
= 27982 1
* 0 51
spec 49 51 4034
= 27982 48
= 27915 193
mul0 51
law 27995
refl 27915
law 27997
subst 27994 27914 0 27996 27998
refl 27982
law 28000
subst 27993 27915 51 27999 28001
subst 27990 27991 0 27992 28002
refl 27983
law 28004
subst 27989 27982 0 28003 28005
subst 27987 27988 0 12759 28006
subst 27986 27983 0 28007 28005
mp 27984 27985 28008
intro 28009
mp 27925 27981 28010
intro 28011
mp 27928 4034 28012
mp 27972 28013 24381
intro 28014
mp 27975 28013 28015
intro 28016
mp 27978 27979 28017
intro 28018
mp 27912 27913 28019
intro 28020
gen 28021
gen 28022
gen 28023
gen 28024
mp 952 27782 28025
intro 28026
imp 4310 643
imp 28028 89
imp 28029 89
all 28030
imp 28031 89
imp 28032 89
all 28033
imp 28034 89
* 652 411
s 28036
= 7 28037
imp 28038 89
all 28039
imp 28040 89
* 1 28037
+ 28042 5
= 539 28043
imp 28044 89
all 28045
imp 28046 89
imp 28047 89
imp 28041 28048
imp 28049 89
imp 28050 669
imp 28051 89
imp 28052 89
imp 28035 28053
imp 28054 89
imp 28055 89
all 28056
imp 28057 89
imp 28058 89
all 28059
imp 28060 89
imp 28061 699
imp 28062 89
imp 28063 89
imp 272 28064
imp 28065 89
imp 28066 89
all 28067
imp 28068 89
imp 28069 89
all 28070
imp 28071 89
imp 4721 28072
all 28073
imp 28074 89
imp 4717 28075
imp 28076 89
imp 28077 89
imp 251 28078
imp 28079 89
imp 28080 89
all 28081
imp 28082 89
imp 28083 89
all 28084
imp 28085 89
imp 28086 27890
imp 28087 89
imp 28088 89
imp 27796 28089
imp 28090 89
imp 28091 89
all 28092
imp 28093 89
imp 28094 89
all 28095
imp 28096 89
imp 255 28097
all 28098
imp 28099 89
imp 27789 28100
imp 28101 89
imp 28102 89
imp 27789 28103
imp 28104 89
imp 28105 89
all 28106
imp 28107 89
spec 747 0 4034
imp 3634 27959
imp 28110 89
imp 28111 89
imp 27943 28112
imp 28113 89
imp 28114 89
all 28115
imp 28116 89
imp 28117 89
all 28118
imp 28119 89
imp 255 28120
all 28121
imp 28122 89
imp 27928 28123
imp 28124 89
imp 28125 89
imp 27928 28126
imp 28127 89
spec 28106 0 4034
mp 28122 28013 24381
intro 28130
mp 28125 28013 28131
intro 28132
mp 28128 28129 28133
intro 28134
mp 28108 28109 28135
intro 28136
gen 28137
gen 28138
gen 28139
gen 28140
mp 753 28027 28141
intro 28142
imp 97 235
spec 175 0 4034
spec 28144 1 28145
mp 97 28146 10892
gen 28147
mp 236 28143 28148
intro 28149
imp 117 89
= 221 220
* 112 193
= 220 28153
imp 28154 11807
imp 2314 28155
= 28153 221
= 112 5
imp 28157 28158
imp 22335 28159
all 28160
spec 226 5 4034
spec 28161 17 28162
spec 28156 1 28163
imp 27212 1199
spec 206 17 4034
spec 28165 5 28166
mp 28151 28167 4034
mp 1210 28164 28168
* 112 6
= 1 28170
refl 220
law 28172
subst 28171 220 221 4034 28173
mp 28152 28169 28174
subst 12429 5 17 28175 12659
mp 37 4034 28176
intro 28177
= 28153 220
imp 28179 11805
imp 132 28180
* 127 193
= 28182 221
= 127 5
imp 28183 28184
imp 20740 28185
all 28186
spec 226 17 4034
spec 28187 5 28188
spec 28181 1 28189
mp 117 28190 4034
mp 222 28191 4034
mp 37 4034 28192
intro 28193
mp 28151 28178 28194
intro 28195
dne 28196
intro 28197
gen 28198
gen 28199
gen 28200
mp 230 28150 28201
intro 28202
= 26513 0
= 127 128
= 1 12936
refl 12867
law 28207
subst 28206 12867 112 23768 28208
subst 28205 0 1 10926 28209
subst 13222 113 17 4034 28210
intro 28211
= 27083 0
= 16750 0
imp 28214 191
spec 218 64 4034
spec 28215 1 28216
+ 13231 5
= 28218 1
= 1 27221
mulS 1 5
law 28221
refl 26513
law 28223
subst 28220 26513 27083 28222 28224
subst 28219 26513 0 4034 28225
mp 28213 28217 28226
mp 191 28212 28227
intro 28228
+ 28170 26513
+ 28170 0
= 28230 28231
+ 1 27221
= 28233 25323
= 27221 0
imp 28234 28235
+ 1 27226
= 28237 13
= 27226 5
imp 28238 28239
all 28240
spec 46 26513 4034
spec 28241 0 28242
spec 28236 28170 28243
* 127 168
+ 28245 27221
= 28246 1
* 113 6
* 15497 168
= 28249 1
* 17 6
* 112 168
= 28252 1
+ 28245 0
= 1 28254
add0 28170
law 28256
refl 28231
law 28258
subst 28255 28231 28170 28257 28259
= 1 28245
refl 28170
law 28262
subst 28261 28170 28251 4034 28263
subst 28253 28170 28231 28260 28264
* 1 168
= 28249 28266
refl 28248
law 28268
subst 28267 113 17 4034 28269
subst 28250 28251 28231 28265 28270
+ 15984 112
+ 64 28272
+ 1 28273
= 1 28249
* 20750 15076
+ 5 127
* 28277 25274
= 28278 1
+ 1 64
+ 28280 28272
+ 25547 1
+ 5 16750
= 28282 28283
spec 22 64 22793
spec 28284 28272 28285
* 1 15076
* 112 15076
+ 28287 28288
* 5 25274
* 127 25274
+ 28290 28291
= 28292 1
+ 28280 28288
+ 25547 28291
= 28295 28282
= 28291 1
+ 112 15984
spec 23219 15984 23220
+ 23617 148
* 127 51
+ 28301 146
= 28302 1
+ 112 148
+ 127 146
= 28305 128
refl 28304
law 28307
subst 28306 148 15984 24138 28308
= 28302 25857
spec 53 112 4034
refl 28300
law 28312
subst 28310 23617 112 28311 28313
subst 28303 28304 28298 28309 28314
* 127 231
+ 28301 16497
= 28316 28317
spec 25625 51 25626
spec 28318 5 28319
subst 28297 28300 28298 28315 28320
subst 28297 28298 28272 28299 28321
refl 28294
law 28323
subst 28296 28288 28272 28322 28324
+ 1 28291
= 28292 28326
= 28290 1
+ 52 64
+ 13100 13231
+ 1 13231
= 28330 28331
refl 28329
law 28333
subst 28332 52 1 13103 28334
spec 22906 5 22907
subst 28328 28329 28280 28335 28336
refl 28289
law 28338
subst 28327 28287 28280 28337 28339
subst 28293 28294 28281 28325 28340
* 28277 1
+ 59 16497
= 28342 28343
spec 79 112 22917
spec 28344 15076 28345
subst 28279 28289 28281 28341 28346
subst 28279 28281 28274 28286 28347
* 20750 6
* 28277 168
= 28350 28342
refl 28349
law 28352
subst 28351 6 15076 25307 28353
spec 23219 1 23220
subst 28267 113 20750 28355 28269
subst 28250 28349 28276 28354 28356
subst 28250 28276 28274 28348 28357
subst 28275 28248 28274 28358 28269
+ 28272 28280
+ 16030 127
+ 28361 25547
= 28362 1
+ 64 112
+ 1 28364
+ 15984 28365
+ 13231 127
+ 5 28367
+ 16030 28368
= 28369 1
+ 15984 28364
+ 1 28371
+ 16030 28367
+ 5 28373
= 28374 8
+ 16030 16750
+ 13231 24733
= 28376 28377
spec 25749 64 25750
spec 28378 112 28379
refl 28372
law 28381
subst 28375 28371 28273 28380 28382
spec 25749 1 25750
spec 24735 28364 28384
subst 28370 28372 28274 28383 28385
+ 112 28280
+ 15984 28387
+ 127 25547
+ 16030 28389
= 28390 24733
= 28389 1
+ 112 64
+ 1 28393
+ 127 13231
+ 5 28395
= 28396 8
spec 23219 64 23220
refl 28394
law 28399
subst 28397 28393 28364 28398 28400
spec 23240 64 23241
subst 28392 28394 28365 28401 28402
refl 28388
law 28404
subst 28391 28387 28365 28403 28405
+ 28361 1
+ 16030 128
= 28407 28408
+ 15986 5
+ 28410 1
= 28411 25745
all 28412
spec 23 15984 4034
spec 28413 112 28414
spec 28409 28280 28415
subst 28363 28388 28366 28406 28416
subst 28363 28366 28274 28386 28417
+ 28272 26513
+ 28361 27221
= 28420 28407
= 27221 1
= 27221 59
subst 28423 6 15076 25307 28224
subst 28422 28287 28280 28337 28424
refl 28419
law 28426
subst 28421 26513 28280 28425 28427
= 28246 28233
= 28245 1
= 28245 16497
subst 28431 6 15076 25307 28263
subst 28430 28288 28272 28322 28432
refl 28230
law 28434
subst 28429 28170 28272 28433 28435
subst 28247 28419 28360 28428 28436
subst 28247 28360 28274 28418 28437
subst 28247 28274 28248 28359 28438
subst 28247 28248 28231 28271 28439
mp 28232 28244 28440
mp 28204 28229 28441
mp 11805 4034 28442
intro 28443
gen 28444
mp 116 4034 28445
intro 28446
dne 28447
intro 28448
intro 28449
gen 28450
gen 28451
gen 28452
mp 227 28203 28453
intro 28454
+ 5 193
= 28456 0
= 193 0
imp 28457 28458
imp 217 28459
all 28460
= 25323 0
imp 28462 953
ind 217
mp 28463 28464 10716
= 9 0
nz 8
law 28467
= 681 1
+ 17 6
= 1 28470
addS 5 1
law 28472
refl 28456
law 28474
subst 28471 28456 9 28473 28475
subst 28469 28456 0 4034 28476
mp 28466 28468 28477
intro 28478
dne 28479
intro 28480
intro 28481
gen 28482
mp 28461 28465 28483
gen 28484
mp 219 28455 28485
intro 28486
spec 19943 1 19944
mp 108 28488 4034
mp 187 28489 4034
mp 186 27769 28490
mp 204 28491 4034
mp 12824 20983 28492
intro 28493
dne 28494
intro 28495
intro 28496
gen 28497
gen 28498
mp 215 28487 28499
intro 28500
spec 2307 1 4034
= 11907 1
= 1 133
refl 135
law 28505
subst 28504 135 17 4034 28506
subst 11828 17 135 28507 11830
= 11907 128
+ 51 20750
+ 112 193
+ 127 6
= 1 28512
= 28512 1
+ 112 231
+ 127 15076
= 28516 1
+ 51 113
+ 51 15497
= 28519 231
refl 28518
law 28521
subst 28520 113 20750 28355 28522
+ 127 231
+ 51 128
= 28524 28525
spec 23231 51 23232
spec 28526 1 28527
subst 28517 28518 28510 28523 28528
= 28512 128
refl 28511
law 28531
subst 28530 193 231 25337 28532
subst 28514 28515 28510 28529 28533
subst 28513 28511 28510 28534 28532
+ 23572 1
+ 22979 5
= 28537 1
+ 22979 1
= 28539 28525
spec 15080 112 15081
spec 28540 1 28541
subst 28538 28518 28510 28523 28542
= 11907 13
refl 273
law 28545
subst 28544 256 23572 23778 28546
subst 28503 28536 28510 28543 28547
subst 28503 28510 28511 28535 28548
subst 28509 193 5 26067 28549
subst 28503 135 17 28508 28550
mp 2272 28502 28551
intro 28552
mp 2309 4034 28553
intro 28554
gen 28555
mp 196 10939 28556
intro 28557
dne 28558
mp 2275 4034 28559
intro 28560
= 112 113
= 1 12867
refl 12859
law 28564
subst 28563 12859 17 25695 28565
subst 28562 0 1 10926 28566
subst 10539 25 5 4034 28567
mp 37 4034 28568
intro 28569
dne 28570
mp 2275 4034 28571
intro 28572
mp 192 28561 28573
intro 28574
dne 28575
mp 2275 4034 28576
intro 28577
gen 28578
mp 107 4034 28579
intro 28580
dne 28581
intro 28582
intro 28583
gen 28584
gen 28585
mp 211 28501 28586
intro 28587
imp 1863 11707
all 28589
imp 206 28590
all 28591
imp 97 89
imp 28593 10860
all 28594
ind 206
mp 97 4034 10892
intro 28597
dne 28598
intro 28599
gen 28600
mp 28595 28596 28601
spec 175 1 4034
spec 174 17 28603
spec 28165 1 4034
= 410 6
imp 28606 89
all 28607
imp 28608 89
imp 1450 28609
spec 175 17 4034
spec 28610 1 28611
mp 121 28612 4034
subst 6534 193 5 26067 28613
mp 2275 4034 28614
intro 28615
mp 1124 28605 28616
mp 1116 28604 28617
subst 27208 193 5 26067 28618
mp 10748 4034 28619
intro 28620
gen 28621
mp 196 10939 28622
intro 28623
dne 28624
mp 11707 4034 28625
intro 28626
spec 97 6 4034
subst 11766 0 1 10926 28628
mp 11707 4034 28629
intro 28630
mp 192 28627 28631
intro 28632
dne 28633
intro 28634
gen 28635
intro 28636
gen 28637
mp 28592 28602 28638
mp 207 28588 28639
intro 28640
imp 28458 89
= 6 193
imp 28643 89
all 28644
imp 28645 89
imp 28642 28646
imp 198 28647
all 28648
imp 953 89
= 0 193
imp 28651 89
all 28652
imp 28653 89
imp 28650 28654
ind 198
mp 953 4034 10715
intro 28657
dne 28658
intro 28659
mp 28655 28656 28660
= 193 193
spec 28644 1 4034
refl 193
law 28664
mp 28662 28663 28665
intro 28666
intro 28667
intro 28668
gen 28669
mp 28649 28661 28670
mp 199 28641 28671
intro 28672
spec 110 1 4034
spec 109 5 28674
subst 12429 5 1 4034 12659
mp 6653 28675 28676
mp 204 27770 28677
mp 12824 20983 28678
intro 28679
intro 28680
gen 28681
gen 28682
mp 190 28673 28683
intro 28684
nz 1
law 28686
= 28456 12857
+ 1 6
= 28689 25323
= 6 0
imp 28690 28691
+ 1 168
= 28693 13
= 168 5
imp 28694 28695
all 28696
spec 46 193 4034
spec 28697 0 28698
spec 28692 5 28699
= 28470 1
= 1 12859
refl 12857
law 28703
subst 28702 12857 5 13095 28704
subst 25273 5 12857 28705 4034
+ 17 15076
= 28707 1
+ 17 231
= 28709 25283
spec 23074 51 23075
spec 28710 1 28711
subst 28708 15078 25270 25281 28712
= 28470 25
subst 28714 193 231 25337 28475
subst 28701 24232 25270 28713 28715
subst 28701 25270 7 25312 28716
subst 28701 7 12857 28706 28717
mp 28688 28700 28718
mp 28458 28687 28719
mp 89 4034 28720
intro 28721
gen 28722
mp 179 4034 28723
intro 28724
dne 28725
intro 28726
gen 28727
mp 182 28685 28728
intro 28729
spec 27490 1 4034
+ 256 5
= 28732 193
= 1 135
refl 25
law 28735
subst 28734 25 5 4034 28736
subst 12429 5 25 28737 12659
= 28732 1
+ 51 42
s 25
= 1 6432
= 6432 1
+ 42 51
+ 5 112
+ 28745 51
= 28746 1
+ 1 25274
spec 24233 17 24235
+ 1 25292
+ 5 23761
= 28751 8
refl 28750
law 28753
subst 28752 25292 25274 25690 28754
+ 28745 1
= 28756 23072
spec 22 17 22793
spec 28757 51 28758
subst 28747 28750 28748 28755 28759
subst 28747 28748 28740 28749 28760
s 42
= 1 28746
+ 42 0
s 28764
+ 28745 0
s 28766
= 28767 193
add0 42
law 28769
refl 28765
law 28771
subst 28768 28764 42 28770 28772
addS 42 0
law 28774
subst 28747 28765 28762 28773 28775
refl 28744
law 28777
subst 28763 28744 28762 28776 28778
= 6432 193
spec 20751 1 20752
refl 28741
law 28782
subst 28780 25 42 28781 28783
subst 28743 28762 28744 28779 28784
subst 28743 28744 28740 28761 28785
subst 28742 28741 28740 28786 28783
+ 23572 5
= 28788 1
+ 51 135
= 28790 231
refl 25283
law 28792
subst 28791 25 42 28781 28793
= 28536 28518
spec 15080 17 15081
spec 28795 1 28796
subst 28789 25283 28740 28794 28797
= 28732 13
refl 169
law 28800
subst 28799 168 25274 25705 28801
subst 28739 25282 28740 28798 28802
subst 28739 28740 28741 28787 28803
subst 28733 25 5 28738 28804
mp 170 28731 28805
intro 28806
mp 27492 4034 28807
intro 28808
gen 28809
mp 107 4034 28810
intro 28811
dne 28812
intro 28813
gen 28814
gen 28815
mp 176 28730 28816
intro 28817
spec 130 1 4034
+ 113 5
= 28820 18
= 15498 113
= 15497 112
imp 28822 28823
= 20446 8
= 20445 5
imp 28825 28826
all 28827
spec 40 113 4034
spec 28828 17 28829
spec 28824 5 28830
+ 15497 17
= 28832 1
+ 1 28745
+ 133 5
= 1 28835
= 28835 1
+ 17 127
+ 28838 5
= 28839 1
+ 5 20750
spec 32 112 23090
+ 17 15497
= 28843 25
refl 23072
law 28845
subst 28844 113 20750 28355 28846
+ 28838 1
+ 17 128
= 28848 28849
spec 22752 112 22753
spec 28850 1 28851
subst 28840 23072 28841 28847 28852
subst 28840 28841 28834 28842 28853
= 28835 13
spec 23219 5 23220
refl 159
law 28857
subst 28855 135 28745 28856 28858
subst 28837 28756 28834 28854 28859
subst 28836 159 28834 28860 28858
+ 20750 5
+ 28277 17
= 28863 1
+ 1 135
+ 5 133
= 28866 8
refl 28865
law 28868
subst 28867 135 28745 28856 28869
+ 28277 1
= 28871 23239
spec 22 112 22793
spec 28872 5 28873
subst 28864 28865 28834 28870 28874
= 28832 42
refl 28820
law 28877
subst 28876 113 20750 28355 28878
subst 28833 28862 28834 28875 28879
subst 28833 28834 159 28861 28880
subst 28833 159 18 4034 28881
mp 28821 28831 28882
mp 114 28819 28883
intro 28884
mp 132 4034 28885
intro 28886
gen 28887
mp 162 4034 28888
intro 28889
dne 28890
intro 28891
gen 28892
gen 28893
gen 28894
mp 167 28818 28895
intro 28896
+ 16486 1
= 28898 146
imp 28899 89
all 28900
imp 28901 89
+ 16488 1
= 28903 16486
imp 28904 89
all 28905
imp 28906 89
+ 15984 16497
+ 16486 28908
= 28909 146
spec 28905 28908 4034
+ 16030 64
+ 16488 28912
= 28913 13265
= 1 22650
refl 1295
law 28916
subst 28915 1295 127 4034 28917
subst 17985 127 1295 28918 18100
* 22650 5
+ 16030 28920
+ 16488 28921
* 22650 1
= 28922 28923
= 1 15497
refl 113
law 28926
subst 28925 113 17 4034 28927
subst 11828 17 113 28928 11830
= 28922 1
+ 15984 15986
+ 16526 28931
+ 64 28932
* 1295 113
* 22650 15497
= 1 28935
= 28935 1
+ 5 263
* 28938 20750
+ 17 447
* 28940 28277
= 28941 1
+ 64 15984
+ 16526 15986
+ 28943 28944
+ 13231 16030
+ 13899 16003
+ 28946 28947
= 28948 1
+ 15984 28944
+ 64 28950
+ 16030 28947
+ 13231 28952
= 28953 16750
+ 16030 22724
+ 13899 24733
= 28955 28956
spec 25749 16526 25750
spec 28957 15986 28958
refl 28951
law 28960
subst 28954 28950 28932 28959 28961
+ 28946 1
= 28963 28377
spec 17663 15984 17664
spec 28964 28944 28965
subst 28949 28951 28933 28962 28966
* 5 20750
* 263 20750
+ 28968 28969
* 17 28277
* 447 28277
+ 28971 28972
= 28973 1
+ 28943 28969
+ 28946 28972
= 28976 28963
= 28972 1
+ 16534 16486
+ 13907 16488
= 28980 1
+ 16526 16486
+ 13899 16488
= 28983 22724
refl 28982
law 28985
subst 28984 16486 15986 16491 28986
+ 1 16488
= 28980 28988
refl 28979
law 28990
subst 28989 16534 16526 16539 28991
subst 28981 28982 28944 28987 28992
* 447 8
+ 13907 13214
= 28994 28995
spec 16614 1 16615
spec 28996 112 28997
subst 28978 28979 28944 28993 28998
refl 28975
law 29000
subst 28977 28969 28944 28999 29001
+ 1 28972
= 28973 29003
= 28971 1
+ 59 15984
+ 69 16030
= 29007 25569
refl 29006
law 29009
subst 29008 59 64 16764 29010
spec 72 112 17184
subst 29005 29006 28943 29011 29012
refl 28970
law 29014
subst 29004 28968 28943 29013 29015
subst 28974 28975 28945 29002 29016
* 28940 1
+ 70 13214
= 29018 29019
spec 16798 263 16799
spec 29020 20750 29021
subst 28942 28970 28945 29017 29022
subst 28942 28945 28933 28967 29023
* 28938 113
* 28940 15497
= 29026 29018
refl 29025
law 29028
subst 29027 113 20750 28355 29029
* 1 15497
= 28935 29031
spec 15181 5 15182
refl 28934
law 29034
subst 29032 1295 28938 29033 29035
subst 28937 29025 28939 29030 29036
subst 28937 28939 28933 29024 29037
subst 28936 28934 28933 29038 29035
+ 16526 15984
+ 64 29040
+ 15986 29041
+ 13899 16030
+ 13231 29043
+ 16003 29044
= 29045 1
+ 15986 29040
+ 64 29047
+ 16003 29043
+ 13231 29049
= 29050 16750
= 29049 1
+ 15986 15984
+ 16526 29053
+ 16003 16030
+ 13899 29055
= 29056 22724
+ 16003 1
+ 1 16003
= 29058 29059
spec 15 15986 4034
spec 29060 15984 29061
refl 29054
law 29063
subst 29057 29053 28931 29062 29064
+ 16003 22724
+ 13899 29058
= 29066 29067
+ 16024 8
+ 16024 1
+ 5 29070
= 29069 29071
all 29072
spec 34 15986 4034
spec 29073 16526 29074
spec 29068 15984 29075
subst 29052 29054 28932 29065 29076
refl 29048
law 29078
subst 29051 29047 28932 29077 29079
+ 16003 16750
+ 13231 29058
= 29081 29082
spec 29073 64 29074
spec 29083 29040 29084
subst 29046 29048 28933 29080 29085
* 1295 1
+ 15984 29087
+ 15986 29088
+ 16003 28921
= 29090 29058
= 28921 1
+ 64 16526
+ 15984 29093
+ 13231 13899
+ 16030 29095
= 29096 1
+ 15984 16526
+ 64 29098
+ 16030 13899
+ 13231 29100
= 29101 16750
spec 25570 16526 25571
refl 29099
law 29104
subst 29102 29098 29040 29103 29105
spec 28378 16526 28379
subst 29097 29099 29041 29106 29107
= 28921 24733
= 28920 1
* 28938 1
* 28940 5
= 29112 1
+ 59 16534
+ 69 13907
= 29115 1
+ 64 16534
+ 13231 13907
= 29118 16750
refl 29117
law 29120
subst 29119 16534 16526 16539 29121
= 29115 17198
refl 29114
law 29124
subst 29123 59 64 16764 29125
subst 29116 29117 29093 29122 29126
spec 29020 1 29021
subst 29113 29114 29093 29127 29128
= 28920 64
refl 29087
law 29131
subst 29130 1295 28938 29033 29132
subst 29110 29111 29093 29129 29133
refl 29088
law 29135
subst 29109 29087 29093 29134 29136
subst 29092 29094 29041 29108 29137
refl 29089
law 29139
subst 29091 29088 29041 29138 29140
+ 1 28921
= 28922 29142
+ 16486 29088
refl 29144
law 29145
subst 29143 16486 15986 16491 29146
subst 28930 29089 29042 29141 29147
subst 28930 29042 28933 29086 29148
subst 28930 28933 28934 29039 29149
subst 28924 113 17 28929 29150
subst 28914 1295 127 28919 29151
mp 28910 28911 29152
intro 29153
mp 28907 4034 29154
intro 29155
gen 29156
mp 116 4034 29157
intro 29158
dne 29159
mp 28902 4034 29160
intro 29161
gen 29162
mp 131 4034 29163
intro 29164
dne 29165
intro 29166
intro 29167
gen 29168
gen 29169
gen 29170
gen 29171
mp 158 28897 29172
intro 29173
+ 1630 1
= 29175 133
imp 29176 89
all 29177
imp 29178 89
+ 11346 1
= 29180 1630
imp 29181 89
all 29182
imp 29183 89
+ 1630 8
= 29185 133
spec 29182 8 4034
+ 11346 18
= 29188 20750
+ 22650 1
= 29188 29190
= 29188 1
+ 112 263
+ 5 29193
+ 1 29194
+ 1295 113
+ 22650 15497
= 1 29197
= 29197 1
+ 28938 20750
+ 28940 28277
= 29201 1
+ 1 29193
+ 5 29203
spec 32 29193 23090
+ 263 20750
+ 5 29206
+ 447 28277
+ 17 29208
= 29209 25
= 29208 1
+ 1 1630
+ 5 11346
= 29213 8
spec 15181 112 15182
refl 29212
law 29216
subst 29214 1630 29193 29215 29217
+ 447 8
+ 5 1697
= 29219 29220
spec 15042 1 15043
spec 29221 112 29222
subst 29211 29212 29203 29218 29223
refl 29207
law 29225
subst 29210 29206 29203 29224 29226
+ 28940 1
+ 17 1697
= 29228 29229
spec 22752 263 22753
spec 29230 20750 29231
subst 29202 29207 29204 29227 29232
subst 29202 29204 29195 29205 29233
+ 28938 113
+ 28940 15497
= 29236 29228
refl 29235
law 29238
subst 29237 113 20750 28355 29239
+ 1 15497
= 29197 29241
refl 29196
law 29243
subst 29242 1295 28938 29033 29244
subst 29199 29235 29200 29240 29245
subst 29199 29200 29195 29234 29246
subst 29198 29196 29195 29247 29244
+ 29193 13
+ 127 447
+ 29250 22802
= 29251 1
+ 1 28938
+ 112 29253
+ 5 28940
+ 127 29255
= 29256 1
+ 112 28938
+ 1 29258
+ 127 28940
+ 5 29260
= 29261 8
+ 127 25
= 29263 28849
spec 23231 5 23232
spec 29264 263 29265
refl 29259
law 29267
subst 29262 29258 29194 29266 29268
spec 23240 28938 23241
subst 29257 29259 29195 29269 29270
+ 263 13
+ 112 29272
+ 447 22802
+ 127 29274
= 29275 128
= 29274 1
+ 1 1295
+ 5 22650
= 29279 8
refl 29278
law 29281
subst 29280 1295 28938 29033 29282
spec 29221 5 29222
subst 29277 29278 29253 29283 29284
refl 29273
law 29286
subst 29276 29272 29253 29285 29287
+ 29250 1
+ 127 1697
= 29289 29290
+ 1295 1
= 29292 23228
all 29293
spec 23 112 4034
spec 29294 263 29295
spec 29291 13 29296
subst 29252 29273 29254 29288 29297
subst 29252 29254 29195 29271 29298
+ 29193 8
+ 29250 18
= 29301 29289
refl 29300
law 29303
subst 29302 8 13 23032 29304
+ 1 18
= 29188 29306
refl 29185
law 29308
subst 29307 1630 29193 29215 29309
subst 29192 29300 29249 29305 29310
subst 29192 29249 29195 29299 29311
subst 29192 29195 29196 29248 29312
subst 29191 113 17 28929 29313
subst 29189 1295 127 28919 29314
mp 29186 29187 29315
intro 29316
mp 29184 4034 29317
intro 29318
gen 29319
mp 116 4034 29320
intro 29321
dne 29322
mp 29179 4034 29323
intro 29324
gen 29325
mp 131 4034 29326
intro 29327
dne 29328
intro 29329
intro 29330
gen 29331
gen 29332
gen 29333
gen 29334
mp 145 29174 29335
intro 29336
= 15499 17
spec 27405 8 4034
+ 263 18
= 29340 1
= 29340 13
= 1 20445
subst 29343 15497 112 4034 20574
subst 11248 112 15497 29344 11250
+ 1 28277
+ 20445 5
= 1 29347
= 29347 1
+ 20747 5
= 29350 1
+ 5 18076
spec 32 127 23090
+ 17 1295
= 29354 25
spec 17643 1 17644
refl 23239
law 29357
subst 29355 128 18076 29356 29358
+ 20747 1
+ 17 2613
= 29360 29361
spec 22752 127 22753
spec 29362 1 29363
subst 29351 23239 29352 29359 29364
subst 29351 29352 29346 29353 29365
= 29347 13
spec 17643 5 17644
refl 15498
law 29369
subst 29367 15497 28277 29368 29370
subst 29349 28871 29346 29366 29371
subst 29348 15498 29346 29372 29370
+ 127 13
+ 263 22802
= 29375 1
+ 5 20445
= 29377 8
refl 29241
law 29379
subst 29378 15497 28277 29368 29380
all 29221
spec 34 127 4034
spec 29382 1 29383
spec 23230 5 29384
subst 29376 29241 29346 29381 29385
= 29340 2613
refl 15499
law 29388
subst 29387 8 13 23032 29389
subst 29341 29374 29346 29386 29390
subst 29341 29346 15498 29373 29391
subst 29342 15497 112 29345 29392
subst 29341 113 17 28929 29393
mp 29338 29339 29394
intro 29395
mp 27407 4034 29396
intro 29397
gen 29398
mp 116 4034 29399
intro 29400
dne 29401
mp 22335 4034 29402
intro 29403
gen 29404
mp 116 4034 29405
intro 29406
dne 29407
intro 29408
intro 29409
gen 29410
gen 29411
gen 29412
mp 126 29337 29413
intro 29414
= 12857 1
spec 106 0 4034
= 12859 1
subst 29418 5 1 4034 13095
mp 29416 29417 29419
intro 29420
intro 29421
gen 29422
gen 29423
mp 111 29415 29424
intro 29425
= 25318 193
spec 100 51 4034
= 1 6
subst 29429 193 231 25337 28665
subst 25322 231 193 29430 25320
mp 29427 29428 29431
intro 29432
gen 29433
mp 103 29426 29434
intro 29435
spec 95 1 4034
spec 3 1 4034
mp 3 29437 29438
intro 29439
gen 29440
mp 98 29436 29441
intro 29442
= 25323 1
spec 90 0 4034
mp 29444 29445 25327
intro 29446
gen 29447
mp 93 29443 29448
intro 29449
* 69 193
* 17 221
= 29451 29452
imp 84 29453
all 29454
* 1 0
* 5 29456
= 1022 29457
ind 84
* 69 0
= 29460 1
* 5 0
* 17 0
= 29463 70
= 1 29462
mul0 1
law 29466
refl 29456
law 29468
subst 29465 29456 0 29467 29469
refl 29462
law 29471
subst 29464 0 29456 29470 29472
= 1 29463
mul0 5
law 29475
subst 29474 29462 0 29476 29472
subst 10691 29462 29457 29473 29477
mul0 59
law 29479
subst 29461 0 29457 29478 29480
mp 29458 29459 29481
* 1184 6
= 29483 1
+ 82 69
* 1184 5
+ 29486 1184
= 29487 1
+ 83 69
+ 25990 1184
= 29490 1
+ 59 5
* 17 29492
+ 69 17
* 112 29494
= 29495 1090
= 1 28251
mulS 5 1
law 29498
refl 221
law 29500
subst 29497 221 29492 29499 29501
refl 29493
law 29503
subst 29496 29492 221 29502 29504
= 1 29495
+ 69 1
* 112 29507
+ 25990 1090
= 29508 29509
spec 23631 59 23632
spec 29510 5 29511
subst 29506 29493 29489 29512 29504
subst 29491 29493 29452 29505 29513
= 29487 25079
refl 29485
law 29516
subst 29515 82 83 4034 29517
subst 29488 29489 29452 29514 29518
mulS 69 1
law 29520
subst 29484 29485 29452 29519 29521
intro 29522
gen 29523
mp 29455 29482 29524
gen 29525
gen 29526
mp 87 29450 29527
intro 29528
* 5881 5
= 29530 1
* 1 18
* 5 5881
= 29533 1
+ 16761 64
+ 15984 13231
= 29536 1
+ 70 64
+ 148 13231
+ 148 1
= 29539 29540
spec 66 1 4034
spec 65 5 29542
refl 29538
law 29544
subst 29541 64 59 29543 29545
= 29536 28331
spec 65 17 29542
refl 29535
law 29549
subst 29547 16761 70 29548 29550
subst 29537 29538 77 29546 29551
* 5 113
+ 15984 59
= 29553 29554
spec 73 17 22892
spec 29555 5 29556
subst 29534 29535 77 29552 29557
* 5881 1
* 1 5881
= 29559 29560
spec 66 18 4034
spec 29561 1 29562
subst 29531 29532 77 29558 29563
gen 29564
gen 29565
gen 29566
mp 81 29529 29567
intro 29568
* 17 28456
+ 69 220
= 29570 29571
imp 72 29572
all 29573
* 5 25323
+ 59 29462
= 29575 29576
ind 72
* 17 12857
= 29579 1
= 69 1
+ 59 0
+ 69 0
= 29583 29507
refl 29582
law 29585
subst 29584 0 29462 29477 29586
= 1 29583
add0 59
law 29589
subst 29588 29582 59 29590 29586
subst 29581 29582 29576 29587 29591
= 29579 70
refl 29575
law 29594
subst 29593 25323 1 25327 29595
subst 29580 59 29576 29592 29596
mp 29577 29578 29597
* 112 28470
= 29599 1
* 17 9
* 112 681
= 29602 1
+ 68 17
* 112 18
+ 29605 112
= 29606 1
+ 71 17
+ 1184 148
+ 29609 112
= 29610 1
+ 70 17
+ 69 29612
+ 148 112
+ 1184 29614
+ 1184 1
= 29615 29616
mulS 17 1
law 29618
subst 28171 220 29612 29619 28173
refl 29613
law 29621
subst 29617 29612 220 29620 29622
+ 29609 1
+ 1184 29540
= 29624 29625
+ 17837 5
+ 29627 1
+ 17837 8
= 29628 29629
all 29630
spec 23 69 4034
spec 29631 70 29632
spec 29626 17 29633
subst 29611 29613 29571 29623 29634
= 29606 20750
refl 29604
law 29637
subst 29636 68 71 4034 29638
subst 29607 29608 29571 29635 29639
mulS 17 8
law 29641
subst 29603 29604 29571 29640 29642
= 29599 1090
refl 29570
law 29645
subst 29644 28456 9 28473 29646
subst 29600 29601 29571 29643 29647
intro 29648
gen 29649
mp 29574 29598 29650
gen 29651
gen 29652
mp 75 29569 29653
intro 29654
= 221 26849
imp 65 29656
all 29657
= 29456 48
ind 65
= 29462 1
* 0 5
= 1 29662
spec 49 1 4034
refl 48
law 29665
subst 29663 48 0 29664 29666
subst 29661 0 48 29667 29467
mp 29659 29660 29668
= 28251 1
= 29494 1
+ 64 5
= 1 19959
spec 62 1 4034
spec 61 5 29674
refl 26849
law 29676
subst 29673 26849 29672 29675 29677
= 29494 42
refl 29492
law 29680
subst 29679 59 64 4034 29681
subst 29671 29672 26849 29678 29682
subst 29670 29492 26849 29683 29499
intro 29684
gen 29685
mp 29658 29669 29686
gen 29687
mp 67 29655 29688
intro 29689
* 6 193
+ 221 193
= 29691 29692
imp 61 29693
all 29694
+ 29456 0
= 26972 29696
ind 61
= 26976 1
+ 29462 0
= 1 29700
add0 29456
law 29702
refl 29696
law 29704
subst 29701 29696 29456 29703 29705
subst 10691 29456 29696 29706 29470
subst 29699 0 29696 29707 26980
mp 29697 29698 29708
* 168 6
= 29710 1
+ 347 168
= 29712 1
+ 60 6
+ 69 5
+ 29715 168
= 29716 1
+ 60 5
s 29718
+ 29715 17
s 29720
= 29721 1
+ 29492 1
s 29723
+ 29494 5
s 29725
= 29726 1
+ 29492 193
+ 29494 6
= 29729 28689
refl 29728
law 29731
subst 29730 29492 221 29502 29732
= 1 29729
addS 29492 1
law 29735
subst 29734 29728 29724 29736 29732
subst 29727 29728 29692 29733 29737
= 29721 193
+ 29715 1
+ 29507 5
= 29740 29741
+ 1278 1
+ 29616 5
= 29743 29744
all 29745
spec 29 59 4034
spec 29746 1 29747
spec 29742 5 29748
refl 29719
law 29750
subst 29739 29718 29723 29749 29751
subst 29722 29724 29692 29738 29752
addS 60 5
law 29754
subst 29717 29719 29692 29753 29755
= 29712 28693
subst 29757 58 60 4034 27096
subst 29713 29714 29692 29756 29758
mulS 6 1
law 29760
subst 29711 27094 29692 29759 29761
intro 29762
gen 29763
mp 29695 29709 29764
gen 29765
mp 63 29690 29766
intro 29767
* 51 193
= 29769 193
imp 56 29770
all 29771
= 27914 0
ind 56
mp 29773 29774 27996
* 51 6
= 29776 1
+ 55 51
+ 237 51
= 29779 1
+ 55 0
s 29781
+ 237 0
s 29783
= 29784 1
s 55
= 238 193
refl 29786
law 29788
subst 29787 55 1 4034 29789
= 29784 193
add0 55
law 29792
refl 29782
law 29794
subst 29791 29781 55 29793 29795
subst 29785 29786 193 29790 29796
addS 55 0
law 29798
subst 29780 29782 193 29797 29799
mulS 51 1
law 29801
subst 29777 29778 193 29800 29802
intro 29803
gen 29804
mp 29772 29775 29805
mp 57 29768 29806
intro 29807
= 13100 1
+ 29456 1
+ 29462 5
= 29811 1
= 29811 13
refl 29810
law 29814
subst 29813 29456 0 29467 29815
subst 29812 2 1 29438 29816
mulS 1 0
law 29818
subst 29809 29810 1 29817 29819
gen 29820
mp 54 29808 29821
intro 29822
* 0 193
= 29824 0
imp 49 29825
all 29826
* 0 0
= 29828 0
ind 49
mul0 0
law 29831
mp 29829 29830 29832
* 0 6
= 29834 1
+ 48 0
+ 29662 0
= 29837 1
add0 48
law 29839
subst 29838 48 0 4034 29840
mulS 0 1
law 29842
subst 29835 29836 0 29841 29843
intro 29844
gen 29845
mp 29827 29833 29846
mp 50 29823 29847
intro 29848
= 113 25
imp 29850 11805
= 128 8
imp 29852 28184
all 29853
spec 40 17 4034
spec 29854 5 29855
spec 29851 1 29856
= 135 1
= 28745 1
spec 14 5 25319
subst 29859 13 8 29860 4034
subst 29858 42 8 29861 28781
mp 36 29857 29862
intro 29863
gen 29864
gen 29865
gen 29866
mp 47 29849 29867
intro 29868
+ 17 193
= 29870 28456
imp 29871 37
imp 38 29872
all 29873
= 12857 25323
imp 29875 104
ind 38
subst 29418 25323 1 25327 4034
subst 512 12857 1 29878 28705
intro 29879
mp 29876 29877 29880
= 28741 9
inj 25 8
law 29883
+ 112 6
= 29885 1
subst 29886 28456 9 28473 4034
= 1 29885
addS 17 1
law 29889
refl 29870
law 29891
subst 29888 29870 28741 29890 29892
subst 28743 29870 9 29887 29893
mp 29882 29884 29894
mp 36 4034 29895
intro 29896
intro 29897
gen 29898
mp 29874 29881 29899
gen 29900
gen 29901
mp 41 29869 29902
intro 29903
+ 112 18
= 29905 1
+ 5881 5
= 29907 1
+ 22802 1
+ 17 112
+ 29910 1
= 29911 23491
spec 22752 17 22753
spec 29912 1 29913
= 29907 13
spec 20751 5 20752
refl 19
law 29917
subst 29915 18 22802 29916 29918
subst 29908 29909 31 29914 29919
= 1 29907
+ 5881 1
= 29922 23490
spec 15501 5 15502
spec 29923 1 29924
subst 29921 19 20 29925 29918
subst 29906 19 31 29920 29926
gen 29927
gen 29928
gen 29929
mp 35 29904 29930
intro 29931
+ 17 13
+ 135 17
= 1 29934
spec 15501 1 15502
spec 22751 5 29936
refl 26
law 29938
subst 29935 26 29933 29937 29939
= 29905 113
refl 20
law 29942
subst 29941 8 13 23032 29943
subst 29906 29933 26 29940 29944
subst 29908 20 26 29945 29925
gen 29946
gen 29947
gen 29948
mp 30 29932 29949
intro 29950
+ 18 193
+ 17 28456
= 29952 29953
imp 21 29954
all 29955
+ 8 0
+ 5 25323
= 29957 29958
ind 21
+ 18 0
= 29961 1
= 18 25
= 1 12857
refl 25323
law 29965
subst 29964 25323 1 25327 29966
subst 29963 1 25323 29967 12685
add0 8
law 29969
subst 29962 8 29958 29968 29970
mp 29959 29960 29971
+ 5881 6
= 29973 1
s 19
s 29907
= 29976 1
s 20
s 29905
= 29979 1
+ 17 9
+ 112 681
= 29982 113
refl 29981
law 29984
subst 29983 9 28456 28476 29985
= 1 29982
addS 17 8
law 29988
subst 29987 29981 29978 29989 29985
subst 29980 29981 29953 29986 29990
= 29976 193
refl 29975
law 29993
subst 29992 19 20 4034 29994
subst 29977 29978 29953 29991 29995
addS 18 1
law 29997
subst 29974 29975 29953 29996 29998
intro 29999
gen 30000
mp 29956 29972 30001
gen 30002
gen 30003
mp 24 29951 30004
intro 30005
= 28456 25265
imp 14 30007
all 30008
= 25323 2
ind 14
= 1 19010
refl 2
law 30013
subst 30012 2 1 29438 30014
subst 29416 1 2 30015 25327
mp 30010 30011 30016
s 13
= 1 25268
spec 11 1 4034
spec 10 5 30020
subst 30019 25265 30018 30021 25339
= 681 193
refl 9
law 30024
subst 30023 8 13 4034 30025
subst 28469 30018 25265 30022 30026
subst 28701 9 25265 30027 28473
intro 30028
gen 30029
mp 30009 30017 30030
gen 30031
mp 16 30006 30032
intro 30033
+ 6 193
s 28456
= 30035 30036
imp 10 30037
all 30038
+ 193 0
= 30040 25324
ind 10
+ 6 0
= 30043 1
subst 28643 1 25323 29967 28665
add0 193
law 30046
subst 30044 193 25324 30045 30047
mp 30041 30042 30048
+ 168 6
= 30050 1
s 7
s 25271
= 30053 1
s 9
s 681
= 30056 193
refl 30055
law 30058
subst 30057 9 28456 28476 30059
= 30053 193
refl 30052
law 30062
subst 30061 7 9 4034 30063
subst 30054 30055 30036 30060 30064
addS 6 1
law 30066
subst 30051 30052 30036 30065 30067
intro 30068
gen 30069
mp 30039 30049 30070
gen 30071
mp 12 30034 30072
intro 30073
+ 0 193
= 30075 193
imp 3 30076
all 30077
= 27988 0
ind 3
mp 30079 30080 12759
+ 0 6
= 30082 1
s 2
s 19010
= 30085 193
refl 30084
law 30087
subst 30086 2 1 4034 30088
addS 0 1
law 30090
subst 30083 30084 193 30089 30091
intro 30092
gen 30093
mp 30078 30081 30094
mp 4 30074 30095"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n4) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n3) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n10)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n3) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((∀ n20 : Nat, ((((((((∀ n21 : Nat, ((((Nat.succ n2) + n21) = n13) → False)) → False) → (n20 = 0)) → ((((∀ n21 : Nat, (((n13 + n21) = n2) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((((n13 + n21) = n2) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n2) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ n2) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n2) * n26))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n13) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n13) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n13) * n26))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n21) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n23 * n24) * n20) = n22) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n21 : Nat, ((n13 = (n21 + n21)) → False)) → False) → False) → (n18 = n20)) → ((((∀ n21 : Nat, ((n13 = (n21 + n21)) → False)) → False) → (n18 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n20 : Nat, ((((Nat.succ n13) + n20) = n8) → False)) → False) → (n19 = 0)) → ((((∀ n20 : Nat, (((n8 + n20) = n13) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((n8 + n20) = n13) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n13) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n13) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n13) * n25))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n8) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n8) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n8) * n25))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n20) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n22 * n23) * n19) = n21) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n16 = (n18 * n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n18 : Nat, ((n0 = ((n18 * (Nat.succ ((Nat.succ n8) * n1))) + n17)) → False)) → False) → False)) → False) → ((n15 = (n16 * n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n4)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)))) ∧ (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n3) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n10)))) ∧ (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n3)) → (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, ((∃ n18 : Nat, (∃ n19 : Nat, ((∃ n20 : Nat, ((((∃ n21 : Nat, (((Nat.succ n2) + n21) = n13)) → (n20 = 0)) ∧ ((∃ n21 : Nat, ((n13 + n21) = n2)) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (((n13 + n21) = n2) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n2)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ n2) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n2) * n26))) + n22)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n13)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n13) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n13) * n26))) + n23)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n21)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)))))))) ∧ (((n23 * n24) * n20) = n22))))))))))) ∧ ((((∃ n21 : Nat, (n13 = (n21 + n21))) → False) → (n18 = n20)) ∧ ((∃ n21 : Nat, (n13 = (n21 + n21))) → (n18 = 0))))) ∧ ((((∃ n20 : Nat, (((Nat.succ n13) + n20) = n8)) → (n19 = 0)) ∧ ((∃ n20 : Nat, ((n8 + n20) = n13)) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (((n8 + n20) = n13) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n13)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ n13) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n13) * n25))) + n21)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n8)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n8) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n8) * n25))) + n22)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n20)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)))))))) ∧ (((n22 * n23) * n19) = n21))))))))))) ∧ (n16 = (n18 * n19)))))) ∧ (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n18 : Nat, (n0 = ((n18 * (Nat.succ ((Nat.succ n8) * n1))) + n17)))) ∧ (n15 = (n16 * n17)))))) ∧ ((∃ n16 : Nat, (((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15))))))))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))))))))) :=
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
