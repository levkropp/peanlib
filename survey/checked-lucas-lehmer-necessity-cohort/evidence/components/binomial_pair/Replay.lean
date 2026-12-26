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
v n6
s 22
+ 23 2
v n7
s 25
s 26
* 27 4
s 28
= 24 29
imp 30 8
all 31
imp 32 8
* 2 29
+ 34 22
= 12 35
imp 36 8
all 37
imp 38 8
imp 39 8
imp 33 40
imp 41 8
s 4
+ 43 2
v n8
s 45
= 44 46
imp 47 8
all 48
imp 49 8
s 12
+ 51 2
v n3
s 53
v n4
* 54 55
s 56
= 52 57
imp 58 8
all 59
imp 60 8
v n5
* 2 57
+ 63 12
= 62 64
imp 65 8
all 66
imp 67 8
imp 68 8
imp 61 69
imp 70 8
v n13
s 72
+ 73 2
= 74 22
imp 75 8
all 76
imp 77 8
= 12 0
imp 78 79
+ 22 2
= 81 72
imp 82 8
all 83
imp 84 8
v n9
+ 86 53
v n16
= 87 88
s 1
+ 90 2
= 91 6
imp 92 8
all 93
imp 94 8
+ 13 1
= 12 96
imp 97 8
all 98
imp 99 8
imp 100 8
imp 95 101
imp 102 8
v n21
= 52 104
imp 105 8
all 106
imp 107 8
* 51 53
s 109
= 44 110
imp 111 8
all 112
imp 113 8
* 2 110
+ 115 4
= 55 116
imp 117 8
all 118
imp 119 8
imp 120 8
imp 114 121
imp 122 8
* 51 4
s 124
+ 125 2
s 51
* 127 53
s 128
= 126 129
imp 130 8
all 131
imp 132 8
* 2 129
+ 134 124
= 55 135
imp 136 8
all 137
imp 138 8
imp 139 8
imp 133 140
imp 141 8
imp 123 142
imp 108 143
all 144
all 145
s 62
+ 147 2
v n19
s 149
* 150 4
s 151
= 148 152
imp 153 8
all 154
imp 155 8
* 2 152
+ 157 62
= 12 158
imp 159 8
all 160
imp 161 8
imp 162 8
imp 156 163
imp 164 8
imp 165 8
imp 146 166
imp 167 8
imp 168 8
imp 103 169
imp 170 8
imp 171 8
all 172
imp 173 8
imp 174 8
all 175
imp 176 8
v n14
= 52 178
imp 179 8
all 180
imp 181 8
imp 182 143
all 183
all 184
s 55
+ 186 2
v n12
s 188
* 189 4
s 190
= 187 191
imp 192 8
all 193
imp 194 8
* 2 191
+ 196 55
= 12 197
imp 198 8
all 199
imp 200 8
imp 201 8
imp 195 202
imp 203 8
imp 204 8
imp 185 205
imp 206 8
imp 207 8
imp 103 208
imp 209 8
imp 210 8
all 211
imp 212 8
imp 213 8
all 214
imp 215 8
= 52 45
imp 217 8
all 218
imp 219 8
imp 220 143
all 221
all 222
+ 54 2
* 23 4
s 225
= 224 226
imp 227 8
all 228
imp 229 8
* 2 226
+ 231 53
= 12 232
imp 233 8
all 234
imp 235 8
imp 236 8
imp 230 237
imp 238 8
imp 239 8
imp 223 240
imp 241 8
imp 242 8
imp 103 243
imp 244 8
imp 245 8
all 246
imp 247 8
imp 248 8
all 249
imp 250 8
* 4 2
* 252 22
= 253 12
imp 254 8
imp 251 255
imp 256 8
imp 257 8
imp 216 258
imp 259 8
imp 260 8
imp 177 261
imp 262 8
imp 263 8
imp 89 264
imp 265 8
imp 266 8
all 267
imp 268 8
imp 269 8
all 270
imp 271 8
imp 272 8
all 273
imp 274 8
imp 275 8
all 276
imp 277 8
imp 85 278
imp 279 8
imp 80 280
imp 281 8
* 1 53
s 283
= 91 284
imp 285 8
all 286
imp 287 8
* 2 284
+ 289 1
= 55 290
imp 291 8
all 292
imp 293 8
imp 294 8
imp 288 295
imp 296 8
v n15
= 148 298
imp 299 8
all 300
imp 301 8
* 147 45
s 303
= 187 304
imp 305 8
all 306
imp 307 8
* 2 304
+ 309 55
= 86 310
imp 311 8
all 312
imp 313 8
imp 314 8
imp 308 315
imp 316 8
* 147 22
s 318
= 224 319
imp 320 8
all 321
imp 322 8
* 2 319
+ 324 53
= 25 325
imp 326 8
all 327
imp 328 8
imp 329 8
imp 323 330
imp 331 8
s 147
* 333 45
s 334
= 52 335
imp 336 8
all 337
imp 338 8
* 2 335
+ 340 12
= 86 341
imp 342 8
all 343
imp 344 8
imp 345 8
imp 339 346
imp 347 8
* 333 22
s 349
= 44 350
imp 351 8
all 352
imp 353 8
* 2 350
+ 355 4
= 25 356
imp 357 8
all 358
imp 359 8
imp 360 8
imp 354 361
imp 362 8
v n23
s 364
= 52 365
imp 366 8
all 367
imp 368 8
= 44 365
imp 370 8
all 371
imp 372 8
imp 373 8
imp 369 374
imp 375 8
* 0 62
s 90
* 378 1
* 379 55
+ 377 380
v n24
s 382
* 383 4
+ 381 384
* 383 2
+ 53 386
= 385 387
imp 388 8
all 389
imp 390 8
imp 391 8
all 392
imp 393 8
* 1 62
* 0 55
+ 395 396
+ 397 384
+ 12 386
= 398 399
imp 400 8
all 401
imp 402 8
imp 403 8
all 404
imp 405 8
imp 406 8
imp 394 407
imp 408 8
imp 409 8
imp 376 410
imp 411 8
imp 363 412
imp 348 413
imp 332 414
imp 317 415
imp 302 416
all 417
all 418
all 419
all 420
all 421
v n10
s 423
* 424 53
s 425
= 24 426
imp 427 8
all 428
imp 429 8
* 2 426
+ 431 22
= 55 432
imp 433 8
all 434
imp 435 8
imp 436 8
imp 430 437
imp 438 8
* 424 4
s 440
= 148 441
imp 442 8
all 443
imp 444 8
* 2 441
+ 446 62
= 12 447
imp 448 8
all 449
imp 450 8
imp 451 8
imp 445 452
imp 453 8
imp 454 8
imp 439 455
imp 456 8
imp 457 8
imp 422 458
imp 459 8
imp 460 8
imp 21 461
imp 462 8
imp 463 8
imp 297 464
imp 465 8
imp 466 8
all 467
imp 468 8
imp 469 8
all 470
imp 471 8
imp 472 8
all 473
imp 474 8
imp 475 8
all 476
imp 477 8
* 12 4
= 53 479
imp 480 8
imp 478 481
imp 482 8
imp 483 8
imp 282 484
imp 485 8
imp 486 8
all 487
imp 488 8
imp 489 8
all 490
imp 491 8
imp 492 8
all 493
imp 494 8
+ 12 4
s 496
+ 497 2
s 54
* 499 55
s 500
= 498 501
imp 502 8
all 503
imp 504 8
* 2 501
+ 506 496
= 62 507
imp 508 8
all 509
imp 510 8
imp 511 8
imp 505 512
imp 513 8
imp 514 8
imp 495 515
imp 516 8
imp 517 8
imp 71 518
imp 519 8
imp 520 8
all 521
imp 522 8
imp 523 8
all 524
imp 525 8
imp 50 526
all 527
imp 528 8
imp 42 529
imp 530 8
imp 531 8
imp 21 532
imp 533 8
imp 534 8
all 535
imp 536 8
imp 537 8
all 538
imp 539 8
= 148 29
imp 541 8
all 542
imp 543 8
+ 34 62
= 12 545
imp 546 8
all 547
imp 548 8
imp 549 8
imp 544 550
imp 551 8
* 12 2
= 53 553
imp 554 8
imp 478 555
imp 556 8
imp 557 8
imp 282 558
imp 559 8
imp 560 8
all 561
imp 562 8
imp 563 8
all 564
imp 565 8
imp 566 8
all 567
imp 568 8
imp 569 515
imp 570 8
imp 571 8
imp 71 572
imp 573 8
imp 574 8
all 575
imp 576 8
imp 577 8
all 578
imp 579 8
imp 50 580
all 581
imp 582 8
imp 552 583
imp 584 8
imp 585 8
imp 21 586
imp 587 8
imp 588 8
all 589
imp 590 8
imp 591 8
all 592
imp 593 8
= 148 178
imp 595 8
all 596
imp 597 8
s 298
= 52 599
imp 600 8
all 601
imp 602 8
= 44 599
imp 604 8
all 605
imp 606 8
imp 607 8
imp 603 608
imp 609 8
+ 395 380
s 88
* 612 4
+ 611 613
* 612 2
+ 53 615
= 614 616
imp 617 8
all 618
imp 619 8
imp 620 8
all 621
imp 622 8
* 1 55
+ 395 624
+ 625 613
+ 12 615
= 626 627
imp 628 8
all 629
imp 630 8
imp 631 8
all 632
imp 633 8
imp 634 8
imp 623 635
imp 636 8
imp 637 8
imp 610 638
imp 639 8
imp 363 640
imp 348 641
imp 332 642
imp 317 643
imp 598 644
all 645
all 646
all 647
all 648
all 649
s 86
* 651 53
s 652
= 24 653
imp 654 8
all 655
imp 656 8
* 2 653
+ 658 22
= 55 659
imp 660 8
all 661
imp 662 8
imp 663 8
imp 657 664
imp 665 8
* 651 4
s 667
= 148 668
imp 669 8
all 670
imp 671 8
* 2 668
+ 673 62
= 12 674
imp 675 8
all 676
imp 677 8
imp 678 8
imp 672 679
imp 680 8
imp 681 8
imp 666 682
imp 683 8
imp 684 8
imp 650 685
imp 686 8
imp 687 8
imp 21 688
imp 689 8
imp 690 8
imp 297 691
imp 692 8
imp 693 8
all 694
imp 695 8
imp 696 8
all 697
imp 698 8
imp 699 8
all 700
imp 701 8
imp 702 8
all 703
imp 704 8
* 26 4
+ 62 706
* 26 2
+ 53 708
= 707 709
imp 710 8
all 711
imp 712 8
imp 713 8
all 714
imp 715 8
+ 55 706
+ 12 708
= 717 718
imp 719 8
all 720
imp 721 8
imp 722 8
all 723
imp 724 8
imp 725 8
imp 716 726
imp 727 8
imp 705 728
imp 594 729
imp 540 730
all 731
all 732
all 733
all 734
all 735
all 736"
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
= 59 0
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
= 8 0
imp 221 196
all 222
all 223
* 17 198
* 5 198
= 225 226
imp 227 37
imp 122 228
all 229
all 230
all 231
all 228
all 233
all 234
= 7 17
imp 236 89
all 237
imp 238 89
imp 205 239
all 240
all 241
s 132
+ 243 1
v n5
s 245
= 244 246
imp 247 89
all 248
imp 249 89
* 243 5
+ 251 117
= 252 245
* 243 1
+ 254 17
= 255 245
imp 256 209
imp 253 257
imp 250 258
all 259
all 260
all 261
all 262
all 263
all 264
s 117
= 174 266
imp 267 89
all 268
imp 269 89
* 266 1
+ 271 17
= 272 132
imp 273 89
all 274
imp 275 89
imp 276 89
imp 270 277
imp 278 89
= 7 266
imp 280 89
all 281
imp 282 89
+ 271 5
= 284 132
imp 285 89
all 286
imp 287 89
imp 288 89
imp 283 289
imp 290 89
imp 291 109
imp 279 292
all 293
all 294
all 295
all 296
* 173 117
s 298
= 7 299
imp 300 89
all 301
imp 302 89
* 1 299
+ 304 5
= 132 305
imp 306 89
all 307
imp 308 89
imp 309 89
imp 303 310
imp 311 89
* 299 1
+ 313 5
= 314 132
imp 315 89
all 316
imp 317 89
imp 318 89
imp 303 319
imp 320 89
imp 312 321
all 322
all 323
all 324
all 325
* 266 132
s 327
= 174 328
imp 329 89
all 330
imp 331 89
* 1 328
+ 333 17
= 245 334
imp 335 89
all 336
imp 337 89
imp 338 89
imp 332 339
imp 340 89
= 7 328
imp 342 89
all 343
imp 344 89
+ 333 5
= 245 346
imp 347 89
all 348
imp 349 89
imp 350 89
imp 345 351
imp 352 89
imp 353 109
imp 341 354
all 355
all 356
all 357
all 358
all 359
s 51
+ 361 1
* 51 117
s 363
= 362 364
imp 365 89
all 366
imp 367 89
* 1 364
+ 369 51
= 132 370
imp 371 89
all 372
imp 373 89
imp 374 89
imp 368 375
imp 376 89
+ 51 1
* 51 5
s 379
= 378 380
imp 381 89
all 382
imp 383 89
* 1 380
+ 385 0
= 17 386
imp 387 89
all 388
imp 389 89
imp 390 89
imp 384 391
imp 392 89
+ 246 1
= 394 0
imp 395 89
all 396
imp 397 89
v n8
* 246 399
s 400
= 244 401
imp 402 89
all 403
imp 404 89
v n9
* 1 401
+ 407 132
= 406 408
imp 409 89
all 410
imp 411 89
imp 412 89
imp 405 413
imp 414 89
+ 266 1
v n6
* 246 417
s 418
= 416 419
imp 420 89
all 421
imp 422 89
v n7
* 1 419
+ 425 117
= 424 426
imp 427 89
all 428
imp 429 89
imp 430 89
imp 423 431
imp 432 89
s 246
* 434 399
s 435
= 174 436
imp 437 89
all 438
imp 439 89
* 1 436
+ 441 17
= 406 442
imp 443 89
all 444
imp 445 89
imp 446 89
imp 440 447
imp 448 89
* 434 417
s 450
= 7 451
imp 452 89
all 453
imp 454 89
* 1 451
+ 456 5
= 424 457
imp 458 89
all 459
imp 460 89
imp 461 89
imp 455 462
imp 463 89
v n14
= 174 465
imp 466 89
all 467
imp 468 89
= 7 465
imp 470 89
all 471
imp 472 89
imp 473 89
imp 469 474
imp 475 89
* 465 245
s 361
v n13
* 478 479
* 480 132
+ 477 481
v n15
* 483 5
+ 482 484
* 483 1
+ 117 486
= 485 487
imp 488 89
all 489
imp 490 89
imp 491 89
all 492
imp 493 89
* 479 245
* 465 132
+ 495 496
+ 497 484
+ 17 486
= 498 499
imp 500 89
all 501
imp 502 89
imp 503 89
all 504
imp 505 89
imp 506 89
imp 494 507
imp 508 89
imp 509 89
imp 476 510
imp 511 89
imp 464 512
imp 449 513
imp 433 514
imp 415 515
imp 398 516
all 517
all 518
all 519
all 520
all 521
s 417
+ 523 1
= 524 364
imp 525 89
all 526
imp 527 89
+ 369 417
= 132 529
imp 530 89
all 531
imp 532 89
imp 533 89
imp 528 534
imp 535 89
= 394 380
imp 537 89
all 538
imp 539 89
+ 385 245
= 17 541
imp 542 89
all 543
imp 544 89
imp 545 89
imp 540 546
imp 547 89
imp 548 89
imp 536 549
imp 550 89
imp 551 89
imp 522 552
imp 553 89
imp 554 89
imp 393 555
imp 556 89
imp 557 89
imp 377 558
imp 559 89
imp 560 89
all 561
imp 562 89
imp 563 89
all 564
imp 565 89
imp 566 89
all 567
imp 568 89
imp 569 89
all 570
imp 571 89
= 5 51
imp 573 197
imp 574 89
imp 572 575
all 576
all 577
all 578
all 579
all 580
s 243
* 582 5
s 583
= 416 584
imp 585 89
all 586
imp 587 89
* 1 584
+ 589 117
= 17 590
imp 591 89
all 592
imp 593 89
imp 594 89
imp 588 595
imp 596 89
= 7 246
imp 598 89
all 599
imp 600 89
v n11
s 602
+ 603 1
= 604 417
imp 605 89
all 606
imp 607 89
= 17 0
imp 608 609
+ 417 1
= 611 602
imp 612 89
all 613
imp 614 89
+ 406 117
= 616 465
= 362 380
imp 618 89
all 619
imp 620 89
+ 385 51
= 17 622
imp 623 89
all 624
imp 625 89
imp 626 89
imp 621 627
imp 628 89
v n19
= 174 630
imp 631 89
all 632
imp 633 89
* 173 5
s 635
+ 636 1
s 173
* 638 117
s 639
= 637 640
imp 641 89
all 642
imp 643 89
* 1 640
+ 645 635
= 132 646
imp 647 89
all 648
imp 649 89
imp 650 89
imp 644 651
imp 652 89
imp 312 653
imp 634 654
all 655
all 656
v n17
s 658
* 659 5
s 660
= 394 661
imp 662 89
all 663
imp 664 89
* 1 661
+ 666 245
= 17 667
imp 668 89
all 669
imp 670 89
imp 671 89
imp 665 672
imp 673 89
imp 674 89
imp 657 675
imp 676 89
imp 677 89
imp 629 678
imp 679 89
imp 680 89
all 681
imp 682 89
imp 683 89
all 684
imp 685 89
imp 469 654
all 687
all 688
v n12
s 690
* 691 5
s 692
= 244 693
imp 694 89
all 695
imp 696 89
* 1 693
+ 698 132
= 17 699
imp 700 89
all 701
imp 702 89
imp 703 89
imp 697 704
imp 705 89
imp 706 89
imp 689 707
imp 708 89
imp 709 89
imp 629 710
imp 711 89
imp 712 89
all 713
imp 714 89
imp 715 89
all 716
imp 717 89
= 174 399
imp 719 89
all 720
imp 721 89
imp 722 654
all 723
all 724
* 523 5
s 726
= 416 727
imp 728 89
all 729
imp 730 89
* 1 727
+ 732 117
= 17 733
imp 734 89
all 735
imp 736 89
imp 737 89
imp 731 738
imp 739 89
imp 740 89
imp 725 741
imp 742 89
imp 743 89
imp 629 744
imp 745 89
imp 746 89
all 747
imp 748 89
imp 749 89
all 750
imp 751 89
* 59 417
= 753 17
imp 754 89
imp 752 755
imp 756 89
imp 757 89
imp 718 758
imp 759 89
imp 760 89
imp 686 761
imp 762 89
imp 763 89
imp 617 764
imp 765 89
imp 766 89
all 767
imp 768 89
imp 769 89
all 770
imp 771 89
imp 772 89
all 773
imp 774 89
imp 775 89
all 776
imp 777 89
imp 615 778
imp 779 89
imp 610 780
imp 781 89
= 394 483
imp 783 89
all 784
imp 785 89
v n21
s 787
= 174 788
imp 789 89
all 790
imp 791 89
= 7 788
imp 793 89
all 794
imp 795 89
imp 796 89
imp 792 797
imp 798 89
* 0 245
* 478 51
* 801 132
+ 800 802
v n22
s 804
* 805 5
+ 803 806
* 805 1
+ 117 808
= 807 809
imp 810 89
all 811
imp 812 89
imp 813 89
all 814
imp 815 89
* 51 245
* 0 132
+ 817 818
+ 819 806
+ 17 808
= 820 821
imp 822 89
all 823
imp 824 89
imp 825 89
all 826
imp 827 89
imp 828 89
imp 816 829
imp 830 89
imp 831 89
imp 799 832
imp 833 89
imp 464 834
imp 449 835
imp 433 836
imp 415 837
imp 786 838
all 839
all 840
all 841
all 842
all 843
v n10
s 845
* 846 117
s 847
= 524 848
imp 849 89
all 850
imp 851 89
* 1 848
+ 853 417
= 132 854
imp 855 89
all 856
imp 857 89
imp 858 89
imp 852 859
imp 860 89
* 846 5
s 862
= 394 863
imp 864 89
all 865
imp 866 89
* 1 863
+ 868 245
= 17 869
imp 870 89
all 871
imp 872 89
imp 873 89
imp 867 874
imp 875 89
imp 876 89
imp 861 877
imp 878 89
imp 879 89
imp 844 880
imp 881 89
imp 882 89
imp 393 883
imp 884 89
imp 885 89
imp 377 886
imp 887 89
imp 888 89
all 889
imp 890 89
imp 891 89
all 892
imp 893 89
imp 894 89
all 895
imp 896 89
imp 897 89
all 898
imp 899 89
= 117 69
imp 901 89
imp 900 902
imp 903 89
imp 904 89
imp 782 905
imp 906 89
imp 907 89
all 908
imp 909 89
imp 910 89
all 911
imp 912 89
imp 913 89
all 914
imp 915 89
s 18
+ 917 1
s 266
* 919 132
s 920
= 918 921
imp 922 89
all 923
imp 924 89
* 1 921
+ 926 18
= 245 927
imp 928 89
all 929
imp 930 89
imp 931 89
imp 925 932
imp 933 89
imp 934 89
imp 916 935
imp 936 89
imp 937 89
imp 341 938
imp 939 89
imp 940 89
all 941
imp 942 89
imp 943 89
all 944
imp 945 89
imp 601 946
all 947
imp 948 89
imp 597 949
imp 950 89
imp 951 89
imp 393 952
imp 953 89
imp 954 89
all 955
imp 956 89
imp 957 89
all 958
imp 959 89
= 244 727
imp 961 89
all 962
imp 963 89
+ 732 132
= 17 965
imp 966 89
all 967
imp 968 89
imp 969 89
imp 964 970
imp 971 89
= 7 424
imp 973 89
all 974
imp 975 89
s 479
+ 977 1
= 978 417
imp 979 89
all 980
imp 981 89
imp 982 609
= 611 479
imp 984 89
all 985
imp 986 89
v n16
= 616 988
= 174 787
imp 990 89
all 991
imp 992 89
imp 993 654
all 994
all 995
s 630
* 997 5
s 998
= 394 999
imp 1000 89
all 1001
imp 1002 89
* 1 999
+ 1004 245
= 17 1005
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
imp 1003 1010
imp 1011 89
imp 1012 89
imp 996 1013
imp 1014 89
imp 1015 89
imp 629 1016
imp 1017 89
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
all 1022
imp 1023 89
imp 1024 761
imp 1025 89
imp 1026 89
imp 989 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
imp 987 1041
imp 1042 89
imp 983 1043
imp 1044 89
v n23
s 1046
= 174 1047
imp 1048 89
all 1049
imp 1050 89
= 7 1047
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 1051 1056
imp 1057 89
v n24
s 1059
* 1060 5
+ 803 1061
* 1060 1
+ 117 1063
= 1062 1064
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
all 1069
imp 1070 89
+ 819 1061
+ 17 1063
= 1072 1073
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
imp 1071 1081
imp 1082 89
imp 1083 89
imp 1058 1084
imp 1085 89
imp 464 1086
imp 449 1087
imp 433 1088
imp 415 1089
imp 786 1090
all 1091
all 1092
all 1093
all 1094
all 1095
imp 1096 880
imp 1097 89
imp 1098 89
imp 393 1099
imp 1100 89
imp 1101 89
imp 377 1102
imp 1103 89
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1116 902
imp 1117 89
imp 1118 89
imp 1045 1119
imp 1120 89
imp 1121 89
all 1122
imp 1123 89
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
all 1128
imp 1129 89
imp 1130 935
imp 1131 89
imp 1132 89
imp 341 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 976 1141
all 1142
imp 1143 89
imp 972 1144
imp 1145 89
imp 1146 89
imp 393 1147
imp 1148 89
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
s 399
+ 1156 1
= 1157 424
imp 1158 89
all 1159
imp 1160 89
imp 1161 609
+ 424 1
= 1163 399
imp 1164 89
all 1165
imp 1166 89
+ 845 117
= 1168 602
= 174 988
imp 1170 89
all 1171
imp 1172 89
imp 1173 654
all 1174
all 1175
s 465
* 1177 5
s 1178
= 394 1179
imp 1180 89
all 1181
imp 1182 89
* 1 1179
+ 1184 245
= 17 1185
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
imp 1183 1190
imp 1191 89
imp 1192 89
imp 1176 1193
imp 1194 89
imp 1195 89
imp 629 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
= 174 483
imp 1205 89
all 1206
imp 1207 89
imp 1208 654
all 1209
all 1210
* 977 5
s 1212
= 244 1213
imp 1214 89
all 1215
imp 1216 89
* 1 1213
+ 1218 132
= 17 1219
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 1217 1224
imp 1225 89
imp 1226 89
imp 1211 1227
imp 1228 89
imp 1229 89
imp 629 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
all 1236
imp 1237 89
imp 1238 758
imp 1239 89
imp 1240 89
imp 1204 1241
imp 1242 89
imp 1243 89
imp 1169 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
all 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
imp 1167 1258
imp 1259 89
imp 1162 1260
imp 1261 89
= 394 988
imp 1263 89
all 1264
imp 1265 89
v n18
s 1267
= 174 1268
imp 1269 89
all 1270
imp 1271 89
= 7 1268
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
imp 1272 1277
imp 1278 89
+ 803 998
* 997 1
+ 117 1281
= 1280 1282
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
+ 819 998
+ 17 1281
= 1290 1291
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
imp 1289 1299
imp 1300 89
imp 1301 89
imp 1279 1302
imp 1303 89
imp 464 1304
imp 449 1305
imp 433 1306
imp 415 1307
imp 1266 1308
all 1309
all 1310
all 1311
all 1312
all 1313
* 603 117
s 1315
= 524 1316
imp 1317 89
all 1318
imp 1319 89
* 1 1316
+ 1321 417
= 132 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1320 1327
imp 1328 89
* 603 5
s 1330
= 394 1331
imp 1332 89
all 1333
imp 1334 89
* 1 1331
+ 1336 245
= 17 1337
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 1335 1342
imp 1343 89
imp 1344 89
imp 1329 1345
imp 1346 89
imp 1347 89
imp 1314 1348
imp 1349 89
imp 1350 89
imp 393 1351
imp 1352 89
imp 1353 89
imp 377 1354
imp 1355 89
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
imp 1368 902
imp 1369 89
imp 1370 89
imp 1262 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
= 17 8
imp 1383 89
imp 1382 1384
imp 1385 89
imp 1386 89
imp 1155 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 960 1395
all 1396
all 1397
all 1398
all 1399
= 416 380
imp 1401 89
all 1402
imp 1403 89
+ 385 117
= 17 1405
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
imp 1404 1410
imp 1411 89
= 7 0
imp 1413 89
all 1414
imp 1415 89
+ 846 1
= 1417 417
imp 1418 89
all 1419
imp 1420 89
imp 1421 609
= 611 845
imp 1423 89
all 1424
imp 1425 89
= 616 479
= 174 1267
imp 1428 89
all 1429
imp 1430 89
imp 1431 654
all 1432
all 1433
s 988
* 1435 5
s 1436
= 394 1437
imp 1438 89
all 1439
imp 1440 89
* 1 1437
+ 1442 245
= 17 1443
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
imp 1441 1448
imp 1449 89
imp 1450 89
imp 1434 1451
imp 1452 89
imp 1453 89
imp 629 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
imp 1462 761
imp 1463 89
imp 1464 89
imp 1427 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
imp 1476 89
all 1477
imp 1478 89
imp 1426 1479
imp 1480 89
imp 1422 1481
imp 1482 89
v n20
s 1484
= 174 1485
imp 1486 89
all 1487
imp 1488 89
= 7 1485
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
imp 1489 1494
imp 1495 89
* 788 5
+ 803 1497
* 788 1
+ 117 1499
= 1498 1500
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
all 1505
imp 1506 89
+ 819 1497
+ 17 1499
= 1508 1509
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
imp 1507 1517
imp 1518 89
imp 1519 89
imp 1496 1520
imp 1521 89
imp 464 1522
imp 449 1523
imp 433 1524
imp 415 1525
imp 786 1526
all 1527
all 1528
all 1529
all 1530
all 1531
imp 1532 880
imp 1533 89
imp 1534 89
imp 393 1535
imp 1536 89
imp 1537 89
imp 377 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
imp 1552 902
imp 1553 89
imp 1554 89
imp 1483 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
imp 1566 935
imp 1567 89
imp 1568 89
imp 341 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
imp 1416 1577
all 1578
imp 1579 89
imp 1412 1580
imp 1581 89
imp 1582 89
imp 393 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
imp 1591 196
all 1592
all 1593
all 1594
imp 191 89
imp 1596 209
all 1597
all 1598
= 174 0
imp 1600 89
all 1601
imp 1602 89
imp 1603 654
all 1604
all 1605
imp 629 89
imp 1606 1607
imp 1608 89
imp 1609 89
imp 629 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
= 378 6
imp 1619 89
all 1620
imp 1621 89
all 1622
= 378 17
imp 1624 89
all 1625
imp 1626 89
= 378 5
imp 1628 89
all 1629
imp 1630 89
= 378 69
imp 1632 89
all 1633
imp 1634 89
imp 1631 1635
imp 1627 1636
all 1637
all 1638
* 117 1
= 1640 17
imp 1641 89
all 1642
imp 1643 89
= 1640 69
imp 1645 89
all 1646
imp 1647 89
imp 1644 1648
all 1649
all 1650
all 1651
imp 178 113
all 1653
all 1654
= 25 69
imp 1656 89
all 1657
imp 1658 89
imp 1631 1659
all 1660
all 1661
= 8 117
imp 1663 89
all 1664
imp 1665 89
= 59 17
imp 1667 89
all 1668
imp 1669 89
imp 1666 1670
imp 1631 1671
all 1672
imp 126 89
imp 1673 1674
imp 1675 89
imp 1676 89
imp 1631 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
all 1682
all 1683
= 284 17
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
imp 283 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
all 1694
all 1695
imp 321 312
all 1697
all 1698
all 1699
all 1700
imp 312 89
all 1702
imp 1703 89
all 1704
all 1705
all 1706
imp 1631 202
all 1708
* 5 5
* 5 1710
s 1711
= 58 1712
imp 1713 89
all 1714
imp 1715 89
imp 1631 1716
all 1717
* 117 17
* 1719 59
* 153 70
= 1720 1721
all 1722
all 1723
all 1724
all 1725
= 378 132
imp 1727 89
all 1728
imp 1729 89
= 8 132
imp 1731 89
all 1732
imp 1733 89
= 59 245
imp 1735 89
all 1736
imp 1737 89
imp 1734 1738
imp 1631 1739
all 1740
= 25 117
imp 1742 89
all 1743
imp 1744 89
* 173 245
s 1746
* 1747 5
* 266 245
s 1749
* 1750 1
s 1751
= 1748 1752
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
imp 239 1759
imp 1745 1760
imp 1741 1761
imp 1730 1762
all 1763
all 1764
all 1765
all 1766
s 70
* 5 1768
+ 1769 1
* 17 1770
s 1771
s 69
* 1773 1768
= 1772 1774
all 1775
all 1776
all 1777
= 59 117
imp 1779 89
all 1780
imp 1781 89
imp 209 1782
imp 1631 1783
all 1784
= 7 117
imp 1786 89
all 1787
imp 1788 89
* 6 132
s 1790
* 1791 1
* 328 17
s 1793
= 1792 1794
imp 1795 89
all 1796
imp 1797 89
imp 1789 1798
all 1799
imp 1800 89
all 1801
imp 1802 89
imp 1785 1803
imp 1627 1804
all 1805
all 1806
s 271
+ 1719 5
* 1808 1809
+ 17 1810
* 1 1809
+ 1812 17
* 1813 266
+ 1814 5
= 1811 1815
all 1816
all 1817
all 1818
all 1819
* 328 1
= 1821 5
imp 1822 89
all 1823
imp 1824 89
+ 245 5
= 1826 334
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
imp 332 1831
imp 1832 89
imp 1825 1833
imp 341 1834
all 1835
all 1836
all 1837
all 1838
all 1839
= 378 117
imp 1841 89
all 1842
imp 1843 89
= 59 132
imp 1845 89
all 1846
imp 1847 89
imp 1666 1848
imp 1631 1849
all 1850
= 5 334
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
imp 332 1856
imp 1857 89
= 174 245
imp 1859 89
all 1860
imp 1861 89
* 173 417
s 1863
= 7 1864
imp 1865 89
all 1866
imp 1867 89
* 1 1864
+ 1869 5
= 424 1870
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
imp 1868 1875
imp 1876 89
= 117 1870
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
imp 1868 1882
imp 1883 89
imp 1877 1884
imp 1862 1885
all 1886
all 1887
imp 1888 89
imp 1858 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1666 1894
imp 1851 1895
imp 1844 1896
all 1897
all 1898
all 1899
all 1900
imp 312 1734
all 1902
all 1903
all 1904
all 1905
= 133 5
imp 1907 89
all 1908
imp 1909 89
* 173 132
s 1911
= 7 1912
imp 1913 89
all 1914
imp 1915 89
* 1 1912
+ 1917 5
= 117 1918
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
imp 1916 1923
imp 1924 89
imp 1877 1925
imp 1862 1926
all 1927
all 1928
imp 1929 89
all 1930
imp 1931 89
imp 1910 1932
imp 1673 1933
imp 1631 1934
all 1935
all 1936
all 1937
all 1938
s 251
= 416 1940
imp 1941 89
all 1942
imp 1943 89
* 1 1940
+ 1945 117
= 17 1946
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
imp 1944 1951
imp 1952 89
= 174 417
imp 1954 89
all 1955
imp 1956 89
* 173 424
s 1958
= 7 1959
imp 1960 89
all 1961
imp 1962 89
* 1 1959
+ 1964 5
= 399 1965
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
imp 1963 1970
imp 1971 89
imp 1972 312
imp 1957 1973
all 1974
all 1975
imp 1976 89
imp 1953 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
all 1983
imp 1984 89
all 1985
all 1986
all 1987
all 1988
* 173 399
s 1990
= 7 1991
imp 1992 89
all 1993
imp 1994 89
* 1 1991
+ 1996 5
= 406 1997
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
imp 1995 2002
imp 2003 89
imp 2004 1877
imp 1862 2005
all 2006
all 2007
= 174 117
imp 2009 89
all 2010
imp 2011 89
= 245 1918
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
imp 1916 2017
imp 2018 89
imp 2019 1877
imp 2012 2020
imp 2008 2021
all 2022
all 2023
all 2024
all 2025
all 2026
all 2027
all 2028
imp 1957 654
all 2030
all 2031
imp 1953 89
imp 2032 2033
imp 2034 89
imp 2035 89
imp 629 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
= 174 523
imp 2045 89
all 2046
imp 2047 89
imp 2048 654
all 2049
all 2050
* 243 117
s 2052
+ 2053 1
= 2054 584
imp 2055 89
all 2056
imp 2057 89
+ 589 2052
= 17 2059
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
imp 2058 2064
imp 2065 89
imp 2066 89
imp 2051 2067
imp 2068 89
imp 2069 89
imp 629 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2044 2078
all 2079
all 2080
imp 2044 89
all 2082
imp 2083 89
all 2084
imp 1412 89
imp 1606 2086
imp 2087 89
imp 2088 89
imp 629 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
= 1 51
imp 2097 2098
all 2099
imp 597 89
imp 2051 2101
imp 2102 89
imp 2103 89
imp 629 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
= 174 424
imp 2113 89
all 2114
imp 2115 89
imp 2116 654
all 2117
all 2118
* 246 5
s 2120
= 416 2121
imp 2122 89
all 2123
imp 2124 89
* 1 2121
+ 2126 117
= 17 2127
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 2125 2132
imp 2133 89
imp 2134 89
imp 2119 2135
imp 2136 89
imp 2137 89
imp 629 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
* 173 1
= 5 2147
imp 2148 89
imp 2146 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
imp 2112 2154
all 2155
all 2156
imp 2044 1631
all 2158
all 2159
= 244 2121
imp 2161 89
all 2162
imp 2163 89
+ 2126 132
= 17 2165
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
imp 2164 2170
imp 2171 89
imp 2172 89
imp 2119 2173
imp 2174 89
imp 2175 89
imp 629 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2146 109
imp 2184 2185
all 2186
all 2187
all 2188
s 424
+ 2190 1
= 2191 417
imp 2192 89
all 2193
imp 2194 89
= 132 0
imp 2195 2196
= 611 424
imp 2198 89
all 2199
imp 2200 89
= 616 845
= 394 1213
imp 2203 89
all 2204
imp 2205 89
+ 1218 245
= 17 2207
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
imp 2206 2212
imp 2213 89
imp 2214 89
imp 1211 2215
imp 2216 89
imp 2217 89
imp 629 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
* 59 399
= 2227 17
imp 2228 89
imp 752 2229
imp 2230 89
imp 2231 89
imp 718 2232
imp 2233 89
imp 2234 89
imp 2226 2235
imp 2236 89
imp 2237 89
imp 2202 2238
imp 2239 89
imp 2240 89
all 2241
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
imp 2201 2252
imp 2253 89
imp 2197 2254
imp 2255 89
+ 245 117
= 2257 417
= 174 602
imp 2259 89
all 2260
imp 2261 89
imp 2262 654
all 2263
all 2264
s 406
* 2266 5
s 2267
= 394 2268
imp 2269 89
all 2270
imp 2271 89
* 1 2268
+ 2273 245
= 17 2274
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
imp 2272 2279
imp 2280 89
imp 2281 89
imp 2265 2282
imp 2283 89
imp 2284 89
imp 629 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
= 174 845
imp 2294 89
all 2295
imp 2296 89
imp 2297 654
all 2298
all 2299
* 1156 5
s 2301
= 244 2302
imp 2303 89
all 2304
imp 2305 89
* 1 2302
+ 2307 132
= 17 2308
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
imp 2306 2313
imp 2314 89
imp 2315 89
imp 2300 2316
imp 2317 89
imp 2318 89
imp 629 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
* 59 132
= 2328 17
imp 752 2329
imp 2327 2330
imp 2293 2331
imp 2258 2332
imp 2256 2333
all 2334
all 2335
all 2336
all 2337
all 2338
all 2339
all 2340
= 416 17
imp 2342 89
all 2343
imp 2344 89
imp 2345 196
imp 2329 89
imp 752 2347
imp 2348 89
imp 2349 89
imp 2327 2350
imp 2351 89
imp 2352 89
imp 2293 2353
imp 2354 89
imp 2355 89
imp 2258 2356
imp 2357 89
imp 2358 89
all 2359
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
imp 1745 2370
imp 2371 89
imp 2346 2372
imp 2373 89
imp 2374 196
imp 2345 2375
all 2376
all 2377
all 2378
= 244 117
imp 2380 89
all 2381
imp 2382 89
= 5 0
imp 2383 2384
= 118 132
imp 2386 89
all 2387
imp 2388 89
+ 417 117
= 2390 424
= 174 690
imp 2392 89
all 2393
imp 2394 89
imp 2395 654
all 2396
all 2397
imp 2398 877
imp 2399 89
imp 2400 89
imp 629 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
= 244 2268
imp 2410 89
all 2411
imp 2412 89
+ 2273 132
= 17 2414
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
imp 2413 2419
imp 2420 89
imp 2421 89
imp 2265 2422
imp 2423 89
imp 2424 89
imp 629 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
* 59 245
= 2434 17
imp 2435 89
imp 752 2436
imp 2437 89
imp 2438 89
imp 2433 2439
imp 2440 89
imp 2441 89
imp 2409 2442
imp 2443 89
imp 2444 89
imp 2391 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 2389 2459
imp 2460 89
imp 2385 2461
imp 2462 89
imp 2383 196
imp 2433 2350
imp 2465 89
imp 2466 89
imp 2409 2467
imp 2468 89
imp 2469 89
imp 2391 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
imp 2389 2484
imp 2485 89
imp 2464 2486
imp 2487 89
imp 2488 109
imp 2463 2489
all 2490
all 2491
all 2492
all 2493
imp 2329 2256
imp 752 2495
imp 2327 2496
imp 2293 2497
imp 2258 2498
all 2499
all 2500
all 2501
all 2502
all 2503
all 2504
all 2505
= 51 0
imp 1416 2507
+ 0 117
= 2509 132
= 174 406
imp 2511 89
all 2512
imp 2513 89
imp 2514 654
all 2515
all 2516
* 2190 5
s 2518
= 394 2519
imp 2520 89
all 2521
imp 2522 89
* 1 2519
+ 2524 245
= 17 2525
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
imp 2523 2530
imp 2531 89
imp 2532 89
imp 2517 2533
imp 2534 89
imp 2535 89
imp 629 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
= 244 380
imp 2545 89
all 2546
imp 2547 89
+ 385 132
= 17 2549
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
imp 2548 2554
imp 2555 89
imp 2556 89
imp 1606 2557
imp 2558 89
imp 2559 89
imp 629 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
* 59 51
= 2569 17
imp 2570 89
imp 752 2571
imp 2572 89
imp 2573 89
imp 2568 2574
imp 2575 89
imp 2576 89
imp 2544 2577
imp 2578 89
imp 2579 89
imp 2510 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 102 2594
imp 2595 89
imp 2508 2596
imp 2597 89
all 2598
imp 398 609
= 2 245
imp 2601 89
all 2602
imp 2603 89
= 2509 399
= 174 479
imp 2606 89
all 2607
imp 2608 89
imp 2609 654
all 2610
all 2611
imp 2612 1345
imp 2613 89
imp 2614 89
imp 629 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2568 758
imp 2624 89
imp 2625 89
imp 2623 2626
imp 2627 89
imp 2628 89
imp 2605 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 2604 2643
imp 2644 89
imp 2600 2645
imp 2646 89
s 483
= 174 2648
imp 2649 89
all 2650
imp 2651 89
= 7 2648
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
imp 2652 2657
imp 2658 89
+ 803 1436
* 1435 1
+ 117 2661
= 2660 2662
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
+ 819 1436
+ 17 2661
= 2670 2671
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
imp 2669 2679
imp 2680 89
imp 2681 89
imp 2659 2682
imp 2683 89
imp 464 2684
imp 449 2685
imp 433 2686
imp 415 2687
imp 398 2688
all 2689
all 2690
all 2691
all 2692
all 2693
imp 2694 552
imp 2695 89
imp 2696 89
imp 393 2697
imp 2698 89
imp 2699 89
imp 377 2700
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
imp 2711 89
all 2712
imp 2713 89
imp 2714 902
imp 2715 89
imp 2716 89
imp 2647 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 2098
all 2729
all 2730
all 2731
* 361 5
s 2733
= 416 2734
imp 2735 89
all 2736
imp 2737 89
* 1 2734
+ 2739 117
= 17 2740
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
imp 2738 2745
imp 2746 89
= 7 51
imp 2748 89
all 2749
imp 2750 89
imp 2751 1577
all 2752
imp 2753 89
imp 2747 2754
imp 2755 89
imp 2756 89
imp 393 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2765 2098
all 2766
all 2767
all 2768
+ 17 153
+ 17 1640
= 2770 2771
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
all 2778
all 2779
= 117 70
imp 2781 89
imp 900 2782
imp 2783 89
imp 2784 89
imp 782 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 935
imp 2797 89
imp 2798 89
imp 341 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 601 2807
all 2808
imp 2809 89
imp 597 2810
imp 2811 89
imp 2812 89
imp 393 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 1116 2782
imp 2822 89
imp 2823 89
imp 1045 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 2835 935
imp 2836 89
imp 2837 89
imp 341 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 976 2846
all 2847
imp 2848 89
imp 972 2849
imp 2850 89
imp 2851 89
imp 393 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 1368 2782
imp 2861 89
imp 2862 89
imp 1262 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
imp 2874 1384
imp 2875 89
imp 2876 89
imp 2860 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2821 2885
all 2886
all 2887
all 2888
all 2889
imp 1552 2782
imp 2891 89
imp 2892 89
imp 1483 2893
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
imp 2904 935
imp 2905 89
imp 2906 89
imp 341 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 1416 2915
all 2916
imp 2917 89
imp 1412 2918
imp 2919 89
imp 2920 89
imp 393 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 2929 196
all 2930
all 2931
all 2932
imp 2714 2782
imp 2934 89
imp 2935 89
imp 2647 2936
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
imp 2947 196
all 2948
all 2949
all 2950
imp 2751 2915
all 2952
imp 2953 89
imp 2747 2954
imp 2955 89
imp 2956 89
imp 393 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
imp 2965 196
all 2966
all 2967
all 2968
+ 2266 1
= 2970 417
imp 2971 89
all 2972
imp 2973 89
imp 2974 609
= 611 406
imp 2976 89
all 2977
imp 2978 89
= 616 690
= 174 658
imp 2981 89
all 2982
imp 2983 89
imp 2984 654
all 2985
all 2986
* 2648 5
s 2988
= 394 2989
imp 2990 89
all 2991
imp 2992 89
* 1 2989
+ 2994 245
= 17 2995
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
imp 2993 3000
imp 3001 89
imp 3002 89
imp 2987 3003
imp 3004 89
imp 3005 89
imp 629 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 3011 89
all 3012
imp 3013 89
imp 3014 761
imp 3015 89
imp 3016 89
imp 2980 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
imp 2979 3031
imp 3032 89
imp 2975 3033
imp 3034 89
= 174 997
imp 3036 89
all 3037
imp 3038 89
= 7 997
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
imp 3039 3044
imp 3045 89
* 1485 5
+ 803 3047
* 1485 1
+ 117 3049
= 3048 3050
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
+ 819 3047
+ 17 3049
= 3058 3059
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
imp 3057 3067
imp 3068 89
imp 3069 89
imp 3046 3070
imp 3071 89
imp 464 3072
imp 449 3073
imp 433 3074
imp 415 3075
imp 786 3076
all 3077
all 3078
all 3079
all 3080
all 3081
imp 3082 880
imp 3083 89
imp 3084 89
imp 393 3085
imp 3086 89
imp 3087 89
imp 377 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 3102 902
imp 3103 89
imp 3104 89
imp 3035 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
imp 3116 935
imp 3117 89
imp 3118 89
imp 341 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 1416 3127
all 3128
imp 3129 89
imp 393 3130
imp 3131 89
imp 3132 89
imp 393 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
all 3141
all 3142
= 0 0
imp 191 3144
+ 132 117
= 3146 245
= 394 2302
imp 3148 89
all 3149
imp 3150 89
+ 2307 245
= 17 3152
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
imp 3151 3157
imp 3158 89
imp 3159 89
imp 2300 3160
imp 3161 89
imp 3162 89
imp 629 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
= 244 2519
imp 3172 89
all 3173
imp 3174 89
+ 2524 132
= 17 3176
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
imp 3175 3181
imp 3182 89
imp 3183 89
imp 2517 3184
imp 3185 89
imp 3186 89
imp 629 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
* 59 0
= 3196 17
imp 3197 89
imp 752 3198
imp 3199 89
imp 3200 89
imp 3195 3201
imp 3202 89
imp 3203 89
imp 3171 3204
imp 3205 89
imp 3206 89
imp 3147 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 209 3221
imp 3222 89
imp 3145 3223
imp 3224 89
imp 191 3225
all 3226
all 3227
+ 266 17
= 3229 132
= 394 132
imp 3231 89
all 3232
imp 3233 89
imp 3234 2384
= 133 245
imp 3236 89
all 3237
imp 3238 89
+ 424 117
= 3240 399
= 244 863
imp 3242 89
all 3243
imp 3244 89
+ 868 132
= 17 3246
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
imp 3245 3251
imp 3252 89
imp 3253 89
imp 2398 3254
imp 3255 89
imp 3256 89
imp 629 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 3265 2439
imp 3266 89
imp 3267 89
imp 2623 3268
imp 3269 89
imp 3270 89
imp 3241 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
imp 3239 3285
imp 3286 89
imp 3235 3287
imp 3288 89
= 394 243
imp 3290 89
all 3291
imp 3292 89
imp 3293 196
= 244 245
imp 3295 89
all 3296
imp 3297 89
+ 2190 117
= 3299 399
= 174 691
imp 3301 89
all 3302
imp 3303 89
imp 3304 654
all 3305
all 3306
s 846
* 3308 5
s 3309
= 244 3310
imp 3311 89
all 3312
imp 3313 89
* 1 3310
+ 3315 132
= 17 3316
imp 3317 89
all 3318
imp 3319 89
imp 3320 89
imp 3314 3321
imp 3322 89
imp 3323 89
imp 3307 3324
imp 3325 89
imp 3326 89
imp 629 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
imp 3335 2350
imp 3336 89
imp 3337 89
imp 2623 3338
imp 3339 89
imp 3340 89
imp 3300 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
imp 3298 3355
imp 3356 89
imp 3294 3357
imp 3358 89
+ 434 1
= 3360 243
imp 3361 89
all 3362
imp 3363 89
imp 3364 221
= 3299 1156
= 174 977
imp 3367 89
all 3368
imp 3369 89
imp 3370 654
all 3371
all 3372
s 603
* 3374 5
s 3375
= 394 3376
imp 3377 89
all 3378
imp 3379 89
* 1 3376
+ 3381 245
= 17 3382
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
imp 3380 3387
imp 3388 89
imp 3389 89
imp 3373 3390
imp 3391 89
imp 3392 89
imp 629 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
+ 245 132
* 59 3402
= 3403 17
imp 3404 89
imp 752 3405
imp 3406 89
imp 3407 89
imp 3335 3408
imp 3409 89
imp 3410 89
imp 3401 3411
imp 3412 89
imp 3413 89
imp 3366 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 250 3428
imp 3429 89
imp 3365 3430
imp 3431 89
imp 3359 3432
imp 3289 3433
imp 3230 3434
all 3435
all 3436
all 3437
all 3438
all 3439
imp 185 2507
= 3146 132
imp 3195 2574
imp 3443 89
imp 3444 89
imp 2544 3445
imp 3446 89
imp 3447 89
imp 3442 3448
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
imp 97 3462
imp 3463 89
imp 3441 3464
imp 3465 89
all 3466
= 244 266
imp 3468 89
all 3469
imp 3470 89
imp 3471 196
= 416 132
imp 3473 89
all 3474
imp 3475 89
+ 523 117
= 3477 424
= 174 603
imp 3479 89
all 3480
imp 3481 89
imp 3482 654
all 3483
all 3484
s 2266
* 3486 5
s 3487
= 244 3488
imp 3489 89
all 3490
imp 3491 89
* 1 3488
+ 3493 132
= 17 3494
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
imp 3492 3499
imp 3500 89
imp 3501 89
imp 3485 3502
imp 3503 89
imp 3504 89
imp 629 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3513 2350
imp 3514 89
imp 3515 89
imp 2409 3516
imp 3517 89
imp 3518 89
imp 3478 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 3476 3533
imp 3534 89
imp 3472 3535
imp 3536 89
+ 582 1
= 3538 266
imp 3539 89
all 3540
imp 3541 89
imp 3542 221
= 416 243
imp 3544 89
all 3545
imp 3546 89
= 3477 2190
= 394 3310
imp 3549 89
all 3550
imp 3551 89
+ 3315 245
= 17 3553
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
imp 3552 3558
imp 3559 89
imp 3560 89
imp 3307 3561
imp 3562 89
imp 3563 89
imp 629 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3513 3408
imp 3573 89
imp 3574 89
imp 3572 3575
imp 3576 89
imp 3577 89
imp 3548 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 3547 3592
imp 3593 89
imp 3543 3594
imp 3595 89
imp 3537 3596
imp 2463 3597
all 3598
all 3599
all 3600
all 3601
imp 2374 89
all 3603
imp 3604 89
all 3605
all 3606
= 7 690
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
imp 2395 3612
imp 3613 89
* 690 245
* 478 602
* 3616 132
+ 3615 3617
* 479 5
+ 3618 3619
* 479 1
+ 117 3621
= 3620 3622
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
* 602 245
* 690 132
+ 3630 3631
+ 3632 3619
+ 17 3621
= 3633 3634
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
imp 3629 3642
imp 3643 89
imp 3644 89
imp 3614 3645
imp 3646 89
imp 464 3647
imp 449 3648
imp 433 3649
imp 415 3650
imp 398 3651
all 3652
all 3653
all 3654
all 3655
all 3656
imp 393 89
imp 377 3658
imp 3659 89
imp 3660 89
imp 3657 3661
imp 3662 89
imp 3663 89
imp 393 3664
imp 3665 89
imp 3666 89
imp 377 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
all 3681
all 3682
all 3683
+ 69 1
= 3685 117
imp 3686 89
imp 1789 3687
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
imp 1631 3695
all 3696
all 3697
= 1 117
imp 609 3699
+ 1640 5
= 3701 132
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
imp 1789 3706
imp 3707 89
imp 1844 3708
imp 3709 89
imp 3700 3710
imp 3711 89
imp 3689 3712
all 3713
all 3714
all 3715
all 3716
= 1 17
imp 2384 3718
+ 70 5
= 3720 117
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
imp 239 3725
imp 3726 89
imp 1627 3727
imp 3728 89
imp 3719 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
all 3734
all 3735
* 132 5
+ 117 3737
* 132 1
+ 17 3739
= 3738 3740
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
+ 17 3737
+ 117 3739
= 3748 3749
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
imp 3747 3756
all 3757
all 3758
all 3759
imp 609 2384
= 7 132
imp 3762 89
all 3763
imp 3764 89
+ 1719 1
= 3766 132
imp 3767 89
imp 3765 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 1844 3773
imp 3774 89
imp 3761 3775
imp 3776 89
imp 3689 3777
all 3778
all 3779
all 3780
all 3781
imp 2384 196
imp 1627 3692
imp 3784 89
imp 3783 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
all 3790
all 3791
= 416 245
imp 3793 89
all 3794
imp 3795 89
* 132 117
+ 3797 17
= 3798 245
imp 3799 89
imp 3796 3800
imp 3801 89
= 7 245
imp 3803 89
all 3804
imp 3805 89
+ 3737 1
= 3807 245
imp 3808 89
imp 3806 3809
imp 3810 89
= 117 5
= 17 1
imp 3813 89
imp 3812 3814
imp 3815 89
imp 3811 3816
imp 3802 3817
all 3818
all 3819
all 3820
all 3821
all 3822
all 3823
imp 3712 3689
imp 3777 3825
imp 1844 3826
all 3827
all 3828
all 3829
all 3830
imp 3712 3686
imp 3777 3832
all 3833
all 3834
all 3835
all 3836
+ 132 1640
= 2770 3838
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3731 3845
all 3846
all 3847
all 3848
= 378 245
imp 3850 89
all 3851
imp 3852 89
imp 976 89
imp 2116 3854
imp 3855 89
* 424 245
* 478 417
* 3858 132
+ 3857 3859
* 399 5
+ 3860 3861
* 399 1
+ 117 3863
= 3862 3864
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
* 417 245
* 424 132
+ 3872 3873
+ 3874 3861
+ 17 3863
= 3875 3876
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
imp 3871 3884
imp 3885 89
imp 3886 89
imp 3856 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3853 3895
all 3896
all 3897
all 3898
all 3899
all 3900
= 394 465
imp 3902 89
all 3903
imp 3904 89
= 7 658
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
imp 2984 3910
imp 3911 89
* 658 245
* 478 988
* 3914 132
+ 3913 3915
* 1267 5
+ 3916 3917
* 1267 1
+ 117 3919
= 3918 3920
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
* 988 245
* 658 132
+ 3928 3929
+ 3930 3917
+ 17 3919
= 3931 3932
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
imp 3927 3940
imp 3941 89
imp 3942 89
imp 3912 3943
imp 3944 89
imp 464 3945
imp 449 3946
imp 433 3947
imp 415 3948
imp 3905 3949
all 3950
all 3951
all 3952
all 3953
all 3954
* 2266 117
s 3956
= 1157 3957
imp 3958 89
all 3959
imp 3960 89
* 1 3957
+ 3962 399
= 132 3963
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
imp 3961 3968
imp 3969 89
= 2191 2268
imp 3971 89
all 3972
imp 3973 89
+ 2273 424
= 17 3975
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
imp 3974 3980
imp 3981 89
imp 3982 89
imp 3970 3983
imp 3984 89
imp 3985 89
imp 3955 3986
imp 3987 89
imp 3988 89
imp 393 3989
imp 3990 89
imp 3991 89
imp 377 3992
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
= 7 399
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
imp 722 4011
imp 4012 89
* 399 245
* 478 424
* 4015 132
+ 4014 4016
* 406 5
+ 4017 4018
* 406 1
+ 117 4020
= 4019 4021
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
* 399 132
+ 3857 4029
+ 4030 4018
+ 17 4020
= 4031 4032
imp 4033 89
all 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
imp 4028 4040
imp 4041 89
= 394 1177
imp 4043 89
all 4044
imp 4045 89
imp 4046 3949
all 4047
all 4048
all 4049
all 4050
all 4051
* 3486 117
s 4053
= 524 4054
imp 4055 89
all 4056
imp 4057 89
* 1 4054
+ 4059 417
= 132 4060
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
imp 4058 4065
imp 4066 89
= 394 3488
imp 4068 89
all 4069
imp 4070 89
+ 3493 245
= 17 4072
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
imp 4071 4077
imp 4078 89
imp 4079 89
imp 4067 4080
imp 4081 89
imp 4082 89
imp 4052 4083
imp 4084 89
imp 4085 89
imp 393 4086
imp 4087 89
imp 4088 89
imp 377 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
imp 4042 4103
imp 4013 4104
imp 4006 4105
all 4106
all 4107
all 4108
all 4109
all 4110
all 4111
all 4112
all 4113
= 394 690
imp 4115 89
all 4116
imp 4117 89
= 7 483
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
imp 1208 4123
imp 4124 89
* 483 245
* 478 465
* 4127 132
+ 4126 4128
* 988 5
+ 4129 4130
* 988 1
+ 117 4132
= 4131 4133
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
* 483 132
+ 477 4141
+ 4142 4130
+ 17 4132
= 4143 4144
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
imp 4140 4152
imp 4153 89
imp 4154 89
imp 4125 4155
imp 4156 89
imp 464 4157
imp 449 4158
imp 433 4159
imp 415 4160
imp 4118 4161
all 4162
all 4163
all 4164
all 4165
all 4166
* 2190 117
s 4168
= 524 4169
imp 4170 89
all 4171
imp 4172 89
* 1 4169
+ 4174 417
= 132 4175
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
imp 4173 4180
imp 4181 89
imp 4182 2533
imp 4183 89
imp 4184 89
imp 4167 4185
imp 4186 89
imp 4187 89
imp 393 4188
imp 4189 89
imp 4190 89
imp 377 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
all 4211
imp 1844 4212
all 4213
all 4214
all 4215
= 7 417
imp 4217 89
all 4218
imp 4219 89
+ 691 1
= 4221 417
imp 4222 89
all 4223
imp 4224 89
imp 4225 609
= 611 690
imp 4227 89
all 4228
imp 4229 89
= 616 483
= 174 1484
imp 4232 89
all 4233
imp 4234 89
imp 4235 654
all 4236
all 4237
* 1268 5
s 4239
= 394 4240
imp 4241 89
all 4242
imp 4243 89
* 1 4240
+ 4245 245
= 17 4246
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
imp 4244 4251
imp 4252 89
imp 4253 89
imp 4238 4254
imp 4255 89
imp 4256 89
imp 629 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
all 4263
imp 4264 89
imp 4265 761
imp 4266 89
imp 4267 89
imp 4231 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 4230 4282
imp 4283 89
imp 4226 4284
imp 4285 89
= 174 805
imp 4287 89
all 4288
imp 4289 89
= 7 805
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
imp 4290 4295
imp 4296 89
* 1047 5
+ 803 4298
* 1047 1
+ 117 4300
= 4299 4301
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
+ 819 4298
+ 17 4300
= 4309 4310
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
imp 4308 4318
imp 4319 89
imp 4320 89
imp 4297 4321
imp 4322 89
imp 464 4323
imp 449 4324
imp 433 4325
imp 415 4326
imp 786 4327
all 4328
all 4329
all 4330
all 4331
all 4332
imp 4333 880
imp 4334 89
imp 4335 89
imp 393 4336
imp 4337 89
imp 4338 89
imp 377 4339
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
imp 4350 89
all 4351
imp 4352 89
imp 4353 902
imp 4354 89
imp 4355 89
imp 4286 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
imp 4367 935
imp 4368 89
imp 4369 89
imp 341 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
imp 4220 4378
all 4379
imp 4380 89
imp 2172 4381
imp 4382 89
imp 4383 89
imp 393 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 2195 609
imp 2226 761
imp 4394 89
imp 4395 89
imp 2202 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 2201 4410
imp 4411 89
imp 4393 4412
imp 4413 89
= 174 659
imp 4415 89
all 4416
imp 4417 89
= 7 659
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
imp 4418 4423
imp 4424 89
+ 803 4239
* 1268 1
+ 117 4427
= 4426 4428
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
+ 819 4239
+ 17 4427
= 4436 4437
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
imp 4435 4445
imp 4446 89
imp 4447 89
imp 4425 4448
imp 4449 89
imp 464 4450
imp 449 4451
imp 433 4452
imp 415 4453
imp 786 4454
all 4455
all 4456
all 4457
all 4458
all 4459
imp 4460 880
imp 4461 89
imp 4462 89
imp 393 4463
imp 4464 89
imp 4465 89
imp 377 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
imp 4480 902
imp 4481 89
imp 4482 89
imp 4414 4483
imp 4484 89
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
all 4492
imp 4493 89
s 3146
+ 4495 1
* 434 5
s 4497
= 4496 4498
imp 4499 89
all 4500
imp 4501 89
* 1 4498
+ 4503 3146
= 17 4504
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
imp 4502 4509
imp 4510 89
= 7 523
imp 4512 89
all 4513
imp 4514 89
imp 4515 4378
all 4516
imp 4517 89
imp 4511 4518
imp 4519 89
imp 4520 89
imp 393 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
imp 4494 4529
imp 4392 4530
all 4531
all 4532
all 4533
all 4534
all 4535
imp 3806 946
all 4537
imp 4538 89
imp 1953 4539
imp 4540 89
imp 4541 89
imp 393 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
all 4551
imp 4552 89
all 4553
all 4554
all 4555
imp 3102 2782
imp 4557 89
imp 4558 89
imp 3035 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 4570 935
imp 4571 89
imp 4572 89
imp 341 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 1416 4581
all 4582
imp 4583 89
imp 393 4584
imp 4585 89
imp 4586 89
imp 393 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
all 4595
all 4596
imp 4353 2782
imp 4598 89
imp 4599 89
imp 4286 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 935
imp 4612 89
imp 4613 89
imp 341 4614
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
imp 4220 4622
all 4623
imp 4624 89
imp 2172 4625
imp 4626 89
imp 4627 89
imp 393 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 4480 2782
imp 4637 89
imp 4638 89
imp 4414 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
imp 4515 4622
all 4651
imp 4652 89
imp 4511 4653
imp 4654 89
imp 4655 89
imp 393 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
all 4662
imp 4663 89
imp 4650 4664
imp 4636 4665
all 4666
all 4667
all 4668
all 4669
all 4670
imp 3806 2807
all 4672
imp 4673 89
imp 1953 4674
imp 4675 89
imp 4676 89
imp 393 4677
imp 4678 89
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
all 4688
all 4689
all 4690
* 245 5
+ 132 4692
* 245 1
+ 117 4694
= 4693 4695
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
+ 117 4692
+ 17 4694
= 4703 4704
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
= 4693 4704
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 4711 4718
imp 4702 4719
all 4720
all 4721
all 4722
all 4723
= 394 691
imp 4725 89
all 4726
imp 4727 89
imp 4728 4161
all 4729
all 4730
all 4731
all 4732
all 4733
s 2190
* 4735 117
s 4736
= 524 4737
imp 4738 89
all 4739
imp 4740 89
* 1 4737
+ 4742 417
= 132 4743
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
imp 4741 4748
imp 4749 89
* 4735 5
s 4751
= 394 4752
imp 4753 89
all 4754
imp 4755 89
* 1 4752
+ 4757 245
= 17 4758
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
imp 4756 4763
imp 4764 89
imp 4765 89
imp 4750 4766
imp 4767 89
imp 4768 89
imp 4734 4769
imp 4770 89
imp 4771 89
imp 393 4772
imp 4773 89
imp 4774 89
imp 377 4775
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
imp 4786 89
all 4787
imp 4788 89
= 524 3957
imp 4790 89
all 4791
imp 4792 89
+ 3962 417
= 132 4794
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
imp 4793 4799
imp 4800 89
imp 4801 2282
imp 4802 89
imp 4803 89
imp 3955 4804
imp 4805 89
imp 4806 89
imp 393 4807
imp 4808 89
imp 4809 89
imp 377 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
= 244 399
imp 4825 89
all 4826
imp 4827 89
= 416 399
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
imp 4828 4833
imp 4834 89
* 399 117
* 4015 17
+ 4836 4837
+ 4838 4018
+ 245 4020
= 4839 4840
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
* 424 117
* 399 17
+ 4848 4849
+ 4850 4018
+ 132 4020
= 4851 4852
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 4859 89
imp 4847 4860
imp 4861 89
imp 4862 89
imp 4835 4863
imp 4864 89
imp 4865 89
imp 4824 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4789 4874
all 4875
all 4876
all 4877
all 4878
all 4879
all 4880
= 70 5
imp 4882 89
all 4883
imp 4884 89
imp 197 113
imp 4885 4886
all 4887
all 4888
imp 221 89
all 4890
imp 4891 89
imp 4892 196
all 4893
= 1640 18
imp 4895 89
all 4896
imp 4897 89
= 1640 5
imp 4899 89
all 4900
imp 4901 89
imp 4898 4902
imp 1644 4903
all 4904
all 4905
all 4906
imp 4898 1644
imp 4902 4908
all 4909
all 4910
all 4911
+ 0 1640
= 2770 4913
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
imp 4920 4885
all 4921
all 4922
+ 17 132
+ 4924 4692
+ 17 117
+ 4926 4694
= 4925 4927
imp 4928 89
all 4929
imp 4930 89
imp 4931 89
all 4932
imp 4933 89
imp 4934 4702
all 4935
all 4936
all 4937
all 4938
imp 4702 4934
all 4940
all 4941
all 4942
all 4943
imp 4885 4920
all 4945
all 4946
+ 117 17
+ 4948 3739
= 3738 4949
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
imp 4956 4902
imp 4902 4956
imp 4958 89
imp 4957 4959
imp 4960 89
all 4961
all 4962
all 4963
+ 4926 1
= 4965 5
imp 4966 89
all 4967
imp 4968 89
imp 191 4969
imp 3747 4970
all 4971
all 4972
all 4973
+ 5 117
= 174 4975
imp 4976 89
all 4977
imp 4978 89
imp 4979 113
imp 3747 4980
all 4981
all 4982
all 4983
imp 1789 109
imp 2012 4985
imp 3747 4986
all 4987
all 4988
all 4989
= 244 406
imp 4991 89
all 4992
imp 4993 89
= 416 406
imp 4995 89
all 4996
imp 4997 89
imp 4998 89
imp 4994 4999
imp 5000 89
= 7 406
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
imp 2514 5006
imp 5007 89
* 406 424
* 478 399
* 5010 417
+ 5009 5011
* 845 5
+ 5012 5013
* 845 1
+ 245 5015
= 5014 5016
imp 5017 89
all 5018
imp 5019 89
imp 5020 89
all 5021
imp 5022 89
* 399 424
* 406 417
+ 5024 5025
+ 5026 5013
+ 132 5015
= 5027 5028
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
imp 5023 5036
imp 5037 89
+ 117 5015
= 5014 5039
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
+ 17 5015
= 5027 5047
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
imp 5054 89
imp 5046 5055
imp 5056 89
imp 5057 3816
imp 5038 5058
imp 5008 5059
imp 5001 5060
all 5061
all 5062
all 5063
all 5064
all 5065
all 5066
all 5067
all 5068
all 5069
imp 4824 3816
imp 4006 5071
all 5072
all 5073
all 5074
all 5075
all 5076
all 5077
all 5078
all 5079
imp 2134 4381
imp 5081 89
imp 5082 89
imp 393 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 5091 109
imp 4392 5092
all 5093
all 5094
all 5095
all 5096
all 5097
= 524 245
imp 5099 89
all 5100
imp 5101 89
imp 5102 609
+ 245 1
= 5104 417
imp 5105 89
all 5106
imp 5107 89
+ 399 117
= 5109 406
= 394 693
imp 5111 89
all 5112
imp 5113 89
+ 698 245
= 17 5115
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
imp 5114 5120
imp 5121 89
imp 5122 89
imp 689 5123
imp 5124 89
imp 5125 89
imp 629 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
= 244 1331
imp 5135 89
all 5136
imp 5137 89
+ 1336 132
= 17 5139
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
imp 5138 5144
imp 5145 89
imp 5146 89
imp 2612 5147
imp 5148 89
imp 5149 89
imp 629 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 5158 758
imp 5159 89
imp 5160 89
imp 5134 5161
imp 5162 89
imp 5163 89
imp 5110 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 5108 5178
imp 5179 89
imp 5103 5180
imp 5181 89
= 174 1435
imp 5183 89
all 5184
imp 5185 89
= 7 1435
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
imp 5186 5191
imp 5192 89
+ 803 660
* 659 1
+ 117 5195
= 5194 5196
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
+ 819 660
+ 17 5195
= 5204 5205
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
imp 5203 5213
imp 5214 89
imp 5215 89
imp 5193 5216
imp 5217 89
imp 464 5218
imp 449 5219
imp 433 5220
imp 415 5221
imp 3905 5222
all 5223
all 5224
all 5225
all 5226
all 5227
imp 5228 4804
imp 5229 89
imp 5230 89
imp 393 5231
imp 5232 89
imp 5233 89
imp 377 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 5248 902
imp 5249 89
imp 5250 89
imp 5182 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
imp 5262 196
imp 2345 5263
all 5264
all 5265
all 5266
all 5267
+ 138 4692
+ 4948 4694
= 5269 5270
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
imp 4702 5277
all 5278
all 5279
all 5280
all 5281
* 417 5
+ 245 5283
* 417 1
+ 132 5285
= 5284 5286
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
+ 117 5283
+ 17 5285
= 5294 5295
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
+ 2257 5283
+ 138 5285
= 5303 5304
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
imp 5302 5311
imp 5293 5312
all 5313
all 5314
all 5315
all 5316
all 5317
imp 3364 609
imp 3335 758
imp 5320 89
imp 5321 89
imp 3401 5322
imp 5323 89
imp 5324 89
imp 3366 5325
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
imp 5336 89
all 5337
imp 5338 89
imp 250 5339
imp 5340 89
imp 5319 5341
imp 5342 89
imp 3359 1383
imp 3289 5344
imp 5343 5345
all 5346
all 5347
all 5348
all 5349
all 5350
+ 151 4692
+ 1719 4694
= 5352 5353
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
all 5358
imp 5359 89
imp 4702 5360
all 5361
all 5362
all 5363
all 5364
* 17 132
+ 5366 4692
* 17 117
+ 5368 4694
= 5367 5369
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 4702 5376
all 5377
all 5378
all 5379
all 5380
* 245 117
+ 5382 5283
+ 151 5285
= 5383 5384
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
imp 5302 5391
imp 5293 5392
all 5393
all 5394
all 5395
all 5396
all 5397
imp 4042 89
imp 4013 5399
imp 5400 89
imp 4103 5401
imp 4006 5402
all 5403
all 5404
all 5405
all 5406
all 5407
all 5408
all 5409
all 5410
s 1156
+ 5412 1
= 5413 2190
imp 5414 89
all 5415
imp 5416 89
imp 5417 609
= 2191 1156
imp 5419 89
all 5420
imp 5421 89
+ 846 117
= 5423 603
imp 5186 654
all 5425
all 5426
s 1177
* 5428 5
s 5429
= 394 5430
imp 5431 89
all 5432
imp 5433 89
* 1 5430
+ 5435 245
= 17 5436
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
imp 5434 5441
imp 5442 89
imp 5443 89
imp 5427 5444
imp 5445 89
imp 5446 89
imp 629 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
imp 2652 654
all 5456
all 5457
s 977
* 5459 5
s 5460
= 244 5461
imp 5462 89
all 5463
imp 5464 89
* 1 5461
+ 5466 132
= 17 5467
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
imp 5465 5472
imp 5473 89
imp 5474 89
imp 5458 5475
imp 5476 89
imp 5477 89
imp 629 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
imp 5486 758
imp 5487 89
imp 5488 89
imp 5455 5489
imp 5490 89
imp 5491 89
imp 5424 5492
imp 5493 89
imp 5494 89
all 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 5422 5506
imp 5507 89
imp 5418 5508
imp 5509 89
= 394 1435
imp 5511 89
all 5512
imp 5513 89
imp 5514 1308
all 5515
all 5516
all 5517
all 5518
all 5519
* 3374 117
s 5521
= 524 5522
imp 5523 89
all 5524
imp 5525 89
* 1 5522
+ 5527 417
= 132 5528
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
imp 5526 5533
imp 5534 89
imp 5535 3390
imp 5536 89
imp 5537 89
imp 5520 5538
imp 5539 89
imp 5540 89
imp 393 5541
imp 5542 89
imp 5543 89
imp 377 5544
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
= 245 69
imp 5559 89
imp 5558 5560
imp 5561 89
imp 5562 89
imp 5510 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
all 5572
imp 5573 89
= 1157 2190
imp 5575 89
all 5576
imp 5577 89
imp 5578 609
= 2191 399
imp 5580 89
all 5581
imp 5582 89
= 5423 602
imp 1204 5489
imp 5585 89
imp 5586 89
imp 5584 5587
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 5583 5601
imp 5602 89
imp 5579 5603
imp 5604 89
= 132 69
imp 5606 89
imp 5558 5607
imp 5608 89
imp 5609 89
imp 5605 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
+ 132 2518
* 478 17
+ 117 5623
* 2190 1
+ 5624 5625
= 5622 5626
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
imp 2874 5633
imp 5621 5634
imp 5574 5635
all 5636
all 5637
all 5638
all 5639
all 5640
all 5641
s 523
* 5643 5
s 5644
= 394 5645
imp 5646 89
all 5647
imp 5648 89
* 1 5645
+ 5650 245
= 17 5651
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
imp 5649 5656
imp 5657 89
= 7 2190
imp 5659 89
all 5660
imp 5661 89
+ 5459 1
= 5663 417
imp 5664 89
all 5665
imp 5666 89
imp 5667 609
= 611 977
imp 5669 89
all 5670
imp 5671 89
= 616 1435
imp 792 654
all 5674
all 5675
s 997
* 5677 5
s 5678
= 394 5679
imp 5680 89
all 5681
imp 5682 89
* 1 5679
+ 5684 245
= 17 5685
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
imp 5683 5690
imp 5691 89
imp 5692 89
imp 5676 5693
imp 5694 89
imp 5695 89
imp 629 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
imp 5704 761
imp 5705 89
imp 5706 89
imp 5673 5707
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
imp 5672 5721
imp 5722 89
imp 5668 5723
imp 5724 89
imp 5725 1119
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
imp 5736 935
imp 5737 89
imp 5738 89
imp 341 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
imp 5662 5747
all 5748
imp 5749 89
imp 5658 5750
imp 5751 89
imp 5752 89
imp 393 5753
imp 5754 89
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
= 244 5645
imp 5762 89
all 5763
imp 5764 89
+ 5650 132
= 17 5766
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 5765 5771
imp 5772 89
imp 5662 1141
all 5774
imp 5775 89
imp 5773 5776
imp 5777 89
imp 5778 89
imp 393 5779
imp 5780 89
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
all 5785
imp 5786 89
imp 740 2849
imp 5788 89
imp 5789 89
imp 393 5790
imp 5791 89
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
all 5796
imp 5797 89
imp 5798 5633
imp 5787 5799
imp 5761 5800
all 5801
all 5802
all 5803
all 5804
all 5805
all 5806
imp 2134 4625
imp 5808 89
imp 5809 89
imp 393 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
imp 5818 109
imp 4636 5819
all 5820
all 5821
all 5822
all 5823
all 5824
imp 5248 2782
imp 5826 89
imp 5827 89
imp 5182 5828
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
imp 5839 196
imp 2345 5840
all 5841
all 5842
all 5843
all 5844
= 245 70
imp 5846 89
imp 5558 5847
imp 5848 89
imp 5849 89
imp 5510 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
all 5859
imp 5860 89
= 132 70
imp 5862 89
imp 5558 5863
imp 5864 89
imp 5865 89
imp 5605 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
* 51 17
+ 117 5878
+ 5879 5625
= 5622 5880
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
imp 1382 5887
imp 5877 5888
imp 5861 5889
all 5890
all 5891
all 5892
all 5893
all 5894
all 5895
imp 5725 2824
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
imp 5907 935
imp 5908 89
imp 5909 89
imp 341 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
all 5916
imp 5917 89
imp 5662 5918
all 5919
imp 5920 89
imp 5658 5921
imp 5922 89
imp 5923 89
imp 393 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
all 5930
imp 5931 89
imp 5662 2846
all 5933
imp 5934 89
imp 5773 5935
imp 5936 89
imp 5937 89
imp 393 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
imp 740 1144
imp 5947 89
imp 5948 89
imp 393 5949
imp 5950 89
imp 5951 89
all 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
imp 5957 5887
imp 5946 5958
imp 5932 5959
all 5960
all 5961
all 5962
all 5963
all 5964
all 5965
= 524 4752
imp 5967 89
all 5968
imp 5969 89
+ 4757 417
= 17 5971
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
imp 5970 5976
imp 5977 89
= 7 1156
imp 5979 89
all 5980
imp 5981 89
imp 5982 1141
all 5983
imp 5984 89
imp 5978 5985
imp 5986 89
imp 5987 89
imp 393 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
imp 5982 2846
all 5997
imp 5998 89
imp 4765 5999
imp 6000 89
imp 6001 89
imp 393 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
all 6008
imp 6009 89
+ 817 802
+ 6011 1436
= 6012 2662
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
all 6017
imp 6018 89
* 51 132
+ 817 6020
+ 6021 1436
= 6022 2671
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
imp 6019 6030
imp 6031 89
imp 6032 89
imp 2659 6033
imp 6034 89
imp 464 6035
imp 449 6036
imp 433 6037
imp 415 6038
imp 3905 6039
all 6040
all 6041
all 6042
all 6043
all 6044
imp 6045 4804
imp 6046 89
imp 6047 89
imp 393 6048
imp 6049 89
imp 6050 89
imp 377 6051
imp 6052 89
imp 6053 89
all 6054
imp 6055 89
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
+ 245 2518
+ 117 5625
= 6066 6067
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
all 6072
imp 6073 89
+ 17 5625
= 5622 6075
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
imp 6074 6083
imp 6084 89
imp 6065 6085
imp 6010 6086
imp 5996 6087
all 6088
all 6089
all 6090
all 6091
all 6092
all 6093
hyp
intro 6095
s 4735
* 6097 5
s 6098
= 524 6099
imp 6100 89
all 6101
imp 6102 89
* 1 6099
+ 6104 417
= 17 6105
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
imp 6103 6110
imp 6111 89
= 7 5412
imp 6113 89
all 6114
imp 6115 89
imp 6116 5747
all 6117
imp 6118 89
imp 6112 6119
imp 6120 89
imp 6121 89
imp 393 6122
imp 6123 89
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
= 394 6099
imp 6131 89
all 6132
imp 6133 89
+ 6104 245
= 17 6135
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
imp 6134 6140
imp 6141 89
imp 6116 5918
all 6143
imp 6144 89
imp 6142 6145
imp 6146 89
imp 6147 89
imp 393 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
imp 4046 6039
all 6157
all 6158
all 6159
all 6160
all 6161
imp 6162 4083
imp 6163 89
imp 6164 89
imp 393 6165
imp 6166 89
imp 6167 89
imp 377 6168
imp 6169 89
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
all 6180
imp 6181 89
imp 6182 6085
imp 6156 6183
imp 6130 6184
all 6185
all 6186
all 6187
all 6188
imp 6092 6189
all 6190
= 524 2734
imp 6192 89
all 6193
imp 6194 89
+ 2739 417
= 17 6196
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
imp 6195 6201
imp 6202 89
= 378 417
imp 6204 89
all 6205
imp 6206 89
imp 6207 609
= 611 0
imp 6209 89
all 6210
imp 6211 89
= 616 0
imp 1606 549
imp 6214 89
imp 6215 89
imp 629 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
imp 6224 761
imp 6225 89
imp 6226 89
imp 6213 6227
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
imp 6212 6241
imp 6242 89
imp 6208 6243
imp 6244 89
imp 6245 4356
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
imp 6256 935
imp 6257 89
imp 6258 89
imp 341 6259
imp 6260 89
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
imp 2751 6267
all 6268
imp 6269 89
imp 6203 6270
imp 6271 89
imp 6272 89
imp 393 6273
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
= 394 2734
imp 6282 89
all 6283
imp 6284 89
+ 2739 245
= 17 6286
imp 6287 89
all 6288
imp 6289 89
imp 6290 89
imp 6285 6291
imp 6292 89
imp 6245 4600
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 6304 935
imp 6305 89
imp 6306 89
imp 341 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
imp 2751 6315
all 6316
imp 6317 89
imp 6293 6318
imp 6319 89
imp 6320 89
imp 393 6321
imp 6322 89
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
= 174 1177
imp 6330 89
all 6331
imp 6332 89
= 7 1177
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
imp 6333 6338
imp 6339 89
+ 6011 2988
* 2648 1
+ 117 6342
= 6341 6343
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
+ 6021 2988
+ 17 6342
= 6351 6352
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
imp 6350 6360
imp 6361 89
imp 6362 89
imp 6340 6363
imp 6364 89
imp 464 6365
imp 449 6366
imp 433 6367
imp 415 6368
imp 398 6369
all 6370
all 6371
all 6372
all 6373
all 6374
imp 6375 552
imp 6376 89
imp 6377 89
imp 393 6378
imp 6379 89
imp 6380 89
imp 377 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
+ 245 726
* 523 1
+ 117 6397
= 6396 6398
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
+ 132 726
+ 17 6397
= 6406 6407
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
imp 6405 6415
imp 6416 89
imp 6395 6417
imp 6329 6418
imp 6281 6419
all 6420
all 6421
all 6422
all 6423
ind 6092
+ 417 2518
= 6426 6075
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
imp 398 6039
all 6434
all 6435
all 6436
all 6437
all 6438
= 2191 364
imp 6440 89
all 6441
imp 6442 89
+ 369 424
= 132 6444
imp 6445 89
all 6446
imp 6447 89
imp 6448 89
imp 6443 6449
imp 6450 89
imp 6451 549
imp 6452 89
imp 6453 89
imp 6439 6454
imp 6455 89
imp 6456 89
imp 393 6457
imp 6458 89
imp 6459 89
imp 377 6460
imp 6461 89
imp 6462 89
all 6463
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
= 17 51
imp 6475 197
imp 6476 89
imp 6474 6477
+ 6011 660
= 6479 5196
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
+ 6021 660
= 6487 5205
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
all 6492
imp 6493 89
imp 6494 89
imp 6486 6495
imp 6496 89
imp 6497 89
imp 5193 6498
imp 6499 89
imp 464 6500
imp 449 6501
imp 433 6502
imp 415 6503
imp 398 6504
all 6505
all 6506
all 6507
all 6508
all 6509
imp 6510 552
imp 6511 89
imp 6512 89
imp 393 6513
imp 6514 89
imp 6515 89
imp 377 6516
imp 6517 89
imp 6518 89
all 6519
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
imp 6530 575
all 6531
+ 817 481
+ 6533 4239
= 6534 4428
imp 6535 89
all 6536
imp 6537 89
imp 6538 89
all 6539
imp 6540 89
+ 495 6020
+ 6542 4239
= 6543 4437
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
imp 6541 6551
imp 6552 89
imp 6553 89
imp 4425 6554
imp 6555 89
imp 464 6556
imp 449 6557
imp 433 6558
imp 415 6559
imp 398 6560
all 6561
all 6562
all 6563
all 6564
all 6565
imp 6566 552
imp 6567 89
imp 6568 89
imp 393 6569
imp 6570 89
imp 6571 89
imp 377 6572
imp 6573 89
imp 6574 89
all 6575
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
imp 6586 575
all 6587
all 6588
+ 482 998
= 6590 1282
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
+ 497 998
= 6598 1291
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
imp 6597 6606
imp 6607 89
imp 6608 89
imp 1279 6609
imp 6610 89
imp 464 6611
imp 449 6612
imp 433 6613
imp 415 6614
imp 398 6615
all 6616
all 6617
all 6618
all 6619
all 6620
imp 6621 552
imp 6622 89
imp 6623 89
imp 393 6624
imp 6625 89
imp 6626 89
imp 377 6627
imp 6628 89
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
imp 6638 89
all 6639
imp 6640 89
imp 6641 575
all 6642
all 6643
all 6644
spec 580 243 6095
spec 6645 51 6646
spec 6589 51 6647
spec 6532 5 6648
spec 6478 1 6649
mp 6395 6650 6095
mp 573 6095 6095
intro 6652
intro 6653
mp 574 6651 6654
intro 6655
dne 6656
refl 5
law 6658
subst 3718 5 51 6657 6659
+ 17 2518
+ 51 5625
= 6661 6662
imp 6663 89
all 6664
imp 6665 89
imp 6666 89
all 6667
imp 6668 89
= 1 132
imp 6245 1119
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
imp 6681 935
imp 6682 89
imp 6683 89
imp 341 6684
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
imp 2751 6692
all 6693
imp 6694 89
imp 2747 6695
imp 6696 89
imp 6697 89
imp 393 6698
imp 6699 89
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
imp 6706 2098
= 174 1060
imp 6708 89
all 6709
imp 6710 89
= 7 1060
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
imp 6711 6716
imp 6717 89
v n25
s 6719
* 6720 5
+ 803 6721
* 6720 1
+ 117 6723
= 6722 6724
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
all 6729
imp 6730 89
+ 819 6721
+ 17 6723
= 6732 6733
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
imp 6740 89
imp 6731 6741
imp 6742 89
imp 6743 89
imp 6718 6744
imp 6745 89
imp 464 6746
imp 449 6747
imp 433 6748
imp 415 6749
imp 786 6750
all 6751
all 6752
all 6753
all 6754
all 6755
imp 6756 880
imp 6757 89
imp 6758 89
imp 393 6759
imp 6760 89
imp 6761 89
imp 377 6762
imp 6763 89
imp 6764 89
all 6765
imp 6766 89
imp 6767 89
all 6768
imp 6769 89
imp 6770 89
all 6771
imp 6772 89
imp 6773 89
all 6774
imp 6775 89
imp 6776 902
imp 6777 89
imp 6778 89
imp 1483 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
all 6788
imp 6789 89
imp 6790 935
imp 6791 89
imp 6792 89
imp 341 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
imp 2751 6801
all 6802
imp 6803 89
imp 2747 6804
imp 6805 89
imp 6806 89
imp 393 6807
imp 6808 89
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
all 6813
imp 6814 89
imp 6815 2098
all 6816
spec 2768 132 6095
spec 6817 0 6818
spec 6707 117 6819
mp 6281 6820 6095
refl 117
law 6822
subst 6670 117 51 6821 6823
= 6661 6075
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
spec 2779 243 6095
spec 6831 51 6832
subst 6669 51 117 6824 6833
subst 6433 51 5 6660 6834
mp 6405 6095 6835
= 6066 6075
imp 6837 89
all 6838
imp 6839 89
imp 6840 89
all 6841
imp 6842 89
= 1 5
mp 196 6095 6095
intro 6845
intro 6846
mp 574 6651 6847
intro 6848
dne 6849
refl 1
law 6851
subst 6844 1 0 6850 6852
+ 0 5625
= 6661 6854
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
imp 6245 2824
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
imp 6872 935
imp 6873 89
imp 6874 89
imp 341 6875
imp 6876 89
imp 6877 89
all 6878
imp 6879 89
imp 6880 89
all 6881
imp 6882 89
imp 2751 6883
all 6884
imp 6885 89
imp 2747 6886
imp 6887 89
imp 6888 89
imp 393 6889
imp 6890 89
imp 6891 89
all 6892
imp 6893 89
imp 6894 89
all 6895
imp 6896 89
imp 6897 196
imp 6776 2782
imp 6899 89
imp 6900 89
imp 1483 6901
imp 6902 89
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
all 6910
imp 6911 89
imp 6912 935
imp 6913 89
imp 6914 89
imp 341 6915
imp 6916 89
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
imp 2751 6923
all 6924
imp 6925 89
imp 2747 6926
imp 6927 89
imp 6928 89
imp 393 6929
imp 6930 89
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
all 6935
imp 6936 89
imp 6937 196
all 6938
spec 2968 132 6095
spec 6939 0 6940
spec 6898 17 6941
mp 6329 6942 6095
refl 17
law 6944
subst 3699 17 0 6943 6945
spec 6831 0 6832
subst 6861 0 17 6946 6947
subst 6843 0 1 6853 6948
mp 6414 6836 6949
intro 6950
intro 6951
intro 6952
intro 6953
gen 6954
gen 6955
gen 6956
gen 6957
mp 6424 6425 6958
* 5412 5
s 6960
= 416 6961
imp 6962 89
all 6963
imp 6964 89
* 1 6961
+ 6966 117
= 17 6967
imp 6968 89
all 6969
imp 6970 89
imp 6971 89
imp 6965 6972
imp 6973 89
= 7 2266
imp 6975 89
all 6976
imp 6977 89
+ 1177 1
= 6979 417
imp 6980 89
all 6981
imp 6982 89
imp 6983 609
= 611 465
imp 6985 89
all 6986
imp 6987 89
= 616 658
= 174 804
imp 6990 89
all 6991
imp 6992 89
imp 6993 654
all 6994
all 6995
s 3047
= 394 6997
imp 6998 89
all 6999
imp 7000 89
* 1 6997
+ 7002 245
= 17 7003
imp 7004 89
all 7005
imp 7006 89
imp 7007 89
imp 7001 7008
imp 7009 89
imp 7010 89
imp 6996 7011
imp 7012 89
imp 7013 89
imp 629 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
imp 7022 761
imp 7023 89
imp 7024 89
imp 6989 7025
imp 7026 89
imp 7027 89
all 7028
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
imp 6988 7039
imp 7040 89
imp 6984 7041
imp 7042 89
imp 7043 6779
imp 7044 89
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
all 7052
imp 7053 89
imp 7054 935
imp 7055 89
imp 7056 89
imp 341 7057
imp 7058 89
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
imp 6978 7065
all 7066
imp 7067 89
imp 6974 7068
imp 7069 89
imp 7070 89
imp 393 7071
imp 7072 89
imp 7073 89
all 7074
imp 7075 89
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
all 7080
+ 2648 1
= 7082 417
imp 7083 89
all 7084
imp 7085 89
imp 7086 609
= 611 483
imp 7088 89
all 7089
imp 7090 89
= 616 1267
= 174 1046
imp 7093 89
all 7094
imp 7095 89
imp 7096 654
all 7097
all 7098
s 1497
= 394 7100
imp 7101 89
all 7102
imp 7103 89
* 1 7100
+ 7105 245
= 17 7106
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
imp 7104 7111
imp 7112 89
imp 7113 89
imp 7099 7114
imp 7115 89
imp 7116 89
imp 629 7117
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
imp 7125 761
imp 7126 89
imp 7127 89
imp 7092 7128
imp 7129 89
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
all 7140
imp 7141 89
imp 7091 7142
imp 7143 89
imp 7087 7144
imp 7145 89
= 174 6720
imp 7147 89
all 7148
imp 7149 89
= 7 6720
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
imp 7150 7155
imp 7156 89
v n26
s 7158
* 7159 5
+ 803 7160
* 7159 1
+ 117 7162
= 7161 7163
imp 7164 89
all 7165
imp 7166 89
imp 7167 89
all 7168
imp 7169 89
+ 819 7160
+ 17 7162
= 7171 7172
imp 7173 89
all 7174
imp 7175 89
imp 7176 89
all 7177
imp 7178 89
imp 7179 89
imp 7170 7180
imp 7181 89
imp 7182 89
imp 7157 7183
imp 7184 89
imp 464 7185
imp 449 7186
imp 433 7187
imp 415 7188
imp 786 7189
all 7190
all 7191
all 7192
all 7193
all 7194
imp 7195 880
imp 7196 89
imp 7197 89
imp 393 7198
imp 7199 89
imp 7200 89
imp 377 7201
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
imp 7212 89
all 7213
imp 7214 89
imp 7215 902
imp 7216 89
imp 7217 89
imp 7146 7218
imp 7219 89
imp 7220 89
all 7221
imp 7222 89
imp 7223 89
all 7224
imp 7225 89
imp 7226 89
all 7227
imp 7228 89
imp 7229 935
imp 7230 89
imp 7231 89
imp 341 7232
imp 7233 89
imp 7234 89
all 7235
imp 7236 89
imp 7237 89
all 7238
imp 7239 89
imp 3806 7240
all 7241
imp 7242 89
imp 1953 7243
imp 7244 89
imp 7245 89
imp 393 7246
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
= 174 7159
imp 7258 89
all 7259
imp 7260 89
= 7 7159
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
imp 7261 7266
imp 7267 89
v n27
s 7269
* 7270 5
+ 803 7271
* 7270 1
+ 117 7273
= 7272 7274
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
all 7279
imp 7280 89
+ 819 7271
+ 17 7273
= 7282 7283
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
all 7288
imp 7289 89
imp 7290 89
imp 7281 7291
imp 7292 89
imp 7293 89
imp 7268 7294
imp 7295 89
imp 464 7296
imp 449 7297
imp 433 7298
imp 415 7299
imp 786 7300
all 7301
all 7302
all 7303
all 7304
all 7305
imp 7306 880
imp 7307 89
imp 7308 89
imp 393 7309
imp 7310 89
imp 7311 89
imp 377 7312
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
imp 7323 89
all 7324
imp 7325 89
imp 7326 902
imp 7327 89
imp 7328 89
imp 782 7329
imp 7330 89
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
all 7338
imp 7339 89
imp 7340 935
imp 7341 89
imp 7342 89
imp 341 7343
imp 7344 89
imp 7345 89
all 7346
imp 7347 89
imp 7348 89
all 7349
imp 7350 89
imp 3806 7351
all 7352
imp 7353 89
imp 1953 7354
imp 7355 89
imp 7356 89
imp 393 7357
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
all 7368
spec 4555 245 6095
spec 7369 132 7370
spec 7257 243 7371
+ 417 2301
* 1156 1
+ 132 7374
= 7373 7375
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
+ 245 2301
+ 117 7374
= 7383 7384
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
all 7389
imp 7390 89
imp 7391 89
imp 7382 7392
imp 7393 89
= 416 3488
imp 7395 89
all 7396
imp 7397 89
+ 3493 117
= 17 7399
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
imp 7398 7404
imp 7405 89
= 7 846
imp 7407 89
all 7408
imp 7409 89
imp 7215 2782
imp 7411 89
imp 7412 89
imp 7146 7413
imp 7414 89
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
all 7419
imp 7420 89
imp 7421 89
all 7422
imp 7423 89
imp 7424 935
imp 7425 89
imp 7426 89
imp 341 7427
imp 7428 89
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
all 7433
imp 7434 89
imp 7410 7435
all 7436
imp 7437 89
imp 7406 7438
imp 7439 89
imp 7440 89
imp 393 7441
imp 7442 89
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
all 7450
+ 1435 1
= 7452 417
imp 7453 89
all 7454
imp 7455 89
imp 7456 609
= 611 988
imp 7458 89
all 7459
imp 7460 89
= 616 630
= 174 1059
imp 7463 89
all 7464
imp 7465 89
imp 7466 654
all 7467
all 7468
s 806
= 394 7470
imp 7471 89
all 7472
imp 7473 89
* 1 7470
+ 7475 245
= 17 7476
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
imp 7474 7481
imp 7482 89
imp 7483 89
imp 7469 7484
imp 7485 89
imp 7486 89
imp 629 7487
imp 7488 89
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
all 7493
imp 7494 89
imp 7495 761
imp 7496 89
imp 7497 89
imp 7462 7498
imp 7499 89
imp 7500 89
all 7501
imp 7502 89
imp 7503 89
all 7504
imp 7505 89
imp 7506 89
all 7507
imp 7508 89
imp 7509 89
all 7510
imp 7511 89
imp 7461 7512
imp 7513 89
imp 7457 7514
imp 7515 89
imp 7326 2782
imp 7517 89
imp 7518 89
imp 7516 7519
imp 7520 89
imp 7521 89
all 7522
imp 7523 89
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
imp 7530 935
imp 7531 89
imp 7532 89
imp 341 7533
imp 7534 89
imp 7535 89
all 7536
imp 7537 89
imp 7538 89
all 7539
imp 7540 89
imp 3806 7541
all 7542
imp 7543 89
imp 1953 7544
imp 7545 89
imp 7546 89
imp 393 7547
imp 7548 89
imp 7549 89
all 7550
imp 7551 89
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
= 174 7270
imp 7559 89
all 7560
imp 7561 89
= 7 7270
imp 7563 89
all 7564
imp 7565 89
imp 7566 89
imp 7562 7567
imp 7568 89
v n28
s 7570
* 7571 5
+ 803 7572
* 7571 1
+ 117 7574
= 7573 7575
imp 7576 89
all 7577
imp 7578 89
imp 7579 89
all 7580
imp 7581 89
+ 819 7572
+ 17 7574
= 7583 7584
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
all 7589
imp 7590 89
imp 7591 89
imp 7582 7592
imp 7593 89
imp 7594 89
imp 7569 7595
imp 7596 89
imp 464 7597
imp 449 7598
imp 433 7599
imp 415 7600
imp 786 7601
all 7602
all 7603
all 7604
all 7605
all 7606
imp 7607 880
imp 7608 89
imp 7609 89
imp 393 7610
imp 7611 89
imp 7612 89
imp 377 7613
imp 7614 89
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
all 7625
imp 7626 89
imp 7627 2782
imp 7628 89
imp 7629 89
imp 782 7630
imp 7631 89
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
all 7639
imp 7640 89
imp 7641 935
imp 7642 89
imp 7643 89
imp 341 7644
imp 7645 89
imp 7646 89
all 7647
imp 7648 89
imp 7649 89
all 7650
imp 7651 89
imp 3806 7652
all 7653
imp 7654 89
imp 1953 7655
imp 7656 89
imp 7657 89
imp 393 7658
imp 7659 89
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
all 7669
spec 4690 417 6095
spec 7670 245 7671
spec 7558 246 7672
+ 424 2267
* 2266 1
+ 245 7675
= 7674 7676
imp 7677 89
all 7678
imp 7679 89
imp 7680 89
all 7681
imp 7682 89
+ 417 2267
+ 132 7675
= 7684 7685
imp 7686 89
all 7687
imp 7688 89
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
imp 7683 7693
imp 7694 89
s 3308
* 7696 5
s 7697
= 416 7698
imp 7699 89
all 7700
imp 7701 89
* 1 7698
+ 7703 117
= 17 7704
imp 7705 89
all 7706
imp 7707 89
imp 7708 89
imp 7702 7709
imp 7710 89
= 7 3374
imp 7712 89
all 7713
imp 7714 89
imp 7516 7329
imp 7716 89
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
all 7721
imp 7722 89
imp 7723 89
all 7724
imp 7725 89
imp 7726 935
imp 7727 89
imp 7728 89
imp 341 7729
imp 7730 89
imp 7731 89
all 7732
imp 7733 89
imp 7734 89
all 7735
imp 7736 89
imp 7715 7737
all 7738
imp 7739 89
imp 7711 7740
imp 7741 89
imp 7742 89
imp 393 7743
imp 7744 89
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
all 7752
+ 659 1
= 7754 417
imp 7755 89
all 7756
imp 7757 89
imp 7758 609
= 611 658
imp 7760 89
all 7761
imp 7762 89
= 616 1484
= 174 6719
imp 7765 89
all 7766
imp 7767 89
imp 7768 654
all 7769
all 7770
s 4298
= 394 7772
imp 7773 89
all 7774
imp 7775 89
* 1 7772
+ 7777 245
= 17 7778
imp 7779 89
all 7780
imp 7781 89
imp 7782 89
imp 7776 7783
imp 7784 89
imp 7785 89
imp 7771 7786
imp 7787 89
imp 7788 89
imp 629 7789
imp 7790 89
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
all 7795
imp 7796 89
imp 7797 761
imp 7798 89
imp 7799 89
imp 7764 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
imp 7811 89
all 7812
imp 7813 89
imp 7763 7814
imp 7815 89
imp 7759 7816
imp 7817 89
imp 7627 902
imp 7819 89
imp 7820 89
imp 7818 7821
imp 7822 89
imp 7823 89
all 7824
imp 7825 89
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
all 7830
imp 7831 89
imp 7832 935
imp 7833 89
imp 7834 89
imp 341 7835
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
imp 3806 7843
all 7844
imp 7845 89
imp 1953 7846
imp 7847 89
imp 7848 89
imp 393 7849
imp 7850 89
imp 7851 89
all 7852
imp 7853 89
imp 7854 89
all 7855
imp 7856 89
imp 7857 89
all 7858
imp 7859 89
= 174 7571
imp 7861 89
all 7862
imp 7863 89
= 7 7571
imp 7865 89
all 7866
imp 7867 89
imp 7868 89
imp 7864 7869
imp 7870 89
v n29
s 7872
* 7873 5
+ 803 7874
* 7873 1
+ 117 7876
= 7875 7877
imp 7878 89
all 7879
imp 7880 89
imp 7881 89
all 7882
imp 7883 89
+ 819 7874
+ 17 7876
= 7885 7886
imp 7887 89
all 7888
imp 7889 89
imp 7890 89
all 7891
imp 7892 89
imp 7893 89
imp 7884 7894
imp 7895 89
imp 7896 89
imp 7871 7897
imp 7898 89
imp 464 7899
imp 449 7900
imp 433 7901
imp 415 7902
imp 786 7903
all 7904
all 7905
all 7906
all 7907
all 7908
imp 7909 880
imp 7910 89
imp 7911 89
imp 393 7912
imp 7913 89
imp 7914 89
imp 377 7915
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
imp 7926 89
all 7927
imp 7928 89
imp 7929 902
imp 7930 89
imp 7931 89
imp 782 7932
imp 7933 89
imp 7934 89
all 7935
imp 7936 89
imp 7937 89
all 7938
imp 7939 89
imp 7940 89
all 7941
imp 7942 89
imp 7943 935
imp 7944 89
imp 7945 89
imp 341 7946
imp 7947 89
imp 7948 89
all 7949
imp 7950 89
imp 7951 89
all 7952
imp 7953 89
imp 3806 7954
all 7955
imp 7956 89
imp 1953 7957
imp 7958 89
imp 7959 89
imp 393 7960
imp 7961 89
imp 7962 89
all 7963
imp 7964 89
imp 7965 89
all 7966
imp 7967 89
imp 7968 89
all 7969
imp 7970 89
all 7971
spec 4555 424 6095
spec 7972 417 7973
spec 7860 5643 7974
+ 399 862
* 846 1
+ 417 7977
= 7976 7978
imp 7979 89
all 7980
imp 7981 89
imp 7982 89
all 7983
imp 7984 89
+ 424 862
+ 245 7977
= 7986 7987
imp 7988 89
all 7989
imp 7990 89
imp 7991 89
all 7992
imp 7993 89
imp 7994 89
imp 7985 7995
imp 7996 89
s 3374
* 7998 5
s 7999
= 416 8000
imp 8001 89
all 8002
imp 8003 89
* 1 8000
+ 8005 117
= 17 8006
imp 8007 89
all 8008
imp 8009 89
imp 8010 89
imp 8004 8011
imp 8012 89
s 691
= 7 8014
imp 8015 89
all 8016
imp 8017 89
imp 7818 7630
imp 8019 89
imp 8020 89
all 8021
imp 8022 89
imp 8023 89
all 8024
imp 8025 89
imp 8026 89
all 8027
imp 8028 89
imp 8029 935
imp 8030 89
imp 8031 89
imp 341 8032
imp 8033 89
imp 8034 89
all 8035
imp 8036 89
imp 8037 89
all 8038
imp 8039 89
imp 8018 8040
all 8041
imp 8042 89
imp 8013 8043
imp 8044 89
imp 8045 89
imp 393 8046
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
all 8052
imp 8053 89
imp 8054 89
all 8055
+ 1268 1
= 8057 417
imp 8058 89
all 8059
imp 8060 89
imp 8061 609
= 611 1267
imp 8063 89
all 8064
imp 8065 89
= 616 787
= 174 7158
imp 8068 89
all 8069
imp 8070 89
imp 8071 654
all 8072
all 8073
s 1061
= 394 8075
imp 8076 89
all 8077
imp 8078 89
* 1 8075
+ 8080 245
= 17 8081
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
imp 8079 8086
imp 8087 89
imp 8088 89
imp 8074 8089
imp 8090 89
imp 8091 89
imp 629 8092
imp 8093 89
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
imp 8100 761
imp 8101 89
imp 8102 89
imp 8067 8103
imp 8104 89
imp 8105 89
all 8106
imp 8107 89
imp 8108 89
all 8109
imp 8110 89
imp 8111 89
all 8112
imp 8113 89
imp 8114 89
all 8115
imp 8116 89
imp 8066 8117
imp 8118 89
imp 8062 8119
imp 8120 89
imp 7929 2782
imp 8122 89
imp 8123 89
imp 8121 8124
imp 8125 89
imp 8126 89
all 8127
imp 8128 89
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
all 8133
imp 8134 89
imp 8135 935
imp 8136 89
imp 8137 89
imp 341 8138
imp 8139 89
imp 8140 89
all 8141
imp 8142 89
imp 8143 89
all 8144
imp 8145 89
imp 3806 8146
all 8147
imp 8148 89
imp 1953 8149
imp 8150 89
imp 8151 89
imp 393 8152
imp 8153 89
imp 8154 89
all 8155
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
imp 8160 89
all 8161
imp 8162 89
= 174 7873
imp 8164 89
all 8165
imp 8166 89
= 7 7873
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
imp 8167 8172
imp 8173 89
v n30
s 8175
* 8176 5
+ 803 8177
* 8176 1
+ 117 8179
= 8178 8180
imp 8181 89
all 8182
imp 8183 89
imp 8184 89
all 8185
imp 8186 89
+ 819 8177
+ 17 8179
= 8188 8189
imp 8190 89
all 8191
imp 8192 89
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
imp 8187 8197
imp 8198 89
imp 8199 89
imp 8174 8200
imp 8201 89
imp 464 8202
imp 449 8203
imp 433 8204
imp 415 8205
imp 786 8206
all 8207
all 8208
all 8209
all 8210
all 8211
imp 8212 880
imp 8213 89
imp 8214 89
imp 393 8215
imp 8216 89
imp 8217 89
imp 377 8218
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
imp 8229 89
all 8230
imp 8231 89
imp 8232 2782
imp 8233 89
imp 8234 89
imp 782 8235
imp 8236 89
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
all 8244
imp 8245 89
imp 8246 935
imp 8247 89
imp 8248 89
imp 341 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
imp 8254 89
all 8255
imp 8256 89
imp 3806 8257
all 8258
imp 8259 89
imp 1953 8260
imp 8261 89
imp 8262 89
imp 393 8263
imp 8264 89
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
all 8269
imp 8270 89
imp 8271 89
all 8272
imp 8273 89
all 8274
spec 4690 399 6095
spec 8275 424 8276
spec 8163 4735 8277
+ 406 1330
* 603 1
+ 424 8280
= 8279 8281
imp 8282 89
all 8283
imp 8284 89
imp 8285 89
all 8286
imp 8287 89
+ 399 1330
+ 417 8280
= 8289 8290
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
all 8295
imp 8296 89
imp 8297 89
imp 8288 8298
imp 8299 89
= 394 1484
imp 8301 89
all 8302
imp 8303 89
+ 6011 806
= 8305 809
imp 8306 89
all 8307
imp 8308 89
imp 8309 89
all 8310
imp 8311 89
+ 6021 806
= 8313 821
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
all 8318
imp 8319 89
imp 8320 89
imp 8312 8321
imp 8322 89
imp 8323 89
imp 799 8324
imp 8325 89
imp 464 8326
imp 449 8327
imp 433 8328
imp 415 8329
imp 8304 8330
all 8331
all 8332
all 8333
all 8334
all 8335
* 2648 117
s 8337
= 524 8338
imp 8339 89
all 8340
imp 8341 89
* 1 8338
+ 8343 417
= 132 8344
imp 8345 89
all 8346
imp 8347 89
imp 8348 89
imp 8342 8349
imp 8350 89
imp 8351 3003
imp 8352 89
imp 8353 89
imp 8336 8354
imp 8355 89
imp 8356 89
imp 393 8357
imp 8358 89
imp 8359 89
imp 377 8360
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
imp 8371 89
all 8372
imp 8373 89
imp 8374 89
all 8375
imp 8376 89
imp 8377 89
all 8378
+ 6011 4298
= 8380 4301
imp 8381 89
all 8382
imp 8383 89
imp 8384 89
all 8385
imp 8386 89
+ 6021 4298
= 8388 4310
imp 8389 89
all 8390
imp 8391 89
imp 8392 89
all 8393
imp 8394 89
imp 8395 89
imp 8387 8396
imp 8397 89
imp 8398 89
imp 4297 8399
imp 8400 89
imp 464 8401
imp 449 8402
imp 433 8403
imp 415 8404
imp 4118 8405
all 8406
all 8407
all 8408
all 8409
all 8410
imp 8411 4185
imp 8412 89
imp 8413 89
imp 393 8414
imp 8415 89
imp 8416 89
imp 377 8417
imp 8418 89
imp 8419 89
all 8420
imp 8421 89
imp 8422 89
all 8423
imp 8424 89
imp 8425 89
all 8426
imp 8427 89
imp 8428 89
all 8429
imp 8430 89
imp 8431 89
all 8432
imp 8433 89
imp 8434 89
all 8435
imp 8436 89
= 378 846
imp 8438 89
all 8439
imp 8440 89
= 378 603
imp 8442 89
all 8443
imp 8444 89
+ 817 4128
+ 8446 1061
= 8447 1064
imp 8448 89
all 8449
imp 8450 89
imp 8451 89
all 8452
imp 8453 89
+ 477 6020
+ 8455 1061
= 8456 1073
imp 8457 89
all 8458
imp 8459 89
imp 8460 89
all 8461
imp 8462 89
imp 8463 89
imp 8454 8464
imp 8465 89
imp 8466 89
imp 1058 8467
imp 8468 89
imp 464 8469
imp 449 8470
imp 433 8471
imp 415 8472
imp 4118 8473
all 8474
all 8475
all 8476
all 8477
all 8478
imp 8479 4185
imp 8480 89
imp 8481 89
imp 393 8482
imp 8483 89
imp 8484 89
imp 377 8485
imp 8486 89
imp 8487 89
all 8488
imp 8489 89
imp 8490 89
all 8491
imp 8492 89
imp 8493 89
all 8494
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
all 8505
imp 8445 8506
= 378 691
imp 8508 89
all 8509
imp 8510 89
+ 4129 6721
= 8512 6724
imp 8513 89
all 8514
imp 8515 89
imp 8516 89
all 8517
imp 8518 89
+ 4142 6721
= 8520 6733
imp 8521 89
all 8522
imp 8523 89
imp 8524 89
all 8525
imp 8526 89
imp 8527 89
imp 8519 8528
imp 8529 89
imp 8530 89
imp 6718 8531
imp 8532 89
imp 464 8533
imp 449 8534
imp 433 8535
imp 415 8536
imp 4118 8537
all 8538
all 8539
all 8540
all 8541
all 8542
imp 8543 4185
imp 8544 89
imp 8545 89
imp 393 8546
imp 8547 89
imp 8548 89
imp 377 8549
imp 8550 89
imp 8551 89
all 8552
imp 8553 89
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
all 8558
imp 8559 89
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
all 8564
imp 8565 89
imp 8566 89
all 8567
imp 8568 89
all 8569
imp 8511 8570
all 8571
spec 4215 2266 6095
spec 8572 51 8573
spec 8507 51 8574
spec 1622 406 6095
mp 8441 8575 8576
spec 8437 399 8577
+ 845 692
* 691 1
+ 399 8580
= 8579 8581
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
all 8586
imp 8587 89
+ 406 692
+ 424 8580
= 8589 8590
imp 8591 89
all 8592
imp 8593 89
imp 8594 89
all 8595
imp 8596 89
imp 8597 89
imp 8588 8598
imp 8599 89
+ 602 1212
* 977 1
+ 406 8602
= 8601 8603
imp 8604 89
all 8605
imp 8606 89
imp 8607 89
all 8608
imp 8609 89
+ 845 1212
+ 399 8602
= 8611 8612
imp 8613 89
all 8614
imp 8615 89
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
imp 8610 8620
imp 8621 89
s 2648
* 8623 5
s 8624
= 244 8625
imp 8626 89
all 8627
imp 8628 89
* 1 8625
+ 8630 132
= 17 8631
imp 8632 89
all 8633
imp 8634 89
imp 8635 89
imp 8629 8636
imp 8637 89
+ 788 1
= 8639 417
imp 8640 89
all 8641
imp 8642 89
imp 8643 609
= 611 787
imp 8645 89
all 8646
imp 8647 89
= 616 1059
= 174 7872
imp 8650 89
all 8651
imp 8652 89
imp 8653 654
all 8654
all 8655
s 7271
= 394 8657
imp 8658 89
all 8659
imp 8660 89
* 1 8657
+ 8662 245
= 17 8663
imp 8664 89
all 8665
imp 8666 89
imp 8667 89
imp 8661 8668
imp 8669 89
imp 8670 89
imp 8656 8671
imp 8672 89
imp 8673 89
imp 629 8674
imp 8675 89
imp 8676 89
all 8677
imp 8678 89
imp 8679 89
all 8680
imp 8681 89
imp 8682 761
imp 8683 89
imp 8684 89
imp 8649 8685
imp 8686 89
imp 8687 89
all 8688
imp 8689 89
imp 8690 89
all 8691
imp 8692 89
imp 8693 89
all 8694
imp 8695 89
imp 8696 89
all 8697
imp 8698 89
imp 8648 8699
imp 8700 89
imp 8644 8701
imp 8702 89
v n31
s 8704
= 174 8705
imp 8706 89
all 8707
imp 8708 89
= 7 8705
imp 8710 89
all 8711
imp 8712 89
imp 8713 89
imp 8709 8714
imp 8715 89
v n32
s 8717
* 8718 5
+ 803 8719
* 8718 1
+ 117 8721
= 8720 8722
imp 8723 89
all 8724
imp 8725 89
imp 8726 89
all 8727
imp 8728 89
+ 819 8719
+ 17 8721
= 8730 8731
imp 8732 89
all 8733
imp 8734 89
imp 8735 89
all 8736
imp 8737 89
imp 8738 89
imp 8729 8739
imp 8740 89
imp 8741 89
imp 8716 8742
imp 8743 89
imp 464 8744
imp 449 8745
imp 433 8746
imp 415 8747
imp 786 8748
all 8749
all 8750
all 8751
all 8752
all 8753
imp 8754 880
imp 8755 89
imp 8756 89
imp 393 8757
imp 8758 89
imp 8759 89
imp 377 8760
imp 8761 89
imp 8762 89
all 8763
imp 8764 89
imp 8765 89
all 8766
imp 8767 89
imp 8768 89
all 8769
imp 8770 89
imp 8771 89
all 8772
imp 8773 89
imp 8774 902
imp 8775 89
imp 8776 89
imp 8703 8777
imp 8778 89
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
all 8783
imp 8784 89
imp 8785 89
all 8786
imp 8787 89
imp 8788 935
imp 8789 89
imp 8790 89
imp 341 8791
imp 8792 89
imp 8793 89
all 8794
imp 8795 89
imp 8796 89
all 8797
imp 8798 89
imp 5190 8799
all 8800
imp 8801 89
imp 8638 8802
imp 8803 89
imp 8804 89
imp 393 8805
imp 8806 89
imp 8807 89
all 8808
imp 8809 89
imp 8810 89
all 8811
imp 8812 89
= 7452 1435
imp 8814 89
all 8815
imp 8816 89
imp 8817 609
= 7452 988
imp 8819 89
all 8820
imp 8821 89
+ 997 117
= 8823 630
imp 6711 654
all 8825
all 8826
s 805
* 8828 5
s 8829
= 244 8830
imp 8831 89
all 8832
imp 8833 89
* 1 8830
+ 8835 132
= 17 8836
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
imp 8834 8841
imp 8842 89
imp 8843 89
imp 8827 8844
imp 8845 89
imp 8846 89
imp 629 8847
imp 8848 89
imp 8849 89
all 8850
imp 8851 89
imp 8852 89
all 8853
imp 8854 89
imp 8855 758
imp 8856 89
imp 8857 89
imp 7495 8858
imp 8859 89
imp 8860 89
imp 8824 8861
imp 8862 89
imp 8863 89
all 8864
imp 8865 89
imp 8866 89
all 8867
imp 8868 89
imp 8869 89
all 8870
imp 8871 89
imp 8872 89
all 8873
imp 8874 89
imp 8822 8875
imp 8876 89
imp 8818 8877
imp 8878 89
= 394 6720
imp 8880 89
all 8881
imp 8882 89
imp 8883 7300
all 8884
all 8885
all 8886
all 8887
all 8888
s 1485
* 8890 117
s 8891
= 524 8892
imp 8893 89
all 8894
imp 8895 89
* 1 8892
+ 8897 417
= 132 8898
imp 8899 89
all 8900
imp 8901 89
imp 8902 89
imp 8896 8903
imp 8904 89
* 8890 5
s 8906
= 394 8907
imp 8908 89
all 8909
imp 8910 89
* 1 8907
+ 8912 245
= 17 8913
imp 8914 89
all 8915
imp 8916 89
imp 8917 89
imp 8911 8918
imp 8919 89
imp 8920 89
imp 8905 8921
imp 8922 89
imp 8923 89
imp 8889 8924
imp 8925 89
imp 8926 89
imp 393 8927
imp 8928 89
imp 8929 89
imp 377 8930
imp 8931 89
imp 8932 89
all 8933
imp 8934 89
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
all 8939
imp 8940 89
imp 8941 89
all 8942
imp 8943 89
imp 8944 902
imp 8945 89
imp 8946 89
imp 8879 8947
imp 8948 89
imp 8949 89
all 8950
imp 8951 89
imp 8952 89
all 8953
imp 8954 89
imp 8955 89
all 8956
imp 8957 89
= 245 8
imp 8959 89
imp 8958 8960
imp 8961 89
imp 8962 89
imp 8813 8963
imp 8964 89
imp 8965 89
all 8966
imp 8967 89
imp 8968 89
all 8969
s 5459
* 8971 5
s 8972
= 524 8973
imp 8974 89
all 8975
imp 8976 89
* 1 8973
+ 8978 417
= 17 8979
imp 8980 89
all 8981
imp 8982 89
imp 8983 89
imp 8977 8984
imp 8985 89
= 7 5428
imp 8987 89
all 8988
imp 8989 89
+ 997 1
= 8991 417
imp 8992 89
all 8993
imp 8994 89
imp 8995 609
= 611 630
imp 8997 89
all 8998
imp 8999 89
= 616 804
= 174 7269
imp 9002 89
all 9003
imp 9004 89
imp 9005 654
all 9006
all 9007
s 6721
= 394 9009
imp 9010 89
all 9011
imp 9012 89
* 1 9009
+ 9014 245
= 17 9015
imp 9016 89
all 9017
imp 9018 89
imp 9019 89
imp 9013 9020
imp 9021 89
imp 9022 89
imp 9008 9023
imp 9024 89
imp 9025 89
imp 629 9026
imp 9027 89
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
all 9032
imp 9033 89
imp 9034 761
imp 9035 89
imp 9036 89
imp 9001 9037
imp 9038 89
imp 9039 89
all 9040
imp 9041 89
imp 9042 89
all 9043
imp 9044 89
imp 9045 89
all 9046
imp 9047 89
imp 9048 89
all 9049
imp 9050 89
imp 9000 9051
imp 9052 89
imp 8996 9053
imp 9054 89
imp 8232 902
imp 9056 89
imp 9057 89
imp 9055 9058
imp 9059 89
imp 9060 89
all 9061
imp 9062 89
imp 9063 89
all 9064
imp 9065 89
imp 9066 89
all 9067
imp 9068 89
imp 9069 935
imp 9070 89
imp 9071 89
imp 341 9072
imp 9073 89
imp 9074 89
all 9075
imp 9076 89
imp 9077 89
all 9078
imp 9079 89
imp 8990 9080
all 9081
imp 9082 89
imp 8986 9083
imp 9084 89
imp 9085 89
imp 393 9086
imp 9087 89
imp 9088 89
all 9089
imp 9090 89
imp 9091 89
all 9092
imp 9093 89
s 5428
* 9095 5
s 9096
= 416 9097
imp 9098 89
all 9099
imp 9100 89
* 1 9097
+ 9102 117
= 17 9103
imp 9104 89
all 9105
imp 9106 89
imp 9107 89
imp 9101 9108
imp 9109 89
= 7 8623
imp 9111 89
all 9112
imp 9113 89
+ 1485 1
= 9115 417
imp 9116 89
all 9117
imp 9118 89
imp 9119 609
= 611 1484
imp 9121 89
all 9122
imp 9123 89
= 616 1046
= 174 7570
imp 9126 89
all 9127
imp 9128 89
imp 9129 654
all 9130
all 9131
s 7160
= 394 9133
imp 9134 89
all 9135
imp 9136 89
* 1 9133
+ 9138 245
= 17 9139
imp 9140 89
all 9141
imp 9142 89
imp 9143 89
imp 9137 9144
imp 9145 89
imp 9146 89
imp 9132 9147
imp 9148 89
imp 9149 89
imp 629 9150
imp 9151 89
imp 9152 89
all 9153
imp 9154 89
imp 9155 89
all 9156
imp 9157 89
imp 9158 761
imp 9159 89
imp 9160 89
imp 9125 9161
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
imp 9172 89
all 9173
imp 9174 89
imp 9124 9175
imp 9176 89
imp 9120 9177
imp 9178 89
= 174 8176
imp 9180 89
all 9181
imp 9182 89
= 7 8176
imp 9184 89
all 9185
imp 9186 89
imp 9187 89
imp 9183 9188
imp 9189 89
* 8705 5
+ 803 9191
* 8705 1
+ 117 9193
= 9192 9194
imp 9195 89
all 9196
imp 9197 89
imp 9198 89
all 9199
imp 9200 89
+ 819 9191
+ 17 9193
= 9202 9203
imp 9204 89
all 9205
imp 9206 89
imp 9207 89
all 9208
imp 9209 89
imp 9210 89
imp 9201 9211
imp 9212 89
imp 9213 89
imp 9190 9214
imp 9215 89
imp 464 9216
imp 449 9217
imp 433 9218
imp 415 9219
imp 786 9220
all 9221
all 9222
all 9223
all 9224
all 9225
imp 9226 880
imp 9227 89
imp 9228 89
imp 393 9229
imp 9230 89
imp 9231 89
imp 377 9232
imp 9233 89
imp 9234 89
all 9235
imp 9236 89
imp 9237 89
all 9238
imp 9239 89
imp 9240 89
all 9241
imp 9242 89
imp 9243 89
all 9244
imp 9245 89
imp 9246 902
imp 9247 89
imp 9248 89
imp 9179 9249
imp 9250 89
imp 9251 89
all 9252
imp 9253 89
imp 9254 89
all 9255
imp 9256 89
imp 9257 89
all 9258
imp 9259 89
imp 9260 935
imp 9261 89
imp 9262 89
imp 341 9263
imp 9264 89
imp 9265 89
all 9266
imp 9267 89
imp 9268 89
all 9269
imp 9270 89
imp 9114 9271
all 9272
imp 9273 89
imp 9110 9274
imp 9275 89
imp 9276 89
imp 393 9277
imp 9278 89
imp 9279 89
all 9280
imp 9281 89
imp 9282 89
all 9283
imp 9284 89
s 1435
* 9286 5
s 9287
= 244 9288
imp 9289 89
all 9290
imp 9291 89
* 1 9288
+ 9293 132
= 17 9294
imp 9295 89
all 9296
imp 9297 89
imp 9298 89
imp 9292 9299
imp 9300 89
+ 805 1
= 9302 417
imp 9303 89
all 9304
imp 9305 89
imp 9306 609
= 611 804
imp 9308 89
all 9309
imp 9310 89
= 616 6719
= 174 8175
imp 9313 89
all 9314
imp 9315 89
imp 9316 654
all 9317
all 9318
s 7572
= 394 9320
imp 9321 89
all 9322
imp 9323 89
* 1 9320
+ 9325 245
= 17 9326
imp 9327 89
all 9328
imp 9329 89
imp 9330 89
imp 9324 9331
imp 9332 89
imp 9333 89
imp 9319 9334
imp 9335 89
imp 9336 89
imp 629 9337
imp 9338 89
imp 9339 89
all 9340
imp 9341 89
imp 9342 89
all 9343
imp 9344 89
imp 9345 761
imp 9346 89
imp 9347 89
imp 9312 9348
imp 9349 89
imp 9350 89
all 9351
imp 9352 89
imp 9353 89
all 9354
imp 9355 89
imp 9356 89
all 9357
imp 9358 89
imp 9359 89
all 9360
imp 9361 89
imp 9311 9362
imp 9363 89
imp 9307 9364
imp 9365 89
= 174 8718
imp 9367 89
all 9368
imp 9369 89
= 7 8718
imp 9371 89
all 9372
imp 9373 89
imp 9374 89
imp 9370 9375
imp 9376 89
v n33
s 9378
* 9379 5
+ 803 9380
* 9379 1
+ 117 9382
= 9381 9383
imp 9384 89
all 9385
imp 9386 89
imp 9387 89
all 9388
imp 9389 89
+ 819 9380
+ 17 9382
= 9391 9392
imp 9393 89
all 9394
imp 9395 89
imp 9396 89
all 9397
imp 9398 89
imp 9399 89
imp 9390 9400
imp 9401 89
imp 9402 89
imp 9377 9403
imp 9404 89
imp 464 9405
imp 449 9406
imp 433 9407
imp 415 9408
imp 786 9409
all 9410
all 9411
all 9412
all 9413
all 9414
imp 9415 880
imp 9416 89
imp 9417 89
imp 393 9418
imp 9419 89
imp 9420 89
imp 377 9421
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
imp 9435 902
imp 9436 89
imp 9437 89
imp 9366 9438
imp 9439 89
imp 9440 89
all 9441
imp 9442 89
imp 9443 89
all 9444
imp 9445 89
imp 9446 89
all 9447
imp 9448 89
imp 9449 935
imp 9450 89
imp 9451 89
imp 341 9452
imp 9453 89
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
imp 4422 9460
all 9461
imp 9462 89
imp 9301 9463
imp 9464 89
imp 9465 89
imp 393 9466
imp 9467 89
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
all 9472
imp 9473 89
= 7754 659
imp 9475 89
all 9476
imp 9477 89
imp 9478 609
= 7754 658
imp 9480 89
all 9481
imp 9482 89
+ 1485 117
= 9484 1484
imp 7150 654
all 9486
all 9487
s 1047
* 9489 5
s 9490
= 244 9491
imp 9492 89
all 9493
imp 9494 89
* 1 9491
+ 9496 132
= 17 9497
imp 9498 89
all 9499
imp 9500 89
imp 9501 89
imp 9495 9502
imp 9503 89
imp 9504 89
imp 9488 9505
imp 9506 89
imp 9507 89
imp 629 9508
imp 9509 89
imp 9510 89
all 9511
imp 9512 89
imp 9513 89
all 9514
imp 9515 89
imp 9516 758
imp 9517 89
imp 9518 89
imp 7797 9519
imp 9520 89
imp 9521 89
imp 9485 9522
imp 9523 89
imp 9524 89
all 9525
imp 9526 89
imp 9527 89
all 9528
imp 9529 89
imp 9530 89
all 9531
imp 9532 89
imp 9533 89
all 9534
imp 9535 89
imp 9483 9536
imp 9537 89
imp 9479 9538
imp 9539 89
= 394 7159
imp 9541 89
all 9542
imp 9543 89
imp 9544 7601
all 9545
all 9546
all 9547
all 9548
all 9549
s 788
* 9551 117
s 9552
= 524 9553
imp 9554 89
all 9555
imp 9556 89
* 1 9553
+ 9558 417
= 132 9559
imp 9560 89
all 9561
imp 9562 89
imp 9563 89
imp 9557 9564
imp 9565 89
* 9551 5
s 9567
= 394 9568
imp 9569 89
all 9570
imp 9571 89
* 1 9568
+ 9573 245
= 17 9574
imp 9575 89
all 9576
imp 9577 89
imp 9578 89
imp 9572 9579
imp 9580 89
imp 9581 89
imp 9566 9582
imp 9583 89
imp 9584 89
imp 9550 9585
imp 9586 89
imp 9587 89
imp 393 9588
imp 9589 89
imp 9590 89
imp 377 9591
imp 9592 89
imp 9593 89
all 9594
imp 9595 89
imp 9596 89
all 9597
imp 9598 89
imp 9599 89
all 9600
imp 9601 89
imp 9602 89
all 9603
imp 9604 89
imp 9605 902
imp 9606 89
imp 9607 89
imp 9540 9608
imp 9609 89
imp 9610 89
all 9611
imp 9612 89
imp 9613 89
all 9614
imp 9615 89
imp 9616 89
all 9617
imp 9618 89
imp 9619 1384
imp 9620 89
imp 9621 89
imp 9474 9622
imp 9623 89
imp 9624 89
all 9625
imp 9626 89
imp 9627 89
all 9628
imp 9629 89
imp 9285 9630
imp 601 8799
all 9632
imp 9633 89
imp 597 9634
imp 9635 89
imp 9636 89
imp 393 9637
imp 9638 89
imp 9639 89
all 9640
imp 9641 89
imp 9642 89
all 9643
imp 9644 89
+ 1047 1
= 9646 417
imp 9647 89
all 9648
imp 9649 89
imp 9650 609
= 611 1046
imp 9652 89
all 9653
imp 9654 89
= 616 7158
= 174 8704
imp 9657 89
all 9658
imp 9659 89
imp 9660 654
all 9661
all 9662
s 7874
= 394 9664
imp 9665 89
all 9666
imp 9667 89
* 1 9664
+ 9669 245
= 17 9670
imp 9671 89
all 9672
imp 9673 89
imp 9674 89
imp 9668 9675
imp 9676 89
imp 9677 89
imp 9663 9678
imp 9679 89
imp 9680 89
imp 629 9681
imp 9682 89
imp 9683 89
all 9684
imp 9685 89
imp 9686 89
all 9687
imp 9688 89
imp 9689 761
imp 9690 89
imp 9691 89
imp 9656 9692
imp 9693 89
imp 9694 89
all 9695
imp 9696 89
imp 9697 89
all 9698
imp 9699 89
imp 9700 89
all 9701
imp 9702 89
imp 9703 89
all 9704
imp 9705 89
imp 9655 9706
imp 9707 89
imp 9651 9708
imp 9709 89
= 174 9379
imp 9711 89
all 9712
imp 9713 89
= 7 9379
imp 9715 89
all 9716
imp 9717 89
imp 9718 89
imp 9714 9719
imp 9720 89
v n34
s 9722
* 9723 5
+ 803 9724
* 9723 1
+ 117 9726
= 9725 9727
imp 9728 89
all 9729
imp 9730 89
imp 9731 89
all 9732
imp 9733 89
+ 819 9724
+ 17 9726
= 9735 9736
imp 9737 89
all 9738
imp 9739 89
imp 9740 89
all 9741
imp 9742 89
imp 9743 89
imp 9734 9744
imp 9745 89
imp 9746 89
imp 9721 9747
imp 9748 89
imp 464 9749
imp 449 9750
imp 433 9751
imp 415 9752
imp 786 9753
all 9754
all 9755
all 9756
all 9757
all 9758
imp 9759 880
imp 9760 89
imp 9761 89
imp 393 9762
imp 9763 89
imp 9764 89
imp 377 9765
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
imp 9779 902
imp 9780 89
imp 9781 89
imp 9710 9782
imp 9783 89
imp 9784 89
all 9785
imp 9786 89
imp 9787 89
all 9788
imp 9789 89
imp 9790 89
all 9791
imp 9792 89
imp 9793 935
imp 9794 89
imp 9795 89
imp 341 9796
imp 9797 89
imp 9798 89
all 9799
imp 9800 89
imp 9801 89
all 9802
imp 9803 89
imp 976 9804
all 9805
imp 9806 89
imp 972 9807
imp 9808 89
imp 9809 89
imp 393 9810
imp 9811 89
imp 9812 89
all 9813
imp 9814 89
imp 9815 89
all 9816
imp 9817 89
= 8057 424
imp 9819 89
all 9820
imp 9821 89
imp 9822 609
= 1163 1267
imp 9824 89
all 9825
imp 9826 89
= 1168 787
imp 8100 1241
imp 9829 89
imp 9830 89
imp 9828 9831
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
imp 9842 89
all 9843
imp 9844 89
imp 9827 9845
imp 9846 89
imp 9823 9847
imp 9848 89
imp 1266 7903
all 9850
all 9851
all 9852
all 9853
all 9854
imp 9855 1348
imp 9856 89
imp 9857 89
imp 393 9858
imp 9859 89
imp 9860 89
imp 377 9861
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
imp 9872 89
all 9873
imp 9874 89
imp 9875 902
imp 9876 89
imp 9877 89
imp 9849 9878
imp 9879 89
imp 9880 89
all 9881
imp 9882 89
imp 9883 89
all 9884
imp 9885 89
imp 9886 89
all 9887
imp 9888 89
imp 9889 1384
imp 9890 89
imp 9891 89
imp 9818 9892
imp 9893 89
imp 9894 89
all 9895
imp 9896 89
imp 9897 89
all 9898
imp 9899 89
imp 9645 9900
all 9901
imp 782 9438
imp 9903 89
imp 9904 89
all 9905
imp 9906 89
imp 9907 89
all 9908
imp 9909 89
imp 9910 89
all 9911
imp 9912 89
imp 9913 935
imp 9914 89
imp 9915 89
imp 341 9916
imp 9917 89
imp 9918 89
all 9919
imp 9920 89
imp 9921 89
all 9922
imp 9923 89
imp 601 9924
all 9925
imp 9926 89
imp 597 9927
imp 9928 89
imp 9929 89
imp 393 9930
imp 9931 89
imp 9932 89
all 9933
imp 9934 89
imp 9935 89
all 9936
imp 9937 89
= 174 9723
imp 9939 89
all 9940
imp 9941 89
= 7 9723
imp 9943 89
all 9944
imp 9945 89
imp 9946 89
imp 9942 9947
imp 9948 89
v n35
s 9950
* 9951 5
+ 803 9952
* 9951 1
+ 117 9954
= 9953 9955
imp 9956 89
all 9957
imp 9958 89
imp 9959 89
all 9960
imp 9961 89
+ 819 9952
+ 17 9954
= 9963 9964
imp 9965 89
all 9966
imp 9967 89
imp 9968 89
all 9969
imp 9970 89
imp 9971 89
imp 9962 9972
imp 9973 89
imp 9974 89
imp 9949 9975
imp 9976 89
imp 464 9977
imp 449 9978
imp 433 9979
imp 415 9980
imp 786 9981
all 9982
all 9983
all 9984
all 9985
all 9986
imp 9987 880
imp 9988 89
imp 9989 89
imp 393 9990
imp 9991 89
imp 9992 89
imp 377 9993
imp 9994 89
imp 9995 89
all 9996
imp 9997 89
imp 9998 89
all 9999
imp 10000 89
imp 10001 89
all 10002
imp 10003 89
imp 10004 89
all 10005
imp 10006 89
imp 10007 902
imp 10008 89
imp 10009 89
imp 1045 10010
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
imp 10021 935
imp 10022 89
imp 10023 89
imp 341 10024
imp 10025 89
imp 10026 89
all 10027
imp 10028 89
imp 10029 89
all 10030
imp 10031 89
imp 976 10032
all 10033
imp 10034 89
imp 972 10035
imp 10036 89
imp 10037 89
imp 393 10038
imp 10039 89
imp 10040 89
all 10041
imp 10042 89
imp 10043 89
all 10044
imp 10045 89
imp 1266 8206
all 10047
all 10048
all 10049
all 10050
all 10051
imp 10052 1348
imp 10053 89
imp 10054 89
imp 393 10055
imp 10056 89
imp 10057 89
imp 377 10058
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
imp 10069 89
all 10070
imp 10071 89
imp 10072 902
imp 10073 89
imp 10074 89
imp 1262 10075
imp 10076 89
imp 10077 89
all 10078
imp 10079 89
imp 10080 89
all 10081
imp 10082 89
imp 10083 89
all 10084
imp 10085 89
imp 10086 1384
imp 10087 89
imp 10088 89
imp 10046 10089
imp 10090 89
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
all 10095
imp 10096 89
imp 9938 10097
all 10098
all 10099
spec 1399 602 6095
spec 10100 845 10101
spec 9902 846 10102
spec 9631 117 10103
mp 9094 10104 6095
+ 690 1178
* 1177 1
+ 845 10107
= 10106 10108
imp 10109 89
all 10110
imp 10111 89
imp 10112 89
all 10113
imp 10114 89
+ 479 2988
+ 602 6342
= 10116 10117
imp 10118 89
all 10119
imp 10120 89
imp 10121 89
all 10122
imp 10123 89
+ 406 5010
+ 10125 2988
= 10126 10117
imp 10127 89
all 10128
imp 10129 89
imp 10130 89
all 10131
imp 10132 89
+ 10125 6342
= 10116 10134
imp 10135 89
all 10136
imp 10137 89
imp 10138 89
all 10139
imp 10140 89
+ 465 1436
* 478 406
+ 845 10143
+ 10144 2661
= 10142 10145
imp 10146 89
all 10147
imp 10148 89
imp 10149 89
all 10150
imp 10151 89
+ 10144 1436
= 10153 2671
imp 10154 89
all 10155
imp 10156 89
imp 10157 89
all 10158
imp 10159 89
= 10142 2671
imp 10161 89
all 10162
imp 10163 89
imp 10164 89
all 10165
imp 10166 89
imp 10160 10167
imp 10152 10168
+ 483 660
= 10170 5196
imp 10171 89
all 10172
imp 10173 89
imp 10174 89
all 10175
imp 10176 89
+ 117 660
= 10178 5205
imp 10179 89
all 10180
imp 10181 89
imp 10182 89
all 10183
imp 10184 89
= 10170 5205
imp 10186 89
all 10187
imp 10188 89
imp 10189 89
all 10190
imp 10191 89
imp 10185 10192
imp 10177 10193
all 10194
+ 424 3858
+ 132 4239
= 10197 4428
imp 10198 89
all 10199
imp 10200 89
imp 10201 89
all 10202
imp 10203 89
+ 117 4239
= 10205 4437
imp 10206 89
all 10207
imp 10208 89
imp 10209 89
all 10210
imp 10211 89
= 10197 4437
imp 10213 89
all 10214
imp 10215 89
imp 10216 89
all 10217
imp 10218 89
imp 10212 10219
imp 10204 10220
all 10221
all 10222
spec 4723 977 6095
spec 10223 602 10224
spec 10195 10196 10225
spec 10169 406 10226
+ 245 3858
+ 417 4015
+ 1 4015
= 10229 10230
= 417 1
= 18 1
+ 399 5
= 10234 1
+ 424 0
add0 424
law 10237
+ 399 1
= 10234 10239
= 978 977
imp 10241 89
all 10242
imp 10243 89
= 6979 1177
imp 10245 89
all 10246
imp 10247 89
imp 9619 196
imp 10248 10249
= 7082 17
imp 10251 89
all 10252
imp 10253 89
= 8057 245
imp 10255 89
all 10256
imp 10257 89
imp 10258 609
= 5104 1267
imp 10260 89
all 10261
imp 10262 89
= 5109 787
imp 8100 5161
imp 10265 89
imp 10266 89
imp 10264 10267
imp 10268 89
imp 10269 89
all 10270
imp 10271 89
imp 10272 89
all 10273
imp 10274 89
imp 10275 89
all 10276
imp 10277 89
imp 10278 89
all 10279
imp 10280 89
imp 10263 10281
imp 10282 89
imp 10259 10283
imp 10284 89
imp 3905 7903
all 10286
all 10287
all 10288
all 10289
all 10290
imp 10291 4804
imp 10292 89
imp 10293 89
imp 393 10294
imp 10295 89
imp 10296 89
imp 377 10297
imp 10298 89
imp 10299 89
all 10300
imp 10301 89
imp 10302 89
all 10303
imp 10304 89
imp 10305 89
all 10306
imp 10307 89
imp 10308 89
all 10309
imp 10310 89
imp 10311 902
imp 10312 89
imp 10313 89
imp 10285 10314
imp 10315 89
imp 10316 89
all 10317
imp 10318 89
imp 10319 89
all 10320
imp 10321 89
imp 10322 89
all 10323
imp 10324 89
imp 10325 196
imp 10254 10326
all 10327
imp 3905 8206
all 10329
all 10330
all 10331
all 10332
all 10333
imp 10334 4804
imp 10335 89
imp 10336 89
imp 393 10337
imp 10338 89
imp 10339 89
imp 377 10340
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
imp 10351 89
all 10352
imp 10353 89
imp 10354 902
imp 10355 89
imp 10356 89
imp 5182 10357
imp 10358 89
imp 10359 89
all 10360
imp 10361 89
imp 10362 89
all 10363
imp 10364 89
imp 10365 89
all 10366
imp 10367 89
imp 10368 196
imp 2345 10369
all 10370
all 10371
spec 5267 479 6095
spec 10372 690 10373
spec 10328 691 10374
spec 10250 1 10375
spec 97 691 6095
mp 10244 10376 10377
mp 8958 10378 6095
refl 1163
law 10380
subst 10240 1 0 10379 10381
subst 10235 10236 424 10238 10382
= 18 13
= 1417 8625
imp 10385 89
all 10386
imp 10387 89
+ 8630 845
= 17 10389
imp 10390 89
all 10391
imp 10392 89
imp 10393 89
imp 10388 10394
imp 10395 89
imp 10396 8802
imp 10397 89
imp 10398 89
imp 393 10399
imp 10400 89
imp 10401 89
all 10402
imp 10403 89
imp 10404 89
all 10405
imp 10406 89
= 394 9288
imp 10408 89
all 10409
imp 10410 89
+ 9293 245
= 17 10412
imp 10413 89
all 10414
imp 10415 89
imp 10416 89
imp 10411 10417
imp 10418 89
imp 10419 9463
imp 10420 89
imp 10421 89
imp 393 10422
imp 10423 89
imp 10424 89
all 10425
imp 10426 89
imp 10427 89
all 10428
imp 10429 89
= 416 9288
imp 10431 89
all 10432
imp 10433 89
+ 9293 117
= 17 10435
imp 10436 89
all 10437
imp 10438 89
imp 10439 89
imp 10434 10440
imp 10441 89
imp 10442 9463
imp 10443 89
imp 10444 89
imp 393 10445
imp 10446 89
imp 10447 89
all 10448
imp 10449 89
imp 10450 89
all 10451
imp 10452 89
imp 10453 3813
imp 10430 10454
s 659
* 10456 5
s 10457
= 244 10458
imp 10459 89
all 10460
imp 10461 89
* 1 10458
+ 10463 132
= 17 10464
imp 10465 89
all 10466
imp 10467 89
imp 10468 89
imp 10462 10469
imp 10470 89
imp 1276 9804
all 10472
imp 10473 89
imp 10471 10474
imp 10475 89
imp 10476 89
imp 393 10477
imp 10478 89
imp 10479 89
all 10480
imp 10481 89
imp 10482 89
all 10483
imp 10484 89
= 416 10458
imp 10486 89
all 10487
imp 10488 89
+ 10463 117
= 17 10490
imp 10491 89
all 10492
imp 10493 89
imp 10494 89
imp 10489 10495
imp 10496 89
imp 10497 10474
imp 10498 89
imp 10499 89
imp 393 10500
imp 10501 89
imp 10502 89
all 10503
imp 10504 89
imp 10505 89
all 10506
imp 10507 89
imp 10508 109
imp 10485 10509
all 10510
+ 1060 1
= 10512 417
imp 10513 89
all 10514
imp 10515 89
imp 10516 609
= 611 1059
imp 10518 89
all 10519
imp 10520 89
= 616 7269
= 174 8717
imp 10523 89
all 10524
imp 10525 89
imp 10526 654
all 10527
all 10528
s 8177
= 394 10530
imp 10531 89
all 10532
imp 10533 89
* 1 10530
+ 10535 245
= 17 10536
imp 10537 89
all 10538
imp 10539 89
imp 10540 89
imp 10534 10541
imp 10542 89
imp 10543 89
imp 10529 10544
imp 10545 89
imp 10546 89
imp 629 10547
imp 10548 89
imp 10549 89
all 10550
imp 10551 89
imp 10552 89
all 10553
imp 10554 89
imp 10555 761
imp 10556 89
imp 10557 89
imp 10522 10558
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
imp 10521 10572
imp 10573 89
imp 10517 10574
imp 10575 89
imp 10576 10010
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
imp 10587 935
imp 10588 89
imp 10589 89
imp 341 10590
imp 10591 89
imp 10592 89
all 10593
imp 10594 89
imp 10595 89
all 10596
imp 10597 89
imp 4220 10598
all 10599
imp 10600 89
imp 2172 10601
imp 10602 89
imp 10603 89
imp 393 10604
imp 10605 89
imp 10606 89
all 10607
imp 10608 89
imp 10609 89
all 10610
imp 10611 89
imp 2134 10601
imp 10613 89
imp 10614 89
imp 393 10615
imp 10616 89
imp 10617 89
all 10618
imp 10619 89
imp 10620 89
all 10621
imp 10622 89
imp 10623 109
imp 10612 10624
all 10625
all 10626
= 174 9951
imp 10628 89
all 10629
imp 10630 89
= 7 9951
imp 10632 89
all 10633
imp 10634 89
imp 10635 89
imp 10631 10636
imp 10637 89
v n36
s 10639
* 10640 5
+ 803 10641
* 10640 1
+ 117 10643
= 10642 10644
imp 10645 89
all 10646
imp 10647 89
imp 10648 89
all 10649
imp 10650 89
+ 819 10641
+ 17 10643
= 10652 10653
imp 10654 89
all 10655
imp 10656 89
imp 10657 89
all 10658
imp 10659 89
imp 10660 89
imp 10651 10661
imp 10662 89
imp 10663 89
imp 10638 10664
imp 10665 89
imp 464 10666
imp 449 10667
imp 433 10668
imp 415 10669
imp 786 10670
all 10671
all 10672
all 10673
all 10674
all 10675
imp 10676 880
imp 10677 89
imp 10678 89
imp 393 10679
imp 10680 89
imp 10681 89
imp 377 10682
imp 10683 89
imp 10684 89
all 10685
imp 10686 89
imp 10687 89
all 10688
imp 10689 89
imp 10690 89
all 10691
imp 10692 89
imp 10693 89
all 10694
imp 10695 89
imp 10696 902
imp 10697 89
imp 10698 89
imp 4286 10699
imp 10700 89
imp 10701 89
all 10702
imp 10703 89
imp 10704 89
all 10705
imp 10706 89
imp 10707 89
all 10708
imp 10709 89
imp 10710 935
imp 10711 89
imp 10712 89
imp 341 10713
imp 10714 89
imp 10715 89
all 10716
imp 10717 89
imp 10718 89
all 10719
imp 10720 89
imp 4220 10721
all 10722
imp 10723 89
imp 2172 10724
imp 10725 89
imp 10726 89
imp 393 10727
imp 10728 89
imp 10729 89
all 10730
imp 10731 89
imp 10732 89
all 10733
imp 10734 89
imp 2134 10724
imp 10736 89
imp 10737 89
imp 393 10738
imp 10739 89
imp 10740 89
all 10741
imp 10742 89
imp 10743 89
all 10744
imp 10745 89
imp 10746 109
imp 10735 10747
all 10748
all 10749
all 10750
spec 5097 479 6095
spec 10751 690 10752
spec 10627 691 10753
spec 10511 5 10754
spec 10455 424 10755
mp 8813 10756 6095
mp 10407 10757 6095
refl 8
law 10759
subst 10384 5 424 10758 10760
subst 10233 1163 424 10383 10761
subst 10232 8 424 10762 6095
refl 10228
law 10764
subst 10231 245 424 10763 10765
+ 17 1436
+ 399 10143
+ 10768 2661
= 10767 10769
imp 10770 89
all 10771
imp 10772 89
imp 10773 89
all 10774
imp 10775 89
refl 602
law 10777
= 2970 8625
imp 10779 89
all 10780
imp 10781 89
+ 8630 406
= 17 10783
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
imp 10782 10788
imp 10789 89
imp 8774 2782
imp 10791 89
imp 10792 89
imp 8703 10793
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
imp 10804 935
imp 10805 89
imp 10806 89
imp 341 10807
imp 10808 89
imp 10809 89
all 10810
imp 10811 89
imp 10812 89
all 10813
imp 10814 89
imp 5190 10815
all 10816
imp 10817 89
imp 10790 10818
imp 10819 89
imp 10820 89
imp 393 10821
imp 10822 89
imp 10823 89
all 10824
imp 10825 89
imp 10826 89
all 10827
imp 10828 89
s 8623
* 10830 5
s 10831
= 1157 10832
imp 10833 89
all 10834
imp 10835 89
* 1 10832
+ 10837 399
= 17 10838
imp 10839 89
all 10840
imp 10841 89
imp 10842 89
imp 10836 10843
imp 10844 89
= 7 9286
imp 10846 89
all 10847
imp 10848 89
imp 10849 8799
all 10850
imp 10851 89
imp 10845 10852
imp 10853 89
imp 10854 89
imp 393 10855
imp 10856 89
imp 10857 89
all 10858
imp 10859 89
imp 10860 89
all 10861
imp 10862 89
= 6979 10832
imp 10864 89
all 10865
imp 10866 89
+ 10837 465
= 17 10868
imp 10869 89
all 10870
imp 10871 89
imp 10872 89
imp 10867 10873
imp 10874 89
+ 9551 1
= 10876 417
imp 10877 89
all 10878
imp 10879 89
imp 10880 609
= 611 788
imp 10882 89
all 10883
imp 10884 89
= 616 1060
imp 8167 654
all 10887
all 10888
s 7270
* 10890 5
s 10891
= 394 10892
imp 10893 89
all 10894
imp 10895 89
* 1 10892
+ 10897 245
= 17 10898
imp 10899 89
all 10900
imp 10901 89
imp 10902 89
imp 10896 10903
imp 10904 89
imp 10905 89
imp 10889 10906
imp 10907 89
imp 10908 89
imp 629 10909
imp 10910 89
imp 10911 89
all 10912
imp 10913 89
imp 10914 89
all 10915
imp 10916 89
imp 10917 761
imp 10918 89
imp 10919 89
imp 10886 10920
imp 10921 89
imp 10922 89
all 10923
imp 10924 89
imp 10925 89
all 10926
imp 10927 89
imp 10928 89
all 10929
imp 10930 89
imp 10931 89
all 10932
imp 10933 89
imp 10885 10934
imp 10935 89
imp 10881 10936
imp 10937 89
imp 10938 8777
imp 10939 89
imp 10940 89
all 10941
imp 10942 89
imp 10943 89
all 10944
imp 10945 89
imp 10946 89
all 10947
imp 10948 89
imp 10949 935
imp 10950 89
imp 10951 89
imp 341 10952
imp 10953 89
imp 10954 89
all 10955
imp 10956 89
imp 10957 89
all 10958
imp 10959 89
imp 10849 10960
all 10961
imp 10962 89
imp 10875 10963
imp 10964 89
imp 10965 89
imp 393 10966
imp 10967 89
imp 10968 89
all 10969
imp 10970 89
imp 10971 89
all 10972
imp 10973 89
s 9286
* 10975 5
s 10976
= 7082 10977
imp 10978 89
all 10979
imp 10980 89
* 1 10977
+ 10982 483
= 17 10983
imp 10984 89
all 10985
imp 10986 89
imp 10987 89
imp 10981 10988
imp 10989 89
= 7 10456
imp 10991 89
all 10992
imp 10993 89
+ 8828 1
= 10995 417
imp 10996 89
all 10997
imp 10998 89
imp 10999 609
= 611 805
imp 11001 89
all 11002
imp 11003 89
= 616 6720
imp 9183 654
all 11006
all 11007
s 7571
* 11009 5
s 11010
= 394 11011
imp 11012 89
all 11013
imp 11014 89
* 1 11011
+ 11016 245
= 17 11017
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
imp 11015 11022
imp 11023 89
imp 11024 89
imp 11008 11025
imp 11026 89
imp 11027 89
imp 629 11028
imp 11029 89
imp 11030 89
all 11031
imp 11032 89
imp 11033 89
all 11034
imp 11035 89
imp 11036 761
imp 11037 89
imp 11038 89
imp 11005 11039
imp 11040 89
imp 11041 89
all 11042
imp 11043 89
imp 11044 89
all 11045
imp 11046 89
imp 11047 89
all 11048
imp 11049 89
imp 11050 89
all 11051
imp 11052 89
imp 11004 11053
imp 11054 89
imp 11000 11055
imp 11056 89
imp 11057 9438
imp 11058 89
imp 11059 89
all 11060
imp 11061 89
imp 11062 89
all 11063
imp 11064 89
imp 11065 89
all 11066
imp 11067 89
imp 11068 935
imp 11069 89
imp 11070 89
imp 341 11071
imp 11072 89
imp 11073 89
all 11074
imp 11075 89
imp 11076 89
all 11077
imp 11078 89
imp 10994 11079
all 11080
imp 11081 89
imp 10990 11082
imp 11083 89
imp 11084 89
imp 393 11085
imp 11086 89
imp 11087 89
all 11088
imp 11089 89
imp 11090 89
all 11091
imp 11092 89
= 2970 10977
imp 11094 89
all 11095
imp 11096 89
+ 10982 406
= 17 11098
imp 11099 89
all 11100
imp 11101 89
imp 11102 89
imp 11097 11103
imp 11104 89
imp 10994 9460
all 11106
imp 11107 89
imp 11105 11108
imp 11109 89
imp 11110 89
imp 393 11111
imp 11112 89
imp 11113 89
all 11114
imp 11115 89
imp 11116 89
all 11117
imp 11118 89
imp 9435 2782
imp 11120 89
imp 11121 89
imp 9366 11122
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
imp 11133 935
imp 11134 89
imp 11135 89
imp 341 11136
imp 11137 89
imp 11138 89
all 11139
imp 11140 89
imp 11141 89
all 11142
imp 11143 89
imp 4422 11144
all 11145
imp 11146 89
imp 10442 11147
imp 11148 89
imp 11149 89
imp 393 11150
imp 11151 89
imp 11152 89
all 11153
imp 11154 89
imp 11155 89
all 11156
imp 11157 89
+ 399 5623
+ 11159 2661
= 10142 11160
imp 11161 89
all 11162
imp 11163 89
imp 11164 89
all 11165
imp 11166 89
imp 11158 11167
imp 11119 11168
imp 11093 11169
s 10456
* 11171 5
s 11172
= 7452 11173
imp 11174 89
all 11175
imp 11176 89
* 1 11173
+ 11178 988
= 17 11179
imp 11180 89
all 11181
imp 11182 89
imp 11183 89
imp 11177 11184
imp 11185 89
s 1268
= 7 11187
imp 11188 89
all 11189
imp 11190 89
+ 9489 1
= 11192 417
imp 11193 89
all 11194
imp 11195 89
imp 11196 609
= 611 1047
imp 11198 89
all 11199
imp 11200 89
= 616 7159
imp 8709 654
all 11203
all 11204
s 7873
* 11206 5
s 11207
= 394 11208
imp 11209 89
all 11210
imp 11211 89
* 1 11208
+ 11213 245
= 17 11214
imp 11215 89
all 11216
imp 11217 89
imp 11218 89
imp 11212 11219
imp 11220 89
imp 11221 89
imp 11205 11222
imp 11223 89
imp 11224 89
imp 629 11225
imp 11226 89
imp 11227 89
all 11228
imp 11229 89
imp 11230 89
all 11231
imp 11232 89
imp 11233 761
imp 11234 89
imp 11235 89
imp 11202 11236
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
imp 11247 89
all 11248
imp 11249 89
imp 11201 11250
imp 11251 89
imp 11197 11252
imp 11253 89
imp 11254 9782
imp 11255 89
imp 11256 89
all 11257
imp 11258 89
imp 11259 89
all 11260
imp 11261 89
imp 11262 89
all 11263
imp 11264 89
imp 11265 935
imp 11266 89
imp 11267 89
imp 341 11268
imp 11269 89
imp 11270 89
all 11271
imp 11272 89
imp 11273 89
all 11274
imp 11275 89
imp 11191 11276
all 11277
imp 11278 89
imp 11186 11279
imp 11280 89
imp 11281 89
imp 393 11282
imp 11283 89
imp 11284 89
all 11285
imp 11286 89
imp 11287 89
all 11288
imp 11289 89
= 244 11173
imp 11291 89
all 11292
imp 11293 89
+ 11178 132
= 17 11295
imp 11296 89
all 11297
imp 11298 89
imp 11299 89
imp 11294 11300
imp 11301 89
imp 11191 9804
all 11303
imp 11304 89
imp 11302 11305
imp 11306 89
imp 11307 89
imp 393 11308
imp 11309 89
imp 11310 89
all 11311
imp 11312 89
imp 11313 89
all 11314
imp 11315 89
imp 9779 2782
imp 11317 89
imp 11318 89
imp 9710 11319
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
imp 11330 935
imp 11331 89
imp 11332 89
imp 341 11333
imp 11334 89
imp 11335 89
all 11336
imp 11337 89
imp 11338 89
all 11339
imp 11340 89
imp 1276 11341
all 11342
imp 11343 89
imp 10497 11344
imp 11345 89
imp 11346 89
imp 393 11347
imp 11348 89
imp 11349 89
all 11350
imp 11351 89
imp 11352 89
all 11353
imp 11354 89
+ 5624 5195
= 10170 11356
imp 11357 89
all 11358
imp 11359 89
imp 11360 89
all 11361
imp 11362 89
imp 11355 11363
imp 11316 11364
imp 11290 11365
all 11366
s 11187
* 11368 5
s 11369
= 394 11370
imp 11371 89
all 11372
imp 11373 89
* 1 11370
+ 11375 245
= 17 11376
imp 11377 89
all 11378
imp 11379 89
imp 11380 89
imp 11374 11381
imp 11382 89
= 7 5677
imp 11384 89
all 11385
imp 11386 89
s 1060
+ 11388 1
= 11389 417
imp 11390 89
all 11391
imp 11392 89
imp 11393 609
= 611 1060
imp 11395 89
all 11396
imp 11397 89
= 616 7270
imp 9370 654
all 11400
all 11401
s 8176
* 11403 5
s 11404
= 394 11405
imp 11406 89
all 11407
imp 11408 89
* 1 11405
+ 11410 245
= 17 11411
imp 11412 89
all 11413
imp 11414 89
imp 11415 89
imp 11409 11416
imp 11417 89
imp 11418 89
imp 11402 11419
imp 11420 89
imp 11421 89
imp 629 11422
imp 11423 89
imp 11424 89
all 11425
imp 11426 89
imp 11427 89
all 11428
imp 11429 89
imp 11430 761
imp 11431 89
imp 11432 89
imp 11399 11433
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
imp 11444 89
all 11445
imp 11446 89
imp 11398 11447
imp 11448 89
imp 11394 11449
imp 11450 89
imp 11451 10010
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
imp 11462 935
imp 11463 89
imp 11464 89
imp 341 11465
imp 11466 89
imp 11467 89
all 11468
imp 11469 89
imp 11470 89
all 11471
imp 11472 89
imp 11387 11473
all 11474
imp 11475 89
imp 11383 11476
imp 11477 89
imp 11478 89
imp 393 11479
imp 11480 89
imp 11481 89
all 11482
imp 11483 89
imp 11484 89
all 11485
imp 11486 89
= 244 11370
imp 11488 89
all 11489
imp 11490 89
+ 11375 132
= 17 11492
imp 11493 89
all 11494
imp 11495 89
imp 11496 89
imp 11491 11497
imp 11498 89
imp 11387 10598
all 11500
imp 11501 89
imp 11499 11502
imp 11503 89
imp 11504 89
imp 393 11505
imp 11506 89
imp 11507 89
all 11508
imp 11509 89
imp 11510 89
all 11511
imp 11512 89
* 11187 5
s 11514
= 416 11515
imp 11516 89
all 11517
imp 11518 89
* 1 11515
+ 11520 117
= 17 11521
imp 11522 89
all 11523
imp 11524 89
imp 11525 89
imp 11519 11526
imp 11527 89
imp 10007 2782
imp 11529 89
imp 11530 89
imp 10576 11531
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
imp 11542 935
imp 11543 89
imp 11544 89
imp 341 11545
imp 11546 89
imp 11547 89
all 11548
imp 11549 89
imp 11550 89
all 11551
imp 11552 89
imp 3043 11553
all 11554
imp 11555 89
imp 11528 11556
imp 11557 89
imp 11558 89
imp 393 11559
imp 11560 89
imp 11561 89
all 11562
imp 11563 89
imp 11564 89
all 11565
imp 11566 89
+ 5624 4427
= 10197 11568
imp 11569 89
all 11570
imp 11571 89
imp 11572 89
all 11573
imp 11574 89
imp 11567 11575
imp 11513 11576
imp 11487 11577
all 11578
all 11579
s 6720
+ 11581 1
= 11582 417
imp 11583 89
all 11584
imp 11585 89
imp 11586 609
= 611 6720
imp 11588 89
all 11589
imp 11590 89
= 616 7571
imp 9714 654
all 11593
all 11594
s 8705
* 11596 5
s 11597
= 394 11598
imp 11599 89
all 11600
imp 11601 89
* 1 11598
+ 11603 245
= 17 11604
imp 11605 89
all 11606
imp 11607 89
imp 11608 89
imp 11602 11609
imp 11610 89
imp 11611 89
imp 11595 11612
imp 11613 89
imp 11614 89
imp 629 11615
imp 11616 89
imp 11617 89
all 11618
imp 11619 89
imp 11620 89
all 11621
imp 11622 89
imp 11623 761
imp 11624 89
imp 11625 89
imp 11592 11626
imp 11627 89
imp 11628 89
all 11629
imp 11630 89
imp 11631 89
all 11632
imp 11633 89
imp 11634 89
all 11635
imp 11636 89
imp 11637 89
all 11638
imp 11639 89
imp 11591 11640
imp 11641 89
imp 11587 11642
imp 11643 89
imp 11644 10699
imp 11645 89
imp 11646 89
all 11647
imp 11648 89
imp 11649 89
all 11650
imp 11651 89
imp 11652 89
all 11653
imp 11654 89
imp 11655 935
imp 11656 89
imp 11657 89
imp 341 11658
imp 11659 89
imp 11660 89
all 11661
imp 11662 89
imp 11663 89
all 11664
imp 11665 89
imp 5662 11666
all 11667
imp 11668 89
imp 5658 11669
imp 11670 89
imp 11671 89
imp 393 11672
imp 11673 89
imp 11674 89
all 11675
imp 11676 89
imp 11677 89
all 11678
imp 11679 89
+ 6720 1
= 11681 417
imp 11682 89
all 11683
imp 11684 89
imp 11685 609
= 611 6719
imp 11687 89
all 11688
imp 11689 89
= 616 7570
= 174 9378
imp 11692 89
all 11693
imp 11694 89
imp 11695 654
all 11696
all 11697
s 9191
= 394 11699
imp 11700 89
all 11701
imp 11702 89
* 1 11699
+ 11704 245
= 17 11705
imp 11706 89
all 11707
imp 11708 89
imp 11709 89
imp 11703 11710
imp 11711 89
imp 11712 89
imp 11698 11713
imp 11714 89
imp 11715 89
imp 629 11716
imp 11717 89
imp 11718 89
all 11719
imp 11720 89
imp 11721 89
all 11722
imp 11723 89
imp 11724 761
imp 11725 89
imp 11726 89
imp 11691 11727
imp 11728 89
imp 11729 89
all 11730
imp 11731 89
imp 11732 89
all 11733
imp 11734 89
imp 11735 89
all 11736
imp 11737 89
imp 11738 89
all 11739
imp 11740 89
imp 11690 11741
imp 11742 89
imp 11686 11743
imp 11744 89
imp 11745 10699
imp 11746 89
imp 11747 89
all 11748
imp 11749 89
imp 11750 89
all 11751
imp 11752 89
imp 11753 89
all 11754
imp 11755 89
imp 11756 935
imp 11757 89
imp 11758 89
imp 341 11759
imp 11760 89
imp 11761 89
all 11762
imp 11763 89
imp 11764 89
all 11765
imp 11766 89
imp 5662 11767
all 11768
imp 11769 89
imp 5773 11770
imp 11771 89
imp 11772 89
imp 393 11773
imp 11774 89
imp 11775 89
all 11776
imp 11777 89
imp 11778 89
all 11779
imp 11780 89
imp 10696 2782
imp 11782 89
imp 11783 89
imp 11745 11784
imp 11785 89
imp 11786 89
all 11787
imp 11788 89
imp 11789 89
all 11790
imp 11791 89
imp 11792 89
all 11793
imp 11794 89
imp 11795 935
imp 11796 89
imp 11797 89
imp 341 11798
imp 11799 89
imp 11800 89
all 11801
imp 11802 89
imp 11803 89
all 11804
imp 11805 89
imp 976 11806
all 11807
imp 11808 89
imp 740 11809
imp 11810 89
imp 11811 89
imp 393 11812
imp 11813 89
imp 11814 89
all 11815
imp 11816 89
imp 11817 89
all 11818
imp 11819 89
+ 132 998
+ 5624 1281
= 11821 11822
imp 11823 89
all 11824
imp 11825 89
imp 11826 89
all 11827
imp 11828 89
imp 11820 11829
imp 11781 11830
imp 11680 11831
all 11832
all 11833
all 11834
= 174 10640
imp 11836 89
all 11837
imp 11838 89
= 7 10640
imp 11840 89
all 11841
imp 11842 89
imp 11843 89
imp 11839 11844
imp 11845 89
v n37
s 11847
* 11848 5
+ 803 11849
* 11848 1
+ 117 11851
= 11850 11852
imp 11853 89
all 11854
imp 11855 89
imp 11856 89
all 11857
imp 11858 89
+ 819 11849
+ 17 11851
= 11860 11861
imp 11862 89
all 11863
imp 11864 89
imp 11865 89
all 11866
imp 11867 89
imp 11868 89
imp 11859 11869
imp 11870 89
imp 11871 89
imp 11846 11872
imp 11873 89
imp 464 11874
imp 449 11875
imp 433 11876
imp 415 11877
imp 786 11878
all 11879
all 11880
all 11881
all 11882
all 11883
imp 11884 880
imp 11885 89
imp 11886 89
imp 393 11887
imp 11888 89
imp 11889 89
imp 377 11890
imp 11891 89
imp 11892 89
all 11893
imp 11894 89
imp 11895 89
all 11896
imp 11897 89
imp 11898 89
all 11899
imp 11900 89
imp 11901 89
all 11902
imp 11903 89
imp 11904 902
imp 11905 89
imp 11906 89
imp 5725 11907
imp 11908 89
imp 11909 89
all 11910
imp 11911 89
imp 11912 89
all 11913
imp 11914 89
imp 11915 89
all 11916
imp 11917 89
imp 11918 935
imp 11919 89
imp 11920 89
imp 341 11921
imp 11922 89
imp 11923 89
all 11924
imp 11925 89
imp 11926 89
all 11927
imp 11928 89
imp 5662 11929
all 11930
imp 11931 89
imp 5658 11932
imp 11933 89
imp 11934 89
imp 393 11935
imp 11936 89
imp 11937 89
all 11938
imp 11939 89
imp 11940 89
all 11941
imp 11942 89
imp 1045 11907
imp 11944 89
imp 11945 89
all 11946
imp 11947 89
imp 11948 89
all 11949
imp 11950 89
imp 11951 89
all 11952
imp 11953 89
imp 11954 935
imp 11955 89
imp 11956 89
imp 341 11957
imp 11958 89
imp 11959 89
all 11960
imp 11961 89
imp 11962 89
all 11963
imp 11964 89
imp 5662 11965
all 11966
imp 11967 89
imp 5773 11968
imp 11969 89
imp 11970 89
imp 393 11971
imp 11972 89
imp 11973 89
all 11974
imp 11975 89
imp 11976 89
all 11977
imp 11978 89
imp 11904 2782
imp 11980 89
imp 11981 89
imp 1045 11982
imp 11983 89
imp 11984 89
all 11985
imp 11986 89
imp 11987 89
all 11988
imp 11989 89
imp 11990 89
all 11991
imp 11992 89
imp 11993 935
imp 11994 89
imp 11995 89
imp 341 11996
imp 11997 89
imp 11998 89
all 11999
imp 12000 89
imp 12001 89
all 12002
imp 12003 89
imp 976 12004
all 12005
imp 12006 89
imp 740 12007
imp 12008 89
imp 12009 89
imp 393 12010
imp 12011 89
imp 12012 89
all 12013
imp 12014 89
imp 12015 89
all 12016
imp 12017 89
+ 132 3047
+ 5624 3049
= 12019 12020
imp 12021 89
all 12022
imp 12023 89
imp 12024 89
all 12025
imp 12026 89
imp 12018 12027
imp 11979 12028
imp 11943 12029
all 12030
all 12031
all 12032
all 12033
spec 5806 479 6095
spec 12034 690 12035
spec 11835 691 12036
spec 11580 602 12037
spec 11367 245 12038
spec 11170 417 12039
mp 10974 12040 6095
mp 10863 12041 6095
mp 10829 12042 6095
subst 10776 602 602 10778 12043
subst 10167 10228 10196 10766 12044
mp 10141 10227 12045
* 478 132
+ 245 12047
+ 12048 2988
= 12049 10117
imp 12050 89
all 12051
imp 12052 89
imp 12053 89
all 12054
imp 12055 89
+ 12048 6342
= 10126 12057
imp 12058 89
all 12059
imp 12060 89
imp 12061 89
all 12062
imp 12063 89
* 478 245
+ 417 12065
+ 12066 2661
= 10153 12067
imp 12068 89
all 12069
imp 12070 89
imp 12071 89
all 12072
imp 12073 89
+ 12066 1436
= 12075 2671
imp 12076 89
all 12077
imp 12078 89
imp 12079 89
all 12080
imp 12081 89
imp 12082 10160
imp 12074 12083
* 478 845
+ 602 12085
+ 12086 660
= 12087 5196
imp 12088 89
all 12089
imp 12090 89
imp 12091 89
all 12092
imp 12093 89
= 12087 5205
imp 12095 89
all 12096
imp 12097 89
imp 12098 89
all 12099
imp 12100 89
imp 10185 12101
imp 12094 12102
all 12103
spec 10223 10196 10224
spec 12104 5624 12105
spec 12084 406 12106
+ 5010 2988
+ 12047 6342
= 12108 12109
imp 12110 89
all 12111
imp 12112 89
imp 12113 89
all 12114
imp 12115 89
+ 406 2988
+ 245 6342
= 12117 12118
imp 12119 89
all 12120
imp 12121 89
imp 12122 89
all 12123
imp 12124 89
+ 845 1436
+ 417 2661
= 12126 12127
imp 12128 89
all 12129
imp 12130 89
imp 12131 89
all 12132
imp 12133 89
+ 10143 1436
= 12135 2671
imp 12136 89
all 12137
imp 12138 89
imp 12139 89
all 12140
imp 12141 89
+ 417 17
+ 12143 2661
= 10153 12144
imp 12145 89
all 12146
imp 12147 89
imp 12148 89
all 12149
imp 12150 89
imp 12142 12151
imp 12134 12152
+ 602 660
+ 424 5195
= 12154 12155
imp 12156 89
all 12157
imp 12158 89
imp 12159 89
all 12160
imp 12161 89
+ 602 117
+ 12163 660
+ 424 17
+ 12165 5195
= 12164 12166
imp 12167 89
all 12168
imp 12169 89
imp 12170 89
all 12171
imp 12172 89
imp 10185 12173
imp 12162 12174
all 12175
+ 690 4239
+ 132 4427
= 12177 12178
imp 12179 89
all 12180
imp 12181 89
imp 12182 89
all 12183
imp 12184 89
+ 690 117
+ 12186 4239
+ 138 4427
= 12187 12188
imp 12189 89
all 12190
imp 12191 89
imp 12192 89
all 12193
imp 12194 89
imp 10212 12195
imp 12185 12196
all 12197
all 12198
+ 245 998
+ 132 1281
= 12200 12201
imp 12202 89
all 12203
imp 12204 89
imp 12205 89
all 12206
imp 12207 89
+ 117 998
= 12209 1291
imp 12210 89
all 12211
imp 12212 89
imp 12213 89
all 12214
imp 12215 89
+ 2257 998
+ 138 1281
= 12217 12218
imp 12219 89
all 12220
imp 12221 89
imp 12222 89
all 12223
imp 12224 89
imp 12216 12225
imp 12208 12226
all 12227
all 12228
all 12229
spec 5317 977 6095
spec 12230 424 12231
spec 12199 117 12232
spec 12176 3858 12233
spec 12153 5623 12234
+ 399 2988
+ 132 6342
= 12236 12237
imp 12238 89
all 12239
imp 12240 89
imp 12241 89
all 12242
imp 12243 89
imp 12244 89
imp 12125 12245
= 394 804
imp 12247 89
all 12248
imp 12249 89
+ 6011 1061
= 12251 1064
imp 12252 89
all 12253
imp 12254 89
imp 12255 89
all 12256
imp 12257 89
+ 6021 1061
= 12259 1073
imp 12260 89
all 12261
imp 12262 89
imp 12263 89
all 12264
imp 12265 89
imp 12266 89
imp 12258 12267
imp 12268 89
imp 12269 89
imp 1058 12270
imp 12271 89
imp 464 12272
imp 449 12273
imp 433 12274
imp 415 12275
imp 12250 12276
all 12277
all 12278
all 12279
all 12280
all 12281
* 659 117
s 12283
= 1157 12284
imp 12285 89
all 12286
imp 12287 89
* 1 12284
+ 12289 399
= 132 12290
imp 12291 89
all 12292
imp 12293 89
imp 12294 89
imp 12288 12295
imp 12296 89
= 2191 661
imp 12298 89
all 12299
imp 12300 89
+ 666 424
= 17 12302
imp 12303 89
all 12304
imp 12305 89
imp 12306 89
imp 12301 12307
imp 12308 89
imp 12309 89
imp 12297 12310
imp 12311 89
imp 12312 89
imp 12282 12313
imp 12314 89
imp 12315 89
imp 393 12316
imp 12317 89
imp 12318 89
imp 377 12319
imp 12320 89
imp 12321 89
all 12322
imp 12323 89
imp 12324 89
all 12325
imp 12326 89
imp 12327 89
all 12328
imp 12329 89
imp 12330 89
all 12331
imp 12332 89
= 604 9288
imp 12334 89
all 12335
imp 12336 89
+ 9293 602
= 17 12338
imp 12339 89
all 12340
imp 12341 89
imp 12342 89
imp 12337 12343
imp 12344 89
imp 12345 9463
imp 12346 89
imp 12347 89
imp 393 12348
imp 12349 89
imp 12350 89
all 12351
imp 12352 89
imp 12353 89
all 12354
imp 12355 89
= 1417 9288
imp 12357 89
all 12358
imp 12359 89
+ 9293 845
= 17 12361
imp 12362 89
all 12363
imp 12364 89
imp 12365 89
imp 12360 12366
imp 12367 89
imp 12368 11147
imp 12369 89
imp 12370 89
imp 393 12371
imp 12372 89
imp 12373 89
all 12374
imp 12375 89
imp 12376 89
all 12377
imp 12378 89
= 394 1046
imp 12380 89
all 12381
imp 12382 89
+ 6011 6721
= 12384 6724
imp 12385 89
all 12386
imp 12387 89
imp 12388 89
all 12389
imp 12390 89
+ 6021 6721
= 12392 6733
imp 12393 89
all 12394
imp 12395 89
imp 12396 89
all 12397
imp 12398 89
imp 12399 89
imp 12391 12400
imp 12401 89
imp 12402 89
imp 6718 12403
imp 12404 89
imp 464 12405
imp 449 12406
imp 433 12407
imp 415 12408
imp 12383 12409
all 12410
all 12411
all 12412
all 12413
all 12414
* 1268 117
s 12416
= 2970 12417
imp 12418 89
all 12419
imp 12420 89
* 1 12417
+ 12422 406
= 132 12423
imp 12424 89
all 12425
imp 12426 89
imp 12427 89
imp 12421 12428
imp 12429 89
imp 12430 4254
imp 12431 89
imp 12432 89
imp 12415 12433
imp 12434 89
imp 12435 89
imp 393 12436
imp 12437 89
imp 12438 89
imp 377 12439
imp 12440 89
imp 12441 89
all 12442
imp 12443 89
imp 12444 89
all 12445
imp 12446 89
imp 12447 89
all 12448
imp 12449 89
imp 12450 89
all 12451
imp 12452 89
+ 406 1436
= 12454 2671
imp 12455 89
all 12456
imp 12457 89
imp 12458 89
all 12459
imp 12460 89
imp 12461 89
imp 12134 12462
imp 12463 89
imp 12453 12464
imp 12379 12465
imp 12356 12466
= 4221 10458
imp 12468 89
all 12469
imp 12470 89
+ 10463 690
= 17 12472
imp 12473 89
all 12474
imp 12475 89
imp 12476 89
imp 12471 12477
imp 12478 89
imp 12479 10474
imp 12480 89
imp 12481 89
imp 393 12482
imp 12483 89
imp 12484 89
all 12485
imp 12486 89
imp 12487 89
all 12488
imp 12489 89
= 604 10458
imp 12491 89
all 12492
imp 12493 89
+ 10463 602
= 17 12495
imp 12496 89
all 12497
imp 12498 89
imp 12499 89
imp 12494 12500
imp 12501 89
imp 12502 11344
imp 12503 89
imp 12504 89
imp 393 12505
imp 12506 89
imp 12507 89
all 12508
imp 12509 89
imp 12510 89
all 12511
imp 12512 89
= 394 1059
imp 12514 89
all 12515
imp 12516 89
+ 6011 7160
= 12518 7163
imp 12519 89
all 12520
imp 12521 89
imp 12522 89
all 12523
imp 12524 89
+ 6021 7160
= 12526 7172
imp 12527 89
all 12528
imp 12529 89
imp 12530 89
all 12531
imp 12532 89
imp 12533 89
imp 12525 12534
imp 12535 89
imp 12536 89
imp 7157 12537
imp 12538 89
imp 464 12539
imp 449 12540
imp 433 12541
imp 415 12542
imp 12517 12543
all 12544
all 12545
all 12546
all 12547
all 12548
* 997 117
s 12550
= 524 12551
imp 12552 89
all 12553
imp 12554 89
* 1 12551
+ 12556 417
= 132 12557
imp 12558 89
all 12559
imp 12560 89
imp 12561 89
imp 12555 12562
imp 12563 89
imp 12564 1013
imp 12565 89
imp 12566 89
imp 12549 12567
imp 12568 89
imp 12569 89
imp 393 12570
imp 12571 89
imp 12572 89
imp 377 12573
imp 12574 89
imp 12575 89
all 12576
imp 12577 89
imp 12578 89
all 12579
imp 12580 89
imp 12581 89
all 12582
imp 12583 89
imp 12584 89
all 12585
imp 12586 89
= 12154 5196
imp 12588 89
all 12589
imp 12590 89
imp 12591 89
all 12592
imp 12593 89
+ 845 660
= 12595 5205
imp 12596 89
all 12597
imp 12598 89
imp 12599 89
all 12600
imp 12601 89
imp 12602 89
imp 12594 12603
imp 12604 89
imp 12587 12605
imp 12513 12606
imp 12490 12607
all 12608
= 978 11515
imp 12610 89
all 12611
imp 12612 89
+ 11520 479
= 17 12614
imp 12615 89
all 12616
imp 12617 89
imp 12618 89
imp 12613 12619
imp 12620 89
imp 3043 10598
all 12622
imp 12623 89
imp 12621 12624
imp 12625 89
imp 12626 89
imp 393 12627
imp 12628 89
imp 12629 89
all 12630
imp 12631 89
imp 12632 89
all 12633
imp 12634 89
= 394 11515
imp 12636 89
all 12637
imp 12638 89
+ 11520 245
= 17 12640
imp 12641 89
all 12642
imp 12643 89
imp 12644 89
imp 12639 12645
imp 12646 89
imp 12647 11556
imp 12648 89
imp 12649 89
imp 393 12650
imp 12651 89
imp 12652 89
all 12653
imp 12654 89
imp 12655 89
all 12656
imp 12657 89
= 394 6719
imp 12659 89
all 12660
imp 12661 89
+ 6011 7271
= 12663 7274
imp 12664 89
all 12665
imp 12666 89
imp 12667 89
all 12668
imp 12669 89
+ 6021 7271
= 12671 7283
imp 12672 89
all 12673
imp 12674 89
imp 12675 89
all 12676
imp 12677 89
imp 12678 89
imp 12670 12679
imp 12680 89
imp 12681 89
imp 7268 12682
imp 12683 89
imp 464 12684
imp 449 12685
imp 433 12686
imp 415 12687
imp 12662 12688
all 12689
all 12690
all 12691
all 12692
all 12693
* 1485 117
s 12695
= 524 12696
imp 12697 89
all 12698
imp 12699 89
* 1 12696
+ 12701 417
= 132 12702
imp 12703 89
all 12704
imp 12705 89
imp 12706 89
imp 12700 12707
imp 12708 89
imp 12709 7011
imp 12710 89
imp 12711 89
imp 12694 12712
imp 12713 89
imp 12714 89
imp 393 12715
imp 12716 89
imp 12717 89
imp 377 12718
imp 12719 89
imp 12720 89
all 12721
imp 12722 89
imp 12723 89
all 12724
imp 12725 89
imp 12726 89
all 12727
imp 12728 89
imp 12729 89
all 12730
imp 12731 89
= 12177 4428
imp 12733 89
all 12734
imp 12735 89
imp 12736 89
all 12737
imp 12738 89
imp 10219 89
imp 12739 12740
imp 12741 89
imp 12732 12742
imp 12658 12743
imp 12635 12744
all 12745
all 12746
= 524 5679
imp 12748 89
all 12749
imp 12750 89
+ 5684 417
= 17 12752
imp 12753 89
all 12754
imp 12755 89
imp 12756 89
imp 12751 12757
imp 12758 89
imp 1493 11767
all 12760
imp 12761 89
imp 12759 12762
imp 12763 89
imp 12764 89
imp 393 12765
imp 12766 89
imp 12767 89
all 12768
imp 12769 89
imp 12770 89
all 12771
imp 12772 89
imp 1493 11806
all 12774
imp 12775 89
imp 5692 12776
imp 12777 89
imp 12778 89
imp 393 12779
imp 12780 89
imp 12781 89
all 12782
imp 12783 89
imp 12784 89
all 12785
imp 12786 89
= 394 7158
imp 12788 89
all 12789
imp 12790 89
+ 6011 7572
= 12792 7575
imp 12793 89
all 12794
imp 12795 89
imp 12796 89
all 12797
imp 12798 89
+ 6021 7572
= 12800 7584
imp 12801 89
all 12802
imp 12803 89
imp 12804 89
all 12805
imp 12806 89
imp 12807 89
imp 12799 12808
imp 12809 89
imp 12810 89
imp 7569 12811
imp 12812 89
imp 464 12813
imp 449 12814
imp 433 12815
imp 415 12816
imp 12791 12817
all 12818
all 12819
all 12820
all 12821
all 12822
* 788 117
s 12824
= 524 12825
imp 12826 89
all 12827
imp 12828 89
* 1 12825
+ 12830 417
= 132 12831
imp 12832 89
all 12833
imp 12834 89
imp 12835 89
imp 12829 12836
imp 12837 89
imp 12838 7114
imp 12839 89
imp 12840 89
imp 12823 12841
imp 12842 89
imp 12843 89
imp 393 12844
imp 12845 89
imp 12846 89
imp 377 12847
imp 12848 89
imp 12849 89
all 12850
imp 12851 89
imp 12852 89
all 12853
imp 12854 89
imp 12855 89
all 12856
imp 12857 89
imp 12858 89
all 12859
imp 12860 89
= 12200 1282
imp 12862 89
all 12863
imp 12864 89
imp 12865 89
all 12866
imp 12867 89
= 11821 1291
imp 12869 89
all 12870
imp 12871 89
imp 12872 89
all 12873
imp 12874 89
imp 12875 89
imp 12868 12876
imp 12877 89
imp 12861 12878
imp 12787 12879
imp 12773 12880
all 12881
all 12882
all 12883
spec 12884 424 6095
spec 12747 417 12885
spec 12609 117 12886
spec 12467 17 12887
mp 10407 12888 6095
mp 10829 12889 6095
mp 12333 12890 6095
mp 12125 6095 6095
intro 12892
intro 12893
mp 12246 12891 12894
intro 12895
dne 12896
mp 12125 12235 12897
+ 478 2988
+ 478 6342
= 12899 12900
imp 12901 89
all 12902
imp 12903 89
imp 12904 89
all 12905
imp 12906 89
+ 478 1436
+ 478 2661
= 12908 12909
imp 12910 89
all 12911
imp 12912 89
imp 12913 89
all 12914
imp 12915 89
+ 5623 2661
= 12135 12917
imp 12918 89
all 12919
imp 12920 89
imp 12921 89
all 12922
imp 12923 89
imp 12461 12924
imp 12916 12925
+ 478 660
+ 478 5195
= 12927 12928
imp 12929 89
all 12930
imp 12931 89
imp 12932 89
all 12933
imp 12934 89
* 478 117
+ 12936 660
+ 5623 5195
= 12937 12938
imp 12939 89
all 12940
imp 12941 89
imp 12942 89
all 12943
imp 12944 89
imp 10185 12945
imp 12935 12946
all 12947
+ 478 4239
= 12949 12178
imp 12950 89
all 12951
imp 12952 89
imp 12953 89
all 12954
imp 12955 89
+ 12936 4239
+ 151 4427
= 12957 12958
imp 12959 89
all 12960
imp 12961 89
imp 12962 89
all 12963
imp 12964 89
imp 10212 12965
imp 12956 12966
all 12967
all 12968
+ 5382 998
+ 151 1281
= 12970 12971
imp 12972 89
all 12973
imp 12974 89
imp 12975 89
all 12976
imp 12977 89
imp 12216 12978
imp 12208 12979
all 12980
all 12981
all 12982
spec 5397 977 6095
spec 12983 478 12984
spec 12969 478 12985
spec 12948 417 12986
spec 12926 17 12987
= 10767 2671
imp 12989 89
all 12990
imp 12991 89
imp 12992 89
all 12993
imp 12994 89
spec 2779 977 6095
spec 12995 478 12996
mp 12907 12988 12997
mp 12244 6095 6095
intro 12999
intro 13000
mp 12246 12891 13001
intro 13002
dne 13003
mp 12244 12998 13004
mp 12116 12898 13005
mp 12064 12107 13006
refl 406
law 13008
+ 690 2661
= 10767 13010
imp 13011 89
all 13012
imp 13013 89
imp 13014 89
all 13015
imp 13016 89
* 801 17
+ 363 13018
* 801 117
+ 6020 13020
= 13021 1
+ 17 4926
+ 17 13023
+ 132 12936
= 1 13025
= 13025 1
+ 17 17
+ 17 13028
+ 117 13029
+ 117 117
+ 117 13031
+ 132 13032
= 13033 1
+ 117 13028
+ 17 13035
+ 132 13031
+ 117 13037
= 13038 118
= 13037 1
+ 17 4948
+ 117 3146
= 13042 118
+ 1 132
= 133 13044
spec 15 117 6095
spec 13045 17 13046
refl 13041
law 13048
subst 13043 4948 4926 13047 13049
+ 132 118
+ 117 133
= 13051 13052
+ 245 8
+ 5 5104
= 13054 13055
all 13056
spec 34 117 6095
spec 13057 17 13058
spec 13053 17 13059
subst 13040 13041 13023 13050 13060
refl 13036
law 13062
subst 13039 13035 13023 13061 13063
spec 13053 13028 13059
subst 13034 13036 13024 13064 13065
= 13025 133
= 12936 1
+ 51 51
+ 51 13069
* 13070 17
* 13070 117
= 13072 1
* 13069 17
+ 5878 13074
* 13069 117
+ 363 13076
= 13077 1
+ 17 13074
+ 117 13076
= 13080 118
= 13076 1
+ 5878 5878
+ 363 363
= 13084 1
+ 17 5878
+ 117 363
= 13087 118
spec 56 17 6095
refl 13086
law 13090
subst 13088 5878 17 13089 13091
+ 1 363
= 13084 13093
refl 13083
law 13095
subst 13094 5878 17 13089 13096
subst 13085 13086 13028 13092 13097
* 13069 1
+ 55 55
= 13099 13100
+ 51 5
* 13102 1
+ 55 59
= 13103 13104
all 13105
spec 80 51 6095
spec 13106 51 13107
spec 13101 17 13108
subst 13082 13083 13028 13098 13109
refl 13079
law 13111
subst 13081 13074 13028 13110 13112
+ 1 13076
= 13077 13114
refl 13075
law 13116
subst 13115 5878 17 13089 13117
subst 13078 13079 13029 13113 13118
* 13070 1
+ 55 13099
= 13120 13121
spec 13106 13069 13107
spec 13122 17 13123
subst 13073 13075 13029 13119 13124
* 1 117
= 12936 13126
= 478 1
+ 13069 51
+ 13069 1
+ 51 378
= 13130 13131
+ 13102 1
+ 51 8
= 13133 13134
all 13135
spec 23 51 6095
spec 13136 51 13137
spec 13132 51 13138
s 13069
= 1 13129
= 13129 1
+ 13069 0
s 13143
= 13144 198
add0 13069
law 13146
refl 13144
law 13148
subst 13145 13143 13069 13147 13149
addS 13069 0
law 13151
subst 13142 13144 13140 13150 13152
refl 13129
law 13154
subst 13141 13129 13140 13153 13155
= 478 198
= 1 13069
= 13069 1
+ 51 0
s 13160
= 13161 198
add0 51
law 13163
refl 13161
law 13165
subst 13162 13160 51 13164 13166
addS 51 0
law 13168
subst 13159 13161 361 13167 13169
refl 13069
law 13171
subst 13158 13069 361 13170 13172
refl 478
law 13174
subst 13157 361 13069 13173 13175
subst 13128 13140 13129 13156 13176
subst 13128 13129 13070 13139 13177
refl 5623
law 13179
subst 13127 478 13070 13178 13180
subst 13068 13071 13029 13125 13181
refl 5624
law 13183
subst 13067 5623 13029 13182 13184
subst 13027 13030 13024 13066 13185
subst 13026 5624 13024 13186 13184
+ 117 13018
+ 132 13020
= 13189 133
= 13020 1
= 13020 13126
= 801 1
* 13070 51
= 13194 1
* 51 51
* 13069 51
+ 13196 13197
= 13198 1
+ 51 13197
= 13200 378
= 13197 1
+ 13196 13196
= 13203 1
+ 51 13196
= 13205 378
spec 56 51 6095
refl 13205
law 13208
subst 13206 13196 51 13207 13209
+ 1 13196
= 13203 13211
refl 13203
law 13213
subst 13212 13196 51 13207 13214
subst 13204 13205 13069 13210 13215
spec 13101 51 13108
subst 13202 13203 13069 13216 13217
refl 13200
law 13219
subst 13201 13197 13069 13218 13220
+ 1 13197
= 13198 13222
refl 13198
law 13224
subst 13223 13196 51 13207 13225
subst 13199 13200 13070 13221 13226
spec 13122 51 13123
subst 13195 13198 13070 13227 13228
= 801 52
refl 801
law 13231
subst 13230 478 13070 13178 13232
subst 13193 13194 13070 13229 13233
refl 13018
law 13235
subst 13192 801 13070 13234 13236
subst 13191 13071 13029 13125 13237
refl 13188
law 13239
subst 13190 13018 13029 13238 13240
+ 1 13020
= 13021 13242
spec 56 117 6095
refl 13019
law 13245
subst 13243 363 117 13244 13246
subst 13022 13188 13030 13241 13247
subst 13022 13030 13024 13066 13248
subst 13022 13024 5624 13187 13249
= 6341 10117
imp 13251 89
all 13252
imp 13253 89
imp 13254 89
all 13255
imp 13256 89
+ 845 6342
= 6351 13258
imp 13259 89
all 13260
imp 13261 89
imp 13262 89
all 13263
imp 13264 89
imp 13265 89
imp 13257 13266
= 1417 1177
imp 13268 89
all 13269
imp 13270 89
= 2970 1177
imp 13272 89
all 13273
imp 13274 89
imp 13275 89
imp 13271 13276
imp 13277 89
imp 13267 89
imp 13279 89
imp 13278 13280
= 394 805
imp 13282 89
all 13283
imp 13284 89
imp 13285 12276
all 13286
all 13287
all 13288
all 13289
all 13290
* 10456 117
s 13292
= 6979 13293
imp 13294 89
all 13295
imp 13296 89
* 1 13293
+ 13298 465
= 132 13299
imp 13300 89
all 13301
imp 13302 89
imp 13303 89
imp 13297 13304
imp 13305 89
= 978 10458
imp 13307 89
all 13308
imp 13309 89
+ 10463 479
= 17 13311
imp 13312 89
all 13313
imp 13314 89
imp 13315 89
imp 13310 13316
imp 13317 89
imp 13318 89
imp 13306 13319
imp 13320 89
imp 13321 89
imp 13291 13322
imp 13323 89
imp 13324 89
imp 393 13325
imp 13326 89
imp 13327 89
imp 377 13328
imp 13329 89
imp 13330 89
all 13331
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
= 1157 4240
imp 13343 89
all 13344
imp 13345 89
+ 4245 399
= 17 13347
imp 13348 89
all 13349
imp 13350 89
imp 13351 89
imp 13346 13352
imp 13353 89
imp 13354 89
imp 12430 13355
imp 13356 89
imp 13357 89
imp 12415 13358
imp 13359 89
imp 13360 89
imp 393 13361
imp 13362 89
imp 13363 89
imp 377 13364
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
= 394 1047
imp 13379 89
all 13380
imp 13381 89
imp 13382 12409
all 13383
all 13384
all 13385
all 13386
all 13387
* 11187 117
s 13389
= 7082 13390
imp 13391 89
all 13392
imp 13393 89
* 1 13390
+ 13395 483
= 132 13396
imp 13397 89
all 13398
imp 13399 89
imp 13400 89
imp 13394 13401
imp 13402 89
imp 12647 89
imp 13403 13404
imp 13405 89
imp 13406 89
imp 13388 13407
imp 13408 89
imp 13409 89
imp 393 13410
imp 13411 89
imp 13412 89
imp 377 13413
imp 13414 89
imp 13415 89
all 13416
imp 13417 89
imp 13418 89
all 13419
imp 13420 89
imp 13421 89
all 13422
imp 13423 89
imp 13424 89
all 13425
imp 13426 89
= 604 2648
imp 13428 89
all 13429
imp 13430 89
imp 13431 2657
imp 13432 89
* 51 417
* 801 245
+ 13434 13435
+ 13436 1436
= 13437 13010
imp 13438 89
all 13439
imp 13440 89
imp 13441 89
all 13442
imp 13443 89
+ 13434 817
+ 13445 1436
= 13446 2671
imp 13447 89
all 13448
imp 13449 89
imp 13450 89
all 13451
imp 13452 89
imp 13453 89
imp 13444 13454
imp 13455 89
imp 13456 89
imp 13433 13457
imp 13458 89
imp 13427 13459
imp 13378 13460
= 1417 12551
imp 13462 89
all 13463
imp 13464 89
+ 12556 845
= 132 13466
imp 13467 89
all 13468
imp 13469 89
imp 13470 89
imp 13465 13471
imp 13472 89
= 2970 999
imp 13474 89
all 13475
imp 13476 89
+ 1004 406
= 17 13478
imp 13479 89
all 13480
imp 13481 89
imp 13482 89
imp 13477 13483
imp 13484 89
imp 13485 89
imp 13473 13486
imp 13487 89
imp 13488 89
imp 12549 13489
imp 13490 89
imp 13491 89
imp 393 13492
imp 13493 89
imp 13494 89
imp 377 13495
imp 13496 89
imp 13497 89
all 13498
imp 13499 89
imp 13500 89
all 13501
imp 13502 89
imp 13503 89
all 13504
imp 13505 89
imp 13506 89
all 13507
imp 13508 89
= 394 1060
imp 13510 89
all 13511
imp 13512 89
imp 13513 12543
all 13514
all 13515
all 13516
all 13517
all 13518
* 5677 117
s 13520
= 524 13521
imp 13522 89
all 13523
imp 13524 89
* 1 13521
+ 13526 417
= 132 13527
imp 13528 89
all 13529
imp 13530 89
imp 13531 89
imp 13525 13532
imp 13533 89
imp 13534 5693
imp 13535 89
imp 13536 89
imp 13519 13537
imp 13538 89
imp 13539 89
imp 393 13540
imp 13541 89
imp 13542 89
imp 377 13543
imp 13544 89
imp 13545 89
all 13546
imp 13547 89
imp 13548 89
all 13549
imp 13550 89
imp 13551 89
all 13552
imp 13553 89
imp 13554 89
all 13555
imp 13556 89
* 51 424
* 801 417
+ 13558 13559
+ 13560 660
= 13561 5196
imp 13562 89
all 13563
imp 13564 89
imp 13565 89
all 13566
imp 13567 89
+ 13558 13434
+ 13569 660
= 13570 5205
imp 13571 89
all 13572
imp 13573 89
imp 13574 89
all 13575
imp 13576 89
imp 13577 89
imp 13568 13578
imp 13579 89
imp 13580 89
imp 5193 13581
imp 13582 89
imp 13557 13583
imp 13509 13584
all 13585
= 604 12696
imp 13587 89
all 13588
imp 13589 89
+ 12701 602
= 132 13591
imp 13592 89
all 13593
imp 13594 89
imp 13595 89
imp 13590 13596
imp 13597 89
= 2191 6997
imp 13599 89
all 13600
imp 13601 89
+ 7002 424
= 17 13603
imp 13604 89
all 13605
imp 13606 89
imp 13607 89
imp 13602 13608
imp 13609 89
imp 13610 89
imp 13598 13611
imp 13612 89
imp 13613 89
imp 12694 13614
imp 13615 89
imp 13616 89
imp 393 13617
imp 13618 89
imp 13619 89
imp 377 13620
imp 13621 89
imp 13622 89
all 13623
imp 13624 89
imp 13625 89
all 13626
imp 13627 89
imp 13628 89
all 13629
imp 13630 89
imp 13631 89
all 13632
imp 13633 89
imp 8883 12688
all 13635
all 13636
all 13637
all 13638
all 13639
imp 13640 8924
imp 13641 89
imp 13642 89
imp 393 13643
imp 13644 89
imp 13645 89
imp 377 13646
imp 13647 89
imp 13648 89
all 13649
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
* 51 399
+ 13661 802
+ 13662 4239
= 13663 4428
imp 13664 89
all 13665
imp 13666 89
imp 13667 89
all 13668
imp 13669 89
+ 13661 6020
+ 13671 4239
= 13672 4437
imp 13673 89
all 13674
imp 13675 89
imp 13676 89
all 13677
imp 13678 89
imp 13679 89
imp 13670 13680
imp 13681 89
imp 13682 89
imp 4425 13683
imp 13684 89
imp 13660 13685
imp 13634 13686
all 13687
all 13688
= 1157 12825
imp 13690 89
all 13691
imp 13692 89
+ 12830 399
= 132 13694
imp 13695 89
all 13696
imp 13697 89
imp 13698 89
imp 13693 13699
imp 13700 89
= 2191 7100
imp 13702 89
all 13703
imp 13704 89
+ 7105 424
= 17 13706
imp 13707 89
all 13708
imp 13709 89
imp 13710 89
imp 13705 13711
imp 13712 89
imp 13713 89
imp 13701 13714
imp 13715 89
imp 13716 89
imp 12823 13717
imp 13718 89
imp 13719 89
imp 393 13720
imp 13721 89
imp 13722 89
imp 377 13723
imp 13724 89
imp 13725 89
all 13726
imp 13727 89
imp 13728 89
all 13729
imp 13730 89
imp 13731 89
all 13732
imp 13733 89
imp 13734 89
all 13735
imp 13736 89
imp 9544 12817
all 13738
all 13739
all 13740
all 13741
all 13742
imp 13743 9585
imp 13744 89
imp 13745 89
imp 393 13746
imp 13747 89
imp 13748 89
imp 377 13749
imp 13750 89
imp 13751 89
all 13752
imp 13753 89
imp 13754 89
all 13755
imp 13756 89
imp 13757 89
all 13758
imp 13759 89
imp 13760 89
all 13761
imp 13762 89
+ 6011 998
= 13764 1282
imp 13765 89
all 13766
imp 13767 89
imp 13768 89
all 13769
imp 13770 89
+ 6021 998
= 13772 1291
imp 13773 89
all 13774
imp 13775 89
imp 13776 89
all 13777
imp 13778 89
imp 13779 89
imp 13771 13780
imp 13781 89
imp 13782 89
imp 1279 13783
imp 13784 89
imp 13763 13785
imp 13737 13786
all 13787
all 13788
all 13789
+ 6011 7874
= 13791 7877
imp 13792 89
all 13793
imp 13794 89
imp 13795 89
all 13796
imp 13797 89
+ 6021 7874
= 13799 7886
imp 13800 89
all 13801
imp 13802 89
imp 13803 89
all 13804
imp 13805 89
imp 13806 89
imp 13798 13807
imp 13808 89
imp 13809 89
imp 7871 13810
imp 13811 89
imp 464 13812
imp 449 13813
imp 433 13814
imp 415 13815
imp 3905 13816
all 13817
all 13818
all 13819
all 13820
all 13821
imp 13822 3986
imp 13823 89
imp 13824 89
imp 393 13825
imp 13826 89
imp 13827 89
imp 377 13828
imp 13829 89
imp 13830 89
all 13831
imp 13832 89
imp 13833 89
all 13834
imp 13835 89
imp 13836 89
all 13837
imp 13838 89
imp 13839 89
all 13840
imp 13841 89
imp 4046 13816
all 13843
all 13844
all 13845
all 13846
all 13847
imp 13848 4083
imp 13849 89
imp 13850 89
imp 393 13851
imp 13852 89
imp 13853 89
imp 377 13854
imp 13855 89
imp 13856 89
all 13857
imp 13858 89
imp 13859 89
all 13860
imp 13861 89
imp 13862 89
all 13863
imp 13864 89
imp 13865 89
all 13866
imp 13867 89
+ 6011 3047
= 13869 3050
imp 13870 89
all 13871
imp 13872 89
imp 13873 89
all 13874
imp 13875 89
+ 6021 3047
= 13877 3059
imp 13878 89
all 13879
imp 13880 89
imp 13881 89
all 13882
imp 13883 89
imp 13884 89
imp 13876 13885
imp 13886 89
imp 13887 89
imp 3046 13888
imp 13889 89
imp 13868 13890
imp 13842 13891
all 13892
all 13893
all 13894
all 13895
+ 817 3915
+ 13897 8177
= 13898 8180
imp 13899 89
all 13900
imp 13901 89
imp 13902 89
all 13903
imp 13904 89
+ 3928 6020
+ 13906 8177
= 13907 8189
imp 13908 89
all 13909
imp 13910 89
imp 13911 89
all 13912
imp 13913 89
imp 13914 89
imp 13905 13915
imp 13916 89
imp 13917 89
imp 8174 13918
imp 13919 89
imp 464 13920
imp 449 13921
imp 433 13922
imp 415 13923
imp 3905 13924
all 13925
all 13926
all 13927
all 13928
all 13929
imp 13930 3986
imp 13931 89
imp 13932 89
imp 393 13933
imp 13934 89
imp 13935 89
imp 377 13936
imp 13937 89
imp 13938 89
all 13939
imp 13940 89
imp 13941 89
all 13942
imp 13943 89
imp 13944 89
all 13945
imp 13946 89
imp 13947 89
all 13948
imp 13949 89
imp 4046 13924
all 13951
all 13952
all 13953
all 13954
all 13955
imp 13956 4083
imp 13957 89
imp 13958 89
imp 393 13959
imp 13960 89
imp 13961 89
imp 377 13962
imp 13963 89
imp 13964 89
all 13965
imp 13966 89
imp 13967 89
all 13968
imp 13969 89
imp 13970 89
all 13971
imp 13972 89
imp 13973 89
all 13974
imp 13975 89
+ 817 4016
+ 13977 1497
= 13978 1500
imp 13979 89
all 13980
imp 13981 89
imp 13982 89
all 13983
imp 13984 89
+ 3857 6020
+ 13986 1497
= 13987 1509
imp 13988 89
all 13989
imp 13990 89
imp 13991 89
all 13992
imp 13993 89
imp 13994 89
imp 13985 13995
imp 13996 89
imp 13997 89
imp 1496 13998
imp 13999 89
imp 13976 14000
imp 13950 14001
all 14002
all 14003
all 14004
all 14005
all 14006
+ 3916 9191
= 14008 9194
imp 14009 89
all 14010
imp 14011 89
imp 14012 89
all 14013
imp 14014 89
+ 3930 9191
= 14016 9203
imp 14017 89
all 14018
imp 14019 89
imp 14020 89
all 14021
imp 14022 89
imp 14023 89
imp 14015 14024
imp 14025 89
imp 14026 89
imp 9190 14027
imp 14028 89
imp 464 14029
imp 449 14030
imp 433 14031
imp 415 14032
imp 3905 14033
all 14034
all 14035
all 14036
all 14037
all 14038
imp 14039 3986
imp 14040 89
imp 14041 89
imp 393 14042
imp 14043 89
imp 14044 89
imp 377 14045
imp 14046 89
imp 14047 89
all 14048
imp 14049 89
imp 14050 89
all 14051
imp 14052 89
imp 14053 89
all 14054
imp 14055 89
imp 14056 89
all 14057
imp 14058 89
imp 4046 14033
all 14060
all 14061
all 14062
all 14063
all 14064
imp 14065 4083
imp 14066 89
imp 14067 89
imp 393 14068
imp 14069 89
imp 14070 89
imp 377 14071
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
imp 14082 89
all 14083
imp 14084 89
+ 4017 806
= 14086 809
imp 14087 89
all 14088
imp 14089 89
imp 14090 89
all 14091
imp 14092 89
+ 4030 806
= 14094 821
imp 14095 89
all 14096
imp 14097 89
imp 14098 89
all 14099
imp 14100 89
imp 14101 89
imp 14093 14102
imp 14103 89
imp 14104 89
imp 799 14105
imp 14106 89
imp 14085 14107
imp 14059 14108
all 14109
all 14110
all 14111
all 14112
all 14113
all 14114
spec 5410 977 6095
spec 14115 51 14116
spec 14007 51 14117
spec 13896 690 14118
spec 13790 117 14119
spec 13689 17 14120
spec 13586 406 14121
spec 13461 399 14122
mp 12333 14123 6095
mp 13342 14124 6095
mp 13279 6095 6095
intro 14126
intro 14127
mp 13281 14125 14128
intro 14129
dne 14130
mp 13257 6095 6095
intro 14132
intro 14133
mp 13267 14131 14134
intro 14135
dne 14136
subst 13017 13019 5624 13250 14137
subst 12082 406 406 13009 14138
mp 12056 13007 14139
mp 10133 12046 14140
intro 14141
mp 8959 6095 6095
intro 14143
intro 14144
mp 8961 6095 14145
intro 14146
dne 14147
mp 8959 14142 14148
intro 14149
mp 8958 6095 6095
intro 14151
intro 14152
mp 8961 6095 14153
intro 14154
dne 14155
mp 8958 14150 14156
intro 14157
mp 8962 6095 6095
intro 14159
intro 14160
mp 8964 6095 14161
intro 14162
dne 14163
mp 8962 14158 14164
intro 14165
mp 8813 6095 6095
intro 14167
intro 14168
mp 8964 6095 14169
intro 14170
dne 14171
mp 8813 14166 14172
intro 14173
mp 8965 14174 6095
mp 10124 6095 14175
intro 14176
gen 14177
mp 8967 6095 14178
intro 14179
dne 14180
mp 10115 6095 14181
intro 14182
gen 14183
mp 8970 10105 14184
intro 14185
dne 14186
mp 8610 6095 14187
imp 8638 10818
imp 14189 89
imp 14190 89
imp 393 14191
imp 14192 89
imp 14193 89
all 14194
imp 14195 89
imp 14196 89
all 14197
imp 14198 89
imp 8944 2782
imp 14200 89
imp 14201 89
imp 8879 14202
imp 14203 89
imp 14204 89
all 14205
imp 14206 89
imp 14207 89
all 14208
imp 14209 89
imp 14210 89
all 14211
imp 14212 89
= 132 8
imp 14214 89
imp 14213 14215
imp 14216 89
imp 14217 89
imp 14199 14218
imp 14219 89
imp 14220 89
all 14221
imp 14222 89
imp 14223 89
all 14224
= 394 8973
imp 14226 89
all 14227
imp 14228 89
+ 8978 245
= 17 14230
imp 14231 89
all 14232
imp 14233 89
imp 14234 89
imp 14229 14235
imp 14236 89
imp 9055 8235
imp 14238 89
imp 14239 89
all 14240
imp 14241 89
imp 14242 89
all 14243
imp 14244 89
imp 14245 89
all 14246
imp 14247 89
imp 14248 935
imp 14249 89
imp 14250 89
imp 341 14251
imp 14252 89
imp 14253 89
all 14254
imp 14255 89
imp 14256 89
all 14257
imp 14258 89
imp 8990 14259
all 14260
imp 14261 89
imp 14237 14262
imp 14263 89
imp 14264 89
imp 393 14265
imp 14266 89
imp 14267 89
all 14268
imp 14269 89
imp 14270 89
all 14271
imp 14272 89
imp 9246 2782
imp 14274 89
imp 14275 89
imp 9179 14276
imp 14277 89
imp 14278 89
all 14279
imp 14280 89
imp 14281 89
all 14282
imp 14283 89
imp 14284 89
all 14285
imp 14286 89
imp 14287 935
imp 14288 89
imp 14289 89
imp 341 14290
imp 14291 89
imp 14292 89
all 14293
imp 14294 89
imp 14295 89
all 14296
imp 14297 89
imp 9114 14298
all 14299
imp 14300 89
imp 9110 14301
imp 14302 89
imp 14303 89
imp 393 14304
imp 14305 89
imp 14306 89
all 14307
imp 14308 89
imp 14309 89
all 14310
imp 14311 89
imp 9301 11147
imp 14313 89
imp 14314 89
imp 393 14315
imp 14316 89
imp 14317 89
all 14318
imp 14319 89
imp 14320 89
all 14321
imp 14322 89
imp 9605 2782
imp 14324 89
imp 14325 89
imp 9540 14326
imp 14327 89
imp 14328 89
all 14329
imp 14330 89
imp 14331 89
all 14332
imp 14333 89
imp 14334 89
all 14335
imp 14336 89
imp 14337 1384
imp 14338 89
imp 14339 89
imp 14323 14340
imp 14341 89
imp 14342 89
all 14343
imp 14344 89
imp 14345 89
all 14346
imp 14347 89
imp 14312 14348
imp 601 10815
all 14350
imp 14351 89
imp 597 14352
imp 14353 89
imp 14354 89
imp 393 14355
imp 14356 89
imp 14357 89
all 14358
imp 14359 89
imp 14360 89
all 14361
imp 14362 89
imp 976 11341
all 14364
imp 14365 89
imp 972 14366
imp 14367 89
imp 14368 89
imp 393 14369
imp 14370 89
imp 14371 89
all 14372
imp 14373 89
imp 14374 89
all 14375
imp 14376 89
imp 9875 2782
imp 14378 89
imp 14379 89
imp 9849 14380
imp 14381 89
imp 14382 89
all 14383
imp 14384 89
imp 14385 89
all 14386
imp 14387 89
imp 14388 89
all 14389
imp 14390 89
imp 14391 1384
imp 14392 89
imp 14393 89
imp 14377 14394
imp 14395 89
imp 14396 89
all 14397
imp 14398 89
imp 14399 89
all 14400
imp 14401 89
imp 14363 14402
all 14403
imp 782 11122
imp 14405 89
imp 14406 89
all 14407
imp 14408 89
imp 14409 89
all 14410
imp 14411 89
imp 14412 89
all 14413
imp 14414 89
imp 14415 935
imp 14416 89
imp 14417 89
imp 341 14418
imp 14419 89
imp 14420 89
all 14421
imp 14422 89
imp 14423 89
all 14424
imp 14425 89
imp 601 14426
all 14427
imp 14428 89
imp 597 14429
imp 14430 89
imp 14431 89
imp 393 14432
imp 14433 89
imp 14434 89
all 14435
imp 14436 89
imp 14437 89
all 14438
imp 14439 89
imp 1045 11531
imp 14441 89
imp 14442 89
all 14443
imp 14444 89
imp 14445 89
all 14446
imp 14447 89
imp 14448 89
all 14449
imp 14450 89
imp 14451 935
imp 14452 89
imp 14453 89
imp 341 14454
imp 14455 89
imp 14456 89
all 14457
imp 14458 89
imp 14459 89
all 14460
imp 14461 89
imp 976 14462
all 14463
imp 14464 89
imp 972 14465
imp 14466 89
imp 14467 89
imp 393 14468
imp 14469 89
imp 14470 89
all 14471
imp 14472 89
imp 14473 89
all 14474
imp 14475 89
imp 10072 2782
imp 14477 89
imp 14478 89
imp 1262 14479
imp 14480 89
imp 14481 89
all 14482
imp 14483 89
imp 14484 89
all 14485
imp 14486 89
imp 14487 89
all 14488
imp 14489 89
imp 14490 1384
imp 14491 89
imp 14492 89
imp 14476 14493
imp 14494 89
imp 14495 89
all 14496
imp 14497 89
imp 14498 89
all 14499
imp 14500 89
imp 14440 14501
all 14502
all 14503
spec 2889 602 6095
spec 14504 845 14505
spec 14404 846 14506
spec 14349 17 14507
mp 14273 14508 6095
+ 602 1178
+ 406 10107
= 14510 14511
imp 14512 89
all 14513
imp 14514 89
imp 14515 89
all 14516
imp 14517 89
+ 690 2988
= 14519 13258
imp 14520 89
all 14521
imp 14522 89
imp 14523 89
all 14524
imp 14525 89
* 51 406
+ 399 14527
+ 14528 2988
= 14529 13258
imp 14530 89
all 14531
imp 14532 89
imp 14533 89
all 14534
imp 14535 89
+ 14528 6342
= 14519 14537
imp 14538 89
all 14539
imp 14540 89
imp 14541 89
all 14542
imp 14543 89
+ 479 1436
* 51 845
+ 406 14546
+ 14547 2661
= 14545 14548
imp 14549 89
all 14550
imp 14551 89
imp 14552 89
all 14553
imp 14554 89
+ 14547 1436
= 14556 2671
imp 14557 89
all 14558
imp 14559 89
imp 14560 89
all 14561
imp 14562 89
= 14545 2671
imp 14564 89
all 14565
imp 14566 89
imp 14567 89
all 14568
imp 14569 89
imp 14563 14570
imp 14555 14571
+ 465 660
= 14573 5196
imp 14574 89
all 14575
imp 14576 89
imp 14577 89
all 14578
imp 14579 89
= 14573 5205
imp 14581 89
all 14582
imp 14583 89
imp 14584 89
all 14585
imp 14586 89
imp 10185 14587
imp 14580 14588
all 14589
+ 417 13558
spec 10223 845 10224
spec 14590 14591 14592
spec 14572 399 14593
+ 132 13558
+ 245 13661
+ 1 13661
= 14596 14597
= 245 1
+ 424 5
= 14600 1
+ 417 0
add0 417
law 14603
= 14600 1163
imp 14337 196
imp 10248 14606
imp 10311 2782
imp 14608 89
imp 14609 89
imp 10285 14610
imp 14611 89
imp 14612 89
all 14613
imp 14614 89
imp 14615 89
all 14616
imp 14617 89
imp 14618 89
all 14619
imp 14620 89
imp 14621 196
imp 10254 14622
all 14623
imp 10354 2782
imp 14625 89
imp 14626 89
imp 5182 14627
imp 14628 89
imp 14629 89
all 14630
imp 14631 89
imp 14632 89
all 14633
imp 14634 89
imp 14635 89
all 14636
imp 14637 89
imp 14638 196
imp 2345 14639
all 14640
all 14641
spec 5844 479 6095
spec 14642 690 14643
spec 14624 691 14644
spec 14607 1 14645
mp 10244 14646 10377
mp 14213 14647 6095
refl 611
law 14649
subst 14605 1 0 14648 14650
subst 14601 14602 417 14604 14651
imp 10419 11147
imp 14653 89
imp 14654 89
imp 393 14655
imp 14656 89
imp 14657 89
all 14658
imp 14659 89
imp 14660 89
all 14661
imp 14662 89
imp 11158 3813
imp 14663 14664
imp 10471 11344
imp 14666 89
imp 14667 89
imp 393 14668
imp 14669 89
imp 14670 89
all 14671
imp 14672 89
imp 14673 89
all 14674
imp 14675 89
imp 11355 109
imp 14676 14677
all 14678
imp 4220 11553
all 14680
imp 14681 89
imp 2172 14682
imp 14683 89
imp 14684 89
imp 393 14685
imp 14686 89
imp 14687 89
all 14688
imp 14689 89
imp 14690 89
all 14691
imp 14692 89
imp 2134 14682
imp 14694 89
imp 14695 89
imp 393 14696
imp 14697 89
imp 14698 89
all 14699
imp 14700 89
imp 14701 89
all 14702
imp 14703 89
imp 14704 109
imp 14693 14705
all 14706
all 14707
imp 4286 11784
imp 14709 89
imp 14710 89
all 14711
imp 14712 89
imp 14713 89
all 14714
imp 14715 89
imp 14716 89
all 14717
imp 14718 89
imp 14719 935
imp 14720 89
imp 14721 89
imp 341 14722
imp 14723 89
imp 14724 89
all 14725
imp 14726 89
imp 14727 89
all 14728
imp 14729 89
imp 4220 14730
all 14731
imp 14732 89
imp 2172 14733
imp 14734 89
imp 14735 89
imp 393 14736
imp 14737 89
imp 14738 89
all 14739
imp 14740 89
imp 14741 89
all 14742
imp 14743 89
imp 2134 14733
imp 14745 89
imp 14746 89
imp 393 14747
imp 14748 89
imp 14749 89
all 14750
imp 14751 89
imp 14752 89
all 14753
imp 14754 89
imp 14755 109
imp 14744 14756
all 14757
all 14758
all 14759
spec 5824 479 6095
spec 14760 690 14761
spec 14708 691 14762
spec 14679 5 14763
spec 14665 417 14764
mp 14199 14765 6095
mp 10829 14766 6095
subst 10384 5 417 14767 10760
subst 10233 611 417 14652 14768
subst 14599 8 417 14769 6095
refl 14595
law 14771
subst 14598 132 417 14770 14772
+ 424 14546
+ 14774 2661
= 10767 14775
imp 14776 89
all 14777
imp 14778 89
imp 14779 89
all 14780
imp 14781 89
refl 845
law 14783
= 2191 10832
imp 14785 89
all 14786
imp 14787 89
+ 10837 424
= 17 14789
imp 14790 89
all 14791
imp 14792 89
imp 14793 89
imp 14788 14794
imp 14795 89
imp 10849 10815
all 14797
imp 14798 89
imp 14796 14799
imp 14800 89
imp 14801 89
imp 393 14802
imp 14803 89
imp 14804 89
all 14805
imp 14806 89
imp 14807 89
all 14808
imp 14809 89
= 978 10832
imp 14811 89
all 14812
imp 14813 89
+ 10837 479
= 17 14815
imp 14816 89
all 14817
imp 14818 89
imp 14819 89
imp 14814 14820
imp 14821 89
imp 10938 10793
imp 14823 89
imp 14824 89
all 14825
imp 14826 89
imp 14827 89
all 14828
imp 14829 89
imp 14830 89
all 14831
imp 14832 89
imp 14833 935
imp 14834 89
imp 14835 89
imp 341 14836
imp 14837 89
imp 14838 89
all 14839
imp 14840 89
imp 14841 89
all 14842
imp 14843 89
imp 10849 14844
all 14845
imp 14846 89
imp 14822 14847
imp 14848 89
imp 14849 89
imp 393 14850
imp 14851 89
imp 14852 89
all 14853
imp 14854 89
imp 14855 89
all 14856
imp 14857 89
= 6979 10977
imp 14859 89
all 14860
imp 14861 89
+ 10982 465
= 17 14863
imp 14864 89
all 14865
imp 14866 89
imp 14867 89
imp 14862 14868
imp 14869 89
imp 11057 11122
imp 14871 89
imp 14872 89
all 14873
imp 14874 89
imp 14875 89
all 14876
imp 14877 89
imp 14878 89
all 14879
imp 14880 89
imp 14881 935
imp 14882 89
imp 14883 89
imp 341 14884
imp 14885 89
imp 14886 89
all 14887
imp 14888 89
imp 14889 89
all 14890
imp 14891 89
imp 10994 14892
all 14893
imp 14894 89
imp 14870 14895
imp 14896 89
imp 14897 89
imp 393 14898
imp 14899 89
imp 14900 89
all 14901
imp 14902 89
imp 14903 89
all 14904
imp 14905 89
= 1157 10977
imp 14907 89
all 14908
imp 14909 89
+ 10982 399
= 17 14911
imp 14912 89
all 14913
imp 14914 89
imp 14915 89
imp 14910 14916
imp 14917 89
imp 10994 11144
all 14919
imp 14920 89
imp 14918 14921
imp 14922 89
imp 14923 89
imp 393 14924
imp 14925 89
imp 14926 89
all 14927
imp 14928 89
imp 14929 89
all 14930
imp 14931 89
+ 424 5878
+ 14933 2661
= 14545 14934
imp 14935 89
all 14936
imp 14937 89
imp 14938 89
all 14939
imp 14940 89
imp 10453 14941
imp 14932 14942
imp 14906 14943
= 7082 11173
imp 14945 89
all 14946
imp 14947 89
+ 11178 483
= 17 14949
imp 14950 89
all 14951
imp 14952 89
imp 14953 89
imp 14948 14954
imp 14955 89
imp 11254 11319
imp 14957 89
imp 14958 89
all 14959
imp 14960 89
imp 14961 89
all 14962
imp 14963 89
imp 14964 89
all 14965
imp 14966 89
imp 14967 935
imp 14968 89
imp 14969 89
imp 341 14970
imp 14971 89
imp 14972 89
all 14973
imp 14974 89
imp 14975 89
all 14976
imp 14977 89
imp 11191 14978
all 14979
imp 14980 89
imp 14956 14981
imp 14982 89
imp 14983 89
imp 393 14984
imp 14985 89
imp 14986 89
all 14987
imp 14988 89
imp 14989 89
all 14990
imp 14991 89
imp 11191 11341
all 14993
imp 14994 89
imp 11302 14995
imp 14996 89
imp 14997 89
imp 393 14998
imp 14999 89
imp 15000 89
all 15001
imp 15002 89
imp 15003 89
all 15004
imp 15005 89
+ 5879 5195
= 14573 15007
imp 15008 89
all 15009
imp 15010 89
imp 15011 89
all 15012
imp 15013 89
imp 10508 15014
imp 15006 15015
imp 14992 15016
all 15017
imp 11451 11531
imp 15019 89
imp 15020 89
all 15021
imp 15022 89
imp 15023 89
all 15024
imp 15025 89
imp 15026 89
all 15027
imp 15028 89
imp 15029 935
imp 15030 89
imp 15031 89
imp 341 15032
imp 15033 89
imp 15034 89
all 15035
imp 15036 89
imp 15037 89
all 15038
imp 15039 89
imp 11387 15040
all 15041
imp 15042 89
imp 11383 15043
imp 15044 89
imp 15045 89
imp 393 15046
imp 15047 89
imp 15048 89
all 15049
imp 15050 89
imp 15051 89
all 15052
imp 15053 89
imp 11387 11553
all 15055
imp 15056 89
imp 11499 15057
imp 15058 89
imp 15059 89
imp 393 15060
imp 15061 89
imp 15062 89
all 15063
imp 15064 89
imp 15065 89
all 15066
imp 15067 89
imp 11528 12624
imp 15069 89
imp 15070 89
imp 393 15071
imp 15072 89
imp 15073 89
all 15074
imp 15075 89
imp 15076 89
all 15077
imp 15078 89
+ 5879 4427
= 10197 15080
imp 15081 89
all 15082
imp 15083 89
imp 15084 89
all 15085
imp 15086 89
imp 15079 15087
imp 15068 15088
imp 15054 15089
all 15090
all 15091
imp 11644 11784
imp 15093 89
imp 15094 89
all 15095
imp 15096 89
imp 15097 89
all 15098
imp 15099 89
imp 15100 89
all 15101
imp 15102 89
imp 15103 935
imp 15104 89
imp 15105 89
imp 341 15106
imp 15107 89
imp 15108 89
all 15109
imp 15110 89
imp 15111 89
all 15112
imp 15113 89
imp 5662 15114
all 15115
imp 15116 89
imp 5658 15117
imp 15118 89
imp 15119 89
imp 393 15120
imp 15121 89
imp 15122 89
all 15123
imp 15124 89
imp 15125 89
all 15126
imp 15127 89
imp 5662 11806
all 15129
imp 15130 89
imp 5773 15131
imp 15132 89
imp 15133 89
imp 393 15134
imp 15135 89
imp 15136 89
all 15137
imp 15138 89
imp 15139 89
all 15140
imp 15141 89
imp 976 11767
all 15143
imp 15144 89
imp 740 15145
imp 15146 89
imp 15147 89
imp 393 15148
imp 15149 89
imp 15150 89
all 15151
imp 15152 89
imp 15153 89
all 15154
imp 15155 89
+ 5879 1281
= 11821 15157
imp 15158 89
all 15159
imp 15160 89
imp 15161 89
all 15162
imp 15163 89
imp 15156 15164
imp 15142 15165
imp 15128 15166
all 15167
all 15168
all 15169
imp 5725 11982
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
imp 15181 935
imp 15182 89
imp 15183 89
imp 341 15184
imp 15185 89
imp 15186 89
all 15187
imp 15188 89
imp 15189 89
all 15190
imp 15191 89
imp 5662 15192
all 15193
imp 15194 89
imp 5658 15195
imp 15196 89
imp 15197 89
imp 393 15198
imp 15199 89
imp 15200 89
all 15201
imp 15202 89
imp 15203 89
all 15204
imp 15205 89
imp 5662 12004
all 15207
imp 15208 89
imp 5773 15209
imp 15210 89
imp 15211 89
imp 393 15212
imp 15213 89
imp 15214 89
all 15215
imp 15216 89
imp 15217 89
all 15218
imp 15219 89
imp 976 11965
all 15221
imp 15222 89
imp 740 15223
imp 15224 89
imp 15225 89
imp 393 15226
imp 15227 89
imp 15228 89
all 15229
imp 15230 89
imp 15231 89
all 15232
imp 15233 89
+ 5879 3049
= 12019 15235
imp 15236 89
all 15237
imp 15238 89
imp 15239 89
all 15240
imp 15241 89
imp 15234 15242
imp 15220 15243
imp 15206 15244
all 15245
all 15246
all 15247
all 15248
spec 5965 479 6095
spec 15249 690 15250
spec 15170 691 15251
spec 15092 845 15252
spec 15018 132 15253
spec 14944 424 15254
mp 14858 15255 6095
mp 14810 15256 6095
mp 10407 15257 6095
subst 14782 845 845 14784 15258
subst 14570 14595 14591 14773 15259
mp 14544 14594 15260
+ 132 817
+ 15262 2988
= 15263 13258
imp 15264 89
all 15265
imp 15266 89
imp 15267 89
all 15268
imp 15269 89
+ 15262 6342
= 14529 15271
imp 15272 89
all 15273
imp 15274 89
imp 15275 89
all 15276
imp 15277 89
+ 245 13434
+ 15279 2661
= 14556 15280
imp 15281 89
all 15282
imp 15283 89
imp 15284 89
all 15285
imp 15286 89
+ 15279 1436
= 15288 2671
imp 15289 89
all 15290
imp 15291 89
imp 15292 89
all 15293
imp 15294 89
imp 15295 14563
imp 15287 15296
* 51 602
+ 845 15298
+ 15299 660
= 15300 5196
imp 15301 89
all 15302
imp 15303 89
imp 15304 89
all 15305
imp 15306 89
= 15300 5205
imp 15308 89
all 15309
imp 15310 89
imp 15311 89
all 15312
imp 15313 89
imp 10185 15314
imp 15307 15315
all 15316
+ 17 363
spec 10223 14591 10224
spec 15317 15318 15319
spec 15297 399 15320
+ 14527 2988
+ 817 6342
= 15322 15323
imp 15324 89
all 15325
imp 15326 89
imp 15327 89
all 15328
imp 15329 89
+ 245 2661
= 12454 15331
imp 15332 89
all 15333
imp 15334 89
imp 15335 89
all 15336
imp 15337 89
+ 14546 1436
= 15339 2671
imp 15340 89
all 15341
imp 15342 89
imp 15343 89
all 15344
imp 15345 89
+ 245 17
+ 15347 2661
= 14556 15348
imp 15349 89
all 15350
imp 15351 89
imp 15352 89
all 15353
imp 15354 89
imp 15346 15355
imp 15338 15356
+ 417 5195
= 12595 15358
imp 15359 89
all 15360
imp 15361 89
imp 15362 89
all 15363
imp 15364 89
+ 1168 660
+ 12143 5195
= 15366 15367
imp 15368 89
all 15369
imp 15370 89
imp 15371 89
all 15372
imp 15373 89
imp 10185 15374
imp 15365 15375
all 15376
+ 602 4239
= 15378 12178
imp 15379 89
all 15380
imp 15381 89
imp 15382 89
all 15383
imp 15384 89
+ 12163 4239
= 15386 12188
imp 15387 89
all 15388
imp 15389 89
imp 15390 89
all 15391
imp 15392 89
imp 10212 15393
imp 15385 15394
all 15395
all 15396
spec 12230 417 12231
spec 15397 17 15398
spec 15377 13558 15399
spec 15357 363 15400
mp 12244 15401 13004
+ 51 2988
+ 51 6342
= 15403 15404
imp 15405 89
all 15406
imp 15407 89
imp 15408 89
all 15409
imp 15410 89
+ 51 1436
+ 51 2661
= 15412 15413
imp 15414 89
all 15415
imp 15416 89
imp 15417 89
all 15418
imp 15419 89
= 12126 2671
imp 15421 89
all 15422
imp 15423 89
imp 15424 89
all 15425
imp 15426 89
+ 5878 2661
= 15339 15428
imp 15429 89
all 15430
imp 15431 89
imp 15432 89
all 15433
imp 15434 89
imp 15427 15435
imp 15420 15436
+ 51 660
+ 51 5195
= 15438 15439
imp 15440 89
all 15441
imp 15442 89
imp 15443 89
all 15444
imp 15445 89
+ 363 660
+ 5878 5195
= 15447 15448
imp 15449 89
all 15450
imp 15451 89
imp 15452 89
all 15453
imp 15454 89
imp 10185 15455
imp 15446 15456
all 15457
+ 51 4239
= 15459 12178
imp 15460 89
all 15461
imp 15462 89
imp 15463 89
all 15464
imp 15465 89
+ 363 4239
= 15467 12958
imp 15468 89
all 15469
imp 15470 89
imp 15471 89
all 15472
imp 15473 89
imp 10212 15474
imp 15466 15475
all 15476
all 15477
spec 12983 51 12984
spec 15478 51 15479
spec 15458 424 15480
spec 15437 117 15481
spec 12995 51 12996
mp 15411 15482 15483
mp 12125 15484 12897
mp 15330 15402 15485
mp 15278 15321 15486
refl 399
law 15488
+ 602 2661
= 10767 15490
imp 15491 89
all 15492
imp 15493 89
imp 15494 89
all 15495
imp 15496 89
+ 363 5878
+ 6020 363
= 15499 1
+ 117 6020
= 1 15501
= 15501 118
refl 15318
law 15504
subst 15503 363 117 13244 15505
subst 15502 15318 4926 15506 15505
+ 132 363
= 15508 133
refl 5879
law 15510
subst 15509 5878 17 13089 15511
= 15499 13093
refl 15498
law 15514
subst 15513 363 117 13244 15515
subst 15500 5879 4948 15512 15516
subst 15500 4948 4926 13047 15517
subst 15500 4926 15318 15507 15518
mp 13265 6095 6095
intro 15520
intro 15521
mp 13267 14131 15522
intro 15523
dne 15524
subst 15497 15498 15318 15519 15525
subst 15295 399 399 15489 15526
mp 15270 15487 15527
mp 14536 15261 15528
intro 15529
mp 14214 6095 6095
intro 15531
intro 15532
mp 14216 6095 15533
intro 15534
dne 15535
mp 14214 15530 15536
intro 15537
mp 14213 6095 6095
intro 15539
intro 15540
mp 14216 6095 15541
intro 15542
dne 15543
mp 14213 15538 15544
intro 15545
mp 14217 6095 6095
intro 15547
intro 15548
mp 14219 6095 15549
intro 15550
dne 15551
mp 14217 15546 15552
intro 15553
mp 14199 6095 6095
intro 15555
intro 15556
mp 14219 6095 15557
intro 15558
dne 15559
mp 14199 15554 15560
intro 15561
mp 14220 15562 6095
mp 14526 6095 15563
intro 15564
gen 15565
mp 14222 6095 15566
intro 15567
dne 15568
mp 14518 6095 15569
intro 15570
gen 15571
mp 14225 14509 15572
intro 15573
dne 15574
mp 8619 14188 15575
intro 15576
mp 8622 6095 15577
intro 15578
gen 15579
mp 8376 6095 15580
intro 15581
dne 15582
mp 8600 6095 15583
intro 15584
gen 15585
mp 8379 8578 15586
intro 15587
dne 15588
mp 8300 6095 15589
intro 15590
gen 15591
mp 8056 8278 15592
intro 15593
dne 15594
mp 7997 6095 15595
intro 15596
gen 15597
mp 7753 7975 15598
intro 15599
dne 15600
mp 7695 6095 15601
intro 15602
gen 15603
mp 7451 7673 15604
intro 15605
dne 15606
mp 7394 6095 15607
intro 15608
gen 15609
mp 7081 7372 15610
intro 15611
dne 15612
intro 15613
intro 15614
intro 15615
gen 15616
gen 15617
gen 15618
gen 15619
intro 15620
gen 15621
mp 6191 6959 15622
gen 15623
mp 6094 6096 15624
intro 15625
s 5643
* 15627 5
s 15628
= 394 15629
imp 15630 89
all 15631
imp 15632 89
* 1 15629
+ 15634 245
= 17 15635
imp 15636 89
all 15637
imp 15638 89
imp 15639 89
imp 15633 15640
imp 15641 89
= 7 4735
imp 15643 89
all 15644
imp 15645 89
imp 15646 5918
all 15647
imp 15648 89
imp 15642 15649
imp 15650 89
imp 15651 89
imp 393 15652
imp 15653 89
imp 15654 89
all 15655
imp 15656 89
imp 15657 89
all 15658
imp 15659 89
= 244 15629
imp 15661 89
all 15662
imp 15663 89
+ 15634 132
= 17 15665
imp 15666 89
all 15667
imp 15668 89
imp 15669 89
imp 15664 15670
imp 15671 89
imp 15646 2846
all 15673
imp 15674 89
imp 15672 15675
imp 15676 89
imp 15677 89
imp 393 15678
imp 15679 89
imp 15680 89
all 15681
imp 15682 89
imp 15683 89
all 15684
imp 15685 89
= 416 5645
imp 15687 89
all 15688
imp 15689 89
+ 5650 117
= 17 15691
imp 15692 89
all 15693
imp 15694 89
imp 15695 89
imp 15690 15696
imp 15697 89
imp 15698 5776
imp 15699 89
imp 15700 89
imp 393 15701
imp 15702 89
imp 15703 89
all 15704
imp 15705 89
imp 15706 89
all 15707
imp 15708 89
imp 15709 5887
imp 15686 15710
imp 15660 15711
all 15712
all 15713
all 15714
imp 5963 15715
all 15716
+ 8014 1
= 15718 417
imp 15719 89
all 15720
imp 15721 89
imp 15722 609
= 611 691
imp 15724 89
all 15725
imp 15726 89
= 616 2648
imp 1489 654
all 15729
all 15730
imp 15731 13404
imp 15732 89
imp 15733 89
imp 629 15734
imp 15735 89
imp 15736 89
all 15737
imp 15738 89
imp 15739 89
all 15740
imp 15741 89
imp 15742 761
imp 15743 89
imp 15744 89
imp 15728 15745
imp 15746 89
imp 15747 89
all 15748
imp 15749 89
imp 15750 89
all 15751
imp 15752 89
imp 15753 89
all 15754
imp 15755 89
imp 15756 89
all 15757
imp 15758 89
imp 15727 15759
imp 15760 89
imp 15723 15761
imp 15762 89
imp 15763 4600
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
imp 15774 935
imp 15775 89
imp 15776 89
imp 341 15777
imp 15778 89
imp 15779 89
all 15780
imp 15781 89
imp 15782 89
all 15783
imp 15784 89
imp 2751 15785
all 15786
imp 15787 89
imp 6293 15788
imp 15789 89
imp 15790 89
imp 393 15791
imp 15792 89
imp 15793 89
all 15794
imp 15795 89
imp 15796 89
all 15797
imp 15798 89
= 244 2734
imp 15800 89
all 15801
imp 15802 89
+ 2739 132
= 17 15804
imp 15805 89
all 15806
imp 15807 89
imp 15808 89
imp 15803 15809
imp 15810 89
imp 2751 4622
all 15812
imp 15813 89
imp 15811 15814
imp 15815 89
imp 15816 89
imp 393 15817
imp 15818 89
imp 15819 89
all 15820
imp 15821 89
imp 15822 89
all 15823
imp 15824 89
imp 1416 4378
all 15826
imp 15827 89
imp 1412 15828
imp 15829 89
imp 15830 89
imp 393 15831
imp 15832 89
imp 15833 89
all 15834
imp 15835 89
imp 15836 89
all 15837
imp 15838 89
+ 5879 6397
= 6406 15840
imp 15841 89
all 15842
imp 15843 89
imp 15844 89
all 15845
imp 15846 89
imp 15839 15847
imp 15825 15848
imp 15799 15849
all 15850
all 15851
all 15852
ind 5963
+ 5 55
= 0 1
* 51 0
+ 0 15857
= 15858 1
+ 5 15857
+ 17 15857
+ 17 55
= 15861 15862
imp 1416 1141
all 15864
imp 15865 89
imp 1412 15866
imp 15867 89
imp 15868 89
imp 393 15869
imp 15870 89
imp 15871 89
all 15872
imp 15873 89
imp 15874 89
all 15875
imp 15876 89
imp 15877 196
imp 1416 6801
all 15879
imp 15880 89
imp 1412 15881
imp 15882 89
imp 15883 89
imp 393 15884
imp 15885 89
imp 15886 89
all 15887
imp 15888 89
imp 15889 89
all 15890
imp 15891 89
imp 15892 196
all 15893
spec 1594 132 6095
spec 15894 117 15895
spec 15878 1 15896
mp 15839 15897 6095
subst 6844 1 0 15898 6852
refl 15860
law 15900
subst 15863 0 1 15899 15901
+ 1 15857
= 15858 15903
imp 2751 2846
all 15905
imp 15906 89
imp 2747 15907
imp 15908 89
imp 15909 89
imp 393 15910
imp 15911 89
imp 15912 89
all 15913
imp 15914 89
imp 15915 89
all 15916
imp 15917 89
imp 15918 196
spec 6939 117 6940
spec 15919 5 15920
mp 15825 15921 6095
subst 3718 5 0 15922 6659
refl 15858
law 15924
subst 15904 0 5 15923 15925
subst 15859 15860 15855 15902 15926
= 1 15858
+ 0 0
add0 0
law 15930
= 15858 2
mul0 51
law 15933
subst 15932 15857 0 15934 15925
subst 15859 15929 0 15931 15935
subst 15928 15858 0 15936 15925
subst 15856 15858 15855 15927 15937
imp 2751 5918
all 15939
imp 15940 89
imp 2747 15941
imp 15942 89
imp 15943 89
imp 393 15944
imp 15945 89
imp 15946 89
all 15947
imp 15948 89
imp 15949 89
all 15950
imp 15951 89
imp 15952 196
spec 6939 266 6940
spec 15953 17 15954
mp 15799 15955 6095
subst 3699 17 0 15956 6945
subst 6861 0 17 15957 6947
subst 6843 0 15855 15938 15958
intro 15959
intro 15960
intro 15961
gen 15962
gen 15963
gen 15964
mp 15853 15854 15965
= 244 6961
imp 15967 89
all 15968
imp 15969 89
+ 6966 132
= 17 15971
imp 15972 89
all 15973
imp 15974 89
imp 15975 89
imp 15970 15976
imp 15977 89
+ 8623 1
= 15979 417
imp 15980 89
all 15981
imp 15982 89
imp 15983 609
= 611 2648
imp 15985 89
all 15986
imp 15987 89
= 616 1268
imp 1051 654
all 15990
all 15991
imp 15992 9582
imp 15993 89
imp 15994 89
imp 629 15995
imp 15996 89
imp 15997 89
all 15998
imp 15999 89
imp 16000 89
all 16001
imp 16002 89
imp 16003 761
imp 16004 89
imp 16005 89
imp 15989 16006
imp 16007 89
imp 16008 89
all 16009
imp 16010 89
imp 16011 89
all 16012
imp 16013 89
imp 16014 89
all 16015
imp 16016 89
imp 16017 89
all 16018
imp 16019 89
imp 15988 16020
imp 16021 89
imp 15984 16022
imp 16023 89
imp 16024 7413
imp 16025 89
imp 16026 89
all 16027
imp 16028 89
imp 16029 89
all 16030
imp 16031 89
imp 16032 89
all 16033
imp 16034 89
imp 16035 935
imp 16036 89
imp 16037 89
imp 341 16038
imp 16039 89
imp 16040 89
all 16041
imp 16042 89
imp 16043 89
all 16044
imp 16045 89
imp 6978 16046
all 16047
imp 16048 89
imp 15978 16049
imp 16050 89
imp 16051 89
imp 393 16052
imp 16053 89
imp 16054 89
all 16055
imp 16056 89
imp 16057 89
all 16058
imp 16059 89
+ 3308 1
= 16061 2266
imp 16062 89
all 16063
imp 16064 89
imp 16065 609
= 2970 846
imp 16067 89
all 16068
imp 16069 89
+ 691 117
= 16071 977
imp 1272 654
all 16073
all 16074
imp 10419 89
imp 16075 16076
imp 16077 89
imp 16078 89
imp 629 16079
imp 16080 89
imp 16081 89
all 16082
imp 16083 89
imp 16084 89
all 16085
imp 16086 89
imp 4418 654
all 16088
all 16089
imp 8638 89
imp 16090 16091
imp 16092 89
imp 16093 89
imp 629 16094
imp 16095 89
imp 16096 89
all 16097
imp 16098 89
imp 16099 89
all 16100
imp 16101 89
imp 16102 758
imp 16103 89
imp 16104 89
imp 16087 16105
imp 16106 89
imp 16107 89
imp 16072 16108
imp 16109 89
imp 16110 89
all 16111
imp 16112 89
imp 16113 89
all 16114
imp 16115 89
imp 16116 89
all 16117
imp 16118 89
imp 16119 89
all 16120
imp 16121 89
imp 16070 16122
imp 16123 89
imp 16066 16124
imp 16125 89
= 394 1268
imp 16127 89
all 16128
imp 16129 89
imp 16130 1526
all 16131
all 16132
all 16133
all 16134
all 16135
* 5459 117
s 16137
= 524 16138
imp 16139 89
all 16140
imp 16141 89
* 1 16138
+ 16143 417
= 132 16144
imp 16145 89
all 16146
imp 16147 89
imp 16148 89
imp 16142 16149
imp 16150 89
= 394 5461
imp 16152 89
all 16153
imp 16154 89
+ 5466 245
= 17 16156
imp 16157 89
all 16158
imp 16159 89
imp 16160 89
imp 16155 16161
imp 16162 89
imp 16163 89
imp 16151 16164
imp 16165 89
imp 16166 89
imp 16136 16167
imp 16168 89
imp 16169 89
imp 393 16170
imp 16171 89
imp 16172 89
imp 377 16173
imp 16174 89
imp 16175 89
all 16176
imp 16177 89
imp 16178 89
all 16179
imp 16180 89
imp 16181 89
all 16182
imp 16183 89
imp 16184 89
all 16185
imp 16186 89
imp 16187 2782
imp 16188 89
imp 16189 89
imp 16126 16190
imp 16191 89
imp 16192 89
all 16193
imp 16194 89
imp 16195 89
all 16196
imp 16197 89
imp 16198 89
all 16199
imp 16200 89
imp 16201 14215
imp 16202 89
imp 16203 89
imp 16060 16204
imp 16205 89
imp 16206 89
all 16207
imp 16208 89
imp 16209 89
all 16210
= 416 6099
imp 16212 89
all 16213
imp 16214 89
+ 6104 117
= 17 16216
imp 16217 89
all 16218
imp 16219 89
imp 16220 89
imp 16215 16221
imp 16222 89
+ 5428 1
= 16224 417
imp 16225 89
all 16226
imp 16227 89
imp 16228 609
= 611 1177
imp 16230 89
all 16231
imp 16232 89
= 616 659
imp 4290 654
all 16235
all 16236
imp 16237 8921
imp 16238 89
imp 16239 89
imp 629 16240
imp 16241 89
imp 16242 89
all 16243
imp 16244 89
imp 16245 89
all 16246
imp 16247 89
imp 16248 761
imp 16249 89
imp 16250 89
imp 16234 16251
imp 16252 89
imp 16253 89
all 16254
imp 16255 89
imp 16256 89
all 16257
imp 16258 89
imp 16259 89
all 16260
imp 16261 89
imp 16262 89
all 16263
imp 16264 89
imp 16233 16265
imp 16266 89
imp 16229 16267
imp 16268 89
imp 16269 6901
imp 16270 89
imp 16271 89
all 16272
imp 16273 89
imp 16274 89
all 16275
imp 16276 89
imp 16277 89
all 16278
imp 16279 89
imp 16280 935
imp 16281 89
imp 16282 89
imp 341 16283
imp 16284 89
imp 16285 89
all 16286
imp 16287 89
imp 16288 89
all 16289
imp 16290 89
imp 6116 16291
all 16292
imp 16293 89
imp 16223 16294
imp 16295 89
imp 16296 89
imp 393 16297
imp 16298 89
imp 16299 89
all 16300
imp 16301 89
imp 16302 89
all 16303
imp 16304 89
+ 9286 1
= 16306 417
imp 16307 89
all 16308
imp 16309 89
imp 16310 609
= 611 1435
imp 16312 89
all 16313
imp 16314 89
= 616 997
= 394 8830
imp 16317 89
all 16318
imp 16319 89
+ 8835 245
= 17 16321
imp 16322 89
all 16323
imp 16324 89
imp 16325 89
imp 16320 16326
imp 16327 89
imp 16328 89
imp 8827 16329
imp 16330 89
imp 16331 89
imp 629 16332
imp 16333 89
imp 16334 89
all 16335
imp 16336 89
imp 16337 89
all 16338
imp 16339 89
imp 16340 761
imp 16341 89
imp 16342 89
imp 16316 16343
imp 16344 89
imp 16345 89
all 16346
imp 16347 89
imp 16348 89
all 16349
imp 16350 89
imp 16351 89
all 16352
imp 16353 89
imp 16354 89
all 16355
imp 16356 89
imp 16315 16357
imp 16358 89
imp 16311 16359
imp 16360 89
imp 16361 7519
imp 16362 89
imp 16363 89
all 16364
imp 16365 89
imp 16366 89
all 16367
imp 16368 89
imp 16369 89
all 16370
imp 16371 89
imp 16372 935
imp 16373 89
imp 16374 89
imp 341 16375
imp 16376 89
imp 16377 89
all 16378
imp 16379 89
imp 16380 89
all 16381
imp 16382 89
imp 7410 16383
all 16384
imp 16385 89
imp 3501 16386
imp 16387 89
imp 16388 89
imp 393 16389
imp 16390 89
imp 16391 89
all 16392
imp 16393 89
imp 16394 89
all 16395
imp 16396 89
+ 3374 1
= 16398 846
imp 16399 89
all 16400
imp 16401 89
imp 16402 609
= 1417 603
imp 16404 89
all 16405
imp 16406 89
+ 977 117
= 16408 1177
imp 3039 654
all 16410
all 16411
= 394 10458
imp 16413 89
all 16414
imp 16415 89
+ 10463 245
= 17 16417
imp 16418 89
all 16419
imp 16420 89
imp 16421 89
imp 16416 16422
imp 16423 89
imp 16424 89
imp 16412 16425
imp 16426 89
imp 16427 89
imp 629 16428
imp 16429 89
imp 16430 89
all 16431
imp 16432 89
imp 16433 89
all 16434
imp 16435 89
imp 9301 89
imp 16075 16437
imp 16438 89
imp 16439 89
imp 629 16440
imp 16441 89
imp 16442 89
all 16443
imp 16444 89
imp 16445 89
all 16446
imp 16447 89
imp 16448 758
imp 16449 89
imp 16450 89
imp 16436 16451
imp 16452 89
imp 16453 89
imp 16409 16454
imp 16455 89
imp 16456 89
all 16457
imp 16458 89
imp 16459 89
all 16460
imp 16461 89
imp 16462 89
all 16463
imp 16464 89
imp 16465 89
all 16466
imp 16467 89
imp 16407 16468
imp 16469 89
imp 16403 16470
imp 16471 89
= 394 997
imp 16473 89
all 16474
imp 16475 89
imp 16476 838
all 16477
all 16478
all 16479
all 16480
all 16481
* 5428 117
s 16483
= 524 16484
imp 16485 89
all 16486
imp 16487 89
* 1 16484
+ 16489 417
= 132 16490
imp 16491 89
all 16492
imp 16493 89
imp 16494 89
imp 16488 16495
imp 16496 89
imp 16497 5444
imp 16498 89
imp 16499 89
imp 16482 16500
imp 16501 89
imp 16502 89
imp 393 16503
imp 16504 89
imp 16505 89
imp 377 16506
imp 16507 89
imp 16508 89
all 16509
imp 16510 89
imp 16511 89
all 16512
imp 16513 89
imp 16514 89
all 16515
imp 16516 89
imp 16517 89
all 16518
imp 16519 89
imp 16520 2782
imp 16521 89
imp 16522 89
imp 16472 16523
imp 16524 89
imp 16525 89
all 16526
imp 16527 89
imp 16528 89
all 16529
imp 16530 89
imp 16531 89
all 16532
imp 16533 89
imp 16534 1384
imp 16535 89
imp 16536 89
imp 16397 16537
imp 16538 89
imp 16539 89
all 16540
imp 16541 89
imp 16542 89
all 16543
imp 16544 89
imp 16305 16545
imp 601 16046
all 16547
imp 16548 89
imp 597 16549
imp 16550 89
imp 16551 89
imp 393 16552
imp 16553 89
imp 16554 89
all 16555
imp 16556 89
imp 16557 89
all 16558
imp 16559 89
+ 10456 1
= 16561 417
imp 16562 89
all 16563
imp 16564 89
imp 16565 609
= 611 659
imp 16567 89
all 16568
imp 16569 89
= 616 1485
= 394 9491
imp 16572 89
all 16573
imp 16574 89
+ 9496 245
= 17 16576
imp 16577 89
all 16578
imp 16579 89
imp 16580 89
imp 16575 16581
imp 16582 89
imp 16583 89
imp 9488 16584
imp 16585 89
imp 16586 89
imp 629 16587
imp 16588 89
imp 16589 89
all 16590
imp 16591 89
imp 16592 89
all 16593
imp 16594 89
imp 16595 761
imp 16596 89
imp 16597 89
imp 16571 16598
imp 16599 89
imp 16600 89
all 16601
imp 16602 89
imp 16603 89
all 16604
imp 16605 89
imp 16606 89
all 16607
imp 16608 89
imp 16609 89
all 16610
imp 16611 89
imp 16570 16612
imp 16613 89
imp 16566 16614
imp 16615 89
imp 16616 7630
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
imp 16627 935
imp 16628 89
imp 16629 89
imp 341 16630
imp 16631 89
imp 16632 89
all 16633
imp 16634 89
imp 16635 89
all 16636
imp 16637 89
imp 976 16638
all 16639
imp 16640 89
imp 972 16641
imp 16642 89
imp 16643 89
imp 393 16644
imp 16645 89
imp 16646 89
all 16647
imp 16648 89
imp 16649 89
all 16650
imp 16651 89
= 15718 424
imp 16653 89
all 16654
imp 16655 89
imp 16656 609
= 1163 691
imp 16658 89
all 16659
imp 16660 89
= 1168 2648
imp 15742 1241
imp 16663 89
imp 16664 89
imp 16662 16665
imp 16666 89
imp 16667 89
all 16668
imp 16669 89
imp 16670 89
all 16671
imp 16672 89
imp 16673 89
all 16674
imp 16675 89
imp 16676 89
all 16677
imp 16678 89
imp 16661 16679
imp 16680 89
imp 16657 16681
imp 16682 89
imp 1266 4327
all 16684
all 16685
all 16686
all 16687
all 16688
imp 16689 1348
imp 16690 89
imp 16691 89
imp 393 16692
imp 16693 89
imp 16694 89
imp 377 16695
imp 16696 89
imp 16697 89
all 16698
imp 16699 89
imp 16700 89
all 16701
imp 16702 89
imp 16703 89
all 16704
imp 16705 89
imp 16706 89
all 16707
imp 16708 89
imp 16709 2782
imp 16710 89
imp 16711 89
imp 16683 16712
imp 16713 89
imp 16714 89
all 16715
imp 16716 89
imp 16717 89
all 16718
imp 16719 89
imp 16720 89
all 16721
imp 16722 89
imp 16723 1384
imp 16724 89
imp 16725 89
imp 16652 16726
imp 16727 89
imp 16728 89
all 16729
imp 16730 89
imp 16731 89
all 16732
imp 16733 89
imp 16560 16734
all 16735
imp 782 7519
imp 16737 89
imp 16738 89
all 16739
imp 16740 89
imp 16741 89
all 16742
imp 16743 89
imp 16744 89
all 16745
imp 16746 89
imp 16747 935
imp 16748 89
imp 16749 89
imp 341 16750
imp 16751 89
imp 16752 89
all 16753
imp 16754 89
imp 16755 89
all 16756
imp 16757 89
imp 601 16758
all 16759
imp 16760 89
imp 597 16761
imp 16762 89
imp 16763 89
imp 393 16764
imp 16765 89
imp 16766 89
all 16767
imp 16768 89
imp 16769 89
all 16770
imp 16771 89
imp 1045 8124
imp 16773 89
imp 16774 89
all 16775
imp 16776 89
imp 16777 89
all 16778
imp 16779 89
imp 16780 89
all 16781
imp 16782 89
imp 16783 935
imp 16784 89
imp 16785 89
imp 341 16786
imp 16787 89
imp 16788 89
all 16789
imp 16790 89
imp 16791 89
all 16792
imp 16793 89
imp 976 16794
all 16795
imp 16796 89
imp 972 16797
imp 16798 89
imp 16799 89
imp 393 16800
imp 16801 89
imp 16802 89
all 16803
imp 16804 89
imp 16805 89
all 16806
imp 16807 89
imp 1266 1090
all 16809
all 16810
all 16811
all 16812
all 16813
imp 16814 1348
imp 16815 89
imp 16816 89
imp 393 16817
imp 16818 89
imp 16819 89
imp 377 16820
imp 16821 89
imp 16822 89
all 16823
imp 16824 89
imp 16825 89
all 16826
imp 16827 89
imp 16828 89
all 16829
imp 16830 89
imp 16831 89
all 16832
imp 16833 89
imp 16834 2782
imp 16835 89
imp 16836 89
imp 1262 16837
imp 16838 89
imp 16839 89
all 16840
imp 16841 89
imp 16842 89
all 16843
imp 16844 89
imp 16845 89
all 16846
imp 16847 89
imp 16848 1384
imp 16849 89
imp 16850 89
imp 16808 16851
imp 16852 89
imp 16853 89
all 16854
imp 16855 89
imp 16856 89
all 16857
imp 16858 89
imp 16772 16859
all 16860
all 16861
spec 2889 245 6095
spec 16862 243 16863
spec 16736 266 16864
spec 16546 17 16865
mp 15660 16866 6095
+ 15508 7374
= 7383 16868
imp 16869 89
all 16870
imp 16871 89
imp 16872 89
all 16873
imp 16874 89
+ 245 6020
+ 16876 7675
= 7684 16877
imp 16878 89
all 16879
imp 16880 89
imp 16881 89
all 16882
imp 16883 89
= 7 603
imp 16885 89
all 16886
imp 16887 89
imp 16888 8040
all 16889
imp 16890 89
imp 3323 16891
imp 16892 89
imp 16893 89
imp 393 16894
imp 16895 89
imp 16896 89
all 16897
imp 16898 89
imp 16899 89
all 16900
imp 16901 89
= 4221 603
imp 16903 89
all 16904
imp 16905 89
imp 16906 609
= 604 690
imp 16908 89
all 16909
imp 16910 89
+ 1177 117
= 16912 483
imp 10471 89
imp 16412 16914
imp 16915 89
imp 16916 89
imp 629 16917
imp 16918 89
imp 16919 89
all 16920
imp 16921 89
imp 16922 89
all 16923
imp 16924 89
imp 16925 758
imp 16926 89
imp 16927 89
imp 4265 16928
imp 16929 89
imp 16930 89
imp 16913 16931
imp 16932 89
imp 16933 89
all 16934
imp 16935 89
imp 16936 89
all 16937
imp 16938 89
imp 16939 89
all 16940
imp 16941 89
imp 16942 89
all 16943
imp 16944 89
imp 16911 16945
imp 16946 89
imp 16907 16947
imp 16948 89
= 394 1485
imp 16950 89
all 16951
imp 16952 89
imp 16953 4327
all 16954
all 16955
all 16956
all 16957
all 16958
* 8623 117
s 16960
= 524 16961
imp 16962 89
all 16963
imp 16964 89
* 1 16961
+ 16966 417
= 132 16967
imp 16968 89
all 16969
imp 16970 89
imp 16971 89
imp 16965 16972
imp 16973 89
= 394 8625
imp 16975 89
all 16976
imp 16977 89
+ 8630 245
= 17 16979
imp 16980 89
all 16981
imp 16982 89
imp 16983 89
imp 16978 16984
imp 16985 89
imp 16986 89
imp 16974 16987
imp 16988 89
imp 16989 89
imp 16959 16990
imp 16991 89
imp 16992 89
imp 393 16993
imp 16994 89
imp 16995 89
imp 377 16996
imp 16997 89
imp 16998 89
all 16999
imp 17000 89
imp 17001 89
all 17002
imp 17003 89
imp 17004 89
all 17005
imp 17006 89
imp 17007 89
all 17008
imp 17009 89
imp 17010 2782
imp 17011 89
imp 17012 89
imp 16949 17013
imp 17014 89
imp 17015 89
all 17016
imp 17017 89
imp 17018 89
all 17019
imp 17020 89
imp 17021 89
all 17022
imp 17023 89
imp 17024 8960
imp 17025 89
imp 17026 89
imp 16902 17027
imp 17028 89
imp 17029 89
all 17030
imp 17031 89
imp 17032 89
all 17033
s 5412
* 17035 5
s 17036
= 524 17037
imp 17038 89
all 17039
imp 17040 89
* 1 17037
+ 17042 417
= 17 17043
imp 17044 89
all 17045
imp 17046 89
imp 17047 89
imp 17041 17048
imp 17049 89
= 7 3486
imp 17051 89
all 17052
imp 17053 89
imp 17054 7435
all 17055
imp 17056 89
imp 17050 17057
imp 17058 89
imp 17059 89
imp 393 17060
imp 17061 89
imp 17062 89
all 17063
imp 17064 89
imp 17065 89
all 17066
imp 17067 89
s 3486
* 17069 5
s 17070
= 416 17071
imp 17072 89
all 17073
imp 17074 89
* 1 17071
+ 17076 117
= 17 17077
imp 17078 89
all 17079
imp 17080 89
imp 17081 89
imp 17075 17082
imp 17083 89
= 7 3308
imp 17085 89
all 17086
imp 17087 89
imp 17088 7541
all 17089
imp 17090 89
imp 17084 17091
imp 17092 89
imp 17093 89
imp 393 17094
imp 17095 89
imp 17096 89
all 17097
imp 17098 89
imp 17099 89
all 17100
imp 17101 89
= 244 3376
imp 17103 89
all 17104
imp 17105 89
+ 3381 132
= 17 17107
imp 17108 89
all 17109
imp 17110 89
imp 17111 89
imp 17106 17112
imp 17113 89
= 7 691
imp 17115 89
all 17116
imp 17117 89
imp 17118 8146
all 17119
imp 17120 89
imp 17114 17121
imp 17122 89
imp 17123 89
imp 393 17124
imp 17125 89
imp 17126 89
all 17127
imp 17128 89
imp 17129 89
all 17130
imp 17131 89
= 978 691
imp 17133 89
all 17134
imp 17135 89
imp 17136 609
= 4221 479
imp 17138 89
all 17139
imp 17140 89
+ 2648 117
= 17142 988
= 244 11515
imp 17144 89
all 17145
imp 17146 89
+ 11520 132
= 17 17148
imp 17149 89
all 17150
imp 17151 89
imp 17152 89
imp 17147 17153
imp 17154 89
imp 17155 89
imp 15731 17156
imp 17157 89
imp 17158 89
imp 629 17159
imp 17160 89
imp 17161 89
all 17162
imp 17163 89
imp 17164 89
all 17165
imp 17166 89
imp 17167 758
imp 17168 89
imp 17169 89
imp 1024 17170
imp 17171 89
imp 17172 89
imp 17143 17173
imp 17174 89
imp 17175 89
all 17176
imp 17177 89
imp 17178 89
all 17179
imp 17180 89
imp 17181 89
all 17182
imp 17183 89
imp 17184 89
all 17185
imp 17186 89
imp 17141 17187
imp 17188 89
imp 17137 17189
imp 17190 89
= 394 788
imp 17192 89
all 17193
imp 17194 89
imp 17195 1090
all 17196
all 17197
all 17198
all 17199
all 17200
* 9286 117
s 17202
= 524 17203
imp 17204 89
all 17205
imp 17206 89
* 1 17203
+ 17208 417
= 132 17209
imp 17210 89
all 17211
imp 17212 89
imp 17213 89
imp 17207 17214
imp 17215 89
imp 17216 16076
imp 17217 89
imp 17218 89
imp 17201 17219
imp 17220 89
imp 17221 89
imp 393 17222
imp 17223 89
imp 17224 89
imp 377 17225
imp 17226 89
imp 17227 89
all 17228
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
imp 17239 2782
imp 17240 89
imp 17241 89
imp 17191 17242
imp 17243 89
imp 17244 89
all 17245
imp 17246 89
imp 17247 89
all 17248
imp 17249 89
imp 17250 89
all 17251
imp 17252 89
imp 17253 1384
imp 17254 89
imp 17255 89
imp 17132 17256
imp 17257 89
imp 17258 89
all 17259
imp 17260 89
imp 17261 89
all 17262
imp 17263 89
imp 17102 17264
imp 601 8040
all 17266
imp 17267 89
imp 597 17268
imp 17269 89
imp 17270 89
imp 393 17271
imp 17272 89
imp 17273 89
all 17274
imp 17275 89
imp 17276 89
all 17277
imp 17278 89
imp 976 14259
all 17280
imp 17281 89
imp 972 17282
imp 17283 89
imp 17284 89
imp 393 17285
imp 17286 89
imp 17287 89
all 17288
imp 17289 89
imp 17290 89
all 17291
imp 17292 89
= 6979 424
imp 17294 89
all 17295
imp 17296 89
imp 17297 609
= 1163 465
imp 17299 89
all 17300
imp 17301 89
= 1168 658
imp 7022 1241
imp 17304 89
imp 17305 89
imp 17303 17306
imp 17307 89
imp 17308 89
all 17309
imp 17310 89
imp 17311 89
all 17312
imp 17313 89
imp 17314 89
all 17315
imp 17316 89
imp 17317 89
all 17318
imp 17319 89
imp 17302 17320
imp 17321 89
imp 17298 17322
imp 17323 89
imp 1266 6750
all 17325
all 17326
all 17327
all 17328
all 17329
imp 17330 1348
imp 17331 89
imp 17332 89
imp 393 17333
imp 17334 89
imp 17335 89
imp 377 17336
imp 17337 89
imp 17338 89
all 17339
imp 17340 89
imp 17341 89
all 17342
imp 17343 89
imp 17344 89
all 17345
imp 17346 89
imp 17347 89
all 17348
imp 17349 89
imp 17350 2782
imp 17351 89
imp 17352 89
imp 17324 17353
imp 17354 89
imp 17355 89
all 17356
imp 17357 89
imp 17358 89
all 17359
imp 17360 89
imp 17361 89
all 17362
imp 17363 89
imp 17364 1384
imp 17365 89
imp 17366 89
imp 17293 17367
imp 17368 89
imp 17369 89
all 17370
imp 17371 89
imp 17372 89
all 17373
imp 17374 89
imp 17279 17375
all 17376
imp 782 8124
imp 17378 89
imp 17379 89
all 17380
imp 17381 89
imp 17382 89
all 17383
imp 17384 89
imp 17385 89
all 17386
imp 17387 89
imp 17388 935
imp 17389 89
imp 17390 89
imp 341 17391
imp 17392 89
imp 17393 89
all 17394
imp 17395 89
imp 17396 89
all 17397
imp 17398 89
imp 601 17399
all 17400
imp 17401 89
imp 597 17402
imp 17403 89
imp 17404 89
imp 393 17405
imp 17406 89
imp 17407 89
all 17408
imp 17409 89
imp 17410 89
all 17411
imp 17412 89
imp 1045 14276
imp 17414 89
imp 17415 89
all 17416
imp 17417 89
imp 17418 89
all 17419
imp 17420 89
imp 17421 89
all 17422
imp 17423 89
imp 17424 935
imp 17425 89
imp 17426 89
imp 341 17427
imp 17428 89
imp 17429 89
all 17430
imp 17431 89
imp 17432 89
all 17433
imp 17434 89
imp 976 17435
all 17436
imp 17437 89
imp 972 17438
imp 17439 89
imp 17440 89
imp 393 17441
imp 17442 89
imp 17443 89
all 17444
imp 17445 89
imp 17446 89
all 17447
imp 17448 89
imp 1266 7189
all 17450
all 17451
all 17452
all 17453
all 17454
imp 17455 1348
imp 17456 89
imp 17457 89
imp 393 17458
imp 17459 89
imp 17460 89
imp 377 17461
imp 17462 89
imp 17463 89
all 17464
imp 17465 89
imp 17466 89
all 17467
imp 17468 89
imp 17469 89
all 17470
imp 17471 89
imp 17472 89
all 17473
imp 17474 89
imp 17475 2782
imp 17476 89
imp 17477 89
imp 1262 17478
imp 17479 89
imp 17480 89
all 17481
imp 17482 89
imp 17483 89
all 17484
imp 17485 89
imp 17486 89
all 17487
imp 17488 89
imp 17489 1384
imp 17490 89
imp 17491 89
imp 17449 17492
imp 17493 89
imp 17494 89
all 17495
imp 17496 89
imp 17497 89
all 17498
imp 17499 89
imp 17413 17500
all 17501
all 17502
spec 2889 424 6095
spec 17503 417 17504
spec 17377 246 17505
spec 17265 117 17506
mp 17068 17507 6095
+ 417 817
+ 17509 7977
= 7986 17510
imp 17511 89
all 17512
imp 17513 89
imp 17514 89
all 17515
imp 17516 89
+ 424 13434
+ 17518 8280
= 8289 17519
imp 17520 89
all 17521
imp 17522 89
imp 17523 89
all 17524
imp 17525 89
= 7 479
imp 17527 89
all 17528
imp 17529 89
imp 17530 9080
all 17531
imp 17532 89
imp 706 17533
imp 17534 89
imp 17535 89
imp 393 17536
imp 17537 89
imp 17538 89
all 17539
imp 17540 89
imp 17541 89
all 17542
imp 17543 89
= 6979 479
imp 17545 89
all 17546
imp 17547 89
imp 17548 609
+ 479 1
= 17550 465
imp 17551 89
all 17552
imp 17553 89
+ 988 117
= 17555 658
= 244 999
imp 17557 89
all 17558
imp 17559 89
+ 1004 132
= 17 17561
imp 17562 89
all 17563
imp 17564 89
imp 17565 89
imp 17560 17566
imp 17567 89
imp 17568 89
imp 996 17569
imp 17570 89
imp 17571 89
imp 629 17572
imp 17573 89
imp 17574 89
all 17575
imp 17576 89
imp 17577 89
all 17578
imp 17579 89
imp 17580 758
imp 17581 89
imp 17582 89
imp 7022 17583
imp 17584 89
imp 17585 89
imp 17556 17586
imp 17587 89
imp 17588 89
all 17589
imp 17590 89
imp 17591 89
all 17592
imp 17593 89
imp 17594 89
all 17595
imp 17596 89
imp 17597 89
all 17598
imp 17599 89
imp 17554 17600
imp 17601 89
imp 17549 17602
imp 17603 89
imp 12250 6750
all 17605
all 17606
all 17607
all 17608
all 17609
= 524 12284
imp 17611 89
all 17612
imp 17613 89
+ 12289 417
= 132 17615
imp 17616 89
all 17617
imp 17618 89
imp 17619 89
imp 17614 17620
imp 17621 89
imp 17622 675
imp 17623 89
imp 17624 89
imp 17610 17625
imp 17626 89
imp 17627 89
imp 393 17628
imp 17629 89
imp 17630 89
imp 377 17631
imp 17632 89
imp 17633 89
all 17634
imp 17635 89
imp 17636 89
all 17637
imp 17638 89
imp 17639 89
all 17640
imp 17641 89
imp 17642 89
all 17643
imp 17644 89
imp 17645 902
imp 17646 89
imp 17647 89
imp 17604 17648
imp 17649 89
imp 17650 89
all 17651
imp 17652 89
imp 17653 89
all 17654
imp 17655 89
imp 17656 89
all 17657
imp 17658 89
= 417 8
imp 17660 89
imp 17659 17661
imp 17662 89
imp 17663 89
imp 17544 17664
imp 17665 89
imp 17666 89
all 17667
imp 17668 89
imp 17669 89
all 17670
= 2191 3310
imp 17672 89
all 17673
imp 17674 89
+ 3315 424
= 17 17676
imp 17677 89
all 17678
imp 17679 89
imp 17680 89
imp 17675 17681
imp 17682 89
imp 16888 7843
all 17684
imp 17685 89
imp 17683 17686
imp 17687 89
imp 17688 89
imp 393 17689
imp 17690 89
imp 17691 89
all 17692
imp 17693 89
imp 17694 89
all 17695
imp 17696 89
= 416 3376
imp 17698 89
all 17699
imp 17700 89
+ 3381 117
= 17 17702
imp 17703 89
all 17704
imp 17705 89
imp 17706 89
imp 17701 17707
imp 17708 89
imp 8121 7932
imp 17710 89
imp 17711 89
all 17712
imp 17713 89
imp 17714 89
all 17715
imp 17716 89
imp 17717 89
all 17718
imp 17719 89
imp 17720 935
imp 17721 89
imp 17722 89
imp 341 17723
imp 17724 89
imp 17725 89
all 17726
imp 17727 89
imp 17728 89
all 17729
imp 17730 89
imp 17118 17731
all 17732
imp 17733 89
imp 17709 17734
imp 17735 89
imp 17736 89
imp 393 17737
imp 17738 89
imp 17739 89
all 17740
imp 17741 89
imp 17742 89
all 17743
imp 17744 89
imp 473 9271
all 17746
imp 17747 89
imp 1226 17748
imp 17749 89
imp 17750 89
imp 393 17751
imp 17752 89
imp 17753 89
all 17754
imp 17755 89
imp 17756 89
all 17757
imp 17758 89
= 7082 465
imp 17760 89
all 17761
imp 17762 89
imp 17763 609
+ 465 1
= 17765 483
imp 17766 89
all 17767
imp 17768 89
+ 658 117
= 17770 1267
= 244 6997
imp 17772 89
all 17773
imp 17774 89
+ 7002 132
= 17 17776
imp 17777 89
all 17778
imp 17779 89
imp 17780 89
imp 17775 17781
imp 17782 89
imp 17783 89
imp 6996 17784
imp 17785 89
imp 17786 89
imp 629 17787
imp 17788 89
imp 17789 89
all 17790
imp 17791 89
imp 17792 89
all 17793
imp 17794 89
imp 17795 758
imp 17796 89
imp 17797 89
imp 7125 17798
imp 17799 89
imp 17800 89
imp 17771 17801
imp 17802 89
imp 17803 89
all 17804
imp 17805 89
imp 17806 89
all 17807
imp 17808 89
imp 17809 89
all 17810
imp 17811 89
imp 17812 89
all 17813
imp 17814 89
imp 17769 17815
imp 17816 89
imp 17764 17817
imp 17818 89
imp 12383 7189
all 17820
all 17821
all 17822
all 17823
all 17824
= 524 12417
imp 17826 89
all 17827
imp 17828 89
+ 12422 417
= 132 17830
imp 17831 89
all 17832
imp 17833 89
imp 17834 89
imp 17829 17835
imp 17836 89
imp 17837 4254
imp 17838 89
imp 17839 89
imp 17825 17840
imp 17841 89
imp 17842 89
imp 393 17843
imp 17844 89
imp 17845 89
imp 377 17846
imp 17847 89
imp 17848 89
all 17849
imp 17850 89
imp 17851 89
all 17852
imp 17853 89
imp 17854 89
all 17855
imp 17856 89
imp 17857 89
all 17858
imp 17859 89
imp 17860 902
imp 17861 89
imp 17862 89
imp 17819 17863
imp 17864 89
imp 17865 89
all 17866
imp 17867 89
imp 17868 89
all 17869
imp 17870 89
imp 17871 89
all 17872
imp 17873 89
imp 17874 1384
imp 17875 89
imp 17876 89
imp 17759 17877
imp 17878 89
imp 17879 89
all 17880
imp 17881 89
imp 17882 89
all 17883
imp 17884 89
imp 17745 17885
imp 601 9080
all 17887
imp 17888 89
imp 597 17889
imp 17890 89
imp 17891 89
imp 393 17892
imp 17893 89
imp 17894 89
all 17895
imp 17896 89
imp 17897 89
all 17898
imp 17899 89
imp 976 8799
all 17901
imp 17902 89
imp 972 17903
imp 17904 89
imp 17905 89
imp 393 17906
imp 17907 89
imp 17908 89
all 17909
imp 17910 89
imp 17911 89
all 17912
imp 17913 89
= 7452 424
imp 17915 89
all 17916
imp 17917 89
imp 17918 609
= 1163 988
imp 17920 89
all 17921
imp 17922 89
= 1168 630
imp 7495 1241
imp 17925 89
imp 17926 89
imp 17924 17927
imp 17928 89
imp 17929 89
all 17930
imp 17931 89
imp 17932 89
all 17933
imp 17934 89
imp 17935 89
all 17936
imp 17937 89
imp 17938 89
all 17939
imp 17940 89
imp 17923 17941
imp 17942 89
imp 17919 17943
imp 17944 89
imp 1266 7300
all 17946
all 17947
all 17948
all 17949
all 17950
imp 17951 1348
imp 17952 89
imp 17953 89
imp 393 17954
imp 17955 89
imp 17956 89
imp 377 17957
imp 17958 89
imp 17959 89
all 17960
imp 17961 89
imp 17962 89
all 17963
imp 17964 89
imp 17965 89
all 17966
imp 17967 89
imp 17968 89
all 17969
imp 17970 89
imp 17971 902
imp 17972 89
imp 17973 89
imp 17945 17974
imp 17975 89
imp 17976 89
all 17977
imp 17978 89
imp 17979 89
all 17980
imp 17981 89
imp 17982 89
all 17983
imp 17984 89
imp 17985 1384
imp 17986 89
imp 17987 89
imp 17914 17988
imp 17989 89
imp 17990 89
all 17991
imp 17992 89
imp 17993 89
all 17994
imp 17995 89
imp 17900 17996
all 17997
imp 782 9249
imp 17999 89
imp 18000 89
all 18001
imp 18002 89
imp 18003 89
all 18004
imp 18005 89
imp 18006 89
all 18007
imp 18008 89
imp 18009 935
imp 18010 89
imp 18011 89
imp 341 18012
imp 18013 89
imp 18014 89
all 18015
imp 18016 89
imp 18017 89
all 18018
imp 18019 89
imp 601 18020
all 18021
imp 18022 89
imp 597 18023
imp 18024 89
imp 18025 89
imp 393 18026
imp 18027 89
imp 18028 89
all 18029
imp 18030 89
imp 18031 89
all 18032
imp 18033 89
imp 1045 9438
imp 18035 89
imp 18036 89
all 18037
imp 18038 89
imp 18039 89
all 18040
imp 18041 89
imp 18042 89
all 18043
imp 18044 89
imp 18045 935
imp 18046 89
imp 18047 89
imp 341 18048
imp 18049 89
imp 18050 89
all 18051
imp 18052 89
imp 18053 89
all 18054
imp 18055 89
imp 976 18056
all 18057
imp 18058 89
imp 972 18059
imp 18060 89
imp 18061 89
imp 393 18062
imp 18063 89
imp 18064 89
all 18065
imp 18066 89
imp 18067 89
all 18068
imp 18069 89
imp 1266 7601
all 18071
all 18072
all 18073
all 18074
all 18075
imp 18076 1348
imp 18077 89
imp 18078 89
imp 393 18079
imp 18080 89
imp 18081 89
imp 377 18082
imp 18083 89
imp 18084 89
all 18085
imp 18086 89
imp 18087 89
all 18088
imp 18089 89
imp 18090 89
all 18091
imp 18092 89
imp 18093 89
all 18094
imp 18095 89
imp 18096 902
imp 18097 89
imp 18098 89
imp 1262 18099
imp 18100 89
imp 18101 89
all 18102
imp 18103 89
imp 18104 89
all 18105
imp 18106 89
imp 18107 89
all 18108
imp 18109 89
imp 18110 1384
imp 18111 89
imp 18112 89
imp 18070 18113
imp 18114 89
imp 18115 89
all 18116
imp 18117 89
imp 18118 89
all 18119
imp 18120 89
imp 18034 18121
all 18122
all 18123
spec 1399 406 6095
spec 18124 399 18125
spec 17998 424 18126
spec 17886 132 18127
mp 17697 18128 6095
+ 399 13558
+ 18130 8580
= 8589 18131
imp 18132 89
all 18133
imp 18134 89
imp 18135 89
all 18136
imp 18137 89
+ 406 13661
+ 18139 8602
= 8611 18140
imp 18141 89
all 18142
imp 18143 89
imp 18144 89
all 18145
imp 18146 89
+ 17 10107
= 14510 18148
imp 18149 89
all 18150
imp 18151 89
imp 18152 89
all 18153
imp 18154 89
+ 117 379
+ 18156 15862
+ 132 5878
+ 18158 18156
= 18159 1
* 51 8
+ 4948 18161
* 51 18
+ 3146 18163
= 18164 1
+ 424 18161
+ 399 18163
+ 399 55
= 18167 18168
= 1 424
refl 417
law 18171
subst 18170 417 8 6095 18172
refl 18166
law 18174
subst 18169 8 417 18173 18175
+ 1 18163
= 18164 18177
= 1 399
refl 424
law 18180
subst 18179 424 4948 6095 18181
refl 18162
law 18183
subst 18178 4948 424 18182 18184
subst 18165 18166 17518 18176 18185
+ 5 4926
+ 1 18187
= 1 18164
+ 4926 13
+ 117 132
+ 5 17
+ 18191 18192
= 18193 1
+ 1 4975
+ 17 18195
+ 5 4924
+ 117 18197
= 18198 1
+ 17 4975
+ 1 18200
+ 117 4924
+ 5 18202
= 18203 8
+ 117 25
+ 17 118
= 18205 18206
+ 132 8
+ 5 133
= 18208 18209
all 18210
spec 34 17 6095
spec 18211 5 18212
spec 18207 117 18213
refl 18201
law 18215
subst 18204 18200 18187 18214 18216
+ 117 8
+ 5 118
= 18218 18219
spec 18211 1 18212
spec 18220 4975 18221
subst 18199 18201 18188 18217 18222
+ 117 13
+ 17 18224
+ 132 18192
+ 117 18226
= 18227 118
= 18226 1
+ 1 140
+ 5 138
= 18231 8
spec 13045 5 13046
refl 18230
law 18234
subst 18232 140 4975 18233 18235
spec 13057 1 13058
spec 18210 5 18237
subst 18229 18230 18195 18236 18238
refl 18225
law 18240
subst 18228 18224 18195 18239 18241
+ 18191 1
= 18243 13052
+ 132 5
+ 18245 1
= 18246 18208
all 18247
spec 23 17 6095
spec 18248 117 18249
spec 18244 13 18250
subst 18194 18225 18196 18242 18251
subst 18194 18196 18188 18223 18252
+ 4926 18161
+ 18191 18163
= 18255 18243
= 18163 1
* 51 13
* 51 18192
= 18259 1
+ 55 379
+ 379 5878
= 18262 1
+ 1 379
+ 5 5878
= 18265 8
spec 56 5 6095
refl 18264
law 18268
subst 18266 379 5 18267 18269
+ 1 5878
= 18262 18271
spec 56 1 6095
refl 18261
law 18274
subst 18272 55 1 18273 18275
subst 18263 18264 13 18270 18276
+ 379 55
= 18161 18278
all 18279
spec 74 51 6095
spec 18280 1 18281
spec 18279 5 18282
subst 18260 18261 13 18277 18283
= 18163 55
= 25 42
spec 15 5 6095
spec 18286 1 18287
refl 18161
law 18289
subst 18285 8 13 18288 18290
subst 18257 18258 13 18284 18291
refl 18254
law 18293
subst 18256 18161 13 18292 18294
subst 18178 4948 4926 13047 18184
subst 18165 18254 18190 18295 18296
subst 18165 18190 18188 18253 18297
subst 18189 18162 18188 18298 18184
+ 4975 42
+ 4924 4975
= 18301 1
+ 1 4926
+ 5 18303
all 18220
spec 34 5 6095
spec 18305 1 18306
spec 32 4926 18307
+ 117 42
+ 5 18309
+ 132 4975
+ 17 18311
= 18312 25
= 18311 1
+ 1 4948
+ 5 3146
= 18316 8
refl 18315
law 18318
subst 18317 4948 4926 13047 18319
spec 18210 17 18237
subst 18314 18315 18303 18320 18321
refl 18310
law 18323
subst 18313 18309 18303 18322 18324
+ 4924 1
+ 17 133
= 18326 18327
= 164 18218
all 18329
spec 23 5 6095
spec 18330 117 18331
spec 18328 42 18332
subst 18302 18310 18304 18325 18333
subst 18302 18304 18188 18308 18334
+ 4975 15862
+ 4924 18156
= 18337 18326
= 18156 1
+ 1 117
= 118 18340
spec 15 17 6095
spec 18341 1 18342
= 18156 118
refl 15862
law 18345
subst 18344 55 1 18273 18346
subst 18339 25 42 18343 18347
refl 18336
law 18349
subst 18338 15862 42 18348 18350
+ 1 18156
= 18159 18352
= 18158 1
= 18158 133
refl 18156
law 18356
subst 18355 379 5 18267 18357
subst 18354 140 4975 18233 18358
refl 18157
law 18360
subst 18353 18156 4975 18359 18361
subst 18160 18336 18300 18351 18362
subst 18160 18300 18188 18335 18363
subst 18160 18188 18162 18299 18364
subst 18160 18162 17518 18186 18365
subst 18160 18157 17518 18366 18361
+ 17 1178
+ 417 6020
+ 245 363
+ 18369 18370
+ 18371 10107
= 18368 18372
imp 18373 89
all 18374
imp 18375 89
imp 18376 89
all 18377
imp 18378 89
= 1 406
subst 18380 399 3402 6095 15489
+ 417 1212
+ 18158 8602
= 18382 18383
imp 18384 89
all 18385
imp 18386 89
imp 18387 89
all 18388
imp 18389 89
+ 424 1212
+ 18370 8602
= 18391 18392
imp 18393 89
all 18394
imp 18395 89
imp 18396 89
all 18397
imp 18398 89
+ 399 1178
+ 18369 10107
= 18400 18401
imp 18402 89
all 18403
imp 18404 89
imp 18405 89
all 18406
imp 18407 89
+ 424 1178
= 18409 18148
imp 18410 89
all 18411
imp 18412 89
imp 18413 89
all 18414
imp 18415 89
+ 399 424
+ 18417 1178
+ 18369 17
+ 18419 10107
= 18418 18420
imp 18421 89
all 18422
imp 18423 89
imp 18424 89
all 18425
imp 18426 89
imp 18416 18427
imp 18408 18428
+ 424 817
+ 18430 6342
= 12117 18431
imp 18432 89
all 18433
imp 18434 89
imp 18435 89
all 18436
imp 18437 89
+ 117 2988
= 18439 6352
imp 18440 89
all 18441
imp 18442 89
imp 18443 89
all 18444
imp 18445 89
+ 616 2988
+ 18430 17
+ 18448 6342
= 18447 18449
imp 18450 89
all 18451
imp 18452 89
imp 18453 89
all 18454
imp 18455 89
imp 18446 18456
imp 18438 18457
all 18458
+ 132 2661
= 12126 18460
imp 18461 89
all 18462
imp 18463 89
imp 18464 89
all 18465
imp 18466 89
+ 117 1436
= 18468 2671
imp 18469 89
all 18470
imp 18471 89
imp 18472 89
all 18473
imp 18474 89
+ 1168 1436
+ 138 2661
= 18476 18477
imp 18478 89
all 18479
imp 18480 89
imp 18481 89
all 18482
imp 18483 89
imp 18475 18484
imp 18467 18485
all 18486
all 18487
+ 245 660
+ 132 5195
= 18489 18490
imp 18491 89
all 18492
imp 18493 89
imp 18494 89
all 18495
imp 18496 89
+ 2257 660
+ 138 5195
= 18498 18499
imp 18500 89
all 18501
imp 18502 89
imp 18503 89
all 18504
imp 18505 89
imp 10185 18506
imp 18497 18507
all 18508
all 18509
all 18510
spec 5317 603 6095
spec 18511 245 18512
spec 18488 18156 18513
spec 18459 132 18514
spec 18429 15862 18515
* 8014 5
s 18517
= 524 18518
imp 18519 89
all 18520
imp 18521 89
* 1 18518
+ 18523 417
= 17 18524
imp 18525 89
all 18526
imp 18527 89
imp 18528 89
imp 18522 18529
imp 18530 89
= 7 977
imp 18532 89
all 18533
imp 18534 89
imp 18535 14259
all 18536
imp 18537 89
imp 18531 18538
imp 18539 89
imp 18540 89
imp 393 18541
imp 18542 89
imp 18543 89
all 18544
imp 18545 89
imp 18546 89
all 18547
imp 18548 89
= 1157 18518
imp 18550 89
all 18551
imp 18552 89
+ 18523 399
= 17 18554
imp 18555 89
all 18556
imp 18557 89
imp 18558 89
imp 18553 18559
imp 18560 89
+ 5677 1
= 18562 417
imp 18563 89
all 18564
imp 18565 89
imp 18566 609
= 611 997
imp 18568 89
all 18569
imp 18570 89
= 616 805
imp 7562 654
all 18573
all 18574
* 11581 5
s 18576
= 394 18577
imp 18578 89
all 18579
imp 18580 89
* 1 18577
+ 18582 245
= 17 18583
imp 18584 89
all 18585
imp 18586 89
imp 18587 89
imp 18581 18588
imp 18589 89
imp 18590 89
imp 18575 18591
imp 18592 89
imp 18593 89
imp 629 18594
imp 18595 89
imp 18596 89
all 18597
imp 18598 89
imp 18599 89
all 18600
imp 18601 89
imp 18602 761
imp 18603 89
imp 18604 89
imp 18572 18605
imp 18606 89
imp 18607 89
all 18608
imp 18609 89
imp 18610 89
all 18611
imp 18612 89
imp 18613 89
all 18614
imp 18615 89
imp 18616 89
all 18617
imp 18618 89
imp 18571 18619
imp 18620 89
imp 18567 18621
imp 18622 89
imp 18623 8235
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
imp 18634 935
imp 18635 89
imp 18636 89
imp 341 18637
imp 18638 89
imp 18639 89
all 18640
imp 18641 89
imp 18642 89
all 18643
imp 18644 89
imp 18535 18645
all 18646
imp 18647 89
imp 18561 18648
imp 18649 89
imp 18650 89
imp 393 18651
imp 18652 89
imp 18653 89
all 18654
imp 18655 89
imp 18656 89
all 18657
imp 18658 89
= 2970 5461
imp 18660 89
all 18661
imp 18662 89
+ 5466 406
= 17 18664
imp 18665 89
all 18666
imp 18667 89
imp 18668 89
imp 18663 18669
imp 18670 89
+ 8890 1
= 18672 417
imp 18673 89
all 18674
imp 18675 89
imp 18676 609
= 611 1485
imp 18678 89
all 18679
imp 18680 89
= 616 1047
imp 7864 654
all 18683
all 18684
s 7159
* 18686 5
s 18687
= 394 18688
imp 18689 89
all 18690
imp 18691 89
* 1 18688
+ 18693 245
= 17 18694
imp 18695 89
all 18696
imp 18697 89
imp 18698 89
imp 18692 18699
imp 18700 89
imp 18701 89
imp 18685 18702
imp 18703 89
imp 18704 89
imp 629 18705
imp 18706 89
imp 18707 89
all 18708
imp 18709 89
imp 18710 89
all 18711
imp 18712 89
imp 18713 761
imp 18714 89
imp 18715 89
imp 18682 18716
imp 18717 89
imp 18718 89
all 18719
imp 18720 89
imp 18721 89
all 18722
imp 18723 89
imp 18724 89
all 18725
imp 18726 89
imp 18727 89
all 18728
imp 18729 89
imp 18681 18730
imp 18731 89
imp 18677 18732
imp 18733 89
imp 18734 14276
imp 18735 89
imp 18736 89
all 18737
imp 18738 89
imp 18739 89
all 18740
imp 18741 89
imp 18742 89
all 18743
imp 18744 89
imp 18745 935
imp 18746 89
imp 18747 89
imp 341 18748
imp 18749 89
imp 18750 89
all 18751
imp 18752 89
imp 18753 89
all 18754
imp 18755 89
imp 6337 18756
all 18757
imp 18758 89
imp 18671 18759
imp 18760 89
imp 18761 89
imp 393 18762
imp 18763 89
imp 18764 89
all 18765
imp 18766 89
imp 18767 89
all 18768
imp 18769 89
= 2191 5461
imp 18771 89
all 18772
imp 18773 89
+ 5466 424
= 17 18775
imp 18776 89
all 18777
imp 18778 89
imp 18779 89
imp 18774 18780
imp 18781 89
imp 6337 14298
all 18783
imp 18784 89
imp 18782 18785
imp 18786 89
imp 18787 89
imp 393 18788
imp 18789 89
imp 18790 89
all 18791
imp 18792 89
imp 18793 89
all 18794
imp 18795 89
= 416 1213
imp 18797 89
all 18798
imp 18799 89
+ 1218 117
= 17 18801
imp 18802 89
all 18803
imp 18804 89
imp 18805 89
imp 18800 18806
imp 18807 89
imp 18808 17748
imp 18809 89
imp 18810 89
imp 393 18811
imp 18812 89
imp 18813 89
all 18814
imp 18815 89
imp 18816 89
all 18817
imp 18818 89
+ 417 5878
+ 18820 10107
= 18400 18821
imp 18822 89
all 18823
imp 18824 89
imp 18825 89
all 18826
imp 18827 89
imp 18819 18828
imp 18796 18829
imp 18770 18830
= 1417 5430
imp 18832 89
all 18833
imp 18834 89
+ 5435 845
= 17 18836
imp 18837 89
all 18838
imp 18839 89
imp 18840 89
imp 18835 18841
imp 18842 89
imp 2656 14844
all 18844
imp 18845 89
imp 18843 18846
imp 18847 89
imp 18848 89
imp 393 18849
imp 18850 89
imp 18851 89
all 18852
imp 18853 89
imp 18854 89
all 18855
imp 18856 89
= 244 5430
imp 18858 89
all 18859
imp 18860 89
+ 5435 132
= 17 18862
imp 18863 89
all 18864
imp 18865 89
imp 18866 89
imp 18861 18867
imp 18868 89
imp 2656 10815
all 18870
imp 18871 89
imp 18869 18872
imp 18873 89
imp 18874 89
imp 393 18875
imp 18876 89
imp 18877 89
all 18878
imp 18879 89
imp 18880 89
all 18881
imp 18882 89
= 416 1179
imp 18884 89
all 18885
imp 18886 89
+ 1184 117
= 17 18888
imp 18889 89
all 18890
imp 18891 89
imp 18892 89
imp 18887 18893
imp 18894 89
imp 4122 8799
all 18896
imp 18897 89
imp 18895 18898
imp 18899 89
imp 18900 89
imp 393 18901
imp 18902 89
imp 18903 89
all 18904
imp 18905 89
imp 18906 89
all 18907
imp 18908 89
+ 5879 6342
= 12117 18910
imp 18911 89
all 18912
imp 18913 89
imp 18914 89
all 18915
imp 18916 89
imp 18909 18917
imp 18883 18918
imp 18857 18919
all 18920
imp 5190 14892
all 18922
imp 18923 89
imp 16986 18924
imp 18925 89
imp 18926 89
imp 393 18927
imp 18928 89
imp 18929 89
all 18930
imp 18931 89
imp 18932 89
all 18933
imp 18934 89
imp 5190 11144
all 18936
imp 18937 89
imp 8638 18938
imp 18939 89
imp 18940 89
imp 393 18941
imp 18942 89
imp 18943 89
all 18944
imp 18945 89
imp 18946 89
all 18947
imp 18948 89
= 416 2989
imp 18950 89
all 18951
imp 18952 89
+ 2994 117
= 17 18954
imp 18955 89
all 18956
imp 18957 89
imp 18958 89
imp 18953 18959
imp 18960 89
= 7 988
imp 18962 89
all 18963
imp 18964 89
imp 18965 9460
all 18966
imp 18967 89
imp 18961 18968
imp 18969 89
imp 18970 89
imp 393 18971
imp 18972 89
imp 18973 89
all 18974
imp 18975 89
imp 18976 89
all 18977
imp 18978 89
+ 132 1436
+ 5879 2661
= 18980 18981
imp 18982 89
all 18983
imp 18984 89
imp 18985 89
all 18986
imp 18987 89
imp 18979 18988
imp 18949 18989
imp 18935 18990
all 18991
all 18992
spec 18993 245 6095
spec 18921 117 18994
spec 18831 5 18995
mp 18659 18996 6095
mp 18549 18997 6095
mp 17544 18998 6095
mp 18399 18516 18999
= 6979 977
imp 19001 89
all 19002
imp 19003 89
imp 19004 609
= 978 465
imp 19006 89
all 19007
imp 19008 89
+ 1435 117
= 19010 658
= 244 5679
imp 19012 89
all 19013
imp 19014 89
+ 5684 132
= 17 19016
imp 19017 89
all 19018
imp 19019 89
imp 19020 89
imp 19015 19021
imp 19022 89
imp 19023 89
imp 5676 19024
imp 19025 89
imp 19026 89
imp 629 19027
imp 19028 89
imp 19029 89
all 19030
imp 19031 89
imp 19032 89
all 19033
imp 19034 89
imp 19035 758
imp 19036 89
imp 19037 89
imp 7022 19038
imp 19039 89
imp 19040 89
imp 19011 19041
imp 19042 89
imp 19043 89
all 19044
imp 19045 89
imp 19046 89
all 19047
imp 19048 89
imp 19049 89
all 19050
imp 19051 89
imp 19052 89
all 19053
imp 19054 89
imp 19009 19055
imp 19056 89
imp 19005 19057
imp 19058 89
imp 13285 6750
all 19060
all 19061
all 19062
all 19063
all 19064
= 524 13293
imp 19066 89
all 19067
imp 19068 89
+ 13298 417
= 132 19070
imp 19071 89
all 19072
imp 19073 89
imp 19074 89
imp 19069 19075
imp 19076 89
imp 19077 16425
imp 19078 89
imp 19079 89
imp 19065 19080
imp 19081 89
imp 19082 89
imp 393 19083
imp 19084 89
imp 19085 89
imp 377 19086
imp 19087 89
imp 19088 89
all 19089
imp 19090 89
imp 19091 89
all 19092
imp 19093 89
imp 19094 89
all 19095
imp 19096 89
imp 19097 89
all 19098
imp 19099 89
imp 19100 5847
imp 19101 89
imp 19102 89
imp 19059 19103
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
= 16224 977
imp 19115 89
all 19116
imp 19117 89
imp 19118 609
= 978 1177
imp 19120 89
all 19121
imp 19122 89
= 19010 659
imp 16248 19038
imp 19125 89
imp 19126 89
imp 19124 19127
imp 19128 89
imp 19129 89
all 19130
imp 19131 89
imp 19132 89
all 19133
imp 19134 89
imp 19135 89
all 19136
imp 19137 89
imp 19138 89
all 19139
imp 19140 89
imp 19123 19141
imp 19142 89
imp 19119 19143
imp 19144 89
= 424 70
imp 19146 89
imp 19100 19147
imp 19148 89
imp 19149 89
imp 19145 19150
imp 19151 89
imp 19152 89
all 19153
imp 19154 89
imp 19155 89
all 19156
imp 19157 89
imp 19158 89
all 19159
imp 19160 89
= 15979 1177
imp 19162 89
all 19163
imp 19164 89
imp 19165 609
= 6979 2648
imp 19167 89
all 19168
imp 19169 89
+ 659 117
= 19171 1268
= 244 8907
imp 19173 89
all 19174
imp 19175 89
+ 8912 132
= 17 19177
imp 19178 89
all 19179
imp 19180 89
imp 19181 89
imp 19176 19182
imp 19183 89
imp 19184 89
imp 16237 19185
imp 19186 89
imp 19187 89
imp 629 19188
imp 19189 89
imp 19190 89
all 19191
imp 19192 89
imp 19193 89
all 19194
imp 19195 89
imp 19196 758
imp 19197 89
imp 19198 89
imp 16003 19199
imp 19200 89
imp 19201 89
imp 19172 19202
imp 19203 89
imp 19204 89
all 19205
imp 19206 89
imp 19207 89
all 19208
imp 19209 89
imp 19210 89
all 19211
imp 19212 89
imp 19213 89
all 19214
imp 19215 89
imp 19170 19216
imp 19217 89
imp 19166 19218
imp 19219 89
imp 13382 7189
all 19221
all 19222
all 19223
all 19224
all 19225
= 524 13390
imp 19227 89
all 19228
imp 19229 89
+ 13395 417
= 132 19231
imp 19232 89
all 19233
imp 19234 89
imp 19235 89
imp 19230 19236
imp 19237 89
imp 19238 13404
imp 19239 89
imp 19240 89
imp 19226 19241
imp 19242 89
imp 19243 89
imp 393 19244
imp 19245 89
imp 19246 89
imp 377 19247
imp 19248 89
imp 19249 89
all 19250
imp 19251 89
imp 19252 89
all 19253
imp 19254 89
imp 19255 89
all 19256
imp 19257 89
imp 19258 89
all 19259
imp 19260 89
= 399 70
imp 19262 89
imp 19261 19263
imp 19264 89
imp 19265 89
imp 19220 19266
imp 19267 89
imp 19268 89
all 19269
imp 19270 89
imp 19271 89
all 19272
imp 19273 89
imp 19274 89
all 19275
imp 19276 89
= 7082 1177
imp 19278 89
all 19279
imp 19280 89
imp 19281 609
= 6979 483
imp 19283 89
all 19284
imp 19285 89
= 19171 1267
imp 7125 19199
imp 19288 89
imp 19289 89
imp 19287 19290
imp 19291 89
imp 19292 89
all 19293
imp 19294 89
imp 19295 89
all 19296
imp 19297 89
imp 19298 89
all 19299
imp 19300 89
imp 19301 89
all 19302
imp 19303 89
imp 19286 19304
imp 19305 89
imp 19282 19306
imp 19307 89
= 417 70
imp 19309 89
imp 19261 19310
imp 19311 89
imp 19312 89
imp 19308 19313
imp 19314 89
imp 19315 89
all 19316
imp 19317 89
imp 19318 89
all 19319
imp 19320 89
imp 19321 89
all 19322
imp 19323 89
+ 245 5878
+ 19325 10107
= 18409 19326
imp 19327 89
all 19328
imp 19329 89
imp 19330 89
all 19331
imp 19332 89
imp 17874 19333
imp 19324 19334
imp 19277 19335
= 16306 2648
imp 19337 89
all 19338
imp 19339 89
imp 19340 609
= 7082 1435
imp 19342 89
all 19343
imp 19344 89
+ 1268 117
= 19346 997
= 244 9568
imp 19348 89
all 19349
imp 19350 89
+ 9573 132
= 17 19352
imp 19353 89
all 19354
imp 19355 89
imp 19356 89
imp 19351 19357
imp 19358 89
imp 19359 89
imp 15992 19360
imp 19361 89
imp 19362 89
imp 629 19363
imp 19364 89
imp 19365 89
all 19366
imp 19367 89
imp 19368 89
all 19369
imp 19370 89
imp 19371 758
imp 19372 89
imp 19373 89
imp 16340 19374
imp 19375 89
imp 19376 89
imp 19347 19377
imp 19378 89
imp 19379 89
all 19380
imp 19381 89
imp 19382 89
all 19383
imp 19384 89
imp 19385 89
all 19386
imp 19387 89
imp 19388 89
all 19389
imp 19390 89
imp 19345 19391
imp 19392 89
imp 19341 19393
imp 19394 89
imp 13513 7300
all 19396
all 19397
all 19398
all 19399
all 19400
imp 19401 13537
imp 19402 89
imp 19403 89
imp 393 19404
imp 19405 89
imp 19406 89
imp 377 19407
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
imp 19418 89
all 19419
imp 19420 89
= 406 70
imp 19422 89
imp 19421 19423
imp 19424 89
imp 19425 89
imp 19395 19426
imp 19427 89
imp 19428 89
all 19429
imp 19430 89
imp 19431 89
all 19432
imp 19433 89
imp 19434 89
all 19435
imp 19436 89
= 7452 2648
imp 19438 89
all 19439
imp 19440 89
imp 19441 609
= 7082 988
imp 19443 89
all 19444
imp 19445 89
= 19346 630
imp 7495 19374
imp 19448 89
imp 19449 89
imp 19447 19450
imp 19451 89
imp 19452 89
all 19453
imp 19454 89
imp 19455 89
all 19456
imp 19457 89
imp 19458 89
all 19459
imp 19460 89
imp 19461 89
all 19462
imp 19463 89
imp 19446 19464
imp 19465 89
imp 19442 19466
imp 19467 89
imp 19421 5863
imp 19469 89
imp 19470 89
imp 19468 19471
imp 19472 89
imp 19473 89
all 19474
imp 19475 89
imp 19476 89
all 19477
imp 19478 89
imp 19479 89
all 19480
imp 19481 89
= 7452 483
imp 19483 89
all 19484
imp 19485 89
imp 19486 609
+ 483 1
= 19488 988
imp 19489 89
all 19490
imp 19491 89
+ 1267 117
= 19493 630
= 244 7100
imp 19495 89
all 19496
imp 19497 89
+ 7105 132
= 17 19499
imp 19500 89
all 19501
imp 19502 89
imp 19503 89
imp 19498 19504
imp 19505 89
imp 19506 89
imp 7099 19507
imp 19508 89
imp 19509 89
imp 629 19510
imp 19511 89
imp 19512 89
all 19513
imp 19514 89
imp 19515 89
all 19516
imp 19517 89
imp 19518 758
imp 19519 89
imp 19520 89
imp 7495 19521
imp 19522 89
imp 19523 89
imp 19494 19524
imp 19525 89
imp 19526 89
all 19527
imp 19528 89
imp 19529 89
all 19530
imp 19531 89
imp 19532 89
all 19533
imp 19534 89
imp 19535 89
all 19536
imp 19537 89
imp 19492 19538
imp 19539 89
imp 19487 19540
imp 19541 89
imp 12517 7300
all 19543
all 19544
all 19545
all 19546
all 19547
imp 19548 12567
imp 19549 89
imp 19550 89
imp 393 19551
imp 19552 89
imp 19553 89
imp 377 19554
imp 19555 89
imp 19556 89
all 19557
imp 19558 89
imp 19559 89
all 19560
imp 19561 89
imp 19562 89
all 19563
imp 19564 89
imp 19565 89
all 19566
imp 19567 89
imp 19568 902
imp 19569 89
imp 19570 89
imp 19542 19571
imp 19572 89
imp 19573 89
all 19574
imp 19575 89
imp 19576 89
all 19577
imp 19578 89
imp 19579 89
all 19580
imp 19581 89
= 12236 18910
imp 19583 89
all 19584
imp 19585 89
imp 19586 89
all 19587
imp 19588 89
imp 19582 19589
imp 19482 19590
imp 19437 19591
all 19592
= 16561 1435
imp 19594 89
all 19595
imp 19596 89
imp 19597 609
= 7452 659
imp 19599 89
all 19600
imp 19601 89
= 8823 1485
imp 16595 8858
imp 19604 89
imp 19605 89
imp 19603 19606
imp 19607 89
imp 19608 89
all 19609
imp 19610 89
imp 19611 89
all 19612
imp 19613 89
imp 19614 89
all 19615
imp 19616 89
imp 19617 89
all 19618
imp 19619 89
imp 19602 19620
imp 19621 89
imp 19598 19622
imp 19623 89
imp 8883 7601
all 19625
all 19626
all 19627
all 19628
all 19629
imp 19630 8924
imp 19631 89
imp 19632 89
imp 393 19633
imp 19634 89
imp 19635 89
imp 377 19636
imp 19637 89
imp 19638 89
all 19639
imp 19640 89
imp 19641 89
all 19642
imp 19643 89
imp 19644 89
all 19645
imp 19646 89
imp 19647 89
all 19648
imp 19649 89
imp 19650 5847
imp 19651 89
imp 19652 89
imp 19624 19653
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
= 7754 1435
imp 19665 89
all 19666
imp 19667 89
imp 19668 609
= 7452 658
imp 19670 89
all 19671
imp 19672 89
= 8823 1484
imp 7797 8858
imp 19675 89
imp 19676 89
imp 19674 19677
imp 19678 89
imp 19679 89
all 19680
imp 19681 89
imp 19682 89
all 19683
imp 19684 89
imp 19685 89
all 19686
imp 19687 89
imp 19688 89
all 19689
imp 19690 89
imp 19673 19691
imp 19692 89
imp 19669 19693
imp 19694 89
imp 19650 5863
imp 19696 89
imp 19697 89
imp 19695 19698
imp 19699 89
imp 19700 89
all 19701
imp 19702 89
imp 19703 89
all 19704
imp 19705 89
imp 19706 89
all 19707
imp 19708 89
= 7754 988
imp 19710 89
all 19711
imp 19712 89
imp 19713 609
+ 988 1
= 19715 658
imp 19716 89
all 19717
imp 19718 89
+ 630 117
= 19720 1484
= 244 7470
imp 19722 89
all 19723
imp 19724 89
+ 7475 132
= 17 19726
imp 19727 89
all 19728
imp 19729 89
imp 19730 89
imp 19725 19731
imp 19732 89
imp 19733 89
imp 7469 19734
imp 19735 89
imp 19736 89
imp 629 19737
imp 19738 89
imp 19739 89
all 19740
imp 19741 89
imp 19742 89
all 19743
imp 19744 89
imp 19745 758
imp 19746 89
imp 19747 89
imp 7797 19748
imp 19749 89
imp 19750 89
imp 19721 19751
imp 19752 89
imp 19753 89
all 19754
imp 19755 89
imp 19756 89
all 19757
imp 19758 89
imp 19759 89
all 19760
imp 19761 89
imp 19762 89
all 19763
imp 19764 89
imp 19719 19765
imp 19766 89
imp 19714 19767
imp 19768 89
imp 12662 7601
all 19770
all 19771
all 19772
all 19773
all 19774
imp 19775 12712
imp 19776 89
imp 19777 89
imp 393 19778
imp 19779 89
imp 19780 89
imp 377 19781
imp 19782 89
imp 19783 89
all 19784
imp 19785 89
imp 19786 89
all 19787
imp 19788 89
imp 19789 89
all 19790
imp 19791 89
imp 19792 89
all 19793
imp 19794 89
imp 19795 902
imp 19796 89
imp 19797 89
imp 19769 19798
imp 19799 89
imp 19800 89
all 19801
imp 19802 89
imp 19803 89
all 19804
imp 19805 89
imp 19806 89
all 19807
imp 19808 89
imp 19809 18988
imp 19709 19810
imp 19664 19811
all 19812
all 19813
+ 11187 1
= 19815 2190
imp 19816 89
all 19817
imp 19818 89
imp 19819 609
= 2191 1268
imp 19821 89
all 19822
imp 19823 89
= 5423 788
imp 7261 654
all 19826
all 19827
* 11388 5
s 19829
= 394 19830
imp 19831 89
all 19832
imp 19833 89
* 1 19830
+ 19835 245
= 17 19836
imp 19837 89
all 19838
imp 19839 89
imp 19840 89
imp 19834 19841
imp 19842 89
imp 19843 89
imp 19828 19844
imp 19845 89
imp 19846 89
imp 629 19847
imp 19848 89
imp 19849 89
all 19850
imp 19851 89
imp 19852 89
all 19853
imp 19854 89
imp 19855 5489
imp 19856 89
imp 19857 89
imp 19825 19858
imp 19859 89
imp 19860 89
all 19861
imp 19862 89
imp 19863 89
all 19864
imp 19865 89
imp 19866 89
all 19867
imp 19868 89
imp 19869 89
all 19870
imp 19871 89
imp 19824 19872
imp 19873 89
imp 19820 19874
imp 19875 89
imp 5514 7903
all 19877
all 19878
all 19879
all 19880
all 19881
imp 19882 5538
imp 19883 89
imp 19884 89
imp 393 19885
imp 19886 89
imp 19887 89
imp 377 19888
imp 19889 89
imp 19890 89
all 19891
imp 19892 89
imp 19893 89
all 19894
imp 19895 89
imp 19896 89
all 19897
imp 19898 89
imp 19899 89
all 19900
imp 19901 89
imp 19902 5847
imp 19903 89
imp 19904 89
imp 19876 19905
imp 19906 89
imp 19907 89
all 19908
imp 19909 89
imp 19910 89
all 19911
imp 19912 89
imp 19913 89
all 19914
imp 19915 89
= 8057 2190
imp 19917 89
all 19918
imp 19919 89
imp 19920 609
= 2191 1267
imp 19922 89
all 19923
imp 19924 89
= 5423 787
imp 8100 5489
imp 19927 89
imp 19928 89
imp 19926 19929
imp 19930 89
imp 19931 89
all 19932
imp 19933 89
imp 19934 89
all 19935
imp 19936 89
imp 19937 89
all 19938
imp 19939 89
imp 19940 89
all 19941
imp 19942 89
imp 19925 19943
imp 19944 89
imp 19921 19945
imp 19946 89
imp 19902 5863
imp 19948 89
imp 19949 89
imp 19947 19950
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
+ 132 660
= 19962 15007
imp 19963 89
all 19964
imp 19965 89
imp 19966 89
all 19967
imp 19968 89
imp 9889 19969
imp 19961 19970
imp 19916 19971
all 19972
all 19973
all 19974
imp 5514 8206
all 19976
all 19977
all 19978
all 19979
all 19980
imp 19981 5538
imp 19982 89
imp 19983 89
imp 393 19984
imp 19985 89
imp 19986 89
imp 377 19987
imp 19988 89
imp 19989 89
all 19990
imp 19991 89
imp 19992 89
all 19993
imp 19994 89
imp 19995 89
all 19996
imp 19997 89
imp 19998 89
all 19999
imp 20000 89
imp 20001 5847
imp 20002 89
imp 20003 89
imp 5510 20004
imp 20005 89
imp 20006 89
all 20007
imp 20008 89
imp 20009 89
all 20010
imp 20011 89
imp 20012 89
all 20013
imp 20014 89
imp 20001 5863
imp 20016 89
imp 20017 89
imp 5605 20018
imp 20019 89
imp 20020 89
all 20021
imp 20022 89
imp 20023 89
all 20024
imp 20025 89
imp 20026 89
all 20027
imp 20028 89
imp 10086 15087
imp 20029 20030
imp 20015 20031
all 20032
all 20033
all 20034
all 20035
spec 5895 602 6095
spec 20036 845 20037
spec 19975 406 20038
spec 19814 132 20039
spec 19593 17 20040
spec 19336 1 20041
mp 19161 20042 6095
mp 19114 20043 6095
mp 17659 20044 6095
mp 18390 19000 20045
subst 18379 3402 399 18381 20046
subst 18155 18157 17518 18367 20047
intro 20048
mp 17660 6095 6095
intro 20050
intro 20051
mp 17662 6095 20052
intro 20053
dne 20054
mp 17660 20049 20055
intro 20056
mp 17659 6095 6095
intro 20058
intro 20059
mp 17662 6095 20060
intro 20061
dne 20062
mp 17659 20057 20063
intro 20064
mp 17663 6095 6095
intro 20066
intro 20067
mp 17665 6095 20068
intro 20069
dne 20070
mp 17663 20065 20071
intro 20072
mp 17544 6095 6095
intro 20074
intro 20075
mp 17665 6095 20076
intro 20077
dne 20078
mp 17544 20073 20079
intro 20080
mp 17666 20081 6095
mp 18147 6095 20082
intro 20083
gen 20084
mp 17668 6095 20085
intro 20086
dne 20087
mp 18138 6095 20088
intro 20089
gen 20090
mp 17671 18129 20091
intro 20092
dne 20093
intro 20094
mp 17025 6095 14145
intro 20096
dne 20097
mp 8959 20095 20098
intro 20099
mp 17024 6095 6095
intro 20101
intro 20102
mp 17025 6095 20103
intro 20104
dne 20105
mp 17024 20100 20106
intro 20107
mp 17026 6095 6095
intro 20109
intro 20110
mp 17028 6095 20111
intro 20112
dne 20113
mp 17026 20108 20114
intro 20115
mp 16902 6095 6095
intro 20117
intro 20118
mp 17028 6095 20119
intro 20120
dne 20121
mp 16902 20116 20122
intro 20123
mp 17029 20124 6095
mp 17526 6095 20125
intro 20126
gen 20127
mp 17031 6095 20128
intro 20129
dne 20130
mp 17517 6095 20131
intro 20132
gen 20133
mp 17034 17508 20134
intro 20135
dne 20136
intro 20137
mp 16202 6095 15533
intro 20139
dne 20140
mp 14214 20138 20141
intro 20142
mp 16201 6095 6095
intro 20144
intro 20145
mp 16202 6095 20146
intro 20147
dne 20148
mp 16201 20143 20149
intro 20150
mp 16203 6095 6095
intro 20152
intro 20153
mp 16205 6095 20154
intro 20155
dne 20156
mp 16203 20151 20157
intro 20158
mp 16060 6095 6095
intro 20160
intro 20161
mp 16205 6095 20162
intro 20163
dne 20164
mp 16060 20159 20165
intro 20166
mp 16206 20167 6095
mp 16884 6095 20168
intro 20169
gen 20170
mp 16208 6095 20171
intro 20172
dne 20173
mp 16875 6095 20174
intro 20175
gen 20176
mp 16211 16867 20177
intro 20178
dne 20179
intro 20180
intro 20181
intro 20182
gen 20183
gen 20184
gen 20185
intro 20186
gen 20187
mp 15717 15966 20188
gen 20189
gen 20190
mp 5966 15626 20191
intro 20192
= 604 846
imp 20194 89
all 20195
imp 20196 89
imp 20197 609
= 1417 602
imp 20199 89
all 20200
imp 20201 89
= 16408 465
imp 686 16451
imp 20204 89
imp 20205 89
imp 20203 20206
imp 20207 89
imp 20208 89
all 20209
imp 20210 89
imp 20211 89
all 20212
imp 20213 89
imp 20214 89
all 20215
imp 20216 89
imp 20217 89
all 20218
imp 20219 89
imp 20202 20220
imp 20221 89
imp 20198 20222
imp 20223 89
imp 16520 19147
imp 20225 89
imp 20226 89
imp 20224 20227
imp 20228 89
imp 20229 89
all 20230
imp 20231 89
imp 20232 89
all 20233
imp 20234 89
imp 20235 89
all 20236
= 406 69
imp 20238 89
imp 17645 20239
imp 20240 89
imp 20241 89
imp 17604 20242
imp 20243 89
imp 20244 89
all 20245
imp 20246 89
imp 20247 89
all 20248
imp 20249 89
imp 20250 89
all 20251
+ 845 14527
+ 20253 10107
= 14510 20254
imp 20255 89
all 20256
imp 20257 89
imp 20258 89
all 20259
imp 20260 89
+ 602 14546
+ 20262 6342
= 14519 20263
imp 20264 89
all 20265
imp 20266 89
imp 20267 89
all 20268
imp 20269 89
+ 690 15298
+ 20271 2661
= 14545 20272
imp 20273 89
all 20274
imp 20275 89
imp 20276 89
all 20277
imp 20278 89
* 17 379
+ 845 20280
* 117 5878
+ 602 20282
= 20283 1
* 51 69
+ 845 20285
* 51 1719
+ 602 20287
+ 602 55
= 20288 20289
= 1 845
subst 20291 406 69 6095 13009
refl 20286
law 20293
subst 20290 69 406 20292 20294
* 5 17
+ 20296 845
= 1 20288
= 20288 1
+ 845 20296
+ 602 1
+ 1 602
= 20301 20302
spec 15 845 6095
spec 20303 20296 20304
= 20288 20301
= 20287 1
* 51 20296
spec 56 20296 6095
= 20287 55
= 1640 13126
spec 66 17 6095
spec 20311 5 20312
refl 20285
law 20314
subst 20310 69 20296 20313 20315
subst 20307 20308 20296 20309 20316
subst 20306 20285 20296 20317 20294
subst 20299 20300 20297 20305 20318
subst 20298 20286 20297 20319 20294
= 20283 20301
= 20282 1
= 20282 1640
refl 20280
law 20324
subst 20323 379 5 18267 20325
subst 20322 69 20296 20313 20326
refl 20281
law 20328
subst 20321 20280 20296 20327 20329
subst 20284 20300 20297 20305 20330
subst 20284 20297 20286 20320 20331
subst 20284 20286 20253 20295 20332
+ 17 660
* 245 6020
+ 479 20335
+ 20336 5195
= 20334 20337
imp 20338 89
all 20339
imp 20340 89
imp 20341 89
all 20342
imp 20343 89
* 17 417
+ 845 20345
= 1 690
= 690 1
* 399 417
= 5009 1
+ 17 245
* 20351 417
+ 117 417
* 20353 424
= 20354 1
* 245 417
+ 20356 20345
* 417 424
* 117 424
+ 20358 20359
= 20360 1
+ 5382 20345
* 417 132
+ 20363 20359
+ 1 20359
= 20364 20365
= 1 602
subst 20367 845 5382 6095 14784
refl 20362
law 20369
subst 20366 5382 845 20368 20370
+ 5285 20359
= 20360 20372
= 424 132
= 417 117
imp 20375 89
imp 20374 20376
= 2970 13293
imp 20378 89
all 20379
imp 20380 89
+ 13298 406
= 132 20382
imp 20383 89
all 20384
imp 20385 89
imp 20386 89
imp 20381 20387
imp 20388 89
= 1157 10458
imp 20390 89
all 20391
imp 20392 89
+ 10463 399
= 17 20394
imp 20395 89
all 20396
imp 20397 89
imp 20398 89
imp 20393 20399
imp 20400 89
imp 20401 89
imp 20389 20402
imp 20403 89
imp 20404 89
imp 19065 20405
imp 20406 89
imp 20407 89
imp 393 20408
imp 20409 89
imp 20410 89
imp 377 20411
imp 20412 89
imp 20413 89
all 20414
imp 20415 89
imp 20416 89
all 20417
imp 20418 89
imp 20419 89
all 20420
imp 20421 89
imp 20422 89
all 20423
imp 20424 89
= 4221 13293
imp 20426 89
all 20427
imp 20428 89
+ 13298 690
= 132 20430
imp 20431 89
all 20432
imp 20433 89
imp 20434 89
imp 20429 20435
imp 20436 89
imp 12502 89
imp 20437 20438
imp 20439 89
imp 20440 89
imp 19065 20441
imp 20442 89
imp 20443 89
imp 393 20444
imp 20445 89
imp 20446 89
imp 377 20447
imp 20448 89
imp 20449 89
all 20450
imp 20451 89
imp 20452 89
all 20453
imp 20454 89
imp 20455 89
all 20456
imp 20457 89
imp 20458 89
all 20459
imp 20460 89
= 978 13390
imp 20462 89
all 20463
imp 20464 89
+ 13395 479
= 132 20466
imp 20467 89
all 20468
imp 20469 89
imp 20470 89
imp 20465 20471
imp 20472 89
= 4221 11515
imp 20474 89
all 20475
imp 20476 89
+ 11520 690
= 17 20478
imp 20479 89
all 20480
imp 20481 89
imp 20482 89
imp 20477 20483
imp 20484 89
imp 20485 89
imp 20473 20486
imp 20487 89
imp 20488 89
imp 19226 20489
imp 20490 89
imp 20491 89
imp 393 20492
imp 20493 89
imp 20494 89
imp 377 20495
imp 20496 89
imp 20497 89
all 20498
imp 20499 89
imp 20500 89
all 20501
imp 20502 89
imp 20503 89
all 20504
imp 20505 89
imp 20506 89
all 20507
imp 20508 89
= 1417 13390
imp 20510 89
all 20511
imp 20512 89
+ 13395 845
= 132 20514
imp 20515 89
all 20516
imp 20517 89
imp 20518 89
imp 20513 20519
imp 20520 89
imp 20521 13404
imp 20522 89
imp 20523 89
imp 19226 20524
imp 20525 89
imp 20526 89
imp 393 20527
imp 20528 89
imp 20529 89
imp 377 20530
imp 20531 89
imp 20532 89
all 20533
imp 20534 89
imp 20535 89
all 20536
imp 20537 89
imp 20538 89
all 20539
imp 20540 89
imp 20541 89
all 20542
imp 20543 89
= 399 245
= 424 1
imp 20546 89
imp 20545 20547
imp 20548 89
imp 20544 20549
imp 20509 20550
= 6979 13521
imp 20552 89
all 20553
imp 20554 89
+ 13526 465
= 132 20556
imp 20557 89
all 20558
imp 20559 89
imp 20560 89
imp 20555 20561
imp 20562 89
= 978 5679
imp 20564 89
all 20565
imp 20566 89
+ 5684 479
= 17 20568
imp 20569 89
all 20570
imp 20571 89
imp 20572 89
imp 20567 20573
imp 20574 89
imp 20575 89
imp 20563 20576
imp 20577 89
imp 20578 89
imp 19401 20579
imp 20580 89
imp 20581 89
imp 393 20582
imp 20583 89
imp 20584 89
imp 377 20585
imp 20586 89
imp 20587 89
all 20588
imp 20589 89
imp 20590 89
all 20591
imp 20592 89
imp 20593 89
all 20594
imp 20595 89
imp 20596 89
all 20597
imp 20598 89
= 406 5
= 399 1
imp 20601 89
imp 20600 20602
imp 20603 89
imp 19421 20604
imp 20599 20605
all 20606
= 7082 8892
imp 20608 89
all 20609
imp 20610 89
+ 8897 483
= 132 20612
imp 20613 89
all 20614
imp 20615 89
imp 20616 89
imp 20611 20617
imp 20618 89
= 2191 8907
imp 20620 89
all 20621
imp 20622 89
+ 8912 424
= 17 20624
imp 20625 89
all 20626
imp 20627 89
imp 20628 89
imp 20623 20629
imp 20630 89
imp 20631 89
imp 20619 20632
imp 20633 89
imp 20634 89
imp 19630 20635
imp 20636 89
imp 20637 89
imp 393 20638
imp 20639 89
imp 20640 89
imp 377 20641
imp 20642 89
imp 20643 89
all 20644
imp 20645 89
imp 20646 89
all 20647
imp 20648 89
imp 20649 89
all 20650
imp 20651 89
imp 20652 89
all 20653
imp 20654 89
= 845 5
imp 20656 3814
imp 20657 89
imp 19650 20658
imp 20655 20659
all 20660
all 20661
imp 9544 7903
all 20663
all 20664
all 20665
all 20666
all 20667
= 1157 9553
imp 20669 89
all 20670
imp 20671 89
+ 9558 399
= 132 20673
imp 20674 89
all 20675
imp 20676 89
imp 20677 89
imp 20672 20678
imp 20679 89
= 2191 9568
imp 20681 89
all 20682
imp 20683 89
+ 9573 424
= 17 20685
imp 20686 89
all 20687
imp 20688 89
imp 20689 89
imp 20684 20690
imp 20691 89
imp 20692 89
imp 20680 20693
imp 20694 89
imp 20695 89
imp 20668 20696
imp 20697 89
imp 20698 89
imp 393 20699
imp 20700 89
imp 20701 89
imp 377 20702
imp 20703 89
imp 20704 89
all 20705
imp 20706 89
imp 20707 89
all 20708
imp 20709 89
imp 20710 89
all 20711
imp 20712 89
imp 20713 89
all 20714
imp 20715 89
imp 20668 9585
imp 20717 89
imp 20718 89
imp 393 20719
imp 20720 89
imp 20721 89
imp 377 20722
imp 20723 89
imp 20724 89
all 20725
imp 20726 89
imp 20727 89
all 20728
imp 20729 89
imp 20730 89
all 20731
imp 20732 89
imp 20733 89
all 20734
imp 20735 89
imp 20736 3816
imp 20716 20737
all 20738
all 20739
all 20740
imp 10334 3986
imp 20742 89
imp 20743 89
imp 393 20744
imp 20745 89
imp 20746 89
imp 377 20747
imp 20748 89
imp 20749 89
all 20750
imp 20751 89
imp 20752 89
all 20753
imp 20754 89
imp 20755 89
all 20756
imp 20757 89
imp 20758 89
all 20759
imp 20760 89
imp 10354 3816
imp 20761 20762
all 20763
all 20764
all 20765
all 20766
+ 800 3915
+ 20768 9191
= 20769 9194
imp 20770 89
all 20771
imp 20772 89
imp 20773 89
all 20774
imp 20775 89
+ 3928 818
+ 20777 9191
= 20778 9203
imp 20779 89
all 20780
imp 20781 89
imp 20782 89
all 20783
imp 20784 89
imp 20785 89
imp 20776 20786
imp 20787 89
imp 20788 89
imp 9190 20789
imp 20790 89
imp 464 20791
imp 449 20792
imp 433 20793
imp 415 20794
imp 3905 20795
all 20796
all 20797
all 20798
all 20799
all 20800
imp 20801 3986
imp 20802 89
imp 20803 89
imp 393 20804
imp 20805 89
imp 20806 89
imp 377 20807
imp 20808 89
imp 20809 89
all 20810
imp 20811 89
imp 20812 89
all 20813
imp 20814 89
imp 20815 89
all 20816
imp 20817 89
imp 20818 89
all 20819
imp 20820 89
imp 20801 4804
imp 20822 89
imp 20823 89
imp 393 20824
imp 20825 89
imp 20826 89
imp 377 20827
imp 20828 89
imp 20829 89
all 20830
imp 20831 89
imp 20832 89
all 20833
imp 20834 89
imp 20835 89
all 20836
imp 20837 89
imp 20838 89
all 20839
imp 20840 89
imp 20841 3816
imp 20821 20842
all 20843
all 20844
all 20845
all 20846
all 20847
+ 3916 8719
= 20849 8722
imp 20850 89
all 20851
imp 20852 89
imp 20853 89
all 20854
imp 20855 89
+ 3930 8719
= 20857 8731
imp 20858 89
all 20859
imp 20860 89
imp 20861 89
all 20862
imp 20863 89
imp 20864 89
imp 20856 20865
imp 20866 89
imp 20867 89
imp 8716 20868
imp 20869 89
imp 464 20870
imp 449 20871
imp 433 20872
imp 415 20873
imp 3905 20874
all 20875
all 20876
all 20877
all 20878
all 20879
imp 20880 3986
imp 20881 89
imp 20882 89
imp 393 20883
imp 20884 89
imp 20885 89
imp 377 20886
imp 20887 89
imp 20888 89
all 20889
imp 20890 89
imp 20891 89
all 20892
imp 20893 89
imp 20894 89
all 20895
imp 20896 89
imp 20897 89
all 20898
imp 20899 89
imp 20880 4804
imp 20901 89
imp 20902 89
imp 393 20903
imp 20904 89
imp 20905 89
imp 377 20906
imp 20907 89
imp 20908 89
all 20909
imp 20910 89
imp 20911 89
all 20912
imp 20913 89
imp 20914 89
all 20915
imp 20916 89
imp 20917 89
all 20918
imp 20919 89
imp 20920 3816
imp 20900 20921
all 20922
all 20923
all 20924
all 20925
all 20926
all 20927
spec 5079 1177 6095
spec 20928 0 20929
spec 20848 51 20930
spec 20767 691 20931
spec 20741 424 20932
spec 20662 417 20933
spec 20607 132 20934
spec 20551 117 20935
mp 20461 20936 6095
mp 20425 20937 6095
mp 20375 6095 6095
intro 20939
intro 20940
mp 20377 20938 20941
intro 20942
dne 20943
refl 20357
law 20945
subst 20373 417 117 20944 20946
subst 20361 20362 20346 20371 20947
+ 20345 20356
= 1 20360
+ 20358 1
+ 1 20358
= 20951 20952
spec 15 20356 6095
spec 20953 20345 20954
subst 20950 20357 20949 20955 20946
* 20353 1
+ 1640 5285
= 20957 20958
* 18245 1
+ 3739 59
= 20960 20961
all 20962
spec 80 17 6095
spec 20963 245 20964
spec 20959 417 20965
subst 20355 20949 20357 20956 20966
subst 20355 20357 20346 20948 20967
* 1 424
= 5009 20969
= 245 0
imp 19004 20971
* 59 406
= 20973 17
imp 20974 89
imp 752 20975
imp 20976 89
imp 20977 89
imp 19035 20978
imp 20979 89
imp 20980 89
imp 7022 20981
imp 20982 89
imp 20983 89
imp 19011 20984
imp 20985 89
imp 20986 89
all 20987
imp 20988 89
imp 20989 89
all 20990
imp 20991 89
imp 20992 89
all 20993
imp 20994 89
imp 20995 89
all 20996
imp 20997 89
imp 19009 20998
imp 20999 89
imp 20972 21000
imp 21001 89
= 399 0
imp 19118 21003
* 59 690
= 21005 17
imp 21006 89
imp 752 21007
imp 21008 89
imp 21009 89
imp 19035 21010
imp 21011 89
imp 21012 89
imp 16248 21013
imp 21014 89
imp 21015 89
imp 19124 21016
imp 21017 89
imp 21018 89
all 21019
imp 21020 89
imp 21021 89
all 21022
imp 21023 89
imp 21024 89
all 21025
imp 21026 89
imp 21027 89
all 21028
imp 21029 89
imp 19123 21030
imp 21031 89
imp 21004 21032
imp 21033 89
= 406 0
imp 19165 21035
* 59 479
= 21037 17
imp 21038 89
imp 752 21039
imp 21040 89
imp 21041 89
imp 19196 21042
imp 21043 89
imp 21044 89
imp 16003 21045
imp 21046 89
imp 21047 89
imp 19172 21048
imp 21049 89
imp 21050 89
all 21051
imp 21052 89
imp 21053 89
all 21054
imp 21055 89
imp 21056 89
all 21057
imp 21058 89
imp 21059 89
all 21060
imp 21061 89
imp 19170 21062
imp 21063 89
imp 21036 21064
imp 21065 89
= 117 0
imp 17763 21067
* 59 424
= 21069 17
imp 21070 89
imp 752 21071
imp 21072 89
imp 21073 89
imp 17795 21074
imp 21075 89
imp 21076 89
imp 7125 21077
imp 21078 89
imp 21079 89
imp 17771 21080
imp 21081 89
imp 21082 89
all 21083
imp 21084 89
imp 21085 89
all 21086
imp 21087 89
imp 21088 89
all 21089
imp 21090 89
imp 21091 89
all 21092
imp 21093 89
imp 17769 21094
imp 21095 89
imp 21068 21096
imp 21097 89
imp 19281 196
imp 19196 2350
imp 21100 89
imp 21101 89
imp 7125 21102
imp 21103 89
imp 21104 89
imp 19287 21105
imp 21106 89
imp 21107 89
all 21108
imp 21109 89
imp 21110 89
all 21111
imp 21112 89
imp 21113 89
all 21114
imp 21115 89
imp 21116 89
all 21117
imp 21118 89
imp 19286 21119
imp 21120 89
imp 21099 21121
imp 21122 89
= 406 118
imp 21123 21124
imp 21098 21125
imp 21066 21126
= 845 0
imp 19340 21128
* 59 465
= 21130 17
imp 21131 89
imp 752 21132
imp 21133 89
imp 21134 89
imp 19371 21135
imp 21136 89
imp 21137 89
imp 16340 21138
imp 21139 89
imp 21140 89
imp 19347 21141
imp 21142 89
imp 21143 89
all 21144
imp 21145 89
imp 21146 89
all 21147
imp 21148 89
imp 21149 89
all 21150
imp 21151 89
imp 21152 89
all 21153
imp 21154 89
imp 19345 21155
imp 21156 89
imp 21129 21157
imp 21158 89
imp 19486 2384
imp 19518 2439
imp 21161 89
imp 21162 89
imp 7495 21163
imp 21164 89
imp 21165 89
imp 19494 21166
imp 21167 89
imp 21168 89
all 21169
imp 21170 89
imp 21171 89
all 21172
imp 21173 89
imp 21174 89
all 21175
imp 21176 89
imp 21177 89
all 21178
imp 21179 89
imp 19492 21180
imp 21181 89
imp 21160 21182
imp 21183 89
imp 19441 196
imp 19371 2350
imp 21186 89
imp 21187 89
imp 7495 21188
imp 21189 89
imp 21190 89
imp 19447 21191
imp 21192 89
imp 21193 89
all 21194
imp 21195 89
imp 21196 89
all 21197
imp 21198 89
imp 21199 89
all 21200
imp 21201 89
imp 21202 89
all 21203
imp 21204 89
imp 19446 21205
imp 21206 89
imp 21185 21207
imp 21208 89
= 845 8
imp 21209 21210
imp 21184 21211
imp 21159 21212
all 21213
imp 19713 2384
imp 19745 2439
imp 21216 89
imp 21217 89
imp 7797 21218
imp 21219 89
imp 21220 89
imp 19721 21221
imp 21222 89
imp 21223 89
all 21224
imp 21225 89
imp 21226 89
all 21227
imp 21228 89
imp 21229 89
all 21230
imp 21231 89
imp 21232 89
all 21233
imp 21234 89
imp 19719 21235
imp 21236 89
imp 21215 21237
imp 21238 89
imp 19668 196
imp 8855 2350
imp 21241 89
imp 21242 89
imp 7797 21243
imp 21244 89
imp 21245 89
imp 19674 21246
imp 21247 89
imp 21248 89
all 21249
imp 21250 89
imp 21251 89
all 21252
imp 21253 89
imp 21254 89
all 21255
imp 21256 89
imp 21257 89
all 21258
imp 21259 89
imp 19673 21260
imp 21261 89
imp 21240 21262
imp 21263 89
imp 21264 1383
imp 21239 21265
imp 19624 21266
all 21267
all 21268
= 19815 243
imp 21270 89
all 21271
imp 21272 89
imp 21273 609
= 244 1268
imp 21275 89
all 21276
imp 21277 89
= 3299 788
imp 19855 5322
imp 21280 89
imp 21281 89
imp 21279 21282
imp 21283 89
imp 21284 89
all 21285
imp 21286 89
imp 21287 89
all 21288
imp 21289 89
imp 21290 89
all 21291
imp 21292 89
imp 21293 89
all 21294
imp 21295 89
imp 21278 21296
imp 21297 89
imp 21274 21298
imp 21299 89
= 8057 132
imp 21301 89
all 21302
imp 21303 89
imp 21304 2384
= 133 1267
imp 21306 89
all 21307
imp 21308 89
= 3240 787
imp 8100 3268
imp 21311 89
imp 21312 89
imp 21310 21313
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
imp 21324 89
all 21325
imp 21326 89
imp 21309 21327
imp 21328 89
imp 21305 21329
imp 21330 89
= 8057 243
imp 21332 89
all 21333
imp 21334 89
imp 21335 196
= 244 1267
imp 21337 89
all 21338
imp 21339 89
= 3299 787
imp 8100 3338
imp 21342 89
imp 21343 89
imp 21341 21344
imp 21345 89
imp 21346 89
all 21347
imp 21348 89
imp 21349 89
all 21350
imp 21351 89
imp 21352 89
all 21353
imp 21354 89
imp 21355 89
all 21356
imp 21357 89
imp 21340 21358
imp 21359 89
imp 21336 21360
imp 21361 89
imp 21362 1383
imp 21331 21363
imp 21300 21364
all 21365
all 21366
all 21367
spec 5350 479 6095
spec 21368 690 21369
spec 21269 399 21370
spec 21214 17 21371
spec 21127 245 21372
mp 21034 21373 6095
mp 17604 21374 6095
mp 21002 21375 6095
refl 20349
law 21377
subst 20970 399 20351 21376 21378
subst 20350 20352 20346 20968 21379
subst 20348 20349 20346 21380 6095
subst 20347 602 20346 21381 10778
* 132 399
+ 21383 1436
* 132 363
+ 21385 2661
= 21384 21386
imp 21387 89
all 21388
imp 21389 89
imp 21390 89
all 21391
imp 21392 89
+ 690 1436
= 21394 13010
imp 21395 89
all 21396
imp 21397 89
imp 21398 89
all 21399
imp 21400 89
+ 479 660
+ 479 5195
= 21402 21403
imp 21404 89
all 21405
imp 21406 89
imp 21407 89
all 21408
imp 21409 89
* 245 406
+ 21411 660
= 21412 5205
imp 21413 89
all 21414
imp 21415 89
imp 21416 89
all 21417
imp 21418 89
+ 479 21411
+ 21420 660
+ 479 17
+ 21422 5195
= 21421 21423
imp 21424 89
all 21425
imp 21426 89
imp 21427 89
all 21428
imp 21429 89
imp 21419 21430
imp 21410 21431
+ 465 4239
+ 465 4427
= 21433 21434
imp 21435 89
all 21436
imp 21437 89
imp 21438 89
all 21439
imp 21440 89
+ 465 117
+ 21442 4239
+ 465 17
+ 21444 4427
= 21443 21445
imp 21446 89
all 21447
imp 21448 89
imp 21449 89
all 21450
imp 21451 89
imp 10212 21452
imp 21441 21453
all 21454
+ 483 998
= 21456 12201
imp 21457 89
all 21458
imp 21459 89
imp 21460 89
all 21461
imp 21462 89
+ 483 117
+ 21464 998
= 21465 12218
imp 21466 89
all 21467
imp 21468 89
imp 21469 89
all 21470
imp 21471 89
imp 12216 21472
imp 21463 21473
all 21474
all 21475
+ 245 3047
+ 132 3049
= 21477 21478
imp 21479 89
all 21480
imp 21481 89
imp 21482 89
all 21483
imp 21484 89
+ 117 3047
= 21486 3059
imp 21487 89
all 21488
imp 21489 89
imp 21490 89
all 21491
imp 21492 89
+ 2257 3047
+ 138 3049
= 21494 21495
imp 21496 89
all 21497
imp 21498 89
imp 21499 89
all 21500
imp 21501 89
imp 21493 21502
imp 21485 21503
all 21504
all 21505
all 21506
spec 5317 1177 6095
spec 21507 845 21508
spec 21476 845 21509
spec 21455 20345 21510
spec 21432 20280 21511
= 20334 5205
imp 21513 89
all 21514
imp 21515 89
imp 21516 89
all 21517
imp 21518 89
spec 2779 1177 6095
spec 21519 845 21520
mp 21401 21512 21521
+ 399 1436
+ 363 2661
= 21523 21524
imp 21525 89
all 21526
imp 21527 89
imp 21528 89
all 21529
imp 21530 89
= 18980 18460
imp 21532 89
all 21533
imp 21534 89
imp 21535 89
all 21536
imp 21537 89
+ 245 5195
= 18489 21539
imp 21540 89
all 21541
imp 21542 89
imp 21543 89
all 21544
imp 21545 89
+ 406 660
= 21547 5205
imp 21548 89
all 21549
imp 21550 89
imp 21551 89
all 21552
imp 21553 89
* 245 17
+ 21555 5195
= 21412 21556
imp 21557 89
all 21558
imp 21559 89
imp 21560 89
all 21561
imp 21562 89
imp 21554 21563
imp 21546 21564
+ 417 4239
+ 417 4427
= 21566 21567
imp 21568 89
all 21569
imp 21570 89
imp 21571 89
all 21572
imp 21573 89
* 417 117
+ 21575 4239
* 417 17
+ 21577 4427
= 21576 21578
imp 21579 89
all 21580
imp 21581 89
imp 21582 89
all 21583
imp 21584 89
imp 10212 21585
imp 21574 21586
all 21587
+ 424 998
= 21589 12201
imp 21590 89
all 21591
imp 21592 89
imp 21593 89
all 21594
imp 21595 89
+ 4848 998
= 21597 12971
imp 21598 89
all 21599
imp 21600 89
imp 21601 89
all 21602
imp 21603 89
imp 12216 21604
imp 21596 21605
all 21606
all 21607
+ 5382 3047
+ 151 3049
= 21609 21610
imp 21611 89
all 21612
imp 21613 89
imp 21614 89
all 21615
imp 21616 89
imp 21493 21617
imp 21485 21618
all 21619
all 21620
all 21621
spec 5397 1177 6095
spec 21622 17 21623
spec 21608 17 21624
spec 21588 417 21625
spec 21565 379 21626
spec 21519 17 21520
mp 21538 21627 21628
+ 379 48
* 0 5
+ 5878 21631
= 21632 1
= 1 5878
refl 379
law 21635
subst 21634 379 5 18267 21636
+ 5 0
add0 5
law 21639
+ 5 48
+ 17 21631
= 21642 25
spec 49 1 6095
refl 21641
law 21645
subst 21643 48 0 21644 21646
+ 1 21631
= 21632 21648
refl 21630
law 21650
subst 21649 379 5 18267 21651
subst 21633 21641 21638 21647 21652
subst 21633 21638 5 21640 21653
subst 21633 5 379 21637 21654
* 0 117
+ 6020 21656
+ 21657 5195
= 20334 21658
imp 21659 89
all 21660
imp 21661 89
imp 21662 89
all 21663
imp 21664 89
* 0 17
+ 363 21666
+ 21667 1436
+ 399 2661
= 21668 21669
imp 21670 89
all 21671
imp 21672 89
imp 21673 89
all 21674
imp 21675 89
+ 21657 660
= 21677 5205
imp 21678 89
all 21679
imp 21680 89
imp 21681 89
all 21682
imp 21683 89
imp 21684 21665
+ 17 4239
= 21686 4428
imp 21687 89
all 21688
imp 21689 89
imp 21690 89
all 21691
imp 21692 89
imp 10212 21693
all 21694
spec 3759 1177 6095
spec 21695 21630 21696
spec 21685 417 21697
+ 21656 13018
+ 21699 1436
+ 406 2661
= 21700 21701
imp 21702 89
all 21703
imp 21704 89
imp 21705 89
all 21706
imp 21707 89
imp 21676 89
imp 21708 21709
= 1157 2648
imp 21711 89
all 21712
imp 21713 89
= 2191 2648
imp 21715 89
all 21716
imp 21717 89
imp 21718 89
imp 21714 21719
imp 21720 89
imp 21710 89
imp 21722 89
imp 21721 21723
= 2191 12417
imp 21725 89
all 21726
imp 21727 89
+ 12422 424
= 132 21729
imp 21730 89
all 21731
imp 21732 89
imp 21733 89
imp 21728 21734
imp 21735 89
= 524 4240
imp 21737 89
all 21738
imp 21739 89
+ 4245 417
= 17 21741
imp 21742 89
all 21743
imp 21744 89
imp 21745 89
imp 21740 21746
imp 21747 89
imp 21748 89
imp 21736 21749
imp 21750 89
imp 21751 89
imp 17825 21752
imp 21753 89
imp 21754 89
imp 393 21755
imp 21756 89
imp 21757 89
imp 377 21758
imp 21759 89
imp 21760 89
all 21761
imp 21762 89
imp 21763 89
all 21764
imp 21765 89
imp 21766 89
all 21767
imp 21768 89
imp 21769 89
all 21770
imp 21771 89
imp 20473 13404
imp 21773 89
imp 21774 89
imp 19226 21775
imp 21776 89
imp 21777 89
imp 393 21778
imp 21779 89
imp 21780 89
imp 377 21781
imp 21782 89
imp 21783 89
all 21784
imp 21785 89
imp 21786 89
all 21787
imp 21788 89
imp 21789 89
all 21790
imp 21791 89
imp 21792 89
all 21793
imp 21794 89
= 2970 1435
imp 21796 89
all 21797
imp 21798 89
imp 21799 5191
imp 21800 89
+ 818 13020
+ 21802 660
+ 845 5195
= 21803 21804
imp 21805 89
all 21806
imp 21807 89
imp 21808 89
all 21809
imp 21810 89
imp 21684 89
imp 21811 21812
imp 21813 89
imp 21814 89
imp 21801 21815
imp 21816 89
imp 21795 21817
imp 21772 21818
= 1157 12551
imp 21820 89
all 21821
imp 21822 89
+ 12556 399
= 132 21824
imp 21825 89
all 21826
imp 21827 89
imp 21828 89
imp 21823 21829
imp 21830 89
= 2191 999
imp 21832 89
all 21833
imp 21834 89
+ 1004 424
= 17 21836
imp 21837 89
all 21838
imp 21839 89
imp 21840 89
imp 21835 21841
imp 21842 89
imp 21843 89
imp 21831 21844
imp 21845 89
imp 21846 89
imp 19548 21847
imp 21848 89
imp 21849 89
imp 393 21850
imp 21851 89
imp 21852 89
imp 377 21853
imp 21854 89
imp 21855 89
all 21856
imp 21857 89
imp 21858 89
all 21859
imp 21860 89
imp 21861 89
all 21862
imp 21863 89
imp 21864 89
all 21865
imp 21866 89
imp 19421 4450
imp 21867 21868
all 21869
= 2970 12696
imp 21871 89
all 21872
imp 21873 89
+ 12701 406
= 132 21875
imp 21876 89
all 21877
imp 21878 89
imp 21879 89
imp 21874 21880
imp 21881 89
imp 21882 13611
imp 21883 89
imp 21884 89
imp 19775 21885
imp 21886 89
imp 21887 89
imp 393 21888
imp 21889 89
imp 21890 89
imp 377 21891
imp 21892 89
imp 21893 89
all 21894
imp 21895 89
imp 21896 89
all 21897
imp 21898 89
imp 21899 89
all 21900
imp 21901 89
imp 21902 89
all 21903
imp 21904 89
* 0 417
+ 21906 802
+ 21907 998
= 21908 1282
imp 21909 89
all 21910
imp 21911 89
imp 21912 89
all 21913
imp 21914 89
+ 13434 818
+ 21916 998
= 21917 1291
imp 21918 89
all 21919
imp 21920 89
imp 21921 89
all 21922
imp 21923 89
imp 21924 89
imp 21915 21925
imp 21926 89
imp 21927 89
imp 1279 21928
imp 21929 89
imp 19650 21930
imp 21905 21931
all 21932
all 21933
imp 12791 7903
all 21935
all 21936
all 21937
all 21938
all 21939
imp 21940 13717
imp 21941 89
imp 21942 89
imp 393 21943
imp 21944 89
imp 21945 89
imp 377 21946
imp 21947 89
imp 21948 89
all 21949
imp 21950 89
imp 21951 89
all 21952
imp 21953 89
imp 21954 89
all 21955
imp 21956 89
imp 21957 89
all 21958
imp 21959 89
imp 20736 3072
imp 21960 21961
all 21962
all 21963
all 21964
imp 4046 8206
all 21966
all 21967
all 21968
all 21969
all 21970
imp 21971 4083
imp 21972 89
imp 21973 89
imp 393 21974
imp 21975 89
imp 21976 89
imp 377 21977
imp 21978 89
imp 21979 89
all 21980
imp 21981 89
imp 21982 89
all 21983
imp 21984 89
imp 21985 89
all 21986
imp 21987 89
imp 21988 89
all 21989
imp 21990 89
imp 21991 1522
imp 20761 21992
all 21993
all 21994
all 21995
all 21996
imp 4046 20795
all 21998
all 21999
all 22000
all 22001
all 22002
imp 22003 4083
imp 22004 89
imp 22005 89
imp 393 22006
imp 22007 89
imp 22008 89
imp 377 22009
imp 22010 89
imp 22011 89
all 22012
imp 22013 89
imp 22014 89
all 22015
imp 22016 89
imp 22017 89
all 22018
imp 22019 89
imp 22020 89
all 22021
imp 22022 89
+ 800 4016
+ 22024 806
= 22025 809
imp 22026 89
all 22027
imp 22028 89
imp 22029 89
all 22030
imp 22031 89
+ 3857 818
+ 22033 806
= 22034 821
imp 22035 89
all 22036
imp 22037 89
imp 22038 89
all 22039
imp 22040 89
imp 22041 89
imp 22032 22042
imp 22043 89
imp 22044 89
imp 799 22045
imp 22046 89
imp 22023 22047
imp 20821 22048
all 22049
all 22050
all 22051
all 22052
all 22053
imp 4046 20874
all 22055
all 22056
all 22057
all 22058
all 22059
imp 22060 4083
imp 22061 89
imp 22062 89
imp 393 22063
imp 22064 89
imp 22065 89
imp 377 22066
imp 22067 89
imp 22068 89
all 22069
imp 22070 89
imp 22071 89
all 22072
imp 22073 89
imp 22074 89
all 22075
imp 22076 89
imp 22077 89
all 22078
imp 22079 89
+ 4017 4298
= 22081 4301
imp 22082 89
all 22083
imp 22084 89
imp 22085 89
all 22086
imp 22087 89
+ 4030 4298
= 22089 4310
imp 22090 89
all 22091
imp 22092 89
imp 22093 89
all 22094
imp 22095 89
imp 22096 89
imp 22088 22097
imp 22098 89
imp 22099 89
imp 4297 22100
imp 22101 89
imp 22080 22102
imp 20900 22103
all 22104
all 22105
all 22106
all 22107
all 22108
all 22109
spec 5410 1177 6095
spec 22110 0 22111
spec 22054 51 22112
spec 21997 690 22113
spec 21965 5 22114
spec 21934 1 22115
spec 21870 424 22116
spec 21819 417 22117
mp 17645 22118 6095
mp 20461 22119 6095
mp 21722 6095 6095
intro 22121
intro 22122
mp 21724 22120 22123
intro 22124
dne 22125
mp 21676 6095 6095
intro 22127
intro 22128
mp 21710 22126 22129
intro 22130
dne 22131
mp 21676 21698 22132
subst 21665 417 417 18172 22133
subst 21554 21630 379 21655 22134
mp 21531 21629 22135
mp 21393 21522 22136
subst 20344 20346 602 21382 22137
subst 14587 20281 20253 20333 22138
intro 22139
mp 20238 6095 6095
intro 22141
intro 22142
mp 20240 6095 22143
intro 22144
dne 22145
mp 20238 22140 22146
intro 22147
mp 17645 6095 6095
intro 22149
intro 22150
mp 20240 6095 22151
intro 22152
dne 22153
mp 17645 22148 22154
intro 22155
mp 20241 6095 6095
intro 22157
intro 22158
mp 20243 6095 22159
intro 22160
dne 22161
mp 20241 22156 22162
intro 22163
mp 17604 6095 6095
intro 22165
intro 22166
mp 20243 6095 22167
intro 22168
dne 22169
mp 17604 22164 22170
intro 22171
mp 20244 22172 6095
mp 20279 6095 22173
intro 22174
gen 22175
mp 20246 6095 22176
intro 22177
dne 22178
mp 20270 6095 22179
intro 22180
gen 22181
mp 20249 6095 22182
intro 22183
dne 22184
mp 20261 6095 22185
intro 22186
gen 22187
mp 20252 6095 22188
intro 22189
dne 22190
intro 22191
mp 19146 6095 6095
intro 22193
intro 22194
mp 20225 6095 22195
intro 22196
dne 22197
mp 19146 22192 22198
intro 22199
mp 16520 6095 6095
intro 22201
intro 22202
mp 20225 6095 22203
intro 22204
dne 22205
mp 16520 22200 22206
intro 22207
mp 20226 6095 6095
intro 22209
intro 22210
mp 20228 6095 22211
intro 22212
dne 22213
mp 20226 22208 22214
intro 22215
mp 20224 6095 6095
intro 22217
intro 22218
mp 20228 6095 22219
intro 22220
dne 22221
mp 20224 22216 22222
intro 22223
mp 20229 22224 6095
mp 18147 6095 22225
intro 22226
gen 22227
mp 20231 6095 22228
intro 22229
dne 22230
mp 18138 6095 22231
intro 22232
gen 22233
mp 20234 6095 22234
intro 22235
dne 22236
mp 17526 6095 22237
intro 22238
gen 22239
mp 20237 6095 22240
intro 22241
dne 22242
intro 22243
mp 5846 6095 6095
intro 22245
intro 22246
mp 5848 6095 22247
intro 22248
dne 22249
mp 5846 22244 22250
intro 22251
mp 5558 6095 6095
intro 22253
intro 22254
mp 5848 6095 22255
intro 22256
dne 22257
mp 5558 22252 22258
intro 22259
mp 5849 6095 6095
intro 22261
intro 22262
mp 5851 6095 22263
intro 22264
dne 22265
mp 5849 22260 22266
intro 22267
mp 5510 6095 6095
intro 22269
intro 22270
mp 5851 6095 22271
intro 22272
dne 22273
mp 5510 22268 22274
intro 22275
mp 5852 22276 6095
mp 17517 6095 22277
intro 22278
gen 22279
mp 5854 6095 22280
intro 22281
dne 22282
mp 16884 6095 22283
intro 22284
gen 22285
mp 5857 6095 22286
intro 22287
dne 22288
mp 16875 6095 22289
intro 22290
gen 22291
mp 5860 6095 22292
intro 22293
dne 22294
intro 22295
intro 22296
intro 22297
gen 22298
gen 22299
gen 22300
gen 22301
gen 22302
gen 22303
mp 5896 20193 22304
intro 22305
= 132 1
= 153 1
= 153 64
imp 2195 196
imp 718 2350
imp 22311 89
imp 22312 89
imp 2226 22313
imp 22314 89
imp 22315 89
imp 2202 22316
imp 22317 89
imp 22318 89
all 22319
imp 22320 89
imp 22321 89
all 22322
imp 22323 89
imp 22324 89
all 22325
imp 22326 89
imp 22327 89
all 22328
imp 22329 89
imp 2201 22330
imp 22331 89
imp 22310 22332
imp 22333 89
imp 22334 196
imp 2195 22335
= 1157 17
imp 22337 89
all 22338
imp 22339 89
imp 22340 196
= 25 399
imp 22342 89
all 22343
imp 22344 89
= 2257 602
imp 1204 2353
imp 22347 89
imp 22348 89
imp 22346 22349
imp 22350 89
imp 22351 89
all 22352
imp 22353 89
imp 22354 89
all 22355
imp 22356 89
imp 22357 89
all 22358
imp 22359 89
imp 22360 89
all 22361
imp 22362 89
imp 22345 22363
imp 22364 89
imp 22341 22365
imp 22366 89
imp 22367 196
imp 22340 22368
all 22369
spec 2378 245 6095
spec 22370 132 22371
spec 22336 17 22372
mp 5102 22373 6095
mp 5182 22374 6095
refl 70
law 22376
subst 22309 17 0 22375 22377
subst 22308 48 0 21644 22378
subst 22307 70 0 22379 6095
intro 22380
mp 2781 6095 6095
intro 22382
intro 22383
mp 5826 6095 22384
intro 22385
dne 22386
mp 2781 22381 22387
intro 22388
mp 5248 6095 6095
intro 22390
intro 22391
mp 5826 6095 22392
intro 22393
dne 22394
mp 5248 22389 22395
intro 22396
mp 5827 6095 6095
intro 22398
intro 22399
mp 5829 6095 22400
intro 22401
dne 22402
mp 5827 22397 22403
intro 22404
mp 5182 6095 6095
intro 22406
intro 22407
mp 5829 6095 22408
intro 22409
dne 22410
mp 5182 22405 22411
intro 22412
mp 5830 22413 6095
mp 21067 6095 22414
intro 22415
gen 22416
mp 5832 6095 22417
intro 22418
dne 22419
mp 609 6095 22420
intro 22421
gen 22422
mp 5835 6095 22423
intro 22424
dne 22425
mp 2384 6095 22426
intro 22427
gen 22428
mp 5838 6095 22429
intro 22430
dne 22431
intro 22432
intro 22433
gen 22434
gen 22435
gen 22436
gen 22437
mp 5845 22306 22438
intro 22439
= 244 4498
imp 22441 89
all 22442
imp 22443 89
+ 4503 132
= 17 22445
imp 22446 89
all 22447
imp 22448 89
imp 22449 89
imp 22444 22450
imp 22451 89
imp 22452 4653
imp 22453 89
imp 22454 89
imp 393 22455
imp 22456 89
imp 22457 89
all 22458
imp 22459 89
imp 22460 89
all 22461
imp 22462 89
= 416 4498
imp 22464 89
all 22465
imp 22466 89
+ 4503 117
= 17 22468
imp 22469 89
all 22470
imp 22471 89
imp 22472 89
imp 22467 22473
imp 22474 89
imp 22475 4653
imp 22476 89
imp 22477 89
imp 393 22478
imp 22479 89
imp 22480 89
all 22481
imp 22482 89
imp 22483 89
all 22484
imp 22485 89
imp 22486 109
imp 22463 22487
all 22488
all 22489
imp 5822 22490
all 22491
imp 1416 2807
all 22493
imp 22494 89
imp 2556 22495
imp 22496 89
imp 22497 89
imp 393 22498
imp 22499 89
imp 22500 89
all 22501
imp 22502 89
imp 22503 89
all 22504
imp 22505 89
imp 1412 22495
imp 22507 89
imp 22508 89
imp 393 22509
imp 22510 89
imp 22511 89
all 22512
imp 22513 89
imp 22514 89
all 22515
imp 22516 89
imp 22517 109
imp 22506 22518
all 22519
all 22520
ind 5822
imp 1416 4622
all 22523
imp 22524 89
imp 1412 22525
imp 22526 89
imp 22527 89
imp 393 22528
imp 22529 89
imp 22530 89
all 22531
imp 22532 89
imp 22533 89
all 22534
imp 22535 89
imp 22536 196
imp 1483 2824
imp 22538 89
imp 22539 89
all 22540
imp 22541 89
imp 22542 89
all 22543
imp 22544 89
imp 22545 89
all 22546
imp 22547 89
imp 22548 935
imp 22549 89
imp 22550 89
imp 341 22551
imp 22552 89
imp 22553 89
all 22554
imp 22555 89
imp 22556 89
all 22557
imp 22558 89
imp 1416 22559
all 22560
imp 22561 89
imp 1412 22562
imp 22563 89
imp 22564 89
imp 393 22565
imp 22566 89
imp 22567 89
all 22568
imp 22569 89
imp 22570 89
all 22571
imp 22572 89
imp 22573 196
all 22574
spec 2932 117 6095
spec 22575 17 22576
spec 22537 1 22577
mp 22517 22578 6095
subst 6844 1 0 22579 6852
spec 22537 5 22577
mp 22506 22581 6095
subst 3813 0 1 22580 22582
intro 22583
intro 22584
gen 22585
gen 22586
mp 22521 22522 22587
imp 7043 6901
imp 22589 89
imp 22590 89
all 22591
imp 22592 89
imp 22593 89
all 22594
imp 22595 89
imp 22596 89
all 22597
imp 22598 89
imp 22599 935
imp 22600 89
imp 22601 89
imp 341 22602
imp 22603 89
imp 22604 89
all 22605
imp 22606 89
imp 22607 89
all 22608
imp 22609 89
imp 4010 22610
all 22611
imp 22612 89
imp 3183 22613
imp 22614 89
imp 22615 89
imp 393 22616
imp 22617 89
imp 22618 89
all 22619
imp 22620 89
imp 22621 89
all 22622
imp 22623 89
= 2970 399
imp 22625 89
all 22626
imp 22627 89
imp 22628 609
= 10239 406
imp 22630 89
all 22631
imp 22632 89
= 12163 690
= 244 1179
imp 22635 89
all 22636
imp 22637 89
+ 1184 132
= 17 22639
imp 22640 89
all 22641
imp 22642 89
imp 22643 89
imp 22638 22644
imp 22645 89
imp 22646 89
imp 1176 22647
imp 22648 89
imp 22649 89
imp 629 22650
imp 22651 89
imp 22652 89
all 22653
imp 22654 89
imp 22655 89
all 22656
imp 22657 89
imp 22658 758
imp 22659 89
imp 22660 89
imp 3014 22661
imp 22662 89
imp 22663 89
imp 22634 22664
imp 22665 89
imp 22666 89
all 22667
imp 22668 89
imp 22669 89
all 22670
imp 22671 89
imp 22672 89
all 22673
imp 22674 89
imp 22675 89
all 22676
imp 22677 89
imp 22633 22678
imp 22679 89
imp 22629 22680
imp 22681 89
= 394 658
imp 22683 89
all 22684
imp 22685 89
imp 22686 3076
all 22687
all 22688
all 22689
all 22690
all 22691
* 691 117
s 22693
= 524 22694
imp 22695 89
all 22696
imp 22697 89
* 1 22694
+ 22699 417
= 132 22700
imp 22701 89
all 22702
imp 22703 89
imp 22704 89
imp 22698 22705
imp 22706 89
imp 22707 5123
imp 22708 89
imp 22709 89
imp 22692 22710
imp 22711 89
imp 22712 89
imp 393 22713
imp 22714 89
imp 22715 89
imp 377 22716
imp 22717 89
imp 22718 89
all 22719
imp 22720 89
imp 22721 89
all 22722
imp 22723 89
imp 22724 89
all 22725
imp 22726 89
imp 22727 89
all 22728
imp 22729 89
imp 22730 2782
imp 22731 89
imp 22732 89
imp 22682 22733
imp 22734 89
imp 22735 89
all 22736
imp 22737 89
imp 22738 89
all 22739
imp 22740 89
imp 22741 89
all 22742
imp 22743 89
= 117 8
imp 22745 89
imp 22744 22746
imp 22747 89
imp 22748 89
imp 22624 22749
imp 22750 89
imp 22751 89
all 22752
imp 22753 89
imp 22754 89
all 22755
imp 15698 5935
imp 22757 89
imp 22758 89
imp 393 22759
imp 22760 89
imp 22761 89
all 22762
imp 22763 89
imp 22764 89
all 22765
imp 22766 89
imp 5005 7435
all 22768
imp 22769 89
imp 2315 22770
imp 22771 89
imp 22772 89
imp 393 22773
imp 22774 89
imp 22775 89
all 22776
imp 22777 89
imp 22778 89
all 22779
imp 22780 89
= 1417 406
imp 22782 89
all 22783
imp 22784 89
imp 22785 609
+ 406 1
= 22787 845
imp 22788 89
all 22789
imp 22790 89
= 12186 479
= 244 2989
imp 22793 89
all 22794
imp 22795 89
+ 2994 132
= 17 22797
imp 22798 89
all 22799
imp 22800 89
imp 22801 89
imp 22796 22802
imp 22803 89
imp 22804 89
imp 2987 22805
imp 22806 89
imp 22807 89
imp 629 22808
imp 22809 89
imp 22810 89
all 22811
imp 22812 89
imp 22813 89
all 22814
imp 22815 89
imp 22816 758
imp 22817 89
imp 22818 89
imp 1462 22819
imp 22820 89
imp 22821 89
imp 22792 22822
imp 22823 89
imp 22824 89
all 22825
imp 22826 89
imp 22827 89
all 22828
imp 22829 89
imp 22830 89
all 22831
imp 22832 89
imp 22833 89
all 22834
imp 22835 89
imp 22791 22836
imp 22837 89
imp 22786 22838
imp 22839 89
= 394 1267
imp 22841 89
all 22842
imp 22843 89
imp 22844 1526
all 22845
all 22846
all 22847
all 22848
all 22849
* 977 117
s 22851
= 524 22852
imp 22853 89
all 22854
imp 22855 89
* 1 22852
+ 22857 417
= 132 22858
imp 22859 89
all 22860
imp 22861 89
imp 22862 89
imp 22856 22863
imp 22864 89
imp 22865 2215
imp 22866 89
imp 22867 89
imp 22850 22868
imp 22869 89
imp 22870 89
imp 393 22871
imp 22872 89
imp 22873 89
imp 377 22874
imp 22875 89
imp 22876 89
all 22877
imp 22878 89
imp 22879 89
all 22880
imp 22881 89
imp 22882 89
all 22883
imp 22884 89
imp 22885 89
all 22886
imp 22887 89
imp 22888 2782
imp 22889 89
imp 22890 89
imp 22840 22891
imp 22892 89
imp 22893 89
all 22894
imp 22895 89
imp 22896 89
all 22897
imp 22898 89
imp 22899 89
all 22900
imp 22901 89
imp 22902 1384
imp 22903 89
imp 22904 89
imp 22781 22905
imp 22906 89
imp 22907 89
all 22908
imp 22909 89
imp 22910 89
all 22911
imp 22912 89
imp 22767 22913
imp 601 22610
all 22915
imp 22916 89
imp 597 22917
imp 22918 89
imp 22919 89
imp 393 22920
imp 22921 89
imp 22922 89
all 22923
imp 22924 89
imp 22925 89
all 22926
imp 22927 89
imp 976 7541
all 22929
imp 22930 89
imp 972 22931
imp 22932 89
imp 22933 89
imp 393 22934
imp 22935 89
imp 22936 89
all 22937
imp 22938 89
imp 22939 89
all 22940
imp 22941 89
= 604 424
imp 22943 89
all 22944
imp 22945 89
imp 22946 609
= 1163 602
imp 22948 89
all 22949
imp 22950 89
= 1168 465
imp 686 1241
imp 22953 89
imp 22954 89
imp 22952 22955
imp 22956 89
imp 22957 89
all 22958
imp 22959 89
imp 22960 89
all 22961
imp 22962 89
imp 22963 89
all 22964
imp 22965 89
imp 22966 89
all 22967
imp 22968 89
imp 22951 22969
imp 22970 89
imp 22947 22971
imp 22972 89
imp 1266 838
all 22974
all 22975
all 22976
all 22977
all 22978
imp 22979 1348
imp 22980 89
imp 22981 89
imp 393 22982
imp 22983 89
imp 22984 89
imp 377 22985
imp 22986 89
imp 22987 89
all 22988
imp 22989 89
imp 22990 89
all 22991
imp 22992 89
imp 22993 89
all 22994
imp 22995 89
imp 22996 89
all 22997
imp 22998 89
imp 22999 2782
imp 23000 89
imp 23001 89
imp 22973 23002
imp 23003 89
imp 23004 89
all 23005
imp 23006 89
imp 23007 89
all 23008
imp 23009 89
imp 23010 89
all 23011
imp 23012 89
imp 23013 1384
imp 23014 89
imp 23015 89
imp 22942 23016
imp 23017 89
imp 23018 89
all 23019
imp 23020 89
imp 23021 89
all 23022
imp 23023 89
imp 22928 23024
all 23025
imp 782 7413
imp 23027 89
imp 23028 89
all 23029
imp 23030 89
imp 23031 89
all 23032
imp 23033 89
imp 23034 89
all 23035
imp 23036 89
imp 23037 935
imp 23038 89
imp 23039 89
imp 341 23040
imp 23041 89
imp 23042 89
all 23043
imp 23044 89
imp 23045 89
all 23046
imp 23047 89
imp 601 23048
all 23049
imp 23050 89
imp 597 23051
imp 23052 89
imp 23053 89
imp 393 23054
imp 23055 89
imp 23056 89
all 23057
imp 23058 89
imp 23059 89
all 23060
imp 23061 89
imp 1045 7630
imp 23063 89
imp 23064 89
all 23065
imp 23066 89
imp 23067 89
all 23068
imp 23069 89
imp 23070 89
all 23071
imp 23072 89
imp 23073 935
imp 23074 89
imp 23075 89
imp 341 23076
imp 23077 89
imp 23078 89
all 23079
imp 23080 89
imp 23081 89
all 23082
imp 23083 89
imp 976 23084
all 23085
imp 23086 89
imp 972 23087
imp 23088 89
imp 23089 89
imp 393 23090
imp 23091 89
imp 23092 89
all 23093
imp 23094 89
imp 23095 89
all 23096
imp 23097 89
imp 1262 16712
imp 23099 89
imp 23100 89
all 23101
imp 23102 89
imp 23103 89
all 23104
imp 23105 89
imp 23106 89
all 23107
imp 23108 89
imp 23109 1384
imp 23110 89
imp 23111 89
imp 23098 23112
imp 23113 89
imp 23114 89
all 23115
imp 23116 89
imp 23117 89
all 23118
imp 23119 89
imp 23062 23120
all 23121
all 23122
spec 2889 132 6095
spec 23123 117 23124
spec 23026 17 23125
spec 22914 5 23126
mp 22463 23127 6095
= 117 17
= 7 845
imp 23130 89
all 23131
imp 23132 89
imp 23133 7541
all 23134
imp 23135 89
imp 2421 23136
imp 23137 89
imp 23138 89
imp 393 23139
imp 23140 89
imp 23141 89
all 23142
imp 23143 89
imp 23144 89
all 23145
imp 23146 89
= 604 845
imp 23148 89
all 23149
imp 23150 89
imp 23151 609
+ 845 1
= 23153 602
imp 23154 89
all 23155
imp 23156 89
+ 479 117
= 23158 465
= 244 1437
imp 23160 89
all 23161
imp 23162 89
+ 1442 132
= 17 23164
imp 23165 89
all 23166
imp 23167 89
imp 23168 89
imp 23163 23169
imp 23170 89
imp 23171 89
imp 1434 23172
imp 23173 89
imp 23174 89
imp 629 23175
imp 23176 89
imp 23177 89
all 23178
imp 23179 89
imp 23180 89
all 23181
imp 23182 89
imp 23183 758
imp 23184 89
imp 23185 89
imp 686 23186
imp 23187 89
imp 23188 89
imp 23159 23189
imp 23190 89
imp 23191 89
all 23192
imp 23193 89
imp 23194 89
all 23195
imp 23196 89
imp 23197 89
all 23198
imp 23199 89
imp 23200 89
all 23201
imp 23202 89
imp 23157 23203
imp 23204 89
imp 23152 23205
imp 23206 89
= 394 630
imp 23208 89
all 23209
imp 23210 89
imp 23211 838
all 23212
all 23213
all 23214
all 23215
all 23216
* 1177 117
s 23218
= 524 23219
imp 23220 89
all 23221
imp 23222 89
* 1 23219
+ 23224 417
= 132 23225
imp 23226 89
all 23227
imp 23228 89
imp 23229 89
imp 23223 23230
imp 23231 89
imp 23232 1193
imp 23233 89
imp 23234 89
imp 23217 23235
imp 23236 89
imp 23237 89
imp 393 23238
imp 23239 89
imp 23240 89
imp 377 23241
imp 23242 89
imp 23243 89
all 23244
imp 23245 89
imp 23246 89
all 23247
imp 23248 89
imp 23249 89
all 23250
imp 23251 89
imp 23252 89
all 23253
imp 23254 89
imp 23255 2782
imp 23256 89
imp 23257 89
imp 23207 23258
imp 23259 89
imp 23260 89
all 23261
imp 23262 89
imp 23263 89
all 23264
imp 23265 89
imp 23266 89
all 23267
imp 23268 89
imp 23269 14215
imp 23270 89
imp 23271 89
imp 23147 23272
imp 23273 89
imp 23274 89
all 23275
imp 23276 89
imp 23277 89
all 23278
imp 5982 22610
all 23280
imp 23281 89
imp 4765 23282
imp 23283 89
imp 23284 89
imp 393 23285
imp 23286 89
imp 23287 89
all 23288
imp 23289 89
imp 23290 89
all 23291
imp 23292 89
imp 6978 7435
all 23294
imp 23295 89
imp 6974 23296
imp 23297 89
imp 23298 89
imp 393 23299
imp 23300 89
imp 23301 89
all 23302
imp 23303 89
imp 23304 89
all 23305
imp 23306 89
= 7 602
imp 23308 89
all 23309
imp 23310 89
imp 23311 8040
all 23312
imp 23313 89
imp 3253 23314
imp 23315 89
imp 23316 89
imp 393 23317
imp 23318 89
imp 23319 89
all 23320
imp 23321 89
imp 23322 89
all 23323
imp 23324 89
= 4221 602
imp 23326 89
all 23327
imp 23328 89
imp 23329 609
= 20301 690
imp 23331 89
all 23332
imp 23333 89
= 21442 483
= 244 661
imp 23336 89
all 23337
imp 23338 89
+ 666 132
= 17 23340
imp 23341 89
all 23342
imp 23343 89
imp 23344 89
imp 23339 23345
imp 23346 89
imp 23347 89
imp 657 23348
imp 23349 89
imp 23350 89
imp 629 23351
imp 23352 89
imp 23353 89
all 23354
imp 23355 89
imp 23356 89
all 23357
imp 23358 89
imp 23359 758
imp 23360 89
imp 23361 89
imp 4265 23362
imp 23363 89
imp 23364 89
imp 23335 23365
imp 23366 89
imp 23367 89
all 23368
imp 23369 89
imp 23370 89
all 23371
imp 23372 89
imp 23373 89
all 23374
imp 23375 89
imp 23376 89
all 23377
imp 23378 89
imp 23334 23379
imp 23380 89
imp 23330 23381
imp 23382 89
imp 8304 4327
all 23384
all 23385
all 23386
all 23387
all 23388
imp 23389 8354
imp 23390 89
imp 23391 89
imp 393 23392
imp 23393 89
imp 23394 89
imp 377 23395
imp 23396 89
imp 23397 89
all 23398
imp 23399 89
imp 23400 89
all 23401
imp 23402 89
imp 23403 89
all 23404
imp 23405 89
imp 23406 89
all 23407
imp 23408 89
imp 23409 2782
imp 23410 89
imp 23411 89
imp 23383 23412
imp 23413 89
imp 23414 89
all 23415
imp 23416 89
imp 23417 89
all 23418
imp 23419 89
imp 23420 89
all 23421
imp 23422 89
imp 23423 1384
imp 23424 89
imp 23425 89
imp 23325 23426
imp 23427 89
imp 23428 89
all 23429
imp 23430 89
imp 23431 89
all 23432
imp 23433 89
imp 23307 23434
imp 601 7541
all 23436
imp 23437 89
imp 597 23438
imp 23439 89
imp 23440 89
imp 393 23441
imp 23442 89
imp 23443 89
all 23444
imp 23445 89
imp 23446 89
all 23447
imp 23448 89
imp 976 8146
all 23450
imp 23451 89
imp 972 23452
imp 23453 89
imp 23454 89
imp 393 23455
imp 23456 89
imp 23457 89
all 23458
imp 23459 89
imp 23460 89
all 23461
imp 23462 89
= 978 424
imp 23464 89
all 23465
imp 23466 89
imp 23467 609
= 1163 479
imp 23469 89
all 23470
imp 23471 89
= 1168 988
imp 1024 1241
imp 23474 89
imp 23475 89
imp 23473 23476
imp 23477 89
imp 23478 89
all 23479
imp 23480 89
imp 23481 89
all 23482
imp 23483 89
imp 23484 89
all 23485
imp 23486 89
imp 23487 89
all 23488
imp 23489 89
imp 23472 23490
imp 23491 89
imp 23468 23492
imp 23493 89
imp 23494 16837
imp 23495 89
imp 23496 89
all 23497
imp 23498 89
imp 23499 89
all 23500
imp 23501 89
imp 23502 89
all 23503
imp 23504 89
imp 23505 1384
imp 23506 89
imp 23507 89
imp 23463 23508
imp 23509 89
imp 23510 89
all 23511
imp 23512 89
imp 23513 89
all 23514
imp 23515 89
imp 23449 23516
all 23517
imp 601 7652
all 23519
imp 23520 89
imp 597 23521
imp 23522 89
imp 23523 89
imp 393 23524
imp 23525 89
imp 23526 89
all 23527
imp 23528 89
imp 23529 89
all 23530
imp 23531 89
imp 1045 8235
imp 23533 89
imp 23534 89
all 23535
imp 23536 89
imp 23537 89
all 23538
imp 23539 89
imp 23540 89
all 23541
imp 23542 89
imp 23543 935
imp 23544 89
imp 23545 89
imp 341 23546
imp 23547 89
imp 23548 89
all 23549
imp 23550 89
imp 23551 89
all 23552
imp 23553 89
imp 976 23554
all 23555
imp 23556 89
imp 972 23557
imp 23558 89
imp 23559 89
imp 393 23560
imp 23561 89
imp 23562 89
all 23563
imp 23564 89
imp 23565 89
all 23566
imp 23567 89
imp 1262 17353
imp 23569 89
imp 23570 89
all 23571
imp 23572 89
imp 23573 89
all 23574
imp 23575 89
imp 23576 89
all 23577
imp 23578 89
imp 23579 1384
imp 23580 89
imp 23581 89
imp 23568 23582
imp 23583 89
imp 23584 89
all 23585
imp 23586 89
imp 23587 89
all 23588
imp 23589 89
imp 23532 23590
all 23591
all 23592
spec 2889 417 6095
spec 23593 245 23594
spec 23518 132 23595
spec 23435 17 23596
mp 23293 23597 6095
= 132 117
= 245 132
= 3146 1
= 1 245
refl 132
law 23603
subst 23602 132 8 6095 23604
= 18340 18
= 524 2268
imp 23607 89
all 23608
imp 23609 89
+ 2273 417
= 17 23611
imp 23612 89
all 23613
imp 23614 89
imp 23615 89
imp 23610 23616
imp 23617 89
imp 23618 23136
imp 23619 89
imp 23620 89
imp 393 23621
imp 23622 89
imp 23623 89
all 23624
imp 23625 89
imp 23626 89
all 23627
imp 23628 89
= 2191 863
imp 23630 89
all 23631
imp 23632 89
+ 868 424
= 17 23634
imp 23635 89
all 23636
imp 23637 89
imp 23638 89
imp 23633 23639
imp 23640 89
imp 23641 23314
imp 23642 89
imp 23643 89
imp 393 23644
imp 23645 89
imp 23646 89
all 23647
imp 23648 89
imp 23649 89
all 23650
imp 23651 89
= 416 863
imp 23653 89
all 23654
imp 23655 89
+ 868 117
= 17 23657
imp 23658 89
all 23659
imp 23660 89
imp 23661 89
imp 23656 23662
imp 23663 89
imp 23664 23314
imp 23665 89
imp 23666 89
imp 393 23667
imp 23668 89
imp 23669 89
all 23670
imp 23671 89
imp 23672 89
all 23673
imp 23674 89
imp 23675 22307
imp 23652 23676
imp 3611 8146
all 23678
imp 23679 89
imp 5146 23680
imp 23681 89
imp 23682 89
imp 393 23683
imp 23684 89
imp 23685 89
all 23686
imp 23687 89
imp 23688 89
all 23689
imp 23690 89
= 416 1331
imp 23692 89
all 23693
imp 23694 89
+ 1336 117
= 17 23696
imp 23697 89
all 23698
imp 23699 89
imp 23700 89
imp 23695 23701
imp 23702 89
imp 23703 23680
imp 23704 89
imp 23705 89
imp 393 23706
imp 23707 89
imp 23708 89
all 23709
imp 23710 89
imp 23711 89
all 23712
imp 23713 89
imp 23714 109
imp 23691 23715
all 23716
spec 23717 117 6095
spec 23677 5 23718
mp 23629 23719 6095
mp 23147 23720 6095
subst 6670 117 5 23721 6823
= 25 18
imp 23255 5847
imp 23724 89
imp 23725 89
imp 23207 23726
imp 23727 89
imp 23728 89
all 23729
imp 23730 89
imp 23731 89
all 23732
imp 23733 89
imp 23734 89
all 23735
= 132 17
= 245 117
imp 17645 19310
imp 23739 89
imp 23740 89
imp 17604 23741
imp 23742 89
imp 23743 89
all 23744
imp 23745 89
imp 23746 89
all 23747
imp 23748 89
imp 23749 89
all 23750
= 417 132
= 424 245
= 399 417
= 406 1
= 20363 1
* 117 132
= 23757 1
subst 18170 417 70 6095 18172
= 23757 1640
= 132 5
= 117 1
imp 23762 89
imp 23761 23763
= 2970 12284
imp 23765 89
all 23766
imp 23767 89
+ 12289 406
= 132 23769
imp 23770 89
all 23771
imp 23772 89
imp 23773 89
imp 23768 23774
imp 23775 89
= 1157 661
imp 23777 89
all 23778
imp 23779 89
+ 666 399
= 17 23781
imp 23782 89
all 23783
imp 23784 89
imp 23785 89
imp 23780 23786
imp 23787 89
imp 23788 89
imp 23776 23789
imp 23790 89
imp 23791 89
imp 17610 23792
imp 23793 89
imp 23794 89
imp 393 23795
imp 23796 89
imp 23797 89
imp 377 23798
imp 23799 89
imp 23800 89
all 23801
imp 23802 89
imp 23803 89
all 23804
imp 23805 89
imp 23806 89
all 23807
imp 23808 89
imp 23809 89
all 23810
imp 23811 89
= 1417 12417
imp 23813 89
all 23814
imp 23815 89
+ 12422 845
= 132 23817
imp 23818 89
all 23819
imp 23820 89
imp 23821 89
imp 23816 23822
imp 23823 89
= 2970 4240
imp 23825 89
all 23826
imp 23827 89
+ 4245 406
= 17 23829
imp 23830 89
all 23831
imp 23832 89
imp 23833 89
imp 23828 23834
imp 23835 89
imp 23836 89
imp 23824 23837
imp 23838 89
imp 23839 89
imp 17825 23840
imp 23841 89
imp 23842 89
imp 393 23843
imp 23844 89
imp 23845 89
imp 377 23846
imp 23847 89
imp 23848 89
all 23849
imp 23850 89
imp 23851 89
all 23852
imp 23853 89
imp 23854 89
all 23855
imp 23856 89
imp 23857 89
all 23858
imp 23859 89
imp 21736 4254
imp 23861 89
imp 23862 89
imp 17825 23863
imp 23864 89
imp 23865 89
imp 393 23866
imp 23867 89
imp 23868 89
imp 377 23869
imp 23870 89
imp 23871 89
all 23872
imp 23873 89
imp 23874 89
all 23875
imp 23876 89
imp 23877 89
all 23878
imp 23879 89
imp 23880 89
all 23881
imp 23882 89
= 245 17
imp 22307 89
imp 23884 23885
imp 23886 89
imp 23883 23887
imp 23860 23888
= 604 12551
imp 23890 89
all 23891
imp 23892 89
+ 12556 602
= 132 23894
imp 23895 89
all 23896
imp 23897 89
imp 23898 89
imp 23893 23899
imp 23900 89
= 1417 999
imp 23902 89
all 23903
imp 23904 89
+ 1004 845
= 17 23906
imp 23907 89
all 23908
imp 23909 89
imp 23910 89
imp 23905 23911
imp 23912 89
imp 23913 89
imp 23901 23914
imp 23915 89
imp 23916 89
imp 19548 23917
imp 23918 89
imp 23919 89
imp 393 23920
imp 23921 89
imp 23922 89
imp 377 23923
imp 23924 89
imp 23925 89
all 23926
imp 23927 89
imp 23928 89
all 23929
imp 23930 89
imp 23931 89
all 23932
imp 23933 89
imp 23934 89
all 23935
imp 23936 89
= 417 5
imp 14599 89
imp 23938 23939
imp 23940 89
imp 19568 23941
imp 23937 23942
all 23943
= 4221 12696
imp 23945 89
all 23946
imp 23947 89
+ 12701 690
= 132 23949
imp 23950 89
all 23951
imp 23952 89
imp 23953 89
imp 23948 23954
imp 23955 89
imp 23956 13611
imp 23957 89
imp 23958 89
imp 19775 23959
imp 23960 89
imp 23961 89
imp 393 23962
imp 23963 89
imp 23964 89
imp 377 23965
imp 23966 89
imp 23967 89
all 23968
imp 23969 89
imp 23970 89
all 23971
imp 23972 89
imp 23973 89
all 23974
imp 23975 89
imp 23976 89
all 23977
imp 23978 89
= 424 5
imp 23980 3814
imp 23981 89
imp 19795 23982
imp 23979 23983
all 23984
all 23985
imp 21940 12841
imp 23987 89
imp 23988 89
imp 393 23989
imp 23990 89
imp 23991 89
imp 377 23992
imp 23993 89
imp 23994 89
all 23995
imp 23996 89
imp 23997 89
all 23998
imp 23999 89
imp 24000 89
all 24001
imp 24002 89
imp 24003 89
all 24004
imp 24005 89
imp 24006 3816
imp 21960 24007
all 24008
all 24009
all 24010
spec 20767 690 20931
spec 24011 132 24012
spec 23986 117 24013
spec 23944 5 24014
spec 23889 1 24015
mp 23812 24016 6095
mp 17645 24017 6095
mp 23762 6095 6095
intro 24019
intro 24020
mp 23764 24018 24021
intro 24022
dne 24023
refl 5368
law 24025
subst 23760 117 1 24024 24026
subst 23758 70 417 23759 24027
* 1 132
= 20363 24029
imp 17548 20971
imp 17580 20978
imp 24032 89
imp 24033 89
imp 7022 24034
imp 24035 89
imp 24036 89
imp 17556 24037
imp 24038 89
imp 24039 89
all 24040
imp 24041 89
imp 24042 89
all 24043
imp 24044 89
imp 24045 89
all 24046
imp 24047 89
imp 24048 89
all 24049
imp 24050 89
imp 17554 24051
imp 24052 89
imp 24031 24053
imp 24054 89
= 417 0
imp 17763 24056
* 59 845
= 24058 17
imp 24059 89
imp 752 24060
imp 24061 89
imp 24062 89
imp 17795 24063
imp 24064 89
imp 24065 89
imp 7125 24066
imp 24067 89
imp 24068 89
imp 17771 24069
imp 24070 89
imp 24071 89
all 24072
imp 24073 89
imp 24074 89
all 24075
imp 24076 89
imp 24077 89
all 24078
imp 24079 89
imp 24080 89
all 24081
imp 24082 89
imp 17769 24083
imp 24084 89
imp 24057 24085
imp 24086 89
imp 17763 196
imp 17795 2350
imp 24089 89
imp 24090 89
imp 7125 24091
imp 24092 89
imp 24093 89
imp 17771 24094
imp 24095 89
imp 24096 89
all 24097
imp 24098 89
imp 24099 89
all 24100
imp 24101 89
imp 24102 89
all 24103
imp 24104 89
imp 24105 89
all 24106
imp 24107 89
imp 17769 24108
imp 24109 89
imp 24088 24110
imp 24111 89
imp 24112 10232
imp 24087 24113
imp 19486 196
imp 19518 2350
imp 24116 89
imp 24117 89
imp 7495 24118
imp 24119 89
imp 24120 89
imp 19494 24121
imp 24122 89
imp 24123 89
all 24124
imp 24125 89
imp 24126 89
all 24127
imp 24128 89
imp 24129 89
all 24130
imp 24131 89
imp 24132 89
all 24133
imp 24134 89
imp 19492 24135
imp 24136 89
imp 24115 24137
imp 24138 89
imp 24139 109
imp 21184 24140
all 24141
= 7754 117
imp 24143 89
all 24144
imp 24145 89
imp 24146 2384
= 118 658
imp 24148 89
all 24149
imp 24150 89
= 2390 1484
imp 7797 2442
imp 24153 89
imp 24154 89
imp 24152 24155
imp 24156 89
imp 24157 89
all 24158
imp 24159 89
imp 24160 89
all 24161
imp 24162 89
imp 24163 89
all 24164
imp 24165 89
imp 24166 89
all 24167
imp 24168 89
imp 24151 24169
imp 24170 89
imp 24147 24171
imp 24172 89
imp 24146 196
imp 7797 2467
imp 24175 89
imp 24176 89
imp 24152 24177
imp 24178 89
imp 24179 89
all 24180
imp 24181 89
imp 24182 89
all 24183
imp 24184 89
imp 24185 89
all 24186
imp 24187 89
imp 24188 89
all 24189
imp 24190 89
imp 24151 24191
imp 24192 89
imp 24174 24193
imp 24194 89
imp 24195 109
imp 24173 24196
all 24197
all 24198
spec 2493 479 6095
spec 24199 690 24200
spec 24142 245 24201
spec 24114 17 24202
mp 24055 24203 6095
mp 17604 24204 6095
refl 5382
law 24206
subst 24030 245 17 24205 24207
subst 23756 5368 417 24028 24208
subst 23755 5382 417 24209 6095
intro 24210
mp 19309 6095 6095
intro 24212
intro 24213
mp 23739 6095 24214
intro 24215
dne 24216
mp 19309 24211 24217
intro 24218
mp 23739 6095 22151
intro 24220
dne 24221
mp 17645 24219 24222
intro 24223
mp 23740 6095 6095
intro 24225
intro 24226
mp 23742 6095 24227
intro 24228
dne 24229
mp 23740 24224 24230
intro 24231
mp 23742 6095 22167
intro 24233
dne 24234
mp 17604 24232 24235
intro 24236
mp 23743 24237 6095
mp 23754 6095 24238
intro 24239
gen 24240
mp 23745 6095 24241
intro 24242
dne 24243
mp 23753 6095 24244
intro 24245
gen 24246
mp 23748 6095 24247
intro 24248
dne 24249
mp 23752 6095 24250
intro 24251
gen 24252
mp 23751 6095 24253
intro 24254
dne 24255
intro 24256
mp 23724 6095 22247
intro 24258
dne 24259
mp 5846 24257 24260
intro 24261
mp 23255 6095 6095
intro 24263
intro 24264
mp 23724 6095 24265
intro 24266
dne 24267
mp 23255 24262 24268
intro 24269
mp 23725 6095 6095
intro 24271
intro 24272
mp 23727 6095 24273
intro 24274
dne 24275
mp 23725 24270 24276
intro 24277
mp 23207 6095 6095
intro 24279
intro 24280
mp 23727 6095 24281
intro 24282
dne 24283
mp 23207 24278 24284
intro 24285
mp 23728 24286 6095
mp 23738 6095 24287
intro 24288
gen 24289
mp 23730 6095 24290
intro 24291
dne 24292
mp 23737 6095 24293
intro 24294
gen 24295
mp 23733 6095 24296
intro 24297
dne 24298
mp 3812 6095 24299
intro 24300
gen 24301
mp 23736 6095 24302
intro 24303
dne 24304
subst 3699 17 1 24305 6945
subst 23723 1 17 24306 10760
subst 23606 5 117 23722 24307
subst 23601 8 132 23605 24308
subst 10232 4948 132 24309 6095
intro 24310
mp 23270 6095 15533
intro 24312
dne 24313
mp 14214 24311 24314
intro 24315
mp 23269 6095 6095
intro 24317
intro 24318
mp 23270 6095 24319
intro 24320
dne 24321
mp 23269 24316 24322
intro 24323
mp 23271 6095 6095
intro 24325
intro 24326
mp 23273 6095 24327
intro 24328
dne 24329
mp 23271 24324 24330
intro 24331
mp 23147 6095 6095
intro 24333
intro 24334
mp 23273 6095 24335
intro 24336
dne 24337
mp 23147 24332 24338
intro 24339
mp 23274 24340 6095
mp 23600 6095 24341
intro 24342
gen 24343
mp 23276 6095 24344
intro 24345
dne 24346
mp 23599 6095 24347
intro 24348
gen 24349
mp 23279 23598 24350
intro 24351
dne 24352
intro 24353
mp 22745 6095 6095
intro 24355
intro 24356
mp 22747 6095 24357
intro 24358
dne 24359
mp 22745 24354 24360
intro 24361
mp 22744 6095 6095
intro 24363
intro 24364
mp 22747 6095 24365
intro 24366
dne 24367
mp 22744 24362 24368
intro 24369
mp 22748 6095 6095
intro 24371
intro 24372
mp 22750 6095 24373
intro 24374
dne 24375
mp 22748 24370 24376
intro 24377
mp 22624 6095 6095
intro 24379
intro 24380
mp 22750 6095 24381
intro 24382
dne 24383
mp 22624 24378 24384
intro 24385
mp 22751 24386 6095
mp 23129 6095 24387
intro 24388
gen 24389
mp 22753 6095 24390
intro 24391
dne 24392
mp 37 6095 24393
intro 24394
gen 24395
mp 22756 23128 24396
intro 24397
dne 24398
intro 24399
intro 24400
gen 24401
gen 24402
intro 24403
gen 24404
mp 22492 22588 24405
gen 24406
gen 24407
mp 5825 22440 24408
intro 24409
imp 15646 5747
all 24411
imp 24412 89
imp 15642 24413
imp 24414 89
imp 24415 89
imp 393 24416
imp 24417 89
imp 24418 89
all 24419
imp 24420 89
imp 24421 89
all 24422
imp 24423 89
imp 15646 1141
all 24425
imp 24426 89
imp 15672 24427
imp 24428 89
imp 24429 89
imp 393 24430
imp 24431 89
imp 24432 89
all 24433
imp 24434 89
imp 24435 89
all 24436
imp 24437 89
imp 22767 5633
imp 24438 24439
imp 24424 24440
all 24441
all 24442
all 24443
imp 5804 24444
all 24445
imp 15763 4356
imp 24447 89
imp 24448 89
all 24449
imp 24450 89
imp 24451 89
all 24452
imp 24453 89
imp 24454 89
all 24455
imp 24456 89
imp 24457 935
imp 24458 89
imp 24459 89
imp 341 24460
imp 24461 89
imp 24462 89
all 24463
imp 24464 89
imp 24465 89
all 24466
imp 24467 89
imp 2751 24468
all 24469
imp 24470 89
imp 6293 24471
imp 24472 89
imp 24473 89
imp 393 24474
imp 24475 89
imp 24476 89
all 24477
imp 24478 89
imp 24479 89
all 24480
imp 24481 89
imp 2751 4378
all 24483
imp 24484 89
imp 15811 24485
imp 24486 89
imp 24487 89
imp 393 24488
imp 24489 89
imp 24490 89
all 24491
imp 24492 89
imp 24493 89
all 24494
imp 24495 89
+ 5624 6397
= 6406 24497
imp 24498 89
all 24499
imp 24500 89
imp 24501 89
all 24502
imp 24503 89
imp 22536 24504
imp 24496 24505
imp 24482 24506
all 24507
all 24508
all 24509
ind 5804
* 478 1
+ 5 24512
= 51 1
* 478 0
+ 51 24515
= 24516 1
+ 5 24515
+ 17 24515
+ 17 24512
= 24519 24520
imp 1416 2846
all 24522
imp 24523 89
imp 1412 24524
imp 24525 89
imp 24526 89
imp 393 24527
imp 24528 89
imp 24529 89
all 24530
imp 24531 89
imp 24532 89
all 24533
imp 24534 89
imp 24535 196
imp 1416 6923
all 24537
imp 24538 89
imp 1412 24539
imp 24540 89
imp 24541 89
imp 393 24542
imp 24543 89
imp 24544 89
all 24545
imp 24546 89
imp 24547 89
all 24548
imp 24549 89
imp 24550 196
all 24551
spec 2932 132 6095
spec 24552 117 24553
spec 24536 1 24554
mp 22536 24555 6095
subst 6844 1 0 24556 6852
refl 24518
law 24558
subst 24521 0 1 24557 24559
+ 1 24515
= 24516 24561
imp 2751 1141
all 24563
imp 24564 89
imp 2747 24565
imp 24566 89
imp 24567 89
imp 393 24568
imp 24569 89
imp 24570 89
all 24571
imp 24572 89
imp 24573 89
all 24574
imp 24575 89
imp 24576 2098
spec 6817 117 6818
spec 24577 5 24578
mp 24496 24579 6095
subst 3718 5 51 24580 6659
refl 24516
law 24582
subst 24562 51 5 24581 24583
subst 24517 24518 24513 24560 24584
= 1 24516
= 24516 378
= 24515 1
* 13070 0
mul0 13070
law 24590
* 1 0
= 24515 24592
refl 24515
law 24594
subst 24593 478 13070 13178 24595
subst 24588 24589 0 24591 24596
subst 24587 24515 0 24597 24583
subst 24517 13160 51 13164 24598
subst 24586 24516 51 24599 24583
subst 24514 24516 24513 24585 24600
imp 2751 5747
all 24602
imp 24603 89
imp 2747 24604
imp 24605 89
imp 24606 89
imp 393 24607
imp 24608 89
imp 24609 89
all 24610
imp 24611 89
imp 24612 89
all 24613
imp 24614 89
imp 24615 2098
spec 6817 266 6818
spec 24616 17 24617
mp 24482 24618 6095
subst 3699 17 51 24619 6945
subst 6669 51 17 24620 6833
subst 6843 51 24513 24601 24621
intro 24622
intro 24623
intro 24624
gen 24625
gen 24626
gen 24627
mp 24510 24511 24628
imp 16024 7218
imp 24630 89
imp 24631 89
all 24632
imp 24633 89
imp 24634 89
all 24635
imp 24636 89
imp 24637 89
all 24638
imp 24639 89
imp 24640 935
imp 24641 89
imp 24642 89
imp 341 24643
imp 24644 89
imp 24645 89
all 24646
imp 24647 89
imp 24648 89
all 24649
imp 24650 89
imp 6978 24651
all 24652
imp 24653 89
imp 15978 24654
imp 24655 89
imp 24656 89
imp 393 24657
imp 24658 89
imp 24659 89
all 24660
imp 24661 89
imp 24662 89
all 24663
imp 24664 89
imp 16187 902
imp 24666 89
imp 24667 89
imp 16126 24668
imp 24669 89
imp 24670 89
all 24671
imp 24672 89
imp 24673 89
all 24674
imp 24675 89
imp 24676 89
all 24677
imp 24678 89
imp 24679 14215
imp 24680 89
imp 24681 89
imp 24665 24682
imp 24683 89
imp 24684 89
all 24685
imp 24686 89
imp 24687 89
all 24688
imp 16269 6779
imp 24690 89
imp 24691 89
all 24692
imp 24693 89
imp 24694 89
all 24695
imp 24696 89
imp 24697 89
all 24698
imp 24699 89
imp 24700 935
imp 24701 89
imp 24702 89
imp 341 24703
imp 24704 89
imp 24705 89
all 24706
imp 24707 89
imp 24708 89
all 24709
imp 24710 89
imp 6116 24711
all 24712
imp 24713 89
imp 16223 24714
imp 24715 89
imp 24716 89
imp 393 24717
imp 24718 89
imp 24719 89
all 24720
imp 24721 89
imp 24722 89
all 24723
imp 24724 89
imp 16361 7329
imp 24726 89
imp 24727 89
all 24728
imp 24729 89
imp 24730 89
all 24731
imp 24732 89
imp 24733 89
all 24734
imp 24735 89
imp 24736 935
imp 24737 89
imp 24738 89
imp 341 24739
imp 24740 89
imp 24741 89
all 24742
imp 24743 89
imp 24744 89
all 24745
imp 24746 89
imp 7410 24747
all 24748
imp 24749 89
imp 3501 24750
imp 24751 89
imp 24752 89
imp 393 24753
imp 24754 89
imp 24755 89
all 24756
imp 24757 89
imp 24758 89
all 24759
imp 24760 89
imp 16520 902
imp 24762 89
imp 24763 89
imp 16472 24764
imp 24765 89
imp 24766 89
all 24767
imp 24768 89
imp 24769 89
all 24770
imp 24771 89
imp 24772 89
all 24773
imp 24774 89
imp 24775 1384
imp 24776 89
imp 24777 89
imp 24761 24778
imp 24779 89
imp 24780 89
all 24781
imp 24782 89
imp 24783 89
all 24784
imp 24785 89
imp 24725 24786
imp 601 24651
all 24788
imp 24789 89
imp 597 24790
imp 24791 89
imp 24792 89
imp 393 24793
imp 24794 89
imp 24795 89
all 24796
imp 24797 89
imp 24798 89
all 24799
imp 24800 89
imp 16616 7821
imp 24802 89
imp 24803 89
all 24804
imp 24805 89
imp 24806 89
all 24807
imp 24808 89
imp 24809 89
all 24810
imp 24811 89
imp 24812 935
imp 24813 89
imp 24814 89
imp 341 24815
imp 24816 89
imp 24817 89
all 24818
imp 24819 89
imp 24820 89
all 24821
imp 24822 89
imp 976 24823
all 24824
imp 24825 89
imp 972 24826
imp 24827 89
imp 24828 89
imp 393 24829
imp 24830 89
imp 24831 89
all 24832
imp 24833 89
imp 24834 89
all 24835
imp 24836 89
imp 16709 902
imp 24838 89
imp 24839 89
imp 16683 24840
imp 24841 89
imp 24842 89
all 24843
imp 24844 89
imp 24845 89
all 24846
imp 24847 89
imp 24848 89
all 24849
imp 24850 89
imp 24851 1384
imp 24852 89
imp 24853 89
imp 24837 24854
imp 24855 89
imp 24856 89
all 24857
imp 24858 89
imp 24859 89
all 24860
imp 24861 89
imp 24801 24862
all 24863
imp 601 7351
all 24865
imp 24866 89
imp 597 24867
imp 24868 89
imp 24869 89
imp 393 24870
imp 24871 89
imp 24872 89
all 24873
imp 24874 89
imp 24875 89
all 24876
imp 24877 89
imp 1045 7932
imp 24879 89
imp 24880 89
all 24881
imp 24882 89
imp 24883 89
all 24884
imp 24885 89
imp 24886 89
all 24887
imp 24888 89
imp 24889 935
imp 24890 89
imp 24891 89
imp 341 24892
imp 24893 89
imp 24894 89
all 24895
imp 24896 89
imp 24897 89
all 24898
imp 24899 89
imp 976 24900
all 24901
imp 24902 89
imp 972 24903
imp 24904 89
imp 24905 89
imp 393 24906
imp 24907 89
imp 24908 89
all 24909
imp 24910 89
imp 24911 89
all 24912
imp 24913 89
imp 16834 902
imp 24915 89
imp 24916 89
imp 1262 24917
imp 24918 89
imp 24919 89
all 24920
imp 24921 89
imp 24922 89
all 24923
imp 24924 89
imp 24925 89
all 24926
imp 24927 89
imp 24928 1384
imp 24929 89
imp 24930 89
imp 24914 24931
imp 24932 89
imp 24933 89
all 24934
imp 24935 89
imp 24936 89
all 24937
imp 24938 89
imp 24878 24939
all 24940
all 24941
spec 1399 245 6095
spec 24942 243 24943
spec 24864 266 24944
spec 24787 17 24945
mp 24424 24946 6095
+ 13025 7374
= 7383 24948
imp 24949 89
all 24950
imp 24951 89
imp 24952 89
all 24953
imp 24954 89
+ 12048 7675
= 7684 24956
imp 24957 89
all 24958
imp 24959 89
imp 24960 89
all 24961
imp 24962 89
imp 3323 17686
imp 24964 89
imp 24965 89
imp 393 24966
imp 24967 89
imp 24968 89
all 24969
imp 24970 89
imp 24971 89
all 24972
imp 24973 89
imp 17010 902
imp 24975 89
imp 24976 89
imp 16949 24977
imp 24978 89
imp 24979 89
all 24980
imp 24981 89
imp 24982 89
all 24983
imp 24984 89
imp 24985 89
all 24986
imp 24987 89
imp 24988 8960
imp 24989 89
imp 24990 89
imp 24974 24991
imp 24992 89
imp 24993 89
all 24994
imp 24995 89
imp 24996 89
all 24997
imp 17054 7240
all 24999
imp 25000 89
imp 17050 25001
imp 25002 89
imp 25003 89
imp 393 25004
imp 25005 89
imp 25006 89
all 25007
imp 25008 89
imp 25009 89
all 25010
imp 25011 89
imp 17088 7737
all 25013
imp 25014 89
imp 17084 25015
imp 25016 89
imp 25017 89
imp 393 25018
imp 25019 89
imp 25020 89
all 25021
imp 25022 89
imp 25023 89
all 25024
imp 25025 89
imp 17114 17734
imp 25027 89
imp 25028 89
imp 393 25029
imp 25030 89
imp 25031 89
all 25032
imp 25033 89
imp 25034 89
all 25035
imp 25036 89
imp 17239 902
imp 25038 89
imp 25039 89
imp 17191 25040
imp 25041 89
imp 25042 89
all 25043
imp 25044 89
imp 25045 89
all 25046
imp 25047 89
imp 25048 89
all 25049
imp 25050 89
imp 25051 1384
imp 25052 89
imp 25053 89
imp 25037 25054
imp 25055 89
imp 25056 89
all 25057
imp 25058 89
imp 25059 89
all 25060
imp 25061 89
imp 25026 25062
imp 601 7843
all 25064
imp 25065 89
imp 597 25066
imp 25067 89
imp 25068 89
imp 393 25069
imp 25070 89
imp 25071 89
all 25072
imp 25073 89
imp 25074 89
all 25075
imp 25076 89
imp 976 9080
all 25078
imp 25079 89
imp 972 25080
imp 25081 89
imp 25082 89
imp 393 25083
imp 25084 89
imp 25085 89
all 25086
imp 25087 89
imp 25088 89
all 25089
imp 25090 89
imp 17350 902
imp 25092 89
imp 25093 89
imp 17324 25094
imp 25095 89
imp 25096 89
all 25097
imp 25098 89
imp 25099 89
all 25100
imp 25101 89
imp 25102 89
all 25103
imp 25104 89
imp 25105 1384
imp 25106 89
imp 25107 89
imp 25091 25108
imp 25109 89
imp 25110 89
all 25111
imp 25112 89
imp 25113 89
all 25114
imp 25115 89
imp 25077 25116
all 25117
imp 601 7954
all 25119
imp 25120 89
imp 597 25121
imp 25122 89
imp 25123 89
imp 393 25124
imp 25125 89
imp 25126 89
all 25127
imp 25128 89
imp 25129 89
all 25130
imp 25131 89
imp 1045 9249
imp 25133 89
imp 25134 89
all 25135
imp 25136 89
imp 25137 89
all 25138
imp 25139 89
imp 25140 89
all 25141
imp 25142 89
imp 25143 935
imp 25144 89
imp 25145 89
imp 341 25146
imp 25147 89
imp 25148 89
all 25149
imp 25150 89
imp 25151 89
all 25152
imp 25153 89
imp 976 25154
all 25155
imp 25156 89
imp 972 25157
imp 25158 89
imp 25159 89
imp 393 25160
imp 25161 89
imp 25162 89
all 25163
imp 25164 89
imp 25165 89
all 25166
imp 25167 89
imp 17475 902
imp 25169 89
imp 25170 89
imp 1262 25171
imp 25172 89
imp 25173 89
all 25174
imp 25175 89
imp 25176 89
all 25177
imp 25178 89
imp 25179 89
all 25180
imp 25181 89
imp 25182 1384
imp 25183 89
imp 25184 89
imp 25168 25185
imp 25186 89
imp 25187 89
all 25188
imp 25189 89
imp 25190 89
all 25191
imp 25192 89
imp 25132 25193
all 25194
all 25195
spec 1399 424 6095
spec 25196 417 25197
spec 25118 246 25198
spec 25063 117 25199
mp 25012 25200 6095
+ 12066 7977
= 7986 25202
imp 25203 89
all 25204
imp 25205 89
imp 25206 89
all 25207
imp 25208 89
+ 10196 8280
= 8289 25210
imp 25211 89
all 25212
imp 25213 89
imp 25214 89
all 25215
imp 25216 89
imp 17530 14259
all 25218
imp 25219 89
imp 706 25220
imp 25221 89
imp 25222 89
imp 393 25223
imp 25224 89
imp 25225 89
all 25226
imp 25227 89
imp 25228 89
all 25229
imp 25230 89
imp 17645 2782
imp 25232 89
imp 25233 89
imp 17604 25234
imp 25235 89
imp 25236 89
all 25237
imp 25238 89
imp 25239 89
all 25240
imp 25241 89
imp 25242 89
all 25243
imp 25244 89
imp 25245 17661
imp 25246 89
imp 25247 89
imp 25231 25248
imp 25249 89
imp 25250 89
all 25251
imp 25252 89
imp 25253 89
all 25254
imp 17683 16891
imp 25256 89
imp 25257 89
imp 393 25258
imp 25259 89
imp 25260 89
all 25261
imp 25262 89
imp 25263 89
all 25264
imp 25265 89
imp 17709 17121
imp 25267 89
imp 25268 89
imp 393 25269
imp 25270 89
imp 25271 89
all 25272
imp 25273 89
imp 25274 89
all 25275
imp 25276 89
imp 473 14298
all 25278
imp 25279 89
imp 1226 25280
imp 25281 89
imp 25282 89
imp 393 25283
imp 25284 89
imp 25285 89
all 25286
imp 25287 89
imp 25288 89
all 25289
imp 25290 89
imp 17860 2782
imp 25292 89
imp 25293 89
imp 17819 25294
imp 25295 89
imp 25296 89
all 25297
imp 25298 89
imp 25299 89
all 25300
imp 25301 89
imp 25302 89
all 25303
imp 25304 89
imp 25305 1384
imp 25306 89
imp 25307 89
imp 25291 25308
imp 25309 89
imp 25310 89
all 25311
imp 25312 89
imp 25313 89
all 25314
imp 25315 89
imp 25277 25316
imp 601 14259
all 25318
imp 25319 89
imp 597 25320
imp 25321 89
imp 25322 89
imp 393 25323
imp 25324 89
imp 25325 89
all 25326
imp 25327 89
imp 25328 89
all 25329
imp 25330 89
imp 976 10815
all 25332
imp 25333 89
imp 972 25334
imp 25335 89
imp 25336 89
imp 393 25337
imp 25338 89
imp 25339 89
all 25340
imp 25341 89
imp 25342 89
all 25343
imp 25344 89
imp 17971 2782
imp 25346 89
imp 25347 89
imp 17945 25348
imp 25349 89
imp 25350 89
all 25351
imp 25352 89
imp 25353 89
all 25354
imp 25355 89
imp 25356 89
all 25357
imp 25358 89
imp 25359 1384
imp 25360 89
imp 25361 89
imp 25345 25362
imp 25363 89
imp 25364 89
all 25365
imp 25366 89
imp 25367 89
all 25368
imp 25369 89
imp 25331 25370
all 25371
imp 782 14276
imp 25373 89
imp 25374 89
all 25375
imp 25376 89
imp 25377 89
all 25378
imp 25379 89
imp 25380 89
all 25381
imp 25382 89
imp 25383 935
imp 25384 89
imp 25385 89
imp 341 25386
imp 25387 89
imp 25388 89
all 25389
imp 25390 89
imp 25391 89
all 25392
imp 25393 89
imp 601 25394
all 25395
imp 25396 89
imp 597 25397
imp 25398 89
imp 25399 89
imp 393 25400
imp 25401 89
imp 25402 89
all 25403
imp 25404 89
imp 25405 89
all 25406
imp 25407 89
imp 1045 11122
imp 25409 89
imp 25410 89
all 25411
imp 25412 89
imp 25413 89
all 25414
imp 25415 89
imp 25416 89
all 25417
imp 25418 89
imp 25419 935
imp 25420 89
imp 25421 89
imp 341 25422
imp 25423 89
imp 25424 89
all 25425
imp 25426 89
imp 25427 89
all 25428
imp 25429 89
imp 976 25430
all 25431
imp 25432 89
imp 972 25433
imp 25434 89
imp 25435 89
imp 393 25436
imp 25437 89
imp 25438 89
all 25439
imp 25440 89
imp 25441 89
all 25442
imp 25443 89
imp 18096 2782
imp 25445 89
imp 25446 89
imp 1262 25447
imp 25448 89
imp 25449 89
all 25450
imp 25451 89
imp 25452 89
all 25453
imp 25454 89
imp 25455 89
all 25456
imp 25457 89
imp 25458 1384
imp 25459 89
imp 25460 89
imp 25444 25461
imp 25462 89
imp 25463 89
all 25464
imp 25465 89
imp 25466 89
all 25467
imp 25468 89
imp 25408 25469
all 25470
all 25471
spec 2889 406 6095
spec 25472 399 25473
spec 25372 424 25474
spec 25317 132 25475
mp 25266 25476 6095
+ 399 4015
+ 25478 8580
= 8589 25479
imp 25480 89
all 25481
imp 25482 89
imp 25483 89
all 25484
imp 25485 89
+ 10125 8602
= 8611 25487
imp 25488 89
all 25489
imp 25490 89
imp 25491 89
all 25492
imp 25493 89
* 478 5
+ 117 25495
+ 25496 24520
+ 132 5623
+ 25498 25496
= 25499 1
* 478 8
+ 4948 25501
* 478 18
+ 3146 25503
= 25504 1
+ 424 25501
+ 399 25503
+ 399 24512
= 25507 25508
refl 25506
law 25510
subst 25509 8 417 18173 25511
+ 1 25503
= 25504 25513
refl 25502
law 25515
subst 25514 4948 424 18182 25516
subst 25505 25506 10196 25512 25517
+ 5 18187
+ 5 25519
+ 1 25520
+ 1 25521
+ 1 25522
= 1 25504
+ 5 5
+ 5 25525
+ 1 25526
+ 1 25527
+ 1 25528
+ 4926 25529
+ 5 13029
+ 5 25531
+ 5 25532
+ 18191 25533
= 25534 1
+ 5 4975
+ 5 25536
+ 1 25537
+ 1 25538
+ 1 25539
+ 17 25540
+ 17 4924
+ 17 25542
+ 5 25543
+ 5 25544
+ 5 25545
+ 117 25546
= 25547 1
+ 17 25539
+ 1 25549
+ 117 25545
+ 5 25551
= 25552 8
= 25551 1
+ 17 25538
+ 1 25555
+ 117 25544
+ 5 25557
= 25558 8
= 25557 1
+ 17 25537
+ 1 25561
+ 117 25543
+ 5 25563
= 25564 8
= 25563 1
+ 17 25536
+ 5 25567
+ 117 25542
+ 17 25569
= 25570 25
= 25569 1
+ 5 18200
+ 17 18202
= 25574 25
refl 25573
law 25576
subst 25575 18200 18187 18214 25577
spec 18207 4975 18213
subst 25572 25573 25519 25578 25579
refl 25568
law 25581
subst 25571 25567 25519 25580 25582
spec 18207 25536 18213
subst 25566 25568 25520 25583 25584
refl 25562
law 25586
subst 25565 25561 25520 25585 25587
spec 18220 25537 18221
subst 25560 25562 25521 25588 25589
refl 25556
law 25591
subst 25559 25555 25521 25590 25592
spec 18220 25538 18221
subst 25554 25556 25522 25593 25594
refl 25550
law 25596
subst 25553 25549 25522 25595 25597
spec 18220 25539 18221
subst 25548 25550 25523 25598 25599
+ 117 25529
+ 17 25601
+ 132 25533
+ 117 25603
= 25604 118
= 25603 1
+ 117 25528
+ 1 25607
+ 132 25532
+ 5 25609
= 25610 8
= 25609 1
+ 117 25527
+ 1 25613
+ 132 25531
+ 5 25615
= 25616 8
= 25615 1
+ 117 25526
+ 1 25619
+ 132 13029
+ 5 25621
= 25622 8
= 25621 1
+ 117 25525
+ 5 25625
+ 132 13028
+ 17 25627
= 25628 25
= 25627 1
+ 5 140
+ 17 138
= 25632 25
refl 25631
law 25634
subst 25633 140 4975 18233 25635
+ 132 25
= 25637 18327
spec 13057 5 13058
spec 25638 5 25639
subst 25630 25631 25536 25636 25640
refl 25626
law 25642
subst 25629 25625 25536 25641 25643
spec 25638 25525 25639
subst 25624 25626 25537 25644 25645
refl 25620
law 25647
subst 25623 25619 25537 25646 25648
spec 18210 25526 18237
subst 25618 25620 25538 25649 25650
refl 25614
law 25652
subst 25617 25613 25538 25651 25653
spec 18210 25527 18237
subst 25612 25614 25539 25654 25655
refl 25608
law 25657
subst 25611 25607 25539 25656 25658
spec 18210 25528 18237
subst 25606 25608 25540 25659 25660
refl 25602
law 25662
subst 25605 25601 25540 25661 25663
spec 18244 25529 18250
subst 25535 25602 25541 25664 25665
subst 25535 25541 25523 25600 25666
+ 4926 25501
+ 18191 25503
= 25669 18243
= 25503 1
* 13070 13
* 13070 18192
= 25673 1
+ 1 25525
+ 1 25675
+ 13 25676
+ 5 13028
+ 5 25678
+ 18192 25679
= 25680 1
+ 5 25676
+ 1 25682
+ 17 25679
+ 5 25684
= 25685 8
= 25684 1
+ 5 25675
+ 1 25688
+ 17 25678
+ 5 25690
= 25691 8
spec 32 25525 18307
refl 25689
law 25694
subst 25692 25688 25527 25693 25695
spec 32 25675 18307
subst 25687 25689 25528 25696 25697
refl 25683
law 25699
subst 25686 25682 25528 25698 25700
+ 18192 1
= 25702 31
spec 23 1 6095
spec 22 5 25704
spec 25703 25676 25705
subst 25681 25683 25529 25701 25706
* 13069 13
+ 18258 25708
* 13069 18192
+ 18259 25710
= 25711 1
+ 13 25708
+ 18192 25710
= 25714 25702
= 25710 1
+ 13 13
+ 18192 18192
= 25718 1
+ 5 13
+ 1 25720
+ 17 18192
+ 5 25722
= 25723 8
spec 32 5 18307
refl 25721
law 25726
subst 25724 25720 25675 25725 25727
spec 25703 13 25705
subst 25719 25721 25676 25728 25729
+ 18258 18258
+ 18259 18259
= 25732 1
+ 13 18258
+ 18192 18259
= 25735 25702
refl 25734
law 25737
subst 25736 18258 13 18284 25738
+ 1 18259
= 25732 25740
refl 25731
law 25742
subst 25741 18258 13 18284 25743
subst 25733 25734 25717 25739 25744
spec 13101 13 13108
subst 25716 25731 25717 25745 25746
subst 25716 25717 25676 25730 25747
refl 25713
law 25749
subst 25715 25708 25676 25748 25750
+ 1 25710
= 25711 25752
refl 25709
law 25754
subst 25753 18258 13 18284 25755
subst 25712 25713 25677 25751 25756
spec 13122 13 13123
subst 25674 25709 25677 25757 25758
subst 25674 25677 25529 25707 25759
* 13070 8
* 13070 18
= 25762 13120
refl 25761
law 25764
subst 25763 8 13 18288 25765
* 1 18
= 25503 25767
refl 25501
law 25769
subst 25768 478 13070 13178 25770
subst 25671 25761 25672 25766 25771
subst 25671 25672 25529 25760 25772
refl 25668
law 25774
subst 25670 25501 25529 25773 25775
subst 25514 4948 4926 13047 25516
subst 25505 25668 25530 25776 25777
subst 25505 25530 25523 25667 25778
subst 25524 25502 25523 25779 25516
+ 1 42
+ 1 25781
+ 25537 25782
+ 25543 25537
= 25784 1
+ 1 25519
+ 1 25786
+ 1 25787
+ 5 25788
+ 17 18191
+ 17 25790
+ 5 25791
+ 5 25792
+ 5 25793
+ 17 25794
= 25795 1
+ 5 25787
+ 1 25797
+ 17 25793
+ 5 25799
= 25800 8
= 25799 1
+ 5 25786
+ 1 25803
+ 17 25792
+ 5 25805
= 25806 8
spec 32 25519 18307
refl 25804
law 25809
subst 25807 25803 25521 25808 25810
spec 32 25786 18307
subst 25802 25804 25522 25811 25812
refl 25798
law 25814
subst 25801 25797 25522 25813 25815
spec 32 25787 18307
subst 25796 25798 25523 25816 25817
+ 25536 25782
+ 5 25819
+ 25542 25537
+ 17 25821
= 25822 25
= 25821 1
+ 1 18188
+ 1 25825
+ 5 25826
+ 5 25790
+ 5 25828
+ 5 25829
+ 17 25830
= 25831 1
+ 5 25825
+ 1 25833
+ 17 25829
+ 5 25835
= 25836 8
= 25835 1
+ 5 18188
+ 1 25839
+ 17 25828
+ 5 25841
= 25842 8
spec 32 18187 18307
refl 25840
law 25845
subst 25843 25839 25786 25844 25846
spec 32 18188 18307
subst 25838 25840 25787 25847 25848
refl 25834
law 25850
subst 25837 25833 25787 25849 25851
spec 32 25825 18307
subst 25832 25834 25788 25852 25853
+ 4975 25782
+ 5 25855
+ 4924 25537
+ 17 25857
= 25858 25
= 25857 1
+ 1 18303
+ 1 25861
+ 5 25862
+ 5 18191
+ 5 25864
+ 5 25865
+ 17 25866
= 25867 1
+ 5 25861
+ 1 25869
+ 17 25865
+ 5 25871
= 25872 8
= 25871 1
+ 1 18304
+ 17 25864
+ 5 25876
= 25877 8
refl 25875
law 25879
subst 25878 18304 18188 18308 25880
spec 32 18303 18307
subst 25874 25875 25825 25881 25882
refl 25870
law 25884
subst 25873 25869 25825 25883 25885
spec 32 25861 18307
subst 25868 25870 25826 25886 25887
+ 117 25782
+ 5 25889
+ 132 25537
+ 17 25891
= 25892 25
= 25891 1
+ 117 25781
+ 1 25895
+ 132 25536
+ 5 25897
= 25898 8
= 25897 1
+ 1 18309
+ 5 18311
= 25902 8
refl 25901
law 25904
subst 25903 18309 18303 18322 25905
spec 18210 42 18237
subst 25900 25901 25861 25906 25907
refl 25896
law 25909
subst 25899 25895 25861 25908 25910
spec 18210 25781 18237
subst 25894 25896 25862 25911 25912
refl 25890
law 25914
subst 25893 25889 25862 25913 25915
spec 18328 25782 18332
subst 25860 25890 25863 25916 25917
subst 25860 25863 25826 25888 25918
refl 25856
law 25920
subst 25859 25855 25826 25919 25921
+ 25542 1
+ 17 18326
= 25923 25924
spec 18330 4975 18331
spec 25925 25782 25926
subst 25824 25856 25827 25922 25927
subst 25824 25827 25788 25854 25928
refl 25820
law 25930
subst 25823 25819 25788 25929 25931
+ 25543 1
+ 17 25923
= 25933 25934
spec 18330 25536 18331
spec 25935 25782 25936
subst 25785 25820 25789 25932 25937
subst 25785 25789 25523 25818 25938
+ 25537 24520
+ 25543 25496
= 25941 25933
= 25496 1
+ 1 1
+ 1 25944
+ 17 25945
= 25619 1
+ 17 25944
+ 1 25948
= 25626 8
= 25625 1
+ 1 25
= 25631 8
refl 25952
law 25954
subst 25953 25 42 18343 25955
spec 18220 1 18221
subst 25951 25952 25781 25956 25957
refl 25949
law 25959
subst 25950 25948 25781 25958 25960
spec 18220 25944 18221
subst 25947 25949 25782 25961 25962
= 25496 118
= 25495 1
* 13070 5
= 25966 1
* 13069 5
+ 379 25968
= 25969 1
+ 1 13099
+ 5 25968
= 25972 8
= 25968 1
+ 379 379
= 25975 1
+ 1 55
+ 5 379
= 25978 8
refl 25977
law 25980
subst 25979 55 1 18273 25981
= 25975 18264
refl 13100
law 25984
subst 25983 55 1 18273 25985
subst 25976 25977 25944 25982 25986
spec 13101 1 13108
subst 25974 13100 25944 25987 25988
refl 25971
law 25990
subst 25973 13099 25944 25989 25991
+ 1 25968
= 25969 25993
refl 13121
law 25995
subst 25994 55 1 18273 25996
subst 25970 25971 25945 25992 25997
spec 13122 1 13123
subst 25967 13121 25945 25998 25999
= 25495 64
refl 24512
law 26002
subst 26001 478 13070 13178 26003
subst 25965 13120 25945 26000 26004
refl 24520
law 26006
subst 25964 24512 25945 26005 26007
subst 25943 25946 25782 25963 26008
refl 25940
law 26010
subst 25942 24520 25782 26009 26011
+ 1 25496
= 25499 26013
= 25498 1
= 25498 133
= 5623 1
= 13071 1
= 13075 1
= 13079 25
= 13074 1
= 13083 1
= 13086 25
refl 25978
law 26024
subst 26023 379 5 18267 26025
= 13083 18271
refl 25975
law 26028
subst 26027 379 5 18267 26029
subst 26022 25978 25525 26026 26030
spec 13101 5 13108
subst 26021 25975 25525 26031 26032
refl 25972
law 26034
subst 26020 25968 25525 26033 26035
+ 1 13074
= 13075 26037
refl 25969
law 26039
subst 26038 379 5 18267 26040
subst 26019 25972 25526 26036 26041
spec 13122 5 13123
subst 26018 25969 25526 26042 26043
* 1 17
= 5623 26045
refl 25495
law 26047
subst 26046 478 13070 13178 26048
subst 26017 25966 25526 26044 26049
refl 25496
law 26051
subst 26016 25495 25526 26050 26052
subst 26015 25619 25537 25646 26053
refl 25497
law 26055
subst 26014 25496 25537 26054 26056
subst 25500 25940 25783 26012 26057
subst 25500 25783 25523 25939 26058
subst 25500 25523 25502 25780 26059
subst 25500 25502 10196 25518 26060
subst 25500 25497 10196 26061 26056
+ 417 12047
+ 245 12936
+ 26063 26064
+ 26065 10107
= 18368 26066
imp 26067 89
all 26068
imp 26069 89
imp 26070 89
all 26071
imp 26072 89
+ 25498 8602
= 18382 26074
imp 26075 89
all 26076
imp 26077 89
imp 26078 89
all 26079
imp 26080 89
+ 26064 8602
= 18391 26082
imp 26083 89
all 26084
imp 26085 89
imp 26086 89
all 26087
imp 26088 89
+ 26063 10107
= 18400 26090
imp 26091 89
all 26092
imp 26093 89
imp 26094 89
all 26095
imp 26096 89
+ 26063 17
+ 26098 10107
= 18418 26099
imp 26100 89
all 26101
imp 26102 89
imp 26103 89
all 26104
imp 26105 89
imp 18416 26106
imp 26097 26107
+ 424 12065
+ 26109 6342
= 12117 26110
imp 26111 89
all 26112
imp 26113 89
imp 26114 89
all 26115
imp 26116 89
+ 26109 17
+ 26118 6342
= 18447 26119
imp 26120 89
all 26121
imp 26122 89
imp 26123 89
all 26124
imp 26125 89
imp 18446 26126
imp 26117 26127
all 26128
spec 18488 25496 18513
spec 26129 132 26130
spec 26108 24520 26131
imp 18535 9080
all 26133
imp 26134 89
imp 18531 26135
imp 26136 89
imp 26137 89
imp 393 26138
imp 26139 89
imp 26140 89
all 26141
imp 26142 89
imp 26143 89
all 26144
imp 26145 89
imp 18623 9058
imp 26147 89
imp 26148 89
all 26149
imp 26150 89
imp 26151 89
all 26152
imp 26153 89
imp 26154 89
all 26155
imp 26156 89
imp 26157 935
imp 26158 89
imp 26159 89
imp 341 26160
imp 26161 89
imp 26162 89
all 26163
imp 26164 89
imp 26165 89
all 26166
imp 26167 89
imp 18535 26168
all 26169
imp 26170 89
imp 18561 26171
imp 26172 89
imp 26173 89
imp 393 26174
imp 26175 89
imp 26176 89
all 26177
imp 26178 89
imp 26179 89
all 26180
imp 26181 89
imp 18734 9249
imp 26183 89
imp 26184 89
all 26185
imp 26186 89
imp 26187 89
all 26188
imp 26189 89
imp 26190 89
all 26191
imp 26192 89
imp 26193 935
imp 26194 89
imp 26195 89
imp 341 26196
imp 26197 89
imp 26198 89
all 26199
imp 26200 89
imp 26201 89
all 26202
imp 26203 89
imp 6337 26204
all 26205
imp 26206 89
imp 18671 26207
imp 26208 89
imp 26209 89
imp 393 26210
imp 26211 89
imp 26212 89
all 26213
imp 26214 89
imp 26215 89
all 26216
imp 26217 89
imp 6337 9271
all 26219
imp 26220 89
imp 18782 26221
imp 26222 89
imp 26223 89
imp 393 26224
imp 26225 89
imp 26226 89
all 26227
imp 26228 89
imp 26229 89
all 26230
imp 26231 89
imp 18808 25280
imp 26233 89
imp 26234 89
imp 393 26235
imp 26236 89
imp 26237 89
all 26238
imp 26239 89
imp 26240 89
all 26241
imp 26242 89
+ 417 5623
+ 26244 10107
= 18400 26245
imp 26246 89
all 26247
imp 26248 89
imp 26249 89
all 26250
imp 26251 89
imp 26243 26252
imp 26232 26253
imp 26218 26254
imp 2656 10960
all 26256
imp 26257 89
imp 18843 26258
imp 26259 89
imp 26260 89
imp 393 26261
imp 26262 89
imp 26263 89
all 26264
imp 26265 89
imp 26266 89
all 26267
imp 26268 89
imp 2656 8799
all 26270
imp 26271 89
imp 18869 26272
imp 26273 89
imp 26274 89
imp 393 26275
imp 26276 89
imp 26277 89
all 26278
imp 26279 89
imp 26280 89
all 26281
imp 26282 89
imp 4122 10815
all 26284
imp 26285 89
imp 18895 26286
imp 26287 89
imp 26288 89
imp 393 26289
imp 26290 89
imp 26291 89
all 26292
imp 26293 89
imp 26294 89
all 26295
imp 26296 89
+ 5624 6342
= 12117 26298
imp 26299 89
all 26300
imp 26301 89
imp 26302 89
all 26303
imp 26304 89
imp 26297 26305
imp 26283 26306
imp 26269 26307
all 26308
imp 5190 11079
all 26310
imp 26311 89
imp 16986 26312
imp 26313 89
imp 26314 89
imp 393 26315
imp 26316 89
imp 26317 89
all 26318
imp 26319 89
imp 26320 89
all 26321
imp 26322 89
imp 5190 9460
all 26324
imp 26325 89
imp 8638 26326
imp 26327 89
imp 26328 89
imp 393 26329
imp 26330 89
imp 26331 89
all 26332
imp 26333 89
imp 26334 89
all 26335
imp 26336 89
imp 18965 11144
all 26338
imp 26339 89
imp 18961 26340
imp 26341 89
imp 26342 89
imp 393 26343
imp 26344 89
imp 26345 89
all 26346
imp 26347 89
imp 26348 89
all 26349
imp 26350 89
+ 5624 2661
= 18980 26352
imp 26353 89
all 26354
imp 26355 89
imp 26356 89
all 26357
imp 26358 89
imp 26351 26359
imp 26337 26360
imp 26323 26361
all 26362
all 26363
spec 26364 245 6095
spec 26309 117 26365
spec 26255 5 26366
mp 26182 26367 6095
mp 26146 26368 6095
mp 25231 26369 6095
mp 26089 26132 26370
imp 19100 5560
imp 26372 89
imp 26373 89
imp 19059 26374
imp 26375 89
imp 26376 89
all 26377
imp 26378 89
imp 26379 89
all 26380
imp 26381 89
imp 26382 89
all 26383
imp 26384 89
= 424 69
imp 26386 89
imp 19100 26387
imp 26388 89
imp 26389 89
imp 19145 26390
imp 26391 89
imp 26392 89
all 26393
imp 26394 89
imp 26395 89
all 26396
imp 26397 89
imp 26398 89
all 26399
imp 26400 89
= 399 69
imp 26402 89
imp 19261 26403
imp 26404 89
imp 26405 89
imp 19220 26406
imp 26407 89
imp 26408 89
all 26409
imp 26410 89
imp 26411 89
all 26412
imp 26413 89
imp 26414 89
all 26415
imp 26416 89
= 417 69
imp 26418 89
imp 19261 26419
imp 26420 89
imp 26421 89
imp 19308 26422
imp 26423 89
imp 26424 89
all 26425
imp 26426 89
imp 26427 89
all 26428
imp 26429 89
imp 26430 89
all 26431
imp 26432 89
+ 245 5623
+ 26434 10107
= 18409 26435
imp 26436 89
all 26437
imp 26438 89
imp 26439 89
all 26440
imp 26441 89
imp 25305 26442
imp 26433 26443
imp 26417 26444
imp 19421 20239
imp 26446 89
imp 26447 89
imp 19395 26448
imp 26449 89
imp 26450 89
all 26451
imp 26452 89
imp 26453 89
all 26454
imp 26455 89
imp 26456 89
all 26457
imp 26458 89
imp 19421 5607
imp 26460 89
imp 26461 89
imp 19468 26462
imp 26463 89
imp 26464 89
all 26465
imp 26466 89
imp 26467 89
all 26468
imp 26469 89
imp 26470 89
all 26471
imp 26472 89
imp 19568 2782
imp 26474 89
imp 26475 89
imp 19542 26476
imp 26477 89
imp 26478 89
all 26479
imp 26480 89
imp 26481 89
all 26482
imp 26483 89
imp 26484 89
all 26485
imp 26486 89
= 12236 26298
imp 26488 89
all 26489
imp 26490 89
imp 26491 89
all 26492
imp 26493 89
imp 26487 26494
imp 26473 26495
imp 26459 26496
all 26497
imp 19650 5560
imp 26499 89
imp 26500 89
imp 19624 26501
imp 26502 89
imp 26503 89
all 26504
imp 26505 89
imp 26506 89
all 26507
imp 26508 89
imp 26509 89
all 26510
imp 26511 89
imp 19650 5607
imp 26513 89
imp 26514 89
imp 19695 26515
imp 26516 89
imp 26517 89
all 26518
imp 26519 89
imp 26520 89
all 26521
imp 26522 89
imp 26523 89
all 26524
imp 26525 89
imp 19795 2782
imp 26527 89
imp 26528 89
imp 19769 26529
imp 26530 89
imp 26531 89
all 26532
imp 26533 89
imp 26534 89
all 26535
imp 26536 89
imp 26537 89
all 26538
imp 26539 89
imp 26540 26359
imp 26526 26541
imp 26512 26542
all 26543
all 26544
imp 19902 5560
imp 26546 89
imp 26547 89
imp 19876 26548
imp 26549 89
imp 26550 89
all 26551
imp 26552 89
imp 26553 89
all 26554
imp 26555 89
imp 26556 89
all 26557
imp 26558 89
imp 19902 5607
imp 26560 89
imp 26561 89
imp 19947 26562
imp 26563 89
imp 26564 89
all 26565
imp 26566 89
imp 26567 89
all 26568
imp 26569 89
imp 26570 89
all 26571
imp 26572 89
= 19962 11356
imp 26574 89
all 26575
imp 26576 89
imp 26577 89
all 26578
imp 26579 89
imp 14391 26580
imp 26573 26581
imp 26559 26582
all 26583
all 26584
all 26585
imp 20001 5560
imp 26587 89
imp 26588 89
imp 5510 26589
imp 26590 89
imp 26591 89
all 26592
imp 26593 89
imp 26594 89
all 26595
imp 26596 89
imp 26597 89
all 26598
imp 26599 89
imp 20001 5607
imp 26601 89
imp 26602 89
imp 5605 26603
imp 26604 89
imp 26605 89
all 26606
imp 26607 89
imp 26608 89
all 26609
imp 26610 89
imp 26611 89
all 26612
imp 26613 89
imp 14490 11575
imp 26614 26615
imp 26600 26616
all 26617
all 26618
all 26619
all 26620
spec 5641 602 6095
spec 26621 845 26622
spec 26586 406 26623
spec 26545 132 26624
spec 26498 17 26625
spec 26445 1 26626
mp 26401 26627 6095
mp 26385 26628 6095
mp 25245 26629 6095
mp 26081 26371 26630
subst 26073 3402 399 18381 26631
subst 18155 25497 10196 26062 26632
intro 26633
mp 25246 6095 20052
intro 26635
dne 26636
mp 17660 26634 26637
intro 26638
mp 25245 6095 6095
intro 26640
intro 26641
mp 25246 6095 26642
intro 26643
dne 26644
mp 25245 26639 26645
intro 26646
mp 25247 6095 6095
intro 26648
intro 26649
mp 25249 6095 26650
intro 26651
dne 26652
mp 25247 26647 26653
intro 26654
mp 25231 6095 6095
intro 26656
intro 26657
mp 25249 6095 26658
intro 26659
dne 26660
mp 25231 26655 26661
intro 26662
mp 25250 26663 6095
mp 25494 6095 26664
intro 26665
gen 26666
mp 25252 6095 26667
intro 26668
dne 26669
mp 25486 6095 26670
intro 26671
gen 26672
mp 25255 25477 26673
intro 26674
dne 26675
intro 26676
mp 24989 6095 14145
intro 26678
dne 26679
mp 8959 26677 26680
intro 26681
mp 24988 6095 6095
intro 26683
intro 26684
mp 24989 6095 26685
intro 26686
dne 26687
mp 24988 26682 26688
intro 26689
mp 24990 6095 6095
intro 26691
intro 26692
mp 24992 6095 26693
intro 26694
dne 26695
mp 24990 26690 26696
intro 26697
mp 24974 6095 6095
intro 26699
intro 26700
mp 24992 6095 26701
intro 26702
dne 26703
mp 24974 26698 26704
intro 26705
mp 24993 26706 6095
mp 25217 6095 26707
intro 26708
gen 26709
mp 24995 6095 26710
intro 26711
dne 26712
mp 25209 6095 26713
intro 26714
gen 26715
mp 24998 25201 26716
intro 26717
dne 26718
intro 26719
mp 24680 6095 15533
intro 26721
dne 26722
mp 14214 26720 26723
intro 26724
mp 24679 6095 6095
intro 26726
intro 26727
mp 24680 6095 26728
intro 26729
dne 26730
mp 24679 26725 26731
intro 26732
mp 24681 6095 6095
intro 26734
intro 26735
mp 24683 6095 26736
intro 26737
dne 26738
mp 24681 26733 26739
intro 26740
mp 24665 6095 6095
intro 26742
intro 26743
mp 24683 6095 26744
intro 26745
dne 26746
mp 24665 26741 26747
intro 26748
mp 24684 26749 6095
mp 24963 6095 26750
intro 26751
gen 26752
mp 24686 6095 26753
intro 26754
dne 26755
mp 24955 6095 26756
intro 26757
gen 26758
mp 24689 24947 26759
intro 26760
dne 26761
intro 26762
intro 26763
intro 26764
gen 26765
gen 26766
gen 26767
intro 26768
gen 26769
mp 24446 24629 26770
gen 26771
gen 26772
mp 5807 24410 26773
intro 26774
imp 16520 26387
imp 26776 89
imp 26777 89
imp 20224 26778
imp 26779 89
imp 26780 89
all 26781
imp 26782 89
imp 26783 89
all 26784
imp 26785 89
imp 26786 89
all 26787
imp 17645 19423
imp 26789 89
imp 26790 89
imp 17604 26791
imp 26792 89
imp 26793 89
all 26794
imp 26795 89
imp 26796 89
all 26797
imp 26798 89
imp 26799 89
all 26800
+ 10144 10107
= 14510 26802
imp 26803 89
all 26804
imp 26805 89
imp 26806 89
all 26807
imp 26808 89
+ 12086 6342
= 14519 26810
imp 26811 89
all 26812
imp 26813 89
imp 26814 89
all 26815
imp 26816 89
+ 690 3616
+ 26818 2661
= 14545 26819
imp 26820 89
all 26821
imp 26822 89
imp 26823 89
all 26824
imp 26825 89
* 17 24512
+ 845 26827
* 117 25495
+ 602 26829
= 26830 1
* 478 70
+ 845 26832
* 478 153
+ 602 26834
+ 602 24512
= 26835 26836
subst 20291 406 70 6095 13009
refl 26833
law 26839
subst 26837 70 406 26838 26840
+ 26045 845
+ 26045 26842
+ 26045 26843
= 1 26835
= 26835 1
+ 26045 26045
+ 26045 26847
+ 845 26848
* 5 117
+ 26850 26850
+ 26850 26851
+ 602 26852
= 26853 1
+ 845 26847
+ 26045 26855
+ 602 26851
+ 26850 26857
+ 26850 1
= 26858 26859
= 26857 1
+ 845 26045
+ 26045 26862
+ 602 26850
+ 26850 26864
= 26865 26859
spec 20303 26045 20304
refl 26863
law 26868
subst 26866 26862 26842 26867 26869
+ 602 26859
+ 26850 20301
= 26871 26872
+ 690 8
+ 690 1
+ 5 26875
= 26874 26876
all 26877
spec 34 845 6095
spec 26878 26045 26879
spec 26873 26045 26880
subst 26861 26863 26843 26870 26881
refl 26856
law 26883
subst 26860 26855 26843 26882 26884
spec 26873 26847 26880
subst 26854 26856 26844 26885 26886
= 26835 20301
= 26834 1
* 13070 26045
* 13070 26850
= 26891 1
* 51 26045
* 13069 26045
+ 26893 26894
* 51 26850
* 13069 26850
+ 26896 26897
= 26898 1
+ 26045 26894
+ 26850 26897
= 26901 26859
= 26897 1
+ 26893 26893
+ 26896 26896
= 26905 1
+ 26045 26893
+ 26850 26896
= 26908 26859
spec 56 26045 6095
refl 26907
law 26911
subst 26909 26893 26045 26910 26912
+ 1 26896
= 26905 26914
refl 26904
law 26916
subst 26915 26893 26045 26910 26917
subst 26906 26907 26847 26913 26918
spec 13101 26045 13108
subst 26903 26904 26847 26919 26920
refl 26900
law 26922
subst 26902 26894 26847 26921 26923
+ 1 26897
= 26898 26925
refl 26895
law 26927
subst 26926 26893 26045 26910 26928
subst 26899 26900 26848 26924 26929
spec 13122 26045 13123
subst 26892 26895 26848 26930 26931
* 13070 70
* 13070 153
= 26934 13120
spec 20311 1 20312
refl 26933
law 26937
subst 26935 70 26045 26936 26938
* 1 153
= 26834 26940
refl 26832
law 26942
subst 26941 478 13070 13178 26943
subst 26889 26933 26890 26939 26944
subst 26889 26890 26848 26932 26945
subst 26888 26832 26848 26946 26840
subst 26846 26849 26844 26887 26947
subst 26845 26833 26844 26948 26840
= 26830 20301
= 26829 1
* 17 25945
* 117 25526
= 26953 1
* 17 25944
+ 70 26955
* 117 25525
+ 153 26957
= 26958 1
+ 26045 26955
+ 26850 26957
= 26961 26859
= 26957 1
+ 70 70
+ 153 153
= 26965 1
+ 26045 70
+ 26850 153
= 26968 26859
refl 26967
law 26970
subst 26969 70 26045 26936 26971
+ 1 153
= 26965 26973
refl 26964
law 26975
subst 26974 70 26045 26936 26976
subst 26966 26967 26847 26972 26977
* 117 8
+ 153 1640
= 26979 26980
* 132 8
+ 3737 3739
= 26982 26983
all 26984
spec 74 17 6095
spec 26985 1 26986
spec 26981 1 26987
subst 26963 26964 26847 26978 26988
refl 26960
law 26990
subst 26962 26955 26847 26989 26991
+ 1 26957
= 26958 26993
refl 26956
law 26995
subst 26994 70 26045 26936 26996
subst 26959 26960 26848 26992 26997
spec 26981 25944 26987
subst 26954 26956 26848 26998 26999
= 26829 1640
refl 26827
law 27002
subst 27001 24512 25945 26005 27003
subst 26951 26952 26848 27000 27004
refl 26828
law 27006
subst 26950 26827 26848 27005 27007
subst 26831 26849 26844 26887 27008
subst 26831 26844 26833 26949 27009
subst 26831 26833 10144 26841 27010
* 245 12936
+ 479 27012
+ 27013 5195
= 20334 27014
imp 27015 89
all 27016
imp 27017 89
imp 27018 89
all 27019
imp 27020 89
* 17 424
+ 845 27022
* 406 399
= 27024 1
* 20351 424
* 20353 399
= 27027 1
* 245 424
+ 27029 27022
* 417 399
* 117 399
+ 27031 27032
= 27033 1
* 245 132
+ 27035 27022
+ 3872 27032
+ 1 27032
= 27037 27038
subst 20367 845 27035 6095 14784
refl 27036
law 27041
subst 27039 27035 845 27040 27042
+ 5285 27032
= 27033 27044
mp 20374 6095 6095
intro 27046
intro 27047
mp 20377 20938 27048
intro 27049
dne 27050
refl 27030
law 27052
subst 27045 424 132 27051 27053
subst 27034 27036 27023 27043 27054
+ 27022 27029
= 1 27033
+ 27031 1
+ 1 27031
= 27058 27059
spec 15 27029 6095
spec 27060 27022 27061
subst 27057 27030 27056 27062 27053
spec 20959 424 20965
subst 27028 27056 27030 27063 27064
subst 27028 27030 27023 27055 27065
* 1 399
= 27024 27067
refl 5024
law 27069
subst 27068 399 20351 21376 27070
subst 27025 27026 27023 27066 27071
subst 20348 5024 27023 27072 6095
subst 20347 602 27023 27073 10778
* 132 406
+ 27075 1436
* 132 5623
+ 27077 2661
= 27076 27078
imp 27079 89
all 27080
imp 27081 89
imp 27082 89
all 27083
imp 27084 89
* 245 845
+ 27086 660
= 27087 5205
imp 27088 89
all 27089
imp 27090 89
imp 27091 89
all 27092
imp 27093 89
+ 479 27086
+ 27095 660
= 27096 21423
imp 27097 89
all 27098
imp 27099 89
imp 27100 89
all 27101
imp 27102 89
imp 27094 27103
imp 21410 27104
spec 21455 27022 21510
spec 27105 26827 27106
mp 21401 27107 21521
= 12454 12917
imp 27109 89
all 27110
imp 27111 89
imp 27112 89
all 27113
imp 27114 89
= 27087 21556
imp 27116 89
all 27117
imp 27118 89
imp 27119 89
all 27120
imp 27121 89
imp 12602 27122
imp 21546 27123
spec 21588 424 21625
spec 27124 24512 27125
mp 21538 27126 21628
* 801 1
+ 21631 27128
* 801 5
+ 21666 27130
= 27131 1
= 1 25495
subst 27133 24512 25945 26005 26003
+ 0 25945
spec 3 25945 6095
+ 0 27128
+ 0 27130
= 27138 2
= 27130 1
= 27130 64
refl 27128
law 27142
subst 27141 801 13070 13234 27143
subst 27140 13120 25945 26000 27144
refl 27137
law 27146
subst 27139 27128 25945 27145 27147
+ 1 27130
= 27131 27149
spec 49 5 6095
refl 27129
law 27152
subst 27150 21631 0 27151 27153
subst 27132 27137 27135 27148 27154
subst 27132 27135 25945 27136 27155
subst 27132 25945 24512 27134 27156
+ 21802 5195
= 20334 27158
imp 27159 89
all 27160
imp 27161 89
imp 27162 89
all 27163
imp 27164 89
= 21803 5205
imp 27166 89
all 27167
imp 27168 89
imp 27169 89
all 27170
imp 27171 89
imp 27172 27165
spec 21695 27129 21696
spec 27173 424 27174
mp 21708 6095 6095
intro 27176
intro 27177
mp 21710 22126 27178
intro 27179
dne 27180
mp 21708 27175 27181
subst 27165 424 424 18181 27182
subst 12602 27129 24512 27157 27183
mp 27115 27127 27184
mp 27085 27108 27185
subst 27021 27023 602 27074 27186
subst 14587 26828 10144 27011 27187
intro 27188
mp 19422 6095 6095
intro 27190
intro 27191
mp 26789 6095 27192
intro 27193
dne 27194
mp 19422 27189 27195
intro 27196
mp 26789 6095 22151
intro 27198
dne 27199
mp 17645 27197 27200
intro 27201
mp 26790 6095 6095
intro 27203
intro 27204
mp 26792 6095 27205
intro 27206
dne 27207
mp 26790 27202 27208
intro 27209
mp 26792 6095 22167
intro 27211
dne 27212
mp 17604 27210 27213
intro 27214
mp 26793 27215 6095
mp 26826 6095 27216
intro 27217
gen 27218
mp 26795 6095 27219
intro 27220
dne 27221
mp 26817 6095 27222
intro 27223
gen 27224
mp 26798 6095 27225
intro 27226
dne 27227
mp 26809 6095 27228
intro 27229
gen 27230
mp 26801 6095 27231
intro 27232
dne 27233
intro 27234
mp 26386 6095 6095
intro 27236
intro 27237
mp 26776 6095 27238
intro 27239
dne 27240
mp 26386 27235 27241
intro 27242
mp 26776 6095 22203
intro 27244
dne 27245
mp 16520 27243 27246
intro 27247
mp 26777 6095 6095
intro 27249
intro 27250
mp 26779 6095 27251
intro 27252
dne 27253
mp 26777 27248 27254
intro 27255
mp 26779 6095 22219
intro 27257
dne 27258
mp 20224 27256 27259
intro 27260
mp 26780 27261 6095
mp 25494 6095 27262
intro 27263
gen 27264
mp 26782 6095 27265
intro 27266
dne 27267
mp 25486 6095 27268
intro 27269
gen 27270
mp 26785 6095 27271
intro 27272
dne 27273
mp 25217 6095 27274
intro 27275
gen 27276
mp 26788 6095 27277
intro 27278
dne 27279
intro 27280
mp 5559 6095 6095
intro 27282
intro 27283
mp 5561 6095 27284
intro 27285
dne 27286
mp 5559 27281 27287
intro 27288
mp 5561 6095 22255
intro 27290
dne 27291
mp 5558 27289 27292
intro 27293
mp 5562 6095 6095
intro 27295
intro 27296
mp 5564 6095 27297
intro 27298
dne 27299
mp 5562 27294 27300
intro 27301
mp 5564 6095 22271
intro 27303
dne 27304
mp 5510 27302 27305
intro 27306
mp 5565 27307 6095
mp 25209 6095 27308
intro 27309
gen 27310
mp 5567 6095 27311
intro 27312
dne 27313
mp 24963 6095 27314
intro 27315
gen 27316
mp 5570 6095 27317
intro 27318
dne 27319
mp 24955 6095 27320
intro 27321
gen 27322
mp 5573 6095 27323
intro 27324
dne 27325
intro 27326
intro 27327
intro 27328
gen 27329
gen 27330
gen 27331
gen 27332
gen 27333
gen 27334
mp 5642 26775 27335
intro 27336
= 7 630
imp 27338 89
all 27339
imp 27340 89
imp 27341 89
imp 634 27342
imp 27343 89
* 630 245
* 478 1267
* 27346 132
+ 27345 27347
* 1484 5
+ 27348 27349
* 1484 1
+ 117 27351
= 27350 27352
imp 27353 89
all 27354
imp 27355 89
imp 27356 89
all 27357
imp 27358 89
* 1267 245
* 630 132
+ 27360 27361
+ 27362 27349
+ 17 27351
= 27363 27364
imp 27365 89
all 27366
imp 27367 89
imp 27368 89
all 27369
imp 27370 89
imp 27371 89
imp 27359 27372
imp 27373 89
imp 27374 89
imp 27344 27375
imp 27376 89
imp 464 27377
imp 449 27378
imp 433 27379
imp 415 27380
imp 1266 27381
all 27382
all 27383
all 27384
all 27385
all 27386
imp 27387 1348
imp 27388 89
imp 27389 89
imp 393 27390
imp 27391 89
imp 27392 89
imp 377 27393
imp 27394 89
imp 27395 89
all 27396
imp 27397 89
imp 27398 89
all 27399
imp 27400 89
imp 27401 89
all 27402
imp 27403 89
imp 27404 89
all 27405
imp 27406 89
= 244 845
imp 27408 89
all 27409
imp 27410 89
= 416 845
imp 27412 89
all 27413
imp 27414 89
imp 27415 89
imp 27411 27416
imp 27417 89
* 845 117
* 10143 17
+ 27419 27420
* 602 5
+ 27421 27422
* 602 1
+ 245 27424
= 27423 27425
imp 27426 89
all 27427
imp 27428 89
imp 27429 89
all 27430
imp 27431 89
* 406 117
* 845 17
+ 27433 27434
+ 27435 27422
+ 132 27424
= 27436 27437
imp 27438 89
all 27439
imp 27440 89
imp 27441 89
all 27442
imp 27443 89
imp 27444 89
imp 27432 27445
imp 27446 89
imp 27447 89
imp 27418 27448
imp 27449 89
imp 27450 89
imp 27407 27451
imp 27452 89
imp 27453 89
all 27454
imp 27455 89
imp 27456 89
all 27457
= 394 2648
imp 27459 89
all 27460
imp 27461 89
= 7 1267
imp 27463 89
all 27464
imp 27465 89
imp 27466 89
imp 1431 27467
imp 27468 89
* 478 658
* 27470 132
+ 27360 27471
* 630 5
+ 27472 27473
* 630 1
+ 117 27475
= 27474 27476
imp 27477 89
all 27478
imp 27479 89
imp 27480 89
all 27481
imp 27482 89
* 1267 132
+ 3913 27484
+ 27485 27473
+ 17 27475
= 27486 27487
imp 27488 89
all 27489
imp 27490 89
imp 27491 89
all 27492
imp 27493 89
imp 27494 89
imp 27483 27495
imp 27496 89
imp 27497 89
imp 27469 27498
imp 27499 89
imp 464 27500
imp 449 27501
imp 433 27502
imp 415 27503
imp 27462 27504
all 27505
all 27506
all 27507
all 27508
all 27509
* 3308 117
s 27511
= 2191 27512
imp 27513 89
all 27514
imp 27515 89
* 1 27512
+ 27517 424
= 132 27518
imp 27519 89
all 27520
imp 27521 89
imp 27522 89
imp 27516 27523
imp 27524 89
imp 27525 3561
imp 27526 89
imp 27527 89
imp 27510 27528
imp 27529 89
imp 27530 89
imp 393 27531
imp 27532 89
imp 27533 89
imp 377 27534
imp 27535 89
imp 27536 89
all 27537
imp 27538 89
imp 27539 89
all 27540
imp 27541 89
imp 27542 89
all 27543
imp 27544 89
imp 27545 89
all 27546
imp 27547 89
= 7 1484
imp 27549 89
all 27550
imp 27551 89
imp 27552 89
imp 4235 27553
imp 27554 89
* 1484 245
* 478 630
* 27557 132
+ 27556 27558
* 787 5
+ 27559 27560
* 787 1
+ 117 27562
= 27561 27563
imp 27564 89
all 27565
imp 27566 89
imp 27567 89
all 27568
imp 27569 89
* 1484 132
+ 27345 27571
+ 27572 27560
+ 17 27562
= 27573 27574
imp 27575 89
all 27576
imp 27577 89
imp 27578 89
all 27579
imp 27580 89
imp 27581 89
imp 27570 27582
imp 27583 89
imp 27584 89
imp 27555 27585
imp 27586 89
imp 464 27587
imp 449 27588
imp 433 27589
imp 415 27590
imp 22686 27591
all 27592
all 27593
all 27594
all 27595
all 27596
imp 27597 22710
imp 27598 89
imp 27599 89
imp 393 27600
imp 27601 89
imp 27602 89
imp 377 27603
imp 27604 89
imp 27605 89
all 27606
imp 27607 89
imp 27608 89
all 27609
imp 27610 89
imp 27611 89
all 27612
imp 27613 89
imp 27614 89
all 27615
imp 27616 89
= 394 602
imp 27618 89
all 27619
imp 27620 89
= 416 602
imp 27622 89
all 27623
imp 27624 89
imp 27625 89
imp 27621 27626
imp 27627 89
* 602 117
* 12085 17
+ 27629 27630
* 690 5
+ 27631 27632
* 690 1
+ 417 27634
= 27633 27635
imp 27636 89
all 27637
imp 27638 89
imp 27639 89
all 27640
imp 27641 89
* 602 17
+ 27419 27643
+ 27644 27632
+ 132 27634
= 27645 27646
imp 27647 89
all 27648
imp 27649 89
imp 27650 89
all 27651
imp 27652 89
imp 27653 89
imp 27642 27654
imp 27655 89
imp 27656 89
imp 27628 27657
imp 27658 89
imp 27659 89
imp 27617 27660
imp 27661 89
imp 27662 89
all 27663
imp 27664 89
imp 27665 89
all 27666
imp 27667 89
imp 27548 27668
imp 5514 27381
all 27670
all 27671
all 27672
all 27673
all 27674
imp 27675 5538
imp 27676 89
imp 27677 89
imp 393 27678
imp 27679 89
imp 27680 89
imp 377 27681
imp 27682 89
imp 27683 89
all 27684
imp 27685 89
imp 27686 89
all 27687
imp 27688 89
imp 27689 89
all 27690
imp 27691 89
imp 27692 89
all 27693
imp 27694 89
= 7 787
imp 27696 89
all 27697
imp 27698 89
imp 27699 89
imp 993 27700
imp 27701 89
* 787 245
* 478 1484
* 27704 132
+ 27703 27705
* 804 5
+ 27706 27707
* 804 1
+ 117 27709
= 27708 27710
imp 27711 89
all 27712
imp 27713 89
imp 27714 89
all 27715
imp 27716 89
* 787 132
+ 27556 27718
+ 27719 27707
+ 17 27709
= 27720 27721
imp 27722 89
all 27723
imp 27724 89
imp 27725 89
all 27726
imp 27727 89
imp 27728 89
imp 27717 27729
imp 27730 89
imp 27731 89
imp 27702 27732
imp 27733 89
imp 464 27734
imp 449 27735
imp 433 27736
imp 415 27737
imp 22844 27738
all 27739
all 27740
all 27741
all 27742
all 27743
imp 27744 22868
imp 27745 89
imp 27746 89
imp 393 27747
imp 27748 89
imp 27749 89
imp 377 27750
imp 27751 89
imp 27752 89
all 27753
imp 27754 89
imp 27755 89
all 27756
imp 27757 89
imp 27758 89
all 27759
imp 27760 89
imp 27761 89
all 27762
imp 27763 89
= 244 690
imp 27765 89
all 27766
imp 27767 89
= 416 690
imp 27769 89
all 27770
imp 27771 89
imp 27772 89
imp 27768 27773
imp 27774 89
* 690 117
* 3616 17
+ 27776 27777
+ 27778 3619
+ 245 3621
= 27779 27780
imp 27781 89
all 27782
imp 27783 89
imp 27784 89
all 27785
imp 27786 89
* 690 17
+ 27629 27788
+ 27789 3619
+ 132 3621
= 27790 27791
imp 27792 89
all 27793
imp 27794 89
imp 27795 89
all 27796
imp 27797 89
imp 27798 89
imp 27787 27799
imp 27800 89
imp 27801 89
imp 27775 27802
imp 27803 89
imp 27804 89
imp 27764 27805
imp 27806 89
imp 27807 89
all 27808
imp 27809 89
imp 27810 89
all 27811
imp 27812 89
imp 27695 27813
all 27814
imp 4728 27591
all 27816
all 27817
all 27818
all 27819
all 27820
imp 27821 4769
imp 27822 89
imp 27823 89
imp 393 27824
imp 27825 89
imp 27826 89
imp 377 27827
imp 27828 89
imp 27829 89
all 27830
imp 27831 89
imp 27832 89
all 27833
imp 27834 89
imp 27835 89
all 27836
imp 27837 89
imp 27838 89
all 27839
imp 27840 89
= 7 804
imp 27842 89
all 27843
imp 27844 89
imp 27845 89
imp 6993 27846
imp 27847 89
* 804 245
* 478 787
* 27850 132
+ 27849 27851
* 1046 5
+ 27852 27853
* 1046 1
+ 117 27855
= 27854 27856
imp 27857 89
all 27858
imp 27859 89
imp 27860 89
all 27861
imp 27862 89
* 804 132
+ 27703 27864
+ 27865 27853
+ 17 27855
= 27866 27867
imp 27868 89
all 27869
imp 27870 89
imp 27871 89
all 27872
imp 27873 89
imp 27874 89
imp 27863 27875
imp 27876 89
imp 27877 89
imp 27848 27878
imp 27879 89
imp 464 27880
imp 449 27881
imp 433 27882
imp 415 27883
imp 3905 27884
all 27885
all 27886
all 27887
all 27888
all 27889
imp 27890 4804
imp 27891 89
imp 27892 89
imp 393 27893
imp 27894 89
imp 27895 89
imp 377 27896
imp 27897 89
imp 27898 89
all 27899
imp 27900 89
imp 27901 89
all 27902
imp 27903 89
imp 27904 89
all 27905
imp 27906 89
imp 27907 89
all 27908
imp 27909 89
= 244 479
imp 27911 89
all 27912
imp 27913 89
= 416 479
imp 27915 89
all 27916
imp 27917 89
imp 27918 89
imp 27914 27919
imp 27920 89
* 479 117
* 478 690
* 27923 17
+ 27922 27924
* 465 5
+ 27925 27926
* 465 1
+ 245 27928
= 27927 27929
imp 27930 89
all 27931
imp 27932 89
imp 27933 89
all 27934
imp 27935 89
* 479 17
+ 27776 27937
+ 27938 27926
+ 132 27928
= 27939 27940
imp 27941 89
all 27942
imp 27943 89
imp 27944 89
all 27945
imp 27946 89
imp 27947 89
imp 27936 27948
imp 27949 89
imp 27950 89
imp 27921 27951
imp 27952 89
imp 27953 89
imp 27910 27954
imp 27955 89
imp 27956 89
all 27957
imp 27958 89
imp 27959 89
all 27960
imp 27961 89
imp 27841 27962
all 27963
all 27964
+ 27703 4128
+ 27966 27707
= 27967 27710
imp 27968 89
all 27969
imp 27970 89
imp 27971 89
all 27972
imp 27973 89
+ 477 27718
+ 27975 27707
= 27976 27721
imp 27977 89
all 27978
imp 27979 89
imp 27980 89
all 27981
imp 27982 89
imp 27983 89
imp 27974 27984
imp 27985 89
imp 27986 89
imp 27702 27987
imp 27988 89
imp 464 27989
imp 449 27990
imp 433 27991
imp 415 27992
imp 4728 27993
all 27994
all 27995
all 27996
all 27997
all 27998
imp 27999 4769
imp 28000 89
imp 28001 89
imp 393 28002
imp 28003 89
imp 28004 89
imp 377 28005
imp 28006 89
imp 28007 89
all 28008
imp 28009 89
imp 28010 89
all 28011
imp 28012 89
imp 28013 89
all 28014
imp 28015 89
imp 28016 89
all 28017
imp 28018 89
= 7 1046
imp 28020 89
all 28021
imp 28022 89
imp 28023 89
imp 7096 28024
imp 28025 89
* 1046 245
+ 28027 3915
* 1059 5
+ 28028 28029
* 1059 1
+ 117 28031
= 28030 28032
imp 28033 89
all 28034
imp 28035 89
imp 28036 89
all 28037
imp 28038 89
* 1046 132
+ 3928 28040
+ 28041 28029
+ 17 28031
= 28042 28043
imp 28044 89
all 28045
imp 28046 89
imp 28047 89
all 28048
imp 28049 89
imp 28050 89
imp 28039 28051
imp 28052 89
imp 28053 89
imp 28026 28054
imp 28055 89
imp 464 28056
imp 449 28057
imp 433 28058
imp 415 28059
imp 3905 28060
all 28061
all 28062
all 28063
all 28064
all 28065
imp 28066 4804
imp 28067 89
imp 28068 89
imp 393 28069
imp 28070 89
imp 28071 89
imp 377 28072
imp 28073 89
imp 28074 89
all 28075
imp 28076 89
imp 28077 89
all 28078
imp 28079 89
imp 28080 89
all 28081
imp 28082 89
imp 28083 89
all 28084
imp 28085 89
= 244 465
imp 28087 89
all 28088
imp 28089 89
= 416 465
imp 28091 89
all 28092
imp 28093 89
imp 28094 89
imp 28090 28095
imp 28096 89
* 465 117
+ 28098 4837
+ 28099 484
+ 245 486
= 28100 28101
imp 28102 89
all 28103
imp 28104 89
imp 28105 89
all 28106
imp 28107 89
* 465 17
+ 4848 28109
+ 28110 484
+ 132 486
= 28111 28112
imp 28113 89
all 28114
imp 28115 89
imp 28116 89
all 28117
imp 28118 89
imp 28119 89
imp 28108 28120
imp 28121 89
imp 28122 89
imp 28097 28123
imp 28124 89
imp 28125 89
imp 28086 28126
imp 28127 89
imp 28128 89
all 28129
imp 28130 89
imp 28131 89
all 28132
imp 28133 89
imp 28019 28134
all 28135
all 28136
all 28137
+ 4129 27853
= 28139 27856
imp 28140 89
all 28141
imp 28142 89
imp 28143 89
all 28144
imp 28145 89
+ 4142 27853
= 28147 27867
imp 28148 89
all 28149
imp 28150 89
imp 28151 89
all 28152
imp 28153 89
imp 28154 89
imp 28146 28155
imp 28156 89
imp 28157 89
imp 27848 28158
imp 28159 89
imp 464 28160
imp 449 28161
imp 433 28162
imp 415 28163
imp 4728 28164
all 28165
all 28166
all 28167
all 28168
all 28169
imp 28170 4769
imp 28171 89
imp 28172 89
imp 393 28173
imp 28174 89
imp 28175 89
imp 377 28176
imp 28177 89
imp 28178 89
all 28179
imp 28180 89
imp 28181 89
all 28182
imp 28183 89
imp 28184 89
all 28185
imp 28186 89
imp 28187 89
all 28188
imp 28189 89
= 7 1059
imp 28191 89
all 28192
imp 28193 89
imp 28194 89
imp 7466 28195
imp 28196 89
* 6719 5
+ 3916 28198
* 6719 1
+ 117 28200
= 28199 28201
imp 28202 89
all 28203
imp 28204 89
imp 28205 89
all 28206
imp 28207 89
+ 3930 28198
+ 17 28200
= 28209 28210
imp 28211 89
all 28212
imp 28213 89
imp 28214 89
all 28215
imp 28216 89
imp 28217 89
imp 28208 28218
imp 28219 89
imp 28220 89
imp 28197 28221
imp 28222 89
imp 464 28223
imp 449 28224
imp 433 28225
imp 415 28226
imp 3905 28227
all 28228
all 28229
all 28230
all 28231
all 28232
imp 28233 4804
imp 28234 89
imp 28235 89
imp 393 28236
imp 28237 89
imp 28238 89
imp 377 28239
imp 28240 89
imp 28241 89
all 28242
imp 28243 89
imp 28244 89
all 28245
imp 28246 89
imp 28247 89
all 28248
imp 28249 89
imp 28250 89
all 28251
imp 28252 89
= 244 483
imp 28254 89
all 28255
imp 28256 89
= 416 483
imp 28258 89
all 28259
imp 28260 89
imp 28261 89
imp 28257 28262
imp 28263 89
+ 4838 4130
+ 245 4132
= 28265 28266
imp 28267 89
all 28268
imp 28269 89
imp 28270 89
all 28271
imp 28272 89
+ 4850 4130
+ 132 4132
= 28274 28275
imp 28276 89
all 28277
imp 28278 89
imp 28279 89
all 28280
imp 28281 89
imp 28282 89
imp 28273 28283
imp 28284 89
imp 28285 89
imp 28264 28286
imp 28287 89
imp 28288 89
imp 28253 28289
imp 28290 89
imp 28291 89
all 28292
imp 28293 89
imp 28294 89
all 28295
imp 28296 89
imp 28190 28297
all 28298
all 28299
all 28300
all 28301
spec 4880 424 6095
spec 28302 417 28303
spec 28138 245 28304
spec 27965 132 28305
spec 27815 5 28306
spec 27669 1 28307
mp 4103 28308 6095
imp 2514 89
imp 4998 28310
imp 28311 89
* 5010 245
+ 5025 28313
+ 28314 5013
= 28315 5028
imp 28316 89
all 28317
imp 28318 89
imp 28319 89
all 28320
imp 28321 89
* 406 245
+ 20349 28323
+ 28324 5013
= 28325 5039
imp 28326 89
all 28327
imp 28328 89
imp 28329 89
all 28330
imp 28331 89
imp 28332 89
imp 28322 28333
imp 28334 89
imp 28335 89
imp 28312 28336
imp 28337 89
* 845 424
* 10143 417
+ 28339 28340
+ 28341 27422
= 28342 27425
imp 28343 89
all 28344
imp 28345 89
imp 28346 89
all 28347
imp 28348 89
* 845 417
+ 5009 28350
+ 28351 27422
= 28352 27437
imp 28353 89
all 28354
imp 28355 89
imp 28356 89
all 28357
imp 28358 89
imp 28359 89
imp 28349 28360
imp 28361 89
imp 28362 89
imp 27418 28363
imp 28364 89
mp 27418 6095 6095
* 12085 424
+ 27643 28367
+ 28368 27632
= 28369 27635
imp 28370 89
all 28371
imp 28372 89
imp 28373 89
all 28374
imp 28375 89
* 602 424
+ 27434 28377
+ 28378 27632
+ 245 27634
= 28379 28380
imp 28381 89
all 28382
imp 28383 89
imp 28384 89
all 28385
imp 28386 89
imp 28387 89
imp 28376 28388
imp 28389 89
= 1 417
= 245 5
imp 28392 23885
= 1417 1316
imp 28394 89
all 28395
imp 28396 89
+ 1321 845
= 132 28398
imp 28399 89
all 28400
imp 28401 89
imp 28402 89
imp 28397 28403
imp 28404 89
= 2970 1331
imp 28406 89
all 28407
imp 28408 89
+ 1336 406
= 17 28410
imp 28411 89
all 28412
imp 28413 89
imp 28414 89
imp 28409 28415
imp 28416 89
imp 28417 89
imp 28405 28418
imp 28419 89
imp 28420 89
imp 27387 28421
imp 28422 89
imp 28423 89
imp 393 28424
imp 28425 89
imp 28426 89
imp 377 28427
imp 28428 89
imp 28429 89
all 28430
imp 28431 89
imp 28432 89
all 28433
imp 28434 89
imp 28435 89
all 28436
imp 28437 89
imp 28438 89
all 28439
imp 28440 89
= 604 22694
imp 28442 89
all 28443
imp 28444 89
+ 22699 602
= 132 28446
imp 28447 89
all 28448
imp 28449 89
imp 28450 89
imp 28445 28451
imp 28452 89
= 1417 693
imp 28454 89
all 28455
imp 28456 89
+ 698 845
= 17 28458
imp 28459 89
all 28460
imp 28461 89
imp 28462 89
imp 28457 28463
imp 28464 89
imp 28465 89
imp 28453 28466
imp 28467 89
imp 28468 89
imp 27597 28469
imp 28470 89
imp 28471 89
imp 393 28472
imp 28473 89
imp 28474 89
imp 377 28475
imp 28476 89
imp 28477 89
all 28478
imp 28479 89
imp 28480 89
all 28481
imp 28482 89
imp 28483 89
all 28484
imp 28485 89
imp 28486 89
all 28487
imp 28488 89
= 2191 22694
imp 28490 89
all 28491
imp 28492 89
+ 22699 424
= 132 28494
imp 28495 89
all 28496
imp 28497 89
imp 28498 89
imp 28493 28499
imp 28500 89
imp 28501 5123
imp 28502 89
imp 28503 89
imp 27597 28504
imp 28505 89
imp 28506 89
imp 393 28507
imp 28508 89
imp 28509 89
imp 377 28510
imp 28511 89
imp 28512 89
all 28513
imp 28514 89
imp 28515 89
all 28516
imp 28517 89
imp 28518 89
all 28519
imp 28520 89
imp 28521 89
all 28522
imp 28523 89
= 417 17
imp 28525 23939
imp 28526 89
imp 28524 28527
imp 28489 28528
= 4221 22852
imp 28530 89
all 28531
imp 28532 89
+ 22857 690
= 132 28534
imp 28535 89
all 28536
imp 28537 89
imp 28538 89
imp 28533 28539
imp 28540 89
= 604 1213
imp 28542 89
all 28543
imp 28544 89
+ 1218 602
= 17 28546
imp 28547 89
all 28548
imp 28549 89
imp 28550 89
imp 28545 28551
imp 28552 89
imp 28553 89
imp 28541 28554
imp 28555 89
imp 28556 89
imp 27744 28557
imp 28558 89
imp 28559 89
imp 393 28560
imp 28561 89
imp 28562 89
imp 377 28563
imp 28564 89
imp 28565 89
all 28566
imp 28567 89
imp 28568 89
all 28569
imp 28570 89
imp 28571 89
all 28572
imp 28573 89
imp 28574 89
all 28575
imp 28576 89
imp 10232 89
imp 23980 28578
imp 28579 89
imp 27764 28580
imp 28577 28581
all 28582
imp 23211 27884
all 28584
all 28585
all 28586
all 28587
all 28588
= 978 23219
imp 28590 89
all 28591
imp 28592 89
+ 23224 479
= 132 28594
imp 28595 89
all 28596
imp 28597 89
imp 28598 89
imp 28593 28599
imp 28600 89
= 2191 1179
imp 28602 89
all 28603
imp 28604 89
+ 1184 424
= 17 28606
imp 28607 89
all 28608
imp 28609 89
imp 28610 89
imp 28605 28611
imp 28612 89
imp 28613 89
imp 28601 28614
imp 28615 89
imp 28616 89
imp 28589 28617
imp 28618 89
imp 28619 89
imp 393 28620
imp 28621 89
imp 28622 89
imp 377 28623
imp 28624 89
imp 28625 89
all 28626
imp 28627 89
imp 28628 89
all 28629
imp 28630 89
imp 28631 89
all 28632
imp 28633 89
imp 28634 89
all 28635
imp 28636 89
imp 28589 23235
imp 28638 89
imp 28639 89
imp 393 28640
imp 28641 89
imp 28642 89
imp 377 28643
imp 28644 89
imp 28645 89
all 28646
imp 28647 89
imp 28648 89
all 28649
imp 28650 89
imp 28651 89
all 28652
imp 28653 89
imp 28654 89
all 28655
imp 28656 89
= 399 5
imp 28658 3814
imp 28659 89
imp 28657 28660
imp 28637 28661
all 28662
all 28663
* 478 804
* 28665 132
+ 28027 28666
+ 28667 28029
= 28668 28032
imp 28669 89
all 28670
imp 28671 89
imp 28672 89
all 28673
imp 28674 89
+ 27849 28040
+ 28676 28029
= 28677 28043
imp 28678 89
all 28679
imp 28680 89
imp 28681 89
all 28682
imp 28683 89
imp 28684 89
imp 28675 28685
imp 28686 89
imp 28687 89
imp 28026 28688
imp 28689 89
imp 464 28690
imp 449 28691
imp 433 28692
imp 415 28693
imp 8304 28694
all 28695
all 28696
all 28697
all 28698
all 28699
= 1157 8338
imp 28701 89
all 28702
imp 28703 89
+ 8343 399
= 132 28705
imp 28706 89
all 28707
imp 28708 89
imp 28709 89
imp 28704 28710
imp 28711 89
= 2191 2989
imp 28713 89
all 28714
imp 28715 89
+ 2994 424
= 17 28717
imp 28718 89
all 28719
imp 28720 89
imp 28721 89
imp 28716 28722
imp 28723 89
imp 28724 89
imp 28712 28725
imp 28726 89
imp 28727 89
imp 28700 28728
imp 28729 89
imp 28730 89
imp 393 28731
imp 28732 89
imp 28733 89
imp 377 28734
imp 28735 89
imp 28736 89
all 28737
imp 28738 89
imp 28739 89
all 28740
imp 28741 89
imp 28742 89
all 28743
imp 28744 89
imp 28745 89
all 28746
imp 28747 89
imp 28700 8354
imp 28749 89
imp 28750 89
imp 393 28751
imp 28752 89
imp 28753 89
imp 377 28754
imp 28755 89
imp 28756 89
all 28757
imp 28758 89
imp 28759 89
all 28760
imp 28761 89
imp 28762 89
all 28763
imp 28764 89
imp 28765 89
all 28766
imp 28767 89
imp 28768 3816
imp 28748 28769
all 28770
all 28771
all 28772
* 1059 245
* 478 1046
* 28775 132
+ 28774 28776
+ 28777 28198
= 28778 28201
imp 28779 89
all 28780
imp 28781 89
imp 28782 89
all 28783
imp 28784 89
* 1059 132
+ 28027 28786
+ 28787 28198
= 28788 28210
imp 28789 89
all 28790
imp 28791 89
imp 28792 89
all 28793
imp 28794 89
imp 28795 89
imp 28785 28796
imp 28797 89
imp 28798 89
imp 28197 28799
imp 28800 89
imp 464 28801
imp 449 28802
imp 433 28803
imp 415 28804
imp 3905 28805
all 28806
all 28807
all 28808
all 28809
all 28810
imp 28811 3986
imp 28812 89
imp 28813 89
imp 393 28814
imp 28815 89
imp 28816 89
imp 377 28817
imp 28818 89
imp 28819 89
all 28820
imp 28821 89
imp 28822 89
all 28823
imp 28824 89
imp 28825 89
all 28826
imp 28827 89
imp 28828 89
all 28829
imp 28830 89
imp 28811 4804
imp 28832 89
imp 28833 89
imp 393 28834
imp 28835 89
imp 28836 89
imp 377 28837
imp 28838 89
imp 28839 89
all 28840
imp 28841 89
imp 28842 89
all 28843
imp 28844 89
imp 28845 89
all 28846
imp 28847 89
imp 28848 89
all 28849
imp 28850 89
imp 28851 3816
imp 28831 28852
all 28853
all 28854
all 28855
all 28856
= 7 6719
imp 28858 89
all 28859
imp 28860 89
imp 28861 89
imp 7768 28862
imp 28863 89
* 6719 245
+ 28865 3915
* 7158 5
+ 28866 28867
* 7158 1
+ 117 28869
= 28868 28870
imp 28871 89
all 28872
imp 28873 89
imp 28874 89
all 28875
imp 28876 89
* 6719 132
+ 3928 28878
+ 28879 28867
+ 17 28869
= 28880 28881
imp 28882 89
all 28883
imp 28884 89
imp 28885 89
all 28886
imp 28887 89
imp 28888 89
imp 28877 28889
imp 28890 89
imp 28891 89
imp 28864 28892
imp 28893 89
imp 464 28894
imp 449 28895
imp 433 28896
imp 415 28897
imp 3905 28898
all 28899
all 28900
all 28901
all 28902
all 28903
imp 28904 3986
imp 28905 89
imp 28906 89
imp 393 28907
imp 28908 89
imp 28909 89
imp 377 28910
imp 28911 89
imp 28912 89
all 28913
imp 28914 89
imp 28915 89
all 28916
imp 28917 89
imp 28918 89
all 28919
imp 28920 89
imp 28921 89
all 28922
imp 28923 89
imp 28904 4804
imp 28925 89
imp 28926 89
imp 393 28927
imp 28928 89
imp 28929 89
imp 377 28930
imp 28931 89
imp 28932 89
all 28933
imp 28934 89
imp 28935 89
all 28936
imp 28937 89
imp 28938 89
all 28939
imp 28940 89
imp 28941 89
all 28942
imp 28943 89
imp 28944 3816
imp 28924 28945
all 28946
all 28947
all 28948
all 28949
all 28950
= 7 7158
imp 28952 89
all 28953
imp 28954 89
imp 28955 89
imp 8071 28956
imp 28957 89
* 7269 5
+ 3916 28959
* 7269 1
+ 117 28961
= 28960 28962
imp 28963 89
all 28964
imp 28965 89
imp 28966 89
all 28967
imp 28968 89
+ 3930 28959
+ 17 28961
= 28970 28971
imp 28972 89
all 28973
imp 28974 89
imp 28975 89
all 28976
imp 28977 89
imp 28978 89
imp 28969 28979
imp 28980 89
imp 28981 89
imp 28958 28982
imp 28983 89
imp 464 28984
imp 449 28985
imp 433 28986
imp 415 28987
imp 3905 28988
all 28989
all 28990
all 28991
all 28992
all 28993
imp 28994 3986
imp 28995 89
imp 28996 89
imp 393 28997
imp 28998 89
imp 28999 89
imp 377 29000
imp 29001 89
imp 29002 89
all 29003
imp 29004 89
imp 29005 89
all 29006
imp 29007 89
imp 29008 89
all 29009
imp 29010 89
imp 29011 89
all 29012
imp 29013 89
imp 28994 4804
imp 29015 89
imp 29016 89
imp 393 29017
imp 29018 89
imp 29019 89
imp 377 29020
imp 29021 89
imp 29022 89
all 29023
imp 29024 89
imp 29025 89
all 29026
imp 29027 89
imp 29028 89
all 29029
imp 29030 89
imp 29031 89
all 29032
imp 29033 89
imp 29034 3816
imp 29014 29035
all 29036
all 29037
all 29038
all 29039
all 29040
all 29041
spec 5079 406 6095
spec 29042 399 29043
spec 28951 424 29044
spec 28857 417 29045
spec 28773 245 29046
spec 28664 132 29047
spec 28583 5 29048
spec 28529 1 29049
mp 28441 29050 6095
mp 27407 29051 6095
mp 28392 6095 6095
intro 29053
intro 29054
mp 28393 29052 29055
intro 29056
dne 29057
refl 245
law 29059
subst 28391 245 5 29058 29060
* 602 132
+ 29062 27630
+ 29063 27632
= 29064 27635
imp 29065 89
all 29066
imp 29067 89
imp 29068 89
all 29069
imp 29070 89
* 845 132
+ 29072 27643
+ 29073 27632
= 29074 28380
imp 29075 89
all 29076
imp 29077 89
imp 29078 89
all 29079
imp 29080 89
imp 29081 89
imp 29071 29082
imp 29083 89
mp 22307 6095 6095
intro 29085
intro 29086
mp 28393 29052 29087
intro 29088
dne 29089
subst 23602 132 1 29090 23604
subst 29084 1 132 29091 6095
subst 28390 5 245 29061 29092
mp 28362 28366 29093
intro 29094
intro 29095
mp 27447 6095 6095
intro 29097
intro 29098
mp 27449 6095 29099
intro 29100
dne 29101
mp 27447 29096 29102
intro 29103
intro 28366
intro 29105
mp 27449 6095 29106
intro 29107
dne 29108
mp 27418 29104 29109
intro 29110
mp 27450 6095 6095
intro 29112
intro 29113
mp 27452 6095 29114
intro 29115
dne 29116
mp 27450 29111 29117
intro 29118
mp 27407 6095 6095
intro 29120
intro 29121
mp 27452 6095 29122
intro 29123
dne 29124
mp 27407 29119 29125
intro 29126
mp 27453 29127 6095
mp 28365 6095 29128
intro 29129
gen 29130
mp 27455 6095 29131
intro 29132
dne 29133
mp 28338 6095 29134
intro 29135
gen 29136
mp 27458 28309 29137
intro 29138
dne 29139
intro 29140
intro 29141
gen 29142
gen 29143
gen 29144
gen 29145
gen 29146
gen 29147
gen 29148
gen 29149
mp 5411 27337 29150
intro 29151
+ 3797 5283
= 29153 5384
imp 29154 89
all 29155
imp 29156 89
imp 29157 89
all 29158
imp 29159 89
+ 3797 5285
= 5383 29161
imp 29162 89
all 29163
imp 29164 89
imp 29165 89
all 29166
imp 29167 89
* 424 5
+ 20363 29169
* 424 1
+ 27035 29171
= 29170 29172
imp 29173 89
all 29174
imp 29175 89
imp 29176 89
all 29177
imp 29178 89
+ 27035 29169
+ 17 29171
= 29180 29181
imp 29182 89
all 29183
imp 29184 89
imp 29185 89
all 29186
imp 29187 89
= 29170 29181
imp 29189 89
all 29190
imp 29191 89
imp 29192 89
all 29193
imp 29194 89
imp 29188 29195
imp 29179 29196
+ 3857 3861
= 29198 3864
imp 29199 89
all 29200
imp 29201 89
imp 29202 89
all 29203
imp 29204 89
+ 117 3861
= 29206 3876
imp 29207 89
all 29208
imp 29209 89
imp 29210 89
all 29211
imp 29212 89
= 29198 3876
imp 29214 89
all 29215
imp 29216 89
imp 29217 89
all 29218
imp 29219 89
imp 29213 29220
imp 29205 29221
all 29222
+ 132 4018
= 29224 4021
imp 29225 89
all 29226
imp 29227 89
imp 29228 89
all 29229
imp 29230 89
+ 117 4018
= 29232 4032
imp 29233 89
all 29234
imp 29235 89
imp 29236 89
all 29237
imp 29238 89
= 29224 4032
imp 29240 89
all 29241
imp 29242 89
imp 29243 89
all 29244
imp 29245 89
imp 29239 29246
imp 29231 29247
all 29248
all 29249
spec 4723 132 6095
spec 29250 153 29251
spec 29223 69 29252
spec 29197 70 29253
+ 417 29169
+ 245 29171
= 29255 29256
imp 29257 89
all 29258
imp 29259 89
imp 29260 89
all 29261
imp 29262 89
+ 21577 29169
+ 21555 29171
= 29264 29265
imp 29266 89
all 29267
imp 29268 89
imp 29269 89
all 29270
imp 29271 89
imp 29263 29272
+ 424 3861
= 29274 3864
imp 29275 89
all 29276
imp 29277 89
imp 29278 89
all 29279
imp 29280 89
* 424 17
+ 29282 3861
+ 1719 3863
= 29283 29284
imp 29285 89
all 29286
imp 29287 89
imp 29288 89
all 29289
imp 29290 89
imp 29281 29291
all 29292
+ 151 4018
+ 1719 4020
= 29294 29295
imp 29296 89
all 29297
imp 29298 89
imp 29299 89
all 29300
imp 29301 89
imp 29231 29302
all 29303
all 29304
spec 5364 132 6095
spec 29305 117 29306
spec 29293 17 29307
spec 29273 5 29308
mp 5293 29309 6095
mp 29168 29254 29310
+ 132 29169
+ 117 29171
= 29312 29313
imp 29314 89
all 29315
imp 29316 89
imp 29317 89
all 29318
imp 29319 89
+ 5366 29169
+ 5368 29171
= 29321 29322
imp 29323 89
all 29324
imp 29325 89
imp 29326 89
all 29327
imp 29328 89
imp 29320 29329
+ 245 3861
= 29331 3864
imp 29332 89
all 29333
imp 29334 89
imp 29335 89
all 29336
imp 29337 89
* 17 245
+ 29339 3861
+ 5368 3863
= 29340 29341
imp 29342 89
all 29343
imp 29344 89
imp 29345 89
all 29346
imp 29347 89
imp 29338 29348
all 29349
+ 5366 4018
+ 5368 4020
= 29351 29352
imp 29353 89
all 29354
imp 29355 89
imp 29356 89
all 29357
imp 29358 89
imp 29231 29359
all 29360
all 29361
spec 5380 132 6095
spec 29362 5 29363
spec 29350 1 29364
spec 29330 17 29365
mp 5302 29366 6095
mp 29160 29311 29367
intro 29368
intro 29369
gen 29370
gen 29371
gen 29372
gen 29373
gen 29374
mp 5398 29152 29375
intro 29376
* 117 245
+ 29378 5283
+ 23757 5285
= 29379 29380
imp 29381 89
all 29382
imp 29383 89
imp 29384 89
all 29385
imp 29386 89
* 132 417
+ 29388 29169
* 132 245
+ 29390 29171
= 29389 29391
imp 29392 89
all 29393
imp 29394 89
imp 29395 89
all 29396
imp 29397 89
* 417 1719
+ 29378 29399
= 29400 29380
imp 29401 89
all 29402
imp 29403 89
spec 29396 69 6095
* 245 69
+ 5366 29406
* 245 70
+ 5368 29408
= 29407 29409
spec 29402 70 6095
= 29400 1
* 17 4693
+ 245 21577
* 117 29414
= 29415 1
* 17 4695
+ 132 5283
* 117 29418
= 29419 1
* 1 29339
+ 29421 5368
* 417 153
+ 23757 29423
= 1 29424
= 29424 1
+ 5368 29421
+ 23757 1
+ 1 23757
= 29428 29429
spec 15 5368 6095
spec 29430 29421 29431
= 29424 29428
= 29423 1
* 245 26045
* 417 26850
= 29436 1
* 1 21555
* 5 21575
= 29439 59
* 1 417
= 5285 29441
spec 66 245 6095
spec 29442 17 29443
refl 29438
law 29445
subst 29440 21555 29339 29444 29446
* 1 245
* 29448 17
* 5 417
* 29450 1
* 5 5285
= 29451 29452
spec 86 1 6095
spec 85 245 29454
spec 29453 17 29455
* 4694 17
* 5283 117
= 29458 13126
spec 29442 1 29443
refl 29457
law 29461
subst 29459 4694 29448 29460 29462
= 1 29458
* 5283 1
* 417 59
= 29465 29466
* 29169 1
* 424 59
= 29468 29469
all 29470
spec 86 245 6095
spec 29471 1 29472
spec 29467 17 29473
subst 29464 29457 29435 29474 29462
subst 29437 29457 29449 29463 29475
subst 29437 29449 29438 29456 29476
subst 29437 29438 29421 29447 29477
= 29423 5285
refl 29408
law 29480
subst 29479 70 26045 26936 29481
subst 29434 29435 29421 29478 29482
refl 29409
law 29484
subst 29433 29408 29421 29483 29485
subst 29426 29427 29422 29432 29486
subst 29425 29409 29422 29487 29485
+ 29448 117
* 17 29489
+ 29450 132
* 117 29491
= 29492 1
* 17 29448
+ 29494 5368
* 117 29450
+ 29496 23757
= 29497 29429
= 29496 1
* 26045 245
* 26850 1
* 5 1640
= 29501 29502
spec 85 17 29454
spec 29503 245 29504
* 70 245
* 153 417
= 29507 29441
refl 29506
law 29509
subst 29508 70 26045 26936 29510
= 1 29507
* 153 1
* 117 59
= 29513 29514
* 3737 1
* 132 59
= 29516 29517
all 29518
spec 86 17 6095
spec 29519 1 29520
spec 29515 245 29521
subst 29512 29506 29494 29522 29510
subst 29499 29506 29500 29511 29523
subst 29499 29500 29421 29505 29524
refl 29495
law 29526
subst 29498 29494 29421 29525 29527
+ 29450 1
* 117 29529
+ 29496 1640
= 29530 29531
spec 26985 29448 26986
spec 29532 117 29533
subst 29493 29495 29422 29528 29534
= 29419 1640
= 29418 1
+ 117 29448
spec 13045 29448 13046
= 29418 133
refl 4695
law 29541
subst 29540 4694 29448 29460 29542
subst 29537 29538 29489 29539 29543
refl 29417
law 29545
subst 29536 4695 29489 29544 29546
subst 29420 29490 29422 29535 29547
subst 29420 29422 29409 29488 29548
= 29415 1640
refl 29413
law 29551
subst 29550 4693 4695 6095 29552
subst 29416 29417 29409 29549 29553
* 5 29339
+ 29555 5366
= 1 29415
* 5 245
+ 29558 132
* 17 29559
+ 20345 245
* 117 29561
= 29562 1
* 17 29558
+ 29564 5366
* 117 20345
+ 29566 29378
+ 1 29378
= 29567 29568
= 29566 1
* 20296 245
* 5368 1
* 17 1640
= 29572 29573
all 29515
spec 86 5 6095
spec 29575 17 29576
spec 29574 245 29577
* 69 245
* 1719 417
= 29580 29441
refl 29579
law 29582
subst 29581 69 20296 20313 29583
= 1 29580
* 1719 1
* 117 70
= 29586 29587
spec 29519 5 29520
spec 29588 245 29589
subst 29585 29579 29564 29590 29583
subst 29570 29579 29571 29584 29591
subst 29570 29571 29555 29578 29592
refl 29565
law 29594
subst 29569 29564 29555 29593 29595
+ 20345 1
* 117 29597
+ 29566 1640
= 29598 29599
spec 26985 29558 26986
spec 29600 132 29601
subst 29563 29565 29556 29596 29602
= 29414 1
+ 132 29558
+ 1 245
= 5104 29606
spec 15 132 6095
spec 29607 29558 29608
= 29414 5104
spec 29442 5 29443
refl 4693
law 29612
subst 29610 4692 29558 29611 29613
subst 29604 29605 29559 29609 29614
subst 29550 4693 29559 29615 29552
subst 29416 29560 29556 29603 29616
subst 29557 29413 29556 29617 29552
+ 5366 29555
+ 29378 1
= 29620 29568
spec 15 5366 6095
spec 29621 29555 29622
= 29400 29620
= 29399 1
* 245 20296
* 417 5368
= 29627 1
* 5 21555
* 17 21575
= 29630 70
refl 29629
law 29632
subst 29631 21555 29339 29444 29633
* 29558 17
* 20345 1
* 17 5285
= 29636 29637
spec 29575 245 29576
spec 29638 17 29639
* 4692 17
* 21577 117
= 29642 13126
refl 29641
law 29644
subst 29643 4692 29558 29611 29645
= 1 29642
* 21577 1
* 417 70
= 29648 29649
spec 29471 5 29472
spec 29650 17 29651
subst 29647 29641 29626 29652 29645
subst 29628 29641 29635 29646 29653
subst 29628 29635 29629 29640 29654
subst 29628 29629 29555 29634 29655
= 29399 5285
refl 29406
law 29658
subst 29657 69 20296 20313 29659
subst 29625 29626 29555 29656 29660
refl 29407
law 29662
subst 29624 29406 29555 29661 29663
subst 29412 29619 29556 29623 29664
subst 29412 29556 29413 29618 29665
subst 29412 29413 29409 29554 29666
mp 29410 29411 29667
intro 29668
mp 29404 29405 29669
intro 29670
mp 29398 6095 29671
intro 29672
gen 29673
mp 4698 6095 29674
intro 29675
dne 29676
mp 29387 6095 29677
intro 29678
gen 29679
mp 4701 6095 29680
intro 29681
dne 29682
intro 29683
gen 29684
gen 29685
gen 29686
gen 29687
mp 5381 29377 29688
intro 29689
+ 5382 29399
= 29691 29161
imp 29692 89
all 29693
imp 29694 89
spec 29177 69 6095
+ 151 29406
+ 1719 29408
= 29697 29698
spec 29693 70 6095
= 29691 1
* 4693 17
* 29414 117
= 29703 1
* 4695 17
* 29418 117
= 29706 1
+ 3797 29423
= 1 29708
= 29708 1
+ 1 29423
= 29708 29711
= 3739 24029
spec 66 117 6095
spec 29713 17 29714
refl 29698
law 29716
subst 29712 1719 5368 29715 29717
subst 29710 29409 29427 29486 29718
subst 29710 29427 29422 29432 29719
subst 29709 29698 29422 29720 29717
* 29489 17
* 29491 117
= 29723 1
+ 29449 1719
* 29450 117
+ 29726 3797
= 29727 1
+ 29421 1719
* 117 417
* 5 29730
+ 29731 3797
+ 29731 1
= 29732 29733
refl 29729
law 29735
subst 29734 1719 5368 29715 29736
+ 1 3797
= 29727 29738
= 29726 1
subst 29740 29438 29421 29447 29456
refl 29725
law 29742
subst 29739 29449 29421 29741 29743
subst 29728 29729 29422 29737 29744
* 29491 1
+ 29451 3739
= 29746 29747
+ 27022 5
* 29749 1
* 27022 1
+ 29751 59
= 29750 29752
all 29753
spec 80 29448 6095
spec 29754 117 29755
spec 29748 17 29756
subst 29724 29725 29422 29745 29757
= 29706 13126
refl 29705
law 29760
subst 29759 4695 29489 29544 29761
subst 29707 29722 29422 29758 29762
subst 29707 29422 29698 29721 29763
= 29703 13126
refl 29702
law 29766
subst 29765 4693 4695 6095 29767
subst 29704 29705 29698 29764 29768
= 1 29703
* 29559 17
* 29561 117
= 29772 1
+ 29635 151
* 20345 117
+ 29775 5382
= 29776 1
+ 29555 151
* 17 29730
+ 29779 5382
+ 29779 1
= 29780 29781
= 4694 29448
spec 66 132 6095
spec 29783 17 29784
refl 29778
law 29786
subst 29782 151 5366 29785 29787
+ 1 5382
= 29776 29789
= 29775 1
subst 29791 29629 29555 29634 29640
refl 29774
law 29793
subst 29790 29635 29555 29792 29794
subst 29777 29778 29556 29788 29795
* 29561 1
+ 29636 4694
= 29797 29798
+ 20359 5
* 29800 1
* 20359 1
+ 29802 59
= 29801 29803
all 29804
spec 80 29558 6095
spec 29805 132 29806
spec 29799 17 29807
subst 29773 29774 29556 29796 29808
subst 29765 4693 29559 29615 29767
subst 29704 29771 29556 29809 29810
subst 29770 29702 29556 29811 29767
+ 1 29399
= 29691 29813
refl 29697
law 29815
subst 29814 151 5366 29785 29816
subst 29701 29407 29619 29664 29817
subst 29701 29619 29556 29623 29818
subst 29701 29556 29702 29812 29819
subst 29701 29702 29698 29769 29820
mp 29699 29700 29821
intro 29822
mp 29695 29696 29823
intro 29824
mp 29179 6095 29825
intro 29826
gen 29827
mp 4698 6095 29828
intro 29829
dne 29830
mp 29168 6095 29831
intro 29832
gen 29833
mp 4701 6095 29834
intro 29835
dne 29836
intro 29837
gen 29838
gen 29839
gen 29840
gen 29841
mp 5365 29690 29842
intro 29843
+ 5643 1
= 29845 246
imp 29846 89
all 29847
imp 29848 89
imp 29849 21067
= 394 523
imp 29851 89
all 29852
imp 29853 89
+ 1156 117
= 29855 2266
imp 6333 654
all 29857
all 29858
= 394 18518
imp 29860 89
all 29861
imp 29862 89
+ 18523 245
= 17 29864
imp 29865 89
all 29866
imp 29867 89
imp 29868 89
imp 29863 29869
imp 29870 89
imp 29871 89
imp 29859 29872
imp 29873 89
imp 29874 89
imp 629 29875
imp 29876 89
imp 29877 89
all 29878
imp 29879 89
imp 29880 89
all 29881
imp 29882 89
imp 17114 89
imp 3373 29884
imp 29885 89
imp 29886 89
imp 629 29887
imp 29888 89
imp 29889 89
all 29890
imp 29891 89
imp 29892 89
all 29893
imp 29894 89
imp 29895 21074
imp 29896 89
imp 29897 89
imp 29883 29898
imp 29899 89
imp 29900 89
imp 29856 29901
imp 29902 89
imp 29903 89
all 29904
imp 29905 89
imp 29906 89
all 29907
imp 29908 89
imp 29909 89
all 29910
imp 29911 89
imp 29912 89
all 29913
imp 29914 89
imp 29854 29915
imp 29916 89
imp 29850 29917
imp 29918 89
imp 29849 196
imp 29895 2350
imp 29921 89
imp 29922 89
imp 29883 29923
imp 29924 89
imp 29925 89
imp 29856 29926
imp 29927 89
imp 29928 89
all 29929
imp 29930 89
imp 29931 89
all 29932
imp 29933 89
imp 29934 89
all 29935
imp 29936 89
imp 29937 89
all 29938
imp 29939 89
imp 29854 29940
imp 29941 89
imp 29920 29942
imp 29943 89
imp 29944 23762
imp 29919 29945
+ 4735 1
= 29947 523
imp 29948 89
all 29949
imp 29950 89
imp 29951 2384
= 524 2190
imp 29953 89
all 29954
imp 29955 89
+ 2266 117
= 29957 846
imp 5458 16164
imp 29959 89
imp 29960 89
imp 629 29961
imp 29962 89
imp 29963 89
all 29964
imp 29965 89
imp 29966 89
all 29967
imp 29968 89
= 244 18518
imp 29970 89
all 29971
imp 29972 89
+ 18523 132
= 17 29974
imp 29975 89
all 29976
imp 29977 89
imp 29978 89
imp 29973 29979
imp 29980 89
imp 29981 89
imp 29859 29982
imp 29983 89
imp 29984 89
imp 629 29985
imp 29986 89
imp 29987 89
all 29988
imp 29989 89
imp 29990 89
all 29991
imp 29992 89
imp 29993 2439
imp 29994 89
imp 29995 89
imp 29969 29996
imp 29997 89
imp 29998 89
imp 29958 29999
imp 30000 89
imp 30001 89
all 30002
imp 30003 89
imp 30004 89
all 30005
imp 30006 89
imp 30007 89
all 30008
imp 30009 89
imp 30010 89
all 30011
imp 30012 89
imp 29956 30013
imp 30014 89
imp 29952 30015
imp 30016 89
imp 29951 196
imp 29993 2350
imp 30019 89
imp 30020 89
imp 29969 30021
imp 30022 89
imp 30023 89
imp 29958 30024
imp 30025 89
imp 30026 89
all 30027
imp 30028 89
imp 30029 89
all 30030
imp 30031 89
imp 30032 89
all 30033
imp 30034 89
imp 30035 89
all 30036
imp 30037 89
imp 29956 30038
imp 30039 89
imp 30018 30040
imp 30041 89
imp 30042 109
imp 30017 30043
all 30044
= 5413 117
imp 30046 89
all 30047
imp 30048 89
imp 30049 2384
= 118 1156
imp 30051 89
all 30052
imp 30053 89
= 2390 603
imp 5455 2442
imp 30056 89
imp 30057 89
imp 30055 30058
imp 30059 89
imp 30060 89
all 30061
imp 30062 89
imp 30063 89
all 30064
imp 30065 89
imp 30066 89
all 30067
imp 30068 89
imp 30069 89
all 30070
imp 30071 89
imp 30054 30072
imp 30073 89
imp 30050 30074
imp 30075 89
imp 30049 196
imp 5455 2467
imp 30078 89
imp 30079 89
imp 30055 30080
imp 30081 89
imp 30082 89
all 30083
imp 30084 89
imp 30085 89
all 30086
imp 30087 89
imp 30088 89
all 30089
imp 30090 89
imp 30091 89
all 30092
imp 30093 89
imp 30054 30094
imp 30095 89
imp 30077 30096
imp 30097 89
imp 30098 109
imp 30076 30099
all 30100
all 30101
spec 2493 243 6095
spec 30102 266 30103
spec 30045 17 30104
spec 29946 8 30105
mp 5343 30106 6095
= 524 246
imp 30108 89
all 30109
imp 30110 89
imp 30111 196
= 394 417
imp 30113 89
all 30114
imp 30115 89
= 29855 406
imp 5134 29923
imp 30118 89
imp 30119 89
imp 30117 30120
imp 30121 89
imp 30122 89
all 30123
imp 30124 89
imp 30125 89
all 30126
imp 30127 89
imp 30128 89
all 30129
imp 30130 89
imp 30131 89
all 30132
imp 30133 89
imp 30116 30134
imp 30135 89
imp 30112 30136
imp 30137 89
= 25 0
imp 29849 30139
+ 417 132
* 59 30141
= 30142 17
imp 30143 89
imp 752 30144
imp 30145 89
imp 30146 89
imp 29895 30147
imp 30148 89
imp 30149 89
imp 29883 30150
imp 30151 89
imp 30152 89
imp 29856 30153
imp 30154 89
imp 30155 89
all 30156
imp 30157 89
imp 30158 89
all 30159
imp 30160 89
imp 30161 89
all 30162
imp 30163 89
imp 30164 89
all 30165
imp 30166 89
imp 29854 30167
imp 30168 89
imp 30140 30169
imp 30170 89
imp 30138 30171
imp 5182 30172
imp 2195 2384
imp 718 2439
imp 30175 89
imp 30176 89
imp 2226 30177
imp 30178 89
imp 30179 89
imp 2202 30180
imp 30181 89
imp 30182 89
all 30183
imp 30184 89
imp 30185 89
all 30186
imp 30187 89
imp 30188 89
all 30189
imp 30190 89
imp 30191 89
all 30192
imp 30193 89
imp 2201 30194
imp 30195 89
imp 30174 30196
imp 30197 89
= 2191 523
imp 30199 89
all 30200
imp 30201 89
imp 30202 196
= 524 424
imp 30204 89
all 30205
imp 30206 89
= 29957 845
imp 2226 30021
imp 30209 89
imp 30210 89
imp 30208 30211
imp 30212 89
imp 30213 89
all 30214
imp 30215 89
imp 30216 89
all 30217
imp 30218 89
imp 30219 89
all 30220
imp 30221 89
imp 30222 89
all 30223
imp 30224 89
imp 30207 30225
imp 30226 89
imp 30203 30227
imp 30228 89
imp 29951 221
imp 29993 3408
imp 30231 89
imp 30232 89
imp 29969 30233
imp 30234 89
imp 30235 89
imp 29958 30236
imp 30237 89
imp 30238 89
all 30239
imp 30240 89
imp 30241 89
all 30242
imp 30243 89
imp 30244 89
all 30245
imp 30246 89
imp 30247 89
all 30248
imp 30249 89
imp 29956 30250
imp 30251 89
imp 30230 30252
imp 30253 89
imp 30229 30254
imp 30198 30255
all 30256
= 1157 117
imp 30258 89
all 30259
imp 30260 89
imp 30261 2384
= 118 399
imp 30263 89
all 30264
imp 30265 89
= 2390 602
imp 1204 2442
imp 30268 89
imp 30269 89
imp 30267 30270
imp 30271 89
imp 30272 89
all 30273
imp 30274 89
imp 30275 89
all 30276
imp 30277 89
imp 30278 89
all 30279
imp 30280 89
imp 30281 89
all 30282
imp 30283 89
imp 30266 30284
imp 30285 89
imp 30262 30286
imp 30287 89
= 1157 266
imp 30289 89
all 30290
imp 30291 89
imp 30292 196
= 3477 602
imp 1204 3516
imp 30295 89
imp 30296 89
imp 30294 30297
imp 30298 89
imp 30299 89
all 30300
imp 30301 89
imp 30302 89
all 30303
imp 30304 89
imp 30305 89
all 30306
imp 30307 89
imp 30308 89
all 30309
imp 30310 89
imp 4832 30311
imp 30312 89
imp 30293 30313
imp 30314 89
= 5413 266
imp 30316 89
all 30317
imp 30318 89
imp 30319 221
= 416 1156
imp 30321 89
all 30322
imp 30323 89
= 3477 603
imp 5455 3575
imp 30326 89
imp 30327 89
imp 30325 30328
imp 30329 89
imp 30330 89
all 30331
imp 30332 89
imp 30333 89
all 30334
imp 30335 89
imp 30336 89
all 30337
imp 30338 89
imp 30339 89
all 30340
imp 30341 89
imp 30324 30342
imp 30343 89
imp 30320 30344
imp 30345 89
imp 30315 30346
imp 30288 30347
all 30348
all 30349
spec 3601 132 6095
spec 30350 117 30351
spec 30257 5 30352
spec 30173 1 30353
mp 3289 30354 6095
mp 3359 30355 6095
mp 3432 30107 30356
intro 30357
intro 30358
intro 30359
gen 30360
gen 30361
gen 30362
gen 30363
gen 30364
mp 5351 29844 30365
intro 30366
+ 3146 5283
= 30368 5304
imp 30369 89
all 30370
imp 30371 89
imp 30372 89
all 30373
imp 30374 89
+ 3146 5285
= 5303 30376
imp 30377 89
all 30378
imp 30379 89
imp 30380 89
all 30381
imp 30382 89
+ 30141 29169
+ 3402 29171
= 30384 30385
imp 30386 89
all 30387
imp 30388 89
imp 30389 89
all 30390
imp 30391 89
+ 3402 29169
= 30393 29181
imp 30394 89
all 30395
imp 30396 89
imp 30397 89
all 30398
imp 30399 89
= 30384 29181
imp 30401 89
all 30402
imp 30403 89
imp 30404 89
all 30405
imp 30406 89
imp 30400 30407
imp 30392 30408
+ 424 245
+ 30410 3861
= 30411 3864
imp 30412 89
all 30413
imp 30414 89
imp 30415 89
all 30416
imp 30417 89
= 30411 3876
imp 30419 89
all 30420
imp 30421 89
imp 30422 89
all 30423
imp 30424 89
imp 29213 30425
imp 30418 30426
all 30427
spec 29250 140 29251
spec 30428 18 30429
spec 30409 25 30430
+ 12143 29169
+ 15347 29171
= 30432 30433
imp 30434 89
all 30435
imp 30436 89
imp 30437 89
all 30438
imp 30439 89
imp 29263 30440
+ 12165 3861
+ 4948 3863
= 30442 30443
imp 30444 89
all 30445
imp 30446 89
imp 30447 89
all 30448
imp 30449 89
imp 29281 30450
all 30451
+ 138 4018
+ 4948 4020
= 30453 30454
imp 30455 89
all 30456
imp 30457 89
imp 30458 89
all 30459
imp 30460 89
imp 29231 30461
all 30462
all 30463
spec 5281 132 6095
spec 30464 117 30465
spec 30452 17 30466
spec 30441 5 30467
mp 5293 30468 6095
mp 30383 30431 30469
+ 4924 29169
+ 4926 29171
= 30471 30472
imp 30473 89
all 30474
imp 30475 89
imp 30476 89
all 30477
imp 30478 89
imp 29320 30479
+ 20351 3861
+ 4926 3863
= 30481 30482
imp 30483 89
all 30484
imp 30485 89
imp 30486 89
all 30487
imp 30488 89
imp 29338 30489
all 30490
+ 4924 4018
+ 4926 4020
= 30492 30493
imp 30494 89
all 30495
imp 30496 89
imp 30497 89
all 30498
imp 30499 89
imp 29231 30500
all 30501
all 30502
spec 4943 132 6095
spec 30503 5 30504
spec 30491 1 30505
spec 30480 17 30506
mp 5302 30507 6095
mp 30375 30470 30508
intro 30509
intro 30510
gen 30511
gen 30512
gen 30513
gen 30514
gen 30515
mp 5318 30367 30516
intro 30517
+ 2257 21577
= 30519 30376
imp 30520 89
all 30521
imp 30522 89
spec 30390 5 6095
spec 30521 1 6095
= 30519 1
+ 4693 17
+ 29414 117
= 30528 1
+ 4695 17
+ 29418 117
= 30531 1
+ 29448 4926
= 1 30368
= 30368 1
+ 4926 29448
+ 18191 29450
= 30537 1
+ 17 29489
+ 117 29529
+ 29450 118
= 30540 30541
spec 18211 29448 18212
spec 30542 117 30543
+ 17 29538
+ 132 29450
+ 117 30546
= 30547 118
refl 30545
law 30549
subst 30548 29538 29489 29539 30550
spec 18244 29448 18250
subst 30538 30545 30539 30551 30552
subst 30538 30539 30533 30544 30553
+ 18191 5283
= 30555 18243
refl 4927
law 30557
subst 30556 4694 29448 29460 30558
+ 1 5283
= 30368 30560
refl 5270
law 30562
subst 30561 4948 4926 13047 30563
subst 30535 4927 30536 30559 30564
subst 30535 30536 30533 30554 30565
subst 30534 5270 30533 30566 30563
+ 29489 17
+ 29491 117
= 30569 1
+ 29448 4948
+ 29450 3146
= 30572 29529
refl 30571
law 30574
subst 30573 4948 4926 13047 30575
+ 29491 1
+ 29450 133
= 30577 30578
+ 29749 1
+ 27022 8
= 30580 30581
all 30582
spec 23 29448 6095
spec 30583 117 30584
spec 30579 17 30585
subst 30570 30571 30533 30576 30586
= 30531 18340
refl 30530
law 30589
subst 30588 4695 29489 29544 30590
subst 30532 30568 30533 30587 30591
subst 30532 30533 5270 30567 30592
= 30528 18340
refl 30527
law 30595
subst 30594 4693 4695 6095 30596
subst 30529 30530 5270 30593 30597
+ 29558 4924
= 1 30528
+ 29559 17
+ 29561 117
= 30602 1
+ 29558 138
+ 20345 2257
= 30605 29597
spec 29607 17 29608
refl 30604
law 30608
subst 30606 138 4924 30607 30609
+ 29561 1
+ 20345 5104
= 30611 30612
+ 29800 1
+ 20359 8
= 30614 30615
all 30616
spec 23 29558 6095
spec 30617 132 30618
spec 30613 17 30619
subst 30603 30604 30599 30610 30620
subst 30594 4693 29559 29615 30596
subst 30529 30601 30599 30621 30622
subst 30600 30527 30599 30623 30596
+ 4924 29558
+ 117 245
+ 30626 20345
= 30627 1
+ 17 29559
+ 117 29597
+ 20345 118
= 30630 30631
spec 18211 29558 18212
spec 30632 132 30633
+ 17 29605
+ 245 20345
+ 117 30636
= 30637 118
refl 30635
law 30639
subst 30638 29605 29559 29609 30640
+ 30626 1
+ 117 5104
= 30642 30643
spec 18248 132 18249
spec 30644 29558 30645
subst 30628 30635 30629 30641 30646
subst 30628 30629 30599 30634 30647
+ 30626 21577
= 30649 30642
refl 4925
law 30651
subst 30650 4692 29558 29611 30652
+ 1 21577
= 30519 30654
refl 5269
law 30656
subst 30655 138 4924 30607 30657
subst 30526 4925 30625 30653 30658
subst 30526 30625 30599 30648 30659
subst 30526 30599 30527 30624 30660
subst 30526 30527 5270 30598 30661
mp 5271 30525 30662
intro 30663
mp 30523 30524 30664
intro 30665
mp 30392 6095 30666
intro 30667
gen 30668
mp 4698 6095 30669
intro 30670
dne 30671
mp 30383 6095 30672
intro 30673
gen 30674
mp 4701 6095 30675
intro 30676
dne 30677
intro 30678
gen 30679
gen 30680
gen 30681
gen 30682
mp 5282 30518 30683
intro 30684
= 1719 1
= 1719 26045
refl 69
law 30688
subst 30687 17 0 22375 30689
subst 30686 21631 0 27151 30690
subst 22307 69 0 30691 6095
intro 30692
mp 901 6095 6095
intro 30694
intro 30695
mp 5249 6095 30696
intro 30697
dne 30698
mp 901 30693 30699
intro 30700
mp 5249 6095 22392
intro 30702
dne 30703
mp 5248 30701 30704
intro 30705
mp 5250 6095 6095
intro 30707
intro 30708
mp 5252 6095 30709
intro 30710
dne 30711
mp 5250 30706 30712
intro 30713
mp 5252 6095 22408
intro 30715
dne 30716
mp 5182 30714 30717
intro 30718
mp 5253 30719 6095
mp 21067 6095 30720
intro 30721
gen 30722
mp 5255 6095 30723
intro 30724
dne 30725
mp 609 6095 30726
intro 30727
gen 30728
mp 5258 6095 30729
intro 30730
dne 30731
mp 2384 6095 30732
intro 30733
gen 30734
mp 5261 6095 30735
intro 30736
dne 30737
intro 30738
intro 30739
gen 30740
gen 30741
gen 30742
gen 30743
mp 5268 30685 30744
intro 30745
imp 22452 4518
imp 30747 89
imp 30748 89
imp 393 30749
imp 30750 89
imp 30751 89
all 30752
imp 30753 89
imp 30754 89
all 30755
imp 30756 89
imp 22475 4518
imp 30758 89
imp 30759 89
imp 393 30760
imp 30761 89
imp 30762 89
all 30763
imp 30764 89
imp 30765 89
all 30766
imp 30767 89
imp 30768 109
imp 30757 30769
all 30770
all 30771
imp 5095 30772
all 30773
imp 1416 946
all 30775
imp 30776 89
imp 2556 30777
imp 30778 89
imp 30779 89
imp 393 30780
imp 30781 89
imp 30782 89
all 30783
imp 30784 89
imp 30785 89
all 30786
imp 30787 89
imp 1412 30777
imp 30789 89
imp 30790 89
imp 393 30791
imp 30792 89
imp 30793 89
all 30794
imp 30795 89
imp 30796 89
all 30797
imp 30798 89
imp 30799 109
imp 30788 30800
all 30801
all 30802
ind 5095
imp 15839 196
imp 1483 1119
imp 30806 89
imp 30807 89
all 30808
imp 30809 89
imp 30810 89
all 30811
imp 30812 89
imp 30813 89
all 30814
imp 30815 89
imp 30816 935
imp 30817 89
imp 30818 89
imp 341 30819
imp 30820 89
imp 30821 89
all 30822
imp 30823 89
imp 30824 89
all 30825
imp 30826 89
imp 1416 30827
all 30828
imp 30829 89
imp 1412 30830
imp 30831 89
imp 30832 89
imp 393 30833
imp 30834 89
imp 30835 89
all 30836
imp 30837 89
imp 30838 89
all 30839
imp 30840 89
imp 30841 196
all 30842
spec 1594 117 6095
spec 30843 17 30844
spec 30805 1 30845
mp 30799 30846 6095
subst 6844 1 0 30847 6852
spec 30805 5 30845
mp 30788 30849 6095
subst 3813 0 1 30848 30850
intro 30851
intro 30852
gen 30853
gen 30854
mp 30803 30804 30855
imp 4010 7065
all 30857
imp 30858 89
imp 3183 30859
imp 30860 89
imp 30861 89
imp 393 30862
imp 30863 89
imp 30864 89
all 30865
imp 30866 89
imp 30867 89
all 30868
imp 30869 89
imp 22730 902
imp 30871 89
imp 30872 89
imp 22682 30873
imp 30874 89
imp 30875 89
all 30876
imp 30877 89
imp 30878 89
all 30879
imp 30880 89
imp 30881 89
all 30882
imp 30883 89
imp 30884 22746
imp 30885 89
imp 30886 89
imp 30870 30887
imp 30888 89
imp 30889 89
all 30890
imp 30891 89
imp 30892 89
all 30893
imp 5005 7240
all 30895
imp 30896 89
imp 2315 30897
imp 30898 89
imp 30899 89
imp 393 30900
imp 30901 89
imp 30902 89
all 30903
imp 30904 89
imp 30905 89
all 30906
imp 30907 89
imp 22888 902
imp 30909 89
imp 30910 89
imp 22840 30911
imp 30912 89
imp 30913 89
all 30914
imp 30915 89
imp 30916 89
all 30917
imp 30918 89
imp 30919 89
all 30920
imp 30921 89
imp 30922 1384
imp 30923 89
imp 30924 89
imp 30908 30925
imp 30926 89
imp 30927 89
all 30928
imp 30929 89
imp 30930 89
all 30931
imp 30932 89
imp 15709 30933
imp 601 7065
all 30935
imp 30936 89
imp 597 30937
imp 30938 89
imp 30939 89
imp 393 30940
imp 30941 89
imp 30942 89
all 30943
imp 30944 89
imp 30945 89
all 30946
imp 30947 89
imp 976 7737
all 30949
imp 30950 89
imp 972 30951
imp 30952 89
imp 30953 89
imp 393 30954
imp 30955 89
imp 30956 89
all 30957
imp 30958 89
imp 30959 89
all 30960
imp 30961 89
imp 22999 902
imp 30963 89
imp 30964 89
imp 22973 30965
imp 30966 89
imp 30967 89
all 30968
imp 30969 89
imp 30970 89
all 30971
imp 30972 89
imp 30973 89
all 30974
imp 30975 89
imp 30976 1384
imp 30977 89
imp 30978 89
imp 30962 30979
imp 30980 89
imp 30981 89
all 30982
imp 30983 89
imp 30984 89
all 30985
imp 30986 89
imp 30948 30987
all 30988
imp 782 7218
imp 30990 89
imp 30991 89
all 30992
imp 30993 89
imp 30994 89
all 30995
imp 30996 89
imp 30997 89
all 30998
imp 30999 89
imp 31000 935
imp 31001 89
imp 31002 89
imp 341 31003
imp 31004 89
imp 31005 89
all 31006
imp 31007 89
imp 31008 89
all 31009
imp 31010 89
imp 601 31011
all 31012
imp 31013 89
imp 597 31014
imp 31015 89
imp 31016 89
imp 393 31017
imp 31018 89
imp 31019 89
all 31020
imp 31021 89
imp 31022 89
all 31023
imp 31024 89
imp 1045 7821
imp 31026 89
imp 31027 89
all 31028
imp 31029 89
imp 31030 89
all 31031
imp 31032 89
imp 31033 89
all 31034
imp 31035 89
imp 31036 935
imp 31037 89
imp 31038 89
imp 341 31039
imp 31040 89
imp 31041 89
all 31042
imp 31043 89
imp 31044 89
all 31045
imp 31046 89
imp 976 31047
all 31048
imp 31049 89
imp 972 31050
imp 31051 89
imp 31052 89
imp 393 31053
imp 31054 89
imp 31055 89
all 31056
imp 31057 89
imp 31058 89
all 31059
imp 31060 89
imp 1262 24840
imp 31062 89
imp 31063 89
all 31064
imp 31065 89
imp 31066 89
all 31067
imp 31068 89
imp 31069 89
all 31070
imp 31071 89
imp 31072 1384
imp 31073 89
imp 31074 89
imp 31061 31075
imp 31076 89
imp 31077 89
all 31078
imp 31079 89
imp 31080 89
all 31081
imp 31082 89
imp 31025 31083
all 31084
all 31085
spec 1399 132 6095
spec 31086 117 31087
spec 30989 17 31088
spec 30934 5 31089
mp 30757 31090 6095
imp 23133 7737
all 31092
imp 31093 89
imp 2421 31094
imp 31095 89
imp 31096 89
imp 393 31097
imp 31098 89
imp 31099 89
all 31100
imp 31101 89
imp 31102 89
all 31103
imp 31104 89
imp 23255 902
imp 31106 89
imp 31107 89
imp 23207 31108
imp 31109 89
imp 31110 89
all 31111
imp 31112 89
imp 31113 89
all 31114
imp 31115 89
imp 31116 89
all 31117
imp 31118 89
imp 31119 14215
imp 31120 89
imp 31121 89
imp 31105 31122
imp 31123 89
imp 31124 89
all 31125
imp 31126 89
imp 31127 89
all 31128
imp 5982 7065
all 31130
imp 31131 89
imp 4765 31132
imp 31133 89
imp 31134 89
imp 393 31135
imp 31136 89
imp 31137 89
all 31138
imp 31139 89
imp 31140 89
all 31141
imp 31142 89
imp 6978 7240
all 31144
imp 31145 89
imp 6974 31146
imp 31147 89
imp 31148 89
imp 393 31149
imp 31150 89
imp 31151 89
all 31152
imp 31153 89
imp 31154 89
all 31155
imp 31156 89
imp 23311 7843
all 31158
imp 31159 89
imp 3253 31160
imp 31161 89
imp 31162 89
imp 393 31163
imp 31164 89
imp 31165 89
all 31166
imp 31167 89
imp 31168 89
all 31169
imp 31170 89
imp 23409 902
imp 31172 89
imp 31173 89
imp 23383 31174
imp 31175 89
imp 31176 89
all 31177
imp 31178 89
imp 31179 89
all 31180
imp 31181 89
imp 31182 89
all 31183
imp 31184 89
imp 31185 1384
imp 31186 89
imp 31187 89
imp 31171 31188
imp 31189 89
imp 31190 89
all 31191
imp 31192 89
imp 31193 89
all 31194
imp 31195 89
imp 31157 31196
imp 601 7737
all 31198
imp 31199 89
imp 597 31200
imp 31201 89
imp 31202 89
imp 393 31203
imp 31204 89
imp 31205 89
all 31206
imp 31207 89
imp 31208 89
all 31209
imp 31210 89
imp 976 17731
all 31212
imp 31213 89
imp 972 31214
imp 31215 89
imp 31216 89
imp 393 31217
imp 31218 89
imp 31219 89
all 31220
imp 31221 89
imp 31222 89
all 31223
imp 31224 89
imp 23494 24917
imp 31226 89
imp 31227 89
all 31228
imp 31229 89
imp 31230 89
all 31231
imp 31232 89
imp 31233 89
all 31234
imp 31235 89
imp 31236 1384
imp 31237 89
imp 31238 89
imp 31225 31239
imp 31240 89
imp 31241 89
all 31242
imp 31243 89
imp 31244 89
all 31245
imp 31246 89
imp 31211 31247
all 31248
imp 782 7821
imp 31250 89
imp 31251 89
all 31252
imp 31253 89
imp 31254 89
all 31255
imp 31256 89
imp 31257 89
all 31258
imp 31259 89
imp 31260 935
imp 31261 89
imp 31262 89
imp 341 31263
imp 31264 89
imp 31265 89
all 31266
imp 31267 89
imp 31268 89
all 31269
imp 31270 89
imp 601 31271
all 31272
imp 31273 89
imp 597 31274
imp 31275 89
imp 31276 89
imp 393 31277
imp 31278 89
imp 31279 89
all 31280
imp 31281 89
imp 31282 89
all 31283
imp 31284 89
imp 1045 9058
imp 31286 89
imp 31287 89
all 31288
imp 31289 89
imp 31290 89
all 31291
imp 31292 89
imp 31293 89
all 31294
imp 31295 89
imp 31296 935
imp 31297 89
imp 31298 89
imp 341 31299
imp 31300 89
imp 31301 89
all 31302
imp 31303 89
imp 31304 89
all 31305
imp 31306 89
imp 976 31307
all 31308
imp 31309 89
imp 972 31310
imp 31311 89
imp 31312 89
imp 393 31313
imp 31314 89
imp 31315 89
all 31316
imp 31317 89
imp 31318 89
all 31319
imp 31320 89
imp 1262 25094
imp 31322 89
imp 31323 89
all 31324
imp 31325 89
imp 31326 89
all 31327
imp 31328 89
imp 31329 89
all 31330
imp 31331 89
imp 31332 1384
imp 31333 89
imp 31334 89
imp 31321 31335
imp 31336 89
imp 31337 89
all 31338
imp 31339 89
imp 31340 89
all 31341
imp 31342 89
imp 31285 31343
all 31344
all 31345
spec 1399 417 6095
spec 31346 245 31347
spec 31249 132 31348
spec 31197 17 31349
mp 31143 31350 6095
imp 23618 31094
imp 31352 89
imp 31353 89
imp 393 31354
imp 31355 89
imp 31356 89
all 31357
imp 31358 89
imp 31359 89
all 31360
imp 31361 89
imp 23641 31160
imp 31363 89
imp 31364 89
imp 393 31365
imp 31366 89
imp 31367 89
all 31368
imp 31369 89
imp 31370 89
all 31371
imp 31372 89
imp 23664 31160
imp 31374 89
imp 31375 89
imp 393 31376
imp 31377 89
imp 31378 89
all 31379
imp 31380 89
imp 31381 89
all 31382
imp 31383 89
imp 31384 22307
imp 31373 31385
imp 3611 17731
all 31387
imp 31388 89
imp 5146 31389
imp 31390 89
imp 31391 89
imp 393 31392
imp 31393 89
imp 31394 89
all 31395
imp 31396 89
imp 31397 89
all 31398
imp 31399 89
imp 23703 31389
imp 31401 89
imp 31402 89
imp 393 31403
imp 31404 89
imp 31405 89
all 31406
imp 31407 89
imp 31408 89
all 31409
imp 31410 89
imp 31411 109
imp 31400 31412
all 31413
spec 31414 117 6095
spec 31386 5 31415
mp 31362 31416 6095
mp 31105 31417 6095
subst 6670 117 5 31418 6823
imp 23255 5560
imp 31420 89
imp 31421 89
imp 23207 31422
imp 31423 89
imp 31424 89
all 31425
imp 31426 89
imp 31427 89
all 31428
imp 31429 89
imp 31430 89
all 31431
imp 17645 26419
imp 31433 89
imp 31434 89
imp 17604 31435
imp 31436 89
imp 31437 89
all 31438
imp 31439 89
imp 31440 89
all 31441
imp 31442 89
imp 31443 89
all 31444
= 3872 1
= 29378 1
subst 18170 417 69 6095 18172
= 29378 1640
mp 23761 6095 6095
intro 31450
intro 31451
mp 23764 24018 31452
intro 31453
dne 31454
refl 5366
law 31456
subst 31449 132 5 31455 31457
subst 31447 69 417 31448 31458
= 3872 29448
refl 27035
law 31461
subst 31460 245 17 24205 31462
subst 31446 5366 417 31459 31463
subst 23755 27035 417 31464 6095
intro 31465
mp 26418 6095 6095
intro 31467
intro 31468
mp 31433 6095 31469
intro 31470
dne 31471
mp 26418 31466 31472
intro 31473
mp 31433 6095 22151
intro 31475
dne 31476
mp 17645 31474 31477
intro 31478
mp 31434 6095 6095
intro 31480
intro 31481
mp 31436 6095 31482
intro 31483
dne 31484
mp 31434 31479 31485
intro 31486
mp 31436 6095 22167
intro 31488
dne 31489
mp 17604 31487 31490
intro 31491
mp 31437 31492 6095
mp 23754 6095 31493
intro 31494
gen 31495
mp 31439 6095 31496
intro 31497
dne 31498
mp 23753 6095 31499
intro 31500
gen 31501
mp 31442 6095 31502
intro 31503
dne 31504
mp 23752 6095 31505
intro 31506
gen 31507
mp 31445 6095 31508
intro 31509
dne 31510
intro 31511
mp 31420 6095 27284
intro 31513
dne 31514
mp 5559 31512 31515
intro 31516
mp 31420 6095 24265
intro 31518
dne 31519
mp 23255 31517 31520
intro 31521
mp 31421 6095 6095
intro 31523
intro 31524
mp 31423 6095 31525
intro 31526
dne 31527
mp 31421 31522 31528
intro 31529
mp 31423 6095 24281
intro 31531
dne 31532
mp 23207 31530 31533
intro 31534
mp 31424 31535 6095
mp 23738 6095 31536
intro 31537
gen 31538
mp 31426 6095 31539
intro 31540
dne 31541
mp 23737 6095 31542
intro 31543
gen 31544
mp 31429 6095 31545
intro 31546
dne 31547
mp 3812 6095 31548
intro 31549
gen 31550
mp 31432 6095 31551
intro 31552
dne 31553
subst 3699 17 1 31554 6945
subst 23723 1 17 31555 10760
subst 23606 5 117 31419 31556
subst 23601 8 132 23605 31557
subst 10232 4948 132 31558 6095
intro 31559
mp 31120 6095 15533
intro 31561
dne 31562
mp 14214 31560 31563
intro 31564
mp 31119 6095 6095
intro 31566
intro 31567
mp 31120 6095 31568
intro 31569
dne 31570
mp 31119 31565 31571
intro 31572
mp 31121 6095 6095
intro 31574
intro 31575
mp 31123 6095 31576
intro 31577
dne 31578
mp 31121 31573 31579
intro 31580
mp 31105 6095 6095
intro 31582
intro 31583
mp 31123 6095 31584
intro 31585
dne 31586
mp 31105 31581 31587
intro 31588
mp 31124 31589 6095
mp 23600 6095 31590
intro 31591
gen 31592
mp 31126 6095 31593
intro 31594
dne 31595
mp 23599 6095 31596
intro 31597
gen 31598
mp 31129 31351 31599
intro 31600
dne 31601
intro 31602
mp 30885 6095 24357
intro 31604
dne 31605
mp 22745 31603 31606
intro 31607
mp 30884 6095 6095
intro 31609
intro 31610
mp 30885 6095 31611
intro 31612
dne 31613
mp 30884 31608 31614
intro 31615
mp 30886 6095 6095
intro 31617
intro 31618
mp 30888 6095 31619
intro 31620
dne 31621
mp 30886 31616 31622
intro 31623
mp 30870 6095 6095
intro 31625
intro 31626
mp 30888 6095 31627
intro 31628
dne 31629
mp 30870 31624 31630
intro 31631
mp 30889 31632 6095
mp 23129 6095 31633
intro 31634
gen 31635
mp 30891 6095 31636
intro 31637
dne 31638
mp 37 6095 31639
intro 31640
gen 31641
mp 30894 31091 31642
intro 31643
dne 31644
intro 31645
intro 31646
gen 31647
gen 31648
intro 31649
gen 31650
mp 30774 30856 31651
gen 31652
gen 31653
mp 5098 30746 31654
intro 31655
= 1157 4054
imp 31657 89
all 31658
imp 31659 89
+ 4059 399
= 132 31661
imp 31662 89
all 31663
imp 31664 89
imp 31665 89
imp 31660 31666
imp 31667 89
= 2191 3488
imp 31669 89
all 31670
imp 31671 89
+ 3493 424
= 17 31673
imp 31674 89
all 31675
imp 31676 89
imp 31677 89
imp 31672 31678
imp 31679 89
imp 31680 89
imp 31668 31681
imp 31682 89
imp 31683 89
imp 4052 31684
imp 31685 89
imp 31686 89
imp 393 31687
imp 31688 89
imp 31689 89
imp 377 31690
imp 31691 89
imp 31692 89
all 31693
imp 31694 89
imp 31695 89
all 31696
imp 31697 89
imp 31698 89
all 31699
imp 31700 89
imp 31701 89
all 31702
imp 31703 89
imp 4103 3816
imp 31704 31705
all 31706
all 31707
all 31708
all 31709
imp 5076 31710
all 31711
imp 18965 89
imp 1173 31713
imp 31714 89
* 478 483
* 31716 132
+ 3928 31717
* 658 5
+ 31718 31719
* 658 1
+ 117 31721
= 31720 31722
imp 31723 89
all 31724
imp 31725 89
imp 31726 89
all 31727
imp 31728 89
* 988 132
+ 4126 31730
+ 31731 31719
+ 17 31721
= 31732 31733
imp 31734 89
all 31735
imp 31736 89
imp 31737 89
all 31738
imp 31739 89
imp 31740 89
imp 31729 31741
imp 31742 89
imp 31743 89
imp 31715 31744
imp 31745 89
imp 464 31746
imp 449 31747
imp 433 31748
imp 415 31749
imp 398 31750
all 31751
all 31752
all 31753
all 31754
all 31755
= 1157 364
imp 31757 89
all 31758
imp 31759 89
+ 369 399
= 132 31761
imp 31762 89
all 31763
imp 31764 89
imp 31765 89
imp 31760 31766
imp 31767 89
= 2191 380
imp 31769 89
all 31770
imp 31771 89
+ 385 424
= 17 31773
imp 31774 89
all 31775
imp 31776 89
imp 31777 89
imp 31772 31778
imp 31779 89
imp 31780 89
imp 31768 31781
imp 31782 89
imp 31783 89
imp 31756 31784
imp 31785 89
imp 31786 89
imp 393 31787
imp 31788 89
imp 31789 89
imp 377 31790
imp 31791 89
imp 31792 89
all 31793
imp 31794 89
imp 31795 89
all 31796
imp 31797 89
imp 31798 89
all 31799
imp 31800 89
imp 31801 89
all 31802
imp 31803 89
imp 31756 552
imp 31805 89
imp 31806 89
imp 393 31807
imp 31808 89
imp 31809 89
imp 377 31810
imp 31811 89
imp 31812 89
all 31813
imp 31814 89
imp 31815 89
all 31816
imp 31817 89
imp 31818 89
all 31819
imp 31820 89
imp 31821 89
all 31822
imp 31823 89
imp 31824 3816
imp 31804 31825
all 31826
all 31827
all 31828
all 31829
ind 5076
imp 398 3949
all 31832
all 31833
all 31834
all 31835
all 31836
imp 31837 6454
imp 31838 89
imp 31839 89
imp 393 31840
imp 31841 89
imp 31842 89
imp 377 31843
imp 31844 89
imp 31845 89
all 31846
imp 31847 89
imp 31848 89
all 31849
imp 31850 89
imp 31851 89
all 31852
imp 31853 89
imp 31854 89
all 31855
imp 31856 89
imp 31857 6477
imp 398 27504
all 31859
all 31860
all 31861
all 31862
all 31863
imp 31864 552
imp 31865 89
imp 31866 89
imp 393 31867
imp 31868 89
imp 31869 89
imp 377 31870
imp 31871 89
imp 31872 89
all 31873
imp 31874 89
imp 31875 89
all 31876
imp 31877 89
imp 31878 89
all 31879
imp 31880 89
imp 31881 89
all 31882
imp 31883 89
imp 31884 575
all 31885
+ 27345 481
+ 31887 27349
= 31888 27352
imp 31889 89
all 31890
imp 31891 89
imp 31892 89
all 31893
imp 31894 89
+ 495 27361
+ 31896 27349
= 31897 27364
imp 31898 89
all 31899
imp 31900 89
imp 31901 89
all 31902
imp 31903 89
imp 31904 89
imp 31895 31905
imp 31906 89
imp 31907 89
imp 27344 31908
imp 31909 89
imp 464 31910
imp 449 31911
imp 433 31912
imp 415 31913
imp 398 31914
all 31915
all 31916
all 31917
all 31918
all 31919
imp 31920 552
imp 31921 89
imp 31922 89
imp 393 31923
imp 31924 89
imp 31925 89
imp 377 31926
imp 31927 89
imp 31928 89
all 31929
imp 31930 89
imp 31931 89
all 31932
imp 31933 89
imp 31934 89
all 31935
imp 31936 89
imp 31937 89
all 31938
imp 31939 89
imp 31940 575
all 31941
all 31942
+ 482 27560
= 31944 27563
imp 31945 89
all 31946
imp 31947 89
imp 31948 89
all 31949
imp 31950 89
+ 497 27560
= 31952 27574
imp 31953 89
all 31954
imp 31955 89
imp 31956 89
all 31957
imp 31958 89
imp 31959 89
imp 31951 31960
imp 31961 89
imp 31962 89
imp 27555 31963
imp 31964 89
imp 464 31965
imp 449 31966
imp 433 31967
imp 415 31968
imp 398 31969
all 31970
all 31971
all 31972
all 31973
all 31974
imp 31975 552
imp 31976 89
imp 31977 89
imp 393 31978
imp 31979 89
imp 31980 89
imp 377 31981
imp 31982 89
imp 31983 89
all 31984
imp 31985 89
imp 31986 89
all 31987
imp 31988 89
imp 31989 89
all 31990
imp 31991 89
imp 31992 89
all 31993
imp 31994 89
imp 31995 575
all 31996
all 31997
all 31998
spec 580 417 6095
spec 31999 245 32000
spec 31943 132 32001
spec 31886 5 32002
spec 31858 1 32003
mp 31824 32004 6095
mp 574 32005 6654
intro 32006
dne 32007
subst 3718 5 51 32008 6659
= 117 51
imp 609 89
imp 32010 32011
= 2970 364
imp 32013 89
all 32014
imp 32015 89
+ 369 406
= 132 32017
imp 32018 89
all 32019
imp 32020 89
imp 32021 89
imp 32016 32022
imp 32023 89
imp 32024 549
imp 32025 89
imp 32026 89
imp 31837 32027
imp 32028 89
imp 32029 89
imp 393 32030
imp 32031 89
imp 32032 89
imp 377 32033
imp 32034 89
imp 32035 89
all 32036
imp 32037 89
imp 32038 89
all 32039
imp 32040 89
imp 32041 89
all 32042
imp 32043 89
imp 32044 89
all 32045
imp 32046 89
= 132 51
imp 32048 197
imp 32049 89
imp 32047 32050
spec 31886 117 32002
spec 32051 17 32052
mp 31804 32053 6095
mp 32010 6095 6095
intro 32055
intro 32056
mp 32012 32054 32057
intro 32058
dne 32059
subst 22307 51 5 32009 32060
mp 3812 6095 32061
mp 574 32005 6847
intro 32063
dne 32064
subst 6844 1 0 32065 6852
mp 609 6095 6095
intro 32067
intro 32068
mp 32012 32054 32069
intro 32070
dne 32071
subst 23762 0 1 32066 32072
mp 3813 32062 32073
intro 32074
intro 32075
intro 32076
gen 32077
gen 32078
gen 32079
gen 32080
mp 31830 31831 32081
= 524 845
imp 32083 89
all 32084
imp 32085 89
= 394 845
imp 32087 89
all 32088
imp 32089 89
imp 32090 89
imp 32086 32091
imp 32092 89
+ 424 27424
= 27423 32094
imp 32095 89
all 32096
imp 32097 89
imp 32098 89
all 32099
imp 32100 89
+ 417 27424
= 27436 32102
imp 32103 89
all 32104
imp 32105 89
imp 32106 89
all 32107
imp 32108 89
imp 32109 89
imp 32101 32110
imp 32111 89
imp 32112 89
imp 32093 32113
imp 32114 89
imp 32115 89
imp 27407 32116
imp 32117 89
imp 32118 89
all 32119
imp 32120 89
imp 32121 89
all 32122
= 2970 27512
imp 32124 89
all 32125
imp 32126 89
+ 27517 406
= 132 32128
imp 32129 89
all 32130
imp 32131 89
imp 32132 89
imp 32127 32133
imp 32134 89
imp 32135 3561
imp 32136 89
imp 32137 89
imp 27510 32138
imp 32139 89
imp 32140 89
imp 393 32141
imp 32142 89
imp 32143 89
imp 377 32144
imp 32145 89
imp 32146 89
all 32147
imp 32148 89
imp 32149 89
all 32150
imp 32151 89
imp 32152 89
all 32153
imp 32154 89
imp 32155 89
all 32156
imp 32157 89
= 2191 602
imp 32159 89
all 32160
imp 32161 89
imp 32162 27626
imp 32163 89
+ 399 27634
= 27633 32165
imp 32166 89
all 32167
imp 32168 89
imp 32169 89
all 32170
imp 32171 89
imp 32172 27654
imp 32173 89
imp 32174 89
imp 32164 32175
imp 32176 89
imp 32177 89
imp 27617 32178
imp 32179 89
imp 32180 89
all 32181
imp 32182 89
imp 32183 89
all 32184
imp 32185 89
imp 32158 32186
spec 27815 117 28306
spec 32187 17 32188
mp 31704 32189 6095
imp 3812 89
imp 23737 32191
imp 32192 89
imp 23737 89
imp 23738 32194
imp 32195 89
= 524 690
imp 32197 89
all 32198
imp 32199 89
imp 4118 89
imp 32200 32201
imp 32202 89
+ 424 3621
= 27779 32204
imp 32205 89
all 32206
imp 32207 89
imp 32208 89
all 32209
imp 32210 89
+ 417 3621
= 27790 32212
imp 32213 89
all 32214
imp 32215 89
imp 32216 89
all 32217
imp 32218 89
imp 32219 89
imp 32211 32220
imp 32221 89
imp 32222 89
imp 32203 32223
imp 32224 89
imp 32225 89
imp 27764 32226
imp 32227 89
imp 32228 89
all 32229
imp 32230 89
imp 32231 89
all 32232
= 1157 5522
imp 32234 89
all 32235
imp 32236 89
+ 5527 399
= 132 32238
imp 32239 89
all 32240
imp 32241 89
imp 32242 89
imp 32237 32243
imp 32244 89
= 2191 3376
imp 32246 89
all 32247
imp 32248 89
+ 3381 424
= 17 32250
imp 32251 89
all 32252
imp 32253 89
imp 32254 89
imp 32249 32255
imp 32256 89
imp 32257 89
imp 32245 32258
imp 32259 89
imp 32260 89
imp 27675 32261
imp 32262 89
imp 32263 89
imp 393 32264
imp 32265 89
imp 32266 89
imp 377 32267
imp 32268 89
imp 32269 89
all 32270
imp 32271 89
imp 32272 89
all 32273
imp 32274 89
imp 32275 89
all 32276
imp 32277 89
imp 32278 89
all 32279
imp 32280 89
= 394 659
imp 32282 89
all 32283
imp 32284 89
imp 32285 27591
all 32286
all 32287
all 32288
all 32289
all 32290
* 8014 117
s 32292
= 2970 32293
imp 32294 89
all 32295
imp 32296 89
* 1 32293
+ 32298 406
= 132 32299
imp 32300 89
all 32301
imp 32302 89
imp 32303 89
imp 32297 32304
imp 32305 89
imp 32306 29872
imp 32307 89
imp 32308 89
imp 32291 32309
imp 32310 89
imp 32311 89
imp 393 32312
imp 32313 89
imp 32314 89
imp 377 32315
imp 32316 89
imp 32317 89
all 32318
imp 32319 89
imp 32320 89
all 32321
imp 32322 89
imp 32323 89
all 32324
imp 32325 89
imp 32326 89
all 32327
imp 32328 89
= 2191 479
imp 32330 89
all 32331
imp 32332 89
imp 32333 27919
imp 32334 89
+ 399 27928
= 27927 32336
imp 32337 89
all 32338
imp 32339 89
imp 32340 89
all 32341
imp 32342 89
imp 32343 27948
imp 32344 89
imp 32345 89
imp 32335 32346
imp 32347 89
imp 32348 89
imp 28657 32349
imp 32350 89
imp 32351 89
all 32352
imp 32353 89
imp 32354 89
all 32355
imp 32356 89
imp 32329 32357
imp 16130 27738
all 32359
all 32360
all 32361
all 32362
all 32363
imp 32364 16167
imp 32365 89
imp 32366 89
imp 393 32367
imp 32368 89
imp 32369 89
imp 377 32370
imp 32371 89
imp 32372 89
all 32373
imp 32374 89
imp 32375 89
all 32376
imp 32377 89
imp 32378 89
all 32379
imp 32380 89
imp 32381 89
all 32382
imp 32383 89
* 480 17
+ 28098 32385
+ 32386 484
= 32387 28101
imp 32388 89
all 32389
imp 32390 89
imp 32391 89
all 32392
imp 32393 89
+ 27922 28109
+ 32395 484
= 32396 28112
imp 32397 89
all 32398
imp 32399 89
imp 32400 89
all 32401
imp 32402 89
imp 32403 89
imp 32394 32404
imp 32405 89
imp 32406 89
imp 28097 32407
imp 32408 89
imp 32409 89
imp 28768 32410
imp 32411 89
imp 32412 89
all 32413
imp 32414 89
imp 32415 89
all 32416
imp 32417 89
imp 32384 32418
all 32419
imp 4728 27884
all 32421
all 32422
all 32423
all 32424
all 32425
imp 32426 4769
imp 32427 89
imp 32428 89
imp 393 32429
imp 32430 89
imp 32431 89
imp 377 32432
imp 32433 89
imp 32434 89
all 32435
imp 32436 89
imp 32437 89
all 32438
imp 32439 89
imp 32440 89
all 32441
imp 32442 89
imp 32443 89
all 32444
imp 32445 89
* 483 117
* 4127 17
+ 32447 32448
+ 32449 4130
= 32450 28266
imp 32451 89
all 32452
imp 32453 89
imp 32454 89
all 32455
imp 32456 89
* 483 17
+ 28098 32458
+ 32459 4130
= 32460 28275
imp 32461 89
all 32462
imp 32463 89
imp 32464 89
all 32465
imp 32466 89
imp 32467 89
imp 32457 32468
imp 32469 89
imp 32470 89
imp 28264 32471
imp 32472 89
imp 32473 89
imp 28851 32474
imp 32475 89
imp 32476 89
all 32477
imp 32478 89
imp 32479 89
all 32480
imp 32481 89
imp 32446 32482
all 32483
all 32484
+ 28027 4128
+ 32486 28029
= 32487 28032
imp 32488 89
all 32489
imp 32490 89
imp 32491 89
all 32492
imp 32493 89
+ 477 28040
+ 32495 28029
= 32496 28043
imp 32497 89
all 32498
imp 32499 89
imp 32500 89
all 32501
imp 32502 89
imp 32503 89
imp 32494 32504
imp 32505 89
imp 32506 89
imp 28026 32507
imp 32508 89
imp 464 32509
imp 449 32510
imp 433 32511
imp 415 32512
imp 4728 32513
all 32514
all 32515
all 32516
all 32517
all 32518
imp 32519 4769
imp 32520 89
imp 32521 89
imp 393 32522
imp 32523 89
imp 32524 89
imp 377 32525
imp 32526 89
imp 32527 89
all 32528
imp 32529 89
imp 32530 89
all 32531
imp 32532 89
imp 32533 89
all 32534
imp 32535 89
imp 32536 89
all 32537
imp 32538 89
= 244 988
imp 32540 89
all 32541
imp 32542 89
= 416 988
imp 32544 89
all 32545
imp 32546 89
imp 32547 89
imp 32543 32548
imp 32549 89
* 988 117
+ 32551 4837
+ 32552 31719
+ 245 31721
= 32553 32554
imp 32555 89
all 32556
imp 32557 89
imp 32558 89
all 32559
imp 32560 89
* 988 17
+ 4848 32562
+ 32563 31719
+ 132 31721
= 32564 32565
imp 32566 89
all 32567
imp 32568 89
imp 32569 89
all 32570
imp 32571 89
imp 32572 89
imp 32561 32573
imp 32574 89
imp 32575 89
imp 32550 32576
imp 32577 89
imp 32578 89
imp 28944 32579
imp 32580 89
imp 32581 89
all 32582
imp 32583 89
imp 32584 89
all 32585
imp 32586 89
imp 32539 32587
all 32588
all 32589
all 32590
+ 4129 28198
= 32592 28201
imp 32593 89
all 32594
imp 32595 89
imp 32596 89
all 32597
imp 32598 89
+ 4142 28198
= 32600 28210
imp 32601 89
all 32602
imp 32603 89
imp 32604 89
all 32605
imp 32606 89
imp 32607 89
imp 32599 32608
imp 32609 89
imp 32610 89
imp 28197 32611
imp 32612 89
imp 464 32613
imp 449 32614
imp 433 32615
imp 415 32616
imp 4728 32617
all 32618
all 32619
all 32620
all 32621
all 32622
imp 32623 4769
imp 32624 89
imp 32625 89
imp 393 32626
imp 32627 89
imp 32628 89
imp 377 32629
imp 32630 89
imp 32631 89
all 32632
imp 32633 89
imp 32634 89
all 32635
imp 32636 89
imp 32637 89
all 32638
imp 32639 89
imp 32640 89
all 32641
imp 32642 89
= 244 658
imp 32644 89
all 32645
imp 32646 89
= 416 658
imp 32648 89
all 32649
imp 32650 89
imp 32651 89
imp 32647 32652
imp 32653 89
+ 4838 3917
+ 245 3919
= 32655 32656
imp 32657 89
all 32658
imp 32659 89
imp 32660 89
all 32661
imp 32662 89
+ 4850 3917
+ 132 3919
= 32664 32665
imp 32666 89
all 32667
imp 32668 89
imp 32669 89
all 32670
imp 32671 89
imp 32672 89
imp 32663 32673
imp 32674 89
imp 32675 89
imp 32654 32676
imp 32677 89
imp 32678 89
imp 29034 32679
imp 32680 89
imp 32681 89
all 32682
imp 32683 89
imp 32684 89
all 32685
imp 32686 89
imp 32643 32687
all 32688
all 32689
all 32690
all 32691
spec 4880 406 6095
spec 32692 399 32693
spec 32591 424 32694
spec 32485 417 32695
spec 32420 117 32696
spec 32358 17 32697
mp 32281 32698 6095
imp 23738 89
imp 23752 32700
imp 32701 89
imp 23752 89
imp 23753 32703
imp 32704 89
= 3620 32204
imp 32706 89
all 32707
imp 32708 89
imp 32709 89
all 32710
imp 32711 89
= 3633 32212
imp 32713 89
all 32714
imp 32715 89
imp 32716 89
all 32717
imp 32718 89
imp 32719 89
imp 32712 32720
imp 32721 89
+ 406 3621
= 3620 32723
imp 32724 89
all 32725
imp 32726 89
imp 32727 89
all 32728
imp 32729 89
+ 399 3621
= 3633 32731
imp 32732 89
all 32733
imp 32734 89
imp 32735 89
all 32736
imp 32737 89
imp 32738 89
imp 32730 32739
imp 32740 89
= 1157 690
imp 32742 89
all 32743
imp 32744 89
= 2191 690
imp 32746 89
all 32747
imp 32748 89
imp 32749 89
imp 32745 32750
imp 32751 89
= 2970 479
imp 32753 89
all 32754
imp 32755 89
= 1157 479
imp 32757 89
all 32758
imp 32759 89
imp 32760 89
imp 32756 32761
imp 32762 89
imp 17530 89
imp 32333 32764
imp 32765 89
* 479 417
* 27923 245
+ 32767 32768
+ 32769 27926
+ 845 27928
= 32770 32771
imp 32772 89
all 32773
imp 32774 89
imp 32775 89
all 32776
imp 32777 89
* 690 417
+ 32779 495
+ 32780 27926
+ 406 27928
= 32781 32782
imp 32783 89
all 32784
imp 32785 89
imp 32786 89
all 32787
imp 32788 89
imp 32789 89
imp 32778 32790
imp 32791 89
= 32770 32336
imp 32793 89
all 32794
imp 32795 89
imp 32796 89
all 32797
imp 32798 89
+ 17 27928
= 32781 32800
imp 32801 89
all 32802
imp 32803 89
imp 32804 89
all 32805
imp 32806 89
imp 32807 89
imp 32799 32808
imp 32809 89
imp 23754 20547
imp 32811 89
imp 32810 32812
imp 32792 32813
imp 32766 32814
imp 32763 32815
= 1417 465
imp 32817 89
all 32818
imp 32819 89
= 2970 465
imp 32821 89
all 32822
imp 32823 89
imp 32824 89
imp 32820 32825
imp 32826 89
* 465 424
* 480 417
+ 32828 32829
+ 32830 484
+ 602 486
= 32831 32832
imp 32833 89
all 32834
imp 32835 89
imp 32836 89
all 32837
imp 32838 89
* 479 424
* 465 417
+ 32840 32841
+ 32842 484
+ 845 486
= 32843 32844
imp 32845 89
all 32846
imp 32847 89
imp 32848 89
all 32849
imp 32850 89
imp 32851 89
imp 32839 32852
imp 32853 89
= 32831 487
imp 32855 89
all 32856
imp 32857 89
imp 32858 89
all 32859
imp 32860 89
= 32843 499
imp 32862 89
all 32863
imp 32864 89
imp 32865 89
all 32866
imp 32867 89
imp 32868 89
imp 32861 32869
imp 32870 89
imp 32871 20604
imp 32854 32872
imp 476 32873
imp 32827 32874
all 32875
= 604 483
imp 32877 89
all 32878
imp 32879 89
imp 32880 28262
imp 32881 89
* 483 399
* 4127 424
+ 32883 32884
+ 32885 4130
+ 690 4132
= 32886 32887
imp 32888 89
all 32889
imp 32890 89
imp 32891 89
all 32892
imp 32893 89
* 465 399
* 483 424
+ 32895 32896
+ 32897 4130
= 32898 28275
imp 32899 89
all 32900
imp 32901 89
imp 32902 89
all 32903
imp 32904 89
imp 32905 89
imp 32894 32906
imp 32907 89
= 32886 4133
imp 32909 89
all 32910
imp 32911 89
imp 32912 89
all 32913
imp 32914 89
= 32898 4144
imp 32916 89
all 32917
imp 32918 89
imp 32919 89
all 32920
imp 32921 89
imp 32922 89
imp 32915 32923
imp 32924 89
imp 32925 20658
imp 32908 32926
imp 4125 32927
imp 32882 32928
all 32929
all 32930
* 988 406
* 31716 399
+ 32932 32933
+ 32934 31719
= 32935 32554
imp 32936 89
all 32937
imp 32938 89
imp 32939 89
all 32940
imp 32941 89
* 483 406
* 988 399
+ 32943 32944
+ 32945 31719
= 32946 32565
imp 32947 89
all 32948
imp 32949 89
imp 32950 89
all 32951
imp 32952 89
imp 32953 89
imp 32942 32954
imp 32955 89
= 32935 31722
imp 32957 89
all 32958
imp 32959 89
imp 32960 89
all 32961
imp 32962 89
= 32946 31733
imp 32964 89
all 32965
imp 32966 89
imp 32967 89
all 32968
imp 32969 89
imp 32970 89
imp 32963 32971
imp 32972 89
imp 32973 3816
imp 32956 32974
imp 31715 32975
imp 32550 32976
all 32977
all 32978
all 32979
* 658 845
* 3914 417
+ 32981 32982
+ 32983 3917
= 32984 32656
imp 32985 89
all 32986
imp 32987 89
imp 32988 89
all 32989
imp 32990 89
* 988 845
* 658 417
+ 32992 32993
+ 32994 3917
= 32995 32665
imp 32996 89
all 32997
imp 32998 89
imp 32999 89
all 33000
imp 33001 89
imp 33002 89
imp 32991 33003
imp 33004 89
= 32984 3920
imp 33006 89
all 33007
imp 33008 89
imp 33009 89
all 33010
imp 33011 89
= 32995 3932
imp 33013 89
all 33014
imp 33015 89
imp 33016 89
all 33017
imp 33018 89
imp 33019 89
imp 33012 33020
imp 33021 89
imp 33022 3816
imp 33005 33023
imp 3912 33024
imp 32654 33025
all 33026
all 33027
all 33028
all 33029
= 416 1267
imp 33031 89
all 33032
imp 33033 89
imp 33034 89
imp 21340 33035
imp 33036 89
* 1267 424
* 27470 417
+ 33038 33039
+ 33040 27473
+ 245 27475
= 33041 33042
imp 33043 89
all 33044
imp 33045 89
imp 33046 89
all 33047
imp 33048 89
* 658 424
* 1267 417
+ 33050 33051
+ 33052 27473
+ 132 27475
= 33053 33054
imp 33055 89
all 33056
imp 33057 89
imp 33058 89
all 33059
imp 33060 89
imp 33061 89
imp 33049 33062
imp 33063 89
= 33041 27476
imp 33065 89
all 33066
imp 33067 89
imp 33068 89
all 33069
imp 33070 89
= 33053 27487
imp 33072 89
all 33073
imp 33074 89
imp 33075 89
all 33076
imp 33077 89
imp 33078 89
imp 33071 33079
imp 33080 89
imp 33081 3816
imp 33064 33082
imp 27469 33083
imp 33037 33084
all 33085
all 33086
all 33087
all 33088
all 33089
= 244 630
imp 33091 89
all 33092
imp 33093 89
= 416 630
imp 33095 89
all 33096
imp 33097 89
imp 33098 89
imp 33094 33099
imp 33100 89
* 630 424
+ 33102 5011
+ 33103 27349
+ 245 27351
= 33104 33105
imp 33106 89
all 33107
imp 33108 89
imp 33109 89
all 33110
imp 33111 89
* 630 417
+ 5024 33113
+ 33114 27349
+ 132 27351
= 33115 33116
imp 33117 89
all 33118
imp 33119 89
imp 33120 89
all 33121
imp 33122 89
imp 33123 89
imp 33112 33124
imp 33125 89
= 33104 27352
imp 33127 89
all 33128
imp 33129 89
imp 33130 89
all 33131
imp 33132 89
= 33115 27364
imp 33134 89
all 33135
imp 33136 89
imp 33137 89
all 33138
imp 33139 89
imp 33140 89
imp 33133 33141
imp 33142 89
imp 33143 3816
imp 33126 33144
imp 27344 33145
imp 33101 33146
all 33147
all 33148
all 33149
all 33150
all 33151
all 33152
= 244 1484
imp 33154 89
all 33155
imp 33156 89
= 416 1484
imp 33158 89
all 33159
imp 33160 89
imp 33161 89
imp 33157 33162
imp 33163 89
+ 5012 27560
+ 245 27562
= 33165 33166
imp 33167 89
all 33168
imp 33169 89
imp 33170 89
all 33171
imp 33172 89
+ 5026 27560
+ 132 27562
= 33174 33175
imp 33176 89
all 33177
imp 33178 89
imp 33179 89
all 33180
imp 33181 89
imp 33182 89
imp 33173 33183
imp 33184 89
= 33165 27563
imp 33186 89
all 33187
imp 33188 89
imp 33189 89
all 33190
imp 33191 89
= 33174 27574
imp 33193 89
all 33194
imp 33195 89
imp 33196 89
all 33197
imp 33198 89
imp 33199 89
imp 33192 33200
imp 33201 89
imp 33202 3816
imp 33185 33203
imp 27555 33204
imp 33164 33205
all 33206
all 33207
all 33208
all 33209
all 33210
all 33211
all 33212
spec 5069 602 6095
spec 33213 845 33214
spec 33153 406 33215
spec 33090 117 33216
spec 33030 17 33217
spec 32980 424 33218
spec 32931 417 33219
spec 32876 245 33220
spec 32816 132 33221
mp 32752 33222 6095
mp 32203 33223 6095
mp 32741 33224 6095
+ 27937 32768
+ 33226 27926
= 33227 32336
imp 33228 89
all 33229
imp 33230 89
imp 33231 89
all 33232
imp 33233 89
+ 27788 495
+ 33235 27926
+ 424 27928
= 33236 33237
imp 33238 89
all 33239
imp 33240 89
imp 33241 89
all 33242
imp 33243 89
imp 33244 89
imp 33234 33245
imp 33246 89
= 1157 22852
imp 33248 89
all 33249
imp 33250 89
+ 22857 399
= 132 33252
imp 33253 89
all 33254
imp 33255 89
imp 33256 89
imp 33251 33257
imp 33258 89
= 2191 1213
imp 33260 89
all 33261
imp 33262 89
+ 1218 424
= 17 33264
imp 33265 89
all 33266
imp 33267 89
imp 33268 89
imp 33263 33269
imp 33270 89
imp 33271 89
imp 33259 33272
imp 33273 89
imp 33274 89
imp 27744 33275
imp 33276 89
imp 33277 89
imp 393 33278
imp 33279 89
imp 33280 89
imp 377 33281
imp 33282 89
imp 33283 89
all 33284
imp 33285 89
imp 33286 89
all 33287
imp 33288 89
imp 33289 89
all 33290
imp 33291 89
imp 33292 89
all 33293
imp 33294 89
= 2970 23219
imp 33296 89
all 33297
imp 33298 89
+ 23224 406
= 132 33300
imp 33301 89
all 33302
imp 33303 89
imp 33304 89
imp 33299 33305
imp 33306 89
= 1157 1179
imp 33308 89
all 33309
imp 33310 89
+ 1184 399
= 17 33312
imp 33313 89
all 33314
imp 33315 89
imp 33316 89
imp 33311 33317
imp 33318 89
imp 33319 89
imp 33307 33320
imp 33321 89
imp 33322 89
imp 28589 33323
imp 33324 89
imp 33325 89
imp 393 33326
imp 33327 89
imp 33328 89
imp 377 33329
imp 33330 89
imp 33331 89
all 33332
imp 33333 89
imp 33334 89
all 33335
imp 33336 89
imp 33337 89
all 33338
imp 33339 89
imp 33340 89
all 33341
imp 33342 89
= 2191 23219
imp 33344 89
all 33345
imp 33346 89
+ 23224 424
= 132 33348
imp 33349 89
all 33350
imp 33351 89
imp 33352 89
imp 33347 33353
imp 33354 89
imp 33355 1193
imp 33356 89
imp 33357 89
imp 28589 33358
imp 33359 89
imp 33360 89
imp 393 33361
imp 33362 89
imp 33363 89
imp 377 33364
imp 33365 89
imp 33366 89
all 33367
imp 33368 89
imp 33369 89
all 33370
imp 33371 89
imp 33372 89
all 33373
imp 33374 89
imp 33375 89
all 33376
imp 33377 89
imp 23737 23763
imp 33379 89
imp 33378 33380
imp 33343 33381
= 1417 8338
imp 33383 89
all 33384
imp 33385 89
+ 8343 845
= 132 33387
imp 33388 89
all 33389
imp 33390 89
imp 33391 89
imp 33386 33392
imp 33393 89
= 2970 2989
imp 33395 89
all 33396
imp 33397 89
+ 2994 406
= 17 33399
imp 33400 89
all 33401
imp 33402 89
imp 33403 89
imp 33398 33404
imp 33405 89
imp 33406 89
imp 33394 33407
imp 33408 89
imp 33409 89
imp 28700 33410
imp 33411 89
imp 33412 89
imp 393 33413
imp 33414 89
imp 33415 89
imp 377 33416
imp 33417 89
imp 33418 89
all 33419
imp 33420 89
imp 33421 89
all 33422
imp 33423 89
imp 33424 89
all 33425
imp 33426 89
imp 33427 89
all 33428
imp 33429 89
imp 28393 89
imp 28768 33431
imp 33430 33432
all 33433
= 394 787
imp 33435 89
all 33436
imp 33437 89
imp 33438 28805
all 33439
all 33440
all 33441
all 33442
all 33443
* 1435 117
s 33445
= 604 33446
imp 33447 89
all 33448
imp 33449 89
* 1 33446
+ 33451 602
= 132 33452
imp 33453 89
all 33454
imp 33455 89
imp 33456 89
imp 33450 33457
imp 33458 89
= 2191 1437
imp 33460 89
all 33461
imp 33462 89
+ 1442 424
= 17 33464
imp 33465 89
all 33466
imp 33467 89
imp 33468 89
imp 33463 33469
imp 33470 89
imp 33471 89
imp 33459 33472
imp 33473 89
imp 33474 89
imp 33444 33475
imp 33476 89
imp 33477 89
imp 393 33478
imp 33479 89
imp 33480 89
imp 377 33481
imp 33482 89
imp 33483 89
all 33484
imp 33485 89
imp 33486 89
all 33487
imp 33488 89
imp 33489 89
all 33490
imp 33491 89
imp 33492 89
all 33493
imp 33494 89
= 524 33446
imp 33496 89
all 33497
imp 33498 89
+ 33451 417
= 132 33500
imp 33501 89
all 33502
imp 33503 89
imp 33504 89
imp 33499 33505
imp 33506 89
imp 33507 1451
imp 33508 89
imp 33509 89
imp 33444 33510
imp 33511 89
imp 33512 89
imp 393 33513
imp 33514 89
imp 33515 89
imp 377 33516
imp 33517 89
imp 33518 89
all 33519
imp 33520 89
imp 33521 89
all 33522
imp 33523 89
imp 33524 89
all 33525
imp 33526 89
imp 33527 89
all 33528
imp 33529 89
imp 23938 3814
imp 33531 89
imp 33530 33532
imp 33495 33533
all 33534
all 33535
* 478 1059
* 33537 132
+ 28865 33538
+ 33539 28867
= 33540 28870
imp 33541 89
all 33542
imp 33543 89
imp 33544 89
all 33545
imp 33546 89
+ 28774 28878
+ 33548 28867
= 33549 28881
imp 33550 89
all 33551
imp 33552 89
imp 33553 89
all 33554
imp 33555 89
imp 33556 89
imp 33547 33557
imp 33558 89
imp 33559 89
imp 28864 33560
imp 33561 89
imp 464 33562
imp 449 33563
imp 433 33564
imp 415 33565
imp 12250 33566
all 33567
all 33568
all 33569
all 33570
all 33571
imp 33572 12313
imp 33573 89
imp 33574 89
imp 393 33575
imp 33576 89
imp 33577 89
imp 377 33578
imp 33579 89
imp 33580 89
all 33581
imp 33582 89
imp 33583 89
all 33584
imp 33585 89
imp 33586 89
all 33587
imp 33588 89
imp 33589 89
all 33590
imp 33591 89
imp 33572 17625
imp 33593 89
imp 33594 89
imp 393 33595
imp 33596 89
imp 33597 89
imp 377 33598
imp 33599 89
imp 33600 89
all 33601
imp 33602 89
imp 33603 89
all 33604
imp 33605 89
imp 33606 89
all 33607
imp 33608 89
imp 33609 89
all 33610
imp 33611 89
imp 33612 3816
imp 33592 33613
all 33614
all 33615
all 33616
spec 33617 117 6095
spec 33536 17 33618
spec 33434 5 33619
spec 33382 1 33620
mp 33295 33621 6095
mp 27764 33622 6095
mp 3812 6095 6095
intro 33624
intro 33625
mp 3815 33623 33626
intro 33627
dne 33628
subst 6670 117 5 33629 6823
* 479 132
+ 33631 27924
+ 33632 27926
= 33633 32336
imp 33634 89
all 33635
imp 33636 89
imp 33637 89
all 33638
imp 33639 89
+ 3631 27937
+ 33641 27926
= 33642 33237
imp 33643 89
all 33644
imp 33645 89
imp 33646 89
all 33647
imp 33648 89
imp 33649 89
imp 33640 33650
imp 33651 89
mp 3813 6095 6095
intro 33653
intro 33654
mp 3815 33623 33655
intro 33656
dne 33657
subst 3699 17 1 33658 6945
subst 33652 1 17 33659 6095
subst 33247 5 117 33630 33660
mp 32722 33225 33661
intro 33662
mp 32222 6095 6095
intro 33664
intro 33665
mp 32224 6095 33666
intro 33667
dne 33668
mp 32222 33663 33669
intro 33670
mp 32203 6095 6095
intro 33672
intro 33673
mp 32224 6095 33674
intro 33675
dne 33676
mp 32203 33671 33677
intro 33678
mp 32225 6095 6095
intro 33680
intro 33681
mp 32227 6095 33682
intro 33683
dne 33684
mp 32225 33679 33685
intro 33686
mp 27764 6095 6095
intro 33688
intro 33689
mp 32227 6095 33690
intro 33691
dne 33692
mp 27764 33687 33693
intro 33694
mp 32228 33695 6095
mp 32705 6095 33696
intro 33697
gen 33698
mp 32230 6095 33699
intro 33700
dne 33701
mp 32702 6095 33702
intro 33703
gen 33704
mp 32233 32699 33705
intro 33706
dne 33707
intro 33708
mp 32112 6095 6095
intro 33710
intro 33711
mp 32114 6095 33712
intro 33713
dne 33714
mp 32112 33709 33715
intro 33716
mp 32093 6095 6095
intro 33718
intro 33719
mp 32114 6095 33720
intro 33721
dne 33722
mp 32093 33717 33723
intro 33724
mp 32115 6095 6095
intro 33726
intro 33727
mp 32117 6095 33728
intro 33729
dne 33730
mp 32115 33725 33731
intro 33732
mp 32117 6095 29122
intro 33734
dne 33735
mp 27407 33733 33736
intro 33737
mp 32118 33738 6095
mp 32196 6095 33739
intro 33740
gen 33741
mp 32120 6095 33742
intro 33743
dne 33744
mp 32193 6095 33745
intro 33746
gen 33747
mp 32123 32190 33748
intro 33749
dne 33750
intro 33751
intro 33752
gen 33753
gen 33754
gen 33755
gen 33756
intro 33757
gen 33758
mp 31712 32082 33759
gen 33760
gen 33761
gen 33762
mp 5080 31656 33763
intro 33764
+ 245 5013
= 33766 5039
imp 33767 89
all 33768
imp 33769 89
imp 33770 89
all 33771
imp 33772 89
+ 417 27422
+ 17 27424
= 33774 33775
imp 33776 89
all 33777
imp 33778 89
imp 33779 89
all 33780
imp 33781 89
imp 23133 22307
imp 32090 33783
imp 33782 33784
+ 117 27632
+ 17 27634
= 33786 33787
imp 33788 89
all 33789
imp 33790 89
imp 33791 89
all 33792
imp 33793 89
imp 23311 109
imp 2262 33795
imp 33794 33796
all 33797
spec 4989 399 6095
spec 33798 117 33799
spec 33785 5 33800
+ 5012 5015
= 33766 33802
imp 33803 89
all 33804
imp 33805 89
imp 33806 89
all 33807
imp 33808 89
* 845 399
* 10143 424
+ 33810 33811
+ 33812 27424
= 33774 33813
imp 33814 89
all 33815
imp 33816 89
imp 33817 89
all 33818
imp 33819 89
+ 33812 27422
= 33821 33775
imp 33822 89
all 33823
imp 33824 89
imp 33825 89
all 33826
imp 33827 89
imp 33828 33782
imp 33820 33829
+ 424 27632
+ 117 27634
= 33831 33832
imp 33833 89
all 33834
imp 33835 89
imp 33836 89
all 33837
imp 33838 89
= 33831 33787
imp 33840 89
all 33841
imp 33842 89
imp 33843 89
all 33844
imp 33845 89
imp 33794 33846
imp 33839 33847
all 33848
+ 132 3619
= 33850 3622
imp 33851 89
all 33852
imp 33853 89
imp 33854 89
all 33855
imp 33856 89
+ 117 3619
= 33858 3634
imp 33859 89
all 33860
imp 33861 89
imp 33862 89
all 33863
imp 33864 89
= 33850 3634
imp 33866 89
all 33867
imp 33868 89
imp 33869 89
all 33870
imp 33871 89
imp 33865 33872
imp 33857 33873
all 33874
all 33875
spec 4723 399 6095
spec 33876 117 33877
spec 33849 3860 33878
spec 33830 5 33879
+ 17 27422
= 33881 33813
imp 33882 89
all 33883
imp 33884 89
imp 33885 89
all 33886
imp 33887 89
imp 33828 33888
+ 17 27632
= 33890 33832
imp 33891 89
all 33892
imp 33893 89
imp 33894 89
all 33895
imp 33896 89
imp 33794 33897
all 33898
spec 3759 399 6095
spec 33899 3860 33900
spec 33889 117 33901
mp 5023 6095 6095
intro 33903
intro 33904
mp 5037 6095 33905
intro 33906
dne 33907
mp 5023 33902 33908
mp 33809 33880 33909
mp 5046 6095 6095
intro 33911
intro 33912
mp 5056 6095 33913
intro 33914
dne 33915
mp 5046 33910 33916
mp 33773 33801 33917
mp 4994 6095 6095
intro 33919
intro 33920
mp 5000 6095 33921
intro 33922
dne 33923
mp 4994 33918 33924
mp 2514 6095 6095
intro 33926
intro 33927
mp 5007 6095 33928
intro 33929
dne 33930
mp 2514 33925 33931
mp 3812 6095 33932
+ 132 5013
= 33934 5047
imp 33935 89
all 33936
imp 33937 89
imp 33938 89
all 33939
imp 33940 89
+ 245 27422
= 33942 33775
imp 33943 89
all 33944
imp 33945 89
imp 33946 89
all 33947
imp 33948 89
imp 23133 23762
imp 27411 33950
imp 33949 33951
spec 33798 17 33799
spec 33952 1 33953
+ 5026 5015
= 33934 33955
imp 33956 89
all 33957
imp 33958 89
imp 33959 89
all 33960
imp 33961 89
+ 27024 28339
+ 33963 27424
= 33942 33964
imp 33965 89
all 33966
imp 33967 89
imp 33968 89
all 33969
imp 33970 89
+ 33963 27422
= 33972 33775
imp 33973 89
all 33974
imp 33975 89
imp 33976 89
all 33977
imp 33978 89
imp 33979 33949
imp 33971 33980
+ 417 27632
= 33982 33832
imp 33983 89
all 33984
imp 33985 89
imp 33986 89
all 33987
imp 33988 89
= 33982 33787
imp 33990 89
all 33991
imp 33992 89
imp 33993 89
all 33994
imp 33995 89
imp 33794 33996
imp 33989 33997
all 33998
spec 33876 17 33877
spec 33999 3874 34000
spec 33981 1 34001
= 33881 33964
imp 34003 89
all 34004
imp 34005 89
imp 34006 89
all 34007
imp 34008 89
imp 33979 34009
spec 33899 3874 33900
spec 34010 17 34011
mp 5035 6095 6095
intro 34013
intro 34014
mp 5037 6095 34015
intro 34016
dne 34017
mp 5035 34012 34018
mp 33962 34002 34019
mp 5054 6095 6095
intro 34021
intro 34022
mp 5056 6095 34023
intro 34024
dne 34025
mp 5054 34020 34026
mp 33941 33954 34027
mp 4998 6095 6095
intro 34029
intro 34030
mp 5000 6095 34031
intro 34032
dne 34033
mp 4998 34028 34034
mp 5005 6095 6095
intro 34036
intro 34037
mp 5007 6095 34038
intro 34039
dne 34040
mp 5005 34035 34041
mp 3813 33933 34042
intro 34043
intro 34044
intro 34045
intro 34046
intro 34047
gen 34048
gen 34049
gen 34050
gen 34051
gen 34052
gen 34053
gen 34054
gen 34055
gen 34056
mp 5070 33765 34057
intro 34058
imp 1666 3813
imp 126 34060
spec 219 5 6095
spec 34061 1 34062
+ 5 132
= 416 34064
imp 34065 89
all 34066
imp 34067 89
imp 34068 126
imp 4718 34069
+ 5 245
= 174 34071
imp 34072 89
all 34073
imp 34074 89
imp 34075 113
imp 5302 34076
all 34077
spec 4983 17 6095
spec 34078 5 34079
spec 34070 1 34080
mp 3747 34081 6095
= 118 4975
imp 34083 89
all 34084
imp 34085 89
= 416 5
imp 34087 89
all 34088
imp 34089 89
imp 1910 34090
imp 3476 34091
= 244 17
imp 34093 89
all 34094
imp 34095 89
= 244 5
imp 34097 89
all 34098
imp 34099 89
imp 113 34100
imp 34096 34101
all 34102
spec 130 6 6095
spec 34103 17 34104
spec 34092 42 34105
mp 2012 34106 6095
spec 34084 1 6095
mp 18286 34108 18343
intro 34109
mp 34086 34107 34110
mp 4979 34082 34111
mp 113 34063 34112
= 7 4926
imp 34114 89
all 34115
imp 34116 89
= 174 34064
imp 34118 89
all 34119
imp 34120 89
imp 34121 113
imp 4711 34122
spec 34078 1 34079
spec 34123 5 34124
+ 17 4692
+ 132 4694
= 34126 34127
imp 34128 89
all 34129
imp 34130 89
imp 34131 89
all 34132
imp 34133 89
imp 4718 34134
+ 17 5283
+ 117 5285
= 34136 34137
imp 34138 89
all 34139
imp 34140 89
imp 34141 89
all 34142
imp 34143 89
imp 5302 34144
all 34145
spec 3759 17 6095
spec 34146 5 34147
spec 34135 1 34148
mp 3747 34149 6095
mp 3756 34125 34150
= 118 4926
imp 34152 89
all 34153
imp 34154 89
= 174 132
imp 34156 89
all 34157
imp 34158 89
imp 1910 191
imp 34159 34160
imp 113 34090
imp 2345 34162
all 34163
spec 130 198 6095
spec 34164 17 34165
spec 34161 18192 34166
mp 1789 34167 6095
= 18 18192
spec 34153 5 6095
spec 18341 5 18342
mp 34169 34170 34171
intro 34172
mp 34155 34168 34173
mp 34117 34151 34174
mp 209 34113 34175
intro 34176
intro 34177
intro 34178
gen 34179
gen 34180
gen 34181
mp 4990 34059 34182
intro 34183
= 174 17
imp 34185 89
all 34186
imp 34187 89
spec 186 5 6095
+ 4975 1
= 34190 17
imp 34191 89
all 34192
imp 34193 89
= 416 4924
imp 34195 89
all 34196
imp 34197 89
= 18326 5
imp 34199 89
all 34200
imp 34201 89
imp 34202 34090
imp 34198 34203
spec 34103 42 34104
spec 34204 5 34205
mp 4979 34206 6095
imp 191 34202
imp 4711 34208
+ 20351 1
= 34210 5
imp 34211 89
all 34212
imp 34213 89
imp 191 34214
imp 5302 34215
all 34216
spec 4973 17 6095
spec 34217 1 34218
spec 34209 5 34219
mp 3756 34220 34150
imp 1674 1789
spec 241 5 6095
spec 34222 1 34223
mp 205 34224 6095
mp 239 34221 34225
mp 34194 34207 34226
mp 34188 34189 34227
intro 34228
dne 34229
intro 34230
intro 34231
gen 34232
gen 34233
gen 34234
mp 4984 34184 34235
intro 34236
= 25 173
imp 34238 89
all 34239
imp 34240 89
= 118 266
imp 34242 89
all 34243
imp 34244 89
imp 34090 126
imp 34245 34246
= 133 17
imp 34248 89
all 34249
imp 34250 89
imp 113 1910
imp 34251 34252
all 34253
spec 130 5 6095
spec 34254 6 34255
spec 34247 1 34256
spec 107 5 6095
mp 34241 34257 34258
mp 191 34259 6095
= 18243 17
imp 34261 89
all 34262
imp 34263 89
= 164 17
imp 34265 89
all 34266
imp 34267 89
= 18243 140
imp 34269 89
all 34270
imp 34271 89
+ 132 245
+ 34273 1
= 34274 138
imp 34275 89
all 34276
imp 34277 89
= 139 5
imp 34279 89
all 34280
imp 34281 89
= 34274 5
imp 34283 89
all 34284
imp 34285 89
imp 34282 34286
imp 34278 34287
+ 245 417
+ 34289 1
= 34290 17
imp 34291 89
all 34292
imp 34293 89
= 34290 5
imp 34295 89
all 34296
imp 34297 89
imp 113 34298
imp 34294 34299
all 34300
spec 130 4926 6095
spec 34301 25 34302
spec 34288 5 34303
= 118 117
imp 34305 89
all 34306
imp 34307 89
= 133 132
imp 34309 89
all 34310
imp 34311 89
= 5104 5
imp 34313 89
all 34314
imp 34315 89
= 34274 18245
imp 34317 89
all 34318
imp 34319 89
imp 34316 34320
imp 34312 34321
= 5104 245
imp 34323 89
all 34324
imp 34325 89
+ 15347 1
= 34327 1826
imp 34328 89
all 34329
imp 34330 89
imp 113 34331
imp 34326 34332
all 34333
= 611 117
imp 34335 89
all 34336
imp 34337 89
+ 12143 1
= 34339 140
imp 34340 89
all 34341
imp 34342 89
imp 113 34343
imp 34338 34344
all 34345
all 34346
spec 149 17 6095
spec 34347 17 34348
spec 34334 117 34349
spec 34322 1 34350
spec 97 17 6095
mp 34308 34351 34352
= 3739 5
imp 34354 89
all 34355
imp 34356 89
= 4694 5
imp 34358 89
all 34359
imp 34360 89
imp 197 34316
imp 34361 34362
spec 4888 117 6095
spec 34363 1 34364
+ 138 4694
= 4693 34366
imp 34367 89
all 34368
imp 34369 89
imp 34370 89
all 34371
imp 34372 89
imp 34373 34357
imp 34357 34373
imp 34375 89
imp 34374 34376
+ 15347 5285
= 5284 34378
imp 34379 89
all 34380
imp 34381 89
imp 34382 89
all 34383
imp 34384 89
imp 34385 34361
imp 34361 34385
imp 34387 89
imp 34386 34388
imp 34389 89
+ 117 29169
+ 4948 29171
= 34391 34392
imp 34393 89
all 34394
imp 34395 89
imp 34396 89
all 34397
imp 34398 89
= 5285 5
imp 34400 89
all 34401
imp 34402 89
imp 34399 34403
imp 34403 34399
imp 34405 89
imp 34404 34406
imp 34407 89
all 34408
spec 4963 117 6095
spec 34409 17 34410
spec 34390 1 34411
mp 34374 6095 6095
intro 34413
intro 34414
mp 34377 34412 34415
intro 34416
dne 34417
= 5284 5295
imp 34419 89
all 34420
imp 34421 89
imp 34422 89
all 34423
imp 34424 89
= 1 140
refl 25
law 34427
subst 34426 25 5 6095 34428
subst 34425 5 25 34429 6095
mp 34373 34418 34430
mp 34357 34365 34431
mp 197 34432 6095
mp 1910 34353 34433
mp 34272 34304 34434
= 140 1
imp 34436 34282
spec 115 25 6095
spec 34437 5 34438
mp 110 34439 6095
mp 34268 34435 34440
intro 34441
imp 34100 23763
spec 194 17 6095
spec 34443 5 34444
mp 2345 34445 6095
+ 17 0
+ 117 0
= 34448 1
= 34448 118
subst 6844 1 0 6095 6852
refl 34447
law 34452
subst 34450 0 1 34451 34453
subst 34449 25 5 6095 34454
= 1 34448
add0 17
law 34457
subst 34456 34447 17 34458 34453
subst 23762 34447 5 34455 34459
mp 37 34446 34460
intro 34461
mp 197 34442 34462
mp 34264 6095 34463
intro 34464
gen 34465
mp 112 34260 34466
intro 34467
dne 34468
intro 34469
intro 34470
gen 34471
gen 34472
gen 34473
mp 4974 34237 34474
intro 34475
+ 0 3739
= 3748 34477
imp 34478 89
all 34479
imp 34480 89
imp 34481 89
all 34482
imp 34483 89
+ 0 4694
= 34126 34485
imp 34486 89
all 34487
imp 34488 89
imp 34489 89
all 34490
imp 34491 89
imp 34492 34357
spec 4922 17 6095
spec 34493 1 34494
+ 4948 3737
+ 34448 3739
= 34496 34497
imp 34498 89
all 34499
imp 34500 89
imp 34501 89
all 34502
imp 34503 89
+ 4926 4692
+ 34447 4694
= 34505 34506
imp 34507 89
all 34508
imp 34509 89
imp 34510 89
all 34511
imp 34512 89
= 4703 34485
imp 34514 89
all 34515
imp 34516 89
imp 34517 89
all 34518
imp 34519 89
imp 34513 34520
+ 4924 5283
+ 4926 5285
= 34522 34523
imp 34524 89
all 34525
imp 34526 89
imp 34527 89
all 34528
imp 34529 89
= 29418 34137
imp 34531 89
all 34532
imp 34533 89
imp 34534 89
all 34535
imp 34536 89
imp 34530 34537
all 34538
imp 30479 29320
all 34540
all 34541
spec 4938 17 6095
spec 34542 1 34543
spec 34539 0 34544
spec 34521 5 34545
+ 3146 4692
= 34547 4704
imp 34548 89
all 34549
imp 34550 89
imp 34551 89
all 34552
imp 34553 89
= 1 34447
refl 21638
law 34556
subst 34555 21638 5 21640 34557
spec 34135 8 34148
mp 4956 34559 6095
subst 34134 8 8 10760 34560
subst 34554 5 21638 34558 34561
mp 34504 34546 34562
mp 34484 34495 34563
intro 34564
mp 4957 6095 34565
= 34496 3749
imp 34567 89
all 34568
imp 34569 89
imp 34570 89
all 34571
imp 34572 89
+ 3146 4694
= 34126 34574
imp 34575 89
all 34576
imp 34577 89
imp 34578 89
all 34579
imp 34580 89
imp 34554 34581
spec 34146 8 34147
spec 34582 5 34583
+ 132 0
+ 34585 4694
= 34126 34586
imp 34587 89
all 34588
imp 34589 89
imp 34590 89
all 34591
imp 34592 89
imp 34520 34513
imp 34537 34530
all 34595
all 30480
all 34597
spec 4943 17 6095
spec 34598 1 34599
spec 34596 0 34600
spec 34594 5 34601
imp 34357 34492
spec 4946 17 6095
spec 34603 1 34604
mp 4902 34605 6095
mp 34484 34602 34606
subst 34593 8 8 10760 34607
subst 34554 21638 5 21640 34608
mp 34573 34584 34609
intro 34610
mp 4958 34566 34611
intro 34612
gen 34613
gen 34614
gen 34615
mp 4964 34476 34616
intro 34617
= 3738 34477
imp 34619 89
all 34620
imp 34621 89
imp 34622 89
all 34623
imp 34624 89
* 117 0
+ 17 34626
= 34627 4913
imp 34628 89
all 34629
imp 34630 89
spec 34623 0 6095
* 17 0
+ 5 34633
+ 0 70
= 34634 34635
spec 34629 1 6095
= 34627 1
+ 0 153
= 1 34639
= 34639 1
+ 0 26045
spec 3 26045 6095
= 34639 2
refl 34635
law 34645
subst 34644 70 26045 26936 34646
subst 34641 34642 26045 34643 34647
subst 34640 34635 26045 34648 34646
subst 22308 26045 34635 34649 26936
= 1 153
subst 34651 70 5 6095 22377
subst 3813 70 34635 34650 34652
= 34627 25
mul0 17
law 34655
refl 34634
law 34657
subst 34654 34633 0 34656 34658
subst 34638 21638 5 21640 34659
subst 34638 5 34635 34653 34660
mp 34636 34637 34661
intro 34662
mp 34631 34632 34663
intro 34664
mp 34625 6095 34665
intro 34666
gen 34667
mp 4884 6095 34668
intro 34669
dne 34670
intro 34671
gen 34672
gen 34673
mp 4947 34618 34674
intro 34675
+ 30626 5283
+ 18191 5285
= 34677 34678
imp 34679 89
all 34680
imp 34681 89
imp 34682 89
all 34683
imp 34684 89
+ 132 417
+ 34686 29169
+ 34273 29171
= 34687 34688
imp 34689 89
all 34690
imp 34691 89
imp 34692 89
all 34693
imp 34694 89
= 30649 34678
imp 34696 89
all 34697
imp 34698 89
spec 34693 5 6095
spec 34697 1 6095
= 30649 1
+ 17 4693
+ 117 29414
= 34704 1
+ 17 4695
+ 117 29418
= 34707 1
= 1 30555
= 30555 1
subst 34710 30536 30533 30554 30559
subst 34709 4927 30533 34711 30558
= 34707 118
refl 34706
law 34714
subst 34713 4695 29489 29544 34715
subst 34708 30539 30533 30544 34716
subst 34708 30533 4927 34712 34717
= 34704 118
refl 34703
law 34720
subst 34719 4693 4695 6095 34721
subst 34705 34706 4927 34718 34722
= 1 34704
subst 34719 4693 29559 29615 34721
subst 34705 30629 30599 30634 34725
subst 34724 34703 30599 34726 34721
subst 34702 30625 30599 30648 30653
subst 34702 30599 34703 34727 34728
subst 34702 34703 4927 34723 34729
mp 4928 34701 34730
intro 34731
mp 34699 34700 34732
intro 34733
mp 34695 6095 34734
intro 34735
gen 34736
mp 4698 6095 34737
intro 34738
dne 34739
mp 34685 6095 34740
intro 34741
gen 34742
mp 4701 6095 34743
intro 34744
dne 34745
intro 34746
gen 34747
gen 34748
gen 34749
gen 34750
mp 4944 34676 34751
intro 34752
= 29414 5286
imp 34754 89
all 34755
imp 34756 89
spec 29261 5 6095
spec 34755 1 6095
= 34703 34706
+ 1 29414
+ 1 29418
= 34761 34762
= 29414 29418
imp 34763 34764
+ 417 4848
+ 1 34766
= 34767 13
= 34766 5
imp 34768 34769
all 34770
spec 46 4693 6095
spec 34771 4695 34772
spec 34765 17 34773
= 1 34707
subst 34775 34706 30533 34717 34715
subst 34710 30533 34706 34776 34711
subst 34702 4927 34706 34777 6095
= 1 30649
subst 34779 4925 30599 34728 30652
subst 34705 30599 4925 34780 34726
subst 34705 4925 34706 34778 34781
mp 34760 34774 34782
mp 4696 34759 34783
intro 34784
mp 34757 34758 34785
intro 34786
mp 29263 6095 34787
intro 34788
gen 34789
mp 4930 6095 34790
intro 34791
dne 34792
mp 5293 6095 34793
intro 34794
gen 34795
mp 4933 6095 34796
intro 34797
dne 34798
intro 34799
gen 34800
gen 34801
gen 34802
gen 34803
mp 4939 34753 34804
intro 34805
= 3739 117
imp 34807 89
all 34808
imp 34809 89
+ 117 151
= 3739 34811
imp 34812 89
all 34813
imp 34814 89
= 3739 151
imp 34816 89
all 34817
imp 34818 89
= 4694 18245
imp 34820 89
all 34821
imp 34822 89
= 4694 132
imp 34824 89
all 34825
imp 34826 89
imp 34823 34827
imp 34361 34828
= 5285 18
imp 34830 89
all 34831
imp 34832 89
= 5285 17
imp 34834 89
all 34835
imp 34836 89
imp 34833 34837
imp 34403 34838
all 34839
spec 4911 117 6095
spec 34840 17 34841
spec 34829 153 34842
= 153 153
spec 34817 5 6095
refl 153
law 34846
mp 34844 34845 34847
intro 34848
mp 34819 34843 34849
= 1640 2770
spec 34813 1 6095
= 3737 1
= 1 34811
refl 2770
law 34855
subst 34854 2770 4913 6095 34856
+ 0 3737
= 1 34858
= 34858 1
+ 0 13126
spec 3 13126 6095
= 34858 2
spec 29713 1 29714
refl 4913
law 34865
subst 34863 1640 13126 34864 34866
subst 34860 34861 13126 34862 34867
subst 34859 4913 13126 34868 34866
subst 34853 13126 4913 34869 34864
subst 34853 4913 2770 34857 34870
mp 34851 34852 34871
intro 34872
mp 34815 34850 34873
mp 34810 6095 34874
intro 34875
gen 34876
mp 4916 6095 34877
intro 34878
dne 34879
mp 1644 6095 34880
intro 34881
gen 34882
mp 4919 6095 34883
intro 34884
dne 34885
intro 34886
gen 34887
gen 34888
mp 4923 34806 34889
intro 34890
= 1640 18192
imp 34892 89
all 34893
imp 34894 89
= 3739 17
imp 34896 89
all 34897
imp 34898 89
= 3739 18
imp 34900 89
all 34901
imp 34902 89
imp 34903 34357
imp 34899 34904
= 4694 17
imp 34906 89
all 34907
imp 34908 89
= 4694 18
imp 34910 89
all 34911
imp 34912 89
imp 34913 34361
imp 34909 34914
all 34915
spec 4906 17 6095
spec 34916 1 34917
spec 34905 5 34918
mp 4902 34919 6095
subst 34357 8 13 18288 6095
mp 34895 34920 34921
intro 34922
intro 34923
gen 34924
gen 34925
gen 34926
mp 4912 34891 34927
intro 34928
= 3739 4948
imp 34930 89
all 34931
= 4694 117
imp 34933 89
all 34934
imp 34935 89
+ 3146 1
= 34937 132
imp 34938 89
all 34939
imp 34940 89
subst 3699 17 0 6095 6945
spec 92 132 6095
subst 34403 0 17 34942 34943
intro 34944
= 118 0
imp 34946 89
all 34947
imp 34948 89
spec 4893 17 6095
+ 0 132
= 18243 34951
imp 34952 89
all 34953
imp 34954 89
+ 0 5
= 18246 34956
imp 34957 89
all 34958
imp 34959 89
= 133 0
imp 34961 89
all 34962
imp 34963 89
imp 34960 34964
+ 1826 1
= 34966 18
imp 34967 89
all 34968
imp 34969 89
= 5104 17
imp 34971 89
all 34972
imp 34973 89
imp 34970 34974
all 34975
spec 171 17 6095
spec 34976 0 34977
spec 34965 117 34978
= 34937 34951
imp 34980 89
all 34981
imp 34982 89
= 18243 3146
imp 34984 89
all 34985
imp 34986 89
= 34274 3402
imp 34988 89
all 34989
imp 34990 89
+ 3402 1
= 34992 5
imp 34993 89
all 34994
imp 34995 89
imp 34996 34286
imp 34991 34997
spec 34301 4948 34302
spec 34998 2509 34999
= 4926 4948
= 18191 1
imp 35002 34286
spec 115 4926 6095
spec 35003 4948 35004
= 1 3146
refl 4948
law 35007
subst 35006 4948 4926 13047 35008
mp 35001 35005 35009
mp 34987 35000 35010
= 133 34951
imp 35012 89
all 35013
imp 35014 89
= 34992 245
imp 35016 89
all 35017
imp 35018 89
imp 34316 34996
imp 35019 35020
+ 417 245
+ 35022 1
= 35023 17
imp 35024 89
all 35025
imp 35026 89
= 35023 5
imp 35028 89
all 35029
imp 35030 89
imp 113 35031
imp 35027 35032
all 35033
spec 130 4948 6095
spec 35034 117 35035
spec 35021 2509 35036
mp 34941 35037 6095
= 117 2509
imp 22307 34316
spec 115 117 6095
spec 35040 2509 35041
= 1 34951
spec 3 117 6095
refl 2509
law 35045
subst 35043 2509 117 35044 35046
mp 35039 35042 35047
mp 35015 35038 35048
mp 34983 35011 35049
mp 34955 34979 35050
mp 34949 34950 35051
mp 609 34945 35052
intro 35053
+ 4692 1
= 35055 132
imp 35056 89
all 35057
imp 35058 89
= 34937 4692
imp 35060 89
all 35061
imp 35062 89
= 34992 21577
imp 35064 89
all 35065
imp 35066 89
+ 21577 1
= 35068 5
imp 35069 89
all 35070
imp 35071 89
imp 35072 34996
imp 35067 35073
spec 35034 3739 35035
spec 35074 117 35075
= 4948 3739
imp 23601 34996
spec 115 4948 6095
spec 35078 3739 35079
= 1 4692
refl 3739
law 35082
subst 35081 3739 4948 6095 35083
mp 35077 35080 35084
mp 35063 35076 35085
+ 21555 1
= 35087 132
imp 35088 89
all 35089
imp 35090 89
= 35055 21555
imp 35092 89
all 35093
imp 35094 89
= 35068 21575
imp 35096 89
all 35097
imp 35098 89
+ 21575 1
= 35100 5
imp 35101 89
all 35102
imp 35103 89
imp 35104 35072
imp 35099 35105
+ 4848 1
= 35107 17
imp 35108 89
all 35109
imp 35110 89
= 35107 5
imp 35112 89
all 35113
imp 35114 89
imp 113 35115
imp 35111 35116
all 35117
spec 130 3739 6095
spec 35118 3737 35119
spec 35106 117 35120
= 611 417
imp 35122 89
all 35123
imp 35124 89
= 35068 5283
imp 35126 89
all 35127
imp 35128 89
imp 113 35129
imp 35125 35130
= 1163 424
imp 35132 89
all 35133
imp 35134 89
+ 29282 1
= 35136 29169
imp 35137 89
all 35138
imp 35139 89
imp 113 35140
imp 35135 35141
all 35142
= 10239 117
imp 35144 89
all 35145
imp 35146 89
+ 4849 1
= 35148 153
imp 35149 89
all 35150
imp 35151 89
imp 113 35152
imp 35147 35153
all 35154
all 35155
spec 162 132 6095
spec 35156 132 35157
spec 35143 1 35158
spec 35131 5 35159
spec 97 132 6095
mp 34326 35160 35161
imp 1674 1666
spec 211 5 6095
spec 35163 1 35164
mp 205 35165 6095
mp 209 35162 35166
mp 35095 35121 35167
= 3737 117
= 21555 1
imp 35170 35104
spec 115 3737 6095
spec 35171 117 35172
mp 35169 35173 6095
mp 35091 35168 35174
mp 35059 35086 35175
mp 34941 35054 35176
mp 34936 6095 35177
intro 35178
= 5285 132
imp 35180 89
all 35181
imp 35182 89
spec 35181 1 6095
= 34127 3146
= 30560 13044
= 5283 132
imp 35186 35187
+ 1 29282
= 35189 13
= 29282 5
imp 35190 35191
all 35192
spec 46 4694 6095
spec 35193 117 35194
spec 35188 132 35195
= 5284 1
+ 21555 4694
+ 21575 5283
= 35199 1
* 245 25
* 417 140
= 35202 1
= 35202 5285
refl 35201
law 35205
subst 35204 25 5 6095 35206
subst 35203 4692 3146 6095 35207
= 1 35202
* 417 118
+ 21575 5285
= 35210 35211
* 424 8
+ 29169 29171
= 35213 35214
all 35215
spec 74 245 6095
spec 35216 17 35217
spec 35212 1 35218
subst 35209 35201 35198 35219 35206
subst 35200 35201 3146 35208 35220
= 5284 30560
= 1 21575
refl 21555
law 35224
subst 35223 21555 132 6095 35225
refl 34127
law 35227
subst 35222 132 21555 35226 35228
subst 35197 35198 3146 35221 35229
mp 35185 35196 35230
mp 34933 35184 35231
intro 35232
mp 35183 6095 35233
intro 35234
gen 35235
mp 112 6095 35236
intro 35237
dne 35238
mp 34936 6095 35239
intro 35240
mp 205 35179 35241
intro 35242
dne 35243
mp 34936 6095 35244
intro 35245
gen 35246
mp 34932 6095 35247
intro 35248
dne 35249
mp 34899 6095 35250
intro 35251
gen 35252
mp 1643 6095 35253
intro 35254
dne 35255
intro 35256
intro 35257
gen 35258
gen 35259
gen 35260
mp 4907 34929 35261
intro 35262
spec 219 1 6095
spec 218 0 35264
mp 4892 35265 6095
spec 102 1 6095
mp 102 35266 35267
intro 35268
gen 35269
mp 4894 35263 35270
intro 35271
+ 153 1
= 35273 17
imp 35274 89
all 35275
imp 35276 89
= 118 153
imp 35278 89
all 35279
imp 35280 89
= 133 151
imp 35282 89
all 35283
imp 35284 89
= 152 5
imp 35286 89
all 35287
imp 35288 89
imp 35289 1910
imp 35285 35290
imp 113 34316
imp 34974 35292
all 35293
spec 130 17 6095
spec 35294 70 35295
spec 35291 5 35296
= 133 3737
imp 35298 89
all 35299
imp 35300 89
imp 1631 35301
spec 1661 17 6095
spec 35302 1 35303
imp 15856 89
imp 35305 1631
imp 102 35306
spec 215 0 6095
spec 35307 1 35308
mp 102 35309 35267
refl 0
law 35311
subst 196 0 1 6095 35312
mp 196 6095 35313
intro 35314
mp 35305 35310 35315
mp 1631 35304 35316
mp 35281 35297 35317
imp 22308 35289
spec 115 70 6095
spec 35319 5 35320
mp 4882 35321 6095
mp 35277 35318 35322
intro 35323
= 153 1640
subst 35325 1 0 6095 22377
subst 22308 34633 0 34656 35326
subst 3813 70 0 35327 34652
mp 2384 6095 35328
intro 35329
mp 197 35324 35330
mp 122 6095 35331
intro 35332
gen 35333
mp 4884 6095 35334
intro 35335
dne 35336
intro 35337
intro 35338
gen 35339
gen 35340
mp 4889 35272 35341
intro 35342
imp 786 27504
all 35344
all 35345
all 35346
all 35347
all 35348
imp 35349 880
imp 35350 89
imp 35351 89
imp 393 35352
imp 35353 89
imp 35354 89
imp 377 35355
imp 35356 89
imp 35357 89
all 35358
imp 35359 89
imp 35360 89
all 35361
imp 35362 89
imp 35363 89
all 35364
imp 35365 89
imp 35366 89
all 35367
imp 35368 89
= 394 406
imp 35370 89
all 35371
imp 35372 89
imp 4994 89
imp 35373 35374
imp 35375 89
* 5010 17
+ 27433 35377
+ 35378 5013
+ 417 5015
= 35379 35380
imp 35381 89
all 35382
imp 35383 89
imp 35384 89
all 35385
imp 35386 89
* 406 17
+ 4836 35388
+ 35389 5013
= 35390 5016
imp 35391 89
all 35392
imp 35393 89
imp 35394 89
all 35395
imp 35396 89
imp 35397 89
imp 35387 35398
imp 35399 89
imp 35400 89
imp 35376 35401
imp 35402 89
imp 35403 89
imp 35369 35404
imp 35405 89
imp 35406 89
all 35407
imp 35408 89
imp 35409 89
all 35410
imp 35411 89
imp 32123 89
= 524 602
imp 35414 89
all 35415
imp 35416 89
imp 35417 89
imp 32162 35418
imp 35419 89
+ 424 27634
= 27645 35421
imp 35422 89
all 35423
imp 35424 89
imp 35425 89
all 35426
imp 35427 89
imp 35428 89
imp 32172 35429
imp 35430 89
imp 35431 89
imp 35420 35432
imp 35433 89
imp 35434 89
imp 27617 35435
imp 35436 89
imp 35437 89
all 35438
imp 35439 89
imp 35440 89
all 35441
imp 35442 89
= 27779 32723
imp 35444 89
all 35445
imp 35446 89
imp 35447 89
all 35448
imp 35449 89
= 27790 32731
imp 35451 89
all 35452
imp 35453 89
imp 35454 89
all 35455
imp 35456 89
imp 35457 89
imp 35450 35458
imp 35459 89
imp 35460 89
imp 32752 35461
imp 35462 89
imp 35463 89
imp 27764 35464
imp 35465 89
imp 35466 89
all 35467
imp 35468 89
imp 35469 89
all 35470
imp 35471 89
* 1156 132
s 35473
= 7 35474
imp 35475 89
all 35476
imp 35477 89
* 1 35474
+ 35479 5
= 245 35480
imp 35481 89
all 35482
imp 35483 89
imp 35484 89
imp 35478 35485
imp 35486 89
imp 35487 89
all 35488
= 7 1747
imp 35490 89
all 35491
imp 35492 89
* 1 1747
+ 35494 5
= 417 35495
imp 35496 89
all 35497
imp 35498 89
imp 35499 89
imp 35493 35500
imp 35501 89
imp 35502 89
all 35503
imp 35504 89
= 424 305
imp 35506 89
all 35507
imp 35508 89
imp 35509 89
imp 303 35510
imp 35511 89
imp 35512 89
all 35513
imp 35514 89
all 35515
spec 1706 117 6095
spec 35516 17 35517
spec 35505 417 35518
= 27927 32771
imp 35520 89
all 35521
imp 35522 89
imp 35523 89
all 35524
imp 35525 89
= 27939 32782
imp 35527 89
all 35528
imp 35529 89
imp 35530 89
all 35531
imp 35532 89
imp 35533 89
imp 35526 35534
imp 35535 89
imp 35536 89
imp 32763 35537
imp 35538 89
imp 35539 89
imp 28657 35540
imp 35541 89
imp 35542 89
all 35543
imp 35544 89
imp 35545 89
all 35546
imp 35547 89
= 7 3957
imp 35549 89
all 35550
imp 35551 89
+ 3962 5
= 132 35553
imp 35554 89
all 35555
imp 35556 89
imp 35557 89
imp 35552 35558
imp 35559 89
imp 35560 89
all 35561
imp 2019 89
all 35563
imp 35564 89
= 417 305
imp 35566 89
all 35567
imp 35568 89
imp 35569 89
imp 303 35570
imp 35571 89
imp 35572 89
all 35573
imp 35574 89
all 35575
spec 1706 17 6095
spec 35576 5 35577
spec 35565 424 35578
= 32387 32832
imp 35580 89
all 35581
imp 35582 89
imp 35583 89
all 35584
imp 35585 89
= 32396 32844
imp 35587 89
all 35588
imp 35589 89
imp 35590 89
all 35591
imp 35592 89
imp 35593 89
imp 35586 35594
imp 35595 89
imp 35596 89
imp 32827 35597
imp 35598 89
imp 35599 89
imp 28768 35600
imp 35601 89
imp 35602 89
all 35603
imp 35604 89
imp 35605 89
all 35606
imp 35607 89
= 33633 32771
imp 35609 89
all 35610
imp 35611 89
imp 35612 89
all 35613
imp 35614 89
= 33642 32782
imp 35616 89
all 35617
imp 35618 89
imp 35619 89
all 35620
imp 35621 89
imp 35622 89
imp 35615 35623
imp 35624 89
imp 35625 89
imp 32763 35626
imp 35627 89
imp 35628 89
imp 33378 35629
imp 35630 89
imp 35631 89
all 35632
imp 35633 89
spec 35606 5 6095
spec 35632 1 6095
= 406 370
imp 35637 89
all 35638
imp 35639 89
imp 35640 89
imp 368 35641
imp 35642 89
= 465 408
imp 35644 89
all 35645
imp 35646 89
imp 35647 89
imp 405 35648
imp 35649 89
= 465 442
imp 35651 89
all 35652
imp 35653 89
imp 35654 89
imp 440 35655
imp 35656 89
imp 35657 27588
imp 433 35658
imp 35650 35659
imp 22686 35660
all 35661
all 35662
all 35663
all 35664
all 35665
= 394 22694
imp 35667 89
all 35668
imp 35669 89
+ 22699 245
= 406 35671
imp 35672 89
all 35673
imp 35674 89
imp 35675 89
imp 35670 35676
imp 35677 89
imp 35678 707
imp 35679 89
imp 35680 89
imp 35666 35681
imp 35682 89
imp 35683 89
imp 393 35684
imp 35685 89
imp 35686 89
imp 35643 35687
imp 35688 89
imp 35689 89
all 35690
imp 35691 89
imp 35692 89
all 35693
imp 35694 89
imp 35695 89
all 35696
imp 35697 89
spec 27762 245 6095
s 13558
= 362 35700
imp 35701 89
all 35702
imp 35703 89
* 1 35700
+ 35705 51
= 399 35706
imp 35707 89
all 35708
imp 35709 89
imp 35710 89
imp 35704 35711
imp 35712 89
* 246 690
s 35714
= 244 35715
imp 35716 89
all 35717
imp 35718 89
* 1 35715
+ 35720 132
= 479 35721
imp 35722 89
all 35723
imp 35724 89
imp 35725 89
imp 35719 35726
imp 35727 89
* 434 690
s 35729
= 174 35730
imp 35731 89
all 35732
imp 35733 89
* 1 35730
+ 35735 17
= 479 35736
imp 35737 89
all 35738
imp 35739 89
imp 35740 89
imp 35734 35741
imp 35742 89
imp 35743 27378
imp 433 35744
imp 35728 35745
imp 1266 35746
all 35747
all 35748
all 35749
all 35750
all 35751
* 603 424
s 35753
= 244 35754
imp 35755 89
all 35756
imp 35757 89
* 1 35754
+ 35759 132
= 399 35760
imp 35761 89
all 35762
imp 35763 89
imp 35764 89
imp 35758 35765
imp 35766 89
imp 23703 89
imp 35767 35768
imp 35769 89
imp 35770 89
imp 35752 35771
imp 35772 89
imp 35773 89
imp 393 35774
imp 35775 89
imp 35776 89
imp 35713 35777
imp 35778 89
imp 35779 89
all 35780
imp 35781 89
imp 35782 89
all 35783
imp 35784 89
spec 35696 132 6095
s 13434
= 362 35787
imp 35788 89
all 35789
imp 35790 89
* 1 35787
+ 35792 51
= 424 35793
imp 35794 89
all 35795
imp 35796 89
imp 35797 89
imp 35791 35798
imp 35799 89
= 245 386
imp 35801 89
all 35802
imp 35803 89
imp 35804 89
imp 384 35805
imp 35806 89
* 246 602
s 35808
= 244 35809
imp 35810 89
all 35811
imp 35812 89
* 1 35809
+ 35814 132
= 690 35815
imp 35816 89
all 35817
imp 35818 89
imp 35819 89
imp 35813 35820
imp 35821 89
= 845 426
imp 35823 89
all 35824
imp 35825 89
imp 35826 89
imp 423 35827
imp 35828 89
* 434 602
s 35830
= 174 35831
imp 35832 89
all 35833
imp 35834 89
* 1 35831
+ 35836 17
= 690 35837
imp 35838 89
all 35839
imp 35840 89
imp 35841 89
imp 35835 35842
imp 35843 89
= 845 457
imp 35845 89
all 35846
imp 35847 89
imp 35848 89
imp 455 35849
imp 35850 89
imp 35851 27500
imp 35844 35852
imp 35829 35853
imp 35822 35854
imp 786 35855
all 35856
all 35857
all 35858
all 35859
all 35860
* 846 417
s 35862
= 416 35863
imp 35864 89
all 35865
imp 35866 89
* 1 35863
+ 35868 117
= 424 35869
imp 35870 89
all 35871
imp 35872 89
imp 35873 89
imp 35867 35874
imp 35875 89
= 174 863
imp 35877 89
all 35878
imp 35879 89
+ 868 17
= 245 35881
imp 35882 89
all 35883
imp 35884 89
imp 35885 89
imp 35880 35886
imp 35887 89
imp 35888 89
imp 35876 35889
imp 35890 89
imp 35891 89
imp 35861 35892
imp 35893 89
imp 35894 89
imp 35807 35895
imp 35896 89
imp 35897 89
imp 35800 35898
imp 35899 89
imp 35900 89
all 35901
imp 35902 89
spec 35783 117 6095
s 817
= 362 35905
imp 35906 89
all 35907
imp 35908 89
* 1 35905
+ 35910 51
= 417 35911
imp 35912 89
all 35913
imp 35914 89
imp 35915 89
imp 35909 35916
imp 35917 89
= 378 364
imp 35919 89
all 35920
imp 35921 89
+ 369 0
= 132 35923
imp 35924 89
all 35925
imp 35926 89
imp 35927 89
imp 35922 35928
imp 35929 89
* 246 845
s 35931
= 244 35932
imp 35933 89
all 35934
imp 35935 89
* 1 35932
+ 35937 132
= 602 35938
imp 35939 89
all 35940
imp 35941 89
imp 35942 89
imp 35936 35943
imp 35944 89
= 416 401
imp 35946 89
all 35947
imp 35948 89
+ 407 117
= 406 35950
imp 35951 89
all 35952
imp 35953 89
imp 35954 89
imp 35949 35955
imp 35956 89
* 434 845
s 35958
= 174 35959
imp 35960 89
all 35961
imp 35962 89
* 1 35959
+ 35964 17
= 602 35965
imp 35966 89
all 35967
imp 35968 89
imp 35969 89
imp 35963 35970
imp 35971 89
= 7 436
imp 35973 89
all 35974
imp 35975 89
+ 441 5
= 406 35977
imp 35978 89
all 35979
imp 35980 89
imp 35981 89
imp 35976 35982
imp 35983 89
imp 35984 3945
imp 35972 35985
imp 35957 35986
imp 35945 35987
imp 3905 35988
all 35989
all 35990
all 35991
all 35992
all 35993
* 2266 245
s 35995
= 174 35996
imp 35997 89
all 35998
imp 35999 89
* 1 35996
+ 36001 17
= 417 36002
imp 36003 89
all 36004
imp 36005 89
imp 36006 89
imp 36000 36007
imp 36008 89
imp 36009 35561
imp 36010 89
imp 36011 89
imp 35994 36012
imp 36013 89
imp 36014 89
imp 35930 36015
imp 36016 89
imp 36017 89
imp 35918 36018
imp 36019 89
spec 35901 17 6095
mp 35918 6095 6095
mp 35930 6095 6095
= 524 2648
imp 36024 89
all 36025
imp 36026 89
* 523 602
s 36028
= 394 36029
imp 36030 89
all 36031
imp 36032 89
* 1 36029
+ 36034 245
= 690 36035
imp 36036 89
all 36037
imp 36038 89
imp 36039 89
imp 36033 36040
imp 36041 89
* 523 406
s 36043
= 244 36044
imp 36045 89
all 36046
imp 36047 89
* 1 36044
+ 36049 132
= 845 36050
imp 36051 89
all 36052
imp 36053 89
imp 36054 89
imp 36048 36055
imp 36056 89
* 5643 602
s 36058
= 416 36059
imp 36060 89
all 36061
imp 36062 89
* 1 36059
+ 36064 117
= 690 36065
imp 36066 89
all 36067
imp 36068 89
imp 36069 89
imp 36063 36070
imp 36071 89
* 5643 406
s 36073
= 7 36074
imp 36075 89
all 36076
imp 36077 89
* 1 36074
+ 36079 5
= 845 36080
imp 36081 89
all 36082
imp 36083 89
imp 36084 89
imp 36078 36085
imp 36086 89
imp 33034 27467
imp 36088 89
* 27470 245
+ 33051 36090
+ 36091 27473
= 36092 33054
imp 36093 89
all 36094
imp 36095 89
imp 36096 89
all 36097
imp 36098 89
+ 32993 27360
+ 36100 27473
= 36101 27487
imp 36102 89
all 36103
imp 36104 89
imp 36105 89
all 36106
imp 36107 89
imp 36108 89
imp 36099 36109
imp 36110 89
imp 36111 89
imp 36089 36112
imp 36113 89
imp 36087 36114
imp 36072 36115
imp 36057 36116
imp 36042 36117
imp 36027 36118
= 2191 1435
imp 36120 89
all 36121
imp 36122 89
* 2190 690
s 36124
= 524 36125
imp 36126 89
all 36127
imp 36128 89
* 1 36125
+ 36130 417
= 479 36131
imp 36132 89
all 36133
imp 36134 89
imp 36135 89
imp 36129 36136
imp 36137 89
* 2190 845
s 36139
= 394 36140
imp 36141 89
all 36142
imp 36143 89
* 1 36140
+ 36145 245
= 602 36146
imp 36147 89
all 36148
imp 36149 89
imp 36150 89
imp 36144 36151
imp 36152 89
* 4735 690
s 36154
= 174 36155
imp 36156 89
all 36157
imp 36158 89
* 1 36155
+ 36160 17
= 479 36161
imp 36162 89
all 36163
imp 36164 89
imp 36165 89
imp 36159 36166
imp 36167 89
* 4735 845
s 36169
= 7 36170
imp 36171 89
all 36172
imp 36173 89
* 1 36170
+ 36175 5
= 602 36176
imp 36177 89
all 36178
imp 36179 89
imp 36180 89
imp 36174 36181
imp 36182 89
* 27346 417
+ 33102 36184
+ 36185 27349
= 36186 27352
imp 36187 89
all 36188
imp 36189 89
imp 36190 89
all 36191
imp 36192 89
+ 33038 33113
+ 36194 27349
= 36195 27364
imp 36196 89
all 36197
imp 36198 89
imp 36199 89
all 36200
imp 36201 89
imp 36202 89
imp 36193 36203
imp 36204 89
imp 36205 89
imp 27344 36206
imp 36207 89
imp 36183 36208
imp 36168 36209
imp 36153 36210
imp 36138 36211
imp 36123 36212
all 36213
= 1157 659
imp 36215 89
all 36216
imp 36217 89
* 1156 479
s 36219
= 2191 36220
imp 36221 89
all 36222
imp 36223 89
* 1 36220
+ 36225 424
= 465 36226
imp 36227 89
all 36228
imp 36229 89
imp 36230 89
imp 36224 36231
imp 36232 89
* 1156 602
s 36234
= 416 36235
imp 36236 89
all 36237
imp 36238 89
* 1 36235
+ 36240 117
= 690 36241
imp 36242 89
all 36243
imp 36244 89
imp 36245 89
imp 36239 36246
imp 36247 89
* 5412 479
s 36249
= 174 36250
imp 36251 89
all 36252
imp 36253 89
* 1 36250
+ 36255 17
= 465 36256
imp 36257 89
all 36258
imp 36259 89
imp 36260 89
imp 36254 36261
imp 36262 89
* 5412 602
s 36264
= 7 36265
imp 36266 89
all 36267
imp 36268 89
* 1 36265
+ 36270 5
= 690 36271
imp 36272 89
all 36273
imp 36274 89
imp 36275 89
imp 36269 36276
imp 36277 89
* 1484 399
+ 36279 27558
+ 36280 27560
= 36281 27563
imp 36282 89
all 36283
imp 36284 89
imp 36285 89
all 36286
imp 36287 89
* 630 399
+ 36289 27571
+ 36290 27560
= 36291 27574
imp 36292 89
all 36293
imp 36294 89
imp 36295 89
all 36296
imp 36297 89
imp 36298 89
imp 36288 36299
imp 36300 89
imp 36301 89
imp 27555 36302
imp 36303 89
imp 36278 36304
imp 36263 36305
imp 36248 36306
imp 36233 36307
imp 36218 36308
all 36309
all 36310
= 2970 1268
imp 36312 89
all 36313
imp 36314 89
* 2266 465
s 36316
= 244 36317
imp 36318 89
all 36319
imp 36320 89
* 1 36317
+ 36322 132
= 483 36323
imp 36324 89
all 36325
imp 36326 89
imp 36327 89
imp 36321 36328
imp 36329 89
* 2266 690
s 36331
= 416 36332
imp 36333 89
all 36334
imp 36335 89
* 1 36332
+ 36337 117
= 479 36338
imp 36339 89
all 36340
imp 36341 89
imp 36342 89
imp 36336 36343
imp 36344 89
* 3486 465
s 36346
= 174 36347
imp 36348 89
all 36349
imp 36350 89
* 1 36347
+ 36352 17
= 483 36353
imp 36354 89
all 36355
imp 36356 89
imp 36357 89
imp 36351 36358
imp 36359 89
* 3486 690
s 36361
= 7 36362
imp 36363 89
all 36364
imp 36365 89
* 1 36362
+ 36367 5
= 479 36368
imp 36369 89
all 36370
imp 36371 89
imp 36372 89
imp 36366 36373
imp 36374 89
imp 36375 27734
imp 36360 36376
imp 36345 36377
imp 36330 36378
imp 36315 36379
all 36380
all 36381
all 36382
* 246 483
s 36384
= 244 36385
imp 36386 89
all 36387
imp 36388 89
* 1 36385
+ 36390 132
= 988 36391
imp 36392 89
all 36393
imp 36394 89
imp 36395 89
imp 36389 36396
imp 36397 89
* 246 479
s 36399
= 416 36400
imp 36401 89
all 36402
imp 36403 89
* 1 36400
+ 36405 117
= 465 36406
imp 36407 89
all 36408
imp 36409 89
imp 36410 89
imp 36404 36411
imp 36412 89
* 434 483
s 36414
= 174 36415
imp 36416 89
all 36417
imp 36418 89
* 1 36415
+ 36420 17
= 988 36421
imp 36422 89
all 36423
imp 36424 89
imp 36425 89
imp 36419 36426
imp 36427 89
* 434 479
s 36429
= 7 36430
imp 36431 89
all 36432
imp 36433 89
* 1 36430
+ 36435 5
= 465 36436
imp 36437 89
all 36438
imp 36439 89
imp 36440 89
imp 36434 36441
imp 36442 89
imp 36443 27880
imp 36428 36444
imp 36413 36445
imp 36398 36446
imp 16476 36447
all 36448
all 36449
all 36450
all 36451
spec 36452 132 6095
spec 36383 117 36453
spec 36311 17 36454
spec 36214 5 36455
spec 36119 1 36456
= 17765 1177
imp 36458 89
all 36459
imp 36460 89
= 524 483
imp 36462 89
all 36463
imp 36464 89
= 19488 5
imp 36466 89
all 36467
imp 36468 89
= 524 5
imp 36470 89
all 36471
imp 36472 89
imp 36469 36473
imp 36465 36474
= 2191 17
imp 36476 89
all 36477
imp 36478 89
= 2191 5
imp 36480 89
all 36481
imp 36482 89
imp 113 36483
imp 36479 36484
all 36485
spec 130 243 6095
spec 36486 479 36487
spec 36475 977 36488
mp 3905 36489 6095
spec 107 479 6095
mp 36461 36490 36491
mp 4046 36457 36492
mp 35945 36493 6095
mp 35957 36494 6095
mp 35972 36495 6095
mp 35984 36496 6095
intro 36497
intro 36498
intro 36499
intro 36500
intro 36501
gen 36502
gen 36503
gen 36504
gen 36505
gen 36506
mp 35994 6095 36507
mp 36009 6095 6095
mp 35560 36509 6095
intro 36510
mp 36011 36508 36511
intro 36512
mp 36014 36023 36513
intro 36514
mp 36017 36022 36515
intro 36516
mp 36020 36021 36517
intro 36518
mp 35903 35904 36519
intro 36520
mp 35785 35786 36521
intro 36522
mp 35698 35699 36523
intro 36524
mp 27764 6095 36525
= 2191 4054
imp 36527 89
all 36528
imp 36529 89
+ 4059 424
= 132 36531
imp 36532 89
all 36533
imp 36534 89
imp 36535 89
imp 36530 36536
imp 36537 89
* 3486 245
s 36539
= 1157 36540
imp 36541 89
all 36542
imp 36543 89
* 1 36540
+ 36545 399
= 417 36546
imp 36547 89
all 36548
imp 36549 89
imp 36550 89
imp 36544 36551
imp 36552 89
= 2970 2266
imp 36554 89
all 36555
imp 36556 89
= 1417 846
imp 36558 89
all 36559
imp 36560 89
* 846 132
s 36562
= 174 36563
imp 36564 89
all 36565
imp 36566 89
* 1 36563
+ 36568 17
= 245 36569
imp 36570 89
all 36571
imp 36572 89
imp 36573 89
imp 36567 36574
imp 36575 89
* 3308 417
s 36577
= 2970 36578
imp 36579 89
all 36580
imp 36581 89
* 1 36578
+ 36583 406
= 424 36584
imp 36585 89
all 36586
imp 36587 89
imp 36588 89
imp 36582 36589
imp 36590 89
* 3308 132
s 36592
= 7 36593
imp 36594 89
all 36595
imp 36596 89
* 1 36593
+ 36598 5
= 245 36599
imp 36600 89
all 36601
imp 36602 89
imp 36603 89
imp 36597 36604
imp 36605 89
imp 32756 32764
imp 36607 89
* 27923 117
+ 33631 36609
+ 36610 27926
= 36611 32771
imp 36612 89
all 36613
imp 36614 89
imp 36615 89
all 36616
imp 36617 89
+ 3631 27922
+ 36619 27926
= 36620 32800
imp 36621 89
all 36622
imp 36623 89
imp 36624 89
all 36625
imp 36626 89
imp 36627 89
imp 36618 36628
imp 36629 89
imp 36630 89
imp 36608 36631
imp 36632 89
imp 36606 36633
imp 36591 36634
imp 36576 36635
imp 35876 36636
imp 36561 36637
= 604 603
imp 36639 89
all 36640
imp 36641 89
* 603 245
s 36643
= 416 36644
imp 36645 89
all 36646
imp 36647 89
* 1 36644
+ 36649 117
= 417 36650
imp 36651 89
all 36652
imp 36653 89
imp 36654 89
imp 36648 36655
imp 36656 89
* 3374 424
s 36658
= 174 36659
imp 36660 89
all 36661
imp 36662 89
* 1 36659
+ 36664 17
= 399 36665
imp 36666 89
all 36667
imp 36668 89
imp 36669 89
imp 36663 36670
imp 36671 89
* 3374 245
s 36673
= 7 36674
imp 36675 89
all 36676
imp 36677 89
* 1 36674
+ 36679 5
= 417 36680
imp 36681 89
all 36682
imp 36683 89
imp 36684 89
imp 36678 36685
imp 36686 89
imp 36687 512
imp 36672 36688
imp 36657 36689
imp 35767 36690
imp 36642 36691
all 36692
= 4221 691
imp 36694 89
all 36695
imp 36696 89
* 691 399
s 36698
= 394 36699
imp 36700 89
all 36701
imp 36702 89
* 1 36699
+ 36704 245
= 406 36705
imp 36706 89
all 36707
imp 36708 89
imp 36709 89
imp 36703 36710
imp 36711 89
* 691 417
s 36713
= 416 36714
imp 36715 89
all 36716
imp 36717 89
* 1 36714
+ 36719 117
= 424 36720
imp 36721 89
all 36722
imp 36723 89
imp 36724 89
imp 36718 36725
imp 36726 89
* 8014 399
s 36728
= 174 36729
imp 36730 89
all 36731
imp 36732 89
* 1 36729
+ 36734 17
= 406 36735
imp 36736 89
all 36737
imp 36738 89
imp 36739 89
imp 36733 36740
imp 36741 89
* 8014 417
s 36743
= 7 36744
imp 36745 89
all 36746
imp 36747 89
* 1 36744
+ 36749 5
= 424 36750
imp 36751 89
all 36752
imp 36753 89
imp 36754 89
imp 36748 36755
imp 36756 89
* 483 417
+ 36758 4128
+ 36759 4130
= 36760 4133
imp 36761 89
all 36762
imp 36763 89
imp 36764 89
all 36765
imp 36766 89
+ 32841 4141
+ 36768 4130
= 36769 4144
imp 36770 89
all 36771
imp 36772 89
imp 36773 89
all 36774
imp 36775 89
imp 36776 89
imp 36767 36777
imp 36778 89
imp 36779 89
imp 4125 36780
imp 36781 89
imp 36757 36782
imp 36742 36783
imp 36727 36784
imp 36712 36785
imp 36697 36786
all 36787
all 36788
* 977 406
s 36790
= 244 36791
imp 36792 89
all 36793
imp 36794 89
* 1 36791
+ 36796 132
= 845 36797
imp 36798 89
all 36799
imp 36800 89
imp 36801 89
imp 36795 36802
imp 36803 89
* 977 424
s 36805
= 416 36806
imp 36807 89
all 36808
imp 36809 89
* 1 36806
+ 36811 117
= 399 36812
imp 36813 89
all 36814
imp 36815 89
imp 36816 89
imp 36810 36817
imp 36818 89
* 5459 406
s 36820
= 174 36821
imp 36822 89
all 36823
imp 36824 89
* 1 36821
+ 36826 17
= 845 36827
imp 36828 89
all 36829
imp 36830 89
imp 36831 89
imp 36825 36832
imp 36833 89
* 5459 424
s 36835
= 7 36836
imp 36837 89
all 36838
imp 36839 89
* 1 36836
+ 36841 5
= 399 36842
imp 36843 89
all 36844
imp 36845 89
imp 36846 89
imp 36840 36847
imp 36848 89
imp 36849 31746
imp 36834 36850
imp 36819 36851
imp 36804 36852
imp 10244 36853
all 36854
all 36855
all 36856
imp 4046 35988
all 36858
all 36859
all 36860
all 36861
spec 36862 399 6095
spec 36857 5 36863
spec 36789 1 36864
spec 36693 424 36865
spec 36638 417 36866
spec 97 1156 6095
mp 36557 36867 36868
mp 36009 36869 6095
mp 35560 36870 6095
mp 36553 36871 6095
mp 36538 36872 6095
mp 35463 36526 36873
intro 36874
mp 35466 35636 36875
intro 36876
mp 35634 35635 36877
intro 36878
mp 35608 6095 36879
intro 36880
gen 36881
mp 35562 35579 36882
intro 36883
dne 36884
mp 35548 6095 36885
intro 36886
gen 36887
mp 35489 35519 36888
intro 36889
dne 36890
intro 36891
mp 4765 6095 6095
intro 36893
intro 36894
mp 4767 6095 36895
intro 36896
dne 36897
mp 4765 36892 36898
intro 36899
mp 4750 6095 6095
intro 36901
intro 36902
mp 4767 6095 36903
intro 36904
dne 36905
mp 4750 36900 36906
intro 36907
mp 4768 6095 6095
intro 36909
intro 36910
mp 4770 6095 36911
intro 36912
dne 36913
mp 4768 36908 36914
intro 36915
mp 4734 6095 6095
intro 36917
intro 36918
mp 4770 6095 36919
intro 36920
dne 36921
mp 4734 36916 36922
intro 36923
mp 4771 6095 6095
intro 36925
intro 36926
mp 4773 6095 36927
intro 36928
dne 36929
mp 4771 36924 36930
intro 36931
mp 393 6095 6095
intro 36933
intro 36934
mp 4773 6095 36935
intro 36936
dne 36937
mp 393 36932 36938
intro 36939
mp 4774 6095 6095
intro 36941
intro 36942
mp 4776 6095 36943
intro 36944
dne 36945
mp 4774 36940 36946
intro 36947
mp 377 6095 6095
intro 36949
intro 36950
mp 4776 6095 36951
intro 36952
dne 36953
mp 377 36948 36954
intro 36955
mp 4777 36956 6095
mp 35472 6095 36957
intro 36958
gen 36959
mp 4779 6095 36960
intro 36961
dne 36962
mp 35443 6095 36963
intro 36964
gen 36965
mp 4782 6095 36966
intro 36967
dne 36968
mp 35413 6095 36969
intro 36970
gen 36971
mp 4785 6095 36972
intro 36973
dne 36974
mp 35412 6095 36975
intro 36976
gen 36977
mp 4788 6095 36978
intro 36979
dne 36980
intro 36981
gen 36982
gen 36983
gen 36984
gen 36985
gen 36986
gen 36987
mp 4881 35343 36988
intro 36989
= 5284 34137
imp 36991 89
all 36992
imp 36993 89
imp 36994 89
all 36995
imp 36996 89
+ 132 29171
= 29255 36998
imp 36999 89
all 37000
imp 37001 89
imp 37002 89
all 37003
imp 37004 89
+ 245 29169
= 37006 36998
imp 37007 89
all 37008
imp 37009 89
imp 37010 89
all 37011
+ 245 3863
= 29274 37013
imp 37014 89
all 37015
imp 37016 89
imp 37017 89
all 37018
imp 37019 89
+ 399 4018
+ 417 4020
= 37021 37022
imp 37023 89
all 37024
imp 37025 89
imp 37026 89
all 37027
imp 37028 89
* 399 138
+ 424 37030
= 37031 37013
imp 37032 89
all 37033
imp 37034 89
spec 37027 140 6095
* 424 140
+ 417 37037
* 424 25
+ 132 37039
= 37038 37040
spec 37033 25 6095
= 37031 1
+ 34766 29169
+ 424 4029
+ 37045 4849
= 37046 1
+ 245 29282
+ 37048 29169
+ 417 4836
+ 37050 4849
= 37051 1
+ 37006 29282
+ 417 4849
+ 37054 4836
= 37055 1
+ 36998 29282
+ 29331 4836
= 37058 1
+ 27022 132
+ 20969 37060
* 399 140
+ 245 37062
= 1 37063
= 37063 1
+ 20969 27022
+ 132 37066
* 5 399
+ 37068 27032
+ 245 37069
= 37070 1
+ 132 27022
+ 20969 37072
+ 245 27032
+ 37068 37074
+ 37068 1
= 37075 37076
spec 29607 27022 29608
refl 37073
law 37079
subst 37077 37072 37060 37078 37080
+ 245 37076
+ 37068 5104
= 37082 37083
+ 417 8
+ 5 611
= 37085 37086
all 37087
spec 34 132 6095
spec 37088 20969 37089
spec 37084 27022 37090
subst 37071 37073 37061 37081 37091
= 37063 5104
= 37062 1
* 424 42
* 399 4975
= 37096 1
+ 29171 29282
+ 3861 4836
= 37099 1
+ 20969 29282
+ 37068 4836
= 37102 37076
= 3863 27067
spec 66 424 6095
spec 37104 17 37105
refl 37101
law 37107
subst 37103 29282 27022 37106 37108
+ 1 4836
= 37099 37110
spec 37104 1 37105
refl 37098
law 37113
subst 37111 29171 20969 37112 37114
subst 37100 37101 37066 37109 37115
* 399 8
+ 3861 3863
= 37117 37118
* 406 8
+ 4018 4020
= 37120 37121
all 37122
spec 74 424 6095
spec 37123 1 37124
spec 37119 17 37125
subst 37097 37098 37066 37116 37126
= 37062 3863
refl 37039
law 37129
subst 37128 25 42 18343 37130
subst 37094 37095 37066 37127 37131
refl 37040
law 37133
subst 37093 37039 37066 37132 37134
subst 37065 37067 37061 37092 37135
subst 37064 37040 37061 37136 37134
+ 20969 132
+ 37138 27022
+ 37068 245
+ 37140 27032
= 37141 1
+ 37140 1
= 37143 37083
* 17 406
+ 37145 5
+ 37146 1
+ 37145 8
= 37147 37148
all 37149
spec 23 20969 6095
spec 37150 132 37151
spec 37144 27022 37152
subst 37142 37073 37061 37081 37153
+ 37138 29282
+ 37140 4836
= 37156 37143
refl 37155
law 37158
subst 37157 29282 27022 37106 37159
= 37058 37110
= 29331 1
+ 132 20969
spec 29607 20969 29608
= 29331 5104
refl 36998
law 37166
subst 37165 29171 20969 37112 37167
subst 37162 37163 37138 37164 37168
refl 37057
law 37170
subst 37161 36998 37138 37169 37171
subst 37059 37155 37139 37160 37172
subst 37059 37139 37061 37154 37173
subst 37059 37061 37040 37137 37174
= 37055 37110
refl 37053
law 37177
subst 37176 37006 36998 6095 37178
subst 37056 37057 37040 37175 37179
* 5 424
+ 27022 245
+ 37181 37182
= 1 37055
+ 37181 245
+ 37185 27022
* 17 399
+ 37187 417
+ 37188 27032
= 37189 1
+ 245 27022
+ 37181 37191
+ 417 27032
+ 37187 37193
+ 37187 1
= 37194 37195
+ 1 417
= 611 37197
spec 15 245 6095
spec 37198 27022 37199
refl 37192
law 37201
subst 37196 37191 37182 37200 37202
+ 37188 1
+ 37187 611
= 37204 37205
* 117 406
+ 37207 5
+ 37208 1
+ 37207 8
= 37209 37210
all 37211
spec 23 37181 6095
spec 37212 245 37213
spec 37206 27022 37214
subst 37190 37192 37183 37203 37215
+ 37185 29282
+ 37188 4836
= 37218 37204
refl 37217
law 37220
subst 37219 29282 27022 37106 37221
= 37054 1
+ 245 37181
spec 37198 37181 37199
= 37054 611
spec 37104 5 37105
refl 37006
law 37228
subst 37226 29169 37181 37227 37229
subst 37223 37224 37185 37225 37230
subst 37176 37006 37185 37231 37178
subst 37056 37217 37186 37222 37232
subst 37056 37186 37183 37216 37233
subst 37184 37053 37183 37234 37178
+ 37182 37181
+ 27032 417
+ 37237 37187
= 37238 1
+ 27022 37185
+ 27032 37195
+ 27032 1
+ 37187 37242
= 37241 37243
+ 27075 8
+ 27075 1
+ 5 37246
= 37245 37247
all 37248
spec 34 27022 6095
spec 37249 37181 37250
spec 37244 245 37251
+ 27022 37224
+ 417 37187
+ 27032 37254
= 37255 37242
refl 37253
law 37257
subst 37256 37224 37185 37225 37258
+ 37237 1
+ 27032 611
= 37260 37261
+ 27075 5
+ 37263 1
= 37264 37245
all 37265
spec 23 27022 6095
spec 37266 245 37267
spec 37262 37181 37268
subst 37239 37253 37240 37259 37269
subst 37239 37240 37183 37252 37270
+ 37182 29169
+ 37237 4849
= 37273 37260
refl 37272
law 37275
subst 37274 29169 37181 37227 37276
+ 1 4849
= 37051 37278
= 37050 1
= 37050 611
refl 37048
law 37282
subst 37281 29282 27022 37106 37283
subst 37280 37191 37182 37200 37284
refl 37049
law 37286
subst 37279 37048 37182 37285 37287
subst 37052 37272 37236 37277 37288
subst 37052 37236 37183 37271 37289
subst 37052 37183 37053 37235 37290
subst 37052 37053 37040 37180 37291
= 37046 37278
refl 37044
law 37294
subst 37293 34766 37048 6095 37295
subst 37047 37049 37040 37292 37296
+ 20359 417
+ 37181 37298
= 1 37046
+ 37298 37181
+ 21383 424
+ 37302 37187
= 37303 1
+ 37181 417
+ 20359 37305
+ 21383 37195
+ 21383 1
+ 37187 37308
= 37307 37309
+ 21411 8
+ 21411 1
+ 5 37312
= 37311 37313
all 37314
spec 34 20359 6095
spec 37315 37181 37316
spec 37310 417 37317
+ 417 37181
+ 20359 37319
+ 424 37187
+ 21383 37321
= 37322 37308
+ 1 424
= 1163 37324
spec 15 417 6095
spec 37325 37181 37326
refl 37320
law 37328
subst 37323 37319 37305 37327 37329
+ 37302 1
+ 21383 1163
= 37331 37332
+ 21411 5
+ 37334 1
= 37335 37311
all 37336
spec 23 20359 6095
spec 37337 417 37338
spec 37333 37181 37339
subst 37304 37320 37306 37330 37340
subst 37304 37306 37299 37318 37341
+ 37298 29169
+ 37302 4849
= 37344 37331
refl 37343
law 37346
subst 37345 29169 37181 37227 37347
= 37045 1
+ 417 20359
spec 37325 20359 37326
= 37045 1163
spec 37104 117 37105
refl 34766
law 37354
subst 37352 4848 20359 37353 37355
subst 37349 37350 37298 37351 37356
subst 37293 34766 37298 37357 37295
subst 37047 37343 37301 37348 37358
subst 37047 37301 37299 37342 37359
subst 37300 37044 37299 37360 37295
+ 37181 20359
+ 417 37362
+ 37187 21383
+ 424 37364
= 37365 1
+ 37181 37350
+ 424 21383
+ 37187 37368
= 37369 37195
refl 37367
law 37371
subst 37370 37350 37298 37351 37372
+ 424 37195
+ 37187 1163
= 37374 37375
+ 399 8
+ 5 10239
= 37377 37378
all 37379
spec 34 417 6095
spec 37380 37181 37381
spec 37376 20359 37382
subst 37366 37367 37299 37373 37383
= 37031 1163
= 37030 1
* 424 4975
* 399 4924
= 37388 1
+ 29169 4848
+ 4849 4029
= 37391 1
+ 37181 4848
+ 37187 4029
= 37394 37195
refl 37393
law 37396
subst 37395 4848 20359 37353 37397
+ 1 4029
= 37391 37399
refl 37390
law 37401
subst 37400 29169 37181 37227 37402
subst 37392 37393 37362 37398 37403
* 399 25
+ 4849 3863
= 37405 37406
spec 37123 5 37124
spec 37407 117 37408
subst 37389 37390 37362 37404 37409
= 37030 3863
refl 37037
law 37412
subst 37411 140 4975 18233 37413
subst 37386 37387 37362 37410 37414
refl 37038
law 37416
subst 37385 37037 37362 37415 37417
subst 37043 37363 37299 37384 37418
subst 37043 37299 37044 37361 37419
subst 37043 37044 37040 37297 37420
mp 37041 37042 37421
intro 37422
mp 37035 37036 37423
intro 37424
mp 37029 6095 37425
intro 37426
gen 37427
mp 37009 6095 37428
intro 37429
dne 37430
mp 37020 6095 37431
intro 37432
gen 37433
mp 37012 6095 37434
intro 37435
dne 37436
mp 37005 6095 37437
intro 37438
gen 37439
mp 4698 6095 37440
intro 37441
dne 37442
mp 36997 6095 37443
intro 37444
gen 37445
mp 4701 6095 37446
intro 37447
dne 37448
intro 37449
intro 37450
gen 37451
gen 37452
gen 37453
gen 37454
mp 4724 36990 37455
intro 37456
imp 2821 89
all 37458
imp 37459 89
imp 4688 37460
all 37461
imp 2929 89
all 37463
imp 37464 89
ind 4688
spec 37463 0 6095
imp 3035 2893
imp 37468 89
imp 37469 89
all 37470
imp 37471 89
imp 37472 89
all 37473
imp 37474 89
imp 37475 89
all 37476
imp 37477 89
imp 37478 935
imp 37479 89
imp 37480 89
imp 341 37481
imp 37482 89
imp 37483 89
all 37484
imp 37485 89
imp 37486 89
all 37487
imp 37488 89
imp 1416 37489
all 37490
imp 37491 89
imp 393 37492
imp 37493 89
imp 37494 89
imp 393 37495
imp 37496 89
imp 37497 89
all 37498
imp 37499 89
imp 37500 89
all 37501
imp 37502 89
spec 4596 5 6095
spec 37503 1 37504
mp 4595 37467 37505
intro 37506
mp 37465 37466 37507
imp 22486 89
all 37509
imp 37510 89
imp 4650 89
all 37512
imp 2488 89
all 37514
= 394 17
imp 37516 89
all 37517
imp 37518 89
imp 37519 196
= 25 245
imp 37521 89
all 37522
imp 37523 89
= 2257 399
imp 2623 2353
imp 37526 89
imp 37527 89
imp 37525 37528
imp 37529 89
imp 37530 89
all 37531
imp 37532 89
imp 37533 89
all 37534
imp 37535 89
imp 37536 89
all 37537
imp 37538 89
imp 37539 89
all 37540
imp 37541 89
imp 37524 37542
imp 37543 89
imp 37520 37544
imp 37545 89
imp 37546 89
all 37547
imp 37548 89
spec 3606 17 6095
spec 37549 5 37550
imp 2874 89
all 37552
imp 37553 89
imp 5248 89
all 37555
imp 37556 89
imp 37557 89
all 37558
imp 4118 4454
all 37560
all 37561
all 37562
all 37563
all 37564
imp 37565 4185
imp 37566 89
imp 37567 89
imp 393 37568
imp 37569 89
imp 37570 89
imp 377 37571
imp 37572 89
imp 37573 89
all 37574
imp 37575 89
imp 37576 89
all 37577
imp 37578 89
imp 37579 89
all 37580
imp 37581 89
imp 37582 89
all 37583
imp 37584 89
imp 37585 89
all 37586
imp 37587 89
imp 37588 89
all 37589
imp 37590 89
= 378 246
imp 37592 89
all 37593
imp 37594 89
= 378 523
imp 37596 89
all 37597
imp 37598 89
+ 800 4128
+ 37600 998
= 37601 1282
imp 37602 89
all 37603
imp 37604 89
imp 37605 89
all 37606
imp 37607 89
+ 477 818
+ 37609 998
= 37610 1291
imp 37611 89
all 37612
imp 37613 89
imp 37614 89
all 37615
imp 37616 89
imp 37617 89
imp 37608 37618
imp 37619 89
imp 37620 89
imp 1279 37621
imp 37622 89
imp 464 37623
imp 449 37624
imp 433 37625
imp 415 37626
imp 4118 37627
all 37628
all 37629
all 37630
all 37631
all 37632
imp 37633 4185
imp 37634 89
imp 37635 89
imp 393 37636
imp 37637 89
imp 37638 89
imp 377 37639
imp 37640 89
imp 37641 89
all 37642
imp 37643 89
imp 37644 89
all 37645
imp 37646 89
imp 37647 89
all 37648
imp 37649 89
imp 37650 89
all 37651
imp 37652 89
imp 37653 89
all 37654
imp 37655 89
imp 37656 89
all 37657
imp 37658 89
all 37659
imp 37599 37660
= 378 2190
imp 37662 89
all 37663
imp 37664 89
+ 4129 3047
= 37666 3050
imp 37667 89
all 37668
imp 37669 89
imp 37670 89
all 37671
imp 37672 89
+ 4142 3047
= 37674 3059
imp 37675 89
all 37676
imp 37677 89
imp 37678 89
all 37679
imp 37680 89
imp 37681 89
imp 37673 37682
imp 37683 89
imp 37684 89
imp 3046 37685
imp 37686 89
imp 464 37687
imp 449 37688
imp 433 37689
imp 415 37690
imp 4118 37691
all 37692
all 37693
all 37694
all 37695
all 37696
imp 37697 4185
imp 37698 89
imp 37699 89
imp 393 37700
imp 37701 89
imp 37702 89
imp 377 37703
imp 37704 89
imp 37705 89
all 37706
imp 37707 89
imp 37708 89
all 37709
imp 37710 89
imp 37711 89
all 37712
imp 37713 89
imp 37714 89
all 37715
imp 37716 89
imp 37717 89
all 37718
imp 37719 89
imp 37720 89
all 37721
imp 37722 89
all 37723
imp 37665 37724
all 37725
spec 4215 243 6095
spec 37726 0 37727
spec 37661 51 37728
spec 1622 132 6095
mp 37595 37729 37730
spec 37591 17 37731
imp 22744 89
all 37733
imp 37734 89
imp 22902 89
all 37736
imp 37737 89
= 5382 70
imp 37739 89
imp 22730 37740
imp 37741 89
imp 37742 89
imp 22682 37743
imp 37744 89
imp 37745 89
all 37746
imp 37747 89
imp 37748 89
all 37749
imp 37750 89
imp 37751 89
all 37752
imp 37753 89
spec 37736 70 6095
imp 1161 2196
imp 1238 2232
imp 37757 89
imp 37758 89
imp 1204 37759
imp 37760 89
imp 37761 89
imp 1169 37762
imp 37763 89
imp 37764 89
all 37765
imp 37766 89
imp 37767 89
all 37768
imp 37769 89
imp 37770 89
all 37771
imp 37772 89
imp 37773 89
all 37774
imp 37775 89
imp 1167 37776
imp 37777 89
imp 37756 37778
imp 37779 89
= 151 3739
imp 37781 89
imp 1368 37782
imp 37783 89
imp 37784 89
imp 37780 37785
imp 37786 89
imp 37787 89
all 37788
imp 37789 89
imp 37790 89
all 37791
imp 37792 89
spec 37752 17 6095
imp 2195 21067
imp 718 21074
imp 37796 89
imp 37797 89
imp 2226 37798
imp 37799 89
imp 37800 89
imp 2202 37801
imp 37802 89
imp 37803 89
all 37804
imp 37805 89
imp 37806 89
all 37807
imp 37808 89
imp 37809 89
all 37810
imp 37811 89
imp 37812 89
all 37813
imp 37814 89
imp 2201 37815
imp 37816 89
imp 37795 37817
imp 37818 89
= 2191 848
imp 37820 89
all 37821
imp 37822 89
+ 853 424
= 132 37824
imp 37825 89
all 37826
imp 37827 89
imp 37828 89
imp 37823 37829
imp 37830 89
imp 37831 877
imp 37832 89
imp 37833 89
imp 4460 37834
imp 37835 89
imp 37836 89
imp 393 37837
imp 37838 89
imp 37839 89
imp 377 37840
imp 37841 89
imp 37842 89
all 37843
imp 37844 89
imp 37845 89
all 37846
imp 37847 89
imp 37848 89
all 37849
imp 37850 89
imp 37851 89
all 37852
imp 37853 89
imp 35325 89
imp 37854 37855
imp 37856 89
imp 37857 89
imp 37819 37858
imp 37859 89
imp 37860 89
all 37861
imp 37862 89
spec 37791 5 6095
= 70 70
imp 37865 89
imp 5248 37866
imp 37867 89
imp 37868 89
imp 5182 37869
imp 37870 89
spec 37861 1 6095
mp 37865 22390 22377
intro 37873
mp 37868 22406 37874
intro 37875
mp 37871 37872 37876
intro 37877
mp 37863 37864 37878
intro 37879
mp 37793 37794 37880
intro 37881
mp 37754 37755 37882
intro 37883
mp 37738 6095 37884
intro 37885
gen 37886
mp 37556 6095 37887
intro 37888
dne 37889
mp 37735 6095 37890
intro 37891
gen 37892
mp 37559 37732 37893
intro 37894
dne 37895
mp 37554 6095 37896
intro 37897
gen 37898
mp 37515 37551 37899
intro 37900
dne 37901
imp 22767 89
all 37903
imp 37904 89
spec 37903 8 6095
= 394 727
imp 37907 89
all 37908
imp 37909 89
+ 732 245
= 17 37911
imp 37912 89
all 37913
imp 37914 89
imp 37915 89
imp 37910 37916
imp 37917 89
imp 37918 2849
imp 37919 89
imp 37920 89
imp 393 37921
imp 37922 89
imp 37923 89
all 37924
imp 37925 89
imp 37926 89
all 37927
imp 37928 89
s 2257
+ 37930 1
= 37931 5645
imp 37932 89
all 37933
imp 37934 89
+ 5650 2257
= 17 37936
imp 37937 89
all 37938
imp 37939 89
imp 37940 89
imp 37935 37941
imp 37942 89
imp 37943 5935
imp 37944 89
imp 37945 89
imp 393 37946
imp 37947 89
imp 37948 89
all 37949
imp 37950 89
imp 37951 89
all 37952
imp 37953 89
imp 2874 37954
imp 37929 37955
= 4496 4752
imp 37957 89
all 37958
imp 37959 89
+ 4757 3146
= 17 37961
imp 37962 89
all 37963
imp 37964 89
imp 37965 89
imp 37960 37966
imp 37967 89
imp 37968 23282
imp 37969 89
imp 37970 89
imp 393 37971
imp 37972 89
imp 37973 89
all 37974
imp 37975 89
imp 37976 89
all 37977
imp 37978 89
imp 22744 37979
imp 22624 37980
all 37981
imp 4220 7435
all 37983
imp 37984 89
imp 2172 37985
imp 37986 89
imp 37987 89
imp 393 37988
imp 37989 89
imp 37990 89
all 37991
imp 37992 89
imp 37993 89
all 37994
imp 37995 89
imp 4515 7435
all 37997
imp 37998 89
imp 4511 37999
imp 38000 89
imp 38001 89
imp 393 38002
imp 38003 89
imp 38004 89
all 38005
imp 38006 89
imp 38007 89
all 38008
imp 38009 89
imp 2904 38010
imp 37996 38011
all 38012
all 38013
imp 4286 7519
imp 38015 89
imp 38016 89
all 38017
imp 38018 89
imp 38019 89
all 38020
imp 38021 89
imp 38022 89
all 38023
imp 38024 89
imp 38025 935
imp 38026 89
imp 38027 89
imp 341 38028
imp 38029 89
imp 38030 89
all 38031
imp 38032 89
imp 38033 89
all 38034
imp 38035 89
imp 4220 38036
all 38037
imp 38038 89
imp 2172 38039
imp 38040 89
imp 38041 89
imp 393 38042
imp 38043 89
imp 38044 89
all 38045
imp 38046 89
imp 38047 89
all 38048
imp 38049 89
imp 4414 2785
imp 38051 89
imp 38052 89
all 38053
imp 38054 89
imp 38055 89
all 38056
imp 38057 89
imp 38058 89
all 38059
imp 38060 89
imp 4515 38036
all 38062
imp 38063 89
imp 4511 38064
imp 38065 89
imp 38066 89
imp 393 38067
imp 38068 89
imp 38069 89
all 38070
imp 38071 89
imp 38072 89
all 38073
imp 38074 89
imp 38061 38075
imp 38050 38076
all 38077
all 38078
all 38079
spec 4670 132 6095
spec 38080 117 38081
spec 38014 17 38082
spec 37982 5 38083
spec 37956 1 38084
mp 4636 38085 6095
mp 4650 38086 6095
mp 4664 37906 38087
intro 38088
mp 37905 6095 38089
intro 38090
gen 38091
mp 37513 37902 38092
intro 38093
dne 38094
mp 37511 6095 38095
intro 38096
gen 38097
mp 4687 6095 38098
intro 38099
dne 38100
intro 38101
gen 38102
mp 37462 37508 38103
gen 38104
gen 38105
mp 4691 37457 38106
intro 38107
s 3402
+ 38109 1
= 38110 5645
imp 38111 89
all 38112
imp 38113 89
+ 5650 3402
= 17 38115
imp 38116 89
all 38117
imp 38118 89
imp 38119 89
imp 38114 38120
imp 38121 89
imp 38122 5935
imp 38123 89
imp 38124 89
imp 393 38125
imp 38126 89
imp 38127 89
all 38128
imp 38129 89
imp 38130 89
all 38131
imp 38132 89
s 35022
+ 38134 1
= 38135 4752
imp 38136 89
all 38137
imp 38138 89
+ 4757 35022
= 17 38140
imp 38141 89
all 38142
imp 38143 89
imp 38144 89
imp 38139 38145
imp 38146 89
imp 38147 23282
imp 38148 89
imp 38149 89
imp 393 38150
imp 38151 89
imp 38152 89
all 38153
imp 38154 89
imp 38155 89
all 38156
imp 38157 89
= 174 2266
imp 38159 89
all 38160
imp 38161 89
imp 35502 312
imp 38162 38163
all 38164
all 38165
imp 38166 89
imp 38147 38167
imp 38168 89
imp 38169 89
all 38170
imp 38171 89
imp 38172 89
all 38173
= 174 846
imp 38175 89
all 38176
imp 38177 89
imp 1877 312
imp 38178 38179
all 38180
all 38181
imp 38182 89
imp 6974 38183
imp 38184 89
imp 38185 89
all 38186
imp 38187 89
imp 38188 89
all 38189
imp 38190 89
= 406 1965
imp 38192 89
all 38193
imp 38194 89
imp 38195 89
imp 1963 38196
imp 38197 89
imp 38198 312
imp 1957 38199
all 38200
all 38201
imp 38202 89
imp 1953 38203
imp 38204 89
imp 38205 89
all 38206
imp 38207 89
imp 38208 89
all 38209
imp 38210 89
all 38211
all 38212
spec 1988 5 6095
spec 38213 1 38214
spec 1986 243 38215
spec 38191 4948 38216
+ 424 417
s 38218
+ 38219 1
= 38220 6961
imp 38221 89
all 38222
imp 38223 89
+ 6966 38218
= 17 38225
imp 38226 89
all 38227
imp 38228 89
imp 38229 89
imp 38224 38230
imp 38231 89
imp 38232 23296
imp 38233 89
imp 38234 89
imp 393 38235
imp 38236 89
imp 38237 89
all 38238
imp 38239 89
imp 38240 89
all 38241
imp 38242 89
s 18417
+ 38244 1
= 38245 3488
imp 38246 89
all 38247
imp 38248 89
+ 3493 18417
= 17 38250
imp 38251 89
all 38252
imp 38253 89
imp 38254 89
imp 38249 38255
imp 38256 89
imp 7410 7541
all 38258
imp 38259 89
imp 38257 38260
imp 38261 89
imp 38262 89
imp 393 38263
imp 38264 89
imp 38265 89
all 38266
imp 38267 89
imp 38268 89
all 38269
imp 38270 89
= 117 386
imp 38272 89
all 38273
imp 38274 89
imp 38275 89
imp 384 38276
imp 38277 89
= 117 38225
imp 38279 89
all 38280
imp 38281 89
imp 38282 89
imp 38224 38283
imp 38284 89
= 417 334
imp 38286 89
all 38287
imp 38288 89
imp 38289 89
imp 332 38290
imp 38291 89
= 417 927
imp 38293 89
all 38294
imp 38295 89
imp 38296 89
imp 925 38297
imp 38298 89
imp 38299 89
imp 7424 38300
imp 38301 89
imp 38302 89
imp 38292 38303
imp 38304 89
imp 38305 89
all 38306
imp 38307 89
imp 38308 89
all 38309
imp 38310 89
imp 6978 38311
all 38312
imp 38313 89
imp 38285 38314
imp 38315 89
imp 38316 89
imp 38278 38317
imp 38318 89
imp 38319 89
all 38320
imp 38321 89
spec 38269 5 6095
spec 38320 1 6095
= 378 1156
imp 38325 89
all 38326
imp 38327 89
s 6020
= 7 38329
imp 38330 89
all 38331
imp 38332 89
* 1 38329
+ 38334 5
= 245 38335
imp 38336 89
all 38337
imp 38338 89
imp 38339 89
imp 38333 38340
imp 38341 89
s 5878
= 7 38343
imp 38344 89
all 38345
imp 38346 89
* 1 38343
+ 38348 5
= 117 38349
imp 38350 89
all 38351
imp 38352 89
imp 38353 89
imp 38347 38354
imp 38355 89
imp 38342 38356
imp 38328 38357
spec 38165 0 6095
spec 38358 0 38359
spec 1622 417 6095
mp 37665 38360 38361
mp 35930 38362 6095
mp 393 6095 38363
mp 38147 6095 6095
imp 18170 89
* 266 417
s 38367
= 174 38368
imp 38369 89
all 38370
imp 38371 89
* 1 38368
+ 38373 17
= 424 38374
imp 38375 89
all 38376
imp 38377 89
imp 38378 89
imp 38372 38379
imp 38380 89
* 919 417
s 38382
= 918 38383
imp 38384 89
all 38385
imp 38386 89
* 1 38383
+ 38388 18
= 424 38389
imp 38390 89
all 38391
imp 38392 89
imp 38393 89
imp 38387 38394
imp 38395 89
imp 38396 89
imp 22599 38397
imp 38398 89
imp 38399 89
imp 38381 38400
imp 38401 89
imp 38402 89
all 38403
imp 38404 89
imp 38405 89
all 38406
* 266 424
s 38408
= 174 38409
imp 38410 89
all 38411
imp 38412 89
* 1 38409
+ 38414 17
= 399 38415
imp 38416 89
all 38417
imp 38418 89
imp 38419 89
imp 38413 38420
imp 38421 89
* 919 424
s 38423
= 918 38424
imp 38425 89
all 38426
imp 38427 89
* 1 38424
+ 38429 18
= 399 38430
imp 38431 89
all 38432
imp 38433 89
imp 38434 89
imp 38428 38435
imp 38436 89
imp 38437 89
imp 7424 38438
imp 38439 89
imp 38440 89
imp 38422 38441
imp 38442 89
imp 38443 89
all 38444
imp 38445 89
imp 38446 89
all 38447
imp 38448 89
imp 5005 38449
spec 38450 1 6095
mp 4010 38451 6095
* 243 245
s 38453
= 174 38454
imp 38455 89
all 38456
imp 38457 89
* 1 38454
+ 38459 17
= 417 38460
imp 38461 89
all 38462
imp 38463 89
imp 38464 89
imp 38458 38465
imp 38466 89
= 7082 424
imp 38468 89
all 38469
imp 38470 89
imp 38471 609
= 1163 483
imp 38473 89
all 38474
imp 38475 89
= 1168 1267
imp 7125 1241
imp 38478 89
imp 38479 89
imp 38477 38480
imp 38481 89
imp 38482 89
all 38483
imp 38484 89
imp 38485 89
all 38486
imp 38487 89
imp 38488 89
all 38489
imp 38490 89
imp 38491 89
all 38492
imp 38493 89
imp 38476 38494
imp 38495 89
imp 38472 38496
imp 38497 89
imp 38498 17478
imp 38499 89
imp 38500 89
all 38501
imp 38502 89
imp 38503 89
all 38504
imp 38505 89
imp 38506 89
all 38507
imp 38508 89
* 582 245
s 38510
= 918 38511
imp 38512 89
all 38513
imp 38514 89
* 1 38511
+ 38516 18
= 417 38517
imp 38518 89
all 38519
imp 38520 89
imp 38521 89
imp 38515 38522
imp 38523 89
imp 38524 89
imp 38509 38525
imp 38526 89
imp 38527 89
imp 38467 38528
imp 38529 89
imp 38530 89
all 38531
imp 38532 89
imp 38533 89
all 38534
imp 38535 89
= 174 419
imp 38537 89
all 38538
imp 38539 89
+ 425 17
= 424 38541
imp 38542 89
all 38543
imp 38544 89
imp 38545 89
imp 38540 38546
imp 38547 89
= 7452 399
imp 38549 89
all 38550
imp 38551 89
imp 38552 609
= 10239 988
imp 38554 89
all 38555
imp 38556 89
= 12163 630
imp 7495 22661
imp 38559 89
imp 38560 89
imp 38558 38561
imp 38562 89
imp 38563 89
all 38564
imp 38565 89
imp 38566 89
all 38567
imp 38568 89
imp 38569 89
all 38570
imp 38571 89
imp 38572 89
all 38573
imp 38574 89
imp 38557 38575
imp 38576 89
imp 38553 38577
imp 38578 89
imp 22686 7300
all 38580
all 38581
all 38582
all 38583
all 38584
imp 38585 22710
imp 38586 89
imp 38587 89
imp 393 38588
imp 38589 89
imp 38590 89
imp 377 38591
imp 38592 89
imp 38593 89
all 38594
imp 38595 89
imp 38596 89
all 38597
imp 38598 89
imp 38599 89
all 38600
imp 38601 89
imp 38602 89
all 38603
imp 38604 89
imp 38605 2782
imp 38606 89
imp 38607 89
imp 38579 38608
imp 38609 89
imp 38610 89
all 38611
imp 38612 89
imp 38613 89
all 38614
imp 38615 89
imp 38616 89
all 38617
imp 38618 89
= 918 451
imp 38620 89
all 38621
imp 38622 89
+ 456 18
= 424 38624
imp 38625 89
all 38626
imp 38627 89
imp 38628 89
imp 38623 38629
imp 38630 89
imp 38631 89
imp 38619 38632
imp 38633 89
imp 38634 89
imp 38548 38635
imp 38636 89
imp 38637 89
all 38638
imp 38639 89
imp 38640 89
all 38641
imp 38642 89
= 416 38454
imp 38644 89
all 38645
imp 38646 89
+ 38459 117
= 417 38648
imp 38649 89
all 38650
imp 38651 89
imp 38652 89
imp 38647 38653
imp 38654 89
s 140
+ 38656 1
= 38657 38511
imp 38658 89
all 38659
imp 38660 89
+ 38516 140
= 417 38662
imp 38663 89
all 38664
imp 38665 89
imp 38666 89
imp 38661 38667
imp 38668 89
imp 38669 89
imp 38509 38670
imp 38671 89
imp 38672 89
imp 38655 38673
imp 38674 89
imp 38675 89
all 38676
imp 38677 89
spec 38641 5 6095
spec 38676 1 6095
= 416 846
imp 38681 89
all 38682
imp 38683 89
= 244 603
imp 38685 89
all 38686
imp 38687 89
* 243 424
s 38689
= 7 38690
imp 38691 89
all 38692
imp 38693 89
* 1 38690
+ 38695 5
= 399 38696
imp 38697 89
all 38698
imp 38699 89
imp 38700 89
imp 38694 38701
imp 38702 89
= 7 38454
imp 38704 89
all 38705
imp 38706 89
+ 38459 5
= 417 38708
imp 38709 89
all 38710
imp 38711 89
imp 38712 89
imp 38707 38713
imp 38714 89
imp 38703 38715
imp 38688 38716
imp 3304 2005
all 38718
spec 38719 17 6095
spec 38717 5 38720
mp 38684 38721 6095
mp 38381 38722 6095
mp 341 6095 38723
mp 22599 6095 6095
+ 919 1
= 38726 846
imp 38727 89
all 38728
imp 38729 89
= 3538 603
imp 38731 89
all 38732
imp 38733 89
* 582 424
s 38735
= 7 38736
imp 38737 89
all 38738
imp 38739 89
* 1 38736
+ 38741 5
= 399 38742
imp 38743 89
all 38744
imp 38745 89
imp 38746 89
imp 38740 38747
imp 38748 89
= 7 38511
imp 38750 89
all 38751
imp 38752 89
+ 38516 5
= 417 38754
imp 38755 89
all 38756
imp 38757 89
imp 38758 89
imp 38753 38759
imp 38760 89
imp 38749 38761
imp 38734 38762
spec 38719 173 6095
spec 38763 8 38764
= 3538 6
imp 38766 89
all 38767
imp 38768 89
imp 34100 38769
spec 180 173 6095
spec 38770 406 38771
mp 27415 38772 6095
mp 38730 38765 38773
mp 38396 38774 6095
mp 934 38725 38775
intro 38776
mp 22601 38724 38777
intro 38778
mp 22604 38680 38779
intro 38780
mp 38678 38679 38781
intro 38782
intro 38783
mp 38396 6095 6095
intro 38785
intro 38786
mp 38398 6095 38787
intro 38788
dne 38789
mp 38396 38784 38790
intro 38791
intro 38725
intro 38793
mp 38398 6095 38794
intro 38795
dne 38796
mp 22599 38792 38797
intro 38798
mp 38399 6095 6095
intro 38800
intro 38801
mp 38401 6095 38802
intro 38803
dne 38804
mp 38399 38799 38805
intro 38806
mp 38381 6095 6095
intro 38808
intro 38809
mp 38401 6095 38810
intro 38811
dne 38812
mp 38381 38807 38813
intro 38814
mp 38402 38815 6095
mp 38643 6095 38816
intro 38817
gen 38818
mp 38404 6095 38819
intro 38820
dne 38821
mp 38536 6095 38822
intro 38823
gen 38824
mp 38407 38452 38825
intro 38826
dne 38827
intro 38828
= 8 399
imp 38830 89
all 38831
imp 38832 89
spec 215 1 6095
spec 214 424 38834
spec 1654 1 6095
spec 1653 424 38836
mp 5982 38837 6095
mp 38833 38835 38838
mp 38366 38839 6095
mp 4010 38829 38840
mp 22610 6095 38841
intro 38842
= 174 1750
imp 38844 89
all 38845
imp 38846 89
* 1 1750
+ 38848 17
= 417 38849
imp 38850 89
all 38851
imp 38852 89
imp 38853 89
imp 38847 38854
imp 38855 89
* 919 245
s 38857
= 918 38858
imp 38859 89
all 38860
imp 38861 89
* 1 38858
+ 38863 18
= 417 38864
imp 38865 89
all 38866
imp 38867 89
imp 38868 89
imp 38862 38869
imp 38870 89
imp 38871 89
imp 7424 38872
imp 38873 89
imp 38874 89
imp 38856 38875
imp 38876 89
imp 38877 89
all 38878
imp 38879 89
imp 38880 89
all 38881
imp 38882 89
subst 6844 1 424 6095 6852
= 978 690
imp 38885 89
all 38886
imp 38887 89
imp 38888 609
= 26875 479
imp 38890 89
all 38891
imp 38892 89
= 21464 988
= 244 4240
imp 38895 89
all 38896
imp 38897 89
+ 4245 132
= 17 38899
imp 38900 89
all 38901
imp 38902 89
imp 38903 89
imp 38898 38904
imp 38905 89
imp 38906 89
imp 4238 38907
imp 38908 89
imp 38909 89
imp 629 38910
imp 38911 89
imp 38912 89
all 38913
imp 38914 89
imp 38915 89
all 38916
imp 38917 89
imp 38918 758
imp 38919 89
imp 38920 89
imp 1024 38921
imp 38922 89
imp 38923 89
imp 38894 38924
imp 38925 89
imp 38926 89
all 38927
imp 38928 89
imp 38929 89
all 38930
imp 38931 89
imp 38932 89
all 38933
imp 38934 89
imp 38935 89
all 38936
imp 38937 89
imp 38893 38938
imp 38939 89
imp 38889 38940
imp 38941 89
imp 33438 1090
all 38943
all 38944
all 38945
all 38946
all 38947
imp 38948 33510
imp 38949 89
imp 38950 89
imp 393 38951
imp 38952 89
imp 38953 89
imp 377 38954
imp 38955 89
imp 38956 89
all 38957
imp 38958 89
imp 38959 89
all 38960
imp 38961 89
imp 38962 89
all 38963
imp 38964 89
imp 38965 89
all 38966
imp 38967 89
imp 38968 2782
imp 38969 89
imp 38970 89
imp 38942 38971
imp 38972 89
imp 38973 89
all 38974
imp 38975 89
imp 38976 89
all 38977
imp 38978 89
imp 38979 89
all 38980
imp 38981 89
s 10234
+ 38983 1
= 38984 4054
imp 38985 89
all 38986
imp 38987 89
+ 4059 10234
= 132 38989
imp 38990 89
all 38991
imp 38992 89
imp 38993 89
imp 38988 38994
imp 38995 89
imp 38996 89
imp 38982 38997
imp 38998 89
imp 38999 89
imp 3970 39000
imp 39001 89
imp 39002 89
all 39003
imp 39004 89
= 918 36593
imp 39006 89
all 39007
imp 39008 89
+ 36598 18
= 245 39010
imp 39011 89
all 39012
imp 39013 89
imp 39014 89
imp 39009 39015
imp 39016 89
imp 39017 89
imp 25245 39018
imp 39019 89
imp 39020 89
imp 36576 39021
imp 39022 89
imp 39023 89
all 39024
imp 39025 89
imp 39026 89
spec 39027 417 6095
* 1156 17
s 39029
= 2191 39030
imp 39031 89
all 39032
imp 39033 89
* 1 39030
+ 39035 424
= 117 39036
imp 39037 89
all 39038
imp 39039 89
imp 39040 89
imp 39034 39041
imp 39042 89
imp 23409 19263
imp 39044 89
imp 39045 89
imp 23383 39046
imp 39047 89
imp 39048 89
all 39049
imp 39050 89
imp 39051 89
all 39052
imp 39053 89
imp 39054 89
all 39055
imp 39056 89
* 5412 17
s 39058
= 38220 39059
imp 39060 89
all 39061
imp 39062 89
* 1 39059
+ 39064 38218
= 117 39065
imp 39066 89
all 39067
imp 39068 89
imp 39069 89
imp 39063 39070
imp 39071 89
imp 39072 89
imp 39057 39073
imp 39074 89
imp 39075 89
imp 39043 39076
imp 39077 89
spec 39003 245 6095
= 2191 35474
imp 39080 89
all 39081
imp 39082 89
+ 35479 424
= 245 39084
imp 39085 89
all 39086
imp 39087 89
imp 39088 89
imp 39083 39089
imp 39090 89
= 1157 1156
imp 39092 89
all 39093
imp 39094 89
= 7 35996
imp 39096 89
all 39097
imp 39098 89
+ 36001 5
= 417 39100
imp 39101 89
all 39102
imp 39103 89
imp 39104 89
imp 39099 39105
imp 39106 89
imp 39107 35560
imp 36557 39108
imp 1877 2019
imp 38178 39110
all 39111
spec 39112 424 6095
spec 39109 417 39113
spec 97 2190 6095
mp 39095 39114 39115
mp 39091 39116 6095
mp 39043 6095 39117
mp 39057 6095 6095
mp 39072 39119 6095
intro 39120
mp 39075 39118 39121
intro 39122
mp 39078 39079 39123
intro 39124
mp 39005 39028 39125
intro 39126
subst 38883 424 1 38884 39127
mp 22610 6095 39128
intro 39129
mp 38366 38843 39130
intro 39131
dne 39132
intro 39133
gen 39134
mp 23281 38365 39135
intro 39136
mp 38149 38364 39137
intro 39138
mp 38152 38324 39139
intro 39140
mp 38322 38323 39141
intro 39142
intro 39143
mp 38166 6095 6095
intro 39145
intro 39146
mp 38168 6095 39147
intro 39148
dne 39149
mp 38166 39144 39150
intro 39151
intro 38365
intro 39153
mp 38168 6095 39154
intro 39155
dne 39156
mp 38147 39152 39157
intro 39158
mp 38169 39159 6095
mp 38271 6095 39160
intro 39161
gen 39162
mp 38171 6095 39163
intro 39164
dne 39165
mp 38243 6095 39166
intro 39167
gen 39168
mp 38174 38217 39169
intro 39170
dne 39171
intro 39172
mp 4624 6095 6095
intro 39174
intro 39175
mp 4626 6095 39176
intro 39177
dne 39178
mp 4624 39173 39179
intro 39180
mp 2172 6095 6095
intro 39182
intro 39183
mp 4626 6095 39184
intro 39185
dne 39186
mp 2172 39181 39187
intro 39188
mp 4627 6095 6095
intro 39190
intro 39191
mp 4629 6095 39192
intro 39193
dne 39194
mp 4627 39189 39195
intro 39196
mp 4629 6095 36935
intro 39198
dne 39199
mp 393 39197 39200
intro 39201
mp 4630 39202 6095
mp 38158 6095 39203
intro 39204
gen 39205
mp 4632 6095 39206
intro 39207
dne 39208
mp 38133 6095 39209
intro 39210
gen 39211
mp 4635 6095 39212
intro 39213
dne 39214
intro 39215
intro 39216
gen 39217
gen 39218
gen 39219
gen 39220
gen 39221
mp 4671 38108 39222
intro 39223
= 0 386
imp 39225 89
all 39226
imp 39227 89
imp 39228 89
imp 384 39229
imp 39230 89
= 0 334
imp 39232 89
all 39233
imp 39234 89
imp 39235 89
imp 332 39236
imp 39237 89
= 1157 417
imp 39239 89
all 39240
imp 39241 89
imp 39242 609
= 611 399
imp 39244 89
all 39245
imp 39246 89
= 616 602
imp 1204 761
imp 39249 89
imp 39250 89
imp 39248 39251
imp 39252 89
imp 39253 89
all 39254
imp 39255 89
imp 39256 89
all 39257
imp 39258 89
imp 39259 89
all 39260
imp 39261 89
imp 39262 89
all 39263
imp 39264 89
imp 39247 39265
imp 39266 89
imp 39243 39267
imp 39268 89
imp 786 1308
all 39270
all 39271
all 39272
all 39273
all 39274
imp 39275 880
imp 39276 89
imp 39277 89
imp 393 39278
imp 39279 89
imp 39280 89
imp 377 39281
imp 39282 89
imp 39283 89
all 39284
imp 39285 89
imp 39286 89
all 39287
imp 39288 89
imp 39289 89
all 39290
imp 39291 89
imp 39292 89
all 39293
imp 39294 89
imp 39295 2782
imp 39296 89
imp 39297 89
imp 39269 39298
imp 39299 89
imp 39300 89
all 39301
imp 39302 89
imp 39303 89
all 39304
imp 39305 89
imp 39306 89
all 39307
imp 39308 89
= 0 927
imp 39310 89
all 39311
imp 39312 89
imp 39313 89
imp 925 39314
imp 39315 89
imp 39316 89
imp 39309 39317
imp 39318 89
imp 39319 89
imp 39238 39320
imp 39321 89
imp 39322 89
all 39323
imp 39324 89
imp 39325 89
all 39326
imp 39327 89
imp 1416 39328
all 39329
imp 39330 89
imp 39231 39331
imp 39332 89
imp 39333 89
imp 39231 39334
imp 39335 89
imp 39336 89
all 39337
imp 39338 89
spec 4593 0 6095
s 15857
= 378 39341
imp 39342 89
all 39343
imp 39344 89
* 1 39341
+ 39346 0
= 0 39347
imp 39348 89
all 39349
imp 39350 89
imp 39351 89
imp 39345 39352
imp 39353 89
* 266 0
s 39355
= 174 39356
imp 39357 89
all 39358
imp 39359 89
* 1 39356
+ 39361 17
= 0 39362
imp 39363 89
all 39364
imp 39365 89
imp 39366 89
imp 39360 39367
imp 39368 89
* 919 0
s 39370
= 918 39371
imp 39372 89
all 39373
imp 39374 89
* 1 39371
+ 39376 18
= 0 39377
imp 39378 89
all 39379
imp 39380 89
imp 39381 89
imp 39375 39382
imp 39383 89
imp 39384 89
imp 4650 39385
imp 39386 89
imp 39387 89
imp 39369 39388
imp 39389 89
imp 39390 89
all 39391
imp 39392 89
imp 39393 89
all 39394
imp 39395 89
imp 1416 39396
all 39397
imp 39398 89
imp 39354 39399
imp 39400 89
imp 39401 89
imp 39354 39402
imp 39403 89
spec 39337 0 6095
spec 1622 15857 6095
mp 39345 6095 39406
* 0 39341
+ 39408 0
= 0 39409
spec 39349 0 6095
= 1 39409
= 39409 1
+ 1 0
= 39409 39414
= 39408 1
* 0 51
spec 49 51 6095
= 39408 48
= 39341 198
refl 39341
law 39421
subst 39420 15857 0 15934 39422
refl 39408
law 39424
subst 39419 39341 51 39423 39425
subst 39416 39417 0 39418 39426
refl 39409
law 39428
subst 39415 39408 0 39427 39429
subst 39413 15929 0 15931 39430
subst 39412 39409 0 39431 39429
mp 39410 39411 39432
intro 39433
mp 39351 39407 39434
intro 39435
mp 39354 6095 39436
spec 186 1 6095
imp 102 191
imp 1603 39439
spec 34164 0 34165
spec 39440 1 39441
mp 1416 39442 6095
mp 102 39443 35267
mp 185 39438 39444
intro 39445
dne 39446
intro 39447
gen 39448
mp 39398 39437 39449
intro 39450
mp 39401 39437 39451
intro 39452
mp 39404 39405 39453
intro 39454
mp 39339 39340 39455
intro 39456
gen 39457
gen 39458
mp 4597 39224 39459
intro 39460
imp 960 89
all 39462
imp 39463 89
imp 4553 39464
all 39465
imp 1591 89
all 39467
imp 39468 89
ind 4553
spec 39467 0 6095
imp 3035 1555
imp 39472 89
imp 39473 89
all 39474
imp 39475 89
imp 39476 89
all 39477
imp 39478 89
imp 39479 89
all 39480
imp 39481 89
imp 39482 935
imp 39483 89
imp 39484 89
imp 341 39485
imp 39486 89
imp 39487 89
all 39488
imp 39489 89
imp 39490 89
all 39491
imp 39492 89
imp 1416 39493
all 39494
imp 39495 89
imp 393 39496
imp 39497 89
imp 39498 89
imp 393 39499
imp 39500 89
imp 39501 89
all 39502
imp 39503 89
imp 39504 89
all 39505
imp 39506 89
spec 3142 5 6095
spec 39507 1 39508
mp 3141 39471 39509
intro 39510
mp 39469 39470 39511
imp 30768 89
all 39513
imp 39514 89
imp 4494 89
all 39516
imp 1382 89
all 39518
imp 39519 89
imp 30884 89
all 39521
imp 39522 89
imp 30922 89
all 39524
imp 39525 89
= 27035 69
imp 39527 89
imp 22730 39528
imp 39529 89
imp 39530 89
imp 22682 39531
imp 39532 89
imp 39533 89
all 39534
imp 39535 89
imp 39536 89
all 39537
imp 39538 89
imp 39539 89
all 39540
imp 39541 89
spec 39524 69 6095
= 3797 3737
imp 39544 89
imp 1368 39545
imp 39546 89
imp 39547 89
imp 37780 39548
imp 39549 89
imp 39550 89
all 39551
imp 39552 89
imp 39553 89
all 39554
imp 39555 89
spec 39540 17 6095
= 1719 1719
imp 39558 89
imp 37854 39559
imp 39560 89
imp 39561 89
imp 37819 39562
imp 39563 89
imp 39564 89
all 39565
imp 39566 89
spec 39554 5 6095
= 69 69
imp 39569 89
imp 5248 39570
imp 39571 89
imp 39572 89
imp 5182 39573
imp 39574 89
spec 39565 1 6095
mp 39569 22390 30689
intro 39577
mp 39572 22406 39578
intro 39579
mp 39575 39576 39580
intro 39581
mp 39567 39568 39582
intro 39583
mp 39556 39557 39584
intro 39585
mp 39542 39543 39586
intro 39587
mp 39526 6095 39588
intro 39589
gen 39590
mp 37556 6095 39591
intro 39592
dne 39593
mp 39523 6095 39594
intro 39595
gen 39596
mp 37559 37732 39597
intro 39598
dne 39599
mp 39520 6095 39600
intro 39601
gen 39602
mp 37515 37551 39603
intro 39604
dne 39605
imp 15709 89
all 39607
imp 39608 89
spec 39607 8 6095
imp 37918 1144
imp 39611 89
imp 39612 89
imp 393 39613
imp 39614 89
imp 39615 89
all 39616
imp 39617 89
imp 39618 89
all 39619
imp 39620 89
imp 37943 5776
imp 39622 89
imp 39623 89
imp 393 39624
imp 39625 89
imp 39626 89
all 39627
imp 39628 89
imp 39629 89
all 39630
imp 39631 89
imp 1382 39632
imp 39621 39633
imp 37968 31132
imp 39635 89
imp 39636 89
imp 393 39637
imp 39638 89
imp 39639 89
all 39640
imp 39641 89
imp 39642 89
all 39643
imp 39644 89
imp 30884 39645
imp 30870 39646
all 39647
imp 4220 7240
all 39649
imp 39650 89
imp 2172 39651
imp 39652 89
imp 39653 89
imp 393 39654
imp 39655 89
imp 39656 89
all 39657
imp 39658 89
imp 39659 89
all 39660
imp 39661 89
imp 4515 7240
all 39663
imp 39664 89
imp 4511 39665
imp 39666 89
imp 39667 89
imp 393 39668
imp 39669 89
imp 39670 89
all 39671
imp 39672 89
imp 39673 89
all 39674
imp 39675 89
imp 1566 39676
imp 39662 39677
all 39678
all 39679
imp 4286 7329
imp 39681 89
imp 39682 89
all 39683
imp 39684 89
imp 39685 89
all 39686
imp 39687 89
imp 39688 89
all 39689
imp 39690 89
imp 39691 935
imp 39692 89
imp 39693 89
imp 341 39694
imp 39695 89
imp 39696 89
all 39697
imp 39698 89
imp 39699 89
all 39700
imp 39701 89
imp 4220 39702
all 39703
imp 39704 89
imp 2172 39705
imp 39706 89
imp 39707 89
imp 393 39708
imp 39709 89
imp 39710 89
all 39711
imp 39712 89
imp 39713 89
all 39714
imp 39715 89
imp 4414 905
imp 39717 89
imp 39718 89
all 39719
imp 39720 89
imp 39721 89
all 39722
imp 39723 89
imp 39724 89
all 39725
imp 39726 89
imp 4515 39702
all 39728
imp 39729 89
imp 4511 39730
imp 39731 89
imp 39732 89
imp 393 39733
imp 39734 89
imp 39735 89
all 39736
imp 39737 89
imp 39738 89
all 39739
imp 39740 89
imp 39727 39741
imp 39716 39742
all 39743
all 39744
all 39745
spec 4535 132 6095
spec 39746 117 39747
spec 39680 17 39748
spec 39648 5 39749
spec 39634 1 39750
mp 4392 39751 6095
mp 4494 39752 6095
mp 4529 39610 39753
intro 39754
mp 39609 6095 39755
intro 39756
gen 39757
mp 39517 39606 39758
intro 39759
dne 39760
mp 39515 6095 39761
intro 39762
gen 39763
mp 4552 6095 39764
intro 39765
dne 39766
intro 39767
gen 39768
mp 39466 39512 39769
gen 39770
gen 39771
mp 4556 39461 39772
intro 39773
imp 38122 5776
imp 39775 89
imp 39776 89
imp 393 39777
imp 39778 89
imp 39779 89
all 39780
imp 39781 89
imp 39782 89
all 39783
imp 39784 89
imp 38147 31132
imp 39786 89
imp 39787 89
imp 393 39788
imp 39789 89
imp 39790 89
all 39791
imp 39792 89
imp 39793 89
all 39794
imp 39795 89
imp 38232 31146
imp 39797 89
imp 39798 89
imp 393 39799
imp 39800 89
imp 39801 89
all 39802
imp 39803 89
imp 39804 89
all 39805
imp 39806 89
imp 7410 7737
all 39808
imp 39809 89
imp 38257 39810
imp 39811 89
imp 39812 89
imp 393 39813
imp 39814 89
imp 39815 89
all 39816
imp 39817 89
imp 39818 89
all 39819
imp 39820 89
imp 7229 38300
imp 39822 89
imp 39823 89
imp 38292 39824
imp 39825 89
imp 39826 89
all 39827
imp 39828 89
imp 39829 89
all 39830
imp 39831 89
imp 6978 39832
all 39833
imp 39834 89
imp 38285 39835
imp 39836 89
imp 39837 89
imp 38278 39838
imp 39839 89
imp 39840 89
all 39841
imp 39842 89
spec 39819 5 6095
spec 39841 1 6095
imp 7054 38397
imp 39846 89
imp 39847 89
imp 38381 39848
imp 39849 89
imp 39850 89
all 39851
imp 39852 89
imp 39853 89
all 39854
imp 7229 38438
imp 39856 89
imp 39857 89
imp 38422 39858
imp 39859 89
imp 39860 89
all 39861
imp 39862 89
imp 39863 89
all 39864
imp 39865 89
imp 5005 39866
spec 39867 1 6095
mp 4010 39868 6095
imp 38498 25171
imp 39870 89
imp 39871 89
all 39872
imp 39873 89
imp 39874 89
all 39875
imp 39876 89
imp 39877 89
all 39878
imp 39879 89
imp 39880 38525
imp 39881 89
imp 39882 89
imp 38467 39883
imp 39884 89
imp 39885 89
all 39886
imp 39887 89
imp 39888 89
all 39889
imp 39890 89
imp 38605 902
imp 39892 89
imp 39893 89
imp 38579 39894
imp 39895 89
imp 39896 89
all 39897
imp 39898 89
imp 39899 89
all 39900
imp 39901 89
imp 39902 89
all 39903
imp 39904 89
imp 39905 38632
imp 39906 89
imp 39907 89
imp 38548 39908
imp 39909 89
imp 39910 89
all 39911
imp 39912 89
imp 39913 89
all 39914
imp 39915 89
imp 39880 38670
imp 39917 89
imp 39918 89
imp 38655 39919
imp 39920 89
imp 39921 89
all 39922
imp 39923 89
spec 39914 5 6095
spec 39922 1 6095
mp 7054 6095 6095
mp 934 39927 38775
intro 39928
mp 7056 38724 39929
intro 39930
mp 7059 39926 39931
intro 39932
mp 39924 39925 39933
intro 39934
intro 39935
mp 39846 6095 38787
intro 39937
dne 39938
mp 38396 39936 39939
intro 39940
intro 39927
intro 39942
mp 39846 6095 39943
intro 39944
dne 39945
mp 7054 39941 39946
intro 39947
mp 39847 6095 6095
intro 39949
intro 39950
mp 39849 6095 39951
intro 39952
dne 39953
mp 39847 39948 39954
intro 39955
mp 39849 6095 38810
intro 39957
dne 39958
mp 38381 39956 39959
intro 39960
mp 39850 39961 6095
mp 39916 6095 39962
intro 39963
gen 39964
mp 39852 6095 39965
intro 39966
dne 39967
mp 39891 6095 39968
intro 39969
gen 39970
mp 39855 39869 39971
intro 39972
dne 39973
intro 39974
mp 4010 39975 38840
mp 7065 6095 39976
intro 39977
imp 7229 38872
imp 39979 89
imp 39980 89
imp 38856 39981
imp 39982 89
imp 39983 89
all 39984
imp 39985 89
imp 39986 89
all 39987
imp 39988 89
imp 38968 902
imp 39990 89
imp 39991 89
imp 38942 39992
imp 39993 89
imp 39994 89
all 39995
imp 39996 89
imp 39997 89
all 39998
imp 39999 89
imp 40000 89
all 40001
imp 40002 89
imp 40003 38997
imp 40004 89
imp 40005 89
imp 3970 40006
imp 40007 89
imp 40008 89
all 40009
imp 40010 89
imp 17659 39018
imp 40012 89
imp 40013 89
imp 36576 40014
imp 40015 89
imp 40016 89
all 40017
imp 40018 89
imp 40019 89
spec 40020 417 6095
imp 23409 26403
imp 40022 89
imp 40023 89
imp 23383 40024
imp 40025 89
imp 40026 89
all 40027
imp 40028 89
imp 40029 89
all 40030
imp 40031 89
imp 40032 89
all 40033
imp 40034 89
imp 40035 39073
imp 40036 89
imp 40037 89
imp 39043 40038
imp 40039 89
spec 40009 245 6095
mp 40035 6095 6095
mp 39072 40042 6095
intro 40043
mp 40037 39118 40044
intro 40045
mp 40040 40041 40046
intro 40047
mp 40011 40021 40048
intro 40049
subst 39989 424 1 38884 40050
mp 7065 6095 40051
intro 40052
mp 38366 39978 40053
intro 40054
dne 40055
intro 40056
gen 40057
mp 31131 38365 40058
intro 40059
mp 39787 38364 40060
intro 40061
mp 39790 39845 40062
intro 40063
mp 39843 39844 40064
intro 40065
intro 40066
mp 38166 40067 39150
intro 40068
mp 38147 40069 39157
intro 40070
mp 38169 40071 6095
mp 39821 6095 40072
intro 40073
gen 40074
mp 38171 6095 40075
intro 40076
dne 40077
mp 39807 6095 40078
intro 40079
gen 40080
mp 38174 38217 40081
intro 40082
dne 40083
intro 40084
mp 4380 6095 6095
intro 40086
intro 40087
mp 4382 6095 40088
intro 40089
dne 40090
mp 4380 40085 40091
intro 40092
mp 4382 6095 39184
intro 40094
dne 40095
mp 2172 40093 40096
intro 40097
mp 4383 6095 6095
intro 40099
intro 40100
mp 4385 6095 40101
intro 40102
dne 40103
mp 4383 40098 40104
intro 40105
mp 4385 6095 36935
intro 40107
dne 40108
mp 393 40106 40109
intro 40110
mp 4386 40111 6095
mp 39796 6095 40112
intro 40113
gen 40114
mp 4388 6095 40115
intro 40116
dne 40117
mp 39785 6095 40118
intro 40119
gen 40120
mp 4391 6095 40121
intro 40122
dne 40123
intro 40124
intro 40125
gen 40126
gen 40127
gen 40128
gen 40129
gen 40130
mp 4536 39774 40131
intro 40132
imp 4789 89
all 40134
imp 40135 89
imp 40136 89
all 40137
imp 40138 89
imp 4211 40139
all 40140
imp 572 89
all 40142
imp 40143 89
imp 40144 89
all 40145
imp 40146 89
ind 4211
imp 2609 32764
imp 40149 89
* 27923 132
+ 495 40151
+ 40152 27926
+ 117 27928
= 40153 40154
imp 40155 89
all 40156
imp 40157 89
imp 40158 89
all 40159
imp 40160 89
+ 3615 33631
+ 40162 27926
= 40163 32800
imp 40164 89
all 40165
imp 40166 89
imp 40167 89
all 40168
imp 40169 89
imp 40170 89
imp 40161 40171
imp 40172 89
imp 40173 89
imp 40150 40174
imp 40175 89
imp 464 40176
imp 449 40177
imp 433 40178
imp 415 40179
imp 398 40180
all 40181
all 40182
all 40183
all 40184
all 40185
imp 377 549
imp 40187 89
imp 40188 89
imp 40186 40189
imp 40190 89
imp 40191 89
imp 393 40192
imp 40193 89
imp 40194 89
imp 377 40195
imp 40196 89
imp 40197 89
all 40198
imp 40199 89
imp 40200 89
all 40201
imp 40202 89
imp 40203 89
all 40204
imp 40205 89
imp 40206 89
all 40207
imp 40208 89
imp 40209 89
all 40210
imp 40211 89
spec 40145 51 6095
spec 40210 0 6095
+ 495 3617
+ 40215 27926
= 40216 40154
imp 40217 89
all 40218
imp 40219 89
imp 40220 89
all 40221
imp 40222 89
+ 3630 33631
+ 40224 27926
= 40225 32800
imp 40226 89
all 40227
imp 40228 89
imp 40229 89
all 40230
imp 40231 89
imp 40232 89
imp 40223 40233
imp 40234 89
imp 40235 89
imp 40150 40236
imp 40237 89
imp 464 40238
imp 449 40239
imp 433 40240
imp 415 40241
imp 398 40242
all 40243
all 40244
all 40245
all 40246
all 40247
imp 40248 3661
imp 40249 89
imp 40250 89
imp 393 40251
imp 40252 89
imp 40253 89
imp 377 40254
imp 40255 89
imp 40256 89
all 40257
imp 40258 89
imp 40259 89
all 40260
imp 40261 89
imp 40262 89
all 40263
imp 40264 89
imp 40265 89
all 40266
imp 40267 89
+ 3618 484
= 40269 487
imp 40270 89
all 40271
imp 40272 89
imp 40273 89
all 40274
imp 40275 89
+ 3632 484
= 40277 499
imp 40278 89
all 40279
imp 40280 89
imp 40281 89
all 40282
imp 40283 89
imp 40284 89
imp 40276 40285
imp 40286 89
imp 40287 89
imp 476 40288
imp 40289 89
imp 464 40290
imp 449 40291
imp 433 40292
imp 415 40293
imp 398 40294
all 40295
all 40296
all 40297
all 40298
all 40299
imp 40300 3661
imp 40301 89
imp 40302 89
imp 393 40303
imp 40304 89
imp 40305 89
imp 377 40306
imp 40307 89
imp 40308 89
all 40309
imp 40310 89
imp 40311 89
all 40312
imp 40313 89
imp 40314 89
all 40315
imp 40316 89
imp 40317 89
all 40318
imp 40319 89
all 40320
spec 3683 17 6095
spec 40321 5 40322
spec 40268 1 40323
mp 3681 40214 40324
intro 40325
mp 40212 40213 40326
intro 40327
mp 40147 40148 40328
= 394 977
imp 40330 89
all 40331
imp 40332 89
imp 40333 31750
all 40334
all 40335
all 40336
all 40337
all 40338
* 5412 117
s 40340
= 524 40341
imp 40342 89
all 40343
imp 40344 89
* 1 40341
+ 40346 417
= 132 40347
imp 40348 89
all 40349
imp 40350 89
imp 40351 89
imp 40345 40352
imp 40353 89
= 394 6961
imp 40355 89
all 40356
imp 40357 89
+ 6966 245
= 17 40359
imp 40360 89
all 40361
imp 40362 89
imp 40363 89
imp 40358 40364
imp 40365 89
imp 40366 89
imp 40354 40367
imp 40368 89
imp 40369 89
imp 40339 40370
imp 40371 89
imp 40372 89
imp 393 40373
imp 40374 89
imp 40375 89
imp 377 40376
imp 40377 89
imp 40378 89
all 40379
imp 40380 89
imp 40381 89
all 40382
imp 40383 89
imp 40384 89
all 40385
imp 40386 89
imp 40387 89
all 40388
imp 40389 89
imp 40390 89
all 40391
imp 40392 89
imp 40393 89
all 40394
imp 40395 89
imp 4103 89
all 40397
imp 40398 89
imp 40399 89
all 40400
imp 40401 89
imp 5401 89
all 40403
imp 40404 89
imp 40405 89
all 40406
= 378 424
imp 40408 89
all 40409
imp 40410 89
* 5010 132
+ 5025 40412
+ 40413 5013
= 40414 5039
imp 40415 89
all 40416
imp 40417 89
imp 40418 89
all 40419
imp 40420 89
* 406 132
+ 20349 40422
+ 40423 5013
= 40424 5047
imp 40425 89
all 40426
imp 40427 89
imp 40428 89
all 40429
imp 40430 89
imp 40431 89
imp 40421 40432
imp 40433 89
imp 40434 89
imp 5008 40435
imp 40436 89
imp 40437 89
all 40438
imp 40439 89
imp 40440 89
all 40441
imp 40442 89
imp 40411 40443
= 378 399
imp 40445 89
all 40446
imp 40447 89
imp 23133 89
imp 2297 40449
imp 40450 89
* 845 245
* 10143 132
+ 40452 40453
+ 40454 27422
+ 117 27424
= 40455 40456
imp 40457 89
all 40458
imp 40459 89
imp 40460 89
all 40461
imp 40462 89
+ 28323 29072
+ 40464 27422
= 40465 33775
imp 40466 89
all 40467
imp 40468 89
imp 40469 89
all 40470
imp 40471 89
imp 40472 89
imp 40463 40473
imp 40474 89
imp 40475 89
imp 40451 40476
imp 40477 89
imp 40478 89
all 40479
imp 40480 89
imp 40481 89
all 40482
imp 40483 89
imp 40448 40484
all 40485
= 378 406
imp 40487 89
all 40488
imp 40489 89
imp 23311 89
imp 2262 40491
imp 40492 89
+ 3630 3859
+ 40494 27632
= 40495 33832
imp 40496 89
all 40497
imp 40498 89
imp 40499 89
all 40500
imp 40501 89
+ 3872 29062
+ 40503 27632
= 40504 33787
imp 40505 89
all 40506
imp 40507 89
imp 40508 89
all 40509
imp 40510 89
imp 40511 89
imp 40502 40512
imp 40513 89
imp 40514 89
imp 40493 40515
imp 40516 89
imp 40517 89
all 40518
imp 40519 89
imp 40520 89
all 40521
imp 40522 89
imp 40490 40523
all 40524
all 40525
= 378 845
imp 40527 89
all 40528
imp 40529 89
+ 3860 3619
= 40531 3622
imp 40532 89
all 40533
imp 40534 89
imp 40535 89
all 40536
imp 40537 89
+ 3874 3619
= 40539 3634
imp 40540 89
all 40541
imp 40542 89
imp 40543 89
all 40544
imp 40545 89
imp 40546 89
imp 40538 40547
imp 40548 89
imp 40549 89
imp 3614 40550
imp 40551 89
imp 40552 89
all 40553
imp 40554 89
imp 40555 89
all 40556
imp 40557 89
imp 40530 40558
all 40559
all 40560
all 40561
spec 3900 245 6095
spec 40562 132 40563
spec 40526 117 40564
spec 40486 5 40565
spec 40444 1 40566
mp 6207 40567 6095
= 524 27512
imp 40569 89
all 40570
imp 40571 89
+ 27517 417
= 132 40573
imp 40574 89
all 40575
imp 40576 89
imp 40577 89
imp 40572 40578
imp 40579 89
imp 40580 3561
imp 40581 89
imp 40582 89
imp 27510 40583
imp 40584 89
imp 40585 89
imp 393 40586
imp 40587 89
imp 40588 89
imp 377 40589
imp 40590 89
imp 40591 89
all 40592
imp 40593 89
imp 40594 89
all 40595
imp 40596 89
imp 40597 89
all 40598
imp 40599 89
imp 40600 89
all 40601
imp 40602 89
imp 40603 89
all 40604
imp 40605 89
imp 40606 89
all 40607
imp 40608 89
imp 27695 89
all 40610
imp 40611 89
imp 40612 89
all 40613
imp 40614 89
imp 27548 89
all 40616
imp 40617 89
spec 40613 5 6095
spec 40616 1 6095
= 2970 848
imp 40621 89
all 40622
imp 40623 89
+ 853 406
= 132 40625
imp 40626 89
all 40627
imp 40628 89
imp 40629 89
imp 40624 40630
imp 40631 89
= 1157 863
imp 40633 89
all 40634
imp 40635 89
+ 868 399
= 17 40637
imp 40638 89
all 40639
imp 40640 89
imp 40641 89
imp 40636 40642
imp 40643 89
imp 40644 89
imp 40632 40645
imp 40646 89
imp 40647 89
imp 35349 40648
imp 40649 89
imp 40650 89
imp 393 40651
imp 40652 89
imp 40653 89
imp 377 40654
imp 40655 89
imp 40656 89
all 40657
imp 40658 89
imp 40659 89
all 40660
imp 40661 89
imp 40662 89
all 40663
imp 40664 89
imp 40665 89
all 40666
imp 40667 89
imp 4998 5006
imp 40669 89
= 28325 5047
imp 40671 89
all 40672
imp 40673 89
imp 40674 89
all 40675
imp 40676 89
imp 40677 89
imp 28322 40678
imp 40679 89
imp 40680 27548
imp 40670 40681
imp 40668 40682
= 28342 40456
imp 40684 89
all 40685
imp 40686 89
imp 40687 89
all 40688
imp 40689 89
= 28352 33775
imp 40691 89
all 40692
imp 40693 89
imp 40694 89
all 40695
imp 40696 89
imp 40697 89
imp 40690 40698
imp 40699 89
imp 40700 27695
imp 40451 40701
imp 28441 40702
all 40703
= 2191 693
imp 40705 89
all 40706
imp 40707 89
+ 698 424
= 17 40709
imp 40710 89
all 40711
imp 40712 89
imp 40713 89
imp 40708 40714
imp 40715 89
imp 40716 89
imp 28453 40717
imp 40718 89
imp 40719 89
imp 27597 40720
imp 40721 89
imp 40722 89
imp 393 40723
imp 40724 89
imp 40725 89
imp 377 40726
imp 40727 89
imp 40728 89
all 40729
imp 40730 89
imp 40731 89
all 40732
imp 40733 89
imp 40734 89
all 40735
imp 40736 89
imp 40737 89
all 40738
imp 40739 89
* 602 399
* 12085 132
+ 40741 40742
+ 40743 27632
= 40744 33832
imp 40745 89
all 40746
imp 40747 89
imp 40748 89
all 40749
imp 40750 89
+ 33810 29062
+ 40752 27632
= 40753 33787
imp 40754 89
all 40755
imp 40756 89
imp 40757 89
all 40758
imp 40759 89
imp 40760 89
imp 40751 40761
imp 40762 89
= 524 32293
imp 40764 89
all 40765
imp 40766 89
+ 32298 417
= 132 40768
imp 40769 89
all 40770
imp 40771 89
imp 40772 89
imp 40767 40773
imp 40774 89
imp 40775 29872
imp 40776 89
imp 40777 89
imp 32291 40778
imp 40779 89
imp 40780 89
imp 393 40781
imp 40782 89
imp 40783 89
imp 377 40784
imp 40785 89
imp 40786 89
all 40787
imp 40788 89
imp 40789 89
all 40790
imp 40791 89
imp 40792 89
all 40793
imp 40794 89
imp 40795 89
all 40796
imp 40797 89
imp 40763 40798
imp 40493 40799
imp 40740 40800
all 40801
all 40802
imp 3644 32384
imp 3614 40804
imp 33295 40805
all 40806
all 40807
all 40808
imp 27890 3986
imp 40810 89
imp 40811 89
imp 393 40812
imp 40813 89
imp 40814 89
imp 377 40815
imp 40816 89
imp 40817 89
all 40818
imp 40819 89
imp 40820 89
all 40821
imp 40822 89
imp 40823 89
all 40824
imp 40825 89
imp 40826 89
all 40827
imp 40828 89
imp 4046 27884
all 40830
all 40831
all 40832
all 40833
all 40834
imp 40835 4083
imp 40836 89
imp 40837 89
imp 393 40838
imp 40839 89
imp 40840 89
imp 377 40841
imp 40842 89
imp 40843 89
all 40844
imp 40845 89
imp 40846 89
all 40847
imp 40848 89
imp 40849 89
all 40850
imp 40851 89
imp 40852 89
all 40853
imp 40854 89
imp 40173 40855
imp 40150 40856
imp 40829 40857
all 40858
all 40859
all 40860
all 40861
imp 28066 3986
imp 40863 89
imp 40864 89
imp 393 40865
imp 40866 89
imp 40867 89
imp 377 40868
imp 40869 89
imp 40870 89
all 40871
imp 40872 89
imp 40873 89
all 40874
imp 40875 89
imp 40876 89
all 40877
imp 40878 89
imp 40879 89
all 40880
imp 40881 89
+ 477 4016
+ 40883 484
= 40884 487
imp 40885 89
all 40886
imp 40887 89
imp 40888 89
all 40889
imp 40890 89
+ 3857 496
+ 40892 484
= 40893 499
imp 40894 89
all 40895
imp 40896 89
imp 40897 89
all 40898
imp 40899 89
imp 40900 89
imp 40891 40901
imp 40902 89
imp 4046 28060
all 40904
all 40905
all 40906
all 40907
all 40908
imp 40909 4083
imp 40910 89
imp 40911 89
imp 393 40912
imp 40913 89
imp 40914 89
imp 377 40915
imp 40916 89
imp 40917 89
all 40918
imp 40919 89
imp 40920 89
all 40921
imp 40922 89
imp 40923 89
all 40924
imp 40925 89
imp 40926 89
all 40927
imp 40928 89
imp 40903 40929
imp 476 40930
imp 40882 40931
all 40932
all 40933
all 40934
all 40935
all 40936
imp 28233 3986
imp 40938 89
imp 40939 89
imp 393 40940
imp 40941 89
imp 40942 89
imp 377 40943
imp 40944 89
imp 40945 89
all 40946
imp 40947 89
imp 40948 89
all 40949
imp 40950 89
imp 40951 89
all 40952
imp 40953 89
imp 40954 89
all 40955
imp 40956 89
+ 4017 4130
= 40958 4133
imp 40959 89
all 40960
imp 40961 89
imp 40962 89
all 40963
imp 40964 89
+ 4030 4130
= 40966 4144
imp 40967 89
all 40968
imp 40969 89
imp 40970 89
all 40971
imp 40972 89
imp 40973 89
imp 40965 40974
imp 40975 89
imp 4046 28227
all 40977
all 40978
all 40979
all 40980
all 40981
imp 40982 4083
imp 40983 89
imp 40984 89
imp 393 40985
imp 40986 89
imp 40987 89
imp 377 40988
imp 40989 89
imp 40990 89
all 40991
imp 40992 89
imp 40993 89
all 40994
imp 40995 89
imp 40996 89
all 40997
imp 40998 89
imp 40999 89
all 41000
imp 41001 89
imp 40976 41002
imp 4125 41003
imp 40957 41004
all 41005
all 41006
all 41007
all 41008
all 41009
all 41010
spec 4113 424 6095
spec 41011 417 41012
spec 40937 245 41013
spec 40862 132 41014
spec 40809 117 41015
spec 40803 17 41016
spec 40704 5 41017
spec 40683 1 41018
mp 4006 41019 6095
mp 4013 41020 6095
mp 4042 41021 6095
mp 4103 40620 41022
intro 41023
mp 40618 40619 41024
intro 41025
intro 41026
mp 4042 6095 6095
intro 41028
intro 41029
mp 5400 6095 41030
intro 41031
dne 41032
mp 4042 41027 41033
intro 41034
mp 4013 6095 6095
intro 41036
intro 41037
mp 5400 6095 41038
intro 41039
dne 41040
mp 4013 41035 41041
intro 41042
mp 5401 41043 6095
mp 40615 6095 41044
intro 41045
gen 41046
mp 40404 6095 41047
intro 41048
dne 41049
mp 40609 6095 41050
intro 41051
gen 41052
mp 40407 40568 41053
intro 41054
dne 41055
mp 40402 6095 41056
intro 41057
gen 41058
mp 4207 6095 41059
intro 41060
dne 41061
mp 40396 6095 41062
intro 41063
gen 41064
mp 4210 6095 41065
intro 41066
dne 41067
intro 41068
gen 41069
mp 40141 40329 41070
intro 41071
gen 41072
gen 41073
gen 41074
mp 4216 40133 41075
intro 41076
= 524 3310
imp 41078 89
all 41079
imp 41080 89
+ 3315 417
= 17 41082
imp 41083 89
all 41084
imp 41085 89
imp 41086 89
imp 41081 41087
imp 41088 89
imp 41089 89
imp 27525 41090
imp 41091 89
imp 41092 89
imp 27510 41093
imp 41094 89
imp 41095 89
imp 393 41096
imp 41097 89
imp 41098 89
imp 377 41099
imp 41100 89
imp 41101 89
all 41102
imp 41103 89
imp 41104 89
all 41105
imp 41106 89
imp 41107 89
all 41108
imp 41109 89
imp 41110 89
all 41111
imp 41112 89
imp 18561 89
imp 32306 41114
imp 41115 89
imp 41116 89
imp 32291 41117
imp 41118 89
imp 41119 89
imp 393 41120
imp 41121 89
imp 41122 89
imp 377 41123
imp 41124 89
imp 41125 89
all 41126
imp 41127 89
imp 41128 89
all 41129
imp 41130 89
imp 41131 89
all 41132
imp 41133 89
imp 41134 89
all 41135
imp 41136 89
= 1417 16138
imp 41138 89
all 41139
imp 41140 89
+ 16143 845
= 132 41142
imp 41143 89
all 41144
imp 41145 89
imp 41146 89
imp 41141 41147
imp 41148 89
imp 18671 89
imp 41149 41150
imp 41151 89
imp 41152 89
imp 32364 41153
imp 41154 89
imp 41155 89
imp 393 41156
imp 41157 89
imp 41158 89
imp 377 41159
imp 41160 89
imp 41161 89
all 41162
imp 41163 89
imp 41164 89
all 41165
imp 41166 89
imp 41167 89
all 41168
imp 41169 89
imp 41170 89
all 41171
imp 41172 89
= 1157 3376
imp 41174 89
all 41175
imp 41176 89
+ 3381 399
= 17 41178
imp 41179 89
all 41180
imp 41181 89
imp 41182 89
imp 41177 41183
imp 41184 89
imp 3370 1973
all 41186
all 41187
imp 41188 89
imp 41185 41189
imp 41190 89
imp 41191 89
all 41192
imp 41193 89
imp 41194 89
all 41195
= 416 18518
imp 41197 89
all 41198
imp 41199 89
+ 18523 117
= 17 41201
imp 41202 89
all 41203
imp 41204 89
imp 41205 89
imp 41200 41206
imp 41207 89
imp 2004 312
imp 6333 41209
all 41210
all 41211
imp 41212 89
imp 41208 41213
imp 41214 89
imp 41215 89
all 41216
imp 41217 89
imp 41218 89
all 41219
imp 41220 89
* 173 406
s 41222
= 7 41223
imp 41224 89
all 41225
imp 41226 89
* 1 41223
+ 41228 5
= 845 41229
imp 41230 89
all 41231
imp 41232 89
imp 41233 89
imp 41227 41234
imp 41235 89
imp 41236 312
imp 1957 41237
all 41238
all 41239
imp 41240 89
imp 1953 41241
imp 41242 89
imp 41243 89
all 41244
imp 41245 89
imp 41246 89
all 41247
imp 41248 89
all 41249
= 602 1965
imp 41251 89
all 41252
imp 41253 89
imp 41254 89
imp 1963 41255
imp 41256 89
imp 41257 312
imp 1957 41258
all 41259
all 41260
imp 41261 89
imp 1953 41262
imp 41263 89
imp 41264 89
all 41265
imp 41266 89
imp 41267 89
all 41268
imp 41269 89
all 41270
all 41271
spec 1988 117 6095
spec 41272 17 41273
spec 41250 1156 41274
spec 41221 245 41275
imp 16476 27884
all 41277
all 41278
all 41279
all 41280
all 41281
= 604 16484
imp 41283 89
all 41284
imp 41285 89
+ 16489 602
= 132 41287
imp 41288 89
all 41289
imp 41290 89
imp 41291 89
imp 41286 41292
imp 41293 89
imp 18843 89
imp 41294 41295
imp 41296 89
imp 41297 89
imp 41282 41298
imp 41299 89
imp 41300 89
imp 393 41301
imp 41302 89
imp 41303 89
imp 377 41304
imp 41305 89
imp 41306 89
all 41307
imp 41308 89
imp 41309 89
all 41310
imp 41311 89
imp 41312 89
all 41313
imp 41314 89
imp 41315 89
all 41316
imp 41317 89
imp 16953 28694
all 41319
all 41320
all 41321
all 41322
all 41323
= 4221 16961
imp 41325 89
all 41326
imp 41327 89
+ 16966 690
= 132 41329
imp 41330 89
all 41331
imp 41332 89
imp 41333 89
imp 41328 41334
imp 41335 89
= 604 8625
imp 41337 89
all 41338
imp 41339 89
+ 8630 602
= 17 41341
imp 41342 89
all 41343
imp 41344 89
imp 41345 89
imp 41340 41346
imp 41347 89
imp 41348 89
imp 41336 41349
imp 41350 89
imp 41351 89
imp 41324 41352
imp 41353 89
imp 41354 89
imp 393 41355
imp 41356 89
imp 41357 89
imp 377 41358
imp 41359 89
imp 41360 89
all 41361
imp 41362 89
imp 41363 89
all 41364
imp 41365 89
imp 41366 89
all 41367
imp 41368 89
imp 41369 89
all 41370
imp 41371 89
imp 2652 1973
all 41373
all 41374
imp 41375 89
imp 18671 41376
imp 41377 89
imp 41378 89
all 41379
imp 41380 89
imp 41381 89
all 41382
= 416 5430
imp 41384 89
all 41385
imp 41386 89
+ 5435 117
= 17 41388
imp 41389 89
all 41390
imp 41391 89
imp 41392 89
imp 41387 41393
imp 41394 89
imp 5186 41209
all 41396
all 41397
imp 41398 89
imp 41395 41399
imp 41400 89
imp 41401 89
all 41402
imp 41403 89
imp 41404 89
all 41405
imp 41406 89
spec 41250 846 41274
spec 41407 417 41408
imp 17195 28805
all 41410
all 41411
all 41412
all 41413
all 41414
= 978 17203
imp 41416 89
all 41417
imp 41418 89
+ 17208 479
= 132 41420
imp 41421 89
all 41422
imp 41423 89
imp 41424 89
imp 41419 41425
imp 41426 89
= 4221 9288
imp 41428 89
all 41429
imp 41430 89
+ 9293 690
= 17 41432
imp 41433 89
all 41434
imp 41435 89
imp 41436 89
imp 41431 41437
imp 41438 89
imp 41439 89
imp 41427 41440
imp 41441 89
imp 41442 89
imp 41415 41443
imp 41444 89
imp 41445 89
imp 393 41446
imp 41447 89
imp 41448 89
imp 377 41449
imp 41450 89
imp 41451 89
all 41452
imp 41453 89
imp 41454 89
all 41455
imp 41456 89
imp 41457 89
all 41458
imp 41459 89
imp 41460 89
all 41461
imp 41462 89
imp 13285 33566
all 41464
all 41465
all 41466
all 41467
all 41468
imp 41469 13322
imp 41470 89
imp 41471 89
imp 393 41472
imp 41473 89
imp 41474 89
imp 377 41475
imp 41476 89
imp 41477 89
all 41478
imp 41479 89
imp 41480 89
all 41481
imp 41482 89
imp 41483 89
all 41484
imp 41485 89
imp 41486 89
all 41487
imp 41488 89
= 424 370
imp 41490 89
all 41491
imp 41492 89
imp 41493 89
imp 368 41494
imp 41495 89
= 690 408
imp 41497 89
all 41498
imp 41499 89
imp 41500 89
imp 405 41501
imp 41502 89
= 690 442
imp 41504 89
all 41505
imp 41506 89
imp 41507 89
imp 440 41508
imp 41509 89
imp 41510 28802
imp 433 41511
imp 41503 41512
imp 17195 41513
all 41514
all 41515
all 41516
all 41517
all 41518
= 424 41420
imp 41520 89
all 41521
imp 41522 89
imp 41523 89
imp 41419 41524
imp 41525 89
imp 41526 41440
imp 41527 89
imp 41528 89
imp 41519 41529
imp 41530 89
imp 41531 89
imp 393 41532
imp 41533 89
imp 41534 89
imp 41496 41535
imp 41536 89
imp 41537 89
all 41538
imp 41539 89
imp 41540 89
all 41541
imp 41542 89
imp 41543 89
all 41544
imp 41545 89
spec 41487 117 6095
imp 35972 28691
imp 433 41548
imp 35945 41549
imp 16953 41550
all 41551
all 41552
all 41553
all 41554
all 41555
* 8623 245
s 41557
= 4221 41558
imp 41559 89
all 41560
imp 41561 89
* 1 41558
+ 41563 690
= 417 41564
imp 41565 89
all 41566
imp 41567 89
imp 41568 89
imp 41562 41569
imp 41570 89
imp 41571 41349
imp 41572 89
imp 41573 89
imp 41556 41574
imp 41575 89
imp 41576 89
imp 393 41577
imp 41578 89
imp 41579 89
imp 35918 41580
imp 41581 89
imp 41582 89
all 41583
imp 41584 89
imp 41585 89
all 41586
imp 41587 89
spec 41544 17 6095
= 362 38329
imp 41590 89
all 41591
imp 41592 89
+ 38334 51
= 245 41594
imp 41595 89
all 41596
imp 41597 89
imp 41598 89
imp 41593 41599
imp 41600 89
* 246 406
s 41602
= 244 41603
imp 41604 89
all 41605
imp 41606 89
* 1 41603
+ 41608 132
= 845 41609
imp 41610 89
all 41611
imp 41612 89
imp 41613 89
imp 41607 41614
imp 41615 89
= 399 426
imp 41617 89
all 41618
imp 41619 89
imp 41620 89
imp 423 41621
imp 41622 89
* 434 406
s 41624
= 174 41625
imp 41626 89
all 41627
imp 41628 89
* 1 41625
+ 41630 17
= 845 41631
imp 41632 89
all 41633
imp 41634 89
imp 41635 89
imp 41629 41636
imp 41637 89
= 399 457
imp 41639 89
all 41640
imp 41641 89
imp 41642 89
imp 455 41643
imp 41644 89
imp 41645 27880
imp 41638 41646
imp 41623 41647
imp 41616 41648
imp 16476 41649
all 41650
all 41651
all 41652
all 41653
all 41654
* 5428 132
s 41656
= 604 41657
imp 41658 89
all 41659
imp 41660 89
* 1 41657
+ 41662 602
= 245 41663
imp 41664 89
all 41665
imp 41666 89
imp 41667 89
imp 41661 41668
imp 41669 89
= 117 18836
imp 41671 89
all 41672
imp 41673 89
imp 41674 89
imp 18835 41675
imp 41676 89
imp 41677 89
imp 41670 41678
imp 41679 89
imp 41680 89
imp 41655 41681
imp 41682 89
imp 41683 89
imp 38278 41684
imp 41685 89
imp 41686 89
imp 41601 41687
imp 41688 89
imp 41689 89
all 41690
imp 41691 89
spec 41586 5 6095
spec 41690 1 6095
= 378 977
imp 41695 89
all 41696
imp 41697 89
= 378 1177
imp 41699 89
all 41700
imp 41701 89
s 13661
= 7 41703
imp 41704 89
all 41705
imp 41706 89
* 1 41703
+ 41708 5
= 406 41709
imp 41710 89
all 41711
imp 41712 89
imp 41713 89
imp 41707 41714
imp 41715 89
imp 41716 38342
imp 41702 41717
imp 41236 35502
imp 2652 41719
all 41720
spec 41721 0 6095
spec 41718 51 41722
spec 1622 690 6095
mp 41698 41723 41724
mp 35713 41725 6095
mp 377 6095 41726
= 378 35905
imp 41728 89
all 41729
imp 41730 89
+ 35910 0
= 417 41732
imp 41733 89
all 41734
imp 41735 89
imp 41736 89
imp 41731 41737
imp 41738 89
= 7 35787
imp 41740 89
all 41741
imp 41742 89
+ 35792 5
= 424 41744
imp 41745 89
all 41746
imp 41747 89
imp 41748 89
imp 41743 41749
imp 41750 89
imp 41751 38356
imp 41702 41752
spec 41374 0 6095
spec 41753 0 41754
mp 41698 41755 41724
mp 41739 41756 6095
mp 393 6095 41757
= 132 658
imp 41759 89
= 7 35959
imp 41761 89
all 41762
imp 41763 89
+ 35964 5
= 602 41765
imp 41766 89
all 41767
imp 41768 89
imp 41769 89
imp 41764 41770
imp 41771 89
= 416 35932
imp 41773 89
all 41774
imp 41775 89
+ 35937 117
= 602 41777
imp 41778 89
all 41779
imp 41780 89
imp 41781 89
imp 41776 41782
imp 41783 89
= 524 630
imp 41785 89
all 41786
imp 41787 89
* 523 479
s 41789
= 394 41790
imp 41791 89
all 41792
imp 41793 89
* 1 41790
+ 41795 245
= 465 41796
imp 41797 89
all 41798
imp 41799 89
imp 41800 89
imp 41794 41801
imp 41802 89
= 244 36029
imp 41804 89
all 41805
imp 41806 89
+ 36034 132
= 690 41808
imp 41809 89
all 41810
imp 41811 89
imp 41812 89
imp 41807 41813
imp 41814 89
* 5643 479
s 41816
= 416 41817
imp 41818 89
all 41819
imp 41820 89
* 1 41817
+ 41822 117
= 465 41823
imp 41824 89
all 41825
imp 41826 89
imp 41827 89
imp 41821 41828
imp 41829 89
= 7 36059
imp 41831 89
all 41832
imp 41833 89
+ 36064 5
= 690 41835
imp 41836 89
all 41837
imp 41838 89
imp 41839 89
imp 41834 41840
imp 41841 89
= 416 804
imp 41843 89
all 41844
imp 41845 89
imp 41846 27846
imp 41847 89
* 804 417
* 27850 245
+ 41849 41850
+ 41851 27853
+ 132 27855
= 41852 41853
imp 41854 89
all 41855
imp 41856 89
imp 41857 89
all 41858
imp 41859 89
* 787 417
+ 41861 27849
+ 41862 27853
= 41863 27867
imp 41864 89
all 41865
imp 41866 89
imp 41867 89
all 41868
imp 41869 89
imp 41870 89
imp 41860 41871
imp 41872 89
imp 41873 89
imp 41848 41874
imp 41875 89
imp 41842 41876
imp 41830 41877
imp 41815 41878
imp 41803 41879
imp 41788 41880
= 2191 1484
imp 41882 89
all 41883
imp 41884 89
* 2190 465
s 41886
= 524 41887
imp 41888 89
all 41889
imp 41890 89
* 1 41887
+ 41892 417
= 483 41893
imp 41894 89
all 41895
imp 41896 89
imp 41897 89
imp 41891 41898
imp 41899 89
= 394 36125
imp 41901 89
all 41902
imp 41903 89
+ 36130 245
= 479 41905
imp 41906 89
all 41907
imp 41908 89
imp 41909 89
imp 41904 41910
imp 41911 89
* 4735 465
s 41913
= 174 41914
imp 41915 89
all 41916
imp 41917 89
* 1 41914
+ 41919 17
= 483 41920
imp 41921 89
all 41922
imp 41923 89
imp 41924 89
imp 41918 41925
imp 41926 89
= 7 36155
imp 41928 89
all 41929
imp 41930 89
+ 36160 5
= 479 41932
imp 41933 89
all 41934
imp 41935 89
imp 41936 89
imp 41931 41937
imp 41938 89
* 1046 424
* 28665 417
+ 41940 41941
+ 41942 28029
= 41943 28032
imp 41944 89
all 41945
imp 41946 89
imp 41947 89
all 41948
imp 41949 89
* 804 424
* 1046 417
+ 41951 41952
+ 41953 28029
= 41954 28043
imp 41955 89
all 41956
imp 41957 89
imp 41958 89
all 41959
imp 41960 89
imp 41961 89
imp 41950 41962
imp 41963 89
imp 41964 89
imp 28026 41965
imp 41966 89
imp 41939 41967
imp 41927 41968
imp 41912 41969
imp 41900 41970
imp 41885 41971
all 41972
= 1157 787
imp 41974 89
all 41975
imp 41976 89
* 1156 483
s 41978
= 2191 41979
imp 41980 89
all 41981
imp 41982 89
* 1 41979
+ 41984 424
= 988 41985
imp 41986 89
all 41987
imp 41988 89
imp 41989 89
imp 41983 41990
imp 41991 89
= 416 36220
imp 41993 89
all 41994
imp 41995 89
+ 36225 117
= 465 41997
imp 41998 89
all 41999
imp 42000 89
imp 42001 89
imp 41996 42002
imp 42003 89
* 5412 483
s 42005
= 174 42006
imp 42007 89
all 42008
imp 42009 89
* 1 42006
+ 42011 17
= 988 42012
imp 42013 89
all 42014
imp 42015 89
imp 42016 89
imp 42010 42017
imp 42018 89
= 7 36250
imp 42020 89
all 42021
imp 42022 89
+ 36255 5
= 465 42024
imp 42025 89
all 42026
imp 42027 89
imp 42028 89
imp 42023 42029
imp 42030 89
* 1059 399
+ 42032 28776
+ 42033 28198
= 42034 28201
imp 42035 89
all 42036
imp 42037 89
imp 42038 89
all 42039
imp 42040 89
* 1046 399
+ 42042 28786
+ 42043 28198
= 42044 28210
imp 42045 89
all 42046
imp 42047 89
imp 42048 89
all 42049
imp 42050 89
imp 42051 89
imp 42041 42052
imp 42053 89
imp 42054 89
imp 28197 42055
imp 42056 89
imp 42031 42057
imp 42019 42058
imp 42004 42059
imp 41992 42060
imp 41977 42061
all 42062
all 42063
= 2970 804
imp 42065 89
all 42066
imp 42067 89
* 2266 988
s 42069
= 244 42070
imp 42071 89
all 42072
imp 42073 89
* 1 42070
+ 42075 132
= 658 42076
imp 42077 89
all 42078
imp 42079 89
imp 42080 89
imp 42074 42081
imp 42082 89
= 416 36317
imp 42084 89
all 42085
imp 42086 89
+ 36322 117
= 483 42088
imp 42089 89
all 42090
imp 42091 89
imp 42092 89
imp 42087 42093
imp 42094 89
* 3486 988
s 42096
= 174 42097
imp 42098 89
all 42099
imp 42100 89
* 1 42097
+ 42102 17
= 658 42103
imp 42104 89
all 42105
imp 42106 89
imp 42107 89
imp 42101 42108
imp 42109 89
= 7 36347
imp 42111 89
all 42112
imp 42113 89
+ 36352 5
= 483 42115
imp 42116 89
all 42117
imp 42118 89
imp 42119 89
imp 42114 42120
imp 42121 89
imp 42122 33562
imp 42110 42123
imp 42095 42124
imp 42083 42125
imp 42068 42126
all 42127
all 42128
all 42129
* 246 658
s 42131
= 244 42132
imp 42133 89
all 42134
imp 42135 89
* 1 42132
+ 42137 132
= 1267 42138
imp 42139 89
all 42140
imp 42141 89
imp 42142 89
imp 42136 42143
imp 42144 89
= 416 36385
imp 42146 89
all 42147
imp 42148 89
+ 36390 117
= 988 42150
imp 42151 89
all 42152
imp 42153 89
imp 42154 89
imp 42149 42155
imp 42156 89
* 434 658
s 42158
= 174 42159
imp 42160 89
all 42161
imp 42162 89
* 1 42159
+ 42164 17
= 1267 42165
imp 42166 89
all 42167
imp 42168 89
imp 42169 89
imp 42163 42170
imp 42171 89
= 7 36415
imp 42173 89
all 42174
imp 42175 89
+ 36420 5
= 988 42177
imp 42178 89
all 42179
imp 42180 89
imp 42181 89
imp 42176 42182
imp 42183 89
* 7158 245
* 478 6719
* 42186 132
+ 42185 42187
+ 42188 28959
= 42189 28962
imp 42190 89
all 42191
imp 42192 89
imp 42193 89
all 42194
imp 42195 89
* 7158 132
+ 28865 42197
+ 42198 28959
= 42199 28971
imp 42200 89
all 42201
imp 42202 89
imp 42203 89
all 42204
imp 42205 89
imp 42206 89
imp 42196 42207
imp 42208 89
imp 42209 89
imp 28958 42210
imp 42211 89
imp 42184 42212
imp 42172 42213
imp 42157 42214
imp 42145 42215
imp 12383 42216
all 42217
all 42218
all 42219
all 42220
spec 42221 132 6095
spec 42130 117 42222
spec 42064 17 42223
spec 41973 5 42224
spec 41881 1 42225
mp 22844 42226 6095
* 173 465
s 42228
= 7 42229
imp 42230 89
all 42231
imp 42232 89
* 1 42229
+ 42234 5
= 483 42235
imp 42236 89
all 42237
imp 42238 89
imp 42239 89
imp 42233 42240
imp 42241 89
* 173 845
s 42243
= 7 42244
imp 42245 89
all 42246
imp 42247 89
* 1 42244
+ 42249 5
= 602 42250
imp 42251 89
all 42252
imp 42253 89
imp 42254 89
imp 42248 42255
imp 42256 89
imp 42242 42257
imp 1489 42258
all 42259
all 42260
* 173 483
s 42262
= 7 42263
imp 42264 89
all 42265
imp 42266 89
* 1 42263
+ 42268 5
= 988 42269
imp 42270 89
all 42271
imp 42272 89
imp 42273 89
imp 42267 42274
imp 42275 89
* 173 602
s 42277
= 7 42278
imp 42279 89
all 42280
imp 42281 89
* 1 42278
+ 42283 5
= 690 42284
imp 42285 89
all 42286
imp 42287 89
imp 42288 89
imp 42282 42289
imp 42290 89
imp 42276 42291
imp 792 42292
all 42293
all 42294
= 524 997
imp 42296 89
all 42297
imp 42298 89
= 7 36044
imp 42300 89
all 42301
imp 42302 89
+ 36049 5
= 845 42304
imp 42305 89
all 42306
imp 42307 89
imp 42308 89
imp 42303 42309
imp 42310 89
= 7 41790
imp 42312 89
all 42313
imp 42314 89
+ 41795 5
= 465 42316
imp 42317 89
all 42318
imp 42319 89
imp 42320 89
imp 42315 42321
imp 42322 89
imp 42311 42323
imp 42299 42324
imp 42295 42325
* 173 988
s 42327
= 7 42328
imp 42329 89
all 42330
imp 42331 89
* 1 42328
+ 42333 5
= 658 42334
imp 42335 89
all 42336
imp 42337 89
imp 42338 89
imp 42332 42339
imp 42340 89
* 173 690
s 42342
= 7 42343
imp 42344 89
all 42345
imp 42346 89
* 1 42343
+ 42348 5
= 479 42349
imp 42350 89
all 42351
imp 42352 89
imp 42353 89
imp 42347 42354
imp 42355 89
imp 42341 42356
imp 4290 42357
all 42358
all 42359
imp 42257 42242
imp 1489 42361
imp 42360 42362
all 42363
* 173 658
s 42365
= 7 42366
imp 42367 89
all 42368
imp 42369 89
* 1 42366
+ 42371 5
= 1267 42372
imp 42373 89
all 42374
imp 42375 89
imp 42376 89
imp 42370 42377
imp 42378 89
* 173 479
s 42380
= 7 42381
imp 42382 89
all 42383
imp 42384 89
* 1 42381
+ 42386 5
= 465 42387
imp 42388 89
all 42389
imp 42390 89
imp 42391 89
imp 42385 42392
imp 42393 89
imp 42379 42394
imp 1862 42395
all 42396
all 42397
imp 42291 42276
imp 2012 42399
imp 42398 42400
all 42401
all 42402
* 173 1267
s 42404
= 7 42405
imp 42406 89
all 42407
imp 42408 89
* 1 42405
+ 42410 5
= 630 42411
imp 42412 89
all 42413
imp 42414 89
imp 42415 89
imp 42409 42416
imp 42417 89
= 483 1870
imp 42419 89
all 42420
imp 42421 89
imp 42422 89
imp 1868 42423
imp 42424 89
imp 42418 42425
imp 1862 42426
all 42427
all 42428
= 479 1918
imp 42430 89
all 42431
imp 42432 89
imp 42433 89
imp 1916 42434
imp 42435 89
imp 42436 42341
imp 2012 42437
imp 42429 42438
all 42439
all 42440
all 42441
* 173 630
s 42443
= 7 42444
imp 42445 89
all 42446
imp 42447 89
* 1 42444
+ 42449 5
= 1484 42450
imp 42451 89
all 42452
imp 42453 89
imp 42454 89
imp 42448 42455
imp 42456 89
imp 42457 1877
imp 1862 42458
all 42459
all 42460
imp 2019 42379
imp 2012 42462
imp 42461 42463
all 42464
all 42465
all 42466
all 42467
= 787 1997
imp 42469 89
all 42470
imp 42471 89
imp 42472 89
imp 1995 42473
imp 42474 89
imp 42475 1877
imp 1862 42476
all 42477
all 42478
= 630 1870
imp 42480 89
all 42481
imp 42482 89
imp 42483 89
imp 1868 42484
imp 42485 89
imp 2019 42486
imp 2012 42487
imp 42479 42488
all 42489
all 42490
all 42491
all 42492
all 42493
spec 2028 690 6095
spec 42494 602 42495
spec 42468 399 42496
spec 42442 424 42497
spec 42403 659 42498
spec 42364 132 42499
spec 42326 117 42500
mp 42261 42501 6095
+ 1267 1
= 42503 1268
imp 42504 89
all 42505
imp 42506 89
+ 630 1
= 42508 5
imp 42509 89
all 42510
imp 42511 89
imp 42512 36473
imp 41788 42513
spec 36486 658 36487
spec 42514 659 42515
mp 22844 42516 6095
spec 107 658 6095
mp 42507 42517 42518
mp 16130 42502 42519
mp 415 42520 6095
mp 35728 42227 42521
imp 42356 2004
imp 1489 42523
all 42524
all 42525
imp 42394 41236
imp 792 42527
all 42528
all 42529
* 523 424
s 42531
= 7 42532
imp 42533 89
all 42534
imp 42535 89
* 1 42532
+ 42537 5
= 399 42538
imp 42539 89
all 42540
imp 42541 89
imp 42542 89
imp 42536 42543
imp 42544 89
= 7 36029
imp 42546 89
all 42547
imp 42548 89
+ 36034 5
= 690 42550
imp 42551 89
all 42552
imp 42553 89
imp 42554 89
imp 42549 42555
imp 42556 89
imp 42545 42557
imp 42299 42558
imp 42530 42559
imp 4290 42258
all 42561
all 42562
imp 2004 42356
imp 1489 42564
imp 42563 42565
all 42566
imp 1862 42292
all 42568
all 42569
imp 41236 42394
imp 2012 42571
imp 42570 42572
all 42573
all 42574
= 479 1870
imp 42576 89
all 42577
imp 42578 89
imp 42579 89
imp 1868 42580
imp 42581 89
imp 42341 42582
imp 1862 42583
all 42584
all 42585
= 602 1918
imp 42587 89
all 42588
imp 42589 89
imp 42590 89
imp 1916 42591
imp 42592 89
imp 42593 42242
imp 2012 42594
imp 42586 42595
all 42596
all 42597
all 42598
imp 42379 1877
imp 1862 42600
all 42601
all 42602
imp 2019 42276
imp 2012 42604
imp 42603 42605
all 42606
all 42607
all 42608
all 42609
= 630 1997
imp 42611 89
all 42612
imp 42613 89
imp 42614 89
imp 1995 42615
imp 42616 89
imp 42617 1877
imp 1862 42618
all 42619
all 42620
= 658 1870
imp 42622 89
all 42623
imp 42624 89
imp 42625 89
imp 1868 42626
imp 42627 89
imp 2019 42628
imp 2012 42629
imp 42621 42630
all 42631
all 42632
all 42633
all 42634
all 42635
spec 2028 845 6095
spec 42636 406 42637
spec 42610 417 42638
spec 42599 245 42639
spec 42575 659 42640
spec 42567 132 42641
spec 42560 17 42642
mp 42526 42643 6095
mp 16130 42644 42519
mp 433 42645 6095
mp 41784 42522 42646
= 3360 1268
imp 42648 89
all 42649
imp 42650 89
= 29845 997
imp 42652 89
all 42653
imp 42654 89
= 7 41817
imp 42656 89
all 42657
imp 42658 89
+ 41822 5
= 465 42660
imp 42661 89
all 42662
imp 42663 89
imp 42664 89
imp 42659 42665
imp 42666 89
imp 36087 42667
imp 42655 42668
imp 42295 42669
spec 42364 243 42499
spec 42670 5 42671
mp 42261 42672 6095
= 29845 6
imp 42674 89
all 42675
imp 42676 89
imp 36473 42677
spec 180 243 6095
spec 42678 658 42679
mp 22844 42680 6095
mp 42651 42673 42681
mp 449 42682 6095
mp 35743 42647 42683
* 5643 424
s 42685
= 7 42686
imp 42687 89
all 42688
imp 42689 89
* 1 42686
+ 42691 5
= 399 42692
imp 42693 89
all 42694
imp 42695 89
imp 42696 89
imp 42690 42697
imp 42698 89
imp 42699 41842
imp 42655 42700
imp 42530 42701
spec 42567 243 42641
spec 42702 1 42703
mp 42526 42704 6095
mp 42651 42705 42681
mp 464 42706 6095
mp 41772 42684 42707
intro 42708
= 611 5
imp 42710 89
all 42711
imp 42712 89
imp 23939 36473
imp 42713 42714
spec 215 132 6095
spec 42715 658 42716
= 524 6
imp 42718 89
all 42719
imp 42720 89
imp 42721 42713
spec 1654 132 6095
spec 42722 658 42723
mp 16130 42724 6095
mp 10263 42717 42725
mp 41760 42726 6095
mp 22844 42709 42727
mp 27734 6095 42728
intro 42729
= 6979 451
imp 42731 89
all 42732
imp 42733 89
+ 456 465
= 424 42735
imp 42736 89
all 42737
imp 42738 89
imp 42739 89
imp 42734 42740
imp 42741 89
= 174 42686
imp 42743 89
all 42744
imp 42745 89
+ 42691 17
= 399 42747
imp 42748 89
all 42749
imp 42750 89
imp 42751 89
imp 42746 42752
imp 42753 89
imp 42699 109
imp 42754 42755
* 4735 399
s 42757
= 174 42758
imp 42759 89
all 42760
imp 42761 89
* 1 42758
+ 42763 17
= 406 42764
imp 42765 89
all 42766
imp 42767 89
imp 42768 89
imp 42762 42769
imp 42770 89
= 7 42758
imp 42772 89
all 42773
imp 42774 89
+ 42763 5
= 406 42776
imp 42777 89
all 42778
imp 42779 89
imp 42780 89
imp 42775 42781
imp 42782 89
imp 42783 109
imp 42771 42784
all 42785
* 266 406
s 42787
= 174 42788
imp 42789 89
all 42790
imp 42791 89
* 1 42788
+ 42793 17
= 845 42794
imp 42795 89
all 42796
imp 42797 89
imp 42798 89
imp 42792 42799
imp 42800 89
= 7 42788
imp 42802 89
all 42803
imp 42804 89
+ 42793 5
= 845 42806
imp 42807 89
all 42808
imp 42809 89
imp 42810 89
imp 42805 42811
imp 42812 89
imp 42813 109
imp 42801 42814
all 42815
all 42816
= 602 334
imp 42818 89
all 42819
imp 42820 89
imp 42821 89
imp 332 42822
imp 42823 89
= 602 346
imp 42825 89
all 42826
imp 42827 89
imp 42828 89
imp 345 42829
imp 42830 89
imp 42831 109
imp 42824 42832
all 42833
all 42834
all 42835
spec 359 417 6095
spec 42836 245 42837
spec 42817 243 42838
spec 42786 1 42839
spec 42756 479 42840
mp 464 42841 6095
s 6
* 42843 424
s 42844
= 7082 42845
imp 42846 89
all 42847
imp 42848 89
* 1 42845
+ 42850 483
= 399 42851
imp 42852 89
all 42853
imp 42854 89
imp 42855 89
imp 42849 42856
imp 42857 89
subst 23602 132 658 6095 23604
subst 42858 658 132 42859 6095
mp 42742 42842 42860
subst 6844 1 479 42861 6852
= 7082 804
imp 42863 89
all 42864
imp 42865 89
imp 42866 89
imp 27845 42867
imp 42868 89
= 41852 27867
imp 42870 89
all 42871
imp 42872 89
imp 42873 89
all 42874
imp 42875 89
+ 988 27855
= 41863 42877
imp 42878 89
all 42879
imp 42880 89
imp 42881 89
all 42882
imp 42883 89
imp 42884 89
imp 42876 42885
imp 42886 89
imp 42887 89
imp 42869 42888
imp 42889 89
= 7082 436
imp 42891 89
all 42892
imp 42893 89
+ 441 483
= 406 42895
imp 42896 89
all 42897
imp 42898 89
imp 42899 89
imp 42894 42900
imp 42901 89
= 416 36074
imp 42903 89
all 42904
imp 42905 89
+ 36079 117
= 845 42907
imp 42908 89
all 42909
imp 42910 89
imp 42911 89
imp 42906 42912
imp 42913 89
imp 36087 3813
imp 42914 42915
= 174 36170
imp 42917 89
all 42918
imp 42919 89
+ 36175 17
= 602 42921
imp 42922 89
all 42923
imp 42924 89
imp 42925 89
imp 42920 42926
imp 42927 89
imp 36183 109
imp 42928 42929
all 42930
* 266 602
s 42932
= 174 42933
imp 42934 89
all 42935
imp 42936 89
* 1 42933
+ 42938 17
= 690 42939
imp 42940 89
all 42941
imp 42942 89
imp 42943 89
imp 42937 42944
imp 42945 89
= 7 42933
imp 42947 89
all 42948
imp 42949 89
+ 42938 5
= 690 42951
imp 42952 89
all 42953
imp 42954 89
imp 42955 89
imp 42950 42956
imp 42957 89
imp 42958 109
imp 42946 42959
all 42960
all 42961
= 479 334
imp 42963 89
all 42964
imp 42965 89
imp 42966 89
imp 332 42967
imp 42968 89
= 479 346
imp 42970 89
all 42971
imp 42972 89
imp 42973 89
imp 345 42974
imp 42975 89
imp 42976 109
imp 42969 42977
all 42978
all 42979
all 42980
spec 359 399 6095
spec 42981 424 42982
spec 42962 243 42983
spec 42931 5 42984
spec 42916 465 42985
mp 449 42986 6095
* 42843 406
s 42988
= 7452 42989
imp 42990 89
all 42991
imp 42992 89
* 1 42989
+ 42994 988
= 845 42995
imp 42996 89
all 42997
imp 42998 89
imp 42999 89
imp 42993 43000
imp 43001 89
subst 43002 658 132 42859 6095
mp 42902 42987 43003
subst 3718 5 465 43004 6659
= 7452 804
imp 43006 89
all 43007
imp 43008 89
imp 43009 42867
imp 43010 89
* 27850 17
+ 41849 43012
+ 43013 27853
+ 658 27855
= 43014 43015
imp 43016 89
all 43017
imp 43018 89
imp 43019 89
all 43020
imp 43021 89
* 804 17
+ 41861 43023
+ 43024 27853
= 43025 42877
imp 43026 89
all 43027
imp 43028 89
imp 43029 89
all 43030
imp 43031 89
imp 43032 89
imp 43022 43033
imp 43034 89
imp 43035 89
imp 43011 43036
imp 43037 89
= 7452 419
imp 43039 89
all 43040
imp 43041 89
+ 425 988
= 424 43043
imp 43044 89
all 43045
imp 43046 89
imp 43047 89
imp 43042 43048
imp 43049 89
= 244 42532
imp 43051 89
all 43052
imp 43053 89
+ 42537 132
= 399 43055
imp 43056 89
all 43057
imp 43058 89
imp 43059 89
imp 43054 43060
imp 43061 89
imp 42545 23762
imp 43062 43063
* 2190 399
s 43065
= 174 43066
imp 43067 89
all 43068
imp 43069 89
* 1 43066
+ 43071 17
= 406 43072
imp 43073 89
all 43074
imp 43075 89
imp 43076 89
imp 43070 43077
imp 43078 89
= 7 43066
imp 43080 89
all 43081
imp 43082 89
+ 43071 5
= 406 43084
imp 43085 89
all 43086
imp 43087 89
imp 43088 89
imp 43083 43089
imp 43090 89
imp 43091 109
imp 43079 43092
all 43093
spec 42817 132 42838
spec 43094 17 43095
spec 43064 483 43096
mp 433 43097 6095
* 6 424
s 43099
= 7754 43100
imp 43101 89
all 43102
imp 43103 89
* 1 43100
+ 43105 658
= 399 43106
imp 43107 89
all 43108
imp 43109 89
imp 43110 89
imp 43104 43111
imp 43112 89
* 1268 845
s 43114
= 7452 43115
imp 43116 89
all 43117
imp 43118 89
* 1 43115
+ 43120 988
= 602 43121
imp 43122 89
all 43123
imp 43124 89
imp 43125 89
imp 43119 43126
imp 43127 89
= 8057 1268
imp 43129 89
all 43130
imp 43131 89
= 8991 997
imp 43133 89
all 43134
imp 43135 89
* 997 602
s 43137
= 7 43138
imp 43139 89
all 43140
imp 43141 89
* 1 43138
+ 43143 5
= 690 43144
imp 43145 89
all 43146
imp 43147 89
imp 43148 89
imp 43142 43149
imp 43150 89
* 997 424
s 43152
= 7 43153
imp 43154 89
all 43155
imp 43156 89
* 1 43153
+ 43158 5
= 399 43159
imp 43160 89
all 43161
imp 43162 89
imp 43163 89
imp 43157 43164
imp 43165 89
imp 43151 43166
imp 43136 43167
spec 42525 658 6095
spec 43168 483 43169
spec 97 659 6095
mp 43132 43170 43171
mp 43128 43172 6095
subst 43113 658 132 42859 43173
mp 43050 43098 43174
subst 3699 17 483 43175 6945
* 27850 1267
+ 43023 43177
+ 43178 27853
= 43179 43015
imp 43180 89
all 43181
imp 43182 89
imp 43183 89
all 43184
imp 43185 89
* 787 17
* 804 1267
+ 43187 43188
+ 43189 27853
= 43190 42877
imp 43191 89
all 43192
imp 43193 89
imp 43194 89
all 43195
imp 43196 89
imp 43197 89
imp 43186 43198
imp 43199 89
imp 43200 89
imp 43011 43201
imp 43202 89
= 7754 401
imp 43204 89
all 43205
imp 43206 89
+ 407 658
= 406 43208
imp 43209 89
all 43210
imp 43211 89
imp 43212 89
imp 43207 43213
imp 43214 89
= 394 36044
imp 43216 89
all 43217
imp 43218 89
+ 36049 245
= 845 43220
imp 43221 89
all 43222
imp 43223 89
imp 43224 89
imp 43219 43225
imp 43226 89
imp 42311 22307
imp 43227 43228
= 174 36140
imp 43230 89
all 43231
imp 43232 89
+ 36145 17
= 602 43234
imp 43235 89
all 43236
imp 43237 89
imp 43238 89
imp 43233 43239
imp 43240 89
= 7 36140
imp 43242 89
all 43243
imp 43244 89
+ 36145 5
= 602 43246
imp 43247 89
all 43248
imp 43249 89
imp 43250 89
imp 43245 43251
imp 43252 89
imp 43253 109
imp 43241 43254
all 43255
spec 42962 132 42983
spec 43256 117 43257
spec 43229 988 43258
mp 415 43259 6095
* 6 406
s 43261
= 8057 43262
imp 43263 89
all 43264
imp 43265 89
* 1 43262
+ 43267 1267
= 845 43268
imp 43269 89
all 43270
imp 43271 89
imp 43272 89
imp 43266 43273
imp 43274 89
* 1268 690
s 43276
= 7754 43277
imp 43278 89
all 43279
imp 43280 89
* 1 43277
+ 43282 658
= 479 43283
imp 43284 89
all 43285
imp 43286 89
imp 43287 89
imp 43281 43288
imp 43289 89
* 997 479
s 43291
= 7 43292
imp 43293 89
all 43294
imp 43295 89
* 1 43292
+ 43297 5
= 465 43298
imp 43299 89
all 43300
imp 43301 89
imp 43302 89
imp 43296 43303
imp 43304 89
* 997 406
s 43306
= 7 43307
imp 43308 89
all 43309
imp 43310 89
* 1 43307
+ 43312 5
= 845 43313
imp 43314 89
all 43315
imp 43316 89
imp 43317 89
imp 43311 43318
imp 43319 89
imp 43305 43320
imp 43136 43321
spec 42260 658 6095
spec 43322 988 43323
mp 43132 43324 43171
mp 43290 43325 6095
subst 43275 658 132 42859 43326
mp 43215 43260 43327
subst 6670 117 988 43328 6823
* 787 1267
* 27704 658
+ 43330 43331
+ 43332 27707
+ 988 27709
= 43333 43334
imp 43335 89
all 43336
imp 43337 89
imp 43338 89
all 43339
imp 43340 89
* 1484 1267
* 787 658
+ 43342 43343
+ 43344 27707
+ 483 27709
= 43345 43346
imp 43347 89
all 43348
imp 43349 89
imp 43350 89
all 43351
imp 43352 89
imp 43353 89
imp 43341 43354
imp 43355 89
= 7082 787
imp 43357 89
all 43358
imp 43359 89
= 6979 787
imp 43361 89
all 43362
imp 43363 89
imp 43364 89
imp 43360 43365
imp 43366 89
mp 43367 6095 6095
mp 43356 43368 6095
intro 43369
subst 43203 988 117 43329 43370
subst 43038 483 17 43176 43371
subst 42890 465 5 43005 43372
subst 41876 479 1 42862 43373
mp 27734 6095 43374
intro 43375
mp 41760 42730 43376
intro 43377
dne 43378
intro 43379
intro 43380
intro 43381
intro 43382
intro 43383
gen 43384
gen 43385
gen 43386
gen 43387
gen 43388
mp 32364 6095 43389
mp 41149 6095 6095
mp 18671 43391 6095
intro 43392
mp 41152 43390 43393
intro 43394
mp 41155 41758 43395
intro 43396
mp 41158 41727 43397
intro 43398
mp 41161 41694 43399
intro 43400
mp 41692 41693 43401
intro 43402
mp 41588 41589 43403
intro 43404
mp 41546 41547 43405
intro 43406
intro 43407
mp 41375 6095 6095
intro 43409
intro 43410
mp 41377 6095 43411
intro 43412
dne 43413
mp 41375 43408 43414
intro 43415
mp 18671 6095 6095
intro 43417
intro 43418
mp 41377 6095 43419
intro 43420
dne 43421
mp 18671 43416 43422
intro 43423
mp 41378 43424 6095
mp 41489 6095 43425
intro 43426
gen 43427
mp 41380 6095 43428
intro 43429
dne 43430
mp 41463 6095 43431
intro 43432
gen 43433
mp 41383 41409 43434
intro 43435
dne 43436
intro 43437
mp 41188 6095 6095
intro 43439
intro 43440
mp 41190 6095 43441
intro 43442
dne 43443
mp 41188 43438 43444
intro 43445
mp 41185 6095 6095
intro 43447
intro 43448
mp 41190 6095 43449
intro 43450
dne 43451
mp 41185 43446 43452
intro 43453
mp 41191 43454 6095
mp 41372 6095 43455
intro 43456
gen 43457
mp 41193 6095 43458
intro 43459
dne 43460
mp 41318 6095 43461
intro 43462
gen 43463
mp 41196 41276 43464
intro 43465
dne 43466
intro 43467
mp 3982 6095 6095
intro 43469
intro 43470
mp 3984 6095 43471
intro 43472
dne 43473
mp 3982 43468 43474
intro 43475
mp 3970 6095 6095
intro 43477
intro 43478
mp 3984 6095 43479
intro 43480
dne 43481
mp 3970 43476 43482
intro 43483
mp 3985 6095 6095
intro 43485
intro 43486
mp 3987 6095 43487
intro 43488
dne 43489
mp 3985 43484 43490
intro 43491
mp 3955 6095 6095
intro 43493
intro 43494
mp 3987 6095 43495
intro 43496
dne 43497
mp 3955 43492 43498
intro 43499
mp 3988 6095 6095
intro 43501
intro 43502
mp 3990 6095 43503
intro 43504
dne 43505
mp 3988 43500 43506
intro 43507
mp 3990 6095 36935
intro 43509
dne 43510
mp 393 43508 43511
intro 43512
mp 3991 6095 6095
intro 43514
intro 43515
mp 3993 6095 43516
intro 43517
dne 43518
mp 3991 43513 43519
intro 43520
mp 3993 6095 36951
intro 43522
dne 43523
mp 377 43521 43524
intro 43525
mp 3994 43526 6095
mp 41173 6095 43527
intro 43528
gen 43529
mp 3996 6095 43530
intro 43531
dne 43532
mp 41137 6095 43533
intro 43534
gen 43535
mp 3999 6095 43536
intro 43537
dne 43538
mp 32281 6095 43539
intro 43540
gen 43541
mp 4002 6095 43542
intro 43543
dne 43544
mp 41113 6095 43545
intro 43546
gen 43547
mp 4005 6095 43548
intro 43549
dne 43550
intro 43551
intro 43552
intro 43553
gen 43554
gen 43555
gen 43556
gen 43557
gen 43558
gen 43559
gen 43560
gen 43561
mp 4114 41077 43562
intro 43563
* 12936 5
+ 151 43565
= 1 43566
imp 20971 43567
+ 5285 5
* 12047 17
+ 5382 43570
= 43569 43571
imp 43572 89
all 43573
imp 43574 89
imp 43575 89
imp 4220 43576
imp 43577 89
imp 6207 43578
imp 43579 89
imp 43568 43580
imp 43581 89
imp 43582 89
all 43583
= 1 43571
imp 2384 43585
* 12065 117
+ 20363 43587
= 3720 43588
imp 43589 89
all 43590
imp 43591 89
imp 43592 89
imp 239 43593
imp 43594 89
imp 1627 43595
imp 43596 89
imp 43586 43597
imp 43598 89
imp 43599 89
all 43600
imp 43601 89
* 5623 1
+ 153 43603
spec 3735 43604 6095
spec 43602 132 43605
* 4015 245
+ 20349 43607
+ 43608 4018
= 43609 4021
imp 43610 89
all 43611
imp 43612 89
imp 43613 89
all 43614
imp 43615 89
* 424 417
+ 43617 4014
+ 43618 4018
= 43619 4032
imp 43620 89
all 43621
imp 43622 89
imp 43623 89
all 43624
imp 43625 89
imp 43626 89
imp 43616 43627
imp 43628 89
imp 43629 89
imp 4013 43630
imp 43631 89
imp 43632 89
all 43633
imp 43634 89
imp 43635 89
all 43636
imp 43637 89
+ 3797 21555
= 1 43639
imp 24056 43640
+ 29171 5
+ 27035 21575
= 43642 43643
imp 43644 89
all 43645
imp 43646 89
imp 43647 89
imp 976 43648
imp 43649 89
imp 40411 43650
imp 43651 89
imp 43641 43652
imp 43653 89
imp 43654 89
all 43655
= 1 43643
imp 2384 43657
= 3720 3874
imp 43659 89
all 43660
imp 43661 89
imp 43662 89
imp 239 43663
imp 43664 89
imp 1627 43665
imp 43666 89
imp 43658 43667
imp 43668 89
imp 43669 89
all 43670
imp 43671 89
+ 1719 3737
spec 3735 43673 6095
spec 43672 245 43674
imp 5057 89
imp 5008 43676
imp 43677 89
imp 43678 89
all 43679
imp 43680 89
imp 43681 89
all 43682
imp 43683 89
imp 4832 4011
imp 43685 89
= 43609 4852
imp 43687 89
all 43688
imp 43689 89
imp 43690 89
all 43691
imp 43692 89
imp 43693 43627
imp 43694 89
imp 43695 89
imp 43686 43696
imp 43697 89
imp 43698 89
all 43699
imp 43700 89
spec 43682 5 6095
spec 43699 1 6095
+ 29171 17
= 43704 43588
imp 43705 89
all 43706
imp 43707 89
imp 43708 89
imp 2116 43709
= 5 43571
imp 24056 43711
imp 43710 89
imp 40411 43713
imp 43714 89
imp 43712 43715
mp 43714 6095 6095
intro 43717
intro 43718
mp 43716 6095 43719
intro 43720
dne 43721
mp 40411 43722 6095
mp 2116 6095 6095
intro 43724
intro 43725
mp 43710 43723 43726
intro 43727
dne 43728
mp 2116 6095 43729
mp 43651 6095 6095
intro 43731
intro 43732
mp 43653 6095 43733
intro 43734
dne 43735
mp 40411 43736 6095
mp 976 6095 6095
intro 43738
intro 43739
mp 43649 43737 43740
intro 43741
dne 43742
mp 976 43730 43743
intro 43744
mp 3856 6095 43745
+ 3860 3863
= 29206 43747
imp 43748 89
all 43749
imp 43750 89
imp 43751 89
all 43752
imp 43753 89
+ 17 4018
= 43755 4852
imp 43756 89
all 43757
imp 43758 89
imp 43759 89
all 43760
imp 43761 89
imp 29246 43762
+ 117 5013
= 43764 5047
imp 43765 89
all 43766
imp 43767 89
imp 43768 89
all 43769
imp 43770 89
+ 17 5013
= 43772 5039
imp 43773 89
all 43774
imp 43775 89
imp 43776 89
all 43777
imp 43778 89
imp 43771 43779
all 43780
spec 3759 417 6095
spec 43781 5 43782
spec 43763 43571 43783
imp 43716 89
= 424 0
= 1 43588
imp 43786 43787
+ 3863 5
= 43789 3860
imp 43790 89
all 43791
imp 43792 89
imp 43793 89
imp 4010 43794
imp 43795 89
imp 40448 43796
imp 43797 89
imp 43788 43798
imp 43799 89
+ 43608 4020
= 43755 43801
imp 43802 89
all 43803
imp 43804 89
imp 43805 89
all 43806
imp 43807 89
imp 43800 43808
= 1 3860
imp 2384 43810
= 3720 43608
imp 43812 89
all 43813
imp 43814 89
imp 43815 89
imp 239 43816
imp 43817 89
imp 1627 43818
imp 43819 89
imp 43811 43820
imp 43821 89
+ 5012 1640
= 2770 43823
imp 43824 89
all 43825
imp 43826 89
imp 43827 89
all 43828
imp 43829 89
imp 43822 43830
all 43831
spec 3848 43571 6095
spec 43832 417 43833
spec 43809 5 43834
mp 43785 43835 6095
mp 43754 43784 43836
mp 3871 6095 43837
+ 17 3861
+ 3874 3863
= 43839 43840
imp 43841 89
all 43842
imp 43843 89
imp 43844 89
all 43845
imp 43846 89
= 43755 4021
imp 43848 89
all 43849
imp 43850 89
imp 43851 89
all 43852
imp 43853 89
imp 29239 43854
spec 43781 1 43782
spec 43855 43639 43856
imp 43786 43657
= 43789 3874
imp 43859 89
all 43860
imp 43861 89
imp 43862 89
imp 4010 43863
imp 43864 89
imp 40448 43865
imp 43866 89
imp 43858 43867
imp 43868 89
+ 43618 4020
= 43755 43870
imp 43871 89
all 43872
imp 43873 89
imp 43874 89
all 43875
imp 43876 89
imp 43869 43877
= 1 3874
imp 2384 43879
= 3720 43618
imp 43881 89
all 43882
imp 43883 89
imp 43884 89
imp 239 43885
imp 43886 89
imp 1627 43887
imp 43888 89
imp 43880 43889
imp 43890 89
+ 5026 1640
= 2770 43892
imp 43893 89
all 43894
imp 43895 89
imp 43896 89
all 43897
imp 43898 89
imp 43891 43899
all 43900
spec 3848 43639 6095
spec 43901 417 43902
spec 43878 1 43903
mp 43654 43904 6095
mp 43847 43857 43905
mp 3883 43838 43906
intro 43907
mp 3886 43746 43908
intro 43909
mp 3889 43703 43910
intro 43911
mp 43701 43702 43912
intro 43913
mp 43684 6095 43914
intro 43915
gen 43916
mp 43656 43675 43917
intro 43918
dne 43919
mp 43638 6095 43920
intro 43921
gen 43922
mp 43584 43606 43923
intro 43924
dne 43925
intro 43926
gen 43927
gen 43928
gen 43929
gen 43930
gen 43931
mp 3901 43564 43932
intro 43933
imp 609 196
= 35273 132
imp 43936 89
imp 3765 43937
imp 43938 89
imp 43939 89
all 43940
imp 43941 89
imp 1844 43942
imp 43943 89
imp 43935 43944
imp 43945 89
imp 43946 89
all 43947
= 3685 245
imp 43949 89
imp 1789 43950
imp 43951 89
imp 43952 89
all 43953
imp 43954 89
imp 1627 43955
imp 43956 89
imp 3783 43957
imp 43958 89
imp 43959 89
all 43960
imp 43961 89
spec 3791 17 6095
spec 43962 5 43963
+ 245 3739
= 3738 43965
imp 43966 89
all 43967
imp 43968 89
imp 43969 89
all 43970
imp 43971 89
spec 43970 1 6095
+ 5 70
+ 117 34633
= 43974 43975
spec 3840 0 6095
= 2770 1
+ 153 17
= 43979 1
+ 132 34626
= 1 43981
= 43981 1
add0 117
law 43984
= 43981 133
refl 43975
law 43987
subst 43986 34633 0 34656 43988
subst 43983 34448 117 43985 43989
subst 43982 43975 117 43990 43988
= 5 117
imp 609 43992
+ 1640 17
= 43994 132
imp 43995 89
all 43996
imp 43997 89
imp 43998 89
imp 2012 43999
imp 44000 89
imp 1844 44001
imp 44002 89
imp 43993 44003
imp 44004 89
imp 21067 2384
= 152 245
imp 44007 89
imp 3806 44008
imp 44009 89
imp 44010 89
all 44011
imp 44012 89
imp 1730 44013
imp 44014 89
imp 44006 44015
imp 44016 89
imp 21067 6670
+ 3739 5
= 44019 245
imp 44020 89
all 44021
imp 44022 89
imp 44023 89
imp 3765 44024
imp 44025 89
imp 1730 44026
imp 44027 89
imp 44018 44028
imp 44029 89
imp 44030 43936
imp 44017 44031
imp 2196 2384
= 35087 417
imp 44034 89
imp 4220 44035
imp 44036 89
imp 44037 89
all 44038
imp 44039 89
imp 3853 44040
imp 44041 89
imp 44033 44042
imp 44043 89
imp 2196 23602
+ 4694 5
= 44046 417
imp 44047 89
all 44048
imp 44049 89
imp 44050 89
imp 3806 44051
imp 44052 89
imp 3853 44053
imp 44054 89
imp 44045 44055
imp 44056 89
imp 44057 3808
imp 44044 44058
all 44059
= 3766 424
imp 44061 89
imp 3765 44062
imp 44063 89
imp 44064 89
all 44065
imp 44066 89
imp 1844 44067
imp 44068 89
imp 3761 44069
imp 44070 89
imp 609 28391
= 3701 424
imp 44073 89
all 44074
imp 44075 89
imp 44076 89
imp 1789 44077
imp 44078 89
imp 1844 44079
imp 44080 89
imp 44072 44081
imp 44082 89
= 3685 417
imp 44083 44084
imp 44071 44085
all 44086
all 44087
spec 3836 117 6095
spec 44088 17 44089
spec 44060 1 44090
spec 44032 5 44091
mp 43946 44092 6095
mp 44005 44093 6095
subst 43980 117 43975 43991 44094
+ 26045 5
= 1 43979
= 43979 42
refl 3720
law 44099
subst 44098 70 26045 26936 44100
subst 44097 3720 44096 44101 44100
+ 5 26045
spec 18286 26045 18287
= 2770 25
refl 43974
law 44106
subst 44105 70 26045 26936 44107
subst 43978 44103 44096 44104 44108
subst 43978 44096 3720 44102 44109
subst 43978 3720 43975 44095 44110
mp 43976 43977 44111
intro 44112
mp 3842 43973 44113
intro 44114
mp 43972 6095 44115
intro 44116
gen 44117
mp 43948 43964 44118
intro 44119
dne 44120
intro 44121
gen 44122
gen 44123
gen 44124
mp 3849 43934 44125
intro 44126
imp 21067 609
+ 3797 1
= 44129 245
imp 44130 89
imp 3806 44131
imp 44132 89
imp 44133 89
all 44134
imp 44135 89
imp 1730 44136
imp 44137 89
imp 44128 44138
imp 44139 89
imp 44030 3770
imp 44140 44141
imp 1730 44142
imp 44057 3811
imp 44044 44144
imp 3853 44145
all 44146
imp 44084 89
imp 1789 44148
imp 44149 89
imp 44083 44150
imp 44071 44151
imp 1844 44152
all 44153
all 44154
spec 3830 117 6095
spec 44155 17 44156
spec 44147 5 44157
spec 44143 1 44158
= 0 17
imp 44160 89
= 2 117
imp 44162 89
all 44163
imp 44164 89
spec 35307 17 35308
spec 102 17 6095
mp 44165 44166 44167
subst 196 0 17 6095 35312
mp 609 6095 44169
intro 44170
mp 44161 44168 44171
mp 1844 44159 44172
mp 3777 44173 6095
mp 3712 44174 6095
mp 3686 6095 6095
intro 44176
intro 44177
mp 3688 44175 44178
intro 44179
dne 44180
mp 3686 6095 44181
intro 44182
= 1809 1
mp 3700 6095 6095
intro 44185
intro 44186
mp 3711 6095 44187
intro 44188
dne 44189
mp 609 44190 6095
spec 3 1 6095
= 1809 13
subst 30687 17 0 6095 30689
subst 30686 21631 0 27151 44194
refl 3685
law 44196
subst 44193 69 0 44195 44197
subst 44184 2 1 44192 44198
subst 44184 1 117 44191 44199
mp 3686 6095 44200
intro 44201
mp 32011 44183 44202
intro 44203
dne 44204
intro 44205
intro 44206
gen 44207
gen 44208
gen 44209
gen 44210
mp 3837 44127 44211
intro 44212
mp 3774 6095 6095
intro 44214
intro 44215
mp 3776 6095 44216
intro 44217
dne 44218
mp 1844 44219 6095
= 1809 132
imp 44221 89
imp 34159 44222
imp 44223 89
+ 3739 17
= 44225 245
imp 44226 89
all 44227
imp 44228 89
imp 44229 89
imp 34159 44230
imp 44231 89
imp 3796 44227
imp 44233 89
+ 27035 1
= 44235 417
imp 44236 89
imp 4220 44237
imp 44238 89
= 5 17
imp 44240 89
imp 23762 44241
+ 3797 5
= 44243 245
imp 44244 89
imp 1862 44245
imp 44246 89
= 416 417
imp 44248 89
all 44249
imp 44250 89
+ 27035 17
= 44252 417
imp 44253 89
imp 44251 44254
imp 44255 89
= 35055 417
imp 44257 89
imp 4220 44258
imp 44259 89
imp 23761 3814
imp 44261 89
imp 44260 44262
imp 44256 44263
= 244 424
imp 44265 89
all 44266
imp 44267 89
+ 3872 117
= 44269 424
imp 44270 89
imp 44268 44271
imp 44272 89
+ 5283 1
= 44274 424
imp 44275 89
imp 976 44276
imp 44277 89
imp 28392 23763
imp 44279 89
imp 44278 44280
imp 44273 44281
all 44282
+ 43617 17
= 44284 399
imp 44285 89
imp 4832 44286
imp 44287 89
+ 29169 1
= 44289 399
imp 44290 89
imp 4010 44291
imp 44292 89
imp 44293 33532
imp 44288 44294
all 44295
all 44296
+ 4836 17
= 44298 406
imp 44299 89
imp 4998 44300
imp 44301 89
+ 3861 1
= 44303 406
imp 44304 89
imp 5005 44305
imp 44306 89
imp 44307 3816
imp 44302 44308
all 44309
all 44310
all 44311
= 3798 845
imp 44313 89
imp 3796 44314
imp 44315 89
= 3807 845
imp 44317 89
imp 3806 44318
imp 44319 89
imp 44320 3816
imp 44316 44321
all 44322
all 44323
all 44324
all 44325
spec 3823 245 6095
spec 44326 132 44327
spec 44312 117 44328
spec 44297 5 44329
spec 44283 1 44330
spec 44264 17 44331
mp 44247 44332 6095
mp 44234 44333 6095
mp 44240 6095 6095
intro 44335
intro 44336
mp 44242 44334 44337
intro 44338
dne 44339
subst 44239 5 17 44340 6095
intro 44341
mp 3796 6095 6095
mp 44226 44343 6095
intro 44344
mp 44234 44342 44345
mp 3802 6095 44346
intro 44347
gen 44348
mp 44228 6095 44349
intro 44350
dne 44351
intro 44352
mp 44229 6095 6095
intro 44354
intro 44355
mp 44231 6095 44356
intro 44357
dne 44358
mp 44229 44353 44359
intro 44360
mp 34159 6095 6095
intro 44362
intro 44363
mp 44231 6095 44364
intro 44365
dne 44366
mp 34159 44361 44367
intro 44368
= 5 132
imp 21067 44370
imp 1730 44232
imp 44372 89
imp 44371 44373
mp 44372 6095 6095
intro 44375
intro 44376
mp 44374 6095 44377
intro 44378
dne 44379
mp 1730 44380 6095
mp 44232 44369 44381
intro 44382
mp 3767 6095 6095
intro 44384
intro 44385
mp 3769 6095 44386
intro 44387
dne 44388
mp 3767 44383 44389
intro 44390
mp 3765 6095 6095
intro 44392
intro 44393
mp 3769 6095 44394
intro 44395
dne 44396
mp 3765 44391 44397
intro 44398
mp 3770 44399 6095
mp 44224 6095 44400
intro 44401
gen 44402
mp 3772 44220 44403
intro 44404
dne 44405
intro 44406
intro 44407
intro 44408
gen 44409
gen 44410
gen 44411
gen 44412
mp 3831 44213 44413
intro 44414
= 245 198
imp 44416 89
all 44417
spec 1708 132 6095
= 378 266
imp 44420 89
all 44421
imp 44422 89
= 378 243
imp 44424 89
all 44425
imp 44426 89
imp 34100 1631
imp 44427 44428
imp 113 1631
imp 1627 44430
all 44431
spec 130 51 6095
spec 44432 173 44433
spec 44429 132 44434
imp 102 1622
spec 180 0 6095
spec 44436 17 44437
mp 44165 44438 44167
mp 44423 44435 44439
intro 44343
intro 44441
mp 3801 6095 44442
intro 44443
dne 44444
mp 3796 44440 44445
mp 3853 44419 44446
= 244 6
imp 44448 89
all 44449
imp 44450 89
* 198 132
+ 44452 117
= 44453 417
imp 44454 89
imp 44451 44455
imp 44456 89
* 198 17
+ 44458 5
= 44459 417
imp 44460 89
imp 178 44461
imp 44462 89
= 118 245
imp 44464 89
all 44465
imp 44466 89
= 5104 117
imp 44468 89
all 44469
imp 44470 89
= 8 417
imp 44472 89
all 44473
imp 44474 89
imp 44475 14599
imp 42713 44476
spec 219 132 6095
spec 44477 17 44478
= 416 173
imp 44480 89
all 44481
imp 44482 89
* 6 117
+ 44484 17
= 44485 424
+ 58 132
= 44487 424
imp 44488 1734
imp 44486 44489
imp 44483 44490
+ 635 117
= 44492 399
+ 2147 245
= 44494 399
imp 44495 209
imp 44493 44496
imp 3471 44497
all 44498
* 266 5
+ 44500 132
= 44501 406
= 272 406
imp 44503 209
imp 44502 44504
imp 3293 44505
all 44506
all 44507
= 252 845
= 255 845
imp 44510 209
imp 44509 44511
imp 250 44512
all 44513
all 44514
all 44515
= 252 602
= 255 602
imp 44518 209
imp 44517 44519
imp 250 44520
all 44521
all 44522
all 44523
all 44524
spec 264 417 6095
spec 44525 1 44526
spec 44516 5 44527
spec 44508 117 44528
spec 44499 17 44529
spec 44491 132 44530
mp 178 44531 6095
mp 44460 44532 6095
mp 44454 44533 6095
mp 44471 44479 44534
= 394 173
imp 44536 89
all 44537
imp 44538 89
* 6 245
+ 44540 132
= 44541 424
+ 58 17
= 44543 424
imp 44544 44475
imp 44542 44545
imp 44539 44546
= 524 266
imp 44548 89
all 44549
imp 44550 89
+ 635 245
= 44552 399
+ 2147 117
= 44554 399
imp 44555 209
imp 44553 44556
imp 44551 44557
all 44558
= 2191 243
imp 44560 89
all 44561
imp 44562 89
+ 44500 417
= 44564 406
imp 44565 44504
imp 44563 44566
all 44567
all 44568
spec 44516 117 44527
spec 44569 5 44570
spec 44559 132 44571
spec 44547 17 44572
mp 44451 44573 6095
mp 44454 44574 6095
mp 44460 44575 6095
mp 44467 44535 44576
mp 23737 6095 44577
+ 44452 5
= 44453 44579
= 13044 42
imp 44581 23737
= 29606 13
imp 44583 28392
all 44584
spec 46 117 6095
spec 44585 5 44586
spec 44582 44452 44587
= 44541 1
= 44485 44543
subst 23602 132 17 44577 23604
refl 44459
law 44592
subst 44590 17 132 44591 44593
= 1 44485
subst 44595 44459 417 6095 44593
subst 20546 44459 44579 44594 44596
subst 44589 417 44579 44597 6095
mp 44580 44588 44598
mp 3812 44578 44599
intro 44600
intro 44601
mp 44460 6095 6095
intro 44603
intro 44604
mp 44462 6095 44605
intro 44606
dne 44607
mp 44460 44602 44608
intro 44609
mp 178 6095 6095
intro 44611
intro 44612
mp 44462 6095 44613
intro 44614
dne 44615
mp 178 44610 44616
intro 44617
+ 13126 17
= 44619 424
imp 44620 89
imp 34090 44621
imp 44622 89
subst 44623 245 198 6095 6095
mp 44463 44618 44624
intro 44625
mp 44454 6095 6095
intro 44627
intro 44628
mp 44456 6095 44629
intro 44630
dne 44631
mp 44454 44626 44632
intro 44633
mp 44451 6095 6095
intro 44635
intro 44636
mp 44456 6095 44637
intro 44638
dne 44639
mp 44451 44634 44640
intro 44641
= 394 5
imp 44643 89
all 44644
imp 44645 89
+ 29448 132
= 44647 424
imp 44648 89
imp 44646 44649
imp 44650 89
subst 44651 245 198 6095 6095
mp 44457 44642 44652
mp 32193 6095 44653
intro 44654
gen 44655
mp 44418 44447 44656
intro 44657
dne 44658
intro 44659
intro 44660
gen 44661
gen 44662
gen 44663
gen 44664
gen 44665
gen 44666
mp 3824 44415 44667
intro 44668
= 3685 132
imp 44670 89
imp 1789 44671
imp 44672 89
imp 44673 89
all 44674
imp 44675 89
imp 44676 89
all 44677
imp 44678 89
imp 1631 44679
spec 3697 5 6095
spec 44680 1 44681
mp 1631 44682 35316
imp 43948 89
imp 21067 196
imp 3811 89
all 44686
imp 44687 89
imp 1730 44688
imp 44689 89
imp 44685 44690
imp 44691 89
imp 44692 89
all 44693
imp 44694 89
spec 44693 5 6095
imp 3770 44140
imp 3811 44044
all 44698
imp 44150 44071
all 44700
all 44701
spec 3781 117 6095
spec 44702 17 44703
spec 44699 5 44704
spec 44697 1 44705
mp 3689 44706 6095
mp 3777 44696 44707
intro 44708
mp 44695 6095 44709
intro 44710
gen 44711
mp 3691 6095 44712
intro 44713
dne 44714
mp 44684 6095 44715
intro 44716
gen 44717
mp 3694 44683 44718
intro 44719
dne 44720
mp 3790 6095 44721
intro 44722
imp 196 3144
* 5 0
+ 44725 1
= 44726 17
imp 44727 89
imp 239 44728
imp 44729 89
imp 44730 89
all 44731
imp 44732 89
imp 1631 44733
imp 44734 89
imp 44724 44735
imp 44736 89
spec 3788 0 6095
intro 35312
mp 44724 6095 44739
imp 1631 35305
spec 194 0 6095
spec 44741 1 44742
mp 1631 44743 6095
mp 15856 44744 34451
intro 44745
dne 44746
intro 44747
mp 44734 44740 44748
intro 44749
mp 44737 44738 44750
intro 44751
mp 3790 6095 44752
intro 44753
mp 197 44723 44754
intro 44755
dne 44756
gen 44757
gen 44758
mp 3792 44669 44759
intro 44760
spec 44741 17 44742
= 378 173
imp 44763 89
all 44764
imp 44765 89
imp 191 1631
imp 44766 44767
spec 44432 198 44433
spec 44768 17 44769
spec 44436 1 44437
mp 102 44771 35267
mp 1622 44770 44772
mp 1789 6095 6095
intro 44774
intro 44775
mp 3688 6095 44776
intro 44777
dne 44778
mp 1789 44773 44779
mp 1844 44762 44780
mp 44160 44781 34942
intro 44782
dne 44783
intro 44784
mp 3761 6095 44785
spec 3771 1 6095
mp 3689 44787 6095
intro 44788
intro 44789
mp 3774 44786 44790
intro 44791
intro 44792
gen 44793
gen 44794
gen 44795
gen 44796
mp 3782 44761 44797
intro 44798
= 4703 34127
imp 44800 89
all 44801
imp 44802 89
imp 44803 89
all 44804
imp 44805 89
+ 245 5285
= 29418 44807
imp 44808 89
all 44809
imp 44810 89
imp 44811 89
all 44812
imp 44813 89
spec 44812 1 6095
= 3740 3738
spec 44801 5 6095
+ 132 21555
= 1 44818
refl 3738
law 44820
subst 44819 3738 3740 6095 44821
mp 44816 44817 44822
intro 44823
mp 44803 44815 44824
intro 44825
mp 44814 6095 44826
intro 44827
gen 44828
mp 3743 6095 44829
intro 44830
dne 44831
mp 44806 6095 44832
intro 44833
gen 44834
mp 3746 6095 44835
intro 44836
dne 44837
intro 44838
gen 44839
gen 44840
gen 44841
mp 3760 44799 44842
intro 44843
imp 3712 89
all 44845
imp 44846 89
imp 44030 89
all 44848
imp 44849 89
spec 44848 1 6095
imp 3770 44030
imp 3811 44057
all 44853
imp 44150 44083
all 44855
all 44856
spec 3716 117 6095
spec 44857 17 44858
spec 44854 5 44859
spec 44852 1 44860
mp 3689 44861 6095
mp 3712 44851 44862
intro 44863
mp 44850 6095 44864
intro 44865
gen 44866
mp 3691 6095 44867
intro 44868
dne 44869
mp 44847 6095 44870
intro 44871
gen 44872
mp 3694 44683 44873
intro 44874
dne 44875
mp 3734 6095 44876
intro 44877
= 5 5
imp 196 44879
+ 59 17
= 44881 17
imp 44882 89
all 44883
imp 44884 89
imp 44885 89
imp 191 44886
imp 44887 89
imp 1631 44888
imp 44889 89
imp 44880 44890
imp 44891 89
spec 3732 5 6095
intro 6659
mp 44880 6095 44894
mp 44889 44895 44748
intro 44896
mp 44892 44893 44897
intro 44898
mp 3734 6095 44899
intro 44900
mp 197 44878 44901
intro 44902
dne 44903
gen 44904
gen 44905
mp 3736 44844 44906
intro 44907
mp 3700 6095 44785
mp 1789 6095 44779
spec 3703 5 6095
mp 3688 6095 44178
intro 44912
dne 44913
mp 3686 44911 44914
intro 44915
mp 3705 44910 44916
intro 44917
intro 44918
mp 3709 44909 44919
intro 44920
intro 44921
gen 44922
gen 44923
gen 44924
gen 44925
mp 3717 44908 44926
intro 44927
spec 1708 1 6095
mp 1631 44929 6095
imp 43942 89
all 44931
imp 44932 89
imp 43955 89
all 44934
imp 44935 89
subst 3718 5 198 6095 6659
= 7 173
imp 44938 89
all 44939
imp 44940 89
+ 2147 5
= 44942 132
imp 44943 89
all 44944
imp 44945 89
imp 44946 89
imp 44941 44947
imp 44948 89
imp 44949 89
all 44950
spec 1695 1 6095
spec 1694 17 44952
= 7 243
imp 44954 89
all 44955
imp 44956 89
+ 44500 1
= 44958 245
imp 44959 89
imp 44957 44960
imp 44961 89
imp 44962 89
all 44963
imp 44964 89
imp 44965 89
all 44966
imp 44967 89
+ 251 1
= 44969 417
imp 44970 89
imp 601 44971
imp 44972 89
imp 44973 89
all 44974
imp 44975 89
imp 44976 89
all 44977
imp 44978 89
spec 44977 1 6095
imp 270 44944
imp 44981 89
spec 44963 5 6095
mp 270 6095 6095
mp 44943 44984 6095
intro 44985
mp 44982 44983 44986
intro 44987
mp 44965 44980 44988
intro 44989
mp 44979 6095 44990
intro 44991
gen 44992
mp 44945 6095 44993
intro 44994
dne 44995
intro 44996
mp 44946 6095 6095
intro 44998
intro 44999
mp 44948 6095 45000
intro 45001
dne 45002
mp 44946 44997 45003
intro 45004
mp 44941 6095 6095
intro 45006
intro 45007
mp 44948 6095 45008
intro 45009
dne 45010
mp 44941 45005 45011
intro 45012
mp 44949 45013 6095
mp 44968 6095 45014
intro 45015
gen 45016
mp 44951 44953 45017
intro 45018
dne 45019
subst 44936 198 5 44937 45020
mp 44933 6095 45021
intro 45022
gen 45023
mp 201 44930 45024
intro 45025
dne 45026
intro 45027
gen 45028
gen 45029
mp 3698 44928 45030
intro 45031
= 51 370
imp 45033 89
all 45034
imp 45035 89
imp 45036 89
imp 368 45037
imp 45038 89
= 51 408
imp 45040 89
all 45041
imp 45042 89
imp 45043 89
imp 405 45044
imp 45045 89
= 51 442
imp 45047 89
all 45048
imp 45049 89
imp 45050 89
imp 440 45051
imp 45052 89
+ 3630 40742
+ 45054 27632
= 45055 33832
imp 45056 89
all 45057
imp 45058 89
imp 45059 89
all 45060
imp 45061 89
+ 40452 29062
+ 45063 27632
= 45064 33787
imp 45065 89
all 45066
imp 45067 89
imp 45068 89
all 45069
imp 45070 89
imp 45071 89
imp 45062 45072
imp 45073 89
imp 45074 89
imp 40493 45075
imp 45076 89
imp 464 45077
imp 45053 45078
imp 433 45079
imp 45046 45080
imp 398 45081
all 45082
all 45083
all 45084
all 45085
all 45086
imp 45039 3658
imp 45088 89
imp 45089 89
imp 45087 45090
imp 45091 89
imp 45092 89
imp 393 45093
imp 45094 89
imp 45095 89
imp 45039 45096
imp 45097 89
imp 45098 89
all 45099
imp 45100 89
imp 45101 89
all 45102
imp 45103 89
imp 45104 89
all 45105
imp 45106 89
spec 3679 51 6095
s 13196
= 362 45109
imp 45110 89
all 45111
imp 45112 89
* 1 45109
+ 45114 51
= 51 45115
imp 45116 89
all 45117
imp 45118 89
imp 45119 89
imp 45113 45120
imp 45121 89
* 246 51
s 45123
= 244 45124
imp 45125 89
all 45126
imp 45127 89
* 1 45124
+ 45129 132
= 51 45130
imp 45131 89
all 45132
imp 45133 89
imp 45134 89
imp 45128 45135
imp 45136 89
* 434 51
s 45138
= 174 45139
imp 45140 89
all 45141
imp 45142 89
* 1 45139
+ 45144 17
= 51 45145
imp 45146 89
all 45147
imp 45148 89
imp 45149 89
imp 45143 45150
imp 45151 89
imp 464 40478
imp 45152 45153
imp 433 45154
imp 45137 45155
imp 398 45156
all 45157
all 45158
all 45159
all 45160
all 45161
imp 45122 3658
imp 45163 89
imp 45164 89
imp 45162 45165
imp 45166 89
imp 45167 89
imp 393 45168
imp 45169 89
imp 45170 89
imp 45122 45171
imp 45172 89
imp 45173 89
all 45174
imp 45175 89
imp 45176 89
all 45177
imp 45178 89
spec 45105 51 6095
= 0 426
imp 45181 89
all 45182
imp 45183 89
imp 45184 89
imp 423 45185
imp 45186 89
= 0 457
imp 45188 89
all 45189
imp 45190 89
imp 45191 89
imp 455 45192
imp 45193 89
+ 28323 40412
+ 45195 5013
= 45196 5039
imp 45197 89
all 45198
imp 45199 89
imp 45200 89
all 45201
imp 45202 89
+ 4014 40422
+ 45204 5013
= 45205 5047
imp 45206 89
all 45207
imp 45208 89
imp 45209 89
all 45210
imp 45211 89
imp 45212 89
imp 45203 45213
imp 45214 89
imp 45215 89
imp 5008 45216
imp 45217 89
imp 45194 45218
imp 45152 45219
imp 45187 45220
imp 45137 45221
imp 398 45222
all 45223
all 45224
all 45225
all 45226
all 45227
imp 39231 89
imp 45122 45229
imp 45230 89
imp 45231 89
imp 45228 45232
imp 45233 89
imp 45234 89
imp 39231 45235
imp 45236 89
imp 45237 89
imp 45122 45238
imp 45239 89
imp 45240 89
all 45241
imp 45242 89
spec 45177 0 6095
= 378 45109
imp 45245 89
all 45246
imp 45247 89
+ 45114 0
= 0 45249
imp 45250 89
all 45251
imp 45252 89
imp 45253 89
imp 45248 45254
imp 45255 89
= 416 45124
imp 45257 89
all 45258
imp 45259 89
+ 45129 117
= 0 45261
imp 45262 89
all 45263
imp 45264 89
imp 45265 89
imp 45260 45266
imp 45267 89
= 7 45139
imp 45269 89
all 45270
imp 45271 89
+ 45144 5
= 0 45273
imp 45274 89
all 45275
imp 45276 89
imp 45277 89
imp 45272 45278
imp 45279 89
imp 45280 5401
imp 45152 45281
imp 45268 45282
imp 45137 45283
imp 398 45284
all 45285
all 45286
all 45287
all 45288
all 45289
imp 45256 89
imp 45122 45291
imp 45292 89
imp 45293 89
imp 45290 45294
imp 45295 89
imp 45296 89
imp 45256 45297
imp 45298 89
imp 45299 89
imp 45122 45300
imp 45301 89
spec 45241 51 6095
+ 361 0
= 45304 45109
spec 45111 0 6095
= 45304 1
= 1 45109
= 45109 1
= 45109 198
refl 45109
law 45311
subst 45310 13196 51 13207 45312
subst 45309 361 13069 13173 45313
subst 45308 45109 13069 45314 45312
= 45304 39414
refl 45304
law 45317
subst 45316 361 13069 13173 45318
subst 45307 13143 13069 13147 45319
subst 45307 13069 45109 45315 45320
mp 45305 45306 45321
intro 45322
mp 45113 6095 45323
* 0 45109
+ 45325 51
= 51 45326
spec 45117 0 6095
= 1 45326
= 45326 1
+ 0 51
spec 3 51 6095
+ 1 51
= 45326 45333
= 45325 1
* 0 13069
spec 49 13069 6095
= 45325 48
refl 45325
law 45339
subst 45338 45109 13069 45314 45340
subst 45335 45336 0 45337 45341
refl 45326
law 45343
subst 45334 45325 0 45342 45344
subst 45330 45331 51 45332 45345
subst 45329 45326 51 45346 45344
mp 45327 45328 45347
intro 45348
mp 45119 45324 45349
intro 45350
mp 45122 6095 45351
= 13069 45109
spec 45246 51 6095
mp 45353 45354 45315
intro 45355
mp 45248 6095 45356
+ 45325 0
= 0 45358
spec 45251 0 6095
= 1 45358
= 45358 1
= 45358 39414
refl 45358
law 45364
subst 45363 45325 0 45342 45365
subst 45362 15929 0 15931 45366
subst 45361 45358 0 45367 45365
mp 45359 45360 45368
intro 45369
mp 45253 45357 45370
intro 45371
mp 45256 6095 45372
= 394 245
imp 45374 89
all 45375
imp 45376 89
spec 186 132 6095
= 524 0
imp 45379 89
all 45380
imp 45381 89
imp 102 36473
imp 45382 45383
spec 36486 0 36487
spec 45384 132 45385
mp 398 45386 6095
spec 102 132 6095
mp 2604 45387 45388
mp 45377 45378 45389
intro 45390
dne 45391
intro 45392
intro 45393
intro 45394
intro 45395
intro 45396
gen 45397
gen 45398
gen 45399
gen 45400
gen 45401
mp 45290 6095 45402
mp 45256 45352 45372
intro 45404
mp 45293 45403 45405
intro 45406
mp 45296 45373 45407
intro 45408
mp 45299 45352 45409
intro 45410
mp 45302 45303 45411
intro 45412
mp 45243 45244 45413
intro 45414
mp 45179 45180 45415
intro 45416
mp 45107 45108 45417
intro 45418
gen 45419
gen 45420
gen 45421
mp 3684 45032 45422
intro 45423
= 38726 17
imp 45425 89
all 45426
imp 45427 89
imp 45428 196
= 25 266
imp 45430 89
all 45431
imp 45432 89
= 2257 523
imp 3485 4080
imp 45435 89
imp 45436 89
imp 629 45437
imp 45438 89
imp 45439 89
all 45440
imp 45441 89
imp 45442 89
all 45443
imp 45444 89
imp 45445 2353
imp 45446 89
imp 45447 89
imp 45434 45448
imp 45449 89
imp 45450 89
all 45451
imp 45452 89
imp 45453 89
all 45454
imp 45455 89
imp 45456 89
all 45457
imp 45458 89
imp 45459 89
all 45460
imp 45461 89
imp 45433 45462
imp 45463 89
imp 45429 45464
imp 45465 89
imp 45466 89
all 45467
imp 45468 89
all 45469
imp 3606 45470
all 45471
imp 1627 196
imp 30139 89
all 45474
imp 45475 89
= 2257 0
imp 6224 2353
imp 45478 89
imp 45479 89
imp 45477 45480
imp 45481 89
imp 45482 89
all 45483
imp 45484 89
imp 45485 89
all 45486
imp 45487 89
imp 45488 89
all 45489
imp 45490 89
imp 45491 89
all 45492
imp 45493 89
imp 45476 45494
imp 45495 89
imp 45473 45496
imp 45497 89
imp 45498 89
all 45499
imp 45500 89
all 45501
ind 3606
imp 1631 3144
= 3146 0
imp 6224 3204
imp 45506 89
imp 45507 89
imp 45505 45508
imp 45509 89
imp 45510 89
all 45511
imp 45512 89
imp 45513 89
all 45514
imp 45515 89
imp 45516 89
all 45517
imp 45518 89
imp 45519 89
all 45520
imp 45521 89
imp 4892 45522
imp 45523 89
imp 45504 45524
imp 45525 89
spec 45499 0 6095
imp 1631 45526
spec 3227 0 6095
spec 45528 1 45529
mp 1631 45530 35316
mp 45526 45527 45531
intro 45532
mp 45501 6095 45533
intro 45534
imp 1631 2507
imp 6224 3445
imp 45537 89
imp 45538 89
imp 45505 45539
imp 45540 89
imp 45541 89
all 45542
imp 45543 89
imp 45544 89
all 45545
imp 45546 89
imp 45547 89
all 45548
imp 45549 89
imp 45550 89
all 45551
imp 45552 89
imp 4892 45553
imp 45554 89
imp 45536 45555
imp 45556 89
spec 45499 51 6095
spec 2598 0 6095
subst 45557 0 1 34451 45559
mp 45557 45558 45560
intro 45561
mp 45501 6095 45562
intro 45563
mp 197 45535 45564
intro 45565
dne 45566
gen 45567
mp 45502 45503 45568
spec 203 1 6095
mp 197 45570 6095
= 3538 117
imp 45572 89
all 45573
imp 45574 89
imp 45575 196
= 118 243
imp 45577 89
all 45578
imp 45579 89
= 2390 2190
imp 3572 2467
imp 45582 89
imp 45583 89
imp 45581 45584
imp 45585 89
imp 45586 89
all 45587
imp 45588 89
imp 45589 89
all 45590
imp 45591 89
imp 45592 89
all 45593
imp 45594 89
imp 45595 89
all 45596
imp 45597 89
imp 45580 45598
imp 45599 89
imp 45576 45600
imp 45601 89
imp 45602 89
all 45603
imp 45604 89
imp 34096 196
= 25 132
imp 45607 89
all 45608
imp 45609 89
= 2257 424
imp 2409 2353
imp 45612 89
imp 45613 89
imp 45611 45614
imp 45615 89
imp 45616 89
all 45617
imp 45618 89
imp 45619 89
all 45620
imp 45621 89
imp 45622 89
all 45623
imp 45624 89
imp 45625 89
all 45626
imp 45627 89
imp 45610 45628
imp 45629 89
imp 45606 45630
imp 45631 89
imp 45632 89
all 45633
spec 37549 1 6095
= 3360 132
imp 45636 89
all 45637
imp 45638 89
imp 45639 196
= 133 246
imp 45641 89
all 45642
imp 45643 89
= 3240 1156
imp 3265 2350
imp 45646 89
imp 45647 89
imp 3401 45648
imp 45649 89
imp 45650 89
imp 45645 45651
imp 45652 89
imp 45653 89
all 45654
imp 45655 89
imp 45656 89
all 45657
imp 45658 89
imp 45659 89
all 45660
imp 45661 89
imp 45662 89
all 45663
imp 45664 89
imp 45644 45665
imp 45666 89
imp 45640 45667
imp 45668 89
imp 45669 89
all 45670
imp 45671 89
= 394 266
imp 45673 89
all 45674
imp 45675 89
imp 45676 196
= 3477 399
imp 2623 3516
imp 45679 89
imp 45680 89
imp 45678 45681
imp 45682 89
imp 45683 89
all 45684
imp 45685 89
imp 45686 89
all 45687
imp 45688 89
imp 45689 89
all 45690
imp 45691 89
imp 45692 89
all 45693
imp 45694 89
imp 3796 45695
imp 45696 89
imp 45677 45697
imp 45698 89
imp 45699 89
all 45700
= 524 17
imp 45702 89
all 45703
imp 45704 89
imp 45705 196
= 25 417
imp 45707 89
all 45708
imp 45709 89
= 2257 406
imp 5134 2353
imp 45712 89
imp 45713 89
imp 45711 45714
imp 45715 89
imp 45716 89
all 45717
imp 45718 89
imp 45719 89
all 45720
imp 45721 89
imp 45722 89
all 45723
imp 45724 89
imp 45725 89
all 45726
imp 45727 89
imp 45710 45728
imp 45729 89
imp 45706 45730
imp 45731 89
imp 45732 89
all 45733
imp 45734 89
spec 45735 6 6095
= 29845 245
imp 45737 89
all 45738
imp 45739 89
imp 45740 196
= 5104 523
imp 45742 89
all 45743
imp 45744 89
= 5109 2266
imp 5158 2350
imp 45747 89
imp 45748 89
imp 29883 45749
imp 45750 89
imp 45751 89
imp 45746 45752
imp 45753 89
imp 45754 89
all 45755
imp 45756 89
imp 45757 89
all 45758
imp 45759 89
imp 45760 89
all 45761
imp 45762 89
imp 45763 89
all 45764
imp 45765 89
imp 45745 45766
imp 45767 89
imp 45741 45768
imp 45769 89
imp 45770 89
all 45771
imp 45772 89
imp 45639 221
imp 3265 3408
imp 45775 89
imp 45776 89
imp 3401 45777
imp 45778 89
imp 45779 89
imp 45645 45780
imp 45781 89
imp 45782 89
all 45783
imp 45784 89
imp 45785 89
all 45786
imp 45787 89
imp 45788 89
all 45789
imp 45790 89
imp 45791 89
all 45792
imp 45793 89
imp 45644 45794
imp 45795 89
imp 45774 45796
imp 45797 89
spec 45771 8 6095
= 29845 5
imp 45800 89
all 45801
imp 45802 89
= 18 0
imp 45803 45804
= 8 523
imp 45806 89
all 45807
imp 45808 89
= 3146 2266
* 59 35022
= 45811 17
imp 45812 89
imp 752 45813
imp 45814 89
imp 45815 89
imp 3195 45816
imp 45817 89
imp 45818 89
imp 29883 45819
imp 45820 89
imp 45821 89
imp 45810 45822
imp 45823 89
imp 45824 89
all 45825
imp 45826 89
imp 45827 89
all 45828
imp 45829 89
imp 45830 89
all 45831
imp 45832 89
imp 45833 89
all 45834
imp 45835 89
imp 45809 45836
imp 45837 89
imp 45805 45838
imp 45839 89
subst 6670 117 173 6095 6823
= 394 117
imp 45842 89
all 45843
imp 45844 89
imp 45845 2384
= 2390 399
imp 2623 2442
imp 45848 89
imp 45849 89
imp 45847 45850
imp 45851 89
imp 45852 89
all 45853
imp 45854 89
imp 45855 89
all 45856
imp 45857 89
imp 45858 89
all 45859
imp 45860 89
imp 45861 89
all 45862
imp 45863 89
imp 44467 45864
imp 45865 89
imp 45846 45866
imp 45867 89
= 524 132
imp 45869 89
all 45870
imp 45871 89
imp 45872 609
= 133 417
imp 45874 89
all 45875
imp 45876 89
= 3240 406
imp 3265 758
imp 45879 89
imp 45880 89
imp 5134 45881
imp 45882 89
imp 45883 89
imp 45878 45884
imp 45885 89
imp 45886 89
all 45887
imp 45888 89
imp 45889 89
all 45890
imp 45891 89
imp 45892 89
all 45893
imp 45894 89
imp 45895 89
all 45896
imp 45897 89
imp 45877 45898
imp 45899 89
imp 45873 45900
imp 45901 89
= 524 243
imp 45903 89
all 45904
imp 45905 89
imp 45906 196
= 244 417
imp 45908 89
all 45909
imp 45910 89
= 3299 406
imp 5134 3338
imp 45913 89
imp 45914 89
imp 45912 45915
imp 45916 89
imp 45917 89
all 45918
imp 45919 89
imp 45920 89
all 45921
imp 45922 89
imp 45923 89
all 45924
imp 45925 89
imp 45926 89
all 45927
imp 45928 89
imp 45911 45929
imp 45930 89
imp 45907 45931
imp 45932 89
= 29845 243
imp 45934 89
all 45935
imp 45936 89
imp 45937 30139
= 244 523
imp 45939 89
all 45940
imp 45941 89
= 3299 2266
imp 3335 30147
imp 45944 89
imp 45945 89
imp 29883 45946
imp 45947 89
imp 45948 89
imp 45943 45949
imp 45950 89
imp 45951 89
all 45952
imp 45953 89
imp 45954 89
all 45955
imp 45956 89
imp 45957 89
all 45958
imp 45959 89
imp 45960 89
all 45961
imp 45962 89
imp 45942 45963
imp 45964 89
imp 45938 45965
imp 45966 89
imp 45933 45967
imp 45902 45968
= 2191 245
imp 45970 89
all 45971
imp 45972 89
imp 45973 2384
= 5104 424
imp 45975 89
all 45976
imp 45977 89
= 5109 845
imp 5158 2439
imp 45980 89
imp 45981 89
imp 2226 45982
imp 45983 89
imp 45984 89
imp 45979 45985
imp 45986 89
imp 45987 89
all 45988
imp 45989 89
imp 45990 89
all 45991
imp 45992 89
imp 45993 89
all 45994
imp 45995 89
imp 45996 89
all 45997
imp 45998 89
imp 45978 45999
imp 46000 89
imp 45974 46001
imp 46002 89
= 2191 246
imp 46004 89
all 46005
imp 46006 89
imp 46007 196
= 394 424
imp 46009 89
all 46010
imp 46011 89
= 29855 845
imp 2226 29923
imp 46014 89
imp 46015 89
imp 46013 46016
imp 46017 89
imp 46018 89
all 46019
imp 46020 89
imp 46021 89
all 46022
imp 46023 89
imp 46024 89
all 46025
imp 46026 89
imp 46027 89
all 46028
imp 46029 89
imp 46012 46030
imp 46031 89
imp 46008 46032
imp 46033 89
= 29947 246
imp 46035 89
all 46036
imp 46037 89
imp 46038 221
= 394 2190
imp 46040 89
all 46041
imp 46042 89
= 29855 846
imp 29895 3408
imp 46045 89
imp 46046 89
imp 29969 46047
imp 46048 89
imp 46049 89
imp 46044 46050
imp 46051 89
imp 46052 89
all 46053
imp 46054 89
imp 46055 89
all 46056
imp 46057 89
imp 46058 89
all 46059
imp 46060 89
imp 46061 89
all 46062
imp 46063 89
imp 46043 46064
imp 46065 89
imp 46039 46066
imp 46067 89
imp 46034 46068
imp 46003 46069
all 46070
spec 30350 17 30351
spec 46071 5 46072
spec 45969 1 46073
mp 45868 46074 6095
mp 45699 46075 6095
subst 45840 173 117 45841 46076
mp 45798 45799 46077
intro 46078
mp 45773 6095 46079
intro 46080
gen 46081
mp 45701 45736 46082
intro 46083
dne 46084
mp 45672 6095 46085
intro 46086
gen 46087
mp 45634 45635 46088
intro 46089
dne 46090
mp 45605 6095 46091
intro 46092
gen 46093
mp 201 45571 46094
intro 46095
dne 46096
mp 45469 6095 46097
intro 46098
+ 638 1
= 46100 5
imp 46101 89
all 46102
imp 46103 89
imp 46104 2507
= 8 173
imp 46106 89
all 46107
imp 46108 89
= 3146 246
imp 38178 654
all 46111
all 46112
imp 46113 40367
imp 46114 89
imp 46115 89
imp 629 46116
imp 46117 89
imp 46118 89
all 46119
imp 46120 89
imp 46121 89
all 46122
imp 46123 89
imp 46124 3445
imp 46125 89
imp 46126 89
imp 46110 46127
imp 46128 89
imp 46129 89
all 46130
imp 46131 89
imp 46132 89
all 46133
imp 46134 89
imp 46135 89
all 46136
imp 46137 89
imp 46138 89
all 46139
imp 46140 89
imp 46109 46141
imp 46142 89
imp 46105 46143
imp 46144 89
spec 45467 51 6095
= 38726 5
imp 46147 89
all 46148
imp 46149 89
imp 46150 2507
= 8 266
imp 46152 89
all 46153
imp 46154 89
= 3146 523
imp 45445 3445
imp 46157 89
imp 46158 89
imp 46156 46159
imp 46160 89
imp 46161 89
all 46162
imp 46163 89
imp 46164 89
all 46165
imp 46166 89
imp 46167 89
all 46168
imp 46169 89
imp 46170 89
all 46171
imp 46172 89
imp 46155 46173
imp 46174 89
imp 46151 46175
imp 46176 89
spec 2598 6 6095
subst 46177 0 1 34451 46178
mp 46145 46146 46179
intro 46180
mp 45469 6095 46181
intro 46182
mp 197 46099 46183
intro 46184
dne 46185
gen 46186
intro 46187
gen 46188
mp 45472 45569 46189
mp 3607 45424 46190
intro 46191
imp 2383 89
imp 23129 89
= 17 117
imp 46195 89
imp 23763 34100
imp 1910 46197
spec 215 17 6095
spec 46198 117 46199
imp 44646 89
= 8 245
imp 46202 89
all 46203
imp 46204 89
imp 46201 46205
spec 1598 117 6095
spec 46206 17 46207
mp 46193 46208 6095
mp 2389 46200 46209
subst 3699 17 117 6095 6945
mp 23129 6095 46211
intro 46212
mp 46196 46210 46213
imp 3364 45804
imp 3335 45816
imp 46216 89
imp 46217 89
imp 3401 46218
imp 46219 89
imp 46220 89
imp 3366 46221
imp 46222 89
imp 46223 89
all 46224
imp 46225 89
imp 46226 89
all 46227
imp 46228 89
imp 46229 89
all 46230
imp 46231 89
imp 46232 89
all 46233
imp 46234 89
imp 250 46235
imp 46236 89
imp 46215 46237
imp 46238 89
imp 3293 2384
imp 3335 2439
imp 46241 89
imp 46242 89
imp 2623 46243
imp 46244 89
imp 46245 89
imp 3300 46246
imp 46247 89
imp 46248 89
all 46249
imp 46250 89
imp 46251 89
all 46252
imp 46253 89
imp 46254 89
all 46255
imp 46256 89
imp 46257 89
all 46258
imp 46259 89
imp 3298 46260
imp 46261 89
imp 46240 46262
imp 46263 89
imp 3234 609
imp 2623 45881
imp 46266 89
imp 46267 89
imp 3241 46268
imp 46269 89
imp 46270 89
all 46271
imp 46272 89
imp 46273 89
all 46274
imp 46275 89
imp 46276 89
all 46277
imp 46278 89
imp 46279 89
all 46280
imp 46281 89
imp 3239 46282
imp 46283 89
imp 46265 46284
imp 46285 89
+ 243 5
= 46287 245
imp 5102 21067
imp 5158 21074
imp 46290 89
imp 46291 89
imp 5134 46292
imp 46293 89
imp 46294 89
imp 5110 46295
imp 46296 89
imp 46297 89
all 46298
imp 46299 89
imp 46300 89
all 46301
imp 46302 89
imp 46303 89
all 46304
imp 46305 89
imp 46306 89
all 46307
imp 46308 89
imp 5108 46309
imp 46310 89
imp 46289 46311
imp 46312 89
imp 29849 34946
+ 424 132
* 59 46315
= 46316 17
imp 46317 89
imp 752 46318
imp 46319 89
imp 46320 89
imp 29895 46321
imp 46322 89
imp 46323 89
imp 29883 46324
imp 46325 89
imp 46326 89
imp 29856 46327
imp 46328 89
imp 46329 89
all 46330
imp 46331 89
imp 46332 89
all 46333
imp 46334 89
imp 46335 89
all 46336
imp 46337 89
imp 46338 89
all 46339
imp 46340 89
imp 29854 46341
imp 46342 89
imp 46314 46343
imp 46344 89
imp 30138 46345
imp 46313 46346
imp 46288 46347
+ 246 17
= 46349 417
imp 46350 30256
all 46351
+ 523 17
= 46353 424
imp 1161 2384
imp 1238 2439
imp 46356 89
imp 46357 89
imp 1204 46358
imp 46359 89
imp 46360 89
imp 1169 46361
imp 46362 89
imp 46363 89
all 46364
imp 46365 89
imp 46366 89
all 46367
imp 46368 89
imp 46369 89
all 46370
imp 46371 89
imp 46372 89
all 46373
imp 46374 89
imp 1167 46375
imp 46376 89
imp 46355 46377
imp 46378 89
imp 5578 196
imp 5486 2350
imp 46381 89
imp 46382 89
imp 1204 46383
imp 46384 89
imp 46385 89
imp 5584 46386
imp 46387 89
imp 46388 89
all 46389
imp 46390 89
imp 46391 89
all 46392
imp 46393 89
imp 46394 89
all 46395
imp 46396 89
imp 46397 89
all 46398
imp 46399 89
imp 5583 46400
imp 46401 89
imp 46380 46402
imp 46403 89
imp 5417 221
imp 5486 3408
imp 46406 89
imp 46407 89
imp 5455 46408
imp 46409 89
imp 46410 89
imp 5424 46411
imp 46412 89
imp 46413 89
all 46414
imp 46415 89
imp 46416 89
all 46417
imp 46418 89
imp 46419 89
all 46420
imp 46421 89
imp 46422 89
all 46423
imp 46424 89
imp 5422 46425
imp 46426 89
imp 46405 46427
imp 46428 89
imp 46404 46429
imp 46379 46430
imp 46354 46431
all 46432
all 46433
= 3229 399
= 2970 132
imp 46436 89
all 46437
imp 46438 89
imp 46439 2384
= 133 406
imp 46441 89
all 46442
imp 46443 89
= 3240 690
imp 3014 3268
imp 46446 89
imp 46447 89
imp 46445 46448
imp 46449 89
imp 46450 89
all 46451
imp 46452 89
imp 46453 89
all 46454
imp 46455 89
imp 46456 89
all 46457
imp 46458 89
imp 46459 89
all 46460
imp 46461 89
imp 46444 46462
imp 46463 89
imp 46440 46464
imp 46465 89
= 2970 243
imp 46467 89
all 46468
imp 46469 89
imp 46470 196
= 3299 690
imp 3014 3338
imp 46473 89
imp 46474 89
imp 46472 46475
imp 46476 89
imp 46477 89
all 46478
imp 46479 89
imp 46480 89
all 46481
imp 46482 89
imp 46483 89
all 46484
imp 46485 89
imp 46486 89
all 46487
imp 46488 89
imp 4994 46489
imp 46490 89
imp 46471 46491
imp 46492 89
+ 3486 1
= 46494 243
imp 46495 89
all 46496
imp 46497 89
imp 46498 221
= 244 2266
imp 46500 89
all 46501
imp 46502 89
= 3299 691
imp 16090 16987
imp 46505 89
imp 46506 89
imp 629 46507
imp 46508 89
imp 46509 89
all 46510
imp 46511 89
imp 46512 89
all 46513
imp 46514 89
imp 46515 3411
imp 46516 89
imp 46517 89
imp 46504 46518
imp 46519 89
imp 46520 89
all 46521
imp 46522 89
imp 46523 89
all 46524
imp 46525 89
imp 46526 89
all 46527
imp 46528 89
imp 46529 89
all 46530
imp 46531 89
imp 46503 46532
imp 46533 89
imp 46499 46534
imp 46535 89
imp 46493 46536
imp 46466 46537
imp 46435 46538
all 46539
all 46540
all 46541
spec 3439 132 6095
spec 46542 117 46543
spec 46434 1 46544
spec 46352 17 46545
spec 46348 5 46546
mp 3473 46547 6095
mp 46286 46548 6095
mp 46264 46549 6095
mp 46239 6095 46550
intro 46551
gen 46552
mp 3475 46214 46553
intro 46554
dne 46555
mp 3596 6095 46556
intro 46557
imp 3364 196
imp 3401 3338
imp 46560 89
imp 46561 89
imp 3366 46562
imp 46563 89
imp 46564 89
all 46565
imp 46566 89
imp 46567 89
all 46568
imp 46569 89
imp 46570 89
all 46571
imp 46572 89
imp 46573 89
all 46574
imp 46575 89
imp 250 46576
imp 46577 89
imp 46559 46578
imp 46579 89
= 1 18
= 13 51
= 416 117
imp 46583 89
all 46584
imp 46585 89
imp 46586 2507
= 2390 417
imp 2433 2574
imp 46589 89
imp 46590 89
imp 2293 46591
imp 46592 89
imp 46593 89
imp 46588 46594
imp 46595 89
imp 46596 89
all 46597
imp 46598 89
imp 46599 89
all 46600
imp 46601 89
imp 46602 89
all 46603
imp 46604 89
imp 46605 89
all 46606
imp 46607 89
imp 34308 46608
imp 46609 89
imp 46587 46610
imp 46611 89
imp 46586 2384
imp 2293 2442
imp 46614 89
imp 46615 89
imp 46588 46616
imp 46617 89
imp 46618 89
all 46619
imp 46620 89
imp 46621 89
all 46622
imp 46623 89
imp 46624 89
all 46625
imp 46626 89
imp 46627 89
all 46628
imp 46629 89
imp 34308 46630
imp 46631 89
imp 46613 46632
imp 46633 89
= 244 132
imp 46635 89
all 46636
imp 46637 89
imp 46638 609
= 3240 424
imp 2409 45881
imp 46641 89
imp 46642 89
imp 46640 46643
imp 46644 89
imp 46645 89
all 46646
imp 46647 89
imp 46648 89
all 46649
imp 46650 89
imp 46651 89
all 46652
imp 46653 89
imp 46654 89
all 46655
imp 46656 89
imp 34312 46657
imp 46658 89
imp 46639 46659
imp 46660 89
imp 46638 196
imp 2409 45648
imp 46663 89
imp 46664 89
imp 46640 46665
imp 46666 89
imp 46667 89
all 46668
imp 46669 89
imp 46670 89
all 46671
imp 46672 89
imp 46673 89
all 46674
imp 46675 89
imp 46676 89
all 46677
imp 46678 89
imp 34312 46679
imp 46680 89
imp 46662 46681
imp 46682 89
imp 46683 3813
imp 46661 46684
imp 45377 2384
= 5109 399
imp 2623 45982
imp 46688 89
imp 46689 89
imp 46687 46690
imp 46691 89
imp 46692 89
all 46693
imp 46694 89
imp 46695 89
all 46696
imp 46697 89
imp 46698 89
all 46699
imp 46700 89
imp 46701 89
all 46702
imp 46703 89
imp 34326 46704
imp 46705 89
imp 46686 46706
imp 46707 89
imp 45377 196
imp 2623 45749
imp 46710 89
imp 46711 89
imp 46687 46712
imp 46713 89
imp 46714 89
all 46715
imp 46716 89
imp 46717 89
all 46718
imp 46719 89
imp 46720 89
all 46721
imp 46722 89
imp 46723 89
all 46724
imp 46725 89
imp 34326 46726
imp 46727 89
imp 46709 46728
imp 46729 89
imp 46730 109
imp 46708 46731
all 46732
= 524 117
imp 46734 89
all 46735
imp 46736 89
imp 46737 2384
= 118 417
imp 46739 89
all 46740
imp 46741 89
= 2390 406
imp 5134 2442
imp 46744 89
imp 46745 89
imp 46743 46746
imp 46747 89
imp 46748 89
all 46749
imp 46750 89
imp 46751 89
all 46752
imp 46753 89
imp 46754 89
all 46755
imp 46756 89
imp 46757 89
all 46758
imp 46759 89
imp 46742 46760
imp 46761 89
imp 46738 46762
imp 46763 89
imp 46737 196
imp 5134 2467
imp 46766 89
imp 46767 89
imp 46743 46768
imp 46769 89
imp 46770 89
all 46771
imp 46772 89
imp 46773 89
all 46774
imp 46775 89
imp 46776 89
all 46777
imp 46778 89
imp 46779 89
all 46780
imp 46781 89
imp 46742 46782
imp 46783 89
imp 46765 46784
imp 46785 89
imp 46786 109
imp 46764 46787
all 46788
all 46789
spec 2493 17 6095
spec 46790 17 46791
spec 46733 5 46792
spec 46685 51 46793
imp 3765 609
= 3240 132
imp 2544 45881
imp 46797 89
imp 46798 89
imp 46796 46799
imp 46800 89
imp 46801 89
all 46802
imp 46803 89
imp 46804 89
all 46805
imp 46806 89
imp 46807 89
all 46808
imp 46809 89
imp 46810 89
all 46811
imp 46812 89
imp 1910 46813
imp 46814 89
imp 46795 46815
imp 46816 89
subst 46817 117 17 6095 6095
mp 46634 46794 46818
spec 3466 17 6095
mp 46612 46819 46820
subst 3718 5 51 46821 6659
= 378 51
imp 3359 196
imp 3293 46824
imp 45732 196
imp 45705 46826
all 46827
spec 2378 117 6095
spec 46828 173 46829
spec 46825 1 46830
subst 6670 117 17 6095 6823
spec 97 173 6095
subst 44957 17 117 46832 46833
mp 3471 46831 46834
mp 3537 46835 6095
subst 6844 1 0 46836 6852
subst 46823 0 1 46837 13164
subst 46582 51 5 46822 46838
subst 46581 8 51 46839 10760
imp 44957 2507
= 3299 132
imp 3335 2574
imp 46843 89
imp 46844 89
imp 2544 46845
imp 46846 89
imp 46847 89
imp 46842 46848
imp 46849 89
imp 46850 89
all 46851
imp 46852 89
imp 46853 89
all 46854
imp 46855 89
imp 46856 89
all 46857
imp 46858 89
imp 46859 89
all 46860
imp 46861 89
imp 34100 46862
imp 46863 89
imp 46841 46864
imp 46865 89
= 266 198
refl 173
law 46868
subst 46867 17 117 46832 46869
spec 3466 173 6095
subst 46866 173 266 46870 46871
subst 46580 51 8 46840 46872
mp 3596 6095 46873
intro 46874
mp 46194 46558 46875
intro 46876
dne 46877
mp 3596 6095 46878
intro 46879
= 13 0
imp 3234 196
imp 2623 45648
imp 46883 89
imp 46884 89
imp 3241 46885
imp 46886 89
imp 46887 89
all 46888
imp 46889 89
imp 46890 89
all 46891
imp 46892 89
imp 46893 89
all 46894
imp 46895 89
imp 46896 89
all 46897
imp 46898 89
imp 3239 46899
imp 46900 89
imp 46882 46901
imp 46902 89
imp 46903 196
imp 3234 46904
spec 46828 17 46829
spec 46905 5 46906
mp 2383 46907 6095
mp 2463 46908 6095
subst 3718 5 0 46909 6659
= 2 0
imp 1910 44646
imp 3234 46912
imp 113 36473
imp 45705 46914
all 46915
spec 130 266 6095
spec 46916 17 46917
spec 46913 173 46918
mp 2383 46919 6095
spec 107 17 6095
mp 34245 46920 46921
mp 3471 46831 46922
mp 3537 46923 6095
subst 6844 1 0 46924 6852
subst 46911 0 1 46925 15931
subst 46881 0 5 46910 46926
subst 46581 8 0 46927 10760
= 3360 5
imp 46929 89
all 46930
imp 46931 89
imp 46932 3144
= 8 246
imp 46934 89
all 46935
imp 46936 89
= 3146 1156
imp 3401 3204
imp 46939 89
imp 46940 89
imp 46938 46941
imp 46942 89
imp 46943 89
all 46944
imp 46945 89
imp 46946 89
all 46947
imp 46948 89
imp 46949 89
all 46950
imp 46951 89
imp 46952 89
all 46953
imp 46954 89
imp 46937 46955
imp 46956 89
imp 46933 46957
imp 46958 89
imp 46932 46959
spec 3227 266 6095
spec 46960 173 46961
= 3360 6
imp 46963 89
all 46964
imp 46965 89
imp 44646 46966
spec 180 266 6095
spec 46967 17 46968
mp 2383 46969 6095
mp 3542 46962 46970
subst 46580 0 8 46928 46971
mp 3596 6095 46972
intro 46973
mp 46193 46880 46974
intro 46975
dne 46976
intro 46977
intro 46978
gen 46979
gen 46980
gen 46981
gen 46982
mp 3602 46192 46983
intro 46984
spec 2084 1 6095
imp 34188 2507
= 25 17
imp 46988 89
all 46989
imp 46990 89
= 2257 245
imp 2327 2574
imp 46993 89
imp 46994 89
imp 3171 46995
imp 46996 89
imp 46997 89
imp 46992 46998
imp 46999 89
imp 47000 89
all 47001
imp 47002 89
imp 47003 89
all 47004
imp 47005 89
imp 47006 89
all 47007
imp 47008 89
imp 47009 89
all 47010
imp 47011 89
imp 46991 47012
imp 47013 89
imp 46987 47014
imp 47015 89
* 52 51
= 47017 1
= 21638 5
= 34447 17
= 2569 5
imp 47021 46612
imp 2097 47022
imp 2184 47023
imp 2184 47024
imp 47020 47025
= 34448 117
imp 37918 89
imp 725 47028
imp 47029 89
imp 47030 89
imp 629 47031
imp 47032 89
imp 47033 89
all 47034
imp 47035 89
imp 47036 89
all 47037
imp 47038 89
imp 972 89
imp 725 47040
imp 47041 89
imp 47042 89
imp 629 47043
imp 47044 89
imp 47045 89
all 47046
imp 47047 89
imp 47048 89
all 47049
imp 47050 89
imp 46638 2507
imp 3265 2574
imp 47053 89
imp 47054 89
imp 2409 47055
imp 47056 89
imp 47057 89
imp 46640 47058
imp 47059 89
imp 47060 89
all 47061
imp 47062 89
imp 47063 89
all 47064
imp 47065 89
imp 47066 89
all 47067
imp 47068 89
imp 47069 89
all 47070
imp 47071 89
imp 34312 47072
imp 47073 89
imp 47052 47074
imp 47075 89
imp 2570 47076
imp 2097 47077
imp 47051 47078
imp 47039 47079
imp 47027 47080
all 47081
= 34585 132
imp 45377 2507
imp 5158 2574
imp 47085 89
imp 47086 89
imp 2623 47087
imp 47088 89
imp 47089 89
imp 46687 47090
imp 47091 89
imp 47092 89
all 47093
imp 47094 89
imp 47095 89
all 47096
imp 47097 89
imp 47098 89
all 47099
imp 47100 89
imp 47101 89
all 47102
imp 47103 89
imp 34326 47104
imp 47105 89
imp 47084 47106
imp 47107 89
imp 2570 47108
imp 2097 47109
imp 3195 47110
imp 2544 47111
imp 47083 47112
all 47113
all 47114
= 524 417
imp 47116 89
all 47117
imp 47118 89
imp 47119 2507
= 616 406
imp 718 2574
imp 47122 89
imp 47123 89
imp 5134 47124
imp 47125 89
imp 47126 89
imp 47121 47127
imp 47128 89
imp 47129 89
all 47130
imp 47131 89
imp 47132 89
all 47133
imp 47134 89
imp 47135 89
all 47136
imp 47137 89
imp 47138 89
all 47139
imp 47140 89
imp 35125 47141
imp 47142 89
imp 47120 47143
imp 47144 89
imp 2570 47145
imp 752 47146
imp 2327 47147
imp 3171 47148
imp 46992 47149
all 47150
all 47151
all 47152
= 2191 424
imp 47154 89
all 47155
imp 47156 89
imp 47157 2196
= 1168 845
imp 2226 37759
imp 47160 89
imp 47161 89
imp 47159 47162
imp 47163 89
imp 47164 89
all 47165
imp 47166 89
imp 47167 89
all 47168
imp 47169 89
imp 47170 89
all 47171
imp 47172 89
imp 47173 89
all 47174
imp 47175 89
imp 35135 47176
imp 47177 89
imp 47158 47178
imp 47179 89
imp 2329 47180
imp 752 47181
imp 2433 47182
imp 2293 47183
imp 46588 47184
all 47185
all 47186
all 47187
all 47188
imp 39242 2196
imp 1204 2235
imp 47191 89
imp 47192 89
imp 39248 47193
imp 47194 89
imp 47195 89
all 47196
imp 47197 89
imp 47198 89
all 47199
imp 47200 89
imp 47201 89
all 47202
imp 47203 89
imp 47204 89
all 47205
imp 47206 89
imp 39247 47207
imp 47208 89
imp 47190 47209
imp 47210 89
imp 2329 47211
imp 752 47212
imp 2327 47213
imp 2409 47214
imp 45611 47215
all 47216
all 47217
all 47218
all 47219
all 47220
spec 2505 5 6095
spec 47221 5 47222
spec 47189 51 47223
spec 47153 0 47224
spec 47115 1 47225
spec 47082 1 47226
spec 47026 51 47227
mp 47019 47228 21640
mp 2044 47229 6095
mp 2044 47230 6095
mp 1618 47231 6095
* 5 51
* 47233 51
= 47234 1
spec 53 1 6095
= 47234 52
refl 47017
law 47238
subst 47237 52 1 47236 47239
subst 47235 52 1 47236 47240
mp 47018 47232 47241
mp 47016 6095 47242
intro 47243
gen 47244
mp 2083 46986 47245
intro 47246
dne 47247
gen 47248
mp 3467 46985 47249
intro 47250
= 416 2302
imp 47252 89
all 47253
imp 47254 89
+ 2307 117
= 17 47256
imp 47257 89
all 47258
imp 47259 89
imp 47260 89
imp 47255 47261
imp 47262 89
imp 47263 89
imp 2300 47264
imp 47265 89
imp 47266 89
imp 629 47267
imp 47268 89
imp 47269 89
all 47270
imp 47271 89
imp 47272 89
all 47273
imp 47274 89
imp 47275 89
all 47276
spec 2084 132 6095
imp 29849 45804
imp 29895 45816
imp 47280 89
imp 47281 89
imp 29883 47282
imp 47283 89
imp 47284 89
imp 29856 47285
imp 47286 89
imp 47287 89
all 47288
imp 47289 89
imp 47290 89
all 47291
imp 47292 89
imp 47293 89
all 47294
imp 47295 89
imp 47296 89
all 47297
imp 47298 89
imp 29854 47299
imp 47300 89
imp 47279 47301
imp 47302 89
= 4948 0
imp 29951 47304
* 59 38218
= 47306 17
imp 47307 89
imp 752 47308
imp 47309 89
imp 47310 89
imp 29993 47311
imp 47312 89
imp 47313 89
imp 29969 47314
imp 47315 89
imp 47316 89
imp 29958 47317
imp 47318 89
imp 47319 89
all 47320
imp 47321 89
imp 47322 89
all 47323
imp 47324 89
imp 47325 89
all 47326
imp 47327 89
imp 47328 89
all 47329
imp 47330 89
imp 29956 47331
imp 47332 89
imp 47305 47333
imp 47334 89
imp 5417 45505
* 59 18417
= 47337 17
imp 47338 89
imp 752 47339
imp 47340 89
imp 47341 89
imp 5486 47342
imp 47343 89
imp 47344 89
imp 5455 47345
imp 47346 89
imp 47347 89
imp 5424 47348
imp 47349 89
imp 47350 89
all 47351
imp 47352 89
imp 47353 89
all 47354
imp 47355 89
imp 47356 89
all 47357
imp 47358 89
imp 47359 89
all 47360
imp 47361 89
imp 5422 47362
imp 47363 89
imp 47336 47364
imp 47365 89
* 246 1
* 726 47367
* 47368 3146
* 2190 17
= 47369 47370
* 1156 117
s 47372
+ 47373 1
= 47374 6961
imp 47375 89
all 47376
imp 47377 89
+ 6966 47372
= 17 47379
imp 47380 89
all 47381
imp 47382 89
imp 47383 89
imp 47378 47384
imp 47385 89
imp 47386 89
imp 46113 47387
imp 47388 89
imp 47389 89
imp 629 47390
imp 47391 89
imp 47392 89
all 47393
imp 47394 89
imp 47395 89
all 47396
imp 47397 89
* 2266 132
s 47399
+ 47400 1
= 47401 3488
imp 47402 89
all 47403
imp 47404 89
+ 3493 47399
= 17 47406
imp 47407 89
all 47408
imp 47409 89
imp 47410 89
imp 47405 47411
imp 47412 89
imp 47413 89
imp 3485 47414
imp 47415 89
imp 47416 89
imp 629 47417
imp 47418 89
imp 47419 89
all 47420
imp 47421 89
imp 47422 89
all 47423
imp 47424 89
* 846 245
s 47426
+ 47427 1
= 47428 3310
imp 47429 89
all 47430
imp 47431 89
+ 3315 47426
= 17 47433
imp 47434 89
all 47435
imp 47436 89
imp 47437 89
imp 47432 47438
imp 47439 89
imp 47440 89
imp 3307 47441
imp 47442 89
imp 47443 89
imp 629 47444
imp 47445 89
imp 47446 89
all 47447
imp 47448 89
imp 47449 89
all 47450
imp 47451 89
+ 523 246
= 47453 2190
+ 2190 523
= 47455 1156
* 603 417
s 47457
+ 47458 1
= 47459 3376
imp 47460 89
all 47461
imp 47462 89
+ 3381 47457
= 17 47464
imp 47465 89
all 47466
imp 47467 89
imp 47468 89
imp 47463 47469
imp 47470 89
imp 47471 89
imp 3373 47472
imp 47473 89
imp 47474 89
imp 629 47475
imp 47476 89
imp 47477 89
all 47478
imp 47479 89
imp 47480 89
all 47481
imp 47482 89
imp 7406 89
imp 3485 47484
imp 47485 89
imp 47486 89
imp 629 47487
imp 47488 89
imp 47489 89
all 47490
imp 47491 89
imp 47492 89
all 47493
imp 47494 89
* 47370 1
* 47496 3402
= 47497 47372
= 46494 1156
imp 47499 89
all 47500
imp 47501 89
= 3402 0
imp 47502 47503
= 1157 2266
imp 47505 89
all 47506
imp 47507 89
+ 603 117
= 47509 691
imp 18869 89
imp 5427 47511
imp 47512 89
imp 47513 89
imp 629 47514
imp 47515 89
imp 47516 89
all 47517
imp 47518 89
imp 47519 89
all 47520
imp 47521 89
+ 406 399
* 59 47523
= 47524 17
imp 47525 89
imp 752 47526
imp 47527 89
imp 47528 89
imp 47522 47529
imp 47530 89
imp 47531 89
imp 46515 47532
imp 47533 89
imp 47534 89
imp 47510 47535
imp 47536 89
imp 47537 89
all 47538
imp 47539 89
imp 47540 89
all 47541
imp 47542 89
imp 47543 89
all 47544
imp 47545 89
imp 47546 89
all 47547
imp 47548 89
imp 47508 47549
imp 47550 89
imp 47504 47551
imp 47552 89
imp 47498 47553
imp 47495 47554
imp 47452 47555
imp 47483 47556
imp 47456 47557
+ 1156 2190
= 47559 2266
* 691 424
s 47561
+ 47562 1
= 47563 18518
imp 47564 89
all 47565
imp 47566 89
+ 18523 47561
= 17 47568
imp 47569 89
all 47570
imp 47571 89
imp 47572 89
imp 47567 47573
imp 47574 89
imp 47575 89
imp 29859 47576
imp 47577 89
imp 47578 89
imp 629 47579
imp 47580 89
imp 47581 89
all 47582
imp 47583 89
imp 47584 89
all 47585
imp 47586 89
= 416 3310
imp 47588 89
all 47589
imp 47590 89
+ 3315 117
= 17 47592
imp 47593 89
all 47594
imp 47595 89
imp 47596 89
imp 47591 47597
imp 47598 89
imp 47599 89
imp 3307 47600
imp 47601 89
imp 47602 89
imp 629 47603
imp 47604 89
imp 47605 89
all 47606
imp 47607 89
imp 47608 89
all 47609
imp 47610 89
= 45811 47399
= 35022 0
imp 16065 47613
+ 845 406
* 59 47615
= 47616 17
imp 47617 89
imp 752 47618
imp 47619 89
imp 47620 89
imp 16102 47621
imp 47622 89
imp 47623 89
imp 16087 47624
imp 47625 89
imp 47626 89
imp 16072 47627
imp 47628 89
imp 47629 89
all 47630
imp 47631 89
imp 47632 89
all 47633
imp 47634 89
imp 47635 89
all 47636
imp 47637 89
imp 47638 89
all 47639
imp 47640 89
imp 16070 47641
imp 47642 89
imp 47614 47643
imp 47644 89
imp 47612 47645
imp 47611 47646
imp 29895 47647
imp 47587 47648
imp 47560 47649
all 47650
+ 2266 1156
= 47652 846
imp 17709 89
imp 3373 47654
imp 47655 89
imp 47656 89
imp 629 47657
imp 47658 89
imp 47659 89
all 47660
imp 47661 89
imp 47662 89
all 47663
imp 47664 89
= 38218 0
imp 16402 47666
+ 602 845
* 59 47668
= 47669 17
imp 47670 89
imp 752 47671
imp 47672 89
imp 47673 89
imp 16448 47674
imp 47675 89
imp 47676 89
imp 16436 47677
imp 47678 89
imp 47679 89
imp 16409 47680
imp 47681 89
imp 47682 89
all 47683
imp 47684 89
imp 47685 89
all 47686
imp 47687 89
imp 47688 89
all 47689
imp 47690 89
imp 47691 89
all 47692
imp 47693 89
imp 16407 47694
imp 47695 89
imp 47667 47696
imp 47697 89
imp 47307 47698
imp 47665 47699
imp 29993 47700
imp 29969 47701
imp 47653 47702
all 47703
all 47704
= 15718 603
imp 47706 89
all 47707
imp 47708 89
= 18417 0
imp 47709 47710
= 604 691
imp 47712 89
all 47713
imp 47714 89
= 16912 2648
+ 690 602
* 59 47717
= 47718 17
imp 47719 89
imp 752 47720
imp 47721 89
imp 47722 89
imp 16925 47723
imp 47724 89
imp 47725 89
imp 15742 47726
imp 47727 89
imp 47728 89
imp 47716 47729
imp 47730 89
imp 47731 89
all 47732
imp 47733 89
imp 47734 89
all 47735
imp 47736 89
imp 47737 89
all 47738
imp 47739 89
imp 47740 89
all 47741
imp 47742 89
imp 47715 47743
imp 47744 89
imp 47711 47745
imp 47746 89
imp 47338 47747
imp 752 47748
imp 5486 47749
imp 5455 47750
imp 5424 47751
all 47752
all 47753
all 47754
= 5663 691
imp 47756 89
all 47757
imp 47758 89
imp 47759 2196
= 4221 977
imp 47761 89
all 47762
imp 47763 89
= 17142 1435
imp 17167 2232
imp 47766 89
imp 47767 89
imp 5704 47768
imp 47769 89
imp 47770 89
imp 47765 47771
imp 47772 89
imp 47773 89
all 47774
imp 47775 89
imp 47776 89
all 47777
imp 47778 89
imp 47779 89
all 47780
imp 47781 89
imp 47782 89
all 47783
imp 47784 89
imp 47764 47785
imp 47786 89
imp 47760 47787
imp 47788 89
imp 2329 47789
imp 752 47790
imp 47522 47791
imp 46515 47792
imp 47510 47793
all 47794
all 47795
all 47796
all 47797
= 2257 977
imp 16228 2196
imp 16248 2235
imp 47801 89
imp 47802 89
imp 16234 47803
imp 47804 89
imp 47805 89
all 47806
imp 47807 89
imp 47808 89
all 47809
imp 47810 89
imp 47811 89
all 47812
imp 47813 89
imp 47814 89
all 47815
imp 47816 89
imp 16233 47817
imp 47818 89
imp 47800 47819
imp 47820 89
imp 2329 47821
imp 752 47822
imp 2327 47823
imp 16087 47824
imp 47799 47825
all 47826
all 47827
all 47828
all 47829
all 47830
spec 2505 2190 6095
spec 47831 523 47832
spec 47798 3146 47833
spec 47755 246 47834
spec 47705 47370 47835
spec 47651 726 47836
spec 47558 47367 47837
= 47455 1
+ 523 245
s 47840
+ 2190 417
s 47842
= 47843 198
refl 47841
law 47845
subst 47844 47840 424 6095 47846
+ 51 34289
+ 51 47848
= 1 47843
= 47843 1
+ 47848 51
+ 417 424
+ 51 47853
+ 47854 51
= 47855 1
+ 34289 51
+ 51 47857
+ 47853 51
+ 51 47859
= 47860 378
= 47859 1
+ 51 417
+ 245 47863
+ 417 378
+ 51 611
= 47865 47866
+ 424 8
+ 5 1163
= 47868 47869
all 47870
spec 34 245 6095
spec 47871 51 47872
spec 47867 417 47873
+ 417 51
+ 245 47875
+ 424 51
+ 417 47877
= 47878 611
spec 37325 51 37326
refl 47876
law 47881
subst 47879 47875 47863 47880 47882
+ 47853 1
+ 417 1163
= 47884 47885
+ 14600 1
= 47887 47868
all 47888
spec 23 245 6095
spec 47889 417 47890
spec 47886 51 47891
subst 47862 47876 47864 47883 47892
subst 47862 47864 47848 47874 47893
refl 47858
law 47895
subst 47861 47857 47848 47894 47896
+ 47854 1
+ 51 47884
= 47898 47899
spec 13136 34289 13137
spec 47900 51 47901
subst 47856 47858 47849 47897 47902
s 47848
= 1 47855
+ 47848 0
s 47906
+ 47854 0
s 47908
= 47909 198
add0 47848
law 47911
refl 47907
law 47913
subst 47910 47906 47848 47912 47914
addS 47848 0
law 47916
subst 47856 47907 47904 47915 47917
refl 47852
law 47919
subst 47905 47852 47904 47918 47920
= 47842 1
+ 47863 245
+ 51 424
+ 47924 417
= 47925 1
+ 51 35022
+ 51 38218
= 47928 378
spec 37325 245 37326
refl 47927
law 47931
subst 47929 35022 34289 47930 47932
+ 47924 1
+ 51 1163
= 47934 47935
spec 13136 417 13137
spec 47936 245 47937
subst 47926 47927 47848 47933 47938
= 47842 37197
= 2190 1
= 1 47877
= 47877 1
s 14602
s 10236
= 47945 198
refl 47944
law 47947
subst 47946 14602 417 14604 47948
addS 417 0
law 47950
subst 47943 47944 523 47949 47951
refl 47875
law 47953
subst 47942 47875 523 47952 47954
subst 47941 47875 47863 47880 47955
refl 47840
law 47957
subst 47940 523 47863 47956 47958
subst 47922 47923 47848 47939 47959
subst 47844 47840 47848 47960 47846
subst 47851 47904 47852 47921 47961
subst 47851 47852 47849 47903 47962
subst 47850 47841 47849 47963 47846
+ 51 245
+ 47863 47965
+ 47924 47863
= 47967 1
+ 417 47965
+ 51 47969
+ 424 47863
+ 51 47971
= 47972 378
= 47971 1
+ 424 378
= 47975 47935
spec 37380 51 37381
spec 47976 245 47977
subst 47974 47927 47848 47933 47978
refl 47970
law 47980
subst 47973 47969 47848 47979 47981
spec 47936 47965 47937
subst 47968 47970 47849 47982 47983
+ 47863 246
+ 47924 523
= 47986 47934
= 523 1
+ 245 51
spec 37198 51 37199
= 1 47875
= 47875 1
+ 245 0
s 47993
= 47944 198
add0 245
law 47996
refl 47994
law 47998
subst 47995 47993 245 47997 47999
addS 245 0
law 48001
subst 47992 47994 246 48000 48002
refl 47989
law 48004
subst 47991 47989 246 48003 48005
subst 47988 47989 47965 47990 48006
refl 47985
law 48008
subst 47987 246 47965 48007 48009
+ 1 523
= 47455 48011
refl 47453
law 48013
subst 48012 523 47863 47956 48014
subst 47839 47985 47966 48010 48015
subst 47839 47966 47849 47984 48016
subst 47839 47849 47841 47964 48017
subst 47839 47841 2190 47847 48018
mp 47454 47838 48019
imp 2612 35768
imp 48021 89
imp 48022 89
imp 629 48023
imp 48024 89
imp 48025 89
all 48026
imp 48027 89
imp 48028 89
all 48029
imp 48030 89
+ 1316 1
= 48032 3376
imp 48033 89
all 48034
imp 48035 89
+ 3381 1315
= 17 48037
imp 48038 89
all 48039
imp 48040 89
imp 48041 89
imp 48036 48042
imp 48043 89
imp 48044 89
imp 3373 48045
imp 48046 89
imp 48047 89
imp 629 48048
imp 48049 89
imp 48050 89
all 48051
imp 48052 89
imp 48053 89
all 48054
imp 48055 89
imp 48031 48056
spec 2080 424 6095
spec 48057 17 48058
mp 2409 48059 6095
mp 47452 48020 48060
imp 23664 89
imp 2398 48062
imp 48063 89
imp 48064 89
imp 629 48065
imp 48066 89
imp 48067 89
all 48068
imp 48069 89
imp 48070 89
all 48071
imp 48072 89
+ 848 1
= 48074 3310
imp 48075 89
all 48076
imp 48077 89
+ 3315 847
= 17 48079
imp 48080 89
all 48081
imp 48082 89
imp 48083 89
imp 48078 48084
imp 48085 89
imp 48086 89
imp 3307 48087
imp 48088 89
imp 48089 89
imp 629 48090
imp 48091 89
imp 48092 89
all 48093
imp 48094 89
imp 48095 89
all 48096
imp 48097 89
imp 48073 48098
spec 2080 417 6095
spec 48099 5 48100
mp 2433 48101 6095
mp 47425 48061 48102
= 416 2268
imp 48104 89
all 48105
imp 48106 89
+ 2273 117
= 17 48108
imp 48109 89
all 48110
imp 48111 89
imp 48112 89
imp 48107 48113
imp 48114 89
imp 48115 89
imp 2265 48116
imp 48117 89
imp 48118 89
imp 629 48119
imp 48120 89
imp 48121 89
all 48122
imp 48123 89
imp 48124 89
all 48125
imp 48126 89
+ 3957 1
= 48128 3488
imp 48129 89
all 48130
imp 48131 89
+ 3493 3956
= 17 48133
imp 48134 89
all 48135
imp 48136 89
imp 48137 89
imp 48132 48138
imp 48139 89
imp 48140 89
imp 3485 48141
imp 48142 89
imp 48143 89
imp 629 48144
imp 48145 89
imp 48146 89
all 48147
imp 48148 89
imp 48149 89
all 48150
imp 48151 89
imp 48127 48152
spec 2080 245 6095
spec 48153 1 48154
mp 47275 48155 6095
mp 47398 48103 48156
* 47370 726
* 48158 3402
= 48159 1
* 5 47367
* 48161 132
* 523 48162
* 726 1
* 48164 117
* 246 48165
+ 48163 48166
* 17 726
* 48168 245
* 2190 48169
* 47370 5
* 48171 132
* 523 48172
+ 48170 48173
= 48174 1
* 523 17
* 246 17
+ 48176 48177
* 523 117
+ 4168 48179
* 198 117
= 48180 48181
= 1 47842
subst 48183 47840 424 6095 47958
subst 18179 424 47840 48184 18181
= 48180 1
+ 29339 20345
+ 17 48187
+ 17 48188
* 47841 17
* 47843 117
= 1 48191
= 48191 1
* 47849 17
+ 51 47854
* 48195 117
= 48196 1
* 47848 17
+ 5878 48198
* 47854 117
+ 363 48200
= 48201 1
+ 17 48198
+ 117 48200
= 48204 118
= 48200 1
* 34289 17
+ 5878 48207
* 47853 117
+ 363 48209
= 48210 1
+ 17 48207
+ 117 48209
= 48213 118
= 48209 1
+ 21555 21577
+ 21575 4848
= 48217 1
+ 29339 21577
+ 29730 4848
+ 29730 1
= 48220 48221
= 29171 20969
spec 66 417 6095
spec 48223 17 48224
refl 48219
law 48226
subst 48222 21577 20345 48225 48227
+ 1 4848
= 48217 48229
refl 48216
law 48231
subst 48230 21555 29339 29444 48232
subst 48218 48219 48187 48228 48233
* 47853 1
+ 5285 29171
= 48235 48236
* 14600 1
+ 29171 59
= 48238 48239
all 48240
spec 80 245 6095
spec 48241 417 48242
spec 48237 17 48243
subst 48215 48216 48187 48234 48244
refl 48212
law 48246
subst 48214 48207 48187 48245 48247
+ 1 48209
= 48210 48249
refl 48208
law 48251
subst 48250 5878 17 13089 48252
subst 48211 48212 48188 48248 48253
* 47854 1
+ 55 48235
= 48255 48256
spec 13106 34289 13107
spec 48257 17 48258
subst 48206 48208 48188 48254 48259
refl 48203
law 48261
subst 48205 48198 48188 48260 48262
+ 1 48200
= 48201 48264
refl 48199
law 48266
subst 48265 5878 17 13089 48267
subst 48202 48203 48189 48263 48268
* 48195 1
+ 55 48255
= 48270 48271
spec 13106 47848 13107
spec 48272 17 48273
subst 48197 48199 48189 48269 48274
= 48191 13126
refl 48190
law 48277
subst 48276 47841 47849 47963 48278
subst 48193 48194 48189 48275 48279
subst 48192 48190 48189 48280 48278
+ 17 20345
+ 17 29339
+ 48282 48283
+ 117 20359
+ 117 29730
+ 48285 48286
= 48287 1
+ 20345 48283
+ 17 48289
+ 20359 48286
+ 117 48291
= 48292 118
= 48291 1
+ 20345 29339
+ 17 48295
+ 20359 29730
+ 117 48297
= 48298 118
+ 20359 1
= 48300 20365
spec 15 20345 6095
spec 48301 29339 48302
refl 48296
law 48304
subst 48299 48295 48187 48303 48305
+ 20359 118
+ 117 48300
= 48307 48308
+ 21383 8
+ 5 37308
= 48310 48311
all 48312
spec 34 20345 6095
spec 48313 17 48314
spec 48309 29339 48315
subst 48294 48296 48188 48306 48316
refl 48290
law 48318
subst 48293 48289 48188 48317 48319
+ 48285 1
= 48321 48308
spec 18248 20345 18249
spec 48322 48283 48323
subst 48288 48290 48189 48320 48324
+ 48282 48177
+ 48285 48179
= 48327 48321
= 48179 1
* 47965 17
* 47863 117
= 48331 1
+ 5878 21555
+ 363 21575
= 48334 1
+ 17 21555
+ 117 21575
= 48337 118
refl 48336
law 48339
subst 48338 21555 29339 29444 48340
+ 1 21575
= 48334 48342
refl 48333
law 48344
subst 48343 5878 17 13089 48345
subst 48335 48336 48283 48341 48346
* 47863 1
+ 55 5285
= 48348 48349
spec 13106 245 13107
spec 48350 17 48351
subst 48332 48333 48283 48347 48352
= 48179 13126
refl 48177
law 48355
subst 48354 246 47965 48007 48356
subst 48329 48330 48283 48353 48357
refl 48326
law 48359
subst 48328 48177 48283 48358 48360
+ 1 48179
= 48180 48362
= 4168 1
* 47863 17
* 47924 117
= 48366 1
+ 5878 21577
+ 363 4848
= 48369 1
+ 17 21577
+ 117 4848
= 48372 118
refl 48371
law 48374
subst 48373 21577 20345 48225 48375
= 48369 48229
refl 48368
law 48378
subst 48377 5878 17 13089 48379
subst 48370 48371 48282 48376 48380
* 47924 1
+ 55 29171
= 48382 48383
spec 13106 417 13107
spec 48384 17 48385
subst 48367 48368 48282 48381 48386
= 4168 13126
refl 48176
law 48389
subst 48388 523 47863 47956 48390
subst 48364 48365 48282 48387 48391
refl 48178
law 48393
subst 48363 48176 48282 48392 48394
subst 48186 48326 48284 48361 48395
subst 48186 48284 48189 48325 48396
subst 48186 48189 48190 48281 48397
subst 48182 47840 424 48185 48398
+ 5625 48173
= 48400 48180
= 1 48169
+ 417 246
= 48403 424
imp 22628 20971
imp 22658 20978
imp 48406 89
imp 48407 89
imp 3014 48408
imp 48409 89
imp 48410 89
imp 22634 48411
imp 48412 89
imp 48413 89
all 48414
imp 48415 89
imp 48416 89
all 48417
imp 48418 89
imp 48419 89
all 48420
imp 48421 89
imp 48422 89
all 48423
imp 48424 89
imp 22633 48425
imp 48426 89
imp 48405 48427
imp 48428 89
+ 424 523
= 48430 399
= 524 1331
imp 48432 89
all 48433
imp 48434 89
+ 1336 417
= 17 48436
imp 48437 89
all 48438
imp 48439 89
imp 48440 89
imp 48435 48441
imp 48442 89
imp 48443 89
imp 2612 48444
imp 48445 89
imp 48446 89
imp 629 48447
imp 48448 89
imp 48449 89
all 48450
imp 48451 89
imp 48452 89
all 48453
imp 48454 89
= 29506 117
imp 47495 48456
imp 2409 48457
imp 48455 48458
imp 48431 48459
imp 48429 48460
imp 22785 24056
imp 22816 24063
imp 48463 89
imp 48464 89
imp 1462 48465
imp 48466 89
imp 48467 89
imp 22792 48468
imp 48469 89
imp 48470 89
all 48471
imp 48472 89
imp 48473 89
all 48474
imp 48475 89
imp 48476 89
all 48477
imp 48478 89
imp 48479 89
all 48480
imp 48481 89
imp 22791 48482
imp 48483 89
imp 48462 48484
imp 48485 89
+ 399 2190
= 48487 406
imp 689 40717
imp 48489 89
imp 48490 89
imp 629 48491
imp 48492 89
imp 48493 89
all 48494
imp 48495 89
imp 48496 89
all 48497
imp 48498 89
= 753 132
imp 47611 48500
imp 5158 48501
imp 48499 48502
imp 48488 48503
imp 48486 48504
all 48505
imp 23151 43786
* 59 602
= 48508 17
imp 48509 89
imp 752 48510
imp 48511 89
imp 48512 89
imp 23183 48513
imp 48514 89
imp 48515 89
imp 686 48516
imp 48517 89
imp 48518 89
imp 23159 48519
imp 48520 89
imp 48521 89
all 48522
imp 48523 89
imp 48524 89
all 48525
imp 48526 89
imp 48527 89
all 48528
imp 48529 89
imp 48530 89
all 48531
imp 48532 89
imp 23157 48533
imp 48534 89
imp 48507 48535
imp 48536 89
+ 406 1156
= 48538 845
imp 47665 21070
imp 718 48540
imp 2226 48541
imp 48539 48542
imp 48537 48543
all 48544
all 48545
imp 23329 21003
imp 23359 21010
imp 48548 89
imp 48549 89
imp 4265 48550
imp 48551 89
imp 48552 89
imp 23335 48553
imp 48554 89
imp 48555 89
all 48556
imp 48557 89
imp 48558 89
all 48559
imp 48560 89
imp 48561 89
all 48562
imp 48563 89
imp 48564 89
all 48565
imp 48566 89
imp 23334 48567
imp 48568 89
imp 48547 48569
imp 48570 89
imp 752 2228
imp 1238 48572
imp 1204 48573
imp 1169 48574
imp 48571 48575
all 48576
all 48577
all 48578
imp 38888 2196
imp 38918 2232
imp 48581 89
imp 48582 89
imp 1024 48583
imp 48584 89
imp 48585 89
imp 38894 48586
imp 48587 89
imp 48588 89
all 48589
imp 48590 89
imp 48591 89
all 48592
imp 48593 89
imp 48594 89
all 48595
imp 48596 89
imp 48597 89
all 48598
imp 48599 89
imp 38893 48600
imp 48601 89
imp 48580 48602
imp 48603 89
imp 22658 2330
imp 3014 48605
imp 22634 48606
imp 48604 48607
all 48608
all 48609
all 48610
all 48611
imp 6983 2196
imp 7022 2235
imp 48614 89
imp 48615 89
imp 6989 48616
imp 48617 89
imp 48618 89
all 48619
imp 48620 89
imp 48621 89
all 48622
imp 48623 89
imp 48624 89
all 48625
imp 48626 89
imp 48627 89
all 48628
imp 48629 89
imp 6988 48630
imp 48631 89
imp 48613 48632
imp 48633 89
= 2257 479
imp 1462 2331
imp 48635 48636
imp 48634 48637
all 48638
all 48639
all 48640
all 48641
all 48642
spec 2340 424 6095
spec 48643 417 48644
spec 48612 132 48645
spec 48579 246 48646
spec 48546 17 48647
spec 48506 5 48648
spec 48461 47367 48649
mp 37780 48650 6095
= 48430 1
subst 48183 47840 47848 47960 47958
= 48430 1163
refl 48403
law 48655
subst 48654 246 47965 48007 48656
subst 48652 47969 47848 47979 48657
subst 48652 47848 47840 48653 48658
subst 48652 47840 424 6095 48659
mp 48404 48651 48660
mp 2409 48661 6095
mp 2433 48662 6095
mp 47398 48663 48156
refl 48162
law 48665
subst 48402 48162 17 48664 48666
+ 4168 6397
= 48668 48180
= 1 48172
= 47840 424
imp 5578 21067
imp 5486 21074
imp 48673 89
imp 48674 89
imp 1204 48675
imp 48676 89
imp 48677 89
imp 5584 48678
imp 48679 89
imp 48680 89
all 48681
imp 48682 89
imp 48683 89
all 48684
imp 48685 89
imp 48686 89
all 48687
imp 48688 89
imp 48689 89
all 48690
imp 48691 89
imp 5583 48692
imp 48693 89
imp 48672 48694
imp 48695 89
= 2970 1156
imp 48697 89
all 48698
imp 48699 89
imp 48700 2196
= 1157 406
imp 48702 89
all 48703
imp 48704 89
= 47509 690
imp 47522 2232
imp 48707 89
imp 48708 89
imp 3014 48709
imp 48710 89
imp 48711 89
imp 48706 48712
imp 48713 89
imp 48714 89
all 48715
imp 48716 89
imp 48717 89
all 48718
imp 48719 89
imp 48720 89
all 48721
imp 48722 89
imp 48723 89
all 48724
imp 48725 89
imp 48705 48726
imp 48727 89
imp 48701 48728
imp 48729 89
= 47842 399
* 47496 132
= 48732 117
imp 48127 48733
imp 47452 48734
imp 48455 48735
imp 48731 48736
imp 48730 48737
= 1417 2266
imp 48739 89
all 48740
imp 48741 89
imp 48742 20971
= 2970 845
imp 48744 89
all 48745
imp 48746 89
= 16071 479
imp 16102 20978
imp 48749 89
imp 48750 89
imp 1462 48751
imp 48752 89
imp 48753 89
imp 48748 48754
imp 48755 89
imp 48756 89
all 48757
imp 48758 89
imp 48759 89
all 48760
imp 48761 89
imp 48762 89
all 48763
imp 48764 89
imp 48765 89
all 48766
imp 48767 89
imp 48747 48768
imp 48769 89
imp 48743 48770
imp 48771 89
+ 1156 424
= 48773 406
= 2434 132
imp 48073 48775
imp 29895 48776
imp 48499 48777
imp 48774 48778
imp 48772 48779
all 48780
imp 20197 24056
imp 16448 24063
imp 48783 89
imp 48784 89
imp 686 48785
imp 48786 89
imp 48787 89
imp 20203 48788
imp 48789 89
imp 48790 89
all 48791
imp 48792 89
imp 48793 89
all 48794
imp 48795 89
imp 48796 89
all 48797
imp 48798 89
imp 48799 89
all 48800
imp 48801 89
imp 20202 48802
imp 48803 89
imp 48782 48804
imp 48805 89
+ 2266 399
= 48807 845
imp 48031 754
imp 29993 48809
imp 2226 48810
imp 48808 48811
imp 48806 48812
all 48813
all 48814
imp 16906 43786
imp 16925 48513
imp 48817 89
imp 48818 89
imp 4265 48819
imp 48820 89
imp 48821 89
imp 16913 48822
imp 48823 89
imp 48824 89
all 48825
imp 48826 89
imp 48827 89
all 48828
imp 48829 89
imp 48830 89
all 48831
imp 48832 89
imp 48833 89
all 48834
imp 48835 89
imp 16911 48836
imp 48837 89
imp 48816 48838
imp 48839 89
imp 752 21070
imp 5486 48841
imp 1204 48842
imp 5584 48843
imp 48840 48844
all 48845
all 48846
all 48847
imp 17136 2196
imp 1024 47768
imp 48850 89
imp 48851 89
imp 17143 48852
imp 48853 89
imp 48854 89
all 48855
imp 48856 89
imp 48857 89
all 48858
imp 48859 89
imp 48860 89
all 48861
imp 48862 89
imp 48863 89
all 48864
imp 48865 89
imp 17141 48866
imp 48867 89
imp 48849 48868
imp 48869 89
imp 47522 2330
imp 3014 48871
imp 48706 48872
imp 48870 48873
all 48874
all 48875
all 48876
all 48877
spec 48643 523 48644
spec 48878 117 48879
spec 48848 245 48880
spec 48815 17 48881
spec 48781 726 48882
spec 48738 1 48883
mp 48696 48884 6095
mp 48671 48885 6095
mp 2409 48886 6095
mp 47425 48887 48102
mp 47275 48888 6095
refl 48165
law 48890
subst 48670 48165 17 48889 48891
subst 48669 17 48165 48892 48394
subst 48401 17 48162 48667 48893
subst 48175 48178 47370 48399 48894
* 1 26850
* 5 29378
* 1 48897
* 117 20356
* 5 48899
* 1 48900
* 1 29731
* 5 132
* 1 48903
* 5 29390
* 1 48905
* 132 20356
* 5 48907
* 1 48908
* 5 29388
* 1 48910
+ 48909 48911
+ 48906 48912
+ 48904 48913
+ 48902 48914
+ 48901 48915
+ 48898 48916
+ 48896 48917
= 1 48174
+ 48901 48902
+ 48898 48920
+ 48896 48921
+ 48914 48922
* 17 20356
* 5 48924
* 245 20358
* 17 48926
* 5 48927
* 17 27029
* 5 48929
+ 48928 48930
+ 48925 48931
+ 29555 48932
* 5 5366
* 17 29388
* 5 48935
* 132 20358
* 17 48937
* 5 48938
* 132 424
* 17 48940
* 5 48941
+ 48939 48942
+ 48936 48943
+ 48934 48944
+ 48933 48945
= 48946 1
+ 48902 48913
+ 48901 48948
+ 48898 48949
+ 48896 48950
+ 48904 48951
+ 48942 48932
+ 48939 48953
+ 48936 48954
+ 48934 48955
+ 29555 48956
= 48957 1
+ 48904 48950
+ 48896 48959
+ 29555 48955
+ 48934 48961
+ 48934 1
= 48962 48963
= 48961 1
+ 48904 48949
+ 48898 48966
+ 29555 48954
+ 48936 48968
+ 48936 1
= 48969 48970
= 48968 1
+ 48904 48948
+ 48901 48973
+ 29555 48953
+ 48939 48975
+ 48939 1
= 48976 48977
+ 48942 1
+ 29555 48979
+ 29555 1
+ 48942 48981
= 48980 48982
+ 29779 8
+ 5 29781
= 48984 48985
all 48986
spec 34 48904 6095
spec 48987 48902 48988
spec 48983 48913 48989
refl 48974
law 48991
subst 48978 48973 48915 48990 48992
+ 29555 48977
+ 48939 48981
= 48994 48995
spec 48987 48901 48988
spec 48996 48948 48997
subst 48972 48974 48916 48993 48998
refl 48967
law 49000
subst 48971 48966 48916 48999 49001
+ 29555 48970
+ 48936 48981
= 49003 49004
spec 48987 48898 48988
spec 49005 48949 49006
subst 48965 48967 48917 49002 49007
refl 48960
law 49009
subst 48964 48959 48917 49008 49010
+ 29555 48963
+ 48934 48981
= 49012 49013
spec 48987 48896 48988
spec 49014 48950 49015
subst 48958 48960 48918 49011 49016
+ 48913 48922
+ 48904 49018
+ 48932 48945
+ 29555 49020
= 49021 48981
= 49020 1
+ 48902 48912
+ 48901 49024
+ 48898 49025
+ 48896 49026
+ 48906 49027
+ 48942 48931
+ 48939 49029
+ 48936 49030
+ 48934 49031
+ 48925 49032
= 49033 1
+ 48906 49026
+ 48896 49035
+ 48925 49031
+ 48934 49037
= 49038 48963
= 49037 1
+ 48906 49025
+ 48898 49041
+ 48925 49030
+ 48936 49043
= 49044 48970
= 49043 1
+ 48906 49024
+ 48901 49047
+ 48925 49029
+ 48939 49049
= 49050 48977
+ 48925 48979
+ 48925 1
+ 48942 49053
= 49052 49054
* 117 20358
* 17 49056
+ 49057 8
+ 49057 1
+ 5 49059
= 49058 49060
all 49061
spec 34 48906 6095
spec 49062 48902 49063
spec 49055 48912 49064
refl 49048
law 49066
subst 49051 49047 48948 49065 49067
+ 48925 48977
+ 48939 49053
= 49069 49070
spec 49062 48901 49063
spec 49071 49024 49072
subst 49046 49048 48949 49068 49073
refl 49042
law 49075
subst 49045 49041 48949 49074 49076
+ 48925 48970
+ 48936 49053
= 49078 49079
spec 49062 48898 49063
spec 49080 49025 49081
subst 49040 49042 48950 49077 49082
refl 49036
law 49084
subst 49039 49035 48950 49083 49085
+ 48925 48963
+ 48934 49053
= 49087 49088
spec 49062 48896 49063
spec 49089 49026 49090
subst 49034 49036 48951 49086 49091
+ 48912 48922
+ 48906 49093
+ 48931 48945
+ 48925 49095
= 49096 49053
= 49095 1
+ 48902 48911
+ 48901 49099
+ 48898 49100
+ 48896 49101
+ 48909 49102
+ 48942 48930
+ 48939 49104
+ 48936 49105
+ 48934 49106
+ 48928 49107
= 49108 1
+ 48909 49101
+ 48896 49110
+ 48928 49106
+ 48934 49112
= 49113 48963
= 49112 1
+ 48909 49100
+ 48898 49116
+ 48928 49105
+ 48936 49118
= 49119 48970
= 49118 1
+ 48909 49099
+ 48901 49122
+ 48928 49104
+ 48939 49124
= 49125 48977
+ 48928 48979
+ 48928 1
+ 48942 49128
= 49127 49129
* 424 399
* 417 49131
* 117 49132
* 17 49133
+ 49134 8
+ 49134 1
+ 5 49136
= 49135 49137
all 49138
spec 34 48909 6095
spec 49139 48902 49140
spec 49130 48911 49141
refl 49123
law 49143
subst 49126 49122 49024 49142 49144
+ 48928 48977
+ 48939 49128
= 49146 49147
spec 49139 48901 49140
spec 49148 49099 49149
subst 49121 49123 49025 49145 49150
refl 49117
law 49152
subst 49120 49116 49025 49151 49153
+ 48928 48970
+ 48936 49128
= 49155 49156
spec 49139 48898 49140
spec 49157 49100 49158
subst 49115 49117 49026 49154 49159
refl 49111
law 49161
subst 49114 49110 49026 49160 49162
+ 48928 48963
+ 48934 49128
= 49164 49165
spec 49139 48896 49140
spec 49166 49101 49167
subst 49109 49111 49027 49163 49168
+ 48911 48922
+ 48909 49170
+ 48930 48945
+ 48928 49172
= 49173 49128
= 49172 1
+ 48911 48921
+ 48896 49176
+ 48930 48944
+ 48934 49178
= 49179 48963
= 49178 1
+ 48911 48920
+ 48898 49182
+ 48930 48943
+ 48936 49184
= 49185 48970
= 49184 1
+ 48911 48902
+ 48901 49188
+ 48930 48942
+ 48939 49190
= 49191 48977
+ 48930 1
+ 1 48930
= 49193 49194
spec 15 48911 6095
spec 49195 48902 49196
refl 49189
law 49198
subst 49192 49188 49099 49197 49199
+ 48930 48977
+ 48939 49193
= 49201 49202
* 117 27031
* 17 49204
+ 49205 8
+ 49205 1
+ 5 49207
= 49206 49208
all 49209
spec 34 48911 6095
spec 49210 48901 49211
spec 49203 48902 49212
subst 49187 49189 49100 49200 49213
refl 49183
law 49215
subst 49186 49182 49100 49214 49216
+ 48930 48970
+ 48936 49193
= 49218 49219
spec 49210 48898 49211
spec 49220 48920 49221
subst 49181 49183 49101 49217 49222
refl 49177
law 49224
subst 49180 49176 49101 49223 49225
+ 48930 48963
+ 48934 49193
= 49227 49228
spec 49210 48896 49211
spec 49229 48921 49230
subst 49175 49177 49102 49226 49231
refl 49171
law 49233
subst 49174 49170 49102 49232 49234
+ 48931 1
+ 48928 49193
= 49236 49237
+ 49134 5
+ 49239 1
= 49240 49135
all 49241
spec 23 48909 6095
spec 49242 48911 49243
spec 49238 48922 49244
subst 49098 49171 49103 49235 49245
subst 49098 49103 49027 49169 49246
refl 49094
law 49248
subst 49097 49093 49027 49247 49249
+ 48932 1
+ 48925 49236
= 49251 49252
+ 49057 5
+ 49254 1
= 49255 49058
all 49256
spec 23 48906 6095
spec 49257 48912 49258
spec 49253 48922 49259
subst 49023 49094 49028 49250 49260
subst 49023 49028 48951 49092 49261
refl 49019
law 49263
subst 49022 49018 48951 49262 49264
+ 48933 1
+ 29555 49251
= 49266 49267
+ 29779 5
+ 49269 1
= 49270 48984
all 49271
spec 23 48904 6095
spec 49272 48913 49273
spec 49268 48922 49274
subst 48947 49019 48952 49265 49275
subst 48947 48952 48918 49017 49276
+ 48914 48166
+ 48933 48173
= 49279 49266
= 48173 1
+ 48896 48902
* 47965 49282
+ 48934 48942
* 47863 49284
= 49285 1
+ 48898 48901
+ 49282 49287
+ 48936 48939
+ 49284 49289
= 49290 1
+ 48902 49287
+ 48896 49292
+ 48942 49289
+ 48934 49294
= 49295 48963
= 49294 1
+ 48902 48901
+ 48898 49298
+ 48942 48939
+ 48936 49300
= 49301 48970
+ 1 48942
= 48979 49303
spec 15 48902 6095
spec 49304 48901 49305
refl 49299
law 49307
subst 49302 49298 48920 49306 49308
+ 48942 48970
+ 48936 48979
= 49310 49311
* 245 399
* 117 49313
* 17 49314
+ 49315 8
+ 49315 1
+ 5 49317
= 49316 49318
all 49319
spec 34 48902 6095
spec 49320 48898 49321
spec 49312 48901 49322
subst 49297 49299 48921 49309 49323
refl 49293
law 49325
subst 49296 49292 48921 49324 49326
+ 49284 1
+ 48934 48979
= 49328 49329
* 17 29378
+ 49331 5
+ 49332 1
+ 49331 8
= 49333 49334
all 49335
spec 23 48896 6095
spec 49336 48902 49337
spec 49330 49287 49338
subst 49291 49293 48922 49327 49339
* 51 49282
* 245 49282
+ 49341 49342
* 51 49284
* 417 49284
+ 49344 49345
= 49346 1
+ 49282 49342
+ 49284 49345
= 49349 49328
= 49345 1
* 245 48896
* 245 48902
+ 49352 49353
* 417 48934
* 417 48942
+ 49355 49356
= 49357 1
+ 48898 49353
+ 48936 49356
= 49360 48970
= 49356 1
* 245 29731
* 1 49363
* 417 48941
* 5 49365
= 49366 59
= 49365 1
* 245 29730
* 5 49369
* 417 48940
* 17 49371
= 49372 70
= 49371 1
* 29378 417
* 29388 1
* 132 5285
= 49376 49377
* 4692 1
* 245 59
= 49379 49380
all 49381
spec 86 117 6095
spec 49382 245 49383
spec 49378 417 49384
* 5382 417
* 20363 424
= 49387 20969
spec 29442 117 29443
refl 49386
law 49390
subst 49388 5382 29378 49389 49391
= 1 49387
* 20363 1
* 417 3739
= 49394 49395
spec 29471 117 29472
spec 49396 417 49397
subst 49393 49386 49369 49398 49391
subst 49374 49386 49375 49392 49399
subst 49374 49375 48899 49385 49400
refl 49370
law 49402
subst 49373 49369 48899 49401 49403
* 29558 29730
spec 29638 29730 29639
* 4692 29730
* 21577 48940
* 1 48940
= 49408 49409
refl 49407
law 49411
subst 49410 4692 29558 29611 49412
= 1 49408
spec 29650 29730 29651
subst 49414 49407 49363 49415 49412
subst 49368 49407 49405 49413 49416
subst 49368 49405 49370 49406 49417
subst 49368 49370 48900 49404 49418
refl 49364
law 49420
subst 49367 49363 48900 49419 49421
* 29448 29731
spec 29453 29731 29455
* 4694 29731
* 5283 48941
* 1 48941
= 49426 49427
refl 49425
law 49429
subst 49428 4694 29448 29460 49430
= 1 49426
spec 29467 29731 29473
subst 49432 49425 49353 49433 49430
subst 49362 49425 49423 49431 49434
subst 49362 49423 49364 49424 49435
subst 49362 49364 48901 49422 49436
refl 49359
law 49438
subst 49361 49353 48901 49437 49439
+ 1 49356
= 49357 49441
= 49355 1
* 245 26850
* 1 49444
* 417 5366
* 5 49446
= 49447 59
= 49446 1
* 5 5382
* 17 20363
= 49451 70
refl 49450
law 49453
subst 49452 5382 29378 49389 49454
* 29558 117
spec 29638 117 29639
* 4692 117
* 21577 132
= 49459 24029
refl 49458
law 49461
subst 49460 4692 29558 29611 49462
= 1 49459
spec 29650 117 29651
subst 49464 49458 49444 49465 49462
subst 49449 49458 49456 49463 49466
subst 49449 49456 49450 49457 49467
subst 49449 49450 48897 49455 49468
refl 49445
law 49470
subst 49448 49444 48897 49469 49471
* 29448 26850
spec 29453 26850 29455
* 4694 26850
* 5283 5366
* 1 5366
= 49476 49477
refl 49475
law 49479
subst 49478 4694 29448 29460 49480
= 1 49476
spec 29467 26850 29473
subst 49482 49475 49352 49483 49480
subst 49443 49475 49473 49481 49484
subst 49443 49473 49445 49474 49485
subst 49443 49445 48898 49472 49486
refl 49354
law 49488
subst 49442 49352 48898 49487 49489
subst 49358 49359 49287 49440 49490
* 417 48963
+ 49355 5285
= 49492 49493
spec 35216 48896 35217
spec 49494 48902 49495
subst 49351 49354 49287 49491 49496
refl 49348
law 49498
subst 49350 49342 49287 49497 49499
+ 1 49345
= 49346 49501
= 49344 1
* 51 48896
* 51 48902
+ 49504 49505
* 51 48934
* 51 48942
+ 49507 49508
= 49509 1
+ 48896 49505
+ 48934 49508
= 49512 48963
spec 56 48902 6095
refl 49511
law 49515
subst 49513 49505 48902 49514 49516
+ 1 49508
= 49509 49518
spec 56 48896 6095
refl 49506
law 49521
subst 49519 49504 48896 49520 49522
subst 49510 49511 49282 49517 49523
* 51 48963
+ 49507 55
= 49525 49526
spec 18280 48896 18281
spec 49527 48902 49528
subst 49503 49506 49282 49524 49529
refl 49343
law 49531
subst 49502 49341 49282 49530 49532
subst 49347 49348 49288 49500 49533
spec 48350 49282 48351
subst 49286 49343 49288 49534 49535
subst 49286 49288 48922 49340 49536
* 47965 48165
* 47863 48172
= 49539 48348
= 48172 1
* 1 29450
+ 64 49542
* 49543 117
* 5 27022
+ 20296 49545
* 49546 132
= 49547 1
* 64 117
* 49542 117
+ 49549 49550
* 20296 132
* 49545 132
+ 49552 49553
= 49554 1
+ 48896 49550
+ 48934 49553
= 49557 48963
= 49553 1
* 1 29726
* 27022 132
* 5 49561
= 49562 59
= 49561 1
* 17 3873
= 49565 70
spec 48223 117 48224
refl 29439
law 49568
subst 49566 21575 29730 49567 49569
* 17 29171
= 29751 49571
spec 29575 417 29576
spec 49572 117 49573
subst 49564 29439 29731 49570 49574
refl 49560
law 49576
subst 49563 29726 29731 49575 49577
* 49545 1
* 5 29751
= 49579 49580
spec 85 29450 29454
spec 49581 117 49582
subst 49559 49560 48902 49578 49583
refl 49556
law 49585
subst 49558 49550 48902 49584 49586
+ 1 49553
= 49554 49588
* 20296 1
* 5 70
= 49590 49591
spec 85 5 29454
spec 49592 117 49593
refl 49551
law 49595
subst 49589 49549 48896 49594 49596
subst 49555 49556 49282 49587 49597
* 49546 1
+ 49590 49579
= 49599 49600
+ 5368 5
* 49602 1
+ 29572 59
= 49603 49604
all 49605
spec 80 64 6095
spec 49606 49542 49607
spec 49601 117 49608
subst 49548 49551 49282 49598 49609
= 48172 24029
= 48171 1
+ 5 29450
* 49613 1
+ 17 27022
* 49615 5
= 49616 1
+ 59 29451
* 27022 5
+ 69 49619
= 49620 1
+ 64 29451
+ 20296 49619
+ 20296 1
= 49623 49624
= 49619 1
* 5 29441
* 17 37181
= 49628 1
* 64 417
spec 49592 417 49593
* 69 424
= 49632 20969
= 70 26045
spec 66 5 6095
spec 49634 1 49635
refl 753
law 49637
subst 49633 59 64 49636 49638
= 1 49632
spec 29575 1 29576
spec 84 417 49641
subst 49640 753 49627 49642 49638
subst 49629 753 49630 49639 49643
subst 49629 49630 49542 49631 49644
* 17 29169
= 49646 70
spec 48223 1 48224
refl 29452
law 49649
subst 49647 5285 29441 49648 49650
spec 49572 1 49573
subst 49626 29452 49627 49651 49652
subst 49626 49627 49542 49645 49653
refl 49622
law 49655
subst 49625 29451 49542 49654 49656
+ 1 49619
= 49620 49658
refl 49618
law 49660
subst 49659 59 64 49636 49661
subst 49621 49622 49543 49657 49662
* 49615 1
+ 70 29751
= 49664 49665
* 140 1
+ 1640 59
= 49667 49668
all 49669
spec 80 5 6095
spec 49670 29450 49671
spec 49666 1 49672
subst 49617 49618 49543 49663 49673
= 48171 64
= 47370 1
* 47863 5
* 47924 17
= 49678 1
+ 379 5283
+ 5878 29282
= 49681 1
+ 5 5283
+ 17 29282
= 49684 25
spec 48223 5 48224
refl 49683
law 49687
subst 49685 5283 29450 49686 49688
= 49681 35189
refl 49680
law 49691
subst 49690 379 5 18267 49692
subst 49682 49683 49613 49689 49693
spec 48384 5 48385
subst 49679 49680 49613 49694 49695
= 47370 26045
refl 726
law 49698
subst 49697 523 47863 47956 49699
subst 49676 49677 49613 49696 49700
refl 48164
law 49702
subst 49675 726 49613 49701 49703
subst 49612 49614 49543 49674 49704
subst 49611 48164 49543 49705 48891
subst 49541 49544 49282 49610 49706
refl 49538
law 49708
subst 49540 48165 49282 49707 49709
* 1 48172
= 48173 49711
refl 48166
law 49713
subst 49712 246 47965 48007 49714
subst 49281 49538 49283 49710 49715
subst 49281 49283 48922 49537 49716
refl 49278
law 49718
subst 49280 48166 48922 49717 49719
+ 1 48173
= 48174 49721
= 48170 1
+ 48904 48906
* 47863 49724
+ 29555 48925
* 47924 49726
= 49727 1
+ 49724 48912
+ 49726 1
+ 29555 49053
= 49730 49731
spec 49272 48906 49273
spec 49732 48912 49733
* 51 49724
* 417 49724
+ 49735 49736
* 51 49726
* 424 49726
+ 49738 49739
= 49740 1
+ 49724 49736
+ 49726 49739
= 49743 49730
= 49739 1
+ 48911 48909
spec 49195 48909 49196
* 417 48904
* 417 48906
+ 49748 49749
* 424 29555
* 424 48925
+ 49751 49752
= 49753 1
+ 48911 49749
+ 48930 49752
= 49756 49193
= 49752 1
* 417 48905
* 1 49759
* 424 48924
* 5 49761
= 49762 59
= 49761 1
* 417 29390
* 5 49765
* 424 20356
* 17 49767
= 49768 70
= 49767 1
* 132 3872
* 245 43617
= 49772 4694
spec 48223 245 48224
refl 49771
law 49775
subst 49773 3872 20356 49774 49776
* 29388 245
* 27029 1
* 245 29171
= 49779 49780
all 29467
spec 86 132 6095
spec 49782 417 49783
spec 49781 245 49784
* 20363 245
* 3857 417
= 49787 29441
spec 48223 132 48224
refl 49786
law 49790
subst 49788 20363 29388 49789 49791
= 1 49787
* 3857 1
* 424 4694
= 49794 49795
* 3861 1
* 399 59
= 49797 49798
all 49799
spec 86 417 6095
spec 49800 132 49801
spec 49796 245 49802
subst 49793 49786 49765 49803 49791
subst 49770 49786 49778 49792 49804
subst 49770 49778 49771 49785 49805
subst 49770 49771 48907 49777 49806
refl 49766
law 49808
subst 49769 49765 48907 49807 49809
* 29450 29390
spec 49572 29390 49573
* 5283 29390
* 29282 20356
* 1 20356
= 49814 49815
refl 49813
law 49817
subst 49816 5283 29450 49686 49818
= 1 49814
* 29282 1
* 424 70
= 49821 49822
spec 49800 5 49801
spec 49823 29390 49824
subst 49820 49813 49759 49825 49818
subst 49764 49813 49811 49819 49826
subst 49764 49811 49766 49812 49827
subst 49764 49766 48908 49810 49828
refl 49760
law 49830
subst 49763 49759 48908 49829 49831
* 29441 48905
* 37181 1
* 5 29171
= 49834 49835
spec 85 417 29454
spec 49836 48905 49837
* 5285 48905
* 29169 48924
* 1 48924
= 49840 49841
refl 49839
law 49843
subst 49842 5285 29441 49648 49844
= 1 49840
spec 49800 1 49801
spec 29470 48905 49847
subst 49846 49839 49749 49848 49844
subst 49758 49839 49833 49845 49849
subst 49758 49833 49760 49838 49850
subst 49758 49760 48909 49832 49851
refl 49755
law 49853
subst 49757 49749 48909 49852 49854
+ 1 49752
= 49753 49856
= 49751 1
* 417 48903
* 1 49859
* 424 29339
* 5 49861
= 49862 59
= 49861 1
* 5 20363
* 17 3857
= 49866 70
refl 49865
law 49868
subst 49867 20363 29388 49789 49869
* 29450 132
spec 49572 132 49573
* 5283 132
* 29282 245
= 49874 29448
refl 49873
law 49876
subst 49875 5283 29450 49686 49877
= 1 49874
spec 49823 132 49824
subst 49879 49873 49859 49880 49877
subst 49864 49873 49871 49878 49881
subst 49864 49871 49865 49872 49882
subst 49864 49865 48910 49870 49883
refl 49860
law 49885
subst 49863 49859 48910 49884 49886
* 29441 48903
spec 49836 48903 49837
* 5285 48903
* 29169 29339
= 49891 29421
refl 49890
law 49893
subst 49892 5285 29441 49648 49894
= 1 49891
spec 29470 48903 49847
subst 49896 49890 49748 49897 49894
subst 49858 49890 49888 49895 49898
subst 49858 49888 49860 49889 49899
subst 49858 49860 48911 49887 49900
refl 49750
law 49902
subst 49857 49748 48911 49901 49903
subst 49754 49755 49746 49855 49904
* 424 48981
+ 49751 29171
= 49906 49907
all 37119
spec 74 417 6095
spec 49909 48904 49910
spec 49908 48906 49911
subst 49745 49750 49746 49905 49912
subst 49745 49746 48912 49747 49913
refl 49742
law 49915
subst 49744 49736 48912 49914 49916
+ 1 49739
= 49740 49918
= 49738 1
* 51 48904
* 51 48906
+ 49921 49922
* 51 29555
* 51 48925
+ 49924 49925
= 49926 1
+ 48904 49922
+ 29555 49925
= 49929 48981
spec 56 48906 6095
refl 49928
law 49932
subst 49930 49922 48906 49931 49933
+ 1 49925
= 49926 49935
spec 56 48904 6095
refl 49923
law 49938
subst 49936 49921 48904 49937 49939
subst 49927 49928 49724 49934 49940
* 51 48981
+ 49924 55
= 49942 49943
spec 18280 48904 18281
spec 49944 48906 49945
subst 49920 49923 49724 49941 49946
refl 49737
law 49948
subst 49919 49735 49724 49947 49949
subst 49741 49742 49729 49917 49950
spec 48384 49724 48385
subst 49728 49737 49729 49951 49952
subst 49728 49729 48914 49734 49953
* 47863 48162
* 47924 48169
= 49956 48382
= 48169 1
* 1 29558
+ 64 49959
* 49960 132
* 5 20345
+ 20296 49962
* 49963 245
= 49964 1
* 64 132
* 49959 132
+ 49966 49967
* 49962 245
+ 29571 49969
= 49970 1
+ 48904 49967
+ 29555 49969
= 49973 48981
= 49969 1
* 29558 132
* 1 49976
* 20345 245
* 5 49978
= 49979 59
= 49978 1
* 5 27035
* 17 3872
= 49983 70
spec 29442 132 29443
refl 49982
law 49986
subst 49984 27035 29390 49985 49987
spec 29638 132 29639
subst 49981 49982 48905 49988 49989
refl 49977
law 49991
subst 49980 49976 48905 49990 49992
* 49962 1
* 5 29636
= 49994 49995
spec 85 29558 29454
spec 49996 132 49997
subst 49975 49977 48906 49993 49998
refl 49972
law 50000
subst 49974 49967 48906 49999 50001
+ 1 49969
= 49970 50003
spec 49592 132 49593
refl 49968
law 50006
subst 50004 49966 48904 50005 50007
subst 49971 49972 49724 50002 50008
* 49963 1
+ 49590 49994
= 50010 50011
spec 49606 49959 49607
spec 50012 132 50013
subst 49965 49968 49724 50009 50014
= 48169 29448
= 48168 1
+ 1 29448
* 5 50018
* 17 49613
= 50020 1
* 5 29448
+ 59 50022
* 17 29450
+ 69 50024
= 50025 1
+ 64 50022
+ 20296 50024
= 50028 49624
= 50024 1
* 64 245
spec 49592 245 49593
* 69 417
= 50033 29441
refl 2434
law 50035
subst 50034 59 64 49636 50036
= 1 50033
spec 84 245 49641
subst 50038 2434 50022 50039 50036
subst 50030 2434 50031 50037 50040
subst 50030 50031 49959 50032 50041
refl 50027
law 50043
subst 50029 50022 49959 50042 50044
+ 1 50024
= 50025 50046
refl 50023
law 50048
subst 50047 59 64 49636 50049
subst 50026 50027 49960 50045 50050
all 26981
spec 74 5 6095
spec 50052 1 50053
spec 72 29448 50054
subst 50021 50023 49960 50051 50055
= 48168 70
= 726 1
* 47965 1
= 49677 1
+ 55 4694
= 49680 1
+ 1 4694
= 49683 8
refl 50063
law 50065
subst 50064 4694 29448 29460 50066
= 49680 30560
refl 50061
law 50069
subst 50068 55 1 18273 50070
subst 50062 50063 50018 50067 50071
spec 48350 1 48351
subst 50060 50061 50018 50072 50073
= 726 64
refl 47367
law 50076
subst 50075 246 47965 48007 50077
subst 50058 50059 50018 50074 50078
refl 48161
law 50080
subst 50057 47367 50018 50079 50081
subst 50017 50019 49960 50056 50082
subst 50016 48161 49960 50083 48666
subst 49958 49961 49724 50015 50084
refl 49955
law 50086
subst 49957 48162 49724 50085 50087
* 1 48169
= 48170 50089
refl 48163
law 50091
subst 50090 523 47863 47956 50092
subst 49723 49955 49725 50088 50093
subst 49723 49725 48914 49954 50094
refl 48167
law 50096
subst 49722 48163 48914 50095 50097
subst 48175 49278 48923 49720 50098
subst 48175 48923 48918 49277 50099
subst 48919 48167 48918 50100 50097
* 5 20356
* 1 50102
+ 50103 49542
+ 49959 50104
+ 64 50105
* 50106 18191
* 17 20358
* 5 50108
+ 50109 49545
+ 49962 50110
+ 20296 50111
* 50112 34273
= 50113 1
+ 48896 48904
+ 50115 48950
+ 48934 29555
+ 50117 48955
= 50118 1
+ 50117 1
= 50120 49013
spec 49336 48904 49337
spec 50121 48950 50122
subst 50119 48960 48918 49011 50123
* 64 18191
* 50105 18191
+ 50125 50126
* 20296 34273
* 50111 34273
+ 50128 50129
= 50130 1
+ 50115 50126
+ 50117 50129
= 50133 50120
= 50129 1
+ 48898 48906
+ 50136 49025
+ 48936 48925
+ 50138 49030
= 50139 1
+ 50138 1
= 50141 49079
* 117 27029
* 17 50143
+ 50144 5
+ 50145 1
+ 50144 8
= 50146 50147
all 50148
spec 23 48898 6095
spec 50149 48906 50150
spec 50142 49025 50151
subst 50140 49042 48950 49077 50152
* 49959 18191
* 50104 18191
+ 50154 50155
* 49962 34273
* 50110 34273
+ 50157 50158
= 50159 1
+ 50136 50155
+ 50138 50158
= 50162 50141
= 50158 1
+ 48901 48909
+ 50165 49099
+ 48939 48928
+ 50167 49104
= 50168 1
+ 50167 1
= 50170 49147
* 245 49131
* 117 50172
* 17 50173
+ 50174 5
+ 50175 1
+ 50174 8
= 50176 50177
all 50178
spec 23 48901 6095
spec 50179 48909 50180
spec 50171 49099 50181
subst 50169 49123 49025 49145 50182
* 50103 18191
* 49542 18191
+ 50184 50185
* 50109 34273
* 49545 34273
+ 50187 50188
= 50189 1
+ 50165 50185
+ 50167 50188
= 50192 50170
= 50188 1
* 49542 132
+ 49550 50195
* 49545 245
+ 49553 50197
= 50198 1
+ 48902 50195
+ 48942 50197
= 50201 48979
= 50197 1
* 1 49871
* 27022 245
* 5 50205
= 50206 59
= 50205 1
subst 50208 49865 48910 49870 49872
refl 50204
law 50210
subst 50207 49871 48910 50209 50211
spec 49581 132 49582
subst 50203 50204 48911 50212 50213
refl 50200
law 50215
subst 50202 50195 48911 50214 50216
+ 1 50197
= 50198 50218
refl 50196
law 50220
subst 50219 49550 48902 49584 50221
subst 50199 50200 49099 50217 50222
* 49545 133
+ 49553 49579
= 50224 50225
* 17 27032
* 50227 8
* 50227 5
* 50227 1
+ 50229 50230
= 50228 50231
all 50232
spec 74 49542 6095
spec 50233 117 50234
spec 50226 132 50235
subst 50194 50196 49099 50223 50236
refl 50191
law 50238
subst 50193 50185 49099 50237 50239
+ 1 50188
= 50189 50241
= 50187 1
* 50103 117
* 50103 132
+ 50244 50245
* 50109 132
* 50109 245
+ 50247 50248
= 50249 1
+ 48901 50245
+ 48939 50248
= 50252 48977
= 50248 1
* 50102 132
* 1 50255
* 50108 245
* 5 50257
= 50258 59
= 50257 1
* 20356 132
* 5 50261
* 20358 245
* 17 50263
= 50264 70
= 50263 1
* 245 29388
* 417 27029
= 50268 1
* 29390 417
* 20356 1
* 245 5285
= 50271 50272
spec 49782 245 49783
spec 50273 417 50274
* 27035 417
* 3872 424
= 50277 20969
refl 50276
law 50279
subst 50278 27035 29390 49985 50280
= 1 50277
* 3872 1
* 417 4694
= 50283 50284
spec 29471 132 29472
spec 50285 417 50286
subst 50282 50276 50267 50287 50280
subst 50269 50276 50270 50281 50288
subst 50269 50270 48907 50275 50289
* 245 20363
* 417 3857
= 50292 5285
refl 50291
law 50294
subst 50293 20363 29388 49789 50295
* 20358 1
* 417 29171
= 50297 50298
spec 29471 417 29472
spec 50299 132 50300
subst 50266 50291 50267 50296 50301
subst 50266 50267 48907 50290 50302
refl 50262
law 50304
subst 50265 50261 48907 50303 50305
* 50108 1
* 17 50297
= 50307 50308
spec 29575 20356 29576
spec 50309 132 50310
subst 50260 50262 48908 50306 50311
refl 50256
law 50313
subst 50259 50255 48908 50312 50314
* 50109 1
* 5 50307
= 50316 50317
spec 85 50102 29454
spec 50318 132 50319
subst 50254 50256 48909 50315 50320
refl 50251
law 50322
subst 50253 50245 48909 50321 50323
+ 1 50248
= 50249 50325
= 50247 1
* 50102 117
* 1 50328
* 50108 132
* 5 50330
= 50331 59
= 50330 1
* 20356 117
* 5 50334
* 20358 132
* 17 50336
= 50337 70
= 50336 1
* 245 21575
* 417 3873
= 50341 5285
refl 50340
law 50343
subst 50342 21575 29730 49567 50344
spec 50299 117 50300
subst 50339 50340 49369 50345 50346
subst 50339 49369 48899 49401 50347
refl 50335
law 50349
subst 50338 50334 48899 50348 50350
spec 50309 117 50310
subst 50333 50335 48900 50351 50352
refl 50329
law 50354
subst 50332 50328 48900 50353 50355
spec 50318 117 50319
subst 50327 50329 48901 50356 50357
refl 50246
law 50359
subst 50326 50244 48901 50358 50360
subst 50250 50251 50165 50324 50361
* 50109 133
+ 50247 50316
= 50363 50364
* 117 49131
* 17 50366
* 50367 8
* 50367 5
* 50367 1
+ 50369 50370
= 50368 50371
all 50372
spec 74 50103 6095
spec 50373 117 50374
spec 50365 132 50375
subst 50243 50246 50165 50362 50376
refl 50186
law 50378
subst 50242 50184 50165 50377 50379
subst 50190 50191 50166 50240 50380
* 50110 1
+ 50316 49579
= 50382 50383
+ 50367 5
* 50385 1
+ 50370 59
= 50386 50387
all 50388
spec 80 50103 6095
spec 50389 49542 50390
spec 50384 18191 50391
subst 50164 50186 50166 50381 50392
subst 50164 50166 49025 50183 50393
refl 50161
law 50395
subst 50163 50155 49025 50394 50396
+ 1 50158
= 50159 50398
= 50157 1
* 49959 117
+ 50401 49967
* 49962 132
+ 50403 49969
= 50404 1
+ 48898 49967
+ 48936 49969
= 50407 48970
refl 50406
law 50409
subst 50408 49967 48906 49999 50410
= 50404 50003
= 50403 1
* 1 49456
* 20345 132
* 5 50415
= 50416 59
= 50415 1
subst 50418 49450 48897 49455 49457
refl 50414
law 50420
subst 50417 49456 48897 50419 50421
spec 49996 117 49997
subst 50413 50414 48898 50422 50423
refl 50402
law 50425
subst 50412 50401 48898 50424 50426
subst 50405 50406 50136 50411 50427
* 49962 133
+ 50403 49994
= 50429 50430
* 17 20359
* 50432 8
* 50432 5
* 50432 1
+ 50434 50435
= 50433 50436
all 50437
spec 74 49959 6095
spec 50438 117 50439
spec 50431 132 50440
subst 50400 50402 50136 50428 50441
refl 50156
law 50443
subst 50399 50154 50136 50442 50444
subst 50160 50161 50137 50397 50445
* 50111 1
+ 49994 50382
= 50447 50448
+ 50432 5
* 50450 1
+ 50435 59
= 50451 50452
all 50453
spec 80 49959 6095
spec 50454 50104 50455
spec 50449 18191 50456
subst 50135 50156 50137 50446 50457
subst 50135 50137 48950 50153 50458
refl 50132
law 50460
subst 50134 50126 48950 50459 50461
+ 1 50129
= 50130 50463
= 50128 1
+ 49549 49966
+ 49552 29571
= 50467 1
+ 48896 49966
+ 48934 29571
= 50470 48963
refl 50469
law 50472
subst 50471 49966 48904 50005 50473
+ 1 29571
= 50467 50475
refl 50466
law 50477
subst 50476 49549 48896 49594 50478
subst 50468 50469 50115 50474 50479
* 20296 133
+ 49552 49590
= 50481 50482
* 5368 8
* 5368 5
+ 50485 29572
= 50484 50486
all 50487
spec 74 64 6095
spec 50488 117 50489
spec 50483 132 50490
subst 50465 50466 50115 50480 50491
refl 50127
law 50493
subst 50464 50125 50115 50492 50494
subst 50131 50132 50116 50462 50495
* 50112 1
+ 49590 50447
= 50497 50498
spec 49606 50105 49607
spec 50499 18191 50500
subst 50114 50127 50116 50496 50501
subst 50114 50116 48918 50124 50502
* 50106 3146
* 50112 3402
= 50505 50497
spec 29607 117 29608
refl 50504
law 50508
subst 50506 3146 18191 50507 50509
* 1 3402
= 48159 50511
= 48158 1
* 49613 50018
* 49615 49613
= 50515 1
+ 49960 50104
+ 49963 1
+ 49962 1
+ 20296 50519
= 50518 50520
+ 49602 1
+ 5368 8
= 50522 50523
all 50524
spec 23 64 6095
spec 50525 49959 50526
spec 50521 50104 50527
* 29450 50018
+ 50019 50529
* 27022 49613
+ 50020 50531
= 50532 1
+ 49960 50529
+ 49963 50531
= 50535 50518
= 50531 1
+ 49542 50103
+ 49545 1
+ 1 49545
= 50539 50540
spec 15 49542 6095
spec 50541 50103 50542
* 29450 29448
+ 29451 50544
* 27022 29450
+ 49619 50546
= 50547 1
+ 49542 50544
+ 49545 50546
= 50550 50539
= 50546 1
* 5 49815
* 5 20358
* 17 50554
= 50555 1
* 64 20356
spec 49592 20356 49593
* 59 20356
* 69 20358
* 1 20358
= 50560 50561
refl 50559
law 50563
subst 50562 59 64 49636 50564
= 1 50560
spec 84 20356 49641
subst 50566 50559 50553 50567 50564
subst 50556 50559 50557 50565 50568
subst 50556 50557 50103 50558 50569
* 417 29448
* 5 50571
* 424 29450
* 17 50573
= 50574 70
= 50573 1
* 1 3872
* 5 43617
= 50578 59
refl 50577
law 50580
subst 50579 3872 20356 49774 50581
* 29441 245
spec 49836 245 49837
* 5285 245
* 29169 417
= 50586 29441
refl 50585
law 50588
subst 50587 5285 29441 49648 50589
= 1 50586
spec 29470 245 49847
subst 50591 50585 50571 50592 50589
subst 50576 50585 50583 50590 50593
subst 50576 50583 50577 50584 50594
subst 50576 50577 49815 50582 50595
refl 50572
law 50597
subst 50575 50571 49815 50596 50598
spec 49572 29448 49573
subst 50552 50572 50553 50599 50600
subst 50552 50553 50103 50570 50601
refl 50549
law 50603
subst 50551 50544 50103 50602 50604
+ 1 50546
= 50547 50606
refl 50545
law 50608
subst 50607 29451 49542 49654 50609
subst 50548 50549 50538 50605 50610
* 27022 8
+ 49619 29751
= 50612 50613
* 27032 8
* 27032 5
* 27032 1
+ 50616 50617
= 50615 50618
all 50619
spec 74 29450 6095
spec 50620 1 50621
spec 50614 29448 50622
subst 50537 50545 50538 50611 50623
subst 50537 50538 50104 50543 50624
refl 50534
law 50626
subst 50536 50529 50104 50625 50627
+ 1 50531
= 50532 50629
refl 50530
law 50631
subst 50630 50019 49960 50056 50632
subst 50533 50534 50517 50628 50633
spec 49666 50018 49672
subst 50516 50530 50517 50634 50635
subst 50516 50517 50106 50528 50636
* 49613 47367
* 49615 726
= 50639 49664
refl 50638
law 50641
subst 50640 47367 50018 50079 50642
* 1 726
= 48158 50644
refl 47368
law 50646
subst 50645 726 49613 49701 50647
subst 50513 50638 50514 50643 50648
subst 50513 50514 50106 50637 50649
refl 47369
law 50651
subst 50512 47368 50106 50650 50652
subst 48160 50504 50107 50510 50653
subst 48160 50107 48918 50503 50654
subst 48160 48918 48167 50101 50655
subst 48160 48167 47370 48895 50656
mp 47371 48157 50657
mp 47366 6095 50658
intro 50659
gen 50660
mp 47277 47278 50661
intro 50662
dne 50663
mp 47335 6095 50664
intro 50665
gen 50666
mp 47277 47278 50667
intro 50668
dne 50669
mp 47303 6095 50670
intro 50671
gen 50672
mp 47277 47278 50673
intro 50674
dne 50675
intro 50676
intro 50677
intro 50678
gen 50679
gen 50680
gen 50681
gen 50682
gen 50683
mp 3440 47251 50684
intro 50685
mp 3145 6095 44739
spec 34103 1 34104
spec 34163 5 50688
mp 191 50689 6095
mp 209 50690 6095
mp 34188 34189 50691
intro 50692
dne 50693
intro 50694
mp 3222 50687 50695
intro 50696
intro 50697
gen 50698
gen 50699
mp 3228 50686 50700
intro 50701
imp 39295 902
imp 50703 89
imp 50704 89
imp 39269 50705
imp 50706 89
imp 50707 89
all 50708
imp 50709 89
imp 50710 89
all 50711
imp 50712 89
imp 50713 89
all 50714
imp 50715 89
imp 50716 39317
imp 50717 89
imp 50718 89
imp 39238 50719
imp 50720 89
imp 50721 89
all 50722
imp 50723 89
imp 50724 89
all 50725
imp 50726 89
imp 1416 50727
all 50728
imp 50729 89
imp 39231 50730
imp 50731 89
imp 50732 89
imp 39231 50733
imp 50734 89
imp 50735 89
all 50736
imp 50737 89
spec 3139 0 6095
imp 4494 39385
imp 50740 89
imp 50741 89
imp 39369 50742
imp 50743 89
imp 50744 89
all 50745
imp 50746 89
imp 50747 89
all 50748
imp 50749 89
imp 1416 50750
all 50751
imp 50752 89
imp 39354 50753
imp 50754 89
imp 50755 89
imp 39354 50756
imp 50757 89
spec 50736 0 6095
mp 50752 39437 39449
intro 50760
mp 50755 39437 50761
intro 50762
mp 50758 50759 50763
intro 50764
mp 50738 50739 50765
intro 50766
gen 50767
gen 50768
mp 3143 50702 50769
intro 50770
imp 2556 22525
imp 50772 89
imp 50773 89
imp 393 50774
imp 50775 89
imp 50776 89
all 50777
imp 50778 89
imp 50779 89
all 50780
imp 50781 89
= 2191 0
imp 50783 89
all 50784
imp 50785 89
imp 50786 609
= 2 424
imp 50788 89
all 50789
imp 50790 89
= 2509 845
imp 2226 2626
imp 50793 89
imp 50794 89
imp 50792 50795
imp 50796 89
imp 50797 89
all 50798
imp 50799 89
imp 50800 89
all 50801
imp 50802 89
imp 50803 89
all 50804
imp 50805 89
imp 50806 89
all 50807
imp 50808 89
imp 50791 50809
imp 50810 89
imp 50787 50811
imp 50812 89
imp 398 4454
all 50814
all 50815
all 50816
all 50817
all 50818
imp 50819 552
imp 50820 89
imp 50821 89
imp 393 50822
imp 50823 89
imp 50824 89
imp 377 50825
imp 50826 89
imp 50827 89
all 50828
imp 50829 89
imp 50830 89
all 50831
imp 50832 89
imp 50833 89
all 50834
imp 50835 89
imp 50836 89
all 50837
imp 50838 89
imp 50839 2782
imp 50840 89
imp 50841 89
imp 50813 50842
imp 50843 89
imp 50844 89
all 50845
imp 50846 89
imp 50847 89
all 50848
imp 50849 89
imp 50850 89
all 50851
imp 50852 89
imp 50853 1384
imp 50854 89
imp 50855 89
imp 50782 50856
imp 50857 89
imp 50858 89
all 50859
imp 50860 89
imp 50861 89
all 50862
imp 2751 2807
all 50864
imp 50865 89
imp 2747 50866
imp 50867 89
imp 50868 89
imp 393 50869
imp 50870 89
imp 50871 89
all 50872
imp 50873 89
imp 50874 89
all 50875
imp 50876 89
imp 2556 24524
imp 50878 89
imp 50879 89
imp 393 50880
imp 50881 89
imp 50882 89
all 50883
imp 50884 89
imp 50885 89
all 50886
imp 50887 89
= 1157 0
imp 50889 89
all 50890
imp 50891 89
imp 50892 609
= 2 399
imp 50894 89
all 50895
imp 50896 89
= 2509 602
imp 1204 2626
imp 50899 89
imp 50900 89
imp 50898 50901
imp 50902 89
imp 50903 89
all 50904
imp 50905 89
imp 50906 89
all 50907
imp 50908 89
imp 50909 89
all 50910
imp 50911 89
imp 50912 89
all 50913
imp 50914 89
imp 50897 50915
imp 50916 89
imp 50893 50917
imp 50918 89
imp 398 1308
all 50920
all 50921
all 50922
all 50923
all 50924
imp 50925 552
imp 50926 89
imp 50927 89
imp 393 50928
imp 50929 89
imp 50930 89
imp 377 50931
imp 50932 89
imp 50933 89
all 50934
imp 50935 89
imp 50936 89
all 50937
imp 50938 89
imp 50939 89
all 50940
imp 50941 89
imp 50942 89
all 50943
imp 50944 89
imp 50945 2782
imp 50946 89
imp 50947 89
imp 50919 50948
imp 50949 89
imp 50950 89
all 50951
imp 50952 89
imp 50953 89
all 50954
imp 50955 89
imp 50956 89
all 50957
imp 50958 89
imp 50959 1384
imp 50960 89
imp 50961 89
imp 50888 50962
imp 50963 89
imp 50964 89
all 50965
imp 50966 89
imp 50967 89
all 50968
imp 50969 89
imp 50877 50970
imp 601 4622
all 50972
imp 50973 89
imp 597 50974
imp 50975 89
imp 50976 89
imp 393 50977
imp 50978 89
imp 50979 89
all 50980
imp 50981 89
imp 50982 89
all 50983
imp 50984 89
imp 976 22610
all 50986
imp 50987 89
imp 972 50988
imp 50989 89
imp 50990 89
imp 393 50991
imp 50992 89
imp 50993 89
all 50994
imp 50995 89
imp 50996 89
all 50997
imp 50998 89
= 2970 424
imp 51000 89
all 51001
imp 51002 89
imp 51003 609
= 1163 406
imp 51005 89
all 51006
imp 51007 89
= 1168 690
imp 3014 1241
imp 51010 89
imp 51011 89
imp 51009 51012
imp 51013 89
imp 51014 89
all 51015
imp 51016 89
imp 51017 89
all 51018
imp 51019 89
imp 51020 89
all 51021
imp 51022 89
imp 51023 89
all 51024
imp 51025 89
imp 51008 51026
imp 51027 89
imp 51004 51028
imp 51029 89
imp 1266 3076
all 51031
all 51032
all 51033
all 51034
all 51035
imp 51036 1348
imp 51037 89
imp 51038 89
imp 393 51039
imp 51040 89
imp 51041 89
imp 377 51042
imp 51043 89
imp 51044 89
all 51045
imp 51046 89
imp 51047 89
all 51048
imp 51049 89
imp 51050 89
all 51051
imp 51052 89
imp 51053 89
all 51054
imp 51055 89
imp 51056 2782
imp 51057 89
imp 51058 89
imp 51030 51059
imp 51060 89
imp 51061 89
all 51062
imp 51063 89
imp 51064 89
all 51065
imp 51066 89
imp 51067 89
all 51068
imp 51069 89
imp 51070 1384
imp 51071 89
imp 51072 89
imp 50999 51073
imp 51074 89
imp 51075 89
all 51076
imp 51077 89
imp 51078 89
all 51079
imp 51080 89
imp 50985 51081
all 51082
imp 782 2824
imp 51084 89
imp 51085 89
all 51086
imp 51087 89
imp 51088 89
all 51089
imp 51090 89
imp 51091 89
all 51092
imp 51093 89
imp 51094 935
imp 51095 89
imp 51096 89
imp 341 51097
imp 51098 89
imp 51099 89
all 51100
imp 51101 89
imp 51102 89
all 51103
imp 51104 89
imp 601 51105
all 51106
imp 51107 89
imp 597 51108
imp 51109 89
imp 51110 89
imp 393 51111
imp 51112 89
imp 51113 89
all 51114
imp 51115 89
imp 51116 89
all 51117
imp 51118 89
imp 1045 7413
imp 51120 89
imp 51121 89
all 51122
imp 51123 89
imp 51124 89
all 51125
imp 51126 89
imp 51127 89
all 51128
imp 51129 89
imp 51130 935
imp 51131 89
imp 51132 89
imp 341 51133
imp 51134 89
imp 51135 89
all 51136
imp 51137 89
imp 51138 89
all 51139
imp 51140 89
imp 976 51141
all 51142
imp 51143 89
imp 972 51144
imp 51145 89
imp 51146 89
imp 393 51147
imp 51148 89
imp 51149 89
all 51150
imp 51151 89
imp 51152 89
all 51153
imp 51154 89
imp 1266 1526
all 51156
all 51157
all 51158
all 51159
all 51160
imp 51161 1348
imp 51162 89
imp 51163 89
imp 393 51164
imp 51165 89
imp 51166 89
imp 377 51167
imp 51168 89
imp 51169 89
all 51170
imp 51171 89
imp 51172 89
all 51173
imp 51174 89
imp 51175 89
all 51176
imp 51177 89
imp 51178 89
all 51179
imp 51180 89
imp 51181 2782
imp 51182 89
imp 51183 89
imp 1262 51184
imp 51185 89
imp 51186 89
all 51187
imp 51188 89
imp 51189 89
all 51190
imp 51191 89
imp 51192 89
all 51193
imp 51194 89
imp 51195 1384
imp 51196 89
imp 51197 89
imp 51155 51198
imp 51199 89
imp 51200 89
all 51201
imp 51202 89
imp 51203 89
all 51204
imp 51205 89
imp 51119 51206
all 51207
all 51208
spec 2889 17 6095
spec 51209 5 51210
spec 51083 0 51211
spec 50971 1 51212
mp 2965 51213 6095
= 34956 1
= 34956 2
imp 50959 196
imp 398 3076
all 51218
all 51219
all 51220
all 51221
all 51222
imp 51223 552
imp 51224 89
imp 51225 89
imp 393 51226
imp 51227 89
imp 51228 89
imp 377 51229
imp 51230 89
imp 51231 89
all 51232
imp 51233 89
imp 51234 89
all 51235
imp 51236 89
imp 51237 89
all 51238
imp 51239 89
imp 51240 89
all 51241
imp 51242 89
imp 51243 2782
imp 51244 89
imp 51245 89
imp 2647 51246
imp 51247 89
imp 51248 89
all 51249
imp 51250 89
imp 51251 89
all 51252
imp 51253 89
imp 51254 89
all 51255
imp 51256 89
imp 51257 196
all 51258
spec 2950 132 6095
spec 51259 117 51260
spec 51217 1 51261
mp 50853 51262 6095
refl 2
law 51264
subst 51216 1 0 51263 51265
subst 51215 15929 0 15931 51266
spec 24536 5 24554
mp 50782 51268 6095
subst 10384 5 0 51269 10760
subst 10233 2 0 51267 51270
subst 23762 8 0 51271 6095
intro 51272
mp 1383 6095 6095
intro 51274
intro 51275
mp 50854 6095 51276
intro 51277
dne 51278
mp 1383 51273 51279
intro 51280
mp 50853 6095 6095
intro 51282
intro 51283
mp 50854 6095 51284
intro 51285
dne 51286
mp 50853 51281 51287
intro 51288
mp 50855 6095 6095
intro 51290
intro 51291
mp 50857 6095 51292
intro 51293
dne 51294
mp 50855 51289 51295
intro 51296
mp 50782 6095 6095
intro 51298
intro 51299
mp 50857 6095 51300
intro 51301
dne 51302
mp 50782 51297 51303
intro 51304
mp 50858 51305 6095
mp 609 6095 51306
intro 51307
gen 51308
mp 50860 6095 51309
intro 51310
dne 51311
mp 2384 6095 51312
intro 51313
gen 51314
mp 50863 51214 51315
intro 51316
dne 51317
intro 51318
gen 51319
gen 51320
gen 51321
mp 2969 50771 51322
intro 51323
= 379 1
= 379 55
imp 398 5222
all 51327
all 51328
all 51329
all 51330
all 51331
imp 51332 6454
imp 51333 89
imp 51334 89
imp 393 51335
imp 51336 89
imp 51337 89
imp 377 51338
imp 51339 89
imp 51340 89
all 51341
imp 51342 89
imp 51343 89
all 51344
imp 51345 89
imp 51346 89
all 51347
imp 51348 89
imp 51349 89
all 51350
imp 51351 89
imp 51352 6477
imp 50839 575
all 51354
+ 800 481
+ 51356 998
= 51357 1282
imp 51358 89
all 51359
imp 51360 89
imp 51361 89
all 51362
imp 51363 89
+ 495 818
+ 51365 998
= 51366 1291
imp 51367 89
all 51368
imp 51369 89
imp 51370 89
all 51371
imp 51372 89
imp 51373 89
imp 51364 51374
imp 51375 89
imp 51376 89
imp 1279 51377
imp 51378 89
imp 464 51379
imp 449 51380
imp 433 51381
imp 415 51382
imp 398 51383
all 51384
all 51385
all 51386
all 51387
all 51388
imp 51389 552
imp 51390 89
imp 51391 89
imp 393 51392
imp 51393 89
imp 51394 89
imp 377 51395
imp 51396 89
imp 51397 89
all 51398
imp 51399 89
imp 51400 89
all 51401
imp 51402 89
imp 51403 89
all 51404
imp 51405 89
imp 51406 89
all 51407
imp 51408 89
imp 51409 575
all 51410
all 51411
+ 482 3047
= 51413 3050
imp 51414 89
all 51415
imp 51416 89
imp 51417 89
all 51418
imp 51419 89
+ 497 3047
= 51421 3059
imp 51422 89
all 51423
imp 51424 89
imp 51425 89
all 51426
imp 51427 89
imp 51428 89
imp 51420 51429
imp 51430 89
imp 51431 89
imp 3046 51432
imp 51433 89
imp 464 51434
imp 449 51435
imp 433 51436
imp 415 51437
imp 398 51438
all 51439
all 51440
all 51441
all 51442
all 51443
imp 51444 552
imp 51445 89
imp 51446 89
imp 393 51447
imp 51448 89
imp 51449 89
imp 377 51450
imp 51451 89
imp 51452 89
all 51453
imp 51454 89
imp 51455 89
all 51456
imp 51457 89
imp 51458 89
all 51459
imp 51460 89
imp 51461 89
all 51462
imp 51463 89
imp 51464 575
all 51465
all 51466
all 51467
spec 580 246 6095
spec 51468 0 51469
spec 51412 51 51470
spec 51355 5 51471
spec 51353 1 51472
mp 2714 51473 6095
mp 574 51474 6847
intro 51475
dne 51476
refl 55
law 51478
subst 51326 1 0 51477 51479
subst 51325 15857 0 15934 51480
imp 398 2507
imp 2623 2577
imp 51483 89
imp 51484 89
imp 2605 51485
imp 51486 89
imp 51487 89
all 51488
imp 51489 89
imp 51490 89
all 51491
imp 51492 89
imp 51493 89
all 51494
imp 51495 89
imp 51496 89
all 51497
imp 51498 89
imp 2604 51499
imp 51500 89
imp 51482 51501
imp 51502 89
imp 45382 21067
= 2 417
imp 51505 89
all 51506
imp 51507 89
= 2509 406
imp 2568 21074
imp 51510 89
imp 51511 89
imp 5134 51512
imp 51513 89
imp 51514 89
imp 51509 51515
imp 51516 89
imp 51517 89
all 51518
imp 51519 89
imp 51520 89
all 51521
imp 51522 89
imp 51523 89
all 51524
imp 51525 89
imp 51526 89
all 51527
imp 51528 89
imp 51508 51529
imp 51530 89
imp 51504 51531
imp 51532 89
imp 45382 196
imp 2568 2350
imp 51535 89
imp 51536 89
imp 5134 51537
imp 51538 89
imp 51539 89
imp 51509 51540
imp 51541 89
imp 51542 89
all 51543
imp 51544 89
imp 51545 89
all 51546
imp 51547 89
imp 51548 89
all 51549
imp 51550 89
imp 51551 89
all 51552
imp 51553 89
imp 51508 51554
imp 51555 89
imp 51534 51556
imp 51557 89
imp 51558 23762
imp 51533 51559
imp 50786 2384
imp 2568 2439
imp 51562 89
imp 51563 89
imp 2226 51564
imp 51565 89
imp 51566 89
imp 50792 51567
imp 51568 89
imp 51569 89
all 51570
imp 51571 89
imp 51572 89
all 51573
imp 51574 89
imp 51575 89
all 51576
imp 51577 89
imp 51578 89
all 51579
imp 51580 89
imp 50791 51581
imp 51582 89
imp 51561 51583
imp 51584 89
imp 50786 196
imp 2226 51537
imp 51587 89
imp 51588 89
imp 50792 51589
imp 51590 89
imp 51591 89
all 51592
imp 51593 89
imp 51594 89
all 51595
imp 51596 89
imp 51597 89
all 51598
imp 51599 89
imp 51600 89
all 51601
imp 51602 89
imp 50791 51603
imp 51604 89
imp 51586 51605
imp 51606 89
imp 51607 109
imp 51585 51608
all 51609
imp 30261 196
imp 1204 2467
imp 51612 89
imp 51613 89
imp 30267 51614
imp 51615 89
imp 51616 89
all 51617
imp 51618 89
imp 51619 89
all 51620
imp 51621 89
imp 51622 89
all 51623
imp 51624 89
imp 51625 89
all 51626
imp 51627 89
imp 30266 51628
imp 51629 89
imp 51611 51630
imp 51631 89
imp 51632 109
imp 30288 51633
all 51634
all 51635
spec 2493 132 6095
spec 51636 0 51637
spec 51610 17 51638
spec 51560 51 51639
mp 2647 51640 6095
spec 2598 132 6095
mp 51503 51641 51642
subst 22309 17 51 51643 22377
subst 22308 55 0 51481 51644
subst 22307 70 0 51645 6095
intro 51646
mp 2934 6095 22384
intro 51648
dne 51649
mp 2781 51647 51650
intro 51651
mp 2714 6095 6095
intro 51653
intro 51654
mp 2934 6095 51655
intro 51656
dne 51657
mp 2714 51652 51658
intro 51659
mp 2935 6095 6095
intro 51661
intro 51662
mp 2937 6095 51663
intro 51664
dne 51665
mp 2935 51660 51666
intro 51667
mp 2647 6095 6095
intro 51669
intro 51670
mp 2937 6095 51671
intro 51672
dne 51673
mp 2647 51668 51674
intro 51675
mp 2938 51676 6095
mp 21067 6095 51677
intro 51678
gen 51679
mp 2940 6095 51680
intro 51681
dne 51682
mp 609 6095 51683
intro 51684
gen 51685
mp 2943 6095 51686
intro 51687
dne 51688
mp 2384 6095 51689
intro 51690
gen 51691
mp 2946 6095 51692
intro 51693
dne 51694
intro 51695
gen 51696
gen 51697
gen 51698
mp 2951 51324 51699
intro 51700
= 244 38343
imp 51702 89
all 51703
imp 51704 89
+ 38348 132
= 117 51706
imp 51707 89
all 51708
imp 51709 89
imp 51710 89
imp 51705 51711
imp 51712 89
imp 38356 23762
imp 51713 51714
= 174 364
imp 51716 89
all 51717
imp 51718 89
+ 369 17
= 132 51720
imp 51721 89
all 51722
imp 51723 89
imp 51724 89
imp 51719 51725
imp 51726 89
= 7 364
imp 51728 89
all 51729
imp 51730 89
+ 369 5
= 132 51732
imp 51733 89
all 51734
imp 51735 89
imp 51736 89
imp 51731 51737
imp 51738 89
imp 51739 109
imp 51727 51740
all 51741
= 417 346
imp 51743 89
all 51744
imp 51745 89
imp 51746 89
imp 345 51747
imp 51748 89
imp 51749 109
imp 38292 51750
all 51751
all 51752
all 51753
spec 359 5 6095
spec 51754 1 51755
spec 357 0 51756
spec 51742 17 51757
spec 51715 0 51758
mp 1412 51759 6095
mp 393 51760 6095
intro 51761
mp 2917 6095 6095
intro 51763
intro 51764
mp 2919 6095 51765
intro 51766
dne 51767
mp 2917 51762 51768
intro 51769
mp 1412 6095 6095
intro 51771
intro 51772
mp 2919 6095 51773
intro 51774
dne 51775
mp 1412 51770 51776
intro 51777
mp 2920 6095 6095
intro 51779
intro 51780
mp 2922 6095 51781
intro 51782
dne 51783
mp 2920 51778 51784
intro 51785
mp 2922 6095 36935
intro 51787
dne 51788
mp 393 51786 51789
intro 51790
mp 2923 51791 6095
mp 609 6095 51792
intro 51793
gen 51794
mp 2925 6095 51795
intro 51796
dne 51797
mp 2384 6095 51798
intro 51799
gen 51800
mp 2928 6095 51801
intro 51802
dne 51803
intro 51804
gen 51805
gen 51806
gen 51807
mp 2933 51701 51808
intro 51809
imp 22756 89
imp 22902 14215
imp 51812 89
imp 51813 89
imp 22781 51814
imp 51815 89
imp 51816 89
all 51817
imp 51818 89
imp 51819 89
all 51820
imp 51821 89
s 48179
= 174 51823
imp 51824 89
all 51825
imp 51826 89
* 1 51823
+ 51828 17
= 132 51829
imp 51830 89
all 51831
imp 51832 89
imp 51833 89
imp 51827 51834
imp 51835 89
* 5643 117
s 51837
= 918 51838
imp 51839 89
all 51840
imp 51841 89
* 1 51838
+ 51843 18
= 132 51844
imp 51845 89
all 51846
imp 51847 89
imp 51848 89
imp 51842 51849
imp 51850 89
imp 51851 89
imp 22902 51852
imp 51853 89
imp 51854 89
imp 51836 51855
imp 51856 89
imp 51857 89
all 51858
imp 51859 89
imp 51860 89
all 51861
= 244 243
imp 51863 89
all 51864
imp 51865 89
spec 2808 117 6095
spec 97 266 6095
mp 51866 51867 51868
imp 23269 8960
imp 51870 89
imp 51871 89
imp 23147 51872
imp 51873 89
imp 51874 89
all 51875
imp 51876 89
imp 51877 89
all 51878
imp 51879 89
imp 23423 17661
imp 51881 89
imp 51882 89
imp 23325 51883
imp 51884 89
imp 51885 89
all 51886
imp 51887 89
imp 51888 89
all 51889
imp 51890 89
imp 2281 23136
imp 51892 89
imp 51893 89
imp 393 51894
imp 51895 89
imp 51896 89
all 51897
imp 51898 89
imp 51899 89
all 51900
imp 51901 89
= 245 25
imp 51903 89
imp 23269 51904
imp 51905 89
imp 51906 89
imp 51902 51907
imp 51908 89
imp 51909 89
all 51910
imp 51911 89
spec 51889 5 6095
spec 51910 1 6095
= 416 2519
imp 51915 89
all 51916
imp 51917 89
+ 2524 117
= 245 51919
imp 51920 89
all 51921
imp 51922 89
imp 51923 89
imp 51918 51924
imp 51925 89
= 399 334
imp 51927 89
all 51928
imp 51929 89
imp 51930 89
imp 332 51931
imp 51932 89
= 399 927
imp 51934 89
all 51935
imp 51936 89
imp 51937 89
imp 925 51938
imp 51939 89
imp 51940 89
imp 22599 51941
imp 51942 89
imp 51943 89
imp 51933 51944
imp 51945 89
imp 51946 89
all 51947
imp 51948 89
imp 51949 89
all 51950
imp 51951 89
imp 4010 51952
all 51953
imp 51954 89
imp 51926 51955
imp 51956 89
imp 51957 89
imp 35807 51958
imp 51959 89
imp 51960 89
all 51961
imp 51962 89
spec 22779 117 6095
imp 2835 38397
imp 51965 89
imp 51966 89
imp 38381 51967
imp 51968 89
imp 51969 89
all 51970
imp 51971 89
imp 51972 89
all 51973
imp 51974 89
imp 976 51975
all 51976
imp 51977 89
imp 51836 51978
imp 51979 89
imp 51980 89
imp 35930 51981
imp 51982 89
spec 51961 17 6095
mp 51836 6095 6095
imp 22599 38438
imp 51986 89
imp 51987 89
imp 38422 51988
imp 51989 89
imp 51990 89
all 51991
imp 51992 89
imp 51993 89
all 51994
imp 51995 89
imp 5982 51996
spec 51997 1 6095
= 1163 2190
imp 51999 89
all 52000
imp 52001 89
= 10239 5
imp 52003 89
all 52004
imp 52005 89
imp 52006 191
imp 722 52007
spec 34164 417 34165
spec 52008 523 52009
mp 976 52010 6095
spec 107 417 6095
mp 52002 52011 52012
mp 5662 51998 52013
intro 52014
gen 52015
mp 51977 51985 52016
intro 52017
mp 51980 36023 52018
intro 52019
mp 51983 51984 52020
intro 52021
mp 51963 51964 52022
intro 52023
mp 22781 6095 52024
mp 22902 6095 6095
= 394 51838
imp 52027 89
all 52028
imp 52029 89
+ 51843 245
= 132 52031
imp 52032 89
all 52033
imp 52034 89
imp 52035 89
imp 52030 52036
imp 52037 89
* 4735 132
s 52039
= 524 52040
imp 52041 89
all 52042
imp 52043 89
* 1 52040
+ 52045 417
= 245 52046
imp 52047 89
all 52048
imp 52049 89
imp 52050 89
imp 52044 52051
imp 52052 89
= 7 52040
imp 52054 89
all 52055
imp 52056 89
+ 52045 5
= 245 52058
imp 52059 89
all 52060
imp 52061 89
imp 52062 89
imp 52057 52063
imp 52064 89
imp 52065 14599
imp 52053 52066
* 5412 245
s 52068
= 174 52069
imp 52070 89
all 52071
imp 52072 89
* 1 52069
+ 52074 17
= 417 52075
imp 52076 89
all 52077
imp 52078 89
imp 52079 89
imp 52073 52080
imp 52081 89
= 7 52069
imp 52083 89
all 52084
imp 52085 89
+ 52074 5
= 417 52087
imp 52088 89
all 52089
imp 52090 89
imp 52091 89
imp 52086 52092
imp 52093 89
imp 52094 109
imp 52082 52095
all 52096
= 7 38368
imp 52098 89
all 52099
imp 52100 89
+ 38373 5
= 424 52102
imp 52103 89
all 52104
imp 52105 89
imp 52106 89
imp 52101 52107
imp 52108 89
imp 52109 109
imp 38381 52110
all 52111
all 52112
= 399 346
imp 52114 89
all 52115
imp 52116 89
imp 52117 89
imp 345 52118
imp 52119 89
imp 52120 109
imp 51933 52121
all 52122
all 52123
all 52124
spec 359 117 6095
spec 52125 17 52126
spec 52113 246 52127
spec 52097 132 52128
spec 52067 8 52129
mp 52038 52130 6095
mp 51851 52131 6095
mp 14214 52026 52132
intro 52133
mp 51813 52025 52134
intro 52135
mp 51816 51914 52136
intro 52137
mp 51912 51913 52138
intro 52139
intro 52140
mp 51851 6095 6095
intro 52142
intro 52143
mp 51853 6095 52144
intro 52145
dne 52146
mp 51851 52141 52147
intro 52148
intro 52026
intro 52150
mp 51853 6095 52151
intro 52152
dne 52153
mp 22902 52149 52154
intro 52155
mp 51854 6095 6095
intro 52157
intro 52158
mp 51856 6095 52159
intro 52160
dne 52161
mp 51854 52156 52162
intro 52163
intro 51985
intro 52165
mp 51856 6095 52166
intro 52167
dne 52168
mp 51836 52164 52169
intro 52170
mp 51857 52171 6095
mp 51891 6095 52172
intro 52173
gen 52174
mp 51859 6095 52175
intro 52176
dne 52177
mp 51880 6095 52178
intro 52179
gen 52180
mp 51862 51869 52181
intro 52182
dne 52183
intro 52184
mp 2809 6095 6095
intro 52186
intro 52187
mp 2811 6095 52188
intro 52189
dne 52190
mp 2809 52185 52191
intro 52192
mp 597 6095 6095
intro 52194
intro 52195
mp 2811 6095 52196
intro 52197
dne 52198
mp 597 52193 52199
intro 52200
mp 2812 6095 6095
intro 52202
intro 52203
mp 2814 6095 52204
intro 52205
dne 52206
mp 2812 52201 52207
intro 52208
mp 2814 6095 36935
intro 52210
dne 52211
mp 393 52209 52212
intro 52213
mp 2815 52214 6095
mp 51822 6095 52215
intro 52216
gen 52217
mp 2817 6095 52218
intro 52219
dne 52220
mp 51811 6095 52221
intro 52222
gen 52223
mp 2820 6095 52224
intro 52225
dne 52226
intro 52227
gen 52228
gen 52229
gen 52230
gen 52231
mp 2890 51810 52232
intro 52233
= 34634 43974
imp 52235 89
all 52236
imp 52237 89
spec 2776 0 6095
+ 1 44725
= 52240 52240
spec 52236 0 6095
refl 52240
law 52243
mp 52241 52242 52244
intro 52245
mp 52238 52239 52246
intro 52247
gen 52248
gen 52249
mp 2780 52234 52250
intro 52251
imp 2556 15828
imp 52253 89
imp 52254 89
imp 393 52255
imp 52256 89
imp 52257 89
all 52258
imp 52259 89
imp 52260 89
all 52261
imp 52262 89
imp 50839 902
imp 52264 89
imp 52265 89
imp 50813 52266
imp 52267 89
imp 52268 89
all 52269
imp 52270 89
imp 52271 89
all 52272
imp 52273 89
imp 52274 89
all 52275
imp 52276 89
imp 52277 1384
imp 52278 89
imp 52279 89
imp 52263 52280
imp 52281 89
imp 52282 89
all 52283
imp 52284 89
imp 52285 89
all 52286
imp 2751 946
all 52288
imp 52289 89
imp 2747 52290
imp 52291 89
imp 52292 89
imp 393 52293
imp 52294 89
imp 52295 89
all 52296
imp 52297 89
imp 52298 89
all 52299
imp 52300 89
imp 2556 15866
imp 52302 89
imp 52303 89
imp 393 52304
imp 52305 89
imp 52306 89
all 52307
imp 52308 89
imp 52309 89
all 52310
imp 52311 89
imp 50945 902
imp 52313 89
imp 52314 89
imp 50919 52315
imp 52316 89
imp 52317 89
all 52318
imp 52319 89
imp 52320 89
all 52321
imp 52322 89
imp 52323 89
all 52324
imp 52325 89
imp 52326 1384
imp 52327 89
imp 52328 89
imp 52312 52329
imp 52330 89
imp 52331 89
all 52332
imp 52333 89
imp 52334 89
all 52335
imp 52336 89
imp 52301 52337
imp 601 4378
all 52339
imp 52340 89
imp 597 52341
imp 52342 89
imp 52343 89
imp 393 52344
imp 52345 89
imp 52346 89
all 52347
imp 52348 89
imp 52349 89
all 52350
imp 52351 89
imp 976 7065
all 52353
imp 52354 89
imp 972 52355
imp 52356 89
imp 52357 89
imp 393 52358
imp 52359 89
imp 52360 89
all 52361
imp 52362 89
imp 52363 89
all 52364
imp 52365 89
imp 51056 902
imp 52367 89
imp 52368 89
imp 51030 52369
imp 52370 89
imp 52371 89
all 52372
imp 52373 89
imp 52374 89
all 52375
imp 52376 89
imp 52377 89
all 52378
imp 52379 89
imp 52380 1384
imp 52381 89
imp 52382 89
imp 52366 52383
imp 52384 89
imp 52385 89
all 52386
imp 52387 89
imp 52388 89
all 52389
imp 52390 89
imp 52352 52391
all 52392
imp 782 1119
imp 52394 89
imp 52395 89
all 52396
imp 52397 89
imp 52398 89
all 52399
imp 52400 89
imp 52401 89
all 52402
imp 52403 89
imp 52404 935
imp 52405 89
imp 52406 89
imp 341 52407
imp 52408 89
imp 52409 89
all 52410
imp 52411 89
imp 52412 89
all 52413
imp 52414 89
imp 601 52415
all 52416
imp 52417 89
imp 597 52418
imp 52419 89
imp 52420 89
imp 393 52421
imp 52422 89
imp 52423 89
all 52424
imp 52425 89
imp 52426 89
all 52427
imp 52428 89
imp 1045 7218
imp 52430 89
imp 52431 89
all 52432
imp 52433 89
imp 52434 89
all 52435
imp 52436 89
imp 52437 89
all 52438
imp 52439 89
imp 52440 935
imp 52441 89
imp 52442 89
imp 341 52443
imp 52444 89
imp 52445 89
all 52446
imp 52447 89
imp 52448 89
all 52449
imp 52450 89
imp 976 52451
all 52452
imp 52453 89
imp 972 52454
imp 52455 89
imp 52456 89
imp 393 52457
imp 52458 89
imp 52459 89
all 52460
imp 52461 89
imp 52462 89
all 52463
imp 52464 89
imp 51181 902
imp 52466 89
imp 52467 89
imp 1262 52468
imp 52469 89
imp 52470 89
all 52471
imp 52472 89
imp 52473 89
all 52474
imp 52475 89
imp 52476 89
all 52477
imp 52478 89
imp 52479 1384
imp 52480 89
imp 52481 89
imp 52465 52482
imp 52483 89
imp 52484 89
all 52485
imp 52486 89
imp 52487 89
all 52488
imp 52489 89
imp 52429 52490
all 52491
all 52492
spec 1399 17 6095
spec 52493 5 52494
spec 52393 0 52495
spec 52338 1 52496
mp 2765 52497 6095
imp 52326 2098
imp 51243 902
imp 52500 89
imp 52501 89
imp 2647 52502
imp 52503 89
imp 52504 89
all 52505
imp 52506 89
imp 52507 89
all 52508
imp 52509 89
imp 52510 89
all 52511
imp 52512 89
imp 52513 2098
all 52514
spec 2731 132 6095
spec 52515 117 52516
spec 52499 1 52517
mp 52277 52518 6095
subst 51216 1 51 52519 51265
subst 51215 45331 51 45332 52520
spec 15878 5 15896
mp 52263 52522 6095
subst 10384 5 0 52523 10760
subst 10233 2 51 52521 52524
subst 23762 8 51 52525 6095
intro 52526
mp 52278 6095 51276
intro 52528
dne 52529
mp 1383 52527 52530
intro 52531
mp 52277 6095 6095
intro 52533
intro 52534
mp 52278 6095 52535
intro 52536
dne 52537
mp 52277 52532 52538
intro 52539
mp 52279 6095 6095
intro 52541
intro 52542
mp 52281 6095 52543
intro 52544
dne 52545
mp 52279 52540 52546
intro 52547
mp 52263 6095 6095
intro 52549
intro 52550
mp 52281 6095 52551
intro 52552
dne 52553
mp 52263 52548 52554
intro 52555
mp 52282 52556 6095
mp 6475 6095 52557
intro 52558
gen 52559
mp 52284 6095 52560
intro 52561
dne 52562
mp 573 6095 52563
intro 52564
gen 52565
mp 52287 52498 52566
intro 52567
dne 52568
intro 52569
gen 52570
gen 52571
gen 52572
mp 2769 52252 52573
intro 52574
= 5878 1
= 5878 55
mp 574 51474 6654
intro 52578
dne 52579
subst 52577 5 51 52580 21636
subst 52576 13196 51 13207 52581
subst 30687 17 51 51643 30689
subst 30686 379 51 52582 52583
subst 22307 69 51 52584 6095
intro 52585
mp 2715 6095 30696
intro 52587
dne 52588
mp 901 52586 52589
intro 52590
mp 2715 6095 51655
intro 52592
dne 52593
mp 2714 52591 52594
intro 52595
mp 2716 6095 6095
intro 52597
intro 52598
mp 2718 6095 52599
intro 52600
dne 52601
mp 2716 52596 52602
intro 52603
mp 2718 6095 51671
intro 52605
dne 52606
mp 2647 52604 52607
intro 52608
mp 2719 52609 6095
mp 32010 6095 52610
intro 52611
gen 52612
mp 2721 6095 52613
intro 52614
dne 52615
mp 6475 6095 52616
intro 52617
gen 52618
mp 2724 6095 52619
intro 52620
dne 52621
mp 573 6095 52622
intro 52623
gen 52624
mp 2727 6095 52625
intro 52626
dne 52627
intro 52628
gen 52629
gen 52630
gen 52631
mp 2732 52575 52632
intro 52633
imp 1603 2507
= 2 17
imp 52636 89
all 52637
imp 52638 89
= 2509 245
imp 3171 2577
imp 52641 89
imp 52642 89
imp 52640 52643
imp 52644 89
imp 52645 89
all 52646
imp 52647 89
imp 52648 89
all 52649
imp 52650 89
imp 52651 89
all 52652
imp 52653 89
imp 52654 89
all 52655
imp 52656 89
imp 52639 52657
imp 52658 89
imp 52635 52659
imp 52660 89
* 55 51
= 52662 1
= 34956 5
+ 0 17
= 52665 17
= 52662 5
= 416 0
imp 52668 89
all 52669
imp 52670 89
imp 52671 2507
= 2509 417
imp 2293 2577
imp 52674 89
imp 52675 89
imp 52673 52676
imp 52677 89
imp 52678 89
all 52679
imp 52680 89
imp 52681 89
all 52682
imp 52683 89
imp 52684 89
all 52685
imp 52686 89
imp 52687 89
all 52688
imp 52689 89
imp 44165 52690
imp 52691 89
imp 52672 52692
imp 52693 89
imp 52667 52694
imp 2146 52695
imp 1618 52696
imp 2184 52697
imp 52666 52698
= 2509 117
= 244 0
imp 52701 89
all 52702
imp 52703 89
imp 52704 2507
= 2 132
imp 52706 89
all 52707
imp 52708 89
= 2509 424
imp 2409 2577
imp 52711 89
imp 52712 89
imp 52710 52713
imp 52714 89
imp 52715 89
all 52716
imp 52717 89
imp 52718 89
all 52719
imp 52720 89
imp 52721 89
all 52722
imp 52723 89
imp 52724 89
all 52725
imp 52726 89
imp 52709 52727
imp 52728 89
imp 52705 52729
imp 52730 89
imp 2570 52731
imp 752 52732
imp 2568 52733
imp 47039 52734
imp 52700 52735
all 52736
= 34951 132
= 17 51919
imp 52739 89
all 52740
imp 52741 89
imp 52742 89
imp 51918 52743
imp 52744 89
imp 52745 89
imp 2517 52746
imp 52747 89
imp 52748 89
imp 629 52749
imp 52750 89
imp 52751 89
all 52752
imp 52753 89
imp 52754 89
all 52755
imp 52756 89
imp 2570 51503
imp 52757 52758
imp 2568 52759
imp 2544 52760
imp 52738 52761
all 52762
all 52763
imp 45382 2507
imp 5134 2577
imp 52766 89
imp 52767 89
imp 51509 52768
imp 52769 89
imp 52770 89
all 52771
imp 52772 89
imp 52773 89
all 52774
imp 52775 89
imp 52776 89
all 52777
imp 52778 89
imp 52779 89
all 52780
imp 52781 89
imp 51508 52782
imp 52783 89
imp 52765 52784
imp 52785 89
imp 2570 52786
imp 752 52787
imp 2568 52788
imp 3171 52789
imp 52640 52790
all 52791
all 52792
all 52793
imp 50786 2196
imp 2568 2232
imp 52796 89
imp 52797 89
imp 2226 52798
imp 52799 89
imp 52800 89
imp 50792 52801
imp 52802 89
imp 52803 89
all 52804
imp 52805 89
imp 52806 89
all 52807
imp 52808 89
imp 52809 89
all 52810
imp 52811 89
imp 52812 89
all 52813
imp 52814 89
imp 50791 52815
imp 52816 89
imp 52795 52817
imp 52818 89
imp 2329 52819
imp 752 52820
imp 2568 52821
imp 2293 52822
imp 52673 52823
all 52824
all 52825
all 52826
all 52827
spec 47221 0 47222
spec 52828 51 52829
spec 52794 5 52830
spec 52764 1 52831
spec 52737 51 52832
spec 52699 1 52833
spec 3 5 6095
mp 52664 52834 52835
mp 2044 52836 6095
mp 1618 52837 6095
mp 2044 52838 6095
* 379 51
= 52840 1
= 52840 52
refl 52662
law 52843
subst 52842 55 1 18273 52844
subst 52841 52 1 47236 52845
mp 52663 52839 52846
mp 52661 6095 52847
intro 52848
gen 52849
mp 2083 46986 52850
intro 52851
dne 52852
gen 52853
mp 2599 52634 52854
intro 52855
spec 186 417 6095
= 1163 5
imp 52858 89
all 52859
imp 52860 89
= 1157 5
imp 52862 89
all 52863
imp 52864 89
imp 52861 52865
imp 1161 52866
= 2970 17
imp 52868 89
all 52869
imp 52870 89
= 2970 5
imp 52872 89
all 52873
imp 52874 89
imp 113 52875
imp 52871 52876
all 52877
spec 130 523 6095
spec 52878 245 52879
spec 52867 417 52880
mp 2195 52881 6095
spec 2199 117 6095
mp 2258 52883 6095
intro 52884
mp 2201 52882 52885
mp 47157 52857 52886
intro 52887
dne 52888
intro 52889
mp 2197 6095 52890
+ 399 417
= 52892 406
imp 48127 21071
imp 52894 89
imp 52895 89
imp 5158 52896
imp 52897 89
imp 52898 89
imp 5134 52899
imp 52900 89
imp 52901 89
imp 52893 52902
imp 52903 89
imp 52904 89
all 52905
imp 52906 89
imp 52907 89
all 52908
imp 52909 89
imp 52910 89
all 52911
imp 52912 89
spec 2250 117 6095
= 30410 399
= 2191 1331
imp 52916 89
all 52917
imp 52918 89
+ 1336 424
= 17 52920
imp 52921 89
all 52922
imp 52923 89
imp 52924 89
imp 52919 52925
imp 52926 89
imp 52927 89
imp 2612 52928
imp 52929 89
imp 52930 89
imp 629 52931
imp 52932 89
imp 52933 89
all 52934
imp 52935 89
imp 52936 89
all 52937
imp 52938 89
imp 48500 89
imp 47275 52940
imp 52941 89
imp 52942 89
imp 3265 52943
imp 52944 89
imp 52945 89
imp 52939 52946
imp 52947 89
imp 52948 89
imp 52915 52949
imp 52950 89
imp 52951 89
all 52952
imp 52953 89
imp 52954 89
all 52955
imp 52956 89
spec 52911 17 6095
= 30141 424
= 524 863
imp 52960 89
all 52961
imp 52962 89
+ 868 417
= 17 52964
imp 52965 89
all 52966
imp 52967 89
imp 52968 89
imp 52963 52969
imp 52970 89
imp 52971 89
imp 2398 52972
imp 52973 89
imp 52974 89
imp 629 52975
imp 52976 89
imp 52977 89
all 52978
imp 52979 89
imp 52980 89
all 52981
imp 52982 89
imp 48456 89
imp 52757 52984
imp 52985 89
imp 52986 89
imp 2293 52987
imp 52988 89
imp 52989 89
imp 52983 52990
imp 52991 89
imp 52992 89
imp 52959 52993
imp 52994 89
imp 52995 89
all 52996
imp 52997 89
spec 52955 5 6095
spec 52996 1 6095
mp 2258 6095 6095
mp 2293 6095 6095
mp 2327 6095 6095
mp 752 6095 6095
mp 2329 53004 6095
intro 53005
mp 2349 53003 53006
intro 53007
mp 2352 53002 53008
intro 53009
mp 2355 53001 53010
intro 53011
mp 2358 53000 53012
intro 53013
mp 52998 52999 53014
intro 53015
mp 52957 52958 53016
intro 53017
mp 52913 52914 53018
intro 53019
intro 53020
mp 2253 52891 53021
intro 53022
intro 53023
intro 53024
intro 53025
intro 53026
intro 53027
gen 53028
gen 53029
gen 53030
gen 53031
gen 53032
gen 53033
gen 53034
mp 2506 52856 53035
intro 53036
imp 752 89
all 53038
spec 2084 17 6095
= 69 198
imp 53041 89
all 53042
spec 203 59 6095
= 0 59
spec 44741 59 44742
= 378 153
imp 53047 89
all 53048
imp 53049 89
imp 1631 53050
imp 1844 53051
spec 1638 5 6095
spec 53052 1 53053
imp 48073 1631
spec 2159 417 6095
spec 53055 5 53056
mp 2433 53057 6095
mp 1627 53054 53058
imp 52757 1631
spec 2159 117 6095
spec 53060 1 53061
mp 752 53062 6095
mp 1631 53059 53063
mp 1635 53046 53064
= 1 69
refl 59
law 53067
subst 53066 59 0 6095 53068
mp 53045 53065 53069
intro 53070
mp 90 53044 53071
= 417 245
* 417 198
* 245 198
= 53074 53075
* 424 198
= 53077 53074
= 424 417
imp 53078 53079
* 399 198
= 53081 226
imp 53082 28658
all 53083
spec 234 417 6095
spec 53084 245 53085
spec 53080 1 53086
= 29171 5285
* 424 1719
= 53089 1
* 1719 424
= 53091 1
= 29580 1
= 1 29399
subst 53094 29406 29555 29661 29659
subst 53093 29571 29555 29578 29584
subst 53093 29555 29406 53095 53096
= 46315 399
+ 399 245
= 53099 406
* 1640 417
= 53101 132
imp 47275 53102
imp 48455 53103
imp 48499 53104
imp 53100 53105
imp 48486 53106
+ 406 417
= 53108 845
= 1157 1213
imp 53110 89
all 53111
imp 53112 89
+ 1218 399
= 17 53114
imp 53115 89
all 53116
imp 53117 89
imp 53118 89
imp 53113 53119
imp 53120 89
imp 53121 89
imp 1211 53122
imp 53123 89
imp 53124 89
imp 629 53125
imp 53126 89
imp 53127 89
all 53128
imp 53129 89
imp 53130 89
all 53131
imp 53132 89
= 21069 245
imp 48127 53134
imp 718 53135
imp 53133 53136
imp 53109 53137
imp 48537 53138
all 53139
+ 845 424
= 53141 602
imp 48073 2228
imp 1238 53143
imp 1204 53144
imp 53142 53145
imp 48571 53146
all 53147
all 53148
imp 38888 21035
imp 38918 21042
imp 53151 89
imp 53152 89
imp 1024 53153
imp 53154 89
imp 53155 89
imp 38894 53156
imp 53157 89
imp 53158 89
all 53159
imp 53160 89
imp 53161 89
all 53162
imp 53163 89
imp 53164 89
all 53165
imp 53166 89
imp 53167 89
all 53168
imp 53169 89
imp 38893 53170
imp 53171 89
imp 53150 53172
imp 53173 89
imp 752 20974
imp 22658 53175
imp 3014 53176
imp 22634 53177
imp 53174 53178
all 53179
all 53180
all 53181
imp 17548 2196
imp 17580 2232
imp 53184 89
imp 53185 89
imp 7022 53186
imp 53187 89
imp 53188 89
imp 17556 53189
imp 53190 89
imp 53191 89
all 53192
imp 53193 89
imp 53194 89
all 53195
imp 53196 89
imp 53197 89
all 53198
imp 53199 89
imp 53200 89
all 53201
imp 53202 89
imp 17554 53203
imp 53204 89
imp 53183 53205
imp 53206 89
imp 22816 2330
imp 1462 53208
imp 22792 53209
imp 53207 53210
all 53211
all 53212
all 53213
all 53214
imp 7086 2196
imp 7125 2235
imp 53217 89
imp 53218 89
imp 7092 53219
imp 53220 89
imp 53221 89
all 53222
imp 53223 89
imp 53224 89
all 53225
imp 53226 89
imp 53227 89
all 53228
imp 53229 89
imp 53230 89
all 53231
imp 53232 89
imp 7091 53233
imp 53234 89
imp 53216 53235
imp 53236 89
= 2257 465
imp 686 2331
imp 53238 53239
imp 53237 53240
all 53241
all 53242
all 53243
all 53244
all 53245
spec 2340 399 6095
spec 53246 424 53247
spec 53215 245 53248
spec 53182 132 53249
spec 53149 117 53250
spec 53140 17 53251
spec 53107 5 53252
mp 48429 53253 6095
mp 53098 53254 6095
mp 48455 53255 6095
mp 2409 53256 6095
mp 3195 53257 6095
subst 29585 29579 117 53258 29583
subst 22307 29579 29406 53097 53259
imp 22628 24056
imp 22658 24063
imp 53262 89
imp 53263 89
imp 3014 53264
imp 53265 89
imp 53266 89
imp 22634 53267
imp 53268 89
imp 53269 89
all 53270
imp 53271 89
imp 53272 89
all 53273
imp 53274 89
imp 53275 89
all 53276
imp 53277 89
imp 53278 89
all 53279
imp 53280 89
imp 22633 53281
imp 53282 89
imp 53261 53283
imp 53284 89
imp 22785 43786
imp 22816 48513
imp 53287 89
imp 53288 89
imp 1462 53289
imp 53290 89
imp 53291 89
imp 22792 53292
imp 53293 89
imp 53294 89
all 53295
imp 53296 89
imp 53297 89
all 53298
imp 53299 89
imp 53300 89
all 53301
imp 53302 89
imp 53303 89
all 53304
imp 53305 89
imp 22791 53306
imp 53307 89
imp 53286 53308
imp 53309 89
* 1640 424
= 53311 132
imp 47275 53312
imp 48455 53313
imp 48499 53314
imp 53100 53315
imp 53310 53316
imp 23151 21003
imp 23183 21010
imp 53319 89
imp 53320 89
imp 686 53321
imp 53322 89
imp 53323 89
imp 23159 53324
imp 53325 89
imp 53326 89
all 53327
imp 53328 89
imp 53329 89
all 53330
imp 53331 89
imp 53332 89
all 53333
imp 53334 89
imp 53335 89
all 53336
imp 53337 89
imp 23157 53338
imp 53339 89
imp 53318 53340
imp 53341 89
= 2227 245
imp 48127 53343
imp 718 53344
imp 53133 53345
imp 53109 53346
imp 53342 53347
all 53348
imp 23329 21035
imp 23359 21042
imp 53351 89
imp 53352 89
imp 4265 53353
imp 53354 89
imp 53355 89
imp 23335 53356
imp 53357 89
imp 53358 89
all 53359
imp 53360 89
imp 53361 89
all 53362
imp 53363 89
imp 53364 89
all 53365
imp 53366 89
imp 53367 89
all 53368
imp 53369 89
imp 23334 53370
imp 53371 89
imp 53350 53372
imp 53373 89
imp 48073 20974
imp 1238 53375
imp 1204 53376
imp 53142 53377
imp 53374 53378
all 53379
all 53380
imp 38888 21128
imp 38918 21135
imp 53383 89
imp 53384 89
imp 1024 53385
imp 53386 89
imp 53387 89
imp 38894 53388
imp 53389 89
imp 53390 89
all 53391
imp 53392 89
imp 53393 89
all 53394
imp 53395 89
imp 53396 89
all 53397
imp 53398 89
imp 53399 89
all 53400
imp 53401 89
imp 38893 53402
imp 53403 89
imp 53382 53404
imp 53405 89
imp 752 24059
imp 22658 53407
imp 3014 53408
imp 22634 53409
imp 53406 53410
all 53411
all 53412
all 53413
spec 53215 417 53248
spec 53414 132 53415
spec 53381 117 53416
spec 53349 17 53417
spec 53317 5 53418
mp 53285 53419 6095
mp 53098 53420 6095
mp 48455 53421 6095
mp 2409 53422 6095
mp 3195 53423 6095
subst 53092 117 29406 53260 53424
= 1 53091
* 20296 417
spec 29574 417 29577
= 53091 20969
refl 50033
law 53430
subst 53429 69 20296 20313 53431
subst 53092 53427 49962 53428 53432
subst 53426 50033 49962 53433 53431
* 417 20296
* 424 5368
= 53436 1
* 5 21577
* 17 4848
= 53439 70
refl 53438
law 53441
subst 53440 21577 20345 48225 53442
* 29450 17
spec 49572 17 49573
* 5283 17
* 29282 117
= 53447 13126
refl 53446
law 53449
subst 53448 5283 29450 49686 53450
= 1 53447
spec 49823 17 49824
subst 53452 53446 53435 53453 53450
subst 53437 53446 53444 53451 53454
subst 53437 53444 53438 53445 53455
subst 53437 53438 49962 53443 53456
= 53089 29171
* 417 69
refl 53459
law 53460
subst 53458 69 20296 20313 53461
subst 53090 53435 49962 53457 53462
subst 53090 49962 50033 53434 53463
subst 53090 50033 29406 53425 53464
subst 53088 69 198 6095 53465
mp 53076 53087 53466
mp 53073 6095 53467
intro 53468
gen 53469
mp 53043 53072 53470
intro 53471
dne 53472
mp 23600 6095 53473
intro 53474
gen 53475
mp 53039 53040 53476
intro 53477
dne 53478
mp 23599 6095 53479
intro 53480
gen 53481
mp 47277 47278 53482
intro 53483
dne 53484
mp 23129 6095 53485
intro 53486
gen 53487
mp 47277 47278 53488
intro 53489
dne 53490
mp 37 6095 53491
intro 53492
gen 53493
mp 2388 46209 53494
intro 53495
dne 53496
mp 109 6095 53497
intro 53498
spec 46905 1 46906
mp 2383 53500 6095
mp 2488 53501 6095
subst 6844 1 0 53502 6852
subst 3813 0 1 53503 46909
mp 109 6095 53504
intro 53505
mp 46193 53499 53506
intro 53507
dne 53508
intro 53509
intro 53510
gen 53511
gen 53512
gen 53513
gen 53514
mp 2494 53037 53515
intro 53516
mp 2346 6095 6095
intro 53518
intro 53519
mp 2373 6095 53520
intro 53521
dne 53522
mp 2345 53523 6095
intro 53524
intro 53525
gen 53526
gen 53527
gen 53528
mp 2379 53517 53529
intro 53530
mp 2253 6095 6095
intro 53532
intro 53533
mp 2255 6095 53534
intro 53535
dne 53536
mp 2201 53537 52885
= 29579 117
= 29580 132
* 3797 424
= 53541 245
* 27035 399
= 53543 417
* 3872 406
= 53545 1
= 2970 1213
imp 53547 89
all 53548
imp 53549 89
+ 1218 406
= 17 53551
imp 53552 89
all 53553
imp 53554 89
imp 53555 89
imp 53550 53556
imp 53557 89
imp 53558 89
imp 1211 53559
imp 53560 89
imp 53561 89
imp 629 53562
imp 53563 89
imp 53564 89
all 53565
imp 53566 89
imp 53567 89
all 53568
imp 53569 89
= 1417 1179
imp 53571 89
all 53572
imp 53573 89
+ 1184 845
= 17 53575
imp 53576 89
all 53577
imp 53578 89
imp 53579 89
imp 53574 53580
imp 53581 89
imp 53582 89
imp 1176 53583
imp 53584 89
imp 53585 89
imp 629 53586
imp 53587 89
imp 53588 89
all 53589
imp 53590 89
imp 53591 89
all 53592
imp 53593 89
imp 18895 89
imp 1176 53595
imp 53596 89
imp 53597 89
imp 629 53598
imp 53599 89
imp 53600 89
all 53601
imp 53602 89
imp 53603 89
all 53604
imp 53605 89
imp 53606 20546
imp 53594 53607
imp 18961 89
imp 2987 53609
imp 53610 89
imp 53611 89
imp 629 53612
imp 53613 89
imp 53614 89
all 53615
imp 53616 89
imp 53617 89
all 53618
imp 53619 89
imp 53620 109
imp 22816 53621
all 53622
spec 2188 845 6095
spec 53623 417 53624
spec 53608 17 53625
mp 53570 53626 6095
mp 2226 53627 6095
subst 18170 417 17 53628 18172
* 29448 406
= 53630 117
= 1157 693
imp 53632 89
all 53633
imp 53634 89
+ 698 399
= 17 53636
imp 53637 89
all 53638
imp 53639 89
imp 53640 89
imp 53635 53641
imp 53642 89
imp 53643 89
imp 689 53644
imp 53645 89
imp 53646 89
imp 629 53647
imp 53648 89
imp 53649 89
all 53650
imp 53651 89
imp 53652 89
all 53653
imp 53654 89
imp 18808 89
imp 1211 53656
imp 53657 89
imp 53658 89
imp 629 53659
imp 53660 89
imp 53661 89
all 53662
imp 53663 89
imp 53664 89
all 53665
imp 53666 89
imp 53667 10232
imp 53570 53668
imp 53606 109
imp 22658 53670
all 53671
spec 2188 406 6095
spec 53672 245 53673
spec 53669 5 53674
mp 53655 53675 6095
mp 718 53676 6095
subst 28391 245 5 53677 29060
* 70 406
= 53679 117
imp 23641 89
imp 2398 53681
imp 53682 89
imp 53683 89
imp 629 53684
imp 53685 89
imp 53686 89
all 53687
imp 53688 89
imp 53689 89
all 53690
imp 53691 89
= 1157 1331
imp 53693 89
all 53694
imp 53695 89
+ 1336 399
= 17 53697
imp 53698 89
all 53699
imp 53700 89
imp 53701 89
imp 53696 53702
imp 53703 89
imp 53704 89
imp 2612 53705
imp 53706 89
imp 53707 89
imp 629 53708
imp 53709 89
imp 53710 89
all 53711
imp 53712 89
imp 53713 89
all 53714
imp 53715 89
imp 48031 14599
imp 53716 53717
= 416 693
imp 53719 89
all 53720
imp 53721 89
+ 698 117
= 17 53723
imp 53724 89
all 53725
imp 53726 89
imp 53727 89
imp 53722 53728
imp 53729 89
imp 53730 89
imp 689 53731
imp 53732 89
imp 53733 89
imp 629 53734
imp 53735 89
imp 53736 89
all 53737
imp 53738 89
imp 53739 89
all 53740
imp 53741 89
imp 53742 109
imp 718 53743
all 53744
spec 2188 424 6095
spec 53745 132 53746
spec 53718 1 53747
mp 53692 53748 6095
imp 1862 654
all 53750
all 53751
s 44500
= 244 53753
imp 53754 89
all 53755
imp 53756 89
* 1 53753
+ 53758 132
= 17 53759
imp 53760 89
all 53761
imp 53762 89
imp 53763 89
imp 53757 53764
imp 53765 89
imp 53766 89
imp 53752 53767
imp 53768 89
imp 53769 89
imp 629 53770
imp 53771 89
imp 53772 89
all 53773
imp 53774 89
imp 53775 89
all 53776
imp 53777 89
+ 406 424
= 616 53779
+ 1 399
= 13044 53781
= 132 399
imp 53782 53783
spec 44585 424 44586
spec 53784 406 53785
+ 845 132
= 53787 1
+ 845 399
= 1 53789
refl 53779
law 53791
subst 53790 53779 845 6095 53792
subst 53788 845 53779 53793 6095
mp 53780 53786 53794
subst 53778 117 424 53795 6095
mp 48073 53749 53796
subst 23602 132 1 53797 23604
subst 53680 1 132 53798 6095
subst 53631 5 245 53678 53799
subst 53546 17 417 53629 53800
intro 53801
mp 2228 6095 6095
intro 53803
intro 53804
mp 2230 6095 53805
intro 53806
dne 53807
mp 2228 53802 53808
intro 53809
intro 53004
intro 53811
mp 2230 6095 53812
intro 53813
dne 53814
mp 752 53810 53815
intro 53816
mp 2231 6095 6095
intro 53818
intro 53819
mp 2233 6095 53820
intro 53821
dne 53822
mp 2231 53817 53823
intro 53824
mp 718 6095 6095
intro 53826
intro 53827
mp 2233 6095 53828
intro 53829
dne 53830
mp 718 53825 53831
intro 53832
mp 2234 6095 6095
intro 53834
intro 53835
mp 2236 6095 53836
intro 53837
dne 53838
mp 2234 53833 53839
intro 53840
mp 2226 6095 6095
intro 53842
intro 53843
mp 2236 6095 53844
intro 53845
dne 53846
mp 2226 53841 53847
intro 53848
mp 2237 6095 6095
intro 53850
intro 53851
mp 2239 6095 53852
intro 53853
dne 53854
mp 2237 53849 53855
intro 53856
mp 2202 6095 6095
intro 53858
intro 53859
mp 2239 6095 53860
intro 53861
dne 53862
mp 2202 53857 53863
intro 53864
mp 2240 53865 6095
mp 53544 6095 53866
intro 53867
gen 53868
mp 2242 6095 53869
intro 53870
dne 53871
mp 53542 6095 53872
intro 53873
gen 53874
mp 2245 6095 53875
intro 53876
dne 53877
mp 53540 6095 53878
intro 53879
gen 53880
mp 2248 6095 53881
intro 53882
dne 53883
mp 53539 6095 53884
intro 53885
gen 53886
mp 2251 53538 53887
intro 53888
dne 53889
intro 53890
intro 53891
intro 53892
intro 53893
intro 53894
gen 53895
gen 53896
gen 53897
gen 53898
gen 53899
gen 53900
gen 53901
mp 2341 53531 53902
intro 53903
= 174 2190
imp 53905 89
all 53906
imp 53907 89
imp 53908 654
all 53909
all 53910
imp 22452 89
imp 53911 53912
imp 53913 89
imp 53914 89
imp 629 53915
imp 53916 89
imp 53917 89
all 53918
imp 53919 89
imp 53920 89
all 53921
imp 53922 89
imp 22475 89
imp 53911 53924
imp 53925 89
imp 53926 89
imp 629 53927
imp 53928 89
imp 53929 89
all 53930
imp 53931 89
imp 53932 89
all 53933
imp 53934 89
imp 53935 109
imp 53923 53936
all 53937
all 53938
imp 2188 53939
all 53940
imp 2097 109
imp 2568 53942
all 53943
all 53944
ind 2188
spec 2099 1 6095
mp 2097 53947 6095
subst 6844 1 51 53948 6852
spec 2099 5 6095
mp 2568 53950 6095
subst 3813 51 1 53949 53951
intro 53952
intro 53953
gen 53954
gen 53955
mp 53945 53946 53956
= 17 271
imp 53958 89
imp 752 53959
imp 53960 89
imp 53961 89
all 53962
= 174 1156
imp 53964 89
all 53965
imp 53966 89
imp 53967 654
all 53968
all 53969
imp 15698 89
imp 53970 53971
imp 53972 89
imp 53973 89
imp 629 53974
imp 53975 89
imp 53976 89
all 53977
imp 53978 89
imp 53979 89
all 53980
imp 53981 89
= 5 254
imp 53983 89
imp 52757 53984
imp 53985 89
imp 53986 89
all 53987
imp 53988 89
imp 53982 53989
spec 2156 17 6095
spec 53990 5 53991
mp 53923 53992 6095
= 17 254
imp 53994 89
imp 52757 53995
imp 53996 89
imp 53997 89
all 53998
imp 5773 89
imp 53970 54000
imp 54001 89
imp 54002 89
imp 629 54003
imp 54004 89
imp 54005 89
all 54006
imp 54007 89
imp 54008 89
all 54009
imp 54010 89
imp 38162 654
all 54012
all 54013
= 416 4752
imp 54015 89
all 54016
imp 54017 89
+ 4757 117
= 17 54019
imp 54020 89
all 54021
imp 54022 89
imp 54023 89
imp 54018 54024
imp 54025 89
imp 54026 89
imp 54014 54027
imp 54028 89
imp 54029 89
imp 629 54030
imp 54031 89
imp 54032 89
all 54033
imp 54034 89
imp 54035 89
all 54036
imp 54037 89
= 5 47367
imp 54039 89
imp 47275 54040
imp 54041 89
imp 54042 89
all 54043
imp 54044 89
imp 54038 54045
spec 2156 117 6095
spec 54046 5 54047
mp 54011 54048 6095
= 48177 1
mp 53994 6095 6095
intro 54051
intro 54052
mp 53996 6095 54053
intro 54054
dne 54055
subst 3699 17 254 54056 6945
= 48177 47367
imp 47275 3813
imp 3171 54059
imp 48127 109
imp 2433 54061
all 54062
spec 54063 5 6095
spec 54060 1 54064
= 117 251
imp 54066 89
imp 3195 54067
mp 3195 6095 6095
intro 54069
intro 54070
mp 54068 6095 54071
intro 54072
dne 54073
mp 3195 54065 54074
mp 52757 6095 6095
intro 54076
intro 54077
mp 53996 6095 54078
intro 54079
dne 54080
mp 52757 54075 54081
refl 251
law 54083
subst 54058 5 1 54082 54084
subst 54050 254 17 54057 54085
mp 54066 6095 6095
intro 54087
intro 54088
mp 54068 6095 54089
intro 54090
dne 54091
subst 22307 251 17 54086 54092
mp 23129 6095 54093
intro 54094
gen 54095
mp 53999 54049 54096
intro 54097
dne 54098
mp 37 6095 54099
intro 54100
gen 54101
mp 53963 53993 54102
intro 54103
dne 54104
intro 54105
intro 54106
gen 54107
gen 54108
intro 54109
gen 54110
mp 53941 53957 54111
mp 2189 53904 54112
intro 54113
imp 2112 1631
all 54115
imp 2159 54116
all 54117
imp 2097 1631
all 54119
ind 2159
spec 1622 0 6095
subst 1631 51 1 53949 54122
intro 54123
gen 54124
mp 54120 54121 54125
= 5 271
imp 54127 89
imp 752 54128
imp 54129 89
imp 54130 89
all 54131
imp 54132 89
imp 53935 54133
spec 2156 5 6095
spec 54134 1 54135
mp 2112 54136 6095
subst 3718 5 2147 6095 6659
= 378 251
imp 54139 89
all 54140
imp 54141 89
imp 1631 54142
imp 44427 54143
spec 1638 173 6095
spec 54144 1 54145
spec 1622 17 6095
mp 44423 54146 54147
imp 752 1631
spec 54149 1 6095
mp 2146 54150 6095
mp 1631 54148 54151
subst 1631 2147 5 54138 54152
intro 54153
mp 2148 6095 6095
intro 54155
intro 54156
mp 2150 6095 54157
intro 54158
dne 54159
mp 2148 54154 54160
intro 54161
mp 2146 6095 6095
intro 54163
intro 54164
mp 2150 6095 54165
intro 54166
dne 54167
mp 2146 54162 54168
intro 54169
mp 2151 54170 6095
mp 1627 6095 54171
intro 54172
gen 54173
mp 2153 54137 54174
intro 54175
dne 54176
intro 54177
gen 54178
intro 54179
gen 54180
mp 54118 54126 54181
mp 2160 54114 54182
intro 54183
imp 53963 89
= 117 254
imp 54186 89
imp 52757 54187
imp 54188 89
imp 54189 89
all 54190
imp 54191 89
s 48177
= 7 54193
imp 54194 89
all 54195
imp 54196 89
* 1 54193
+ 54198 5
= 117 54199
imp 54200 89
all 54201
imp 54202 89
imp 54203 89
imp 54197 54204
imp 54205 89
imp 54206 89
all 54207
= 245 305
imp 54209 89
all 54210
imp 54211 89
imp 54212 89
imp 303 54213
imp 54214 89
imp 54215 89
all 54216
imp 54217 89
all 54218
spec 1706 5 6095
spec 54219 1 54220
spec 1704 117 54221
= 132 47367
imp 54223 89
imp 47275 54224
imp 54225 89
imp 54226 89
all 54227
imp 54228 89
spec 54227 1 6095
= 132 622
imp 54231 89
all 54232
imp 54233 89
imp 54234 89
imp 621 54235
imp 54236 89
= 417 646
imp 54238 89
all 54239
imp 54240 89
imp 54241 89
imp 644 54242
imp 54243 89
imp 35572 54244
imp 722 54245
all 54246
all 54247
= 174 727
imp 54249 89
all 54250
imp 54251 89
+ 732 17
= 132 54253
imp 54254 89
all 54255
imp 54256 89
imp 54257 89
imp 54252 54258
imp 54259 89
imp 54260 89
imp 54248 54261
imp 54262 89
imp 54263 89
imp 54237 54264
imp 54265 89
imp 54266 89
all 54267
imp 54268 89
spec 52755 17 6095
= 362 38343
imp 54271 89
all 54272
imp 54273 89
+ 38348 51
= 117 54275
imp 54276 89
all 54277
imp 54278 89
imp 54279 89
imp 54274 54280
imp 54281 89
* 638 132
s 54283
= 637 54284
imp 54285 89
all 54286
imp 54287 89
* 1 54284
+ 54289 635
= 245 54290
imp 54291 89
all 54292
imp 54293 89
imp 54294 89
imp 54288 54295
imp 54296 89
imp 2019 54297
imp 2116 54298
all 54299
all 54300
imp 54301 54207
imp 54302 89
imp 54303 89
imp 54282 54304
imp 54305 89
spec 54267 5 6095
mp 54282 6095 6095
= 7 1750
imp 54309 89
all 54310
imp 54311 89
+ 38848 5
= 417 54313
imp 54314 89
all 54315
imp 54316 89
imp 54317 89
imp 54312 54318
imp 54319 89
+ 53753 1
= 54321 38858
imp 54322 89
all 54323
imp 54324 89
+ 38863 44500
= 417 54326
imp 54327 89
all 54328
imp 54329 89
imp 54330 89
imp 54325 54331
imp 54332 89
imp 54320 54333
imp 30324 54334
* 638 417
s 54336
= 637 54337
imp 54338 89
all 54339
imp 54340 89
* 1 54337
+ 54342 635
= 424 54343
imp 54344 89
all 54345
imp 54346 89
imp 54347 89
imp 54341 54348
imp 54349 89
imp 1877 54350
imp 38162 54351
all 54352
spec 54353 5 6095
spec 54335 1 54354
imp 52006 34090
imp 4832 54356
spec 34103 417 34104
spec 54357 523 54358
mp 2116 54359 6095
mp 52002 54360 52012
mp 53908 54355 54361
mp 2019 54362 6095
intro 54363
intro 54364
gen 54365
gen 54366
mp 54301 6095 54367
mp 54206 54368 6095
intro 54369
mp 54303 54308 54370
intro 54371
mp 54306 54307 54372
intro 54373
mp 54269 54270 54374
intro 54375
mp 52757 6095 54376
+ 2121 1
* 434 17
s 54379
= 54378 54380
imp 54381 89
all 54382
imp 54383 89
* 1 54380
+ 54385 2120
= 117 54386
imp 54387 89
all 54388
imp 54389 89
imp 54390 89
imp 54384 54391
imp 54392 89
= 244 54380
imp 54394 89
all 54395
imp 54396 89
+ 54385 132
= 117 54398
imp 54399 89
all 54400
imp 54401 89
imp 54402 89
imp 54397 54403
imp 54404 89
= 7 51838
imp 54406 89
all 54407
imp 54408 89
+ 51843 5
= 132 54410
imp 54411 89
all 54412
imp 54413 89
imp 54414 89
imp 54409 54415
imp 54416 89
imp 54417 22307
imp 52038 54418
= 174 52040
imp 54420 89
all 54421
imp 54422 89
+ 52045 17
= 245 54424
imp 54425 89
all 54426
imp 54427 89
imp 54428 89
imp 54423 54429
imp 54430 89
imp 52065 109
imp 54431 54432
all 54433
imp 54320 109
imp 38856 54435
all 54436
all 54437
= 424 334
imp 54439 89
all 54440
imp 54441 89
imp 54442 89
imp 332 54443
imp 54444 89
= 424 346
imp 54446 89
all 54447
imp 54448 89
imp 54449 89
imp 345 54450
imp 54451 89
imp 54452 109
imp 54445 54453
all 54454
all 54455
all 54456
spec 359 17 6095
spec 54457 5 54458
spec 54438 243 54459
spec 54434 117 54460
spec 54419 254 54461
mp 54405 54462 6095
= 394 246
imp 54464 89
all 54465
imp 54466 89
= 524 523
imp 54468 89
all 54469
imp 54470 89
= 7 51823
imp 54472 89
all 54473
imp 54474 89
+ 51828 5
= 132 54476
imp 54477 89
all 54478
imp 54479 89
imp 54480 89
imp 54475 54481
imp 54482 89
+ 727 1
= 54484 51838
imp 54485 89
all 54486
imp 54487 89
+ 51843 726
= 132 54489
imp 54490 89
all 54491
imp 54492 89
imp 54493 89
imp 54488 54494
imp 54495 89
imp 54483 54496
imp 54471 54497
imp 53908 54298
all 54499
spec 54500 132 6095
spec 54498 1 54501
spec 97 243 6095
mp 54467 54502 54503
mp 54206 54504 6095
mp 54393 54463 54505
mp 54186 54377 54506
intro 54507
mp 54189 54230 54508
intro 54509
mp 54229 6095 54510
intro 54511
gen 54512
mp 54208 54222 54513
intro 54514
dne 54515
intro 54516
mp 2102 6095 52196
intro 54518
dne 54519
mp 597 54517 54520
intro 54521
mp 2051 6095 6095
intro 54523
intro 54524
mp 2102 6095 54525
intro 54526
dne 54527
mp 2051 54522 54528
intro 54529
mp 2103 6095 6095
intro 54531
intro 54532
mp 2105 6095 54533
intro 54534
dne 54535
mp 2103 54530 54536
intro 54537
mp 629 6095 6095
intro 54539
intro 54540
mp 2105 6095 54541
intro 54542
dne 54543
mp 629 54538 54544
intro 54545
mp 2106 54546 6095
mp 54192 6095 54547
intro 54548
gen 54549
mp 2108 6095 54550
intro 54551
dne 54552
mp 54185 6095 54553
intro 54554
gen 54555
mp 2111 6095 54556
intro 54557
dne 54558
intro 54559
gen 54560
gen 54561
mp 2157 54184 54562
intro 54563
spec 51715 51 51758
mp 1412 54565 6095
mp 629 54566 6095
intro 54567
mp 2087 6095 51773
intro 54569
dne 54570
mp 1412 54568 54571
intro 54572
mp 1606 6095 6095
intro 54574
intro 54575
mp 2087 6095 54576
intro 54577
dne 54578
mp 1606 54573 54579
intro 54580
mp 2088 6095 6095
intro 54582
intro 54583
mp 2090 6095 54584
intro 54585
dne 54586
mp 2088 54581 54587
intro 54588
mp 2090 6095 54541
intro 54590
dne 54591
mp 629 54589 54592
intro 54593
mp 2091 54594 6095
mp 6475 6095 54595
intro 54596
gen 54597
mp 2093 6095 54598
intro 54599
dne 54600
mp 573 6095 54601
intro 54602
gen 54603
mp 2096 6095 54604
intro 54605
dne 54606
intro 54607
gen 54608
mp 2100 54564 54609
intro 54610
imp 2112 89
all 54612
imp 54613 89
imp 2084 54614
all 54615
imp 2097 89
all 54617
imp 54618 89
ind 2084
spec 54617 51 6095
mp 1618 54621 6095
intro 54622
mp 54619 54620 54623
imp 53935 89
all 54625
imp 54626 89
spec 54625 58 6095
* 246 117
s 54629
+ 54630 1
= 54631 4498
imp 54632 89
all 54633
imp 54634 89
+ 4503 54629
= 17 54636
imp 54637 89
all 54638
imp 54639 89
imp 54640 89
imp 54635 54641
imp 54642 89
imp 54643 89
imp 53911 54644
imp 54645 89
imp 54646 89
imp 629 54647
imp 54648 89
imp 54649 89
all 54650
imp 54651 89
imp 54652 89
all 54653
imp 54654 89
imp 2146 54655
spec 2080 5 6095
spec 54656 1 54657
mp 2044 54658 6095
mp 2078 54628 54659
intro 54660
mp 54627 6095 54661
intro 54662
gen 54663
mp 2083 6095 54664
intro 54665
dne 54666
intro 54667
gen 54668
mp 54616 54624 54669
mp 2085 54611 54670
intro 54671
* 246 132
s 54673
+ 54674 1
= 54675 4498
imp 54676 89
all 54677
imp 54678 89
+ 4503 54673
= 17 54680
imp 54681 89
all 54682
imp 54683 89
imp 54684 89
imp 54679 54685
imp 54686 89
imp 54687 89
imp 53911 54688
imp 54689 89
imp 54690 89
imp 629 54691
imp 54692 89
imp 54693 89
all 54694
imp 54695 89
imp 54696 89
all 54697
imp 54698 89
* 523 245
s 54700
+ 54701 1
= 54702 5645
imp 54703 89
all 54704
imp 54705 89
+ 5650 54700
= 17 54707
imp 54708 89
all 54709
imp 54710 89
imp 54711 89
imp 54706 54712
imp 54713 89
imp 54714 89
imp 53970 54715
imp 54716 89
imp 54717 89
imp 629 54718
imp 54719 89
imp 54720 89
all 54721
imp 54722 89
imp 54723 89
all 54724
imp 54725 89
imp 53967 38163
all 54727
all 54728
imp 54729 89
imp 54714 54730
imp 54731 89
imp 54732 89
all 54733
imp 54734 89
imp 54735 89
all 54736
imp 38162 38179
all 54738
all 54739
imp 54740 89
imp 54026 54741
imp 54742 89
imp 54743 89
all 54744
imp 54745 89
imp 54746 89
all 54747
imp 54748 89
* 266 17
spec 1986 266 38215
spec 54749 54750 54751
* 2190 417
s 54753
+ 54754 1
= 54755 4752
imp 54756 89
all 54757
imp 54758 89
+ 4757 54753
= 17 54760
imp 54761 89
all 54762
imp 54763 89
imp 54764 89
imp 54759 54765
imp 54766 89
imp 54767 89
imp 54014 54768
imp 54769 89
imp 54770 89
imp 629 54771
imp 54772 89
imp 54773 89
all 54774
imp 54775 89
imp 54776 89
all 54777
imp 54778 89
* 1156 424
s 54780
+ 54781 1
= 54782 6961
imp 54783 89
all 54784
imp 54785 89
+ 6966 54780
= 17 54787
imp 54788 89
all 54789
imp 54790 89
imp 54791 89
imp 54786 54792
imp 54793 89
imp 54794 89
imp 46113 54795
imp 54796 89
imp 54797 89
imp 629 54798
imp 54799 89
imp 54800 89
all 54801
imp 54802 89
imp 54803 89
all 54804
imp 54805 89
= 117 622
imp 54807 89
all 54808
imp 54809 89
imp 54810 89
imp 621 54811
imp 54812 89
= 245 646
imp 54814 89
all 54815
imp 54816 89
imp 54817 89
imp 644 54818
imp 54819 89
imp 54215 54820
imp 38162 54821
all 54822
all 54823
= 117 54760
imp 54825 89
all 54826
imp 54827 89
imp 54828 89
imp 54759 54829
imp 54830 89
imp 54831 89
imp 54824 54832
imp 54833 89
imp 54834 89
imp 54813 54835
imp 54836 89
imp 54837 89
all 54838
imp 54839 89
spec 54804 5 6095
spec 54838 1 6095
imp 37665 38357
spec 54728 0 6095
spec 54843 51 54844
spec 1622 245 6095
mp 37599 54845 54846
mp 377 54847 6095
mp 629 6095 54848
= 5 424
imp 54850 89
* 638 245
s 54852
= 637 54853
imp 54854 89
all 54855
imp 54856 89
* 1 54853
+ 54858 635
= 417 54859
imp 54860 89
all 54861
imp 54862 89
imp 54863 89
imp 54857 54864
imp 54865 89
= 46100 1156
imp 54867 89
all 54868
imp 54869 89
= 38726 2266
imp 54871 89
all 54872
imp 54873 89
= 7 38383
imp 54875 89
all 54876
imp 54877 89
+ 38388 5
= 424 54879
imp 54880 89
all 54881
imp 54882 89
imp 54883 89
imp 54878 54884
imp 54885 89
= 7 921
imp 54887 89
all 54888
imp 54889 89
+ 926 5
= 245 54891
imp 54892 89
all 54893
imp 54894 89
imp 54895 89
imp 54890 54896
imp 54897 89
imp 54886 54898
imp 54874 54899
imp 1972 35502
imp 38178 54901
all 54902
spec 54903 6 6095
spec 54900 58 54904
= 38726 6
imp 54906 89
all 54907
imp 54908 89
imp 34090 54909
spec 180 6 6095
spec 54910 424 54911
mp 722 54912 6095
mp 54870 54905 54913
= 54321 38383
imp 54915 89
all 54916
imp 54917 89
+ 38388 44500
= 424 54919
imp 54920 89
all 54921
imp 54922 89
imp 54923 89
imp 54918 54924
imp 54925 89
imp 52109 54926
imp 4998 54927
* 638 424
s 54929
= 637 54930
imp 54931 89
all 54932
imp 54933 89
* 1 54930
+ 54935 635
= 399 54936
imp 54937 89
all 54938
imp 54939 89
imp 54940 89
imp 54934 54941
imp 54942 89
imp 1972 54943
imp 2297 54944
all 54945
spec 54946 5 6095
spec 54928 1 54947
mp 722 54948 6095
all 54903
imp 3482 2005
all 54951
all 54952
= 416 2266
imp 54954 89
all 54955
imp 54956 89
imp 353 52109
imp 54957 54958
imp 54953 54959
imp 41236 1972
imp 3304 54961
all 54962
all 54963
imp 35502 1972
imp 38178 54965
imp 54964 54966
all 54967
imp 42257 2004
imp 1862 54969
all 54970
all 54971
imp 1877 2004
imp 2012 54973
imp 54972 54974
all 54975
all 54976
= 845 1870
imp 54978 89
all 54979
imp 54980 89
imp 54981 89
imp 1868 54982
imp 54983 89
imp 42291 54984
imp 1862 54985
all 54986
all 54987
= 399 1918
imp 54989 89
all 54990
imp 54991 89
imp 54992 89
imp 1916 54993
imp 54994 89
imp 54995 41236
imp 2012 54996
imp 54988 54997
all 54998
all 54999
all 55000
imp 42356 1877
imp 1862 55002
all 55003
all 55004
imp 2019 42257
imp 2012 55006
imp 55005 55007
all 55008
all 55009
all 55010
all 55011
= 465 1997
imp 55013 89
all 55014
imp 55015 89
imp 55016 89
imp 1995 55017
imp 55018 89
imp 55019 1877
imp 1862 55020
all 55021
all 55022
= 690 1870
imp 55024 89
all 55025
imp 55026 89
imp 55027 89
imp 1868 55028
imp 55029 89
imp 2019 55030
imp 2012 55031
imp 55023 55032
all 55033
all 55034
all 55035
all 55036
all 55037
spec 2028 245 6095
spec 55038 132 55039
spec 55012 117 55040
spec 55001 17 55041
spec 54977 2190 55042
spec 54968 5 55043
spec 54960 1 55044
mp 54950 55045 6095
mp 53967 55046 6095
mp 312 55047 6095
mp 35502 54949 55048
mp 54866 54914 55049
intro 55050
imp 3814 34090
imp 126 55052
spec 215 5 6095
spec 55053 424 55054
= 416 6
imp 55056 89
all 55057
imp 55058 89
imp 55059 126
spec 1654 5 6095
spec 55060 424 55061
mp 53967 55062 6095
mp 22345 55055 55063
mp 54851 55064 6095
mp 722 55051 55065
mp 653 6095 55066
intro 55067
* 6 17
s 55069
+ 55070 1
* 42843 132
s 55072
= 55071 55073
imp 55074 89
all 55075
imp 55076 89
* 1 55073
+ 55078 55069
= 245 55079
imp 55080 89
all 55081
imp 55082 89
imp 55083 89
imp 55077 55084
imp 55085 89
subst 3718 5 424 6095 6659
+ 2268 1
* 3486 132
s 55089
= 55088 55090
imp 55091 89
all 55092
imp 55093 89
* 1 55090
+ 55095 2267
= 245 55096
imp 55097 89
all 55098
imp 55099 89
imp 55100 89
imp 55094 55101
imp 55102 89
= 7 47373
imp 55104 89
all 55105
imp 55106 89
* 1 47373
+ 55108 5
= 132 55109
imp 55110 89
all 55111
imp 55112 89
imp 55113 89
imp 55107 55114
imp 55115 89
= 2191 47373
imp 55117 89
all 55118
imp 55119 89
+ 55108 424
= 132 55121
imp 55122 89
all 55123
imp 55124 89
imp 55125 89
imp 55120 55126
imp 55127 89
= 1157 47400
imp 55129 89
all 55130
imp 55131 89
* 1 47400
+ 55133 399
= 245 55134
imp 55135 89
all 55136
imp 55137 89
imp 55138 89
imp 55132 55139
imp 55140 89
= 7 47400
imp 55142 89
all 55143
imp 55144 89
+ 55133 5
= 245 55146
imp 55147 89
all 55148
imp 55149 89
imp 55150 89
imp 55145 55151
imp 55152 89
imp 55153 20546
imp 55141 55154
= 174 47427
imp 55156 89
all 55157
imp 55158 89
* 1 47427
+ 55160 17
= 417 55161
imp 55162 89
all 55163
imp 55164 89
imp 55165 89
imp 55159 55166
imp 55167 89
= 7 47427
imp 55169 89
all 55170
imp 55171 89
+ 55160 5
= 417 55173
imp 55174 89
all 55175
imp 55176 89
imp 55177 89
imp 55172 55178
imp 55179 89
imp 55180 109
imp 55168 55181
all 55182
spec 52113 424 52127
spec 55183 417 55184
spec 55155 1 55185
* 1156 245
s 55187
= 2191 55188
imp 55189 89
all 55190
imp 55191 89
* 1 55188
+ 55193 424
= 417 55194
imp 55195 89
all 55196
imp 55197 89
imp 55198 89
imp 55192 55199
imp 55200 89
* 2266 417
s 55202
= 7 55203
imp 55204 89
all 55205
imp 55206 89
* 1 55203
+ 55208 5
= 424 55209
imp 55210 89
all 55211
imp 55212 89
imp 55213 89
imp 55207 55214
imp 55215 89
imp 55216 55153
imp 36557 55217
spec 54903 424 6095
spec 55218 417 55219
mp 39095 55220 39115
mp 55201 55221 6095
mp 55128 55186 55222
= 174 1791
imp 55224 89
all 55225
imp 55226 89
* 1 1791
+ 55228 17
= 245 55229
imp 55230 89
all 55231
imp 55232 89
imp 55233 89
imp 55227 55234
imp 55235 89
subst 55236 5 424 6095 6095
mp 55116 55223 55237
subst 55103 417 1 55238 6095
subst 55086 424 5 55087 55239
mp 653 6095 55240
intro 55241
mp 54851 55068 55242
intro 55243
dne 55244
intro 55245
intro 55246
gen 55247
gen 55248
mp 53970 6095 55249
mp 54714 55250 6095
intro 55251
mp 54717 54849 55252
intro 55253
mp 54720 54842 55254
intro 55255
mp 54840 54841 55256
intro 55257
intro 55258
mp 54729 6095 6095
intro 55260
intro 55261
mp 54731 6095 55262
intro 55263
dne 55264
mp 54729 55259 55265
intro 55266
mp 54714 6095 6095
intro 55268
intro 55269
mp 54731 6095 55270
intro 55271
dne 55272
mp 54714 55267 55273
intro 55274
mp 54732 55275 6095
mp 54806 6095 55276
intro 55277
gen 55278
mp 54734 6095 55279
intro 55280
dne 55281
mp 54779 6095 55282
intro 55283
gen 55284
mp 54737 54752 55285
intro 55286
dne 55287
intro 55288
mp 1953 6095 6095
intro 55290
intro 55291
mp 2034 6095 55292
intro 55293
dne 55294
mp 1953 55289 55295
intro 55296
mp 2032 6095 6095
intro 55298
intro 55299
mp 2034 6095 55300
intro 55301
dne 55302
mp 2032 55297 55303
intro 55304
mp 2035 6095 6095
intro 55306
intro 55307
mp 2037 6095 55308
intro 55309
dne 55310
mp 2035 55305 55311
intro 55312
mp 2037 6095 54541
intro 55314
dne 55315
mp 629 55313 55316
intro 55317
mp 2038 55318 6095
mp 54726 6095 55319
intro 55320
gen 55321
mp 2040 6095 55322
intro 55323
dne 55324
mp 54699 6095 55325
intro 55326
gen 55327
mp 2043 6095 55328
intro 55329
dne 55330
intro 55331
gen 55332
gen 55333
mp 2081 54672 55334
intro 55335
= 7 38409
imp 55337 89
all 55338
imp 55339 89
+ 38414 5
= 399 55341
imp 55342 89
all 55343
imp 55344 89
imp 55345 89
imp 55340 55346
imp 55347 89
imp 55348 89
all 55349
imp 2004 89
all 55351
imp 55352 89
= 845 305
imp 55354 89
all 55355
imp 55356 89
imp 55357 89
imp 303 55358
imp 55359 89
imp 55360 89
all 55361
imp 55362 89
all 55363
spec 1706 417 6095
spec 55364 245 55365
spec 55353 5 55366
* 243 399
s 55368
= 7 55369
imp 55370 89
all 55371
imp 55372 89
* 1 55369
+ 55374 5
= 406 55375
imp 55376 89
all 55377
imp 55378 89
imp 55379 89
imp 55373 55380
imp 55381 89
* 243 417
s 55383
= 174 55384
imp 55385 89
all 55386
imp 55387 89
* 1 55384
+ 55389 17
= 424 55390
imp 55391 89
all 55392
imp 55393 89
imp 55394 89
imp 55388 55395
imp 55396 89
= 7 55384
imp 55398 89
all 55399
imp 55400 89
+ 55389 5
= 424 55402
imp 55403 89
all 55404
imp 55405 89
imp 55406 89
imp 55401 55407
imp 55408 89
imp 55409 109
imp 55397 55410
* 246 424
s 55412
= 174 55413
imp 55414 89
all 55415
imp 55416 89
* 1 55413
+ 55418 17
= 399 55419
imp 55420 89
all 55421
imp 55422 89
imp 55423 89
imp 55417 55424
imp 55425 89
= 7 55413
imp 55427 89
all 55428
imp 55429 89
+ 55418 5
= 399 55431
imp 55432 89
all 55433
imp 55434 89
imp 55435 89
imp 55430 55436
imp 55437 89
imp 55438 109
imp 55426 55439
all 55440
* 266 399
s 55442
= 174 55443
imp 55444 89
all 55445
imp 55446 89
* 1 55443
+ 55448 17
= 406 55449
imp 55450 89
all 55451
imp 55452 89
imp 55453 89
imp 55447 55454
imp 55455 89
= 7 55443
imp 55457 89
all 55458
imp 55459 89
+ 55448 5
= 406 55461
imp 55462 89
all 55463
imp 55464 89
imp 55465 89
imp 55460 55466
imp 55467 89
imp 55468 109
imp 55456 55469
all 55470
all 55471
= 845 334
imp 55473 89
all 55474
imp 55475 89
imp 55476 89
imp 332 55477
imp 55478 89
= 845 346
imp 55480 89
all 55481
imp 55482 89
imp 55483 89
imp 345 55484
imp 55485 89
imp 55486 109
imp 55479 55487
all 55488
all 55489
all 55490
spec 359 245 6095
spec 55491 132 55492
spec 55472 17 55493
spec 55441 1 55494
spec 55411 5 55495
imp 55382 55409
imp 3298 55497
imp 1957 54961
all 55499
spec 55500 17 6095
spec 55498 1 55501
mp 3476 55502 6095
mp 55348 55503 6095
mp 54320 55496 55504
mp 38856 55505 6095
subst 55382 1 5 55506 6095
mp 38422 6095 55507
intro 55508
gen 55509
mp 55350 55367 55510
intro 55511
dne 55512
intro 55513
intro 55514
intro 55515
gen 55516
gen 55517
gen 55518
gen 55519
gen 55520
gen 55521
gen 55522
mp 2029 55336 55523
intro 55524
imp 1734 1670
imp 1631 55526
all 55527
= 34327 5
imp 55529 89
all 55530
imp 55531 89
imp 55532 89
imp 55528 55533
imp 55534 89
imp 55535 89
imp 1631 55536
imp 55537 89
imp 55538 89
all 55539
+ 2390 1
= 55541 5
imp 55542 89
all 55543
imp 55544 89
imp 55545 89
imp 1673 55546
imp 55547 89
imp 55548 89
imp 1631 55549
imp 55550 89
imp 55551 89
all 55552
imp 55553 89
spec 1683 118 6095
spec 55554 5 55555
imp 2116 41209
all 55557
all 55558
imp 55559 89
imp 2172 55560
imp 55561 89
imp 55562 89
all 55563
imp 55564 89
imp 55565 89
all 55566
imp 55567 89
imp 1972 1925
imp 1957 55569
all 55570
all 55571
imp 55572 89
all 55573
imp 46205 1670
imp 1631 55575
all 55576
imp 2004 1925
imp 2116 55578
all 55579
all 55580
imp 55581 89
all 55582
imp 55583 89
imp 42713 55584
imp 55577 55585
imp 1631 55586
imp 41236 1925
imp 1862 55588
all 55589
all 55590
imp 55591 89
all 55592
imp 55593 89
imp 52861 55594
imp 1673 55595
imp 1631 55596
all 55597
= 602 1870
imp 55599 89
all 55600
imp 55601 89
imp 55602 89
imp 1868 55603
imp 55604 89
imp 55605 1925
imp 1862 55606
all 55607
all 55608
imp 55609 89
all 55610
imp 55611 89
imp 52006 55612
imp 1673 55613
imp 1631 55614
all 55615
all 55616
spec 1938 132 6095
spec 55617 117 55618
spec 55598 17 55619
spec 55587 1 55620
mp 1631 55621 6095
mp 55528 55622 6095
= 5104 15347
imp 55624 89
all 55625
imp 55626 89
= 611 2390
imp 55628 89
all 55629
imp 55630 89
imp 55545 42713
imp 55631 55632
= 1163 17
imp 55634 89
all 55635
imp 55636 89
imp 113 52861
imp 55637 55638
all 55639
spec 130 132 6095
spec 55640 18245 55641
spec 55633 1 55642
= 18245 18245
spec 55625 5 6095
refl 18245
law 55646
mp 55644 55645 55647
intro 55648
mp 55627 55643 55649
mp 55532 55650 6095
mp 34316 55623 55651
imp 722 41237
all 55653
all 55654
imp 55655 89
imp 37918 55656
imp 55657 89
imp 55658 89
all 55659
imp 55660 89
imp 55661 89
all 55662
imp 55663 89
= 244 54630
imp 55665 89
all 55666
imp 55667 89
* 1 54630
+ 55669 132
= 5 55670
imp 55671 89
all 55672
imp 55673 89
imp 55674 89
imp 55668 55675
imp 55676 89
= 132 35495
imp 55678 89
all 55679
imp 55680 89
imp 55681 89
imp 35493 55682
imp 55683 89
= 117 35495
imp 55685 89
all 55686
imp 55687 89
imp 55688 89
imp 35493 55689
imp 55690 89
imp 55684 55691
imp 2116 55692
all 55693
all 55694
imp 55695 89
imp 55677 55696
imp 55697 89
imp 55698 89
all 55699
imp 46205 1782
imp 1631 55701
all 55702
imp 44475 1848
imp 1631 55704
all 55705
* 523 132
s 55707
= 174 55708
imp 55709 89
all 55710
imp 55711 89
* 1 55708
+ 55713 17
= 5 55714
imp 55715 89
all 55716
imp 55717 89
imp 55718 89
imp 55712 55719
imp 55720 89
= 245 1870
imp 55722 89
all 55723
imp 55724 89
imp 55725 89
imp 1868 55726
imp 55727 89
imp 55728 1884
imp 722 55729
all 55730
all 55731
imp 55732 89
imp 55721 55733
imp 55734 89
imp 55735 89
all 55736
imp 55737 89
imp 1666 55738
imp 55706 55739
imp 1844 55740
imp 1666 1738
imp 1631 55742
all 55743
= 5 38849
imp 55745 89
all 55746
imp 55747 89
imp 55748 89
imp 38847 55749
imp 55750 89
= 417 1965
imp 55752 89
all 55753
imp 55754 89
imp 55755 89
imp 1963 55756
imp 55757 89
= 117 1965
imp 55759 89
all 55760
imp 55761 89
imp 55762 89
imp 1963 55763
imp 55764 89
imp 55758 55765
imp 1862 55766
all 55767
all 55768
imp 55769 89
imp 55751 55770
imp 55771 89
imp 55772 89
all 55773
imp 55774 89
imp 1734 55775
imp 55744 55776
imp 1730 55777
all 55778
spec 1900 1 6095
spec 1899 5 55780
spec 55779 117 55781
spec 55741 17 55782
mp 1627 55783 6095
mp 55703 55784 6095
= 55541 17
imp 55786 89
all 55787
imp 55788 89
= 118 2390
imp 55790 89
all 55791
imp 55792 89
= 133 46315
imp 55794 89
all 55795
imp 55796 89
+ 46315 1
= 55798 5
imp 55799 89
all 55800
imp 55801 89
imp 55802 1910
imp 55797 55803
spec 35294 15347 35295
spec 55804 5 55805
= 20351 15347
spec 55791 245 6095
spec 18341 245 18342
mp 55807 55808 55809
intro 55810
mp 55793 55806 55811
mp 55789 55812 6095
mp 122 55785 55813
= 524 2519
imp 55815 89
all 55816
imp 55817 89
+ 2524 417
= 17 55819
imp 55820 89
all 55821
imp 55822 89
imp 55823 89
imp 55818 55824
imp 55825 89
imp 42257 312
imp 2514 55827
all 55828
all 55829
imp 55830 89
imp 55826 55831
imp 55832 89
imp 55833 89
all 55834
imp 55835 89
imp 55836 89
all 55837
imp 55838 89
spec 55837 1 6095
imp 2004 55691
imp 2116 55841
all 55842
all 55843
imp 55844 89
imp 55677 55845
imp 55846 89
spec 55659 17 6095
mp 55677 6095 6095
= 245 52102
imp 55850 89
all 55851
imp 55852 89
imp 55853 89
imp 52101 55854
imp 55855 89
= 132 52102
imp 55857 89
all 55858
imp 55859 89
imp 55860 89
imp 52101 55861
imp 55862 89
imp 55856 55863
imp 4832 55864
= 245 1965
imp 55866 89
all 55867
imp 55868 89
imp 55869 89
imp 1963 55870
imp 55871 89
imp 55758 55872
imp 2514 55873
all 55874
spec 55875 5 6095
spec 55865 1 55876
mp 2116 55877 6095
imp 42813 55856
imp 4832 55879
imp 42257 55758
imp 2514 55881
all 55882
spec 55883 5 6095
spec 55880 1 55884
mp 2116 55885 6095
mp 2004 55886 6095
mp 55684 55878 55887
intro 55888
intro 55889
gen 55890
gen 55891
mp 55844 55849 55892
intro 55893
mp 55847 55848 55894
intro 55895
mp 55661 55840 55896
intro 55897
intro 55898
mp 55695 6095 6095
intro 55900
intro 55901
mp 55697 6095 55902
intro 55903
dne 55904
mp 55695 55899 55905
intro 55906
intro 55849
intro 55908
mp 55697 6095 55909
intro 55910
dne 55911
mp 55677 55907 55912
intro 55913
mp 55698 55914 6095
mp 55839 6095 55915
intro 55916
gen 55917
mp 55700 55814 55918
intro 55919
dne 55920
mp 55664 6095 55921
intro 55922
gen 55923
mp 55574 55652 55924
intro 55925
dne 55926
intro 55927
mp 55532 6095 6095
intro 55929
intro 55930
mp 55534 6095 55931
intro 55932
dne 55933
mp 55532 55928 55934
intro 55935
mp 55528 6095 6095
intro 55937
intro 55938
mp 55534 6095 55939
intro 55940
dne 55941
mp 55528 55936 55942
intro 55943
mp 55535 6095 6095
intro 55945
intro 55946
mp 55537 6095 55947
intro 55948
dne 55949
mp 55535 55944 55950
intro 55951
mp 1631 6095 6095
intro 55953
intro 55954
mp 55537 6095 55955
intro 55956
dne 55957
mp 1631 55952 55958
intro 55959
mp 55538 55960 6095
mp 55568 6095 55961
intro 55962
gen 55963
mp 55540 55556 55964
intro 55965
dne 55966
gen 55967
gen 55968
gen 55969
gen 55970
mp 1989 55525 55971
intro 55972
imp 1972 55691
imp 34159 55974
all 55975
all 55976
imp 55977 89
all 55978
imp 55979 89
imp 1666 55980
all 55981
spec 55981 5 6095
spec 97 5 6095
mp 46991 55983 55984
intro 55985
= 174 243
imp 55987 89
all 55988
imp 55989 89
imp 55990 55974
all 55991
all 55992
imp 55993 89
all 55994
imp 55995 89
imp 1789 55996
imp 55981 55997
all 55998
imp 1603 1926
all 56000
all 56001
imp 56002 89
all 56003
imp 56004 89
imp 52639 56005
ind 55981
= 0 305
imp 56008 89
all 56009
imp 56010 89
imp 56011 89
imp 303 56012
imp 56013 89
imp 35502 56014
imp 1603 56015
all 56016
all 56017
spec 56003 0 6095
imp 102 34090
imp 52671 56020
spec 34103 0 34104
spec 56021 5 56022
mp 1603 56023 6095
spec 102 5 6095
mp 52639 56024 56025
mp 34188 34189 56026
intro 56027
dne 56028
intro 56029
intro 56030
gen 56031
gen 56032
mp 56018 56019 56033
intro 56034
intro 56035
mp 56006 56007 56036
mp 1666 6095 6095
= 174 246
imp 56039 89
all 56040
imp 56041 89
imp 2004 1884
imp 56042 56043
all 56044
all 56045
imp 56046 89
all 56047
imp 56048 89
imp 52109 89
all 56050
imp 1972 89
all 56052
imp 56053 89
= 406 305
imp 56055 89
all 56056
imp 56057 89
imp 56058 89
imp 303 56059
imp 56060 89
imp 56061 89
all 56062
imp 56063 89
all 56064
spec 1706 245 6095
spec 56065 132 56066
spec 56054 5 56067
imp 41236 55765
imp 2048 56069
all 56070
all 56071
imp 56072 89
all 56073
imp 56074 89
= 5 38460
imp 56076 89
all 56077
imp 56078 89
imp 56079 89
imp 38458 56080
imp 56081 89
imp 55872 55765
imp 1957 56083
all 56084
all 56085
imp 56086 89
imp 56082 56087
imp 56088 89
imp 56089 89
all 56090
= 59 417
imp 56092 89
all 56093
imp 56094 89
imp 46205 56095
imp 1631 56096
all 56097
= 5 38541
imp 56099 89
all 56100
imp 56101 89
imp 56102 89
imp 38540 56103
imp 56104 89
= 417 1997
imp 56106 89
all 56107
imp 56108 89
imp 56109 89
imp 1995 56110
imp 56111 89
= 117 1997
imp 56113 89
all 56114
imp 56115 89
imp 56116 89
imp 1995 56117
imp 56118 89
imp 56112 56119
imp 2116 56120
all 56121
all 56122
imp 56123 89
imp 56105 56124
imp 56125 89
imp 56126 89
all 56127
imp 56128 89
imp 46205 56129
imp 56098 56130
imp 3853 56131
= 59 424
imp 56133 89
all 56134
imp 56135 89
imp 1666 56136
imp 1631 56137
all 56138
= 5 38415
imp 56140 89
all 56141
imp 56142 89
imp 56143 89
imp 38413 56144
imp 56145 89
= 424 41229
imp 56147 89
all 56148
imp 56149 89
imp 56150 89
imp 41227 56151
imp 56152 89
= 117 41229
imp 56154 89
all 56155
imp 56156 89
imp 56157 89
imp 41227 56158
imp 56159 89
imp 56153 56160
imp 1862 56161
all 56162
all 56163
imp 56164 89
imp 56146 56165
imp 56166 89
imp 56167 89
all 56168
imp 56169 89
imp 44475 56170
imp 56139 56171
imp 6207 56172
all 56173
= 399 1870
imp 56175 89
all 56176
imp 56177 89
imp 56178 89
imp 1868 56179
imp 56180 89
imp 56181 1884
imp 1862 56182
all 56183
all 56184
imp 56185 89
imp 1858 56186
imp 56187 89
imp 56188 89
all 56189
imp 56190 89
imp 1666 56191
imp 1851 56192
imp 1844 56193
all 56194
all 56195
spec 1900 5 6095
spec 56196 117 56197
spec 56174 17 56198
spec 56132 1 56199
mp 1730 56200 6095
= 8 424
imp 56202 89
all 56203
imp 56204 89
imp 56205 56095
imp 1631 56206
spec 56207 1 6095
mp 1631 56208 6095
imp 34316 113
imp 37524 56210
spec 130 1 6095
spec 129 117 56212
spec 56211 245 56213
mp 1734 56214 6095
mp 45877 56215 6095
mp 44475 56209 56216
intro 56217
intro 56218
gen 56219
mp 1741 56201 56220
= 1163 132
imp 56222 89
all 56223
imp 56224 89
imp 52006 113
imp 22345 56226
spec 129 417 56212
spec 56227 117 56228
imp 38703 38833
= 8 406
imp 56231 89
all 56232
imp 56233 89
imp 2004 56234
all 56235
= 8 845
imp 56237 89
all 56238
imp 56239 89
imp 55360 56240
all 56241
all 56242
spec 1905 417 6095
spec 56243 245 56244
spec 56236 17 56245
spec 56230 1 56246
mp 52109 56247 6095
mp 56205 56229 56248
mp 56225 56249 6095
mp 1734 56221 56250
imp 42257 56119
imp 53908 56252
all 56253
all 56254
imp 56255 89
all 56256
imp 56257 89
spec 56256 1 6095
= 5 245
imp 56260 89
= 416 424
imp 56262 89
all 56263
imp 56264 89
= 417 55461
imp 56266 89
all 56267
imp 56268 89
imp 56269 89
imp 55460 56270
imp 56271 89
= 132 55461
imp 56273 89
all 56274
imp 56275 89
imp 56276 89
imp 55460 56277
imp 56278 89
imp 56272 56279
imp 56265 56280
= 245 41229
imp 56282 89
all 56283
imp 56284 89
imp 56285 89
imp 41227 56286
imp 56287 89
imp 56153 56288
imp 722 56289
all 56290
spec 56291 5 6095
spec 56281 1 56292
mp 1957 56293 6095
* 266 845
s 56295
= 7 56296
imp 56297 89
all 56298
imp 56299 89
* 1 56296
+ 56301 5
= 602 56302
imp 56303 89
all 56304
imp 56305 89
imp 56306 89
imp 56300 56307
imp 56308 89
imp 56309 56272
imp 56265 56310
imp 42291 56153
imp 722 56312
all 56313
spec 56314 5 6095
spec 56311 1 56315
mp 1957 56316 6095
mp 41236 56317 6095
mp 55872 56294 56318
intro 56319
spec 55053 245 55054
spec 55060 245 55061
mp 2048 56322 6095
mp 45710 56321 56323
mp 56261 56324 6095
mp 1957 56320 56325
mp 55765 6095 56326
intro 56327
* 6 399
s 56329
= 174 56330
imp 56331 89
all 56332
imp 56333 89
* 1 56330
+ 56335 17
= 132 56336
imp 56337 89
all 56338
imp 56339 89
imp 56340 89
imp 56334 56341
imp 56342 89
subst 3718 5 245 6095 6659
= 132 43084
imp 56345 89
all 56346
imp 56347 89
imp 56348 89
imp 43083 56349
imp 56350 89
imp 43253 22307
imp 36153 56352
= 174 36235
imp 56354 89
all 56355
imp 56356 89
+ 36240 17
= 690 56358
imp 56359 89
all 56360
imp 56361 89
imp 56362 89
imp 56357 56363
imp 56364 89
= 7 36235
imp 56366 89
all 56367
imp 56368 89
+ 36240 5
= 690 56370
imp 56371 89
all 56372
imp 56373 89
imp 56374 89
imp 56369 56375
imp 56376 89
imp 56377 109
imp 56365 56378
all 56379
* 266 690
s 56381
= 174 56382
imp 56383 89
all 56384
imp 56385 89
* 1 56382
+ 56387 17
= 479 56388
imp 56389 89
all 56390
imp 56391 89
imp 56392 89
imp 56386 56393
imp 56394 89
= 7 56382
imp 56396 89
all 56397
imp 56398 89
+ 56387 5
= 479 56400
imp 56401 89
all 56402
imp 56403 89
imp 56404 89
imp 56399 56405
imp 56406 89
imp 56407 109
imp 56395 56408
all 56409
all 56410
= 465 334
imp 56412 89
all 56413
imp 56414 89
imp 56415 89
imp 332 56416
imp 56417 89
= 465 346
imp 56419 89
all 56420
imp 56421 89
imp 56422 89
imp 345 56423
imp 56424 89
imp 56425 109
imp 56418 56426
all 56427
all 56428
all 56429
spec 359 406 6095
spec 56430 399 56431
spec 56411 245 56432
spec 56380 117 56433
spec 56353 1 56434
mp 36057 56435 6095
mp 42311 56436 6095
subst 56351 117 1 56437 6095
intro 56438
* 6 845
s 56440
= 174 56441
imp 56442 89
all 56443
imp 56444 89
* 1 56441
+ 56446 17
= 602 56447
imp 56448 89
all 56449
imp 56450 89
imp 56451 89
imp 56445 56452
imp 56453 89
subst 28391 245 5 56344 29060
subst 56454 5 245 56455 6095
mp 42311 56439 56456
subst 56343 245 5 56344 56457
mp 55765 6095 56458
intro 56459
mp 56261 56328 56460
intro 56461
dne 56462
intro 56463
intro 56464
gen 56465
gen 56466
mp 56072 56259 56467
intro 56468
intro 56469
mp 56086 6095 6095
intro 56471
intro 56472
mp 56088 6095 56473
intro 56474
dne 56475
mp 56086 56470 56476
intro 56477
mp 56082 6095 6095
intro 56479
intro 56480
mp 56088 6095 56481
intro 56482
dne 56483
mp 56082 56478 56484
intro 56485
mp 56089 56486 6095
mp 56258 6095 56487
intro 56488
gen 56489
mp 56091 56251 56490
intro 56491
dne 56492
mp 56075 6095 56493
intro 56494
gen 56495
mp 56051 56068 56496
intro 56497
dne 56498
mp 56049 6095 56499
intro 56500
gen 56501
mp 55979 56038 56502
intro 56503
dne 56504
intro 56505
imp 191 113
imp 34241 56507
spec 129 198 56212
spec 56508 17 56509
spec 107 1 6095
mp 107 56510 56511
mp 1789 56512 6095
mp 1666 56506 56513
intro 56514
intro 56515
gen 56516
mp 55999 56037 56517
mp 55982 55986 56518
intro 56519
intro 56520
intro 56521
gen 56522
gen 56523
gen 56524
gen 56525
mp 1939 55973 56526
intro 56527
mp 309 6095 6095
intro 56529
intro 56530
mp 311 6095 56531
intro 56532
dne 56533
+ 5 304
= 56535 132
spec 37522 304 6095
* 5 328
+ 17 56538
= 56539 1
subst 23602 132 305 6095 23604
spec 18286 304 18287
subst 56540 305 132 56541 56542
mp 56536 56537 56543
intro 56544
mp 37524 6095 56545
intro 56546
gen 56547
mp 308 56534 56548
intro 56549
dne 56550
intro 56551
gen 56552
gen 56553
gen 56554
gen 56555
mp 1906 56528 56556
intro 56557
s 44540
* 56559 1
* 38454 17
s 56561
= 56560 56562
imp 56563 89
all 56564
imp 56565 89
imp 3765 56566
all 56567
imp 56568 89
all 56569
imp 209 1738
imp 1631 56571
all 56572
* 6 417
s 56574
* 56575 1
* 38368 17
s 56577
= 56576 56578
imp 56579 89
all 56580
imp 56581 89
imp 1789 56582
all 56583
imp 56584 89
all 56585
imp 56586 89
imp 56573 56587
imp 1730 56588
spec 1806 17 6095
spec 56589 5 56590
mp 1844 56591 6095
mp 1851 56592 6095
= 5 38648
imp 56594 89
all 56595
imp 56596 89
imp 56597 89
imp 38647 56598
imp 56599 89
imp 1972 55765
imp 1957 56601
all 56602
all 56603
imp 56604 89
imp 56600 56605
imp 56606 89
imp 56607 89
all 56608
imp 56609 89
* 328 5
s 56611
* 327 245
+ 56613 17
* 56612 56614
+ 245 56615
= 56616 334
imp 56617 89
all 56618
imp 56619 89
imp 56620 89
imp 332 56621
imp 56622 89
* 419 117
s 56624
* 418 424
+ 56626 132
* 56625 56627
+ 424 56628
= 56629 1870
imp 56630 89
all 56631
imp 56632 89
imp 56633 89
imp 1868 56634
imp 56635 89
imp 1877 56636
imp 1862 56637
all 56638
all 56639
imp 56640 89
imp 56623 56641
imp 56642 89
s 313
* 298 132
+ 56645 5
* 56644 56646
+ 132 56647
spec 56608 56648 6095
= 25 327
imp 56650 89
all 56651
imp 56652 89
imp 126 55059
spec 180 5 6095
spec 56654 298 56655
= 133 327
imp 56657 89
all 56658
imp 56659 89
imp 34316 126
imp 44467 56661
spec 34254 117 34255
spec 56662 298 56663
mp 45610 56664 6095
+ 6020 1
= 56666 327
imp 56667 89
all 56668
imp 56669 89
= 133 6020
imp 56671 89
all 56672
imp 56673 89
= 5104 817
imp 56675 89
all 56676
imp 56677 89
+ 817 1
= 56679 5
imp 56680 89
all 56681
imp 56682 89
imp 56683 34316
imp 56678 56684
= 611 17
imp 56686 89
all 56687
imp 56688 89
imp 113 42713
imp 56689 56690
all 56691
spec 130 117 6095
spec 56692 363 56693
spec 56685 298 56694
= 117 363
spec 35040 363 35041
= 1 6020
refl 363
law 56699
subst 56698 363 117 13244 56700
mp 56696 56697 56701
mp 56674 56695 56702
= 56679 251
imp 56704 89
all 56705
imp 56706 89
imp 34316 56707
imp 44427 56708
+ 5878 1
= 56710 2120
imp 56711 89
all 56712
imp 56713 89
imp 113 56714
imp 37595 56715
all 56716
= 56710 153
imp 56718 89
all 56719
imp 56720 89
imp 113 56721
imp 1844 56722
all 56723
all 56724
spec 162 51 6095
spec 56725 173 56726
spec 56717 117 56727
spec 56709 117 56728
mp 44423 56729 54147
spec 97 117 6095
mp 34312 56730 56731
mp 56670 56703 56732
mp 56660 56665 56733
mp 56653 56656 56734
mp 332 6095 56735
* 1 56646
+ 56737 132
* 56738 299
+ 56739 5
= 56648 56740
spec 56618 56738 6095
s 1821
* 56743 56614
+ 245 56744
* 1 56614
+ 56746 245
* 56747 328
+ 56748 17
= 56745 56749
* 38454 1
s 56751
* 38453 417
+ 56753 5
* 56752 56754
+ 417 56755
* 1 56754
+ 56757 417
* 56758 38454
+ 56759 5
= 56756 56760
all 56761
* 419 1
s 56763
* 418 17
+ 56765 5
* 56764 56766
+ 17 56767
* 1 56766
+ 56769 17
* 56770 419
+ 56771 5
= 56768 56772
all 56773
all 56774
spec 1819 298 6095
spec 56775 132 56776
spec 56762 5 56777
spec 56750 1 56778
mp 56741 56742 56779
intro 56780
mp 56620 56736 56781
intro 56782
mp 56623 6095 56783
* 1864 1
= 56785 56628
imp 56786 89
all 56787
imp 56788 89
* 38409 1
= 56790 5
imp 56791 89
all 56792
imp 56793 89
= 10234 38415
imp 56795 89
all 56796
imp 56797 89
imp 56798 89
imp 38413 56799
imp 56800 89
imp 56794 56801
imp 38422 56802
+ 56753 117
* 56562 56804
= 174 55369
imp 56806 89
all 56807
imp 56808 89
+ 55374 17
= 406 56810
imp 56811 89
all 56812
imp 56813 89
imp 56814 89
imp 56809 56815
imp 56816 89
* 55369 1
= 56818 5
imp 56819 89
all 56820
imp 56821 89
+ 406 5
= 56823 56810
imp 56824 89
all 56825
imp 56826 89
imp 56827 89
imp 56809 56828
imp 56829 89
imp 56822 56830
imp 56817 56831
all 56832
* 42788 1
= 56834 5
imp 56835 89
all 56836
imp 56837 89
+ 845 5
= 56839 42794
imp 56840 89
all 56841
imp 56842 89
imp 56843 89
imp 42792 56844
imp 56845 89
imp 56838 56846
imp 42801 56847
all 56848
all 56849
+ 602 5
= 56851 334
imp 56852 89
all 56853
imp 56854 89
imp 56855 89
imp 332 56856
imp 56857 89
imp 1825 56858
imp 42824 56859
all 56860
all 56861
all 56862
spec 1839 417 6095
spec 56863 245 56864
spec 56850 5 56865
spec 56833 1 56866
spec 56803 56805 56867
mp 1877 56868 6095
= 56785 56625
imp 56870 89
all 56871
imp 56872 89
* 42532 132
s 56874
= 56790 56875
imp 56876 89
all 56877
imp 56878 89
* 56875 5
= 56790 56880
imp 56881 89
all 56882
imp 56883 89
imp 56879 56884
= 56818 17
imp 56886 89
all 56887
imp 56888 89
= 56818 69
imp 56890 89
all 56891
imp 56892 89
imp 56889 56893
all 56894
spec 1651 56559 6095
spec 56895 56562 56896
spec 56885 56804 56897
* 43100 1
= 56899 56875
imp 56900 89
all 56901
imp 56902 89
imp 4220 56903
spec 56904 5 6095
mp 1862 56905 6095
mp 56873 56898 56906
mp 56789 56869 56907
intro 56908
intro 56909
gen 56910
gen 56911
mp 56640 56784 56912
intro 56913
mp 56643 56649 56914
intro 56915
mp 56610 6095 56916
intro 56917
gen 56918
mp 56570 56593 56919
intro 56920
dne 56921
intro 56922
intro 56923
intro 56924
gen 56925
gen 56926
gen 56927
gen 56928
mp 1901 56558 56929
intro 56930
mp 332 6095 6095
intro 56932
intro 56933
mp 340 6095 56934
intro 56935
dne 56936
mp 332 6095 56937
mp 338 6095 6095
intro 56939
intro 56940
mp 340 6095 56941
intro 56942
dne 56943
= 12143 38648
imp 56945 89
all 56946
imp 56947 89
= 56751 17
imp 56949 89
all 56950
+ 425 132
= 3240 56952
imp 56953 89
all 56954
imp 56955 89
* 8 38454
+ 56957 117
= 12143 56958
spec 56954 8 6095
* 18 419
+ 56961 132
= 18340 56962
* 5 38454
+ 56964 117
subst 18170 417 56965 6095 18172
* 17 419
+ 56967 132
+ 56968 1
= 56969 56962
* 419 5
= 1 56971
refl 56751
law 56973
subst 56972 56751 17 6095 56974
subst 3699 17 56751 56975 6945
+ 56968 56971
= 56977 1
* 1 29390
+ 29558 117
+ 48905 56980
+ 5 56981
+ 29448 56982
+ 56979 56983
+ 1 56984
= 1 56962
= 56962 1
+ 48905 29558
+ 5 56988
+ 29448 56989
+ 56979 56990
+ 1 56991
+ 56992 117
+ 48924 20345
+ 17 56994
+ 29450 56995
+ 50102 56996
+ 5 56997
+ 56998 132
= 56999 1
+ 56991 117
+ 1 57001
+ 56997 132
+ 5 57003
= 57004 8
= 57003 1
+ 56990 117
+ 56979 57007
+ 56996 132
+ 50102 57009
+ 50102 1
= 57010 57011
= 57009 1
+ 56989 117
+ 29448 57014
+ 56995 132
+ 29450 57016
= 57017 29529
= 57016 1
+ 56988 117
+ 5 57020
+ 56994 132
+ 17 57022
= 57023 25
+ 56994 1
+ 48924 29597
= 57025 57026
+ 49056 5
+ 57028 1
+ 49056 8
= 57029 57030
all 57031
spec 23 48905 6095
spec 57032 29558 57033
spec 57027 117 57034
refl 57021
law 57036
subst 57024 57020 56981 57035 57037
+ 56995 1
+ 17 57025
= 57039 57040
spec 18330 56988 18331
spec 57041 117 57042
subst 57019 57021 56982 57038 57043
refl 57015
law 57045
subst 57018 57014 56982 57044 57046
+ 56996 1
+ 29450 57039
= 57048 57049
spec 30583 56989 30584
spec 57050 117 57051
subst 57013 57015 56983 57047 57052
refl 57008
law 57054
subst 57012 57007 56983 57053 57055
+ 56997 1
+ 50102 57048
= 57057 57058
+ 50108 5
+ 57060 1
+ 50108 8
= 57061 57062
all 57063
spec 23 56979 6095
spec 57064 56990 57065
spec 57059 117 57066
subst 57006 57008 56984 57056 57067
refl 57002
law 57069
subst 57005 57001 56984 57068 57070
+ 56998 1
+ 5 57057
= 57072 57073
spec 22 56991 25704
spec 57074 117 57075
subst 57000 57002 56985 57071 57076
= 56962 13044
= 56961 1
+ 29390 245
+ 51 57080
* 13 57081
+ 20356 417
+ 51 57083
* 18192 57084
= 57085 1
+ 56979 29448
+ 1 57087
+ 57088 56989
+ 50102 29450
+ 5 57090
+ 57091 56995
= 57092 1
+ 57087 56989
+ 1 57094
+ 57090 56995
+ 5 57096
= 57097 8
+ 57090 1
+ 50102 29529
= 57099 57100
spec 57064 29448 57065
spec 57101 56989 57102
refl 57095
law 57104
subst 57098 57094 56991 57103 57105
+ 57091 1
+ 5 57099
= 57107 57108
spec 22 57087 25704
spec 57109 56989 57110
subst 57093 57095 56992 57106 57111
* 1 57081
* 5 57081
+ 57113 57114
* 5 57084
* 17 57084
+ 57116 57117
= 57118 1
+ 57088 57114
+ 57091 57117
= 57121 57107
= 57117 1
* 5 57080
+ 47233 57124
* 17 51
* 17 57083
+ 57126 57127
= 57128 1
+ 5 57124
+ 17 57127
= 57131 25
+ 20356 1
* 17 57133
+ 48924 70
= 57134 57135
spec 50052 29390 50053
spec 57136 245 57137
refl 57130
law 57139
subst 57132 57124 56988 57138 57140
+ 1 57127
= 57128 57142
spec 53 5 6095
refl 57125
law 57145
subst 57143 47233 5 57144 57146
subst 57129 57130 56989 57141 57147
* 17 378
+ 57126 70
= 57149 57150
spec 50052 51 50053
spec 57151 57080 57152
subst 57123 57125 56989 57148 57153
refl 57120
law 57155
subst 57122 57114 56989 57154 57156
+ 1 57117
= 57118 57158
= 57116 1
* 1 57080
+ 52 57161
* 5 57083
+ 47233 57163
= 57164 1
+ 1 57161
+ 5 57163
= 57167 8
* 5 57133
+ 50102 59
= 57169 57170
spec 74 1 6095
spec 73 29390 57172
spec 57171 245 57173
refl 57166
law 57175
subst 57168 57161 57087 57174 57176
+ 1 57163
= 57164 57178
refl 57162
law 57180
subst 57179 52 1 47236 57181
subst 57165 57166 57088 57177 57182
* 5 378
+ 47233 59
= 57184 57185
spec 73 51 57172
spec 57186 57080 57187
subst 57160 57162 57088 57183 57188
refl 57115
law 57190
subst 57159 57113 57088 57189 57191
subst 57119 57120 57089 57157 57192
* 18192 1
+ 59 70
= 57194 57195
spec 80 1 6095
spec 79 5 57197
spec 57196 57081 57198
subst 57086 57115 57089 57193 57199
subst 57086 57089 56992 57112 57200
* 13 38454
* 18192 419
= 57203 57194
= 419 1
+ 57080 51
+ 57083 51
= 57207 1
+ 29390 47965
+ 20356 378
+ 51 57133
= 57210 57211
+ 20358 8
+ 5 20951
= 57213 57214
all 57215
spec 34 29390 6095
spec 57216 51 57217
spec 57212 245 57218
+ 29390 47989
+ 20356 47875
= 57221 57133
refl 57220
law 57223
subst 57222 47989 47965 47990 57224
+ 57083 1
+ 20356 611
= 57226 57227
+ 20358 5
+ 57229 1
= 57230 57213
all 57231
spec 23 29390 6095
spec 57232 245 57233
spec 57228 51 57234
subst 57208 57220 57209 57225 57235
subst 57208 57209 57081 57219 57236
s 57080
= 1 57207
+ 57080 0
s 57240
+ 57083 0
s 57242
= 57243 198
add0 57080
law 57245
refl 57241
law 57247
subst 57244 57240 57080 57246 57248
addS 57080 0
law 57250
subst 57208 57241 57238 57249 57251
refl 57206
law 57253
subst 57239 57206 57238 57252 57254
= 419 198
= 418 1
+ 51 132
* 57258 245
* 47965 417
= 57260 1
+ 245 29390
spec 37198 29390 37199
+ 817 29390
+ 13434 20356
+ 1 20356
= 57265 57266
spec 56 245 6095
refl 57264
law 57269
subst 57267 817 245 57268 57270
= 50059 50061
spec 13106 132 13107
spec 57272 245 57273
subst 57261 57264 57262 57271 57274
subst 57261 57262 57080 57263 57275
= 418 29441
= 246 1
+ 132 51
spec 29607 51 29608
= 1 47989
= 47989 1
s 34585
= 47994 198
add0 132
law 57285
refl 57283
law 57287
subst 57284 34585 132 57286 57288
addS 132 0
law 57290
subst 57282 57283 243 57289 57291
refl 57279
law 57293
subst 57281 57279 243 57292 57294
subst 57278 57279 57258 57280 57295
refl 38453
law 57297
subst 57277 243 57258 57296 57298
subst 57257 57259 57080 57276 57299
refl 38454
law 57301
subst 57256 38453 57080 57300 57302
subst 57205 57238 57206 57255 57303
subst 57205 57206 57081 57237 57304
refl 57202
law 57306
subst 57204 38454 57081 57305 57307
= 56961 425
refl 56957
law 57310
subst 57309 8 13 18288 57311
subst 57079 57202 57082 57308 57312
subst 57079 57082 56992 57201 57313
refl 56958
law 57315
subst 57078 56957 56992 57314 57316
subst 56987 56993 56985 57077 57317
subst 56986 56958 56985 57318 57316
+ 56982 57088
+ 20345 132
+ 48924 57321
+ 17 57322
+ 57323 57091
= 57324 1
+ 29448 56981
+ 56979 57326
+ 1 57327
+ 5 57328
+ 29450 57322
+ 50102 57330
+ 5 57331
+ 17 57332
= 57333 1
+ 5 57327
+ 1 57335
+ 17 57331
+ 5 57337
= 57338 8
= 57337 1
+ 5 57326
+ 56979 57341
+ 17 57330
+ 50102 57343
= 57344 57011
+ 17 29529
+ 29450 25
= 57346 57347
spec 18305 29448 18306
spec 57348 56981 57349
refl 57342
law 57351
subst 57345 57341 56983 57350 57352
+ 17 57011
+ 50102 25
= 57354 57355
spec 18305 56979 18306
spec 57356 57326 57357
subst 57340 57342 56984 57353 57358
refl 57336
law 57360
subst 57339 57335 56984 57359 57361
spec 32 57327 18307
subst 57334 57336 56985 57362 57363
+ 56981 57088
+ 5 57365
+ 57322 57091
+ 17 57367
= 57368 25
= 57367 1
+ 29448 56980
+ 56979 57371
+ 1 57372
+ 48905 57373
+ 29450 57321
+ 50102 57375
+ 5 57376
+ 48924 57377
= 57378 1
+ 48905 57372
+ 1 57380
+ 48924 57376
+ 5 57382
= 57383 8
= 57382 1
+ 48905 57371
+ 56979 57386
+ 48924 57375
+ 50102 57388
= 57389 57011
+ 48924 29529
+ 48924 1
+ 29450 57392
= 57391 57393
+ 49056 1
+ 5 57395
= 57030 57396
all 57397
spec 34 48905 6095
spec 57398 29448 57399
spec 57394 56980 57400
refl 57387
law 57402
subst 57390 57386 57326 57401 57403
+ 48924 57011
+ 50102 57392
= 57405 57406
spec 57398 56979 57399
spec 57407 57371 57408
subst 57385 57387 57327 57404 57409
refl 57381
law 57411
subst 57384 57380 57327 57410 57412
+ 48924 8
+ 5 57392
= 57414 57415
spec 57398 1 57399
spec 57416 57372 57417
subst 57379 57381 57328 57413 57418
+ 56980 57088
+ 48905 57420
+ 57321 57091
+ 48924 57422
= 57423 57392
= 57422 1
+ 56979 29489
+ 1 57426
+ 29558 57427
+ 50102 29491
+ 5 57429
+ 20345 57430
= 57431 1
+ 29558 57426
+ 1 57433
+ 20345 57429
+ 5 57435
= 57436 8
= 57435 1
+ 29558 29489
+ 56979 57439
+ 20345 29491
+ 50102 57441
= 57442 57011
+ 20345 29529
+ 29450 29597
= 57444 57445
+ 5 48300
= 30615 57447
all 57448
spec 34 29558 6095
spec 57449 29448 57450
spec 57446 117 57451
refl 57440
law 57453
subst 57443 57439 57371 57452 57454
+ 20345 57011
+ 50102 29597
= 57456 57457
spec 57449 56979 57450
spec 57458 29489 57459
subst 57438 57440 57372 57455 57460
refl 57434
law 57462
subst 57437 57433 57372 57461 57463
+ 20345 8
+ 5 29597
= 57465 57466
spec 57449 1 57450
spec 57467 57426 57468
subst 57432 57434 57373 57464 57469
+ 117 57088
+ 29558 57471
+ 132 57091
+ 20345 57473
= 57474 29597
= 57473 1
+ 117 57087
+ 1 57477
+ 132 57090
+ 5 57479
= 57480 8
= 57479 1
+ 56979 29538
+ 50102 30546
= 57484 57011
refl 57483
law 57486
subst 57485 29538 29489 29539 57487
+ 132 57011
+ 50102 133
= 57489 57490
spec 13057 56979 13058
spec 57491 29448 57492
subst 57482 57483 57426 57488 57493
refl 57478
law 57495
subst 57481 57477 57426 57494 57496
spec 18210 57087 18237
subst 57476 57478 57427 57497 57498
refl 57472
law 57500
subst 57475 57471 57427 57499 57501
+ 57321 1
+ 20345 133
= 57503 57504
spec 30617 117 30618
spec 57505 57088 57506
subst 57425 57472 57428 57502 57507
subst 57425 57428 57373 57470 57508
refl 57421
law 57510
subst 57424 57420 57373 57509 57511
+ 57322 1
+ 48924 57503
= 57513 57514
spec 57032 56980 57033
spec 57515 57088 57516
subst 57370 57421 57374 57512 57517
subst 57370 57374 57328 57419 57518
refl 57366
law 57520
subst 57369 57365 57328 57519 57521
+ 57323 1
+ 17 57513
= 57523 57524
spec 18330 56981 18331
spec 57525 57088 57526
subst 57325 57366 57329 57522 57527
subst 57325 57329 56985 57364 57528
+ 56982 56751
+ 57323 56971
= 57531 57523
= 56971 1
* 57081 1
* 57084 5
= 57535 1
* 57080 1
+ 55 57537
* 57083 5
+ 379 57539
= 57540 1
+ 1 57537
+ 5 57539
= 57543 8
= 57539 1
* 29390 1
+ 57546 4694
* 20356 5
+ 57548 5283
= 57549 1
+ 56979 4694
+ 50102 5283
= 57552 57011
refl 57551
law 57554
subst 57553 4694 29448 29460 57555
= 57549 30560
= 57548 1
* 132 29448
* 245 29450
= 57560 1
* 24029 245
* 29558 1
* 5 4694
= 57563 57564
spec 85 132 29454
spec 57565 245 57566
* 3739 245
* 4692 417
= 57569 29441
spec 29783 1 29784
refl 57568
law 57572
subst 57570 3739 24029 57571 57573
= 1 57569
spec 49782 1 49783
spec 49381 245 57576
subst 57575 57568 57559 57577 57573
subst 57561 57568 57562 57574 57578
subst 57561 57562 56979 57567 57579
* 132 4694
* 245 5283
= 57582 4694
refl 57581
law 57584
subst 57583 4694 29448 29460 57585
spec 50273 1 50274
subst 57558 57581 57559 57586 57587
subst 57558 57559 56979 57580 57588
refl 57547
law 57590
subst 57557 57546 56979 57589 57591
subst 57550 57551 57087 57556 57592
* 57083 1
+ 50271 5285
= 57594 57595
* 57229 1
+ 50297 59
= 57597 57598
all 57599
spec 80 29390 6095
spec 57600 245 57601
spec 57596 1 57602
subst 57545 57547 57087 57593 57603
refl 57542
law 57605
subst 57544 57537 57087 57604 57606
+ 1 57539
= 57540 57608
refl 57538
law 57610
subst 57609 55 1 18273 57611
subst 57541 57542 57088 57607 57612
* 57084 1
+ 55 57594
= 57614 57615
spec 13106 57080 13107
spec 57616 1 57617
subst 57536 57538 57088 57613 57618
= 56971 64
subst 57620 38454 57081 57305 56974
subst 57533 57534 57088 57619 57621
refl 57530
law 57623
subst 57532 56751 57088 57622 57624
+ 1 56971
= 56977 57626
= 56968 1
= 56968 13044
= 56967 1
= 56967 70
refl 56964
law 57632
subst 57631 38454 57081 57305 57633
subst 57630 57114 56989 57154 57634
refl 56965
law 57636
subst 57629 56964 56989 57635 57637
subst 57628 57014 56982 57044 57638
+ 56965 56751
refl 57640
law 57641
subst 57627 56965 56982 57639 57642
subst 56978 57530 57320 57625 57643
subst 56978 57320 56985 57529 57644
subst 56978 56985 56958 57319 57645
subst 56970 56751 17 56976 57646
subst 56963 56965 417 56966 57647
mp 56959 56960 57648
intro 57649
mp 56956 6095 57650
intro 57651
gen 57652
mp 56951 6095 57653
intro 57654
dne 57655
mp 56948 6095 57656
intro 57657
gen 57658
mp 337 56944 57659
intro 57660
dne 57661
mp 1830 56938 57662
intro 57663
intro 57664
intro 57665
gen 57666
gen 57667
gen 57668
gen 57669
gen 57670
mp 1840 56931 57671
intro 57672
* 1940 3798
+ 117 57674
= 57675 1
* 1 5368
* 117 117
* 17 57678
* 1 57679
+ 17 5368
+ 5 57681
+ 57680 57682
+ 57677 57683
+ 48896 57684
+ 64 57685
* 5 3798
+ 57687 117
* 57688 243
+ 57689 17
= 1 57690
= 57690 1
+ 57680 57681
+ 57677 57693
+ 48896 57694
+ 64 57695
+ 57696 5
* 5 23757
* 132 132
* 117 57699
* 5 57700
+ 117 23757
+ 57701 57702
+ 57698 57703
+ 48934 57704
+ 20296 57705
+ 57706 17
= 57707 1
+ 57695 5
+ 64 57709
+ 57705 17
+ 20296 57711
= 57712 49624
= 57711 1
+ 57694 5
+ 48896 57715
+ 57704 17
+ 48934 57717
= 57718 48963
= 57717 1
+ 57693 5
+ 57677 57721
+ 57703 17
+ 57698 57723
+ 57698 1
= 57724 57725
= 57723 1
+ 57681 5
+ 57680 57728
+ 57702 17
+ 57701 57730
+ 57701 1
= 57731 57732
= 57730 1
+ 5 5368
+ 17 57735
spec 18207 5368 18213
+ 17 49602
+ 23757 17
+ 117 57739
= 57740 118
spec 29430 5 29431
refl 57738
law 57743
subst 57741 49602 57735 57742 57744
+ 57702 1
+ 117 29428
= 57746 57747
spec 18248 5368 18249
spec 57748 5 57749
subst 57734 57738 57736 57745 57750
subst 57734 57736 57682 57737 57751
refl 57729
law 57753
subst 57733 57728 57682 57752 57754
+ 57703 1
+ 57701 57746
= 57756 57757
* 245 245
* 132 57759
* 17 57760
+ 57761 5
+ 57762 1
+ 57761 8
= 57763 57764
all 57765
spec 23 57680 6095
spec 57766 57681 57767
spec 57758 5 57768
subst 57727 57729 57683 57755 57769
refl 57722
law 57771
subst 57726 57721 57683 57770 57772
+ 57704 1
+ 57698 57756
= 57774 57775
* 17 29390
+ 57777 5
+ 57778 1
+ 57777 8
= 57779 57780
all 57781
spec 23 57677 6095
spec 57782 57693 57783
spec 57776 5 57784
subst 57720 57722 57684 57773 57785
refl 57716
law 57787
subst 57719 57715 57684 57786 57788
+ 57705 1
+ 48934 57774
= 57790 57791
spec 49336 57694 49337
spec 57792 5 57793
subst 57714 57716 57685 57789 57794
refl 57710
law 57796
subst 57713 57709 57685 57795 57797
+ 57706 1
+ 20296 57790
= 57799 57800
spec 50525 57695 50526
spec 57801 5 57802
subst 57708 57710 57686 57798 57803
= 57690 42
= 57689 1
+ 57677 17
+ 64 57807
+ 51 117
* 57808 57809
+ 57698 117
+ 20296 57811
* 57812 57258
= 57813 1
+ 64 48896
+ 57815 57694
+ 20296 48934
+ 57817 1
+ 20296 48963
= 57818 57819
spec 50525 48896 50526
spec 57820 57694 57821
* 64 57809
* 57807 57809
+ 57823 57824
* 20296 57258
* 57811 57258
+ 57826 57827
= 57828 1
+ 57815 57824
+ 57817 57827
= 57831 57818
= 57827 1
+ 57677 57680
+ 57834 57681
+ 57698 57701
+ 57836 1
+ 57698 57732
= 57837 57838
spec 57782 57680 57783
spec 57839 57681 57840
* 57677 57809
* 17 57809
+ 57842 57843
* 57698 57258
* 117 57258
+ 57845 57846
= 57847 1
+ 57834 57843
+ 57836 57846
= 57850 57837
= 57846 1
+ 57126 5368
* 117 51
+ 57854 23757
= 57855 29429
spec 53 17 6095
refl 57853
law 57858
subst 57856 57126 17 57857 57859
* 117 378
+ 57854 1640
= 57861 57862
spec 26985 51 26986
spec 57863 117 57864
subst 57852 57853 57681 57860 57865
refl 57849
law 57867
subst 57851 57843 57681 57866 57868
+ 1 57846
= 57847 57870
= 57845 1
* 57677 51
* 57677 117
+ 57873 57874
* 57698 51
* 57698 132
+ 57876 57877
= 57878 1
+ 57677 57874
+ 57698 57877
= 57881 57725
= 57877 1
* 5368 117
* 1 57884
* 23757 132
* 5 57886
= 57887 59
* 23757 1
* 117 3739
= 57889 57890
spec 29519 117 29520
spec 57891 117 57892
refl 57885
law 57894
subst 57888 57884 57679 57893 57895
* 57698 1
* 5 57889
= 57897 57898
spec 85 5368 29454
spec 57899 117 57900
subst 57883 57885 57680 57896 57901
refl 57880
law 57903
subst 57882 57874 57680 57902 57904
+ 1 57877
= 57878 57906
spec 53 57677 6095
refl 57875
law 57909
subst 57907 57873 57677 57908 57910
subst 57879 57880 57834 57905 57911
* 57698 378
+ 57876 57897
= 57913 57914
* 57777 8
* 57777 5
* 57777 1
+ 57917 57918
= 57916 57919
all 57920
spec 74 57677 6095
spec 57921 51 57922
spec 57915 117 57923
subst 57872 57875 57834 57912 57924
refl 57844
law 57926
subst 57871 57842 57834 57925 57927
subst 57848 57849 57835 57869 57928
* 57811 1
+ 57897 1640
= 57930 57931
* 57778 1
+ 57918 59
= 57933 57934
all 57935
spec 80 57677 6095
spec 57936 17 57937
spec 57932 57809 57938
subst 57833 57844 57835 57929 57939
subst 57833 57835 57694 57841 57940
refl 57830
law 57942
subst 57832 57824 57694 57941 57943
+ 1 57827
= 57828 57945
= 57826 1
* 64 51
+ 57948 49549
* 20296 51
+ 57950 49552
= 57951 1
+ 64 49549
+ 20296 49552
= 57954 49624
refl 57953
law 57956
subst 57955 49549 48896 49594 57957
+ 1 49552
= 57951 57959
spec 53 64 6095
refl 57949
law 57962
subst 57960 57948 64 57961 57963
subst 57952 57953 57815 57958 57964
* 20296 378
+ 57950 49590
= 57966 57967
spec 50488 51 50489
spec 57968 117 57969
subst 57947 57949 57815 57965 57970
refl 57825
law 57972
subst 57946 57823 57815 57971 57973
subst 57829 57830 57816 57944 57974
* 57812 1
+ 49590 57930
= 57976 57977
spec 49606 57807 49607
spec 57978 57809 57979
subst 57814 57825 57816 57975 57980
subst 57814 57816 57696 57822 57981
* 57808 266
* 57812 243
= 57984 57976
= 243 1
+ 117 51
spec 13045 51 13046
= 1 57279
= 57279 1
s 34448
= 57283 198
refl 57991
law 57993
subst 57992 34448 117 43985 57994
addS 117 0
law 57996
subst 57990 57991 266 57995 57997
refl 57987
law 57999
subst 57989 57987 266 57998 58000
subst 57986 57987 57809 57988 58001
refl 57983
law 58003
subst 57985 266 57809 58002 58004
* 1 243
= 57689 58006
= 57688 1
+ 64 57677
+ 58009 17
+ 20296 57698
+ 58011 1
+ 20296 57725
= 58012 58013
spec 50525 57677 50526
spec 58014 17 58015
= 57688 18340
= 57687 1
* 1 57735
* 5 25
+ 20296 59
= 58020 58021
spec 73 5 57172
spec 58022 5368 58023
= 57687 59
= 3798 1
= 3798 42
refl 1809
law 58028
subst 58027 1719 5368 29715 58029
subst 58026 49602 57735 57742 58030
refl 1812
law 58032
subst 58025 1809 57735 58031 58033
subst 58018 58019 58009 58024 58034
refl 1813
law 58036
subst 58017 1812 58009 58035 58037
subst 58008 58010 57808 58016 58038
refl 1814
law 58040
subst 58007 1813 57808 58039 58041
subst 57806 57983 57810 58005 58042
subst 57806 57810 57696 57982 58043
refl 1815
law 58045
subst 57805 1814 57696 58044 58046
subst 57692 57697 57686 57804 58047
subst 57691 1815 57686 58048 58046
+ 57680 57735
+ 57677 58050
+ 48896 58051
+ 64 58052
+ 17 58053
+ 17 23757
+ 57701 58055
+ 57698 58056
+ 48934 58057
+ 20296 58058
+ 117 58059
= 58060 1
+ 17 58052
+ 64 58062
+ 117 58058
+ 20296 58064
= 58065 49624
= 58064 1
+ 17 58051
+ 48896 58068
+ 117 58057
+ 48934 58070
= 58071 48963
= 58070 1
+ 17 58050
+ 57677 58074
+ 117 58056
+ 57698 58076
= 58077 57725
= 58076 1
+ 57680 57736
+ 117 58055
+ 57701 58081
= 58082 57732
refl 58080
law 58084
subst 58083 57736 57682 57737 58085
+ 117 57732
+ 57701 118
= 58087 58088
spec 18211 57680 18212
spec 58089 57735 58090
subst 58079 58080 57683 58086 58091
refl 58075
law 58093
subst 58078 58074 57683 58092 58094
+ 117 57725
+ 57698 118
= 58096 58097
spec 18211 57677 18212
spec 58098 58050 58099
subst 58073 58075 57684 58095 58100
refl 58069
law 58102
subst 58072 58068 57684 58101 58103
+ 117 48963
+ 48934 118
= 58105 58106
spec 18211 48896 18212
spec 58107 58051 58108
subst 58067 58069 57685 58104 58109
refl 58063
law 58111
subst 58066 58062 57685 58110 58112
+ 117 49624
+ 20296 118
= 58114 58115
spec 18211 64 18212
spec 58116 58052 58117
subst 58061 58063 57686 58113 58118
= 57675 118
= 57674 1
+ 1 13126
+ 51 58122
* 58123 57735
+ 5 48903
+ 51 58125
* 58126 58055
= 58127 1
+ 48896 57834
+ 64 58129
+ 57735 58130
+ 48934 57836
+ 20296 58132
+ 58055 58133
= 58134 1
+ 57680 5368
+ 57677 58136
+ 48896 58137
+ 64 58138
+ 5 58139
+ 57701 23757
+ 57698 58141
+ 48934 58142
+ 20296 58143
+ 17 58144
= 58145 1
+ 5 58138
+ 64 58147
+ 17 58143
+ 20296 58149
= 58150 49624
= 58149 1
+ 5 58137
+ 48896 58153
+ 17 58142
+ 48934 58155
= 58156 48963
= 58155 1
+ 5 58136
+ 57677 58159
+ 17 58141
+ 57698 58161
= 58162 57725
+ 17 57732
+ 57701 25
= 58164 58165
spec 18305 57680 18306
spec 58166 5368 58167
refl 58160
law 58169
subst 58163 58159 58050 58168 58170
+ 17 57725
+ 57698 25
= 58172 58173
spec 18305 57677 18306
spec 58174 58136 58175
subst 58158 58160 58051 58171 58176
refl 58154
law 58178
subst 58157 58153 58051 58177 58179
+ 17 48963
+ 48934 25
= 58181 58182
spec 18305 48896 18306
spec 58183 58137 58184
subst 58152 58154 58052 58180 58185
refl 58148
law 58187
subst 58151 58147 58052 58186 58188
+ 17 49624
+ 20296 25
= 58190 58191
spec 18305 64 18306
spec 58192 58138 58193
subst 58146 58148 58053 58189 58194
+ 5368 58130
+ 5 58196
+ 23757 58133
+ 17 58198
= 58199 25
= 58198 1
+ 5368 58129
+ 64 58202
+ 23757 58132
+ 20296 58204
= 58205 49624
= 58204 1
+ 5368 57834
+ 48896 58208
+ 23757 57836
+ 48934 58210
= 58211 48963
= 58210 1
+ 5368 57680
+ 57677 58214
+ 23757 57701
+ 57698 58216
= 58217 57725
spec 29430 57680 29431
refl 58215
law 58220
subst 58218 58214 58136 58219 58221
+ 23757 57725
+ 57698 29428
= 58223 58224
+ 29390 8
+ 29390 1
+ 5 58227
= 58226 58228
all 58229
spec 34 5368 6095
spec 58230 57677 58231
spec 58225 57680 58232
subst 58213 58215 58137 58222 58233
refl 58209
law 58235
subst 58212 58208 58137 58234 58236
+ 23757 48963
+ 48934 29428
= 58238 58239
spec 58230 48896 58231
spec 58240 57834 58241
subst 58207 58209 58138 58237 58242
refl 58203
law 58244
subst 58206 58202 58138 58243 58245
+ 23757 49624
+ 20296 29428
= 58247 58248
spec 58230 64 58231
spec 58249 58129 58250
subst 58201 58203 58139 58246 58251
refl 58197
law 58253
subst 58200 58196 58139 58252 58254
+ 58055 1
+ 17 29428
= 58256 58257
spec 18330 5368 18331
spec 58258 58130 58259
subst 58135 58197 58140 58255 58260
subst 58135 58140 58053 58195 58261
* 51 57735
* 58122 57735
+ 58263 58264
* 51 58055
* 58125 58055
+ 58266 58267
= 58268 1
+ 57735 58264
+ 58055 58267
= 58271 58256
= 58267 1
+ 48896 57680
+ 58009 58274
+ 48934 57701
+ 58011 58276
= 58277 1
+ 57677 58274
+ 64 58279
+ 57698 58276
+ 20296 58281
= 58282 49624
+ 57698 48963
+ 48934 57725
= 58284 58285
+ 57777 1
+ 5 58287
= 57780 58288
all 58289
spec 34 57677 6095
spec 58290 48896 58291
spec 58286 57680 58292
refl 58280
law 58294
subst 58283 58279 58129 58293 58295
spec 58014 58274 58015
subst 58278 58280 58130 58296 58297
* 13126 57735
+ 58019 58299
* 5 58055
* 48903 58055
+ 58301 58302
= 58303 1
+ 58009 58299
+ 58011 58302
= 58306 58012
= 58302 1
* 13126 5
* 13126 5368
+ 58309 58310
* 48903 17
* 48903 23757
+ 58312 58313
= 58314 1
+ 48896 58310
+ 48934 58313
= 58317 48963
= 58313 1
* 117 5368
* 1 58320
* 132 23757
* 5 58322
= 58323 59
= 58322 1
* 1719 117
* 3797 132
= 58327 24029
refl 58326
law 58329
subst 58328 1719 5368 29715 58330
= 1 58327
* 3797 1
* 132 1640
= 58333 58334
spec 49382 17 49383
spec 58335 117 58336
subst 58332 58326 58320 58337 58330
subst 58325 58326 57884 58331 58338
subst 58325 57884 57679 57893 58339
refl 58321
law 58341
subst 58324 58320 57679 58340 58342
* 48903 1
* 5 3739
= 58344 58345
spec 85 117 29454
spec 58346 5368 58347
subst 58319 58321 57680 58343 58348
refl 58316
law 58350
subst 58318 58310 57680 58349 58351
+ 1 58313
= 58314 58353
= 58312 1
* 5 151
= 58356 59
spec 29713 5 29714
refl 26940
law 58359
subst 58357 153 26850 58358 58360
spec 58346 5 58347
subst 58355 26940 48896 58361 58362
refl 58311
law 58364
subst 58354 58309 48896 58363 58365
subst 58315 58316 58274 58352 58366
* 48903 25
+ 58312 58344
= 58368 58369
* 29339 8
* 29339 5
* 29339 1
+ 58372 58373
= 58371 58374
all 58375
spec 74 13126 6095
spec 58376 5 58377
spec 58370 5368 58378
subst 58308 58311 58274 58367 58379
refl 58305
law 58381
subst 58307 58299 58274 58380 58382
+ 1 58302
= 58303 58384
refl 58300
law 58386
subst 58385 58019 58009 58024 58387
subst 58304 58305 58275 58383 58388
* 58125 1
+ 59 58344
= 58390 58391
spec 79 13126 57197
spec 58392 57735 58393
subst 58273 58300 58275 58389 58394
subst 58273 58275 58130 58298 58395
refl 58270
law 58397
subst 58272 58264 58130 58396 58398
+ 1 58267
= 58268 58400
= 58266 1
* 51 5368
+ 379 58403
* 51 23757
+ 5878 58405
= 58406 1
+ 5 58403
+ 17 58405
= 58409 25
spec 56 5368 6095
refl 58408
law 58412
subst 58410 58403 5368 58411 58413
+ 1 58405
= 58406 58415
refl 58404
law 58417
subst 58416 379 5 18267 58418
subst 58407 58408 57735 58414 58419
* 51 25
+ 5878 55
= 58421 58422
spec 18280 5 18281
spec 58423 5368 58424
subst 58402 58404 57735 58420 58425
refl 58265
law 58427
subst 58401 58263 57735 58426 58428
subst 58269 58270 58131 58399 58429
* 58126 1
+ 55 58390
= 58431 58432
spec 13106 58122 13107
spec 58433 57735 58434
subst 58128 58265 58131 58430 58435
subst 58128 58131 58053 58262 58436
* 58123 1809
* 58126 3798
= 58439 58431
refl 58438
law 58441
subst 58440 1809 57735 58031 58442
* 1 3798
= 57674 58444
= 1940 1
+ 58122 51
+ 58125 51
= 58448 1
+ 51 13126
+ 1 58450
+ 5 378
= 58452 13134
spec 34 1 6095
spec 33 51 58454
spec 58453 13126 58455
+ 13126 51
+ 1 58457
+ 48903 51
+ 5 58459
= 58460 8
+ 48903 1
+ 1 48903
= 58462 58463
spec 15 13126 6095
spec 58464 51 58465
refl 58458
law 58467
subst 58461 58457 58450 58466 58468
+ 58125 1
+ 5 58462
= 58470 58471
spec 22 13126 25704
spec 58472 51 58473
subst 58449 58458 58451 58469 58474
subst 58449 58451 58123 58456 58475
s 58122
= 1 58448
+ 58122 0
s 58479
+ 58125 0
s 58481
= 58482 198
add0 58122
law 58484
refl 58480
law 58486
subst 58483 58479 58122 58485 58487
addS 58122 0
law 58489
subst 58449 58480 58477 58488 58490
refl 58447
law 58492
subst 58478 58447 58477 58491 58493
= 1940 198
= 251 1
* 57809 1
* 57258 5
= 58498 1
+ 55 1640
+ 379 3737
= 58501 1
+ 1 1640
+ 5 3737
= 58504 8
refl 58503
law 58506
subst 58505 1640 13126 34864 58507
+ 1 3737
= 58501 58509
refl 58500
law 58511
subst 58510 55 1 18273 58512
subst 58502 58503 58122 58508 58513
* 57258 1
+ 55 3739
= 58515 58516
spec 13106 117 13107
spec 58517 1 58518
subst 58499 58500 58122 58514 58519
= 251 64
refl 271
law 58522
subst 58521 266 57809 58002 58523
subst 58496 58497 58122 58520 58524
refl 1808
law 58526
subst 58495 271 58122 58525 58527
subst 58446 58477 58447 58494 58528
subst 58446 58447 58123 58476 58529
refl 1810
law 58531
subst 58445 1808 58123 58530 58532
subst 58121 58438 58124 58443 58533
subst 58121 58124 58053 58437 58534
refl 1811
law 58536
subst 58120 1810 58053 58535 58537
subst 57676 58054 57686 58119 58538
subst 57676 57686 1815 58049 58539
gen 58540
gen 58541
gen 58542
gen 58543
mp 1820 57673 58544
intro 58545
imp 1789 56566
all 58547
imp 58548 89
all 58549
imp 58550 89
imp 209 58551
all 58552
spec 58552 1 6095
spec 97 1 6095
mp 97 58554 58555
intro 58556
imp 283 56566
all 58558
imp 58559 89
all 58560
imp 58561 89
imp 239 58562
imp 58552 58563
all 58564
imp 1416 1798
all 58566
imp 58567 89
all 58568
imp 58569 89
imp 102 58570
ind 58552
s 44484
* 58573 1
* 299 0
s 58575
= 58574 58576
imp 58577 89
all 58578
imp 58579 89
imp 1416 58580
all 58581
spec 58568 0 6095
mp 58582 58583 39449
intro 58584
intro 58585
mp 58571 58572 58586
spec 56508 5 56509
mp 107 58588 56511
mp 239 58589 6095
mp 209 6095 58590
* 419 17
s 58592
= 56576 58593
imp 58594 89
all 58595
imp 58596 89
imp 44957 58597
all 58598
imp 58599 89
all 58600
imp 58601 89
* 1750 5
= 58603 56752
imp 58604 89
all 58605
imp 58606 89
imp 58607 89
all 58608
* 1864 5
= 58610 56764
imp 58611 89
all 58612
imp 58613 89
imp 58614 89
all 58615
imp 58616 89
imp 3765 58617
imp 34312 58618
imp 56098 58619
imp 3853 58620
imp 44475 56136
imp 1631 58622
all 58623
* 1959 5
s 56790
= 58625 58626
imp 58627 89
all 58628
imp 58629 89
imp 58630 89
all 58631
imp 58632 89
imp 239 58633
imp 37524 58634
imp 58624 58635
imp 6207 58636
all 58637
= 59 399
imp 58639 89
all 58640
imp 58641 89
imp 1734 58642
imp 1631 58643
all 58644
* 1991 5
* 55443 1
s 58647
= 58646 58648
imp 58649 89
all 58650
imp 58651 89
imp 58652 89
all 58653
imp 58654 89
imp 239 58655
imp 1745 58656
imp 58645 58657
imp 40411 58658
all 58659
all 58660
spec 1766 117 6095
spec 58661 17 58662
spec 58638 17 58663
spec 58621 5 58664
mp 1730 58665 6095
mp 1741 58666 6095
mp 34308 58667 34352
mp 2012 58668 6095
* 42532 17
s 58670
= 56899 58671
imp 58672 89
all 58673
imp 58674 89
imp 601 58675
all 58676
imp 58677 89
all 58678
imp 58679 89
* 56330 1
* 43066 17
s 58682
= 58681 58683
imp 58684 89
all 58685
imp 58686 89
imp 4515 58687
all 58688
imp 58689 89
all 58690
imp 58691 89
* 132 58671
+ 58693 17
* 42532 58694
s 58695
= 56899 58696
imp 58697 89
all 58698
imp 58699 89
imp 601 58700
all 58701
* 17 56752
+ 58703 1
spec 58690 58704 6095
* 1991 1
= 58706 5
imp 58707 89
all 58708
imp 58709 89
s 56971
* 56625 58711
* 117 58711
+ 58713 5
* 419 58714
s 58715
= 1 58696
* 42532 1
s 58718
* 132 58719
+ 58720 1
* 42532 58721
s 58722
* 56875 58719
= 58723 58724
* 43066 1
s 58726
* 5 58727
+ 58728 1
* 43066 58729
s 58730
* 43066 5
s 58732
* 58733 58727
= 58731 58734
all 58735
spec 1777 419 6095
spec 58736 117 58737
spec 58725 5 58738
refl 58716
law 58740
subst 58717 58716 58712 58739 58741
imp 6670 89
* 56875 58671
= 56899 58744
imp 58745 89
all 58746
imp 58747 89
* 43066 245
s 58749
= 58706 58750
imp 58751 89
all 58752
imp 58753 89
* 58750 5
= 58706 58755
imp 58756 89
all 58757
imp 58758 89
imp 58754 58759
= 56834 17
imp 58761 89
all 58762
imp 58763 89
= 56834 69
imp 58765 89
all 58766
imp 58767 89
imp 58764 58768
all 58769
* 198 417
s 58771
spec 1651 58772 6095
spec 58770 56625 58773
spec 58760 58711 58774
= 58681 58750
imp 58776 89
all 58777
imp 58778 89
imp 4220 58779
spec 58780 1 6095
spec 214 132 38834
spec 1653 132 38836
mp 601 58783 6095
mp 46205 58782 58784
mp 58743 58785 6095
mp 3806 58781 58786
mp 56903 58775 58787
mp 58748 6095 58788
intro 58789
* 43066 117
s 58791
* 58750 58792
= 58681 58793
imp 58794 89
all 58795
imp 58796 89
subst 6844 1 132 6095 6852
* 523 399
s 58799
* 58800 1
= 58801 5
imp 58802 89
all 58803
imp 58804 89
* 58711 56625
= 1 58744
* 56875 1
* 1 56875
= 58808 58809
spec 66 56625 6095
spec 58810 58711 58811
refl 58712
law 58813
subst 58807 58712 58806 58812 58814
* 55413 1
= 58816 58671
imp 58817 89
all 58818
imp 58819 89
= 58801 58792
imp 58821 89
all 58822
imp 58823 89
* 58792 5
= 58801 58825
imp 58826 89
all 58827
imp 58828 89
imp 58824 58829
* 2190 406
s 58831
* 58832 1
= 58833 17
imp 58834 89
all 58835
imp 58836 89
= 58833 69
imp 58838 89
all 58839
imp 58840 89
imp 58837 58841
all 58842
spec 1651 55384 6095
spec 58843 58711 58844
spec 58830 56625 58845
* 55384 17
= 58847 58711
spec 58818 17 6095
mp 58848 58849 6095
intro 58850
mp 58820 58846 58851
subst 58805 58806 58712 58815 58852
subst 58797 132 1 58798 58853
mp 58748 6095 58854
intro 58855
mp 58743 58790 58856
intro 58857
dne 58858
subst 58710 58712 58716 58742 58859
intro 58860
gen 58861
mp 58702 58705 58862
intro 58863
mp 58692 6095 58864
intro 58865
gen 58866
mp 58606 6095 58867
intro 58868
dne 58869
mp 58680 6095 58870
intro 58871
gen 58872
mp 58609 58669 58873
intro 58874
dne 58875
mp 58602 6095 58876
intro 58877
gen 58878
mp 58550 58591 58879
intro 58880
dne 58881
intro 58882
intro 58883
gen 58884
mp 58565 58587 58885
mp 58553 58557 58886
intro 58887
intro 58888
gen 58889
gen 58890
mp 1807 58546 58891
intro 58892
s 153
* 17 58894
+ 58895 5
* 117 58896
s 58897
= 58898 1
* 17 17
* 5 58900
* 1 58901
+ 26045 20296
+ 58902 58903
+ 51 58904
s 1719
* 58906 58894
= 1 58907
= 58907 1
+ 51 20296
+ 51 26045
* 58910 58911
+ 51 5368
+ 51 26850
* 58913 58914
= 58915 1
+ 58902 20296
+ 58911 58917
* 5 57679
+ 58919 5368
+ 58914 58920
= 58921 1
+ 26045 58917
+ 51 58923
+ 26850 58920
+ 51 58925
= 58926 378
+ 58919 1
+ 26850 58928
+ 58919 26859
= 58929 58930
+ 5366 8
+ 5366 1
+ 5 58933
= 58932 58934
all 58935
spec 34 26045 6095
spec 58936 58902 58937
spec 58931 20296 58938
refl 58924
law 58940
subst 58927 58923 58904 58939 58941
+ 58914 1
+ 51 26859
= 58943 58944
spec 13136 26045 13137
spec 58945 58917 58946
subst 58922 58924 58905 58942 58947
* 51 58911
* 20296 58911
+ 58949 58950
* 51 58914
* 5368 58914
+ 58952 58953
= 58954 1
+ 58911 58950
+ 58914 58953
= 58957 58943
= 58953 1
+ 20296 58902
+ 5368 1
+ 1 5368
= 58961 58962
spec 15 20296 6095
spec 58963 58902 58964
* 20296 26045
+ 57950 58966
* 5368 51
* 5368 26850
+ 58968 58969
= 58970 1
+ 20296 58966
+ 5368 58969
= 58973 58961
= 58969 1
* 1 58900
* 5 58976
* 5 57678
* 17 58978
= 58979 1
* 64 58900
spec 49592 58900 49593
* 59 58900
* 69 57678
* 1 57678
= 58984 58985
refl 58983
law 58987
subst 58986 59 64 49636 58988
= 1 58984
spec 84 58900 49641
subst 58990 58983 58977 58991 58988
subst 58980 58983 58981 58989 58992
subst 58980 58981 58902 58982 58993
* 17 26045
* 5 58995
* 117 26850
* 17 58997
= 58998 70
= 58997 1
* 26045 17
spec 29503 17 29504
* 70 17
* 153 117
= 59004 13126
refl 59003
law 59006
subst 59005 70 26045 26936 59007
= 1 59004
spec 29515 17 29521
subst 59009 59003 58995 59010 59007
subst 59000 59003 59001 59008 59011
subst 59000 59001 58976 59002 59012
refl 58996
law 59014
subst 58999 58995 58976 59013 59015
spec 29574 26045 29577
subst 58975 58996 58977 59016 59017
subst 58975 58977 58902 58994 59018
refl 58972
law 59020
subst 58974 58966 58902 59019 59021
+ 1 58969
= 58970 59023
spec 53 20296 6095
refl 58967
law 59026
subst 59024 57950 20296 59025 59027
subst 58971 58972 58960 59022 59028
* 5368 378
+ 58968 29572
= 59030 59031
* 23757 8
* 23757 5
+ 59034 57889
= 59033 59035
all 59036
spec 74 20296 6095
spec 59037 51 59038
spec 59032 26045 59039
subst 58959 58967 58960 59029 59040
subst 58959 58960 58917 58965 59041
refl 58956
law 59043
subst 58958 58950 58917 59042 59044
+ 1 58953
= 58954 59046
= 58952 1
+ 13196 26893
+ 13196 26896
= 59050 1
+ 51 26893
+ 51 26896
= 59053 378
refl 59052
law 59055
subst 59054 26893 26045 26910 59056
= 59050 26914
refl 59049
law 59059
subst 59058 13196 51 13207 59060
subst 59051 59052 58911 59057 59061
* 51 378
+ 13196 55
= 59063 59064
spec 18280 51 18281
spec 59065 26045 59066
subst 59048 59049 58911 59062 59067
refl 58951
law 59069
subst 59047 58949 58911 59068 59070
subst 58955 58956 58918 59045 59071
* 58913 1
+ 55 29572
= 59073 59074
spec 13106 20296 13107
spec 59075 58911 59076
subst 58916 58951 58918 59072 59077
subst 58916 58918 58905 58948 59078
* 58910 1768
* 58913 58894
= 59081 59073
= 58894 1
+ 26045 51
+ 1 26850
= 26859 59085
spec 15 26045 6095
spec 59086 51 59087
s 26045
+ 26850 51
= 1 59090
= 59090 1
+ 26045 0
s 59093
+ 26850 0
s 59095
= 59096 198
add0 26045
law 59098
refl 59094
law 59100
subst 59097 59093 26045 59099 59101
addS 26045 0
law 59103
subst 59092 59094 59089 59102 59104
refl 59084
law 59106
subst 59091 59084 59089 59105 59107
= 58894 198
refl 1768
law 59110
subst 59109 70 26045 26936 59111
subst 59083 59089 59084 59108 59112
subst 59083 59084 58911 59088 59113
refl 59080
law 59115
subst 59082 1768 58911 59114 59116
* 1 58894
= 58907 59118
= 58906 1
+ 20296 51
spec 58963 51 58964
s 20296
+ 5368 51
= 1 59124
= 59124 1
+ 20296 0
s 59127
+ 5368 0
s 59129
= 59130 198
add0 20296
law 59132
refl 59128
law 59134
subst 59131 59127 20296 59133 59135
addS 20296 0
law 59137
subst 59126 59128 59123 59136 59138
refl 59121
law 59140
subst 59125 59121 59123 59139 59141
= 58906 198
refl 1773
law 59144
subst 59143 69 20296 20313 59145
subst 59120 59123 59121 59142 59146
subst 59120 59121 58910 59122 59147
refl 1774
law 59149
subst 59119 1773 58910 59148 59150
subst 58909 59080 58912 59117 59151
subst 58909 58912 58905 59079 59152
subst 58908 1774 58905 59153 59150
+ 58904 51
+ 26850 5368
+ 58919 59156
+ 59157 51
= 59158 1
+ 51 58903
+ 58902 59160
+ 58919 378
+ 51 58928
= 59162 59163
* 17 57700
+ 59165 8
+ 59165 1
+ 5 59167
= 59166 59168
all 59169
spec 34 58902 6095
spec 59170 51 59171
spec 59164 58903 59172
+ 58903 51
+ 58902 59174
+ 59156 51
+ 58919 59176
= 59177 58928
= 59176 1
+ 26045 58910
+ 26850 378
= 59181 58944
spec 58936 51 58937
spec 59182 20296 59183
+ 26045 59121
+ 26850 59124
= 59186 26859
refl 59185
law 59188
subst 59187 59121 58910 59122 59189
+ 59156 1
+ 26850 58961
= 59191 59192
+ 5366 5
+ 59194 1
= 59195 58932
all 59196
spec 23 26045 6095
spec 59197 20296 59198
spec 59193 51 59199
subst 59179 59185 59180 59190 59200
subst 59179 59180 59160 59184 59201
refl 59175
law 59203
subst 59178 59174 59160 59202 59204
+ 59157 1
+ 58919 59191
= 59206 59207
+ 59165 5
+ 59209 1
= 59210 59166
all 59211
spec 23 58902 6095
spec 59212 58903 59213
spec 59208 51 59214
subst 59159 59175 59161 59205 59215
subst 59159 59161 58905 59173 59216
s 58904
= 1 59158
+ 58904 0
s 59220
+ 59157 0
s 59222
= 59223 198
add0 58904
law 59225
refl 59221
law 59227
subst 59224 59220 58904 59226 59228
addS 58904 0
law 59230
subst 59159 59221 59218 59229 59231
refl 59155
law 59233
subst 59219 59155 59218 59232 59234
= 58898 198
= 58897 1
* 1 20296
+ 59238 5
+ 1 59239
* 17 59240
* 5 5368
+ 59242 17
+ 5 59243
* 117 59244
= 59245 1
* 17 59239
+ 70 59247
* 117 59243
+ 153 59249
= 59250 1
+ 26045 59247
+ 26850 59249
= 59253 26859
= 59249 1
* 17 59238
+ 59256 69
* 117 59242
+ 59258 1719
= 59259 1
+ 58902 69
+ 58919 1719
= 59262 58928
refl 59261
law 59264
subst 59263 69 20296 20313 59265
+ 1 1719
= 59259 59267
= 59258 1
* 17 20296
* 1 59270
* 5 58320
= 59272 59
= 58320 1
* 20296 17
spec 29574 17 29577
* 69 17
= 58326 13126
refl 59277
law 59279
subst 59278 69 20296 20313 59280
= 1 58326
spec 29588 17 29589
subst 59282 59277 59270 59283 59280
subst 59274 59277 59275 59281 59284
subst 59274 59275 58901 59276 59285
refl 59271
law 59287
subst 59273 59270 58901 59286 59288
* 26045 20296
spec 29503 20296 29504
* 70 20296
* 153 5368
= 59293 57677
refl 59292
law 59295
subst 59294 70 26045 26936 59296
= 1 59293
spec 29515 20296 29521
subst 59298 59292 59256 59299 59296
subst 59269 59292 59290 59297 59300
subst 59269 59290 59271 59291 59301
subst 59269 59271 58902 59289 59302
refl 59257
law 59304
subst 59268 59256 58902 59303 59305
subst 59260 59261 58917 59266 59306
+ 59242 1
* 117 59308
+ 59258 1640
= 59309 59310
spec 26985 59238 26986
spec 59311 5 59312
subst 59255 59257 58917 59307 59313
refl 59252
law 59315
subst 59254 59247 58917 59314 59316
+ 1 59249
= 59250 59318
refl 59248
law 59320
subst 59319 70 26045 26936 59321
subst 59251 59252 58923 59317 59322
spec 26981 59239 26987
subst 59246 59248 58923 59323 59324
subst 59246 58923 58904 58939 59325
= 58897 1640
= 58896 1
+ 59239 1
+ 59243 5
= 59330 1
+ 59238 13
+ 59242 8
+ 5 59308
= 59333 59334
* 17 23757
+ 59336 8
+ 59336 1
+ 5 59338
= 59337 59339
all 59340
spec 34 59238 6095
spec 59341 1 59342
spec 59335 5 59343
+ 59238 8
+ 59242 18
= 59346 59308
refl 59345
law 59348
subst 59347 8 13 18288 59349
+ 59243 1
+ 59242 25
= 59351 59352
+ 59336 5
+ 59354 1
= 59355 59337
all 59356
spec 23 59238 6095
spec 59357 5 59358
spec 59353 1 59359
subst 59331 59345 59332 59350 59360
subst 59331 59332 59240 59344 59361
= 58896 13
= 58895 1
* 5 58911
* 17 58914
= 59366 1
+ 5 59238
spec 18286 59238 18287
* 5 26045
+ 47233 59370
* 17 26850
+ 57126 59372
= 59373 1
+ 5 59370
+ 17 59372
= 59376 25
= 59372 1
* 64 17
spec 49592 17 49593
* 59 17
* 69 117
= 59382 13126
refl 59381
law 59384
subst 59383 59 64 49636 59385
= 1 59382
spec 84 17 49641
subst 59387 59381 59370 59388 59385
subst 59378 59381 59379 59386 59389
subst 59378 59379 59238 59380 59390
refl 59375
law 59392
subst 59377 59370 59238 59391 59393
+ 1 59372
= 59373 59395
refl 59371
law 59397
subst 59396 47233 5 57144 59398
subst 59374 59375 59368 59394 59399
spec 57151 26045 57152
subst 59367 59371 59368 59400 59401
subst 59367 59368 59239 59369 59402
= 58895 70
refl 1769
law 59405
subst 59404 1768 58911 59114 59406
subst 59364 59365 59239 59403 59407
refl 1770
law 59409
subst 59363 1769 59239 59408 59410
subst 59328 59329 59240 59362 59411
refl 1771
law 59413
subst 59327 1770 59240 59412 59414
subst 59237 59241 58904 59326 59415
refl 1772
law 59417
subst 59236 1771 58904 59416 59418
subst 58899 59218 59155 59235 59419
subst 58899 59155 58905 59217 59420
subst 58899 58905 1774 59154 59421
gen 59422
gen 59423
gen 59424
mp 1778 58893 59425
intro 59426
* 38368 5
* 55384 1
s 59429
= 59428 59430
imp 59431 89
all 59432
imp 59433 89
imp 59434 89
all 59435
imp 59436 89
= 58 245
imp 59438 89
all 59439
spec 56097 198 6095
spec 1622 1 6095
mp 1622 59441 59442
spec 34161 117 34166
+ 198 5
= 59445 17
spec 1787 5 6095
+ 6 17
= 59448 1
+ 51 13
+ 173 5
= 1 59451
= 59451 1
+ 51 17
+ 59454 5
= 59455 1
+ 51 18
= 59457 378
refl 13134
law 59459
subst 59458 8 13 18288 59460
+ 59454 1
+ 51 25
= 59462 59463
spec 13136 5 13137
spec 59464 1 59465
subst 59456 13134 59450 59461 59466
= 59451 13
= 173 1
+ 5 51
spec 18286 51 18287
+ 17 51
= 1 59472
= 59472 1
s 21638
s 34447
= 59476 198
refl 59475
law 59478
subst 59477 21638 5 21640 59479
addS 5 0
law 59481
subst 59474 59475 6 59480 59482
refl 59470
law 59484
subst 59473 59470 6 59483 59485
subst 59469 59470 13102 59471 59486
refl 7
law 59488
subst 59468 6 13102 59487 59489
subst 59453 13133 59450 59467 59490
subst 59452 7 59450 59491 59489
+ 378 5
spec 13136 1 13137
spec 13135 5 59494
= 59448 42
= 6 1
spec 15 1 6095
spec 14 51 59498
= 1 59470
= 59470 1
s 39414
= 59475 198
add0 1
law 59504
refl 59502
law 59506
subst 59503 39414 1 59505 59507
addS 1 0
law 59509
subst 59501 59502 198 59508 59510
refl 45333
law 59512
subst 59500 45333 198 59511 59513
subst 59497 45333 378 59499 59514
refl 59445
law 59516
subst 59496 198 378 59515 59517
subst 59449 59493 59450 59495 59518
subst 59449 59450 7 59492 59519
subst 59449 7 17 6095 59520
mp 59446 59447 59521
intro 59522
mp 1789 59444 59523
mp 2389 59524 6095
mp 3765 59443 59525
* 38690 5
s 58816
= 59527 59528
imp 59529 89
all 59530
imp 59531 89
imp 59532 89
all 59533
imp 59534 89
* 38368 1
* 38367 38367
* 38367 59537
s 59538
= 59536 59539
imp 59540 89
all 59541
= 378 38367
imp 59543 89
all 59544
imp 59545 89
spec 1717 1746 6095
spec 54144 245 54145
mp 44423 59548 54147
mp 6207 59549 6095
mp 59546 59547 59550
* 401 5
s 58801
= 59552 59553
imp 59554 89
all 59555
imp 59556 89
imp 59557 89
all 59558
imp 59559 89
* 243 17
* 243 38689
* 59561 59562
+ 59563 5
* 38690 59564
= 59565 59528
imp 59566 89
all 59567
imp 59568 89
* 266 38367
* 44500 59570
+ 59571 1
spec 59558 59572 6095
* 38368 59572
* 55384 59571
s 59575
= 59574 59576
spec 59567 59571 6095
= 59565 1
* 38368 59571
+ 59580 59536
* 38690 59563
+ 59582 59527
= 59583 1
+ 59580 59539
* 38689 38689
* 38689 59586
s 59587
+ 59582 59588
= 59589 1
* 1863 59571
s 59591
+ 59580 59592
* 38408 59563
s 59594
+ 59582 59595
= 59596 1
+ 38368 1863
* 59598 59571
s 59599
+ 38690 38408
* 59601 59563
s 59602
* 1 59563
s 59604
= 59603 59605
= 1 55413
= 55413 1
+ 266 173
* 59609 417
s 59610
+ 243 266
* 59612 424
s 59613
= 59614 1
+ 38367 1863
s 59616
= 1 59601
+ 38690 1
+ 38689 1
s 59620
= 59619 59621
spec 11 38367 6095
spec 59622 1863 59623
refl 59598
law 59625
subst 59618 59598 59617 59624 59626
= 59614 198
* 59612 1
+ 254 271
= 59629 59630
+ 246 5
* 59632 1
+ 47367 59
= 59633 59634
all 59635
spec 80 266 6095
spec 59636 173 59637
spec 59631 417 59638
refl 59611
law 59640
subst 59628 59610 59616 59639 59641
subst 59615 59617 59598 59627 59642
s 20969
= 55413 59644
s 3229
= 1 59612
addS 266 17
law 59648
refl 59609
law 59650
subst 59647 59609 59646 59649 59651
= 246 198
+ 243 117
= 1 59654
refl 3229
law 59656
subst 59655 3229 132 6095 59657
refl 243
law 59659
subst 59653 132 3229 59658 59660
subst 57278 59646 59609 59652 59661
refl 55384
law 59663
subst 59645 243 59609 59662 59664
subst 59608 59611 59598 59643 59665
subst 59607 55384 59598 59666 59664
refl 59600
law 59668
subst 59606 59598 55384 59667 59669
+ 59580 59591
s 59671
+ 59582 59594
s 59673
= 59674 198
= 1 59602
* 59601 1
* 38690 1
* 38408 1
+ 59678 59679
= 59677 59680
+ 401 5
* 59682 1
* 401 1
+ 59684 59
= 59683 59685
all 59686
spec 80 38368 6095
spec 59687 1863 59688
spec 59681 59571 59689
refl 59599
law 59691
subst 59676 59599 59671 59690 59692
refl 59672
law 59694
subst 59675 59671 59599 59693 59695
addS 59580 59591
law 59697
subst 59597 59672 59600 59696 59698
subst 59597 59600 59576 59670 59699
+ 59582 198
= 59589 59701
= 1 59594
= 59594 1
* 173 44500
* 417 59570
* 59705 59706
* 424 59562
* 1 59708
= 59709 59587
* 266 59561
= 1 59711
= 59711 1
* 266 635
* 243 54750
= 59715 254
refl 59714
law 59717
subst 59716 635 417 6095 59718
+ 59242 26850
+ 20296 59720
+ 5 59721
= 1 59715
= 59715 1
+ 5 20296
* 57809 59725
* 57258 57681
= 59727 1
+ 59725 59720
+ 57681 1
+ 17 58961
= 59730 59731
spec 18330 20296 18331
spec 59732 59720 59733
* 51 59725
* 117 59725
+ 59735 59736
* 51 57681
* 132 57681
+ 59738 59739
= 59740 1
+ 59725 59736
+ 57681 59739
= 59743 59730
= 59739 1
+ 26850 59242
+ 1 5366
= 58933 59747
spec 15 26850 6095
spec 59748 59242 59749
* 117 20296
+ 153 59751
* 132 5368
+ 151 59753
= 59754 1
+ 26850 59751
+ 5366 59753
= 59757 58933
= 59753 1
* 5 1719
* 17 3797
= 59761 70
refl 59760
law 59763
subst 59762 1719 5368 29715 59764
* 26850 17
* 5366 1
* 17 3739
= 59767 59768
spec 29575 117 29576
spec 59769 17 59770
* 153 17
* 151 117
= 59773 13126
refl 59772
law 59775
subst 59774 153 26850 58358 59776
= 1 59773
* 151 1
* 132 70
= 59779 59780
spec 49382 5 49383
spec 59781 17 59782
subst 59778 59772 59751 59783 59776
subst 59759 59772 59766 59777 59784
subst 59759 59766 59760 59771 59785
subst 59759 59760 59242 59765 59786
refl 59756
law 59788
subst 59758 59751 59242 59787 59789
+ 1 59753
= 59754 59791
refl 59752
law 59793
subst 59792 153 26850 58358 59794
subst 59755 59756 59746 59790 59795
* 132 25
+ 151 3739
= 59797 59798
* 245 8
+ 4692 4694
= 59800 59801
all 59802
spec 74 117 6095
spec 59803 5 59804
spec 59799 20296 59805
subst 59745 59752 59746 59796 59806
subst 59745 59746 59720 59750 59807
refl 59742
law 59809
subst 59744 59736 59720 59808 59810
+ 1 59739
= 59740 59812
= 59738 1
+ 379 20308
+ 5878 58403
= 59816 1
+ 5 20308
+ 17 58403
= 59819 25
refl 59818
law 59821
subst 59820 20308 20296 20309 59822
+ 1 58403
= 59816 59824
refl 59815
law 59826
subst 59825 379 5 18267 59827
subst 59817 59818 59725 59823 59828
spec 58423 20296 58424
subst 59814 59815 59725 59829 59830
refl 59737
law 59832
subst 59813 59735 59725 59831 59833
subst 59741 59742 59729 59811 59834
spec 58517 59725 58518
subst 59728 59737 59729 59835 59836
subst 59728 59729 59722 59734 59837
* 57809 635
* 57258 54750
= 59840 58515
= 54750 1
* 59454 5
* 57809 17
= 59844 1
+ 379 69
+ 5878 1719
= 59847 1
+ 5 69
+ 17 1719
= 59850 25
refl 59849
law 59852
subst 59851 69 20296 20313 59853
= 59847 59267
refl 59846
law 59856
subst 59855 379 5 18267 59857
subst 59848 59849 59725 59854 59858
= 58497 58500
spec 13106 17 13107
spec 59860 5 59861
subst 59845 59846 59725 59859 59862
= 54750 26045
= 266 1
spec 18341 51 18342
= 1 57987
= 57987 1
= 57991 198
refl 59476
law 59870
subst 59869 34447 17 34458 59871
addS 17 0
law 59873
subst 59868 59476 173 59872 59874
refl 59472
law 59876
subst 59867 59472 173 59875 59877
subst 59865 59472 59454 59866 59878
refl 635
law 59880
subst 59864 173 59454 59879 59881
subst 59842 59843 59725 59863 59882
refl 59839
law 59884
subst 59841 635 59725 59883 59885
* 1 54750
= 59715 59887
subst 59888 266 57809 58002 59718
subst 59724 59839 59726 59886 59889
subst 59724 59726 59722 59838 59890
subst 59723 59714 59722 59891 59718
+ 5 26850
* 59454 59893
+ 17 5366
* 57809 59895
= 59896 1
+ 20296 59242
+ 59893 59898
+ 5368 59336
+ 59895 59900
= 59901 1
+ 26850 59898
+ 5 59903
+ 5366 59900
+ 17 59905
= 59906 25
= 59905 1
+ 20296 59746
+ 5366 59336
+ 5368 59910
= 59911 58961
refl 59909
law 59913
subst 59912 59746 59720 59750 59914
+ 5366 58961
+ 5368 58933
= 59916 59917
+ 29378 8
+ 5 29620
= 59919 59920
all 59921
spec 34 26850 6095
spec 59922 20296 59923
spec 59918 59242 59924
subst 59908 59909 59721 59915 59925
refl 59904
law 59927
subst 59907 59903 59721 59926 59928
+ 59895 1
+ 17 58933
= 59930 59931
spec 18330 26850 18331
spec 59932 59898 59933
subst 59902 59904 59722 59929 59934
* 51 59893
* 17 59893
+ 59936 59937
* 51 59895
* 117 59895
+ 59939 59940
= 59941 1
+ 59893 59937
+ 59895 59940
= 59944 59930
= 59940 1
+ 69 59372
* 117 5366
+ 1719 59948
= 59949 1
+ 20296 59372
+ 5368 59948
= 59952 58961
= 59948 1
* 20296 117
spec 29574 117 29577
* 1719 132
= 59957 24029
refl 59382
law 59959
subst 59958 69 20296 20313 59960
= 1 59957
spec 29588 117 29589
subst 59962 59382 59372 59963 59960
subst 59954 59382 59955 59961 59964
subst 59954 59955 59242 59956 59965
refl 59951
law 59967
subst 59953 59372 59242 59966 59968
+ 1 59948
= 59949 59970
refl 59947
law 59972
subst 59971 69 20296 20313 59973
subst 59950 59951 59898 59969 59974
* 117 25
+ 1719 1640
= 59976 59977
spec 26985 5 26986
spec 59978 26850 59979
subst 59946 59947 59898 59975 59980
refl 59943
law 59982
subst 59945 59937 59898 59981 59983
+ 1 59940
= 59941 59985
= 59939 1
+ 379 26896
* 51 5366
+ 5878 59989
= 59990 1
+ 5 26896
+ 17 59989
= 59993 25
spec 56 26850 6095
refl 59992
law 59996
subst 59994 26896 26850 59995 59997
+ 1 59989
= 59990 59999
refl 59988
law 60001
subst 60000 379 5 18267 60002
subst 59991 59992 59893 59998 60003
spec 58423 26850 58424
subst 59987 59988 59893 60004 60005
refl 59938
law 60007
subst 59986 59936 59893 60006 60008
subst 59942 59943 59899 59984 60009
spec 59860 59893 59861
subst 59897 59938 59899 60010 60011
subst 59897 59899 59722 59935 60012
* 59454 44500
* 57809 59561
= 60015 58497
= 59561 1
* 57809 5
* 57258 17
= 60019 1
+ 379 153
+ 5878 151
= 60022 1
+ 5 153
+ 17 151
= 60025 25
refl 60024
law 60027
subst 60026 153 26850 58358 60028
+ 1 151
= 60022 60030
refl 60021
law 60032
subst 60031 379 5 18267 60033
subst 60023 60024 59893 60029 60034
spec 58517 5 58518
subst 60020 60021 59893 60035 60036
= 59561 26045
refl 44500
law 60039
subst 60038 266 57809 58002 60040
subst 60017 60018 59893 60037 60041
refl 60014
law 60043
subst 60016 44500 59893 60042 60044
* 1 59561
= 59711 60046
refl 59705
law 60048
subst 60047 173 59454 59879 60049
subst 59713 60014 59894 60045 60050
subst 59713 59894 59722 60013 60051
subst 59713 59722 59714 59892 60052
subst 59713 59714 38367 59719 60053
subst 59712 59705 38367 60054 60049
* 38689 1
= 60056 59587
= 1 59708
= 59708 1
* 417 266
* 60060 38367
* 424 243
* 60062 38689
* 1 38689
= 60063 60064
spec 48223 266 48224
refl 60061
law 60067
subst 60065 60060 38367 60066 60068
= 1 60063
* 60062 1
* 424 254
= 60071 60072
spec 49800 266 49801
spec 60073 38367 60074
subst 60070 60061 59706 60075 60068
subst 60059 60061 59537 60069 60076
refl 59706
law 60078
subst 60058 59706 59537 60077 60079
refl 59538
law 60081
subst 60057 59537 59706 60080 60082
subst 59710 38367 59705 60055 60083
* 59561 1
* 38408 60085
* 59711 29171
= 60086 60087
* 55368 59
* 251 3863
= 60089 60090
all 60091
* 48177 59
* 2120 70
= 60093 60094
all 60095
all 60096
spec 1725 173 6095
spec 60097 417 60098
spec 60092 44500 60099
spec 60088 59570 60100
subst 59704 59707 59538 60084 60101
refl 59591
law 60103
subst 59703 59591 59538 60102 60104
refl 59585
law 60106
subst 59702 59538 59591 60105 60107
subst 59590 59593 59576 59700 60108
+ 59582 1
= 59583 60110
refl 59581
law 60112
subst 60111 59536 59539 6095 60113
subst 59584 59585 59576 60109 60114
+ 59563 1
* 38690 60116
+ 59582 59678
= 60117 60118
* 401 8
+ 59552 59684
= 60120 60121
all 60122
spec 74 38368 6095
spec 60123 59571 60124
spec 60119 1 60125
subst 59579 59581 59576 60115 60126
mp 59577 59578 60127
intro 60128
mp 59569 59573 60129
intro 60130
mp 59560 6095 60131
intro 60132
gen 60133
mp 59542 59551 60134
intro 60135
dne 60136
mp 59535 6095 60137
intro 60138
gen 60139
mp 59440 59526 60140
intro 60141
dne 60142
mp 59437 6095 60143
intro 60144
gen 60145
mp 238 6095 60146
intro 60147
dne 60148
intro 60149
intro 60150
intro 60151
intro 60152
gen 60153
gen 60154
gen 60155
gen 60156
mp 1767 59427 60157
intro 60158
* 3797 69
= 60160 1
* 117 83
* 117 69
* 132 60163
= 60164 1
* 117 49591
* 151 153
= 1 60167
spec 59781 70 59782
refl 1721
law 60170
subst 60168 1721 60166 60169 60171
= 60164 3739
= 60163 1
* 17 153
= 1 60175
= 60175 1
= 60175 70
refl 49591
law 60179
subst 60178 70 26045 26936 60180
subst 60177 59370 59238 59391 60181
subst 60176 49591 59238 60182 60180
* 17 64
= 59751 1
* 1 69
= 59760 59
refl 60186
law 60188
subst 60187 69 20296 20313 60189
* 26045 5
spec 29503 5 29504
* 70 5
= 59772 26045
refl 60193
law 60195
subst 60194 70 26045 26936 60196
= 1 59772
spec 29515 5 29521
subst 60198 60193 60184 60199 60196
subst 60185 60193 60191 60197 60200
subst 60185 60191 60186 60192 60201
subst 60185 60186 59238 60190 60202
= 60163 1640
refl 83
law 60205
subst 60204 59 64 49636 60206
subst 60174 60184 59238 60203 60207
subst 60174 59238 49591 60183 60208
refl 60162
law 60210
subst 60173 83 49591 60209 60211
subst 60165 60166 1721 60172 60212
spec 58335 59 58336
subst 60161 60162 1721 60213 60214
gen 60215
gen 60216
gen 60217
gen 60218
mp 1726 60159 60219
intro 60220
* 17 58900
s 60222
= 2147 60223
imp 60224 89
all 60225
imp 60226 89
s 59
* 6 60228
= 60229 1712
spec 60225 60228 6095
s 64
* 198 60232
* 1 1
* 1 60234
s 60235
= 60233 60236
* 6 5
s 60238
* 42843 60239
= 60240 1
+ 60234 60235
+ 60234 60242
+ 60234 60243
+ 1 60244
+ 1 60245
+ 1 60246
+ 51 60247
+ 51 60248
* 198 198
* 198 60250
s 60251
* 6 6
* 6 60253
s 60254
= 1 60255
= 60255 1
+ 60248 51
+ 1710 1711
+ 1710 60259
+ 1710 60260
+ 5 60261
+ 5 60262
+ 5 60263
+ 51 60264
+ 60265 51
= 60266 1
+ 60247 51
+ 51 60268
+ 60264 51
+ 51 60270
= 60271 378
= 60270 1
+ 51 60246
+ 1 60274
spec 58453 60246 58455
+ 60246 51
+ 1 60277
+ 60263 51
+ 5 60279
= 60280 8
= 60279 1
+ 51 60245
+ 1 60283
spec 58453 60245 58455
+ 60245 51
+ 1 60286
+ 60262 51
+ 5 60288
= 60289 8
= 60288 1
+ 51 60244
+ 1 60292
spec 58453 60244 58455
+ 60244 51
+ 1 60295
+ 60261 51
+ 5 60297
= 60298 8
= 60297 1
+ 51 60243
+ 60234 60301
+ 1710 378
+ 1710 1
+ 51 60304
= 60303 60305
+ 58900 8
+ 58900 1
+ 5 60308
= 60307 60309
all 60310
spec 34 60234 6095
spec 60311 51 60312
spec 60306 60243 60313
+ 60243 51
+ 60234 60315
+ 60260 51
+ 1710 60317
= 60318 60304
= 60317 1
+ 51 60242
+ 60234 60321
spec 60306 60242 60313
+ 60242 51
+ 60234 60324
+ 60259 51
+ 1710 60326
= 60327 60304
= 60326 1
+ 51 60235
+ 60234 60330
spec 60306 60235 60313
+ 60235 51
+ 60234 60333
+ 1711 51
+ 1710 60335
= 60336 60304
+ 1711 1
+ 1 1711
= 60338 60339
spec 15 60235 6095
spec 60340 51 60341
refl 60334
law 60343
subst 60337 60333 60330 60342 60344
+ 60259 1
+ 1710 60338
= 60346 60347
+ 58900 5
+ 60349 1
= 60350 60307
all 60351
spec 23 60234 6095
spec 60352 60235 60353
spec 60348 51 60354
subst 60329 60334 60331 60345 60355
subst 60329 60331 60321 60332 60356
refl 60325
law 60358
subst 60328 60324 60321 60357 60359
+ 60260 1
+ 1710 60346
= 60361 60362
spec 60352 60242 60353
spec 60363 51 60364
subst 60320 60325 60322 60360 60365
subst 60320 60322 60301 60323 60366
refl 60316
law 60368
subst 60319 60315 60301 60367 60369
+ 60261 1
+ 1710 60361
= 60371 60372
spec 60352 60243 60353
spec 60373 51 60374
subst 60300 60316 60302 60370 60375
subst 60300 60302 60292 60314 60376
refl 60296
law 60378
subst 60299 60295 60292 60377 60379
+ 60262 1
+ 5 60371
= 60381 60382
spec 22 60244 25704
spec 60383 51 60384
subst 60291 60296 60293 60380 60385
subst 60291 60293 60283 60294 60386
refl 60287
law 60388
subst 60290 60286 60283 60387 60389
+ 60263 1
+ 5 60381
= 60391 60392
spec 22 60245 25704
spec 60393 51 60394
subst 60282 60287 60284 60390 60395
subst 60282 60284 60274 60285 60396
refl 60278
law 60398
subst 60281 60277 60274 60397 60399
+ 60264 1
+ 5 60391
= 60401 60402
spec 22 60246 25704
spec 60403 51 60404
subst 60273 60278 60275 60400 60405
subst 60273 60275 60248 60276 60406
refl 60269
law 60408
subst 60272 60268 60248 60407 60409
+ 60265 1
+ 51 60401
= 60411 60412
spec 13136 60247 13137
spec 60413 51 60414
subst 60267 60269 60249 60410 60415
s 60248
= 1 60266
+ 60248 0
s 60419
+ 60265 0
s 60421
= 60422 198
add0 60248
law 60424
refl 60420
law 60426
subst 60423 60419 60248 60425 60427
addS 60248 0
law 60429
subst 60267 60420 60417 60428 60430
refl 60258
law 60432
subst 60418 60258 60417 60431 60433
= 60255 198
= 60254 1
+ 1 60234
+ 1 60437
+ 51 60438
* 378 60439
+ 5 1710
+ 5 60441
+ 51 60442
* 13102 60443
= 60444 1
+ 1 60243
+ 60439 60446
+ 5 60260
+ 60443 60448
= 60449 1
+ 60438 60446
+ 51 60451
+ 60442 60448
+ 51 60453
= 60454 378
= 60453 1
+ 60437 60446
+ 1 60457
+ 60441 60448
+ 5 60459
= 60460 8
= 60459 1
+ 60234 60446
+ 1 60463
+ 1710 60448
+ 5 60465
= 60466 8
+ 1710 8
+ 5 60304
= 60468 60469
spec 60311 1 60312
spec 60470 60243 60471
refl 60464
law 60473
subst 60467 60463 60245 60472 60474
+ 60441 1
= 60476 60469
spec 22 60234 25704
spec 60477 60446 60478
subst 60462 60464 60246 60475 60479
refl 60458
law 60481
subst 60461 60457 60246 60480 60482
+ 60442 1
+ 5 60476
= 60484 60485
spec 22 60437 25704
spec 60486 60446 60487
subst 60456 60458 60247 60483 60488
refl 60452
law 60490
subst 60455 60451 60247 60489 60491
+ 60443 1
+ 51 60484
= 60493 60494
spec 13136 60438 13137
spec 60495 60446 60496
subst 60450 60452 60248 60492 60497
* 51 60439
* 1 60439
+ 60499 60500
* 51 60443
* 5 60443
+ 60502 60503
= 60504 1
+ 60439 60500
+ 60443 60503
= 60507 60493
= 60503 1
* 1 60438
+ 52 60510
* 5 60442
+ 47233 60512
= 60513 1
+ 1 60510
+ 5 60512
= 60516 8
= 60512 1
* 1 60437
+ 60234 60519
* 5 60441
+ 1710 60521
= 60522 60304
* 5 8
+ 1710 59
= 60524 60525
spec 73 1 57172
spec 60526 60234 60527
refl 60520
law 60529
subst 60523 60519 60242 60528 60530
spec 60526 60437 60527
subst 60518 60520 60243 60531 60532
refl 60515
law 60534
subst 60517 60510 60243 60533 60535
+ 1 60512
= 60513 60537
refl 60511
law 60539
subst 60538 52 1 47236 60540
subst 60514 60515 60446 60536 60541
spec 57186 60438 57187
subst 60509 60511 60446 60542 60543
refl 60506
law 60545
subst 60508 60500 60446 60544 60546
+ 1 60503
= 60504 60548
= 60502 1
* 51 60438
+ 13196 60551
* 51 60442
+ 13196 60553
= 60554 1
+ 51 60551
+ 51 60553
= 60557 378
= 60553 1
* 51 60437
+ 55 60560
* 51 60441
+ 379 60562
= 60563 1
+ 1 60560
+ 5 60562
= 60566 8
= 60562 1
* 51 60234
+ 55 60569
* 51 1710
+ 379 60571
= 60572 1
+ 1 60569
+ 5 60571
= 60575 8
spec 56 60234 6095
refl 60574
law 60578
subst 60576 60569 60234 60577 60579
+ 1 60571
= 60572 60581
refl 60570
law 60583
subst 60582 55 1 18273 60584
subst 60573 60574 60437 60580 60585
spec 18279 60234 18282
subst 60568 60570 60437 60586 60587
refl 60565
law 60589
subst 60567 60560 60437 60588 60590
+ 1 60562
= 60563 60592
refl 60561
law 60594
subst 60593 55 1 18273 60595
subst 60564 60565 60438 60591 60596
spec 18279 60437 18282
subst 60559 60561 60438 60597 60598
refl 60556
law 60600
subst 60558 60551 60438 60599 60601
+ 1 60553
= 60554 60603
refl 60552
law 60605
subst 60604 13196 51 13207 60606
subst 60555 60556 60439 60602 60607
spec 59065 60438 59066
subst 60550 60552 60439 60608 60609
refl 60501
law 60611
subst 60549 60499 60439 60610 60612
subst 60505 60506 60447 60547 60613
spec 13106 1 13107
spec 13105 60439 60615
subst 60445 60501 60447 60614 60616
subst 60445 60447 60248 60498 60617
* 378 60250
* 13102 60253
= 60620 13103
= 60253 1
* 378 378
* 13102 13102
= 60624 1
+ 378 60437
spec 13135 60437 59494
* 1 378
+ 59063 60628
* 51 13102
* 5 13102
+ 60630 60631
= 60632 1
+ 378 60628
+ 13102 60631
= 60635 13133
= 60631 1
+ 52 60234
+ 47233 1710
+ 1 1710
= 60639 60640
refl 60638
law 60642
subst 60641 52 1 47236 60643
spec 57186 1 57187
subst 60637 60638 60437 60644 60645
refl 60634
law 60647
subst 60636 60628 60437 60646 60648
+ 1 60631
= 60632 60650
= 60630 1
+ 13196 379
= 60653 1
+ 51 55
+ 51 379
= 60656 378
refl 60655
law 60658
subst 60657 55 1 18273 60659
= 60653 18264
refl 59064
law 60662
subst 60661 13196 51 13207 60663
subst 60654 60655 378 60660 60664
spec 59065 1 59066
subst 60652 59064 378 60665 60666
refl 60629
law 60668
subst 60651 59063 378 60667 60669
subst 60633 60634 60626 60649 60670
spec 13105 378 60615
subst 60625 60629 60626 60671 60672
subst 60625 60626 60439 60627 60673
* 378 198
* 13102 6
= 60676 13103
refl 60675
law 60678
subst 60677 198 378 59515 60679
* 1 6
= 60253 60681
refl 60250
law 60683
subst 60682 198 378 59515 60684
subst 60622 60675 60623 60680 60685
subst 60622 60623 60439 60674 60686
refl 60619
law 60688
subst 60621 60250 60439 60687 60689
* 1 60253
= 60254 60691
refl 60251
law 60693
subst 60692 198 378 59515 60694
subst 60436 60619 60440 60690 60695
subst 60436 60440 60248 60618 60696
refl 60252
law 60698
subst 60435 60251 60248 60697 60699
subst 60257 60417 60258 60434 60700
subst 60257 60258 60249 60416 60701
subst 60256 60252 60249 60702 60699
+ 51 60437
* 13131 60704
+ 51 13102
+ 51 60441
* 60706 60707
= 60708 1
+ 1 60446
+ 51 60710
+ 60704 60711
+ 5 60448
+ 51 60713
+ 60707 60714
= 60715 1
+ 60437 60711
+ 51 60717
+ 60441 60714
+ 51 60719
= 60720 378
= 60719 1
+ 60234 60711
+ 1 60723
+ 1710 60714
+ 5 60725
= 60726 8
= 60725 1
+ 60234 60710
+ 51 60729
+ 1710 60713
+ 51 60731
= 60732 378
= 60731 1
spec 60470 60446 60471
subst 60734 60464 60246 60475 60735
refl 60730
law 60737
subst 60733 60729 60246 60736 60738
spec 60306 60710 60313
subst 60728 60730 60274 60739 60740
refl 60724
law 60742
subst 60727 60723 60274 60741 60743
spec 60477 60711 60478
subst 60722 60724 60275 60744 60745
subst 60722 60275 60248 60276 60746
refl 60718
law 60748
subst 60721 60717 60248 60747 60749
+ 60707 1
+ 51 60476
= 60751 60752
spec 13136 60437 13137
spec 60753 60711 60754
subst 60716 60718 60249 60750 60755
* 51 60704
* 378 60704
+ 60757 60758
* 51 60707
* 13102 60707
+ 60760 60761
= 60762 1
+ 60704 60758
+ 60707 60761
= 60765 60751
= 60761 1
+ 1 60242
+ 60704 60768
+ 5 60259
+ 60707 60770
= 60771 1
+ 60437 60768
+ 51 60773
+ 60441 60770
+ 51 60775
= 60776 378
= 60775 1
+ 60234 60768
+ 1 60779
+ 1710 60770
+ 5 60781
= 60782 8
spec 60470 60242 60471
refl 60780
law 60785
subst 60783 60779 60446 60784 60786
spec 60477 60768 60478
subst 60778 60780 60710 60787 60788
refl 60774
law 60790
subst 60777 60773 60710 60789 60791
spec 60753 60768 60754
subst 60772 60774 60711 60792 60793
* 1 60704
+ 60757 60795
* 5 60707
+ 60760 60797
= 60798 1
+ 60704 60795
+ 60707 60797
= 60801 60751
= 60797 1
+ 52 60519
+ 47233 60521
= 60805 1
+ 1 60519
+ 5 60521
= 60808 8
refl 60807
law 60810
subst 60809 60519 60242 60528 60811
+ 1 60521
= 60805 60813
refl 60804
law 60815
subst 60814 52 1 47236 60816
subst 60806 60807 60768 60812 60817
spec 57186 60437 57187
subst 60803 60804 60768 60818 60819
refl 60800
law 60821
subst 60802 60795 60768 60820 60822
+ 1 60797
= 60798 60824
= 60760 1
+ 13196 60560
+ 13196 60562
= 60828 1
+ 51 60560
+ 51 60562
= 60831 378
refl 60830
law 60833
subst 60832 60560 60437 60588 60834
= 60828 60592
refl 60827
law 60837
subst 60836 13196 51 13207 60838
subst 60829 60830 60704 60835 60839
spec 59065 60437 59066
subst 60826 60827 60704 60840 60841
refl 60796
law 60843
subst 60825 60757 60704 60842 60844
subst 60799 60800 60769 60823 60845
spec 13105 60704 60615
subst 60767 60796 60769 60846 60847
subst 60767 60769 60711 60794 60848
refl 60764
law 60850
subst 60766 60758 60711 60849 60851
+ 1 60761
= 60762 60853
refl 60759
law 60855
subst 60854 60757 60704 60842 60856
subst 60763 60764 60712 60852 60857
* 60706 1
+ 55 13103
= 60859 60860
spec 13106 378 13107
spec 60861 60704 60862
subst 60709 60759 60712 60858 60863
subst 60709 60712 60249 60756 60864
* 198 1
s 60866
* 13131 60867
* 60706 60239
= 60869 60859
= 60239 1
+ 60437 51
+ 60441 51
= 60873 1
+ 51 60234
+ 1 60875
spec 58453 60234 58455
+ 60234 51
+ 1 60878
+ 1710 51
+ 5 60880
= 60881 8
= 60304 60640
spec 15 60234 6095
spec 60883 51 60884
refl 60879
law 60886
subst 60882 60878 60875 60885 60887
spec 60477 51 60478
subst 60874 60879 60876 60888 60889
subst 60874 60876 60704 60877 60890
s 60437
= 1 60873
+ 60437 0
s 60894
+ 60441 0
s 60896
= 60897 198
add0 60437
law 60899
refl 60895
law 60901
subst 60898 60894 60437 60900 60902
addS 60437 0
law 60904
subst 60874 60895 60892 60903 60905
refl 60872
law 60907
subst 60893 60872 60892 60906 60908
= 60239 198
= 60238 1
* 378 1
* 13102 5
= 60913 1
+ 55 60234
+ 379 1710
= 60916 60640
refl 60915
law 60918
subst 60917 55 1 18273 60919
spec 13105 1 60615
subst 60914 60915 60437 60920 60921
= 60238 64
refl 60866
law 60924
subst 60923 198 378 59515 60925
subst 60911 60912 60437 60922 60926
refl 60867
law 60928
subst 60910 60866 60437 60927 60929
subst 60871 60892 60872 60909 60930
subst 60871 60872 60704 60891 60931
refl 60868
law 60933
subst 60870 60867 60704 60932 60934
* 1 60239
= 60240 60936
s 198
= 42843 1
+ 378 51
+ 13102 51
= 60941 1
+ 51 45333
+ 51 59470
= 60944 378
refl 60943
law 60946
subst 60945 45333 378 59499 60947
spec 13135 51 59494
subst 60942 60943 13131 60948 60949
s 378
= 1 60941
+ 378 0
s 60953
+ 13102 0
s 60955
= 60956 198
add0 378
law 60958
refl 60954
law 60960
subst 60957 60953 378 60959 60961
addS 378 0
law 60963
subst 60942 60954 60951 60962 60964
refl 60940
law 60966
subst 60952 60940 60951 60965 60967
= 42843 198
refl 60938
law 60970
subst 60969 198 378 59515 60971
subst 60939 60951 60940 60968 60972
subst 60939 60940 13131 60950 60973
* 60938 60867
refl 60975
law 60976
subst 60937 60938 13131 60974 60977
subst 60241 60868 60705 60935 60978
subst 60241 60705 60249 60865 60979
subst 60241 60249 60252 60703 60980
subst 60237 198 5 44937 60981
mp 60230 60231 60982
intro 60983
mp 60227 6095 60984
intro 60985
gen 60986
mp 201 44930 60987
intro 60988
dne 60989
intro 60990
gen 60991
mp 1718 60221 60992
intro 60993
mp 197 45570 44746
intro 60995
gen 60996
mp 1709 60994 60997
intro 60998
imp 321 89
all 61000
+ 1821 5
= 61002 17
imp 61003 89
all 61004
imp 61005 89
imp 61006 89
imp 345 61007
imp 61008 89
imp 61009 89
all 61010
imp 61011 89
* 198 5
spec 1695 61013 6095
spec 61012 17 61014
imp 353 89
all 61016
imp 61017 89
spec 61016 1 6095
= 61002 245
imp 61020 89
all 61021
imp 61022 89
imp 61023 89
imp 345 61024
imp 61025 89
imp 61026 353
* 1747 1
+ 61028 5
= 61029 417
imp 61030 89
all 61031
imp 61032 89
imp 61033 89
imp 35493 61034
imp 61035 89
imp 61036 35502
all 61037
= 314 424
imp 61039 89
all 61040
imp 61041 89
imp 61042 89
imp 303 61043
imp 61044 89
imp 61045 35512
all 61046
all 61047
spec 1700 117 6095
spec 61048 17 61049
spec 61038 5 61050
spec 61027 1 61051
mp 321 61052 6095
mp 312 61019 61053
intro 61054
mp 61018 6095 61055
intro 61056
gen 61057
mp 61001 61015 61058
intro 61059
dne 61060
gen 61061
gen 61062
gen 61063
mp 1707 60999 61064
intro 61065
mp 303 6095 6095
intro 61067
intro 61068
mp 320 6095 61069
intro 61070
dne 61071
mp 303 6095 61072
mp 318 6095 6095
intro 61074
intro 61075
mp 320 6095 61076
intro 61077
dne 61078
spec 336 1 6095
+ 56611 17
= 61081 42
= 1821 333
spec 66 299 6095
spec 61083 1 61084
refl 314
law 61086
subst 61082 313 304 61085 61087
= 1 61081
subst 61089 314 132 6095 61087
subst 14599 314 305 61088 61090
mp 306 61080 61091
intro 61092
mp 338 6095 61093
intro 61094
gen 61095
mp 317 61079 61096
intro 61097
dne 61098
mp 309 61073 61099
intro 61100
intro 61101
gen 61102
gen 61103
gen 61104
gen 61105
mp 1701 61066 61106
intro 61107
= 284 173
imp 61109 89
all 61110
imp 61111 89
imp 61112 89
imp 283 61113
imp 61114 89
imp 61115 89
all 61116
imp 61117 89
imp 1694 61118
all 61119
= 44942 0
imp 61121 89
all 61122
imp 61123 89
imp 61124 89
imp 44941 61125
imp 61126 89
imp 61127 89
all 61128
imp 61129 89
ind 1694
+ 58 0
= 61132 0
imp 61133 89
all 61134
imp 61135 89
imp 61136 89
imp 1622 61137
imp 61138 89
spec 61128 0 6095
mp 1622 6095 59442
* 198 0
+ 61142 0
= 61143 0
spec 61134 0 6095
* 6 0
+ 61146 0
= 61147 1
mul0 198
law 61149
add0 61142
law 61151
subst 61148 61142 0 61150 61152
mp 61144 61145 61153
intro 61154
mp 61136 61141 61155
intro 61156
mp 61139 61140 61157
intro 61158
mp 61130 61131 61159
+ 254 5
= 61161 266
imp 61162 89
all 61163
imp 61164 89
imp 61165 89
imp 44957 61166
imp 61167 89
imp 61168 89
all 61169
imp 61170 89
mp 1688 6095 6095
intro 61172
intro 61173
mp 1690 6095 61174
intro 61175
dne 61176
+ 47367 5
= 61178 243
imp 61179 89
all 61180
imp 61181 89
imp 61182 89
imp 601 61183
imp 61184 89
imp 61185 89
all 61186
imp 61187 89
= 6 266
imp 61189 89
= 46100 243
imp 61191 89
all 61192
imp 61193 89
+ 254 173
= 61195 266
imp 61196 89
all 61197
imp 61198 89
imp 61199 89
imp 61194 61200
imp 61201 89
spec 61186 6 6095
imp 59469 89
imp 61204 46150
imp 34090 61205
spec 215 6 6095
spec 61206 266 61207
mp 55990 61208 6095
mp 61190 61209 6095
mp 61194 6095 61210
+ 271 6
= 61212 173
spec 61197 1 6095
+ 251 173
= 61215 1
s 284
+ 251 17
s 61218
= 61219 198
refl 61217
law 61221
subst 61220 284 17 6095 61222
addS 271 5
law 61224
subst 61216 61217 173 61223 61225
mp 61213 61214 61226
intro 61227
mp 61199 61211 61228
intro 61229
mp 61202 61203 61230
intro 61231
mp 61188 6095 61232
intro 61233
+ 254 0
= 61235 266
imp 61236 89
all 61237
imp 61238 89
imp 61239 89
imp 44427 61240
imp 61241 89
spec 61186 0 6095
spec 1622 117 6095
mp 44427 6095 61244
* 266 198
+ 61246 0
= 61247 173
spec 61237 198 6095
* 243 6
+ 61250 0
= 61251 1
+ 271 266
+ 251 243
= 61254 1
+ 64 1
+ 64 173
= 61256 61257
= 1 243
= 1 173
refl 6
law 61261
subst 61260 6 266 6095 61262
refl 266
law 61264
subst 61259 266 6 61263 61265
+ 58 6
refl 61267
law 61268
subst 61258 6 266 61266 61269
subst 61255 61212 173 61226 61270
mulS 266 1
law 61272
add0 61246
law 61274
subst 61252 61246 61253 61273 61275
subst 61252 61253 173 61271 61276
mp 61248 61249 61277
intro 61278
mp 61239 61245 61279
intro 61280
mp 61242 61243 61281
intro 61282
mp 61188 6095 61283
intro 61284
mp 61190 61234 61285
intro 61286
dne 61287
mp 61188 6095 61288
intro 61289
gen 61290
mp 1687 61177 61291
intro 61292
dne 61293
intro 61294
mp 283 6095 6095
intro 61296
intro 61297
mp 1690 6095 61298
intro 61299
dne 61300
mp 283 61295 61301
mp 61171 6095 61302
intro 61303
gen 61304
mp 1693 6095 61305
intro 61306
dne 61307
intro 61308
gen 61309
mp 61120 61160 61310
gen 61311
mp 1696 61108 61312
intro 61313
imp 46155 1670
imp 1631 61315
all 61316
imp 61317 1674
imp 61318 89
imp 61319 89
imp 1631 61320
imp 61321 89
imp 61322 89
all 61323
imp 61324 89
imp 1682 61325
all 61326
imp 4892 1670
imp 1631 61328
all 61329
imp 61330 205
imp 61331 89
imp 61332 89
imp 1631 61333
imp 61334 89
imp 61335 89
all 61336
imp 61337 89
ind 1682
= 59 173
imp 61340 89
all 61341
imp 61342 89
imp 4892 61343
imp 1631 61344
all 61345
imp 107 89
imp 61346 61347
imp 61348 89
imp 61349 89
imp 1622 61350
imp 61351 89
spec 61336 198 6095
= 378 0
imp 61354 89
all 61355
imp 61356 89
spec 186 0 6095
spec 44432 1 44433
spec 44431 0 61359
mp 1631 61360 6095
mp 4892 61361 6095
mp 61357 61358 61362
intro 61363
dne 61364
intro 61365
intro 61366
gen 61367
mp 61346 6095 61368
mp 107 61369 56511
intro 61370
mp 61349 61141 61371
intro 61372
mp 61352 61353 61373
intro 61374
mp 61338 61339 61375
= 8 243
imp 61377 89
all 61378
imp 61379 89
imp 61380 1670
imp 1631 61381
all 61382
imp 1910 89
imp 61383 61384
imp 61385 89
imp 61386 89
imp 1631 61387
imp 61388 89
imp 61389 89
all 61390
imp 61391 89
* 5 173
= 378 61393
imp 61394 89
all 61395
imp 61396 89
* 17 266
= 59 61398
imp 61399 89
all 61400
imp 61401 89
imp 46155 61402
imp 1631 61403
all 61404
= 118 61393
imp 61406 89
all 61407
imp 61408 89
imp 61409 89
imp 61405 61410
imp 61411 89
imp 61412 89
imp 61397 61413
imp 61414 89
spec 61390 60681 6095
spec 1638 1 6095
spec 1637 6 61417
mp 1631 61418 6095
spec 1622 5 6095
mp 44766 61419 61420
mp 61397 6095 61421
imp 61260 89
= 70 117
imp 61424 89
all 61425
imp 61426 89
= 70 153
imp 61428 89
all 61429
imp 61430 89
imp 61427 61431
spec 1651 1 6095
spec 1650 5 61433
spec 61432 173 61434
imp 1734 1782
imp 1631 61436
spec 61437 1 6095
mp 1631 61438 6095
spec 1653 17 38836
spec 214 173 38834
mp 46155 61441 6095
mp 61423 61442 6095
mp 283 61440 61443
mp 1666 61439 61444
mp 1670 61435 61445
mp 61402 6095 61446
intro 61447
= 64 61393
spec 61400 5 6095
= 26045 61398
subst 6844 1 173 6095 6852
* 1 266
= 271 61453
spec 66 173 6095
spec 61454 5 61455
subst 61451 173 1 61452 61456
mp 61449 61450 61457
intro 61458
mp 61402 6095 61459
intro 61460
mp 61423 61448 61461
intro 61462
dne 61463
intro 61464
intro 61465
gen 61466
mp 61405 6095 61467
= 8 61393
imp 61469 89
all 61470
imp 61471 89
spec 35294 1 35295
spec 34253 60681 61473
mp 126 61474 6095
spec 1661 1 6095
spec 1660 6 61476
mp 44766 61477 61420
mp 61472 61475 61478
mp 61409 61468 61479
intro 61480
mp 61412 61422 61481
intro 61482
mp 61415 61416 61483
intro 61484
intro 61485
mp 126 6095 6095
intro 61487
intro 61488
mp 1675 6095 61489
intro 61490
dne 61491
mp 126 61486 61492
intro 61493
mp 1673 6095 6095
intro 61495
intro 61496
mp 1675 6095 61497
intro 61498
dne 61499
mp 1673 61494 61500
intro 61501
mp 1676 6095 6095
intro 61503
intro 61504
mp 1678 6095 61505
intro 61506
dne 61507
mp 1676 61502 61508
intro 61509
mp 1678 6095 55955
intro 61511
dne 61512
mp 1631 61510 61513
intro 61514
mp 1679 61515 6095
mp 61392 6095 61516
intro 61517
gen 61518
mp 1681 6095 61519
intro 61520
dne 61521
intro 61522
gen 61523
mp 61327 61376 61524
gen 61525
mp 1684 61314 61526
intro 61527
+ 57126 1
= 61529 69
imp 61530 89
all 61531
imp 61532 89
= 25 57126
imp 61534 89
all 61535
imp 61536 89
= 118 57854
imp 61538 89
all 61539
imp 61540 89
+ 57854 1
= 61542 5
imp 61543 89
all 61544
imp 61545 89
imp 61546 126
imp 61541 61547
spec 34254 47233 34255
spec 61548 59 61549
= 5 47233
imp 3813 126
spec 115 5 6095
spec 61552 47233 61553
= 1 57126
refl 47233
law 61556
subst 61555 47233 5 57144 61557
mp 61551 61554 61558
mp 61537 61550 61559
= 61542 153
imp 61561 89
all 61562
imp 61563 89
imp 1631 61564
imp 34308 61565
= 152 3737
imp 61567 89
all 61568
imp 61569 89
imp 113 61570
imp 34312 61571
all 61572
= 35087 153
imp 61574 89
all 61575
imp 61576 89
imp 113 61577
imp 44471 61578
all 61579
all 61580
spec 162 5 6095
spec 61581 5 61582
spec 61573 51 61583
spec 61566 1 61584
mp 46991 61585 55984
mp 1631 61586 6095
mp 61533 61560 61587
intro 61588
gen 61589
gen 61590
mp 1662 61528 61591
intro 61592
+ 59472 1
= 61594 59470
imp 61595 89
all 61596
imp 61597 89
= 18246 18
imp 61599 89
all 61600
imp 61601 89
imp 61602 34251
all 61603
spec 171 5 6095
spec 61604 1 61605
spec 169 51 61606
= 174 59470
imp 61608 89
all 61609
imp 61610 89
= 61594 173
imp 61612 89
all 61613
imp 61614 89
+ 57987 1
= 61616 266
imp 61617 89
all 61618
imp 61619 89
= 61616 5
imp 61621 89
all 61622
imp 61623 89
imp 34090 61624
imp 61620 61625
+ 57279 1
= 61627 17
imp 61628 89
all 61629
imp 61630 89
= 61627 5
imp 61632 89
all 61633
imp 61634 89
imp 113 61635
imp 61631 61636
all 61637
spec 130 59470 6095
spec 61638 6 61639
spec 61626 45333 61640
= 59470 6
imp 59474 61624
spec 115 59470 6095
spec 61643 6 61644
subst 61260 6 13102 59487 61262
subst 59474 13102 6 61646 59471
mp 61642 61645 61647
mp 61615 61641 61648
= 7 59470
imp 61650 89
all 61651
imp 61652 89
imp 191 34090
imp 44483 61654
spec 34103 198 34104
spec 61655 45333 61656
mp 178 61657 6095
= 198 45333
imp 59497 191
spec 115 198 6095
spec 61660 45333 61661
subst 59500 45333 378 59499 59513
subst 59497 378 45333 61663 59515
mp 61659 61662 61664
mp 61653 61658 61665
mp 61611 61649 61666
mp 61598 61607 61667
intro 61668
gen 61669
gen 61670
mp 1655 61593 61671
intro 61672
= 3739 1719
imp 61674 89
all 61675
imp 61676 89
* 117 64
= 61678 69
spec 61675 64 6095
* 132 20296
= 61681 1
* 1640 5
* 3737 17
= 61684 26045
refl 61683
law 61686
subst 61685 1640 17 6095 61687
= 1 61684
spec 49382 1 49383
spec 29518 5 61690
subst 61689 61683 61678 61691 61687
subst 61682 61683 69 61688 61692
mp 61679 61680 61693
intro 61694
mp 61677 6095 61695
intro 61696
gen 61697
mp 1643 6095 61698
intro 61699
dne 61700
intro 61701
gen 61702
gen 61703
gen 61704
mp 1652 61673 61705
intro 61706
+ 13196 1
= 61708 69
imp 61709 89
all 61710
imp 61711 89
= 378 13196
imp 61713 89
all 61714
imp 61715 89
= 61708 5
imp 61717 89
all 61718
imp 61719 89
imp 61720 1631
imp 61716 61721
spec 44432 13196 44433
spec 61722 59 61723
= 51 13196
imp 24514 1631
spec 115 51 6095
spec 61726 13196 61727
= 1 13196
refl 13196
law 61730
subst 61729 13196 51 13207 61731
mp 61725 61728 61732
mp 61716 61724 61733
= 61708 153
imp 61735 89
all 61736
imp 61737 89
imp 1631 61738
imp 1844 61739
= 56710 3737
imp 61741 89
all 61742
imp 61743 89
imp 113 61744
imp 1730 61745
all 61746
spec 56725 5 56726
spec 61747 51 61748
spec 61740 1 61749
mp 1627 61750 6095
mp 1631 61751 6095
mp 61712 61734 61752
intro 61753
intro 61754
gen 61755
gen 61756
mp 1639 61707 61757
intro 61758
gen 44772
mp 1623 61759 61760
intro 61761
= 51 622
imp 61763 89
all 61764
imp 61765 89
imp 61766 89
imp 621 61767
imp 61768 89
= 51 305
imp 61770 89
all 61771
imp 61772 89
imp 61773 89
imp 303 61774
imp 61775 89
= 51 646
imp 61777 89
all 61778
imp 61779 89
imp 61780 89
imp 644 61781
imp 61782 89
imp 61776 61783
imp 1603 61784
all 61785
all 61786
imp 61769 89
imp 61787 61788
imp 61789 89
imp 61790 89
imp 61769 61791
imp 61792 89
imp 61793 89
all 61794
imp 61795 89
spec 1616 51 6095
* 173 51
s 61798
= 7 61799
imp 61800 89
all 61801
imp 61802 89
* 1 61799
+ 61804 5
= 51 61805
imp 61806 89
all 61807
imp 61808 89
imp 61809 89
imp 61803 61810
imp 61811 89
* 638 51
s 61813
= 637 61814
imp 61815 89
all 61816
imp 61817 89
* 1 61814
+ 61819 635
= 51 61820
imp 61821 89
all 61822
imp 61823 89
imp 61824 89
imp 61818 61825
imp 61826 89
imp 61812 61827
imp 1603 61828
all 61829
all 61830
imp 45122 89
imp 61831 61832
imp 61833 89
imp 61834 89
imp 45122 61835
imp 61836 89
spec 61794 51 6095
mp 61831 6095 56033
mp 45122 61839 45351
intro 61840
mp 61834 45352 61841
intro 61842
mp 61837 61838 61843
intro 61844
mp 61796 61797 61845
intro 61846
mp 1618 61762 61847
intro 61848
imp 209 89
spec 241 1 6095
spec 240 5 61851
mp 61850 61852 6095
mp 191 6095 61853
intro 61854
dne 61855
intro 61856
gen 61857
gen 61858
mp 1599 61849 61859
intro 61860
mp 1579 6095 6095
intro 61862
intro 61863
mp 1581 6095 61864
intro 61865
dne 61866
mp 1579 51762 61867
intro 61868
mp 1581 6095 51773
intro 61870
dne 61871
mp 1412 61869 61872
intro 61873
mp 1582 6095 6095
intro 61875
intro 61876
mp 1584 6095 61877
intro 61878
dne 61879
mp 1582 61874 61880
intro 61881
mp 1584 6095 36935
intro 61883
dne 61884
mp 393 61882 61885
intro 61886
mp 1585 61887 6095
mp 609 6095 61888
intro 61889
gen 61890
mp 1587 6095 61891
intro 61892
dne 61893
mp 2384 6095 61894
intro 61895
gen 61896
mp 1590 6095 61897
intro 61898
dne 61899
intro 61900
gen 61901
gen 61902
gen 61903
mp 1595 61861 61904
intro 61905
imp 30894 89
imp 30922 14215
imp 61908 89
imp 61909 89
imp 30908 61910
imp 61911 89
imp 61912 89
all 61913
imp 61914 89
imp 61915 89
all 61916
imp 61917 89
imp 30922 51852
imp 61919 89
imp 61920 89
imp 51836 61921
imp 61922 89
imp 61923 89
all 61924
imp 61925 89
imp 61926 89
all 61927
spec 947 117 6095
mp 51866 61929 51868
imp 31119 8960
imp 61931 89
imp 61932 89
imp 31105 61933
imp 61934 89
imp 61935 89
all 61936
imp 61937 89
imp 61938 89
all 61939
imp 61940 89
imp 31185 17661
imp 61942 89
imp 61943 89
imp 31171 61944
imp 61945 89
imp 61946 89
all 61947
imp 61948 89
imp 61949 89
all 61950
imp 61951 89
imp 2281 31094
imp 61953 89
imp 61954 89
imp 393 61955
imp 61956 89
imp 61957 89
all 61958
imp 61959 89
imp 61960 89
all 61961
imp 61962 89
imp 31119 51904
imp 61964 89
imp 61965 89
imp 61963 61966
imp 61967 89
imp 61968 89
all 61969
imp 61970 89
spec 61950 5 6095
spec 61969 1 6095
imp 7054 51941
imp 61974 89
imp 61975 89
imp 51933 61976
imp 61977 89
imp 61978 89
all 61979
imp 61980 89
imp 61981 89
all 61982
imp 61983 89
imp 4010 61984
all 61985
imp 61986 89
imp 51926 61987
imp 61988 89
imp 61989 89
imp 35807 61990
imp 61991 89
imp 61992 89
all 61993
imp 61994 89
spec 30906 117 6095
imp 1130 38397
imp 61997 89
imp 61998 89
imp 38381 61999
imp 62000 89
imp 62001 89
all 62002
imp 62003 89
imp 62004 89
all 62005
imp 62006 89
imp 976 62007
all 62008
imp 62009 89
imp 51836 62010
imp 62011 89
imp 62012 89
imp 35930 62013
imp 62014 89
spec 61993 17 6095
imp 7054 38438
imp 62017 89
imp 62018 89
imp 38422 62019
imp 62020 89
imp 62021 89
all 62022
imp 62023 89
imp 62024 89
all 62025
imp 62026 89
imp 5982 62027
spec 62028 1 6095
mp 5662 62029 52013
intro 62030
gen 62031
mp 62009 51985 62032
intro 62033
mp 62012 36023 62034
intro 62035
mp 62015 62016 62036
intro 62037
mp 61995 61996 62038
intro 62039
mp 30908 6095 62040
mp 30922 6095 6095
mp 14214 62042 52132
intro 62043
mp 61909 62041 62044
intro 62045
mp 61912 61973 62046
intro 62047
mp 61971 61972 62048
intro 62049
intro 62050
mp 61919 6095 52144
intro 62052
dne 62053
mp 51851 62051 62054
intro 62055
intro 62042
intro 62057
mp 61919 6095 62058
intro 62059
dne 62060
mp 30922 62056 62061
intro 62062
mp 61920 6095 6095
intro 62064
intro 62065
mp 61922 6095 62066
intro 62067
dne 62068
mp 61920 62063 62069
intro 62070
mp 61922 6095 52166
intro 62072
dne 62073
mp 51836 62071 62074
intro 62075
mp 61923 62076 6095
mp 61952 6095 62077
intro 62078
gen 62079
mp 61925 6095 62080
intro 62081
dne 62082
mp 61941 6095 62083
intro 62084
gen 62085
mp 61928 61930 62086
intro 62087
dne 62088
intro 62089
mp 948 6095 6095
intro 62091
intro 62092
mp 950 6095 62093
intro 62094
dne 62095
mp 948 62090 62096
intro 62097
mp 950 6095 52196
intro 62099
dne 62100
mp 597 62098 62101
intro 62102
mp 951 6095 6095
intro 62104
intro 62105
mp 953 6095 62106
intro 62107
dne 62108
mp 951 62103 62109
intro 62110
mp 953 6095 36935
intro 62112
dne 62113
mp 393 62111 62114
intro 62115
mp 954 62116 6095
mp 61918 6095 62117
intro 62118
gen 62119
mp 956 6095 62120
intro 62121
dne 62122
mp 61907 6095 62123
intro 62124
gen 62125
mp 959 6095 62126
intro 62127
dne 62128
intro 62129
gen 62130
gen 62131
gen 62132
gen 62133
mp 1400 61906 62134
intro 62135
imp 2384 89
imp 6475 62137
imp 62138 89
imp 32012 89
imp 21067 89
imp 32048 62141
imp 62142 89
= 245 51
imp 2196 89
imp 62144 62145
imp 62146 89
= 2191 38329
imp 62148 89
all 62149
imp 62150 89
+ 38334 424
= 245 62152
imp 62153 89
all 62154
imp 62155 89
imp 62156 89
imp 62151 62157
imp 62158 89
imp 38342 10232
imp 62159 62160
= 174 35905
imp 62162 89
all 62163
imp 62164 89
+ 35910 17
= 417 62166
imp 62167 89
all 62168
imp 62169 89
imp 62170 89
imp 62165 62171
imp 62172 89
= 7 35905
imp 62174 89
all 62175
imp 62176 89
+ 35910 5
= 417 62178
imp 62179 89
all 62180
imp 62181 89
imp 62182 89
imp 62177 62183
imp 62184 89
imp 62185 109
imp 62173 62186
all 62187
spec 52113 0 52127
spec 62188 245 62189
spec 62161 51 62190
mp 536 62191 6095
mp 377 62192 6095
mp 62144 6095 62193
= 524 38343
imp 62195 89
all 62196
imp 62197 89
+ 38348 417
= 117 62199
imp 62200 89
all 62201
imp 62202 89
imp 62203 89
imp 62198 62204
imp 62205 89
imp 38356 14599
imp 62206 62207
spec 51742 132 51757
spec 62208 0 62209
mp 548 62210 6095
mp 393 62211 6095
mp 2196 62194 62212
intro 62213
intro 62214
mp 548 6095 6095
intro 62216
intro 62217
mp 550 6095 62218
intro 62219
dne 62220
mp 548 62215 62221
intro 62222
mp 536 6095 6095
intro 62224
intro 62225
mp 550 6095 62226
intro 62227
dne 62228
mp 536 62223 62229
intro 62230
mp 551 6095 6095
intro 62232
intro 62233
mp 553 6095 62234
intro 62235
dne 62236
mp 551 62231 62237
intro 62238
mp 522 6095 6095
intro 62240
intro 62241
mp 553 6095 62242
intro 62243
dne 62244
mp 522 62239 62245
intro 62246
mp 554 6095 6095
intro 62248
intro 62249
mp 556 6095 62250
intro 62251
dne 62252
mp 554 62247 62253
intro 62254
mp 556 6095 36935
intro 62256
dne 62257
mp 393 62255 62258
intro 62259
mp 557 6095 6095
intro 62261
intro 62262
mp 559 6095 62263
intro 62264
dne 62265
mp 557 62260 62266
intro 62267
mp 559 6095 36951
intro 62269
dne 62270
mp 377 62268 62271
intro 62272
mp 560 62273 6095
mp 62147 6095 62274
intro 62275
gen 62276
mp 562 6095 62277
intro 62278
dne 62279
mp 62143 6095 62280
intro 62281
gen 62282
mp 565 6095 62283
intro 62284
dne 62285
mp 62140 6095 62286
intro 62287
gen 62288
mp 568 6095 62289
intro 62290
dne 62291
mp 62139 6095 62292
intro 62293
gen 62294
mp 571 6095 62295
intro 62296
dne 62297
intro 62298
gen 62299
gen 62300
gen 62301
gen 62302
gen 62303
mp 581 62136 62304
intro 62305
+ 1821 17
= 62307 245
imp 62308 89
all 62309
imp 62310 89
imp 62311 89
imp 332 62312
imp 62313 89
+ 56751 117
= 62315 417
imp 62316 89
all 62317
imp 62318 89
imp 62319 89
imp 38647 62320
imp 62321 89
+ 56751 5
= 62323 417
imp 62324 89
all 62325
imp 62326 89
imp 62327 89
imp 38707 62328
imp 62329 89
imp 62330 3813
imp 62322 62331
+ 56763 17
= 62333 424
imp 62334 89
all 62335
imp 62336 89
imp 62337 89
imp 38540 62338
imp 62339 89
= 7 419
imp 62341 89
all 62342
imp 62343 89
+ 56763 5
= 62345 424
imp 62346 89
all 62347
imp 62348 89
imp 62349 89
imp 62344 62350
imp 62351 89
imp 62352 109
imp 62340 62353
all 62354
= 272 399
imp 62356 89
all 62357
imp 62358 89
imp 62359 89
imp 270 62360
imp 62361 89
= 284 399
imp 62363 89
all 62364
imp 62365 89
imp 62366 89
imp 283 62367
imp 62368 89
imp 62369 109
imp 62362 62370
all 62371
all 62372
spec 296 132 6095
spec 62373 298 62374
spec 62355 5 62375
spec 62332 1 62376
imp 38715 62330
+ 56785 5
= 62379 424
imp 62380 89
all 62381
imp 62382 89
imp 62383 89
imp 1868 62384
imp 62385 89
imp 1877 62386
all 62387
= 399 305
imp 62389 89
all 62390
imp 62391 89
imp 62392 89
imp 303 62393
imp 62394 89
= 314 399
imp 62396 89
all 62397
imp 62398 89
imp 62399 89
imp 303 62400
imp 62401 89
imp 62395 62402
all 62403
all 62404
spec 325 132 6095
spec 62405 117 62406
spec 62388 17 62407
spec 62378 5 62408
mp 341 62409 6095
mp 62314 62377 62410
spec 62378 1 62408
mp 353 62412 6095
mp 61026 62411 62413
intro 62414
intro 62415
gen 62416
gen 62417
gen 62418
gen 62419
gen 62420
mp 360 62306 62421
intro 62422
mp 311 6095 61069
intro 62424
dne 62425
mp 303 6095 62426
spec 62309 1 6095
= 61081 1
subst 62429 305 132 56541 61088
mp 315 62428 62430
intro 62431
mp 62311 6095 62432
intro 62433
gen 62434
mp 308 56534 62435
intro 62436
dne 62437
mp 318 62427 62438
intro 62439
intro 62440
gen 62441
gen 62442
gen 62443
gen 62444
mp 326 62423 62445
intro 62446
imp 256 89
all 62448
= 252 61218
= 13044 18340
imp 62451 23599
spec 44585 17 44586
spec 62452 251 62453
+ 48177 132
= 62455 1
+ 47367 117
+ 48177 117
= 62457 62458
= 416 246
imp 62460 89
all 62461
imp 62462 89
+ 2120 117
= 62464 417
+ 47367 132
= 62466 417
imp 62467 209
imp 62465 62468
imp 45942 62469
+ 726 132
= 62471 424
+ 6397 245
= 62473 424
imp 62474 209
imp 62472 62475
imp 46043 62476
all 62477
= 524 1156
imp 62479 89
all 62480
imp 62481 89
+ 2518 245
= 62483 399
+ 5625 17
= 62485 399
imp 62486 209
imp 62484 62487
imp 62482 62488
all 62489
all 62490
+ 2301 117
= 62492 406
+ 7374 17
= 62494 406
imp 62495 209
imp 62493 62496
imp 46503 62497
all 62498
all 62499
all 62500
all 44516
spec 264 245 6095
spec 62502 132 62503
spec 62501 17 62504
spec 62491 117 62505
spec 62478 1 62506
spec 62470 5 62507
mp 62463 62508 6095
mp 256 62509 6095
mp 253 62510 6095
mp 113 34063 62511
= 62455 417
= 62457 417
imp 62514 1666
imp 62513 62515
imp 29854 62516
+ 726 245
= 62518 424
+ 6397 132
= 62520 424
imp 62521 209
imp 62519 62522
imp 29956 62523
all 62524
+ 2518 417
= 62526 399
imp 62527 62487
imp 5422 62528
all 62529
all 62530
spec 62501 117 62504
spec 62531 17 62532
spec 62525 5 62533
spec 62517 1 62534
mp 250 62535 6095
mp 253 62536 6095
mp 256 62537 6095
mp 209 62512 62538
subst 3718 5 1 62539 6659
subst 6844 1 5 62540 6852
refl 61218
law 62542
subst 62459 5 1 62541 62543
= 1 62464
refl 255
law 62546
subst 62545 255 245 6095 62547
subst 10232 255 61218 62544 62548
subst 62456 245 61218 62549 6095
mp 62450 62454 62550
mp 23129 6095 62551
intro 62552
gen 62553
mp 62449 6095 62554
intro 62555
dne 62556
mp 37 6095 62557
intro 62558
gen 62559
mp 275 6095 62560
intro 62561
dne 62562
intro 62563
mp 288 6095 6095
intro 62565
intro 62566
mp 290 6095 62567
intro 62568
dne 62569
mp 288 62564 62570
intro 62571
mp 290 6095 61298
intro 62573
dne 62574
mp 283 62572 62575
intro 62576
mp 291 62577 6095
intro 62578
mp 276 6095 6095
intro 62580
intro 62581
mp 278 6095 62582
intro 62583
dne 62584
mp 276 62579 62585
intro 62586
intro 44984
intro 62588
mp 278 6095 62589
intro 62590
dne 62591
mp 270 62587 62592
intro 62593
mp 279 62594 6095
intro 62595
intro 62596
gen 62597
gen 62598
gen 62599
gen 62600
mp 297 62447 62601
intro 62602
s 62455
+ 62604 1
= 62605 62455
imp 62606 89
all 62607
imp 62608 89
spec 186 252 6095
+ 62464 1
= 62611 62455
imp 62612 89
all 62613
imp 62614 89
= 62605 62464
imp 62616 89
all 62617
imp 62618 89
+ 48179 245
s 62620
+ 62621 1
+ 48176 132
= 62622 62623
imp 62624 89
all 62625
imp 62626 89
+ 62623 1
= 62628 5
imp 62629 89
all 62630
imp 62631 89
= 62622 5
imp 62633 89
all 62634
imp 62635 89
imp 62632 62636
imp 62627 62637
* 2190 132
+ 62639 417
s 62640
+ 62641 1
= 62642 17
imp 62643 89
all 62644
imp 62645 89
= 62642 5
imp 62647 89
all 62648
imp 62649 89
imp 113 62650
imp 62646 62651
all 62652
s 252
spec 130 62654 6095
spec 62653 255 62655
spec 62638 252 62656
+ 48177 246
+ 62658 1
= 62659 62464
imp 62660 89
all 62661
imp 62662 89
= 62605 62658
imp 62664 89
all 62665
imp 62666 89
+ 48179 523
= 62622 62668
imp 62669 89
all 62670
imp 62671 89
+ 62668 1
= 62673 5
imp 62674 89
all 62675
imp 62676 89
imp 62677 62636
imp 62672 62678
spec 62653 61254 62655
spec 62679 255 62680
+ 48177 243
+ 62682 1
= 62683 62658
imp 62684 89
all 62685
imp 62686 89
= 62605 62682
imp 62688 89
all 62689
imp 62690 89
+ 48179 246
= 62622 62692
imp 62693 89
all 62694
imp 62695 89
+ 62692 1
= 62697 5
imp 62698 89
all 62699
imp 62700 89
imp 62701 62636
imp 62696 62702
+ 251 266
spec 62653 62704 62655
spec 62703 61254 62705
= 62654 62704
= 62604 1
imp 62708 62636
spec 115 62654 6095
spec 62709 62704 62710
= 1 62682
addS 251 117
law 62713
refl 62704
law 62715
subst 62712 62704 62654 62714 62716
mp 62707 62711 62717
mp 62691 62706 62718
+ 48177 1
= 62720 48177
imp 62721 89
all 62722
imp 62723 89
+ 48179 1
= 62725 48179
imp 62726 89
all 62727
imp 62728 89
+ 48179 5
= 62697 62730
imp 62731 89
all 62732
imp 62733 89
imp 44646 62734
imp 62729 62735
+ 62639 1
= 62737 62639
imp 62738 89
all 62739
imp 62740 89
+ 62639 17
+ 62742 1
+ 62639 5
= 62743 62744
imp 62745 89
all 62746
imp 62747 89
imp 113 62748
imp 62741 62749
all 62750
+ 55187 1
= 62752 117
imp 62753 89
all 62754
imp 62755 89
+ 55187 17
+ 62757 1
= 62758 140
imp 62759 89
all 62760
imp 62761 89
imp 113 62762
imp 62756 62763
all 62764
all 62765
spec 149 251 6095
spec 62766 251 62767
spec 62751 266 62768
spec 62736 243 62769
spec 97 251 6095
mp 62724 62770 62771
mp 250 62772 6095
mp 62687 62719 62773
mp 62667 62681 62774
+ 2120 1
= 62776 62464
imp 62777 89
all 62778
imp 62779 89
= 62659 2120
imp 62781 89
all 62782
imp 62783 89
= 62673 48176
imp 62785 89
all 62786
imp 62787 89
+ 48176 1
= 62789 5
imp 62790 89
all 62791
imp 62792 89
imp 62793 62677
imp 62788 62794
+ 62639 2190
+ 62796 1
= 62797 17
imp 62798 89
all 62799
imp 62800 89
= 62797 5
imp 62802 89
all 62803
imp 62804 89
imp 113 62805
imp 62801 62806
all 62807
spec 130 61254 6095
spec 62808 254 62809
spec 62795 255 62810
* 246 173
+ 62812 1
= 62813 2120
imp 62814 89
all 62815
imp 62816 89
= 62659 62812
imp 62818 89
all 62819
imp 62820 89
* 523 266
= 62673 62822
imp 62823 89
all 62824
imp 62825 89
+ 62822 1
= 62827 5
imp 62828 89
all 62829
imp 62830 89
imp 62831 62677
imp 62826 62832
spec 62808 61250 62809
spec 62833 254 62834
= 61254 61250
= 62658 1
imp 62837 62677
spec 115 61254 6095
spec 62838 61250 62839
= 1 62812
mulS 243 5
law 62842
refl 61250
law 62844
subst 62841 61250 61254 62843 62845
mp 62836 62840 62846
mp 62821 62835 62847
= 62827 726
imp 62849 89
all 62850
imp 62851 89
imp 34090 62852
imp 54471 62853
= 2191 2190
imp 62855 89
all 62856
imp 62857 89
+ 47370 1
= 62859 2518
imp 62860 89
all 62861
imp 62862 89
imp 113 62863
imp 62858 62864
all 62865
+ 39029 1
= 62867 153
imp 62868 89
all 62869
imp 62870 89
imp 113 62871
imp 30261 62872
all 62873
all 62874
spec 162 243 6095
spec 62875 243 62876
spec 62866 6 62877
spec 62854 1 62878
mp 54467 62879 54503
mp 191 62880 6095
mp 62817 62848 62881
mp 62784 62811 62882
= 255 255
spec 62778 17 6095
mp 62884 62885 62547
intro 62886
mp 62780 62883 62887
mp 62663 62775 62888
mp 62619 62657 62889
= 255 252
= 62464 1
imp 62892 62632
spec 115 255 6095
spec 62893 252 62894
= 1 62455
refl 252
law 62897
subst 62896 252 245 6095 62898
subst 62892 245 252 62899 6095
mp 62891 62895 62900
mp 62615 62890 62901
mp 62609 62610 62902
intro 62903
mp 191 62904 61853
intro 62905
dne 62906
intro 62907
intro 62908
intro 62909
gen 62910
gen 62911
gen 62912
gen 62913
gen 62914
gen 62915
mp 265 62603 62916
intro 62917
imp 6844 89
spec 214 5 38834
mp 209 62920 35166
spec 61552 1 61553
subst 6844 1 5 6095 6852
mp 109 62922 62923
mp 113 6095 62924
intro 62925
mp 62919 62921 62926
intro 62927
gen 62928
gen 62929
mp 242 62918 62930
intro 62931
imp 122 89
= 226 225
* 117 198
= 225 62935
imp 62936 46195
imp 2389 62937
= 62935 226
imp 62939 3812
imp 34251 62940
all 62941
spec 231 5 6095
spec 62942 17 62943
spec 62938 1 62944
imp 61384 1734
spec 211 17 6095
spec 62946 5 62947
mp 62933 62948 6095
mp 1745 62945 62949
* 117 6
= 1 62951
refl 225
law 62953
subst 62952 225 226 6095 62954
mp 62934 62950 62955
subst 3718 5 17 62956 6659
mp 37 6095 62957
intro 62958
= 62935 225
imp 62960 23129
imp 137 62961
* 132 198
= 62963 226
imp 62964 23761
imp 34974 62965
all 62966
spec 231 17 6095
spec 62967 5 62968
spec 62962 1 62969
mp 122 62970 6095
mp 227 62971 6095
mp 37 6095 62972
intro 62973
mp 62933 62959 62974
intro 62975
dne 62976
intro 62977
gen 62978
gen 62979
gen 62980
mp 235 62932 62981
intro 62982
= 60681 0
= 132 133
= 1 34585
refl 34448
law 62987
subst 62986 34448 117 43985 62988
subst 62985 0 1 34451 62989
subst 22307 118 17 6095 62990
intro 62991
= 61256 0
= 49624 0
imp 62994 196
spec 223 64 6095
spec 62995 1 62996
+ 20296 5
= 62998 1
= 1 61393
mulS 1 5
law 63001
refl 60681
law 63003
subst 63000 60681 61256 63002 63004
subst 62999 60681 0 6095 63005
mp 62993 62997 63006
mp 196 62992 63007
intro 63008
+ 62951 60681
+ 62951 0
= 63010 63011
+ 1 61393
= 63013 39414
= 61393 0
imp 63014 63015
+ 1 61398
= 63017 13
= 61398 5
imp 63018 63019
all 63020
spec 46 60681 6095
spec 63021 0 63022
spec 63016 62951 63023
* 132 173
+ 63025 61393
= 63026 1
* 118 6
* 18245 173
= 63029 1
* 17 6
* 117 173
= 63032 1
+ 63025 0
= 1 63034
add0 62951
law 63036
refl 63011
law 63038
subst 63035 63011 62951 63037 63039
= 1 63025
refl 62951
law 63042
subst 63041 62951 63031 6095 63043
subst 63033 62951 63011 63040 63044
* 1 173
= 63029 63046
refl 63028
law 63048
subst 63047 118 17 6095 63049
subst 63030 63031 63011 63045 63050
+ 26850 117
+ 64 63052
+ 1 63053
= 1 63029
* 18340 13102
* 34064 59454
= 63057 1
+ 1 64
+ 63059 63052
+ 59725 1
+ 5 49624
= 63061 63062
spec 22 64 25704
spec 63063 63052 63064
* 1 13102
* 117 13102
+ 63066 63067
* 5 59454
* 132 59454
+ 63069 63070
= 63071 1
+ 63059 63067
+ 59725 63070
= 63074 63061
= 63070 1
+ 117 26850
spec 13045 26850 13046
+ 57854 153
* 132 51
+ 63080 151
= 63081 1
+ 117 153
+ 132 151
= 63084 133
refl 63083
law 63086
subst 63085 153 26850 58358 63087
= 63081 60030
spec 53 117 6095
refl 63079
law 63091
subst 63089 57854 117 63090 63092
subst 63082 63083 63077 63088 63093
* 132 378
+ 63080 3739
= 63095 63096
spec 59803 51 59804
spec 63097 5 63098
subst 63076 63079 63077 63094 63099
subst 63076 63077 63052 63078 63100
refl 63073
law 63102
subst 63075 63067 63052 63101 63103
+ 1 63070
= 63071 63105
= 63069 1
+ 52 64
+ 47233 20296
+ 1 20296
= 63109 63110
refl 63108
law 63112
subst 63111 52 1 47236 63113
spec 57186 5 57187
subst 63107 63108 63059 63114 63115
refl 63068
law 63117
subst 63106 63066 63059 63116 63118
subst 63072 63073 63060 63104 63119
* 34064 1
+ 59 3739
= 63121 63122
spec 79 117 57197
spec 63123 13102 63124
subst 63058 63068 63060 63120 63125
subst 63058 63060 63054 63065 63126
* 18340 6
* 34064 173
= 63129 63121
refl 63128
law 63131
subst 63130 6 13102 59487 63132
spec 13045 1 13046
subst 63047 118 18340 63134 63049
subst 63030 63128 63056 63133 63135
subst 63030 63056 63054 63127 63136
subst 63055 63028 63054 63137 63049
+ 63052 63059
+ 5366 132
+ 63140 59725
= 63141 1
+ 64 117
+ 1 63143
+ 26850 63144
+ 20296 132
+ 5 63146
+ 5366 63147
= 63148 1
+ 26850 63143
+ 1 63150
+ 5366 63146
+ 5 63152
= 63153 8
+ 5366 49624
+ 20296 58933
= 63155 63156
spec 59922 64 59923
spec 63157 117 63158
refl 63151
law 63160
subst 63154 63150 63053 63159 63161
spec 59922 1 59923
spec 58935 63143 63163
subst 63149 63151 63054 63162 63164
+ 117 63059
+ 26850 63166
+ 132 59725
+ 5366 63168
= 63169 58933
= 63168 1
+ 117 64
+ 1 63172
+ 132 20296
+ 5 63174
= 63175 8
spec 13045 64 13046
refl 63173
law 63178
subst 63176 63172 63143 63177 63179
spec 18210 64 18237
subst 63171 63173 63144 63180 63181
refl 63167
law 63183
subst 63170 63166 63144 63182 63184
+ 63140 1
+ 5366 133
= 63186 63187
+ 29378 5
+ 63189 1
= 63190 59919
all 63191
spec 23 26850 6095
spec 63192 117 63193
spec 63188 63059 63194
subst 63142 63167 63145 63185 63195
subst 63142 63145 63054 63165 63196
+ 63052 60681
+ 63140 61393
= 63199 63186
= 61393 1
= 61393 59
subst 63202 6 13102 59487 63004
subst 63201 63066 63059 63116 63203
refl 63198
law 63205
subst 63200 60681 63059 63204 63206
= 63026 63013
= 63025 1
= 63025 3739
subst 63210 6 13102 59487 63043
subst 63209 63067 63052 63101 63211
refl 63010
law 63213
subst 63208 62951 63052 63212 63214
subst 63027 63198 63139 63207 63215
subst 63027 63139 63054 63197 63216
subst 63027 63054 63028 63138 63217
subst 63027 63028 63011 63051 63218
mp 63012 63024 63219
mp 62984 63009 63220
mp 23129 6095 63221
intro 63222
gen 63223
mp 121 6095 63224
intro 63225
dne 63226
intro 63227
intro 63228
gen 63229
gen 63230
gen 63231
mp 232 62983 63232
intro 63233
+ 5 198
= 63235 0
= 198 0
imp 63236 63237
imp 222 63238
all 63239
= 39414 0
imp 63241 3144
ind 222
mp 63242 63243 44739
= 9 0
nz 8
law 63246
= 917 1
+ 17 6
= 1 63249
addS 5 1
law 63251
refl 63235
law 63253
subst 63250 63235 9 63252 63254
subst 63248 63235 0 6095 63255
mp 63245 63247 63256
intro 63257
dne 63258
intro 63259
intro 63260
gen 63261
mp 63240 63244 63262
gen 63263
mp 224 63234 63264
intro 63265
spec 55053 1 55054
mp 113 63267 6095
mp 192 63268 6095
mp 191 50689 63269
mp 209 63270 6095
mp 34188 34189 63271
intro 63272
dne 63273
intro 63274
intro 63275
gen 63276
gen 63277
mp 220 63266 63278
intro 63279
spec 2381 1 6095
= 46287 1
= 1 138
refl 140
law 63284
subst 63283 140 17 6095 63285
subst 3699 17 140 63286 6945
= 46287 133
+ 51 18340
+ 117 198
+ 132 6
= 1 63291
= 63291 1
+ 117 378
+ 132 13102
= 63295 1
+ 51 118
+ 51 18245
= 63298 378
refl 63297
law 63300
subst 63299 118 18340 63134 63301
+ 132 378
+ 51 133
= 63303 63304
spec 13057 51 13058
spec 63305 1 63306
subst 63296 63297 63289 63302 63307
= 63291 133
refl 63290
law 63310
subst 63309 198 378 59515 63311
subst 63293 63294 63289 63308 63312
subst 63292 63290 63289 63313 63311
+ 57809 1
+ 57258 5
= 63316 1
+ 57258 1
= 63318 63304
spec 13136 117 13137
spec 63319 1 63320
subst 63317 63297 63289 63302 63321
= 46287 13
refl 416
law 63324
subst 63323 266 57809 58002 63325
subst 63282 63315 63289 63322 63326
subst 63282 63289 63290 63314 63327
subst 63288 198 5 44937 63328
subst 63282 140 17 63287 63329
mp 2342 63281 63330
intro 63331
mp 2383 6095 63332
intro 63333
gen 63334
mp 201 45571 63335
intro 63336
dne 63337
mp 2345 6095 63338
intro 63339
= 117 118
subst 63341 0 1 34451 34459
subst 23762 25 5 6095 63342
mp 37 6095 63343
intro 63344
dne 63345
mp 2345 6095 63346
intro 63347
mp 197 63340 63348
intro 63349
dne 63350
mp 2345 6095 63351
intro 63352
gen 63353
mp 112 6095 63354
intro 63355
dne 63356
intro 63357
intro 63358
gen 63359
gen 63360
mp 216 63280 63361
intro 63362
imp 1596 46109
all 63364
imp 211 63365
all 63366
imp 102 89
imp 63368 4892
all 63369
ind 211
mp 102 6095 35267
intro 63372
dne 63373
intro 63374
gen 63375
mp 63370 63371 63376
spec 180 1 6095
spec 179 17 63378
spec 62946 1 6095
imp 1910 44451
spec 180 17 6095
spec 63381 1 63382
mp 126 63383 6095
subst 34100 198 5 44937 63384
mp 2345 6095 63385
intro 63386
mp 1674 63380 63387
mp 1666 63379 63388
subst 61380 198 5 44937 63389
mp 45433 6095 63390
intro 63391
gen 63392
mp 201 45571 63393
intro 63394
dne 63395
mp 46109 6095 63396
intro 63397
spec 102 6 6095
subst 46155 0 1 34451 63399
mp 46109 6095 63400
intro 63401
mp 197 63398 63402
intro 63403
dne 63404
intro 63405
gen 63406
intro 63407
gen 63408
mp 63367 63377 63409
mp 212 63363 63410
intro 63411
imp 63237 89
= 6 198
imp 63414 89
all 63415
imp 63416 89
imp 63413 63417
imp 203 63418
all 63419
imp 3144 89
= 0 198
imp 63422 89
all 63423
imp 63424 89
imp 63421 63425
ind 203
mp 3144 6095 35312
intro 63428
dne 63429
intro 63430
mp 63426 63427 63431
= 198 198
spec 63415 1 6095
refl 198
law 63435
mp 63433 63434 63436
intro 63437
intro 63438
intro 63439
gen 63440
mp 63420 63432 63441
mp 204 63412 63442
intro 63443
spec 115 1 6095
spec 114 5 63445
subst 3718 5 1 6095 6659
mp 6844 63446 63447
mp 209 50690 63448
mp 34188 34189 63449
intro 63450
intro 63451
gen 63452
gen 63453
mp 195 63444 63454
intro 63455
nz 1
law 63457
= 63235 21638
+ 1 6
= 63460 39414
= 6 0
imp 63461 63462
+ 1 173
= 63464 13
= 173 5
imp 63465 63466
all 63467
spec 46 198 6095
spec 63468 0 63469
spec 63463 5 63470
= 63249 1
subst 59453 5 21638 34558 6095
+ 17 13102
= 63474 1
+ 17 378
= 63476 59463
spec 18305 51 18306
spec 63477 1 63478
subst 63475 13134 59450 59461 63479
= 63249 25
subst 63481 198 378 59515 63254
subst 63472 58452 59450 63480 63482
subst 63472 59450 7 59492 63483
subst 63472 7 21638 63473 63484
mp 63459 63471 63485
mp 63237 63458 63486
mp 89 6095 63487
intro 63488
gen 63489
mp 184 6095 63490
intro 63491
dne 63492
intro 63493
gen 63494
mp 187 63456 63495
intro 63496
spec 44481 1 6095
+ 266 5
= 63499 198
subst 3718 5 25 34429 6659
= 63499 1
+ 51 42
s 25
= 1 38656
= 38656 1
+ 42 51
+ 4975 51
= 63508 1
+ 1 59454
spec 58453 17 58455
+ 1 59472
+ 5 57987
= 63513 8
refl 63512
law 63515
subst 63514 59472 59454 59866 63516
= 34190 18219
spec 22 17 25704
spec 63518 51 63519
subst 63509 63512 63510 63517 63520
subst 63509 63510 63503 63511 63521
s 42
= 1 63508
+ 42 0
s 63525
+ 4975 0
s 63527
= 63528 198
add0 42
law 63530
refl 63526
law 63532
subst 63529 63525 42 63531 63533
addS 42 0
law 63535
subst 63509 63526 63523 63534 63536
refl 63507
law 63538
subst 63524 63507 63523 63537 63539
= 38656 198
refl 63504
law 63542
subst 63541 25 42 18343 63543
subst 63506 63523 63507 63540 63544
subst 63506 63507 63503 63522 63545
subst 63505 63504 63503 63546 63543
+ 57809 5
= 63548 1
+ 51 140
= 63550 378
refl 59463
law 63552
subst 63551 25 42 18343 63553
= 63315 63297
spec 13136 17 13137
spec 63555 1 63556
subst 63549 59463 63503 63554 63557
= 63499 13
refl 174
law 63560
subst 63559 173 59454 59879 63561
subst 63502 59462 63503 63558 63562
subst 63502 63503 63504 63547 63563
subst 63500 25 5 63501 63564
mp 175 63498 63565
intro 63566
mp 44483 6095 63567
intro 63568
gen 63569
mp 112 6095 63570
intro 63571
dne 63572
intro 63573
gen 63574
gen 63575
mp 181 63497 63576
intro 63577
spec 135 1 6095
+ 118 5
= 63580 18
= 18246 118
= 18245 117
imp 63582 63583
= 34327 8
= 15347 5
imp 63585 63586
all 63587
spec 40 118 6095
spec 63588 17 63589
spec 63584 5 63590
+ 18245 17
= 63592 1
+ 138 5
= 1 63594
= 63594 1
+ 4924 5
= 63597 1
+ 5 18340
spec 32 117 18307
+ 17 18245
= 63601 25
refl 18219
law 63603
subst 63602 118 18340 63134 63604
spec 18328 1 18332
subst 63598 18219 63599 63605 63606
subst 63598 63599 18195 63600 63607
= 63594 13
refl 164
law 63610
subst 63609 140 4975 18233 63611
subst 63596 34190 18195 63608 63612
subst 63595 164 18195 63613 63611
+ 18340 5
+ 34064 17
= 63616 1
+ 34064 1
= 63618 18209
spec 22 117 25704
spec 63619 5 63620
subst 63617 18230 18195 18236 63621
= 63592 42
refl 63580
law 63624
subst 63623 118 18340 63134 63625
subst 63593 63615 18195 63622 63626
subst 63593 18195 164 63614 63627
subst 63593 164 18 6095 63628
mp 63581 63591 63629
mp 119 63579 63630
intro 63631
mp 137 6095 63632
intro 63633
gen 63634
mp 167 6095 63635
intro 63636
dne 63637
intro 63638
gen 63639
gen 63640
gen 63641
mp 172 63578 63642
intro 63643
+ 5382 1
= 63645 151
imp 63646 89
all 63647
imp 63648 89
+ 20363 1
= 63650 5382
imp 63651 89
all 63652
imp 63653 89
+ 26850 3739
+ 5382 63655
= 63656 151
spec 63652 63655 6095
+ 5366 64
+ 20363 63659
= 63660 13126
= 1 12143
refl 1826
law 63663
subst 63662 1826 132 6095 63664
subst 23602 132 1826 63665 23604
* 12143 5
+ 5366 63667
+ 20363 63668
* 12143 1
= 63669 63670
= 1 18245
refl 118
law 63673
subst 63672 118 17 6095 63674
subst 3699 17 118 63675 6945
= 63669 1
+ 26850 29378
+ 29448 63678
+ 64 63679
* 1826 118
* 12143 18245
= 1 63682
= 63682 1
* 34071 18340
+ 17 417
* 63686 34064
= 63687 1
+ 64 26850
+ 29448 29378
+ 63689 63690
+ 20296 5366
+ 29450 29388
+ 63692 63693
= 63694 1
+ 26850 63690
+ 64 63696
+ 5366 63693
+ 20296 63698
= 63699 49624
+ 5366 29529
+ 29450 58933
= 63701 63702
spec 59922 29448 59923
spec 63703 29378 63704
refl 63697
law 63706
subst 63700 63696 63679 63705 63707
+ 63692 1
= 63709 63156
spec 50525 26850 50526
spec 63710 63690 63711
subst 63695 63697 63680 63708 63712
* 5 18340
* 245 18340
+ 63714 63715
* 17 34064
* 417 34064
+ 63717 63718
= 63719 1
+ 63689 63715
+ 63692 63718
= 63722 63709
= 63718 1
+ 4694 5382
+ 5283 20363
= 63726 1
+ 29448 5382
+ 29450 20363
= 63729 29529
refl 63728
law 63731
subst 63730 5382 29378 49389 63732
+ 1 20363
= 63726 63734
refl 63725
law 63736
subst 63735 4694 29448 29460 63737
subst 63727 63728 63690 63733 63738
* 417 8
+ 5283 5285
= 63740 63741
spec 35216 1 35217
spec 63742 117 63743
subst 63724 63725 63690 63739 63744
refl 63721
law 63746
subst 63723 63715 63690 63745 63747
+ 1 63718
= 63719 63749
= 63717 1
+ 59 26850
+ 69 5366
= 63753 59747
refl 63752
law 63755
subst 63754 59 64 49636 63756
spec 72 117 50054
subst 63751 63752 63689 63757 63758
refl 63716
law 63760
subst 63750 63714 63689 63759 63761
subst 63720 63721 63691 63748 63762
* 63686 1
+ 70 5285
= 63764 63765
spec 49670 245 49671
spec 63766 18340 63767
subst 63688 63716 63691 63763 63768
subst 63688 63691 63680 63713 63769
* 34071 118
* 63686 18245
= 63772 63764
refl 63771
law 63774
subst 63773 118 18340 63134 63775
* 1 18245
= 63682 63777
spec 37198 5 37199
refl 63681
law 63780
subst 63778 1826 34071 63779 63781
subst 63684 63771 63685 63776 63782
subst 63684 63685 63680 63770 63783
subst 63683 63681 63680 63784 63781
+ 29448 26850
+ 64 63786
+ 29378 63787
+ 29450 5366
+ 20296 63789
+ 29388 63790
= 63791 1
+ 29378 63786
+ 64 63793
+ 29388 63789
+ 20296 63795
= 63796 49624
= 63795 1
+ 29378 26850
+ 29448 63799
+ 29388 5366
+ 29450 63801
= 63802 29529
+ 29388 1
+ 1 29388
= 63804 63805
spec 15 29378 6095
spec 63806 26850 63807
refl 63800
law 63809
subst 63803 63799 63678 63808 63810
+ 29388 29529
+ 29450 63804
= 63812 63813
+ 27029 8
+ 27029 1
+ 5 63816
= 63815 63817
all 63818
spec 34 29378 6095
spec 63819 29448 63820
spec 63814 26850 63821
subst 63798 63800 63679 63811 63822
refl 63794
law 63824
subst 63797 63793 63679 63823 63825
+ 29388 49624
+ 20296 63804
= 63827 63828
spec 63819 64 63820
spec 63829 63786 63830
subst 63792 63794 63680 63826 63831
* 1826 1
+ 26850 63833
+ 29378 63834
+ 29388 63668
= 63836 63804
= 63668 1
+ 64 29448
+ 26850 63839
+ 20296 29450
+ 5366 63841
= 63842 1
+ 26850 29448
+ 64 63844
+ 5366 29450
+ 20296 63846
= 63847 49624
spec 59748 29448 59749
refl 63845
law 63850
subst 63848 63844 63786 63849 63851
spec 63157 29448 63158
subst 63843 63845 63787 63852 63853
= 63668 58933
= 63667 1
* 34071 1
* 63686 5
= 63858 1
+ 59 4694
+ 69 5283
= 63861 1
+ 64 4694
+ 20296 5283
= 63864 49624
refl 63863
law 63866
subst 63865 4694 29448 29460 63867
= 63861 30560
refl 63860
law 63870
subst 63869 59 64 49636 63871
subst 63862 63863 63839 63868 63872
spec 63766 1 63767
subst 63859 63860 63839 63873 63874
= 63667 64
refl 63833
law 63877
subst 63876 1826 34071 63779 63878
subst 63856 63857 63839 63875 63879
refl 63834
law 63881
subst 63855 63833 63839 63880 63882
subst 63838 63840 63787 63854 63883
refl 63835
law 63885
subst 63837 63834 63787 63884 63886
+ 1 63668
= 63669 63888
+ 5382 63834
refl 63890
law 63891
subst 63889 5382 29378 49389 63892
subst 63677 63835 63788 63887 63893
subst 63677 63788 63680 63832 63894
subst 63677 63680 63681 63785 63895
subst 63671 118 17 63676 63896
subst 63661 1826 132 63666 63897
mp 63657 63658 63898
intro 63899
mp 63654 6095 63900
intro 63901
gen 63902
mp 121 6095 63903
intro 63904
dne 63905
mp 63649 6095 63906
intro 63907
gen 63908
mp 136 6095 63909
intro 63910
dne 63911
intro 63912
intro 63913
gen 63914
gen 63915
gen 63916
gen 63917
mp 163 63644 63918
intro 63919
+ 2257 1
= 63921 138
imp 63922 89
all 63923
imp 63924 89
+ 30141 1
= 63926 2257
imp 63927 89
all 63928
imp 63929 89
+ 2257 8
= 63931 138
spec 63928 8 6095
+ 30141 18
= 63934 18340
= 63934 34339
= 63934 1
+ 5 30626
+ 1 63938
+ 1826 118
+ 12143 18245
= 1 63941
= 63941 1
+ 34071 18340
+ 63686 34064
= 63945 1
+ 1 30626
+ 5 63947
spec 32 30626 18307
+ 245 18340
+ 5 63950
+ 417 34064
+ 17 63952
= 63953 25
= 63952 1
+ 1 2257
+ 5 30141
= 63957 8
spec 37198 117 37199
refl 63956
law 63960
subst 63958 2257 30626 63959 63961
spec 47871 1 47872
spec 37087 117 63963
subst 63955 63956 63947 63962 63964
refl 63951
law 63966
subst 63954 63950 63947 63965 63967
+ 63686 1
+ 17 611
= 63969 63970
spec 18330 245 18331
spec 63971 18340 63972
subst 63946 63951 63948 63968 63973
subst 63946 63948 63939 63949 63974
+ 34071 118
+ 63686 18245
= 63977 63969
refl 63976
law 63979
subst 63978 118 18340 63134 63980
+ 1 18245
= 63941 63982
refl 63940
law 63984
subst 63983 1826 34071 63779 63985
subst 63943 63976 63944 63981 63986
subst 63943 63944 63939 63975 63987
subst 63942 63940 63939 63988 63985
+ 30626 13
+ 34686 18192
= 63991 1
+ 1 34071
+ 117 63993
+ 5 63686
+ 132 63995
= 63996 1
+ 117 34071
+ 1 63998
+ 132 63686
+ 5 64000
= 64001 8
spec 25638 245 25639
refl 63999
law 64004
subst 64002 63998 63938 64003 64005
spec 18210 34071 18237
subst 63997 63999 63939 64006 64007
+ 245 13
+ 117 64009
+ 417 18192
+ 132 64011
= 64012 133
= 64011 1
+ 1 1826
+ 5 12143
= 64016 8
refl 64015
law 64018
subst 64017 1826 34071 63779 64019
spec 37087 5 63963
subst 64014 64015 63993 64020 64021
refl 64010
law 64023
subst 64013 64009 63993 64022 64024
+ 34686 1
+ 132 611
= 64026 64027
= 34966 13054
all 64029
spec 23 117 6095
spec 64030 245 64031
spec 64028 13 64032
subst 63992 64010 63994 64025 64033
subst 63992 63994 63939 64008 64034
+ 30626 8
+ 34686 18
= 64037 64026
refl 64036
law 64039
subst 64038 8 13 18288 64040
+ 1 18
= 63934 64042
refl 63931
law 64044
subst 64043 2257 30626 63959 64045
subst 63937 64036 63990 64041 64046
subst 63937 63990 63939 64035 64047
subst 63937 63939 63940 63989 64048
subst 63936 118 17 63676 64049
subst 63935 1826 132 63666 64050
mp 63932 63933 64051
intro 64052
mp 63930 6095 64053
intro 64054
gen 64055
mp 121 6095 64056
intro 64057
dne 64058
mp 63925 6095 64059
intro 64060
gen 64061
mp 136 6095 64062
intro 64063
dne 64064
intro 64065
intro 64066
gen 64067
gen 64068
gen 64069
gen 64070
mp 150 63920 64071
intro 64072
= 18208 17
spec 44469 8 6095
+ 245 18
= 64076 1
= 64076 13
= 1 15347
subst 64079 18245 117 6095 55647
subst 6670 117 18245 64080 6823
+ 1 34064
+ 15347 5
= 1 64083
= 64083 1
+ 20351 5
= 64086 1
+ 5 13044
spec 32 132 18307
+ 17 1826
= 64090 25
spec 29607 1 29608
refl 18209
law 64093
subst 64091 133 13044 64092 64094
+ 17 5104
= 34210 64096
spec 18330 132 18331
spec 64097 1 64098
subst 64087 18209 64088 64095 64099
subst 64087 64088 64082 64089 64100
= 64083 13
spec 29607 5 29608
refl 18246
law 64104
subst 64102 18245 34064 64103 64105
subst 64085 63618 64082 64101 64106
subst 64084 18246 64082 64107 64105
+ 132 13
+ 245 18192
= 64110 1
+ 5 15347
= 64112 8
refl 63982
law 64114
subst 64113 18245 34064 64103 64115
spec 37088 1 37089
spec 13056 5 64117
subst 64111 63982 64082 64116 64118
= 64076 5104
refl 18208
law 64121
subst 64120 8 13 18288 64122
subst 64077 64109 64082 64119 64123
subst 64077 64082 18246 64108 64124
subst 64078 18245 117 64081 64125
subst 64077 118 17 63676 64126
mp 64074 64075 64127
intro 64128
mp 44471 6095 64129
intro 64130
gen 64131
mp 121 6095 64132
intro 64133
dne 64134
mp 34251 6095 64135
intro 64136
gen 64137
mp 121 6095 64138
intro 64139
dne 64140
intro 64141
intro 64142
gen 64143
gen 64144
gen 64145
mp 131 64073 64146
intro 64147
= 21638 1
spec 111 0 6095
= 34447 1
subst 64151 5 1 6095 21640
mp 64149 64150 64152
intro 64153
intro 64154
gen 64155
gen 64156
mp 116 64148 64157
intro 64158
= 45333 198
spec 105 51 6095
= 1 6
subst 64162 198 378 59515 63436
subst 59501 378 198 64163 59499
mp 64160 64161 64164
intro 64165
gen 64166
mp 108 64159 64167
intro 64168
spec 100 1 6095
mp 3 64170 44192
intro 64171
gen 64172
mp 103 64169 64173
intro 64174
= 39414 1
spec 95 0 6095
mp 64176 64177 59505
intro 64178
gen 64179
mp 98 64175 64180
intro 64181
= 24592 0
spec 90 0 6095
mul0 1
law 64185
mp 64183 64184 64186
intro 64187
gen 64188
mp 93 64182 64189
intro 64190
* 69 198
* 17 226
= 64192 64193
imp 84 64194
all 64195
* 5 24592
= 3196 64197
ind 84
* 69 0
= 64200 1
= 34633 70
= 1 44725
refl 24592
law 64204
subst 64203 24592 0 64186 64205
refl 44725
law 64207
subst 64202 0 24592 64206 64208
= 1 34633
mul0 5
law 64211
subst 64210 44725 0 64212 64208
subst 15856 44725 64197 64209 64213
mul0 59
law 64215
subst 64201 0 64197 64214 64216
mp 64198 64199 64217
* 1719 6
= 64219 1
+ 82 69
* 1719 5
+ 64222 1719
= 64223 1
+ 83 69
+ 60163 1719
= 64226 1
+ 59 5
* 17 64228
+ 69 17
* 117 64230
= 64231 1640
= 1 63031
mulS 5 1
law 64234
refl 226
law 64236
subst 64233 226 64228 64235 64237
refl 64229
law 64239
subst 64232 64228 226 64238 64240
= 1 64231
* 117 3685
+ 60163 1640
= 64243 64244
spec 26985 59 26986
spec 64245 5 64246
subst 64242 64229 64225 64247 64240
subst 64227 64229 64193 64241 64248
= 64223 59267
refl 64221
law 64251
subst 64250 82 83 6095 64252
subst 64224 64225 64193 64249 64253
mulS 69 1
law 64255
subst 64220 64221 64193 64254 64256
intro 64257
gen 64258
mp 64196 64218 64259
gen 64260
gen 64261
mp 87 64191 64262
intro 64263
* 4948 5
= 64265 1
* 5 4948
= 64267 1
+ 26045 64
+ 26850 20296
= 64270 1
+ 70 64
+ 153 20296
= 64273 35273
spec 66 1 6095
spec 65 5 64275
refl 64272
law 64277
subst 64274 64 59 64276 64278
= 64270 63110
spec 65 17 64275
refl 64269
law 64282
subst 64280 26045 70 64281 64283
subst 64271 64272 77 64279 64284
* 5 118
+ 26850 59
= 64286 64287
spec 73 17 57172
spec 64288 5 64289
subst 64268 64269 77 64285 64290
* 4948 1
* 1 4948
= 64292 64293
spec 66 18 6095
spec 64294 1 64295
subst 64266 25767 77 64291 64296
gen 64297
gen 64298
gen 64299
mp 81 64264 64300
intro 64301
* 17 63235
+ 69 225
= 64303 64304
imp 72 64305
all 64306
* 5 39414
+ 59 44725
= 64308 64309
ind 72
* 17 21638
= 64312 1
= 69 1
+ 59 0
+ 69 0
= 64316 3685
refl 64315
law 64318
subst 64317 0 44725 64213 64319
= 1 64316
add0 59
law 64322
subst 64321 64315 59 64323 64319
subst 64314 64315 64309 64320 64324
= 64312 70
refl 64308
law 64327
subst 64326 39414 1 59505 64328
subst 64313 59 64309 64325 64329
mp 64310 64311 64330
* 117 63249
= 64332 1
* 17 9
* 117 917
= 64335 1
+ 68 17
* 117 18
+ 64338 117
= 64339 1
+ 71 17
+ 1719 153
+ 64342 117
= 64343 1
+ 70 17
+ 69 64345
+ 153 117
+ 1719 64347
= 64348 3766
mulS 17 1
law 64350
subst 62952 225 64345 64351 62954
refl 64346
law 64353
subst 64349 64345 225 64352 64354
+ 64342 1
+ 1719 35273
= 64356 64357
+ 44243 1
+ 3797 8
= 64359 64360
all 64361
spec 23 69 6095
spec 64362 70 64363
spec 64358 17 64364
subst 64344 64346 64304 64355 64365
= 64339 18340
refl 64337
law 64368
subst 64367 68 71 6095 64369
subst 64340 64341 64304 64366 64370
mulS 17 8
law 64372
subst 64336 64337 64304 64371 64373
= 64332 1640
refl 64303
law 64376
subst 64375 63235 9 63252 64377
subst 64333 64334 64304 64374 64378
intro 64379
gen 64380
mp 64307 64331 64381
gen 64382
gen 64383
mp 75 64302 64384
intro 64385
= 226 61013
imp 65 64387
all 64388
= 24592 48
ind 65
= 44725 1
= 1 21631
refl 48
law 64394
subst 64393 48 0 21644 64395
subst 64392 0 48 64396 64186
mp 64390 64391 64397
= 63031 1
= 64230 1
+ 64 5
= 1 55069
spec 62 1 6095
spec 61 5 64403
refl 61013
law 64405
subst 64402 61013 64401 64404 64406
= 64230 42
refl 64228
law 64409
subst 64408 59 64 6095 64410
subst 64400 64401 61013 64407 64411
subst 64399 64228 61013 64412 64235
intro 64413
gen 64414
mp 64389 64398 64415
gen 64416
mp 67 64386 64417
intro 64418
* 6 198
+ 226 198
= 64420 64421
imp 61 64422
all 64423
+ 24592 0
= 61142 64425
ind 61
= 61146 1
+ 44725 0
= 1 64429
add0 24592
law 64431
refl 64425
law 64433
subst 64430 64425 24592 64432 64434
subst 15856 24592 64425 64435 64206
subst 64428 0 64425 64436 61150
mp 64426 64427 64437
* 173 6
= 64439 1
+ 635 173
= 64441 1
+ 60 6
+ 69 5
+ 64444 173
= 64445 1
+ 60 5
s 64447
+ 64444 17
s 64449
= 64450 1
+ 64228 1
s 64452
+ 64230 5
s 64454
= 64455 1
+ 64228 198
+ 64230 6
= 64458 63460
refl 64457
law 64460
subst 64459 64228 226 64238 64461
= 1 64458
addS 64228 1
law 64464
subst 64463 64457 64453 64465 64461
subst 64456 64457 64421 64462 64466
= 64450 198
+ 64444 1
+ 3685 5
= 64469 64470
+ 1809 1
+ 3766 5
= 64472 64473
all 64474
spec 29 59 6095
spec 64475 1 64476
spec 64471 5 64477
refl 64448
law 64479
subst 64468 64447 64452 64478 64480
subst 64451 64453 64421 64467 64481
addS 60 5
law 64483
subst 64446 64448 64421 64482 64484
= 64441 63464
subst 64486 58 60 6095 61269
subst 64442 64443 64421 64485 64487
mulS 6 1
law 64489
subst 64440 61267 64421 64488 64490
intro 64491
gen 64492
mp 64424 64438 64493
gen 64494
mp 63 64419 64495
intro 64496
* 51 198
= 64498 198
imp 56 64499
all 64500
= 15857 0
ind 56
mp 64502 64503 15934
* 51 6
= 64505 1
+ 55 51
+ 379 51
= 64508 1
+ 55 0
s 64510
+ 379 0
s 64512
= 64513 1
s 55
= 380 198
refl 64515
law 64517
subst 64516 55 1 6095 64518
= 64513 198
add0 55
law 64521
refl 64511
law 64523
subst 64520 64510 55 64522 64524
subst 64514 64515 198 64519 64525
addS 55 0
law 64527
subst 64509 64511 198 64526 64528
mulS 51 1
law 64530
subst 64506 64507 198 64529 64531
intro 64532
gen 64533
mp 64501 64504 64534
mp 57 64497 64535
intro 64536
= 47233 1
+ 24592 1
+ 44725 5
= 64540 1
= 64540 13
refl 64539
law 64543
subst 64542 24592 0 64186 64544
subst 64541 2 1 44192 64545
mulS 1 0
law 64547
subst 64538 64539 1 64546 64548
gen 64549
mp 54 64537 64550
intro 64551
* 0 198
= 64553 0
imp 49 64554
all 64555
* 0 0
= 64557 0
ind 49
mul0 0
law 64560
mp 64558 64559 64561
* 0 6
= 64563 1
+ 48 0
+ 21631 0
= 64566 1
add0 48
law 64568
subst 64567 48 0 6095 64569
mulS 0 1
law 64571
subst 64564 64565 0 64570 64572
intro 64573
gen 64574
mp 64556 64562 64575
mp 50 64552 64576
intro 64577
= 118 25
imp 64579 23129
= 133 8
imp 64581 23761
all 64582
spec 40 17 6095
spec 64583 5 64584
spec 64580 1 64585
= 4975 1
spec 14 5 59498
subst 64587 13 8 64588 6095
subst 34436 42 8 64589 18343
mp 36 64586 64590
intro 64591
gen 64592
gen 64593
gen 64594
mp 47 64578 64595
intro 64596
+ 17 198
= 64598 63235
imp 64599 37
imp 38 64600
all 64601
= 21638 39414
imp 64603 109
ind 38
subst 64151 39414 1 59505 6095
subst 3813 21638 1 64606 34558
intro 64607
mp 64604 64605 64608
= 63504 9
inj 25 8
law 64611
+ 117 6
= 64613 1
subst 64614 63235 9 63252 6095
= 1 64613
addS 17 1
law 64617
refl 64598
law 64619
subst 64616 64598 63504 64618 64620
subst 63506 64598 9 64615 64621
mp 64610 64612 64622
mp 36 6095 64623
intro 64624
intro 64625
gen 64626
mp 64602 64609 64627
gen 64628
gen 64629
mp 41 64597 64630
intro 64631
+ 117 18
= 64633 1
+ 4948 5
= 64635 1
= 4965 18206
spec 18330 17 18331
spec 64637 1 64638
= 64635 13
refl 19
law 64641
subst 64640 18 18192 34171 64642
subst 64636 25702 31 64639 64643
= 1 64635
+ 4948 1
= 64646 18205
spec 18248 5 18249
spec 64647 1 64648
subst 64645 19 20 64649 64642
subst 64634 19 31 64644 64650
gen 64651
gen 64652
gen 64653
mp 35 64632 64654
intro 64655
+ 17 13
+ 140 17
= 1 64658
spec 18248 1 18249
spec 18329 5 64660
refl 26
law 64662
subst 64659 26 64657 64661 64663
= 64633 118
refl 20
law 64666
subst 64665 8 13 18288 64667
subst 64634 64657 26 64664 64668
subst 64636 20 26 64669 64649
gen 64670
gen 64671
gen 64672
mp 30 64656 64673
intro 64674
+ 18 198
+ 17 63235
= 64676 64677
imp 21 64678
all 64679
+ 8 0
+ 5 39414
= 64681 64682
ind 21
+ 18 0
= 64685 1
= 18 25
= 1 21638
refl 39414
law 64689
subst 64688 39414 1 59505 64690
subst 64687 1 39414 64691 10760
add0 8
law 64693
subst 64686 8 64682 64692 64694
mp 64683 64684 64695
+ 4948 6
= 64697 1
s 19
s 64635
= 64700 1
s 20
s 64633
= 64703 1
+ 17 9
+ 117 917
= 64706 118
refl 64705
law 64708
subst 64707 9 63235 63255 64709
= 1 64706
addS 17 8
law 64712
subst 64711 64705 64702 64713 64709
subst 64704 64705 64677 64710 64714
= 64700 198
refl 64699
law 64717
subst 64716 19 20 6095 64718
subst 64701 64702 64677 64715 64719
addS 18 1
law 64721
subst 64698 64699 64677 64720 64722
intro 64723
gen 64724
mp 64680 64696 64725
gen 64726
gen 64727
mp 24 64675 64728
intro 64729
= 63235 59445
imp 14 64731
all 64732
= 39414 2
ind 14
= 1 34956
subst 64736 2 1 44192 51265
subst 64149 1 2 64737 59505
mp 64734 64735 64738
s 13
= 1 59448
spec 11 1 6095
spec 10 5 64742
subst 64741 59445 64740 64743 59517
= 917 198
refl 9
law 64746
subst 64745 8 13 6095 64747
subst 63248 64740 59445 64744 64748
subst 63472 9 59445 64749 63252
intro 64750
gen 64751
mp 64733 64739 64752
gen 64753
mp 16 64730 64754
intro 64755
+ 6 198
s 63235
= 64757 64758
imp 10 64759
all 64760
+ 198 0
= 64762 59502
ind 10
+ 6 0
= 64765 1
subst 63414 1 39414 64691 63436
add0 198
law 64768
subst 64766 198 59502 64767 64769
mp 64763 64764 64770
+ 173 6
= 64772 1
s 7
s 59451
= 64775 1
s 9
s 917
= 64778 198
refl 64777
law 64780
subst 64779 9 63235 63255 64781
= 64775 198
refl 64774
law 64784
subst 64783 7 9 6095 64785
subst 64776 64777 64758 64782 64786
addS 6 1
law 64788
subst 64773 64774 64758 64787 64789
intro 64790
gen 64791
mp 64761 64771 64792
gen 64793
mp 12 64756 64794
intro 64795
+ 0 198
= 64797 198
imp 3 64798
all 64799
= 15929 0
ind 3
mp 64801 64802 15931
+ 0 6
= 64804 1
s 2
s 34956
= 64807 198
refl 64806
law 64809
subst 64808 2 1 6095 64810
addS 0 1
law 64812
subst 64805 64806 198 64811 64813
intro 64814
gen 64815
mp 64800 64803 64816
mp 4 64796 64817"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 8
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 9
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 2
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 7
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 8
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 2
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 4
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 5
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 10
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 3
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 7
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 1
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take Peanis.Theory.pa part21.rest 1
theorem result22 : part22.passed := by decide +kernel
noncomputable def part23 := take Peanis.Theory.pa part22.rest 1
theorem result23 : part23.passed := by decide +kernel
noncomputable def part24 := take Peanis.Theory.pa part23.rest 2
theorem result24 : part24.passed := by decide +kernel
noncomputable def part25 := take Peanis.Theory.pa part24.rest 1
theorem result25 : part25.passed := by decide +kernel
noncomputable def part26 := take Peanis.Theory.pa part25.rest 1
theorem result26 : part26.passed := by decide +kernel
noncomputable def part27 := take Peanis.Theory.pa part26.rest 1
theorem result27 : part27.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part27.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 8 result2
    (link Peanis.Theory.pa target part2.rest 11 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 9 result10
    (link Peanis.Theory.pa target part10.rest 2 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 7 result13
    (link Peanis.Theory.pa target part13.rest 8 result14
    (link Peanis.Theory.pa target part14.rest 2 result15
    (link Peanis.Theory.pa target part15.rest 4 result16
    (link Peanis.Theory.pa target part16.rest 5 result17
    (link Peanis.Theory.pa target part17.rest 10 result18
    (link Peanis.Theory.pa target part18.rest 3 result19
    (link Peanis.Theory.pa target part19.rest 7 result20
    (link Peanis.Theory.pa target part20.rest 1 result21
    (link Peanis.Theory.pa target part21.rest 1 result22
    (link Peanis.Theory.pa target part22.rest 1 result23
    (link Peanis.Theory.pa target part23.rest 2 result24
    (link Peanis.Theory.pa target part24.rest 1 result25
    (link Peanis.Theory.pa target part25.rest 1 result26
    (link Peanis.Theory.pa target part26.rest 1 result27 bodyOk))))))))))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n7))) + n2)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ n1)) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, ((((((((∀ n14 : Nat, ((((Nat.succ n1) + n14) = n8) → False)) → False) → (n11 = 0)) → ((((∀ n14 : Nat, (((n8 + n14) = n1) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((n8 + n14) = n1) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n1) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n1) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n1) * n19))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n8) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n8) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n8) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n14) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n16 * n17) * n11) = n15) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n18) + n23) = n8) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n18) * n15))) → False)) → False) → (((∀ n23 : Nat, ((n14 = ((n23 * (Nat.succ ((Nat.succ n18) * n15))) + n19)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n23 : Nat, ((n16 = ((n23 * (Nat.succ ((Nat.succ n18) * n17))) + n20)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n15))) → False)) → False) → (((∀ n23 : Nat, ((n14 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n15))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n23 : Nat, ((n16 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n22)) → False)) → False) → False)) → False) → ((((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ n0)) → False)) → False) → (((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ n0)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((0 * n19) + (((Nat.succ (Nat.succ (Nat.succ 0))) * (Nat.succ 0)) * n20)) + ((Nat.succ n0) * n23)) = (n21 + ((Nat.succ n0) * n24))) → False)) → False) → False)) → False) → (((∀ n23 : Nat, (((∀ n24 : Nat, ((((((Nat.succ 0) * n19) + (0 * n20)) + ((Nat.succ n0) * n23)) = (n22 + ((Nat.succ n0) * n24))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n18 : Nat, ((((Nat.succ n12) + n18) = (Nat.succ ((Nat.succ n8) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n8) * n15))) + n12)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n8) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n8) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n10 = (n11 * n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n7))) + n3)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ n1)) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, ((((((((∀ n14 : Nat, ((((Nat.succ n1) + n14) = n8) → False)) → False) → (n11 = 0)) → ((((∀ n14 : Nat, (((n8 + n14) = n1) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((n8 + n14) = n1) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n1) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n1) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n1) * n19))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n8) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n8) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n8) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n14) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n16 * n17) * n11) = n15) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n18) + n23) = n8) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n18) * n15))) → False)) → False) → (((∀ n23 : Nat, ((n14 = ((n23 * (Nat.succ ((Nat.succ n18) * n15))) + n19)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n23 : Nat, ((n16 = ((n23 * (Nat.succ ((Nat.succ n18) * n17))) + n20)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n15))) → False)) → False) → (((∀ n23 : Nat, ((n14 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n15))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n23 : Nat, ((n16 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n22)) → False)) → False) → False)) → False) → ((((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ n0)) → False)) → False) → (((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ n0)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((0 * n19) + (((Nat.succ (Nat.succ (Nat.succ 0))) * (Nat.succ 0)) * n20)) + ((Nat.succ n0) * n23)) = (n21 + ((Nat.succ n0) * n24))) → False)) → False) → False)) → False) → (((∀ n23 : Nat, (((∀ n24 : Nat, ((((((Nat.succ 0) * n19) + (0 * n20)) + ((Nat.succ n0) * n23)) = (n22 + ((Nat.succ n0) * n24))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n18 : Nat, ((((Nat.succ n12) + n18) = (Nat.succ ((Nat.succ n8) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n8) * n15))) + n12)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n8) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n8) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n10 = (n11 * n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n10) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ n10) * n7))) + n11)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ n10) * n9))) + n12)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n14)) → False)) → False) → False)) → False) → ((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ n0)) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ n0)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, ((((((Nat.succ 0) * n11) + (((Nat.succ (Nat.succ (Nat.succ 0))) * (Nat.succ 0)) * n12)) + ((Nat.succ n0) * n15)) = (n13 + ((Nat.succ n0) * n16))) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, ((((((Nat.succ 0) * n11) + ((Nat.succ 0) * n12)) + ((Nat.succ n0) * n15)) = (n14 + ((Nat.succ n0) * n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n10 : Nat, ((((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + ((Nat.succ n0) * n6)) = (n4 + ((Nat.succ n0) * n7))) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n3 + ((Nat.succ n0) * n6)) = (n5 + ((Nat.succ n0) * n7))) → False)) → False) → False)) → False) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n7))) + n2)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ n1))) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, ((((∃ n14 : Nat, (((Nat.succ n1) + n14) = n8)) → (n11 = 0)) ∧ ((∃ n14 : Nat, ((n8 + n14) = n1)) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((n8 + n14) = n1) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n1)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n1) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n1) * n19))) + n15)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n8)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n8) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n8) * n19))) + n16)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n14)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)))))))) ∧ (((n16 * n17) * n11) = n15))))))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ (((∃ n18 : Nat, (((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n18) + n23) = n8)) → (((∃ n23 : Nat, (((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n18) * n15)))) ∧ (∃ n23 : Nat, (n14 = ((n23 * (Nat.succ ((Nat.succ n18) * n15))) + n19)))) → (((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n23 : Nat, (n16 = ((n23 * (Nat.succ ((Nat.succ n18) * n17))) + n20)))) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n15)))) ∧ (∃ n23 : Nat, (n14 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n15))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n23 : Nat, (n16 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n22)))) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ n0))) ∧ (∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ n0)))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, ((((0 * n19) + (((Nat.succ (Nat.succ (Nat.succ 0))) * (Nat.succ 0)) * n20)) + ((Nat.succ n0) * n23)) = (n21 + ((Nat.succ n0) * n24))))) ∧ (∃ n23 : Nat, (∃ n24 : Nat, (((((Nat.succ 0) * n19) + (0 * n20)) + ((Nat.succ n0) * n23)) = (n22 + ((Nat.succ n0) * n24))))))))))))))))) ∧ (((∃ n18 : Nat, (((Nat.succ n12) + n18) = (Nat.succ ((Nat.succ n8) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n8) * n15))) + n12)))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n8) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n8) * n17))) + n13)))))))))))) ∧ (n10 = (n11 * n12))))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n7))) + n3)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ n1))) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, ((((∃ n14 : Nat, (((Nat.succ n1) + n14) = n8)) → (n11 = 0)) ∧ ((∃ n14 : Nat, ((n8 + n14) = n1)) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((n8 + n14) = n1) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n1)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n1) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n1) * n19))) + n15)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n8)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n8) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n8) * n19))) + n16)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n14)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)))))))) ∧ (((n16 * n17) * n11) = n15))))))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ (((∃ n18 : Nat, (((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n18) + n23) = n8)) → (((∃ n23 : Nat, (((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n18) * n15)))) ∧ (∃ n23 : Nat, (n14 = ((n23 * (Nat.succ ((Nat.succ n18) * n15))) + n19)))) → (((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n23 : Nat, (n16 = ((n23 * (Nat.succ ((Nat.succ n18) * n17))) + n20)))) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n15)))) ∧ (∃ n23 : Nat, (n14 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n15))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n23 : Nat, (n16 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n22)))) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ n0))) ∧ (∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ n0)))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, ((((0 * n19) + (((Nat.succ (Nat.succ (Nat.succ 0))) * (Nat.succ 0)) * n20)) + ((Nat.succ n0) * n23)) = (n21 + ((Nat.succ n0) * n24))))) ∧ (∃ n23 : Nat, (∃ n24 : Nat, (((((Nat.succ 0) * n19) + (0 * n20)) + ((Nat.succ n0) * n23)) = (n22 + ((Nat.succ n0) * n24))))))))))))))))) ∧ (((∃ n18 : Nat, (((Nat.succ n12) + n18) = (Nat.succ ((Nat.succ n8) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n8) * n15))) + n12)))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n8) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n8) * n17))) + n13)))))))))))) ∧ (n10 = (n11 * n13))))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n10) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ n10) * n7))) + n11)))) → (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ n10) * n9))) + n12)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n14)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ n0))) ∧ (∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ n0)))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((((Nat.succ 0) * n11) + (((Nat.succ (Nat.succ (Nat.succ 0))) * (Nat.succ 0)) * n12)) + ((Nat.succ n0) * n15)) = (n13 + ((Nat.succ n0) * n16))))) ∧ (∃ n15 : Nat, (∃ n16 : Nat, (((((Nat.succ 0) * n11) + ((Nat.succ 0) * n12)) + ((Nat.succ n0) * n15)) = (n14 + ((Nat.succ n0) * n16))))))))))))))))) ∧ (((∃ n10 : Nat, (((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n5)))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, ((n2 + ((Nat.succ n0) * n6)) = (n4 + ((Nat.succ n0) * n7))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n3 + ((Nat.succ n0) * n6)) = (n5 + ((Nat.succ n0) * n7))))))))))))))) :=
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
