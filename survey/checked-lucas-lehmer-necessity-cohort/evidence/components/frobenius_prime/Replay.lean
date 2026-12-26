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
all 736
= 91 147
imp 738 8
all 739
imp 740 8
= 252 23
imp 742 8
all 743
imp 744 8
= 2 1
imp 746 8
= 2 147
imp 747 748
imp 745 749
all 750
imp 751 8
imp 741 752
imp 753 8
s 178
= 148 755
imp 756 8
all 757
imp 758 8
= 52 755
imp 760 8
all 761
imp 762 8
= 44 755
imp 764 8
all 765
imp 766 8
imp 767 8
imp 763 768
imp 769 8
* 599 4
+ 611 771
* 599 2
+ 53 773
= 772 774
imp 775 8
all 776
imp 777 8
imp 778 8
all 779
imp 780 8
+ 625 771
+ 12 773
= 782 783
imp 784 8
all 785
imp 786 8
imp 787 8
all 788
imp 789 8
imp 790 8
imp 781 791
imp 792 8
imp 793 8
imp 770 794
imp 795 8
imp 363 796
imp 348 797
imp 332 798
imp 317 799
imp 759 800
all 801
all 802
all 803
all 804
all 805
+ 46 2
s 651
* 808 53
s 809
= 807 810
imp 811 8
all 812
imp 813 8
* 2 810
+ 815 45
= 55 816
imp 817 8
all 818
imp 819 8
imp 820 8
imp 814 821
imp 822 8
+ 26 2
* 808 4
s 825
= 824 826
imp 827 8
all 828
imp 829 8
* 2 826
+ 831 25
= 12 832
imp 833 8
all 834
imp 835 8
imp 836 8
imp 830 837
imp 838 8
imp 839 8
imp 823 840
imp 841 8
imp 842 8
imp 806 843
imp 844 8
imp 845 8
imp 21 846
imp 847 8
imp 848 8
imp 297 849
imp 850 8
imp 851 8
all 852
imp 853 8
imp 854 8
all 855
imp 856 8
imp 857 8
all 858
imp 859 8
imp 860 8
all 861
imp 862 8
+ 381 771
= 864 774
imp 865 8
all 866
imp 867 8
imp 868 8
all 869
imp 870 8
+ 397 771
= 872 783
imp 873 8
all 874
imp 875 8
imp 876 8
all 877
imp 878 8
imp 879 8
imp 871 880
imp 881 8
imp 882 8
imp 770 883
imp 884 8
imp 363 885
imp 348 886
imp 332 887
imp 317 888
imp 759 889
all 890
all 891
all 892
all 893
all 894
= 24 810
imp 896 8
all 897
imp 898 8
+ 815 22
= 55 900
imp 901 8
all 902
imp 903 8
imp 904 8
imp 899 905
imp 906 8
= 148 826
imp 908 8
all 909
imp 910 8
+ 831 62
= 12 912
imp 913 8
all 914
imp 915 8
imp 916 8
imp 911 917
imp 918 8
imp 919 8
imp 907 920
imp 921 8
imp 922 8
imp 895 923
imp 924 8
imp 925 8
imp 21 926
imp 927 8
imp 928 8
imp 297 929
imp 930 8
imp 931 8
all 932
imp 933 8
imp 934 8
all 935
imp 936 8
imp 937 8
all 938
imp 939 8
imp 940 8
all 941
imp 942 8
+ 62 225
+ 1 53
* 23 2
+ 945 946
= 944 947
imp 948 8
all 949
imp 950 8
imp 951 8
all 952
imp 953 8
+ 55 225
+ 0 12
+ 956 946
= 955 957
imp 958 8
all 959
imp 960 8
imp 961 8
all 962
imp 963 8
imp 964 8
imp 954 965
imp 966 8
imp 943 967
imp 863 968
imp 754 969
all 970
all 971
all 972
all 973
all 974
imp 737 975"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
+ 51 1
= 246 6
imp 247 89
all 248
imp 249 89
all 250
* 51 5
s 252
= 246 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 0
= 17 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
= 7 0
imp 267 89
all 268
imp 269 89
s 127
* 271 142
s 272
= 184 273
imp 274 89
all 275
imp 276 89
v n5
* 1 273
+ 279 17
= 278 280
imp 281 89
all 282
imp 283 89
imp 284 89
imp 277 285
imp 286 89
v n9
s 288
+ 289 1
v n6
= 290 291
imp 292 89
all 293
imp 294 89
= 17 0
imp 295 296
+ 291 1
= 298 288
imp 299 89
all 300
imp 301 89
+ 288 127
v n12
= 303 304
s 51
+ 306 1
= 307 253
imp 308 89
all 309
imp 310 89
+ 258 51
= 17 312
imp 313 89
all 314
imp 315 89
imp 316 89
imp 311 317
imp 318 89
v n17
= 184 320
imp 321 89
all 322
imp 323 89
* 183 127
s 325
= 7 326
imp 327 89
all 328
imp 329 89
* 1 326
+ 331 5
= 142 332
imp 333 89
all 334
imp 335 89
imp 336 89
imp 330 337
imp 338 89
* 183 5
s 340
+ 341 1
s 183
* 343 127
s 344
= 342 345
imp 346 89
all 347
imp 348 89
* 1 345
+ 350 340
= 142 351
imp 352 89
all 353
imp 354 89
imp 355 89
imp 349 356
imp 357 89
imp 339 358
imp 324 359
all 360
all 361
s 278
+ 363 1
v n15
s 365
* 366 5
s 367
= 364 368
imp 369 89
all 370
imp 371 89
* 1 368
+ 373 278
= 17 374
imp 375 89
all 376
imp 377 89
imp 378 89
imp 372 379
imp 380 89
imp 381 89
imp 362 382
imp 383 89
imp 384 89
imp 319 385
imp 386 89
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
v n14
= 184 394
imp 395 89
all 396
imp 397 89
imp 398 359
all 399
all 400
s 142
+ 402 1
s 304
* 404 5
s 405
= 403 406
imp 407 89
all 408
imp 409 89
* 1 406
+ 411 142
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
imp 319 423
imp 424 89
imp 425 89
all 426
imp 427 89
imp 428 89
all 429
imp 430 89
v n8
= 184 432
imp 433 89
all 434
imp 435 89
imp 436 359
all 437
all 438
+ 271 1
s 291
* 441 5
s 442
= 440 443
imp 444 89
all 445
imp 446 89
* 1 443
+ 448 127
= 17 449
imp 450 89
all 451
imp 452 89
imp 453 89
imp 447 454
imp 455 89
imp 456 89
imp 439 457
imp 458 89
imp 459 89
imp 319 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 465 89
all 466
imp 467 89
* 59 291
= 469 17
imp 470 89
imp 468 471
imp 472 89
imp 473 89
imp 431 474
imp 475 89
imp 476 89
imp 393 477
imp 478 89
imp 479 89
imp 305 480
imp 481 89
imp 482 89
all 483
imp 484 89
imp 485 89
all 486
imp 487 89
imp 488 89
all 489
imp 490 89
imp 491 89
all 492
imp 493 89
imp 302 494
imp 495 89
imp 297 496
imp 497 89
* 51 127
s 499
= 307 500
imp 501 89
all 502
imp 503 89
* 1 500
+ 505 51
= 142 506
imp 507 89
all 508
imp 509 89
imp 510 89
imp 504 511
imp 512 89
= 364 365
imp 514 89
all 515
imp 516 89
* 363 432
s 518
= 403 519
imp 520 89
all 521
imp 522 89
* 1 519
+ 524 142
= 288 525
imp 526 89
all 527
imp 528 89
imp 529 89
imp 523 530
imp 531 89
* 363 291
s 533
= 440 534
imp 535 89
all 536
imp 537 89
v n7
* 1 534
+ 540 127
= 539 541
imp 542 89
all 543
imp 544 89
imp 545 89
imp 538 546
imp 547 89
s 363
* 549 432
s 550
= 184 551
imp 552 89
all 553
imp 554 89
* 1 551
+ 556 17
= 288 557
imp 558 89
all 559
imp 560 89
imp 561 89
imp 555 562
imp 563 89
* 549 291
s 565
= 7 566
imp 567 89
all 568
imp 569 89
* 1 566
+ 571 5
= 539 572
imp 573 89
all 574
imp 575 89
imp 576 89
imp 570 577
imp 578 89
v n19
s 580
= 184 581
imp 582 89
all 583
imp 584 89
= 7 581
imp 586 89
all 587
imp 588 89
imp 589 89
imp 585 590
imp 591 89
* 0 278
s 306
* 594 51
* 595 142
+ 593 596
v n20
s 598
* 599 5
+ 597 600
* 599 1
+ 127 602
= 601 603
imp 604 89
all 605
imp 606 89
imp 607 89
all 608
imp 609 89
* 51 278
* 0 142
+ 611 612
+ 613 600
+ 17 602
= 614 615
imp 616 89
all 617
imp 618 89
imp 619 89
all 620
imp 621 89
imp 622 89
imp 610 623
imp 624 89
imp 625 89
imp 592 626
imp 627 89
imp 579 628
imp 564 629
imp 548 630
imp 532 631
imp 517 632
all 633
all 634
all 635
all 636
all 637
+ 441 1
v n10
s 640
* 641 127
s 642
= 639 643
imp 644 89
all 645
imp 646 89
* 1 643
+ 648 291
= 142 649
imp 650 89
all 651
imp 652 89
imp 653 89
imp 647 654
imp 655 89
* 641 5
s 657
= 364 658
imp 659 89
all 660
imp 661 89
* 1 658
+ 663 278
= 17 664
imp 665 89
all 666
imp 667 89
imp 668 89
imp 662 669
imp 670 89
imp 671 89
imp 656 672
imp 673 89
imp 674 89
imp 638 675
imp 676 89
imp 677 89
imp 266 678
imp 679 89
imp 680 89
imp 513 681
imp 682 89
imp 683 89
all 684
imp 685 89
imp 686 89
all 687
imp 688 89
imp 689 89
all 690
imp 691 89
imp 692 89
all 693
imp 694 89
= 127 69
imp 696 89
imp 695 697
imp 698 89
imp 699 89
imp 498 700
imp 701 89
imp 702 89
all 703
imp 704 89
imp 705 89
all 706
imp 707 89
imp 708 89
all 709
imp 710 89
s 18
+ 712 1
s 271
* 714 142
s 715
= 713 716
imp 717 89
all 718
imp 719 89
* 1 716
+ 721 18
= 278 722
imp 723 89
all 724
imp 725 89
imp 726 89
imp 720 727
imp 728 89
imp 729 89
imp 711 730
imp 731 89
imp 732 89
imp 287 733
imp 734 89
imp 735 89
all 736
imp 737 89
imp 738 89
all 739
imp 740 89
imp 270 741
all 742
imp 743 89
imp 266 744
imp 745 89
imp 746 89
imp 266 747
imp 748 89
imp 749 89
all 750
imp 751 89
imp 752 89
all 753
imp 754 89
all 755
all 756
= 0 0
imp 201 758
+ 142 127
= 760 278
= 184 640
imp 762 89
all 763
imp 764 89
imp 765 359
all 766
all 767
s 432
* 769 5
s 770
= 364 771
imp 772 89
all 773
imp 774 89
* 1 771
+ 776 278
= 17 777
imp 778 89
all 779
imp 780 89
imp 781 89
imp 775 782
imp 783 89
imp 784 89
imp 768 785
imp 786 89
imp 787 89
imp 319 788
imp 789 89
imp 790 89
all 791
imp 792 89
imp 793 89
all 794
imp 795 89
= 184 288
imp 797 89
all 798
imp 799 89
imp 800 359
all 801
all 802
s 539
* 804 5
s 805
= 403 806
imp 807 89
all 808
imp 809 89
* 1 806
+ 811 142
= 17 812
imp 813 89
all 814
imp 815 89
imp 816 89
imp 810 817
imp 818 89
imp 819 89
imp 803 820
imp 821 89
imp 822 89
imp 319 823
imp 824 89
imp 825 89
all 826
imp 827 89
imp 828 89
all 829
imp 830 89
* 59 0
= 832 17
imp 833 89
imp 468 834
imp 835 89
imp 836 89
imp 831 837
imp 838 89
imp 839 89
imp 796 840
imp 841 89
imp 842 89
imp 761 843
imp 844 89
imp 845 89
all 846
imp 847 89
imp 848 89
all 849
imp 850 89
imp 851 89
all 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 219 857
imp 858 89
imp 759 859
imp 860 89
imp 201 861
all 862
all 863
= 184 0
imp 865 89
all 866
imp 867 89
imp 868 359
all 869
all 870
imp 319 89
imp 871 872
imp 873 89
imp 874 89
imp 319 875
imp 876 89
imp 877 89
all 878
imp 879 89
imp 880 89
all 881
imp 882 89
= 246 17
imp 884 89
all 885
imp 886 89
= 246 5
imp 888 89
all 889
imp 890 89
= 246 69
imp 892 89
all 893
imp 894 89
imp 891 895
imp 887 896
all 897
all 898
* 127 1
= 900 17
imp 901 89
all 902
imp 903 89
= 900 69
imp 905 89
all 906
imp 907 89
imp 904 908
all 909
all 910
all 911
imp 188 123
all 913
all 914
= 25 69
imp 916 89
all 917
imp 918 89
imp 891 919
all 920
all 921
= 8 127
imp 923 89
all 924
imp 925 89
= 59 17
imp 927 89
all 928
imp 929 89
imp 926 930
imp 891 931
all 932
imp 136 89
imp 933 934
imp 935 89
imp 936 89
imp 891 937
imp 938 89
imp 939 89
all 940
imp 941 89
all 942
all 943
= 7 271
imp 945 89
all 946
imp 947 89
* 271 1
+ 949 5
= 950 17
imp 951 89
all 952
imp 953 89
imp 954 89
imp 948 955
imp 956 89
imp 957 89
all 958
imp 959 89
all 960
all 961
* 326 1
+ 963 5
= 964 142
imp 965 89
all 966
imp 967 89
imp 968 89
imp 330 969
imp 970 89
imp 971 339
all 972
all 973
all 974
all 975
imp 339 89
all 977
imp 978 89
all 979
all 980
all 981
imp 891 212
all 983
* 5 5
* 5 985
s 986
= 58 987
imp 988 89
all 989
imp 990 89
imp 891 991
all 992
* 127 17
* 994 59
* 163 70
= 995 996
all 997
all 998
all 999
all 1000
= 246 142
imp 1002 89
all 1003
imp 1004 89
= 8 142
imp 1006 89
all 1007
imp 1008 89
= 59 278
imp 1010 89
all 1011
imp 1012 89
imp 1009 1013
imp 891 1014
all 1015
= 25 127
imp 1017 89
all 1018
imp 1019 89
= 7 17
imp 1021 89
all 1022
imp 1023 89
* 183 278
s 1025
* 1026 5
* 271 278
s 1028
* 1029 1
s 1030
= 1027 1031
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
imp 1024 1038
imp 1020 1039
imp 1016 1040
imp 1005 1041
all 1042
all 1043
all 1044
all 1045
s 70
* 5 1047
+ 1048 1
* 17 1049
s 1050
s 69
* 1052 1047
= 1051 1053
all 1054
all 1055
all 1056
= 59 127
imp 1058 89
all 1059
imp 1060 89
imp 219 1061
imp 891 1062
all 1063
= 7 127
imp 1065 89
all 1066
imp 1067 89
* 6 142
s 1069
* 1070 1
* 273 17
s 1072
= 1071 1073
imp 1074 89
all 1075
imp 1076 89
imp 1068 1077
all 1078
imp 1079 89
all 1080
imp 1081 89
imp 1064 1082
imp 887 1083
all 1084
all 1085
s 949
+ 994 5
* 1087 1088
+ 17 1089
* 1 1088
+ 1091 17
* 1092 271
+ 1093 5
= 1090 1094
all 1095
all 1096
all 1097
all 1098
* 273 1
= 1100 5
imp 1101 89
all 1102
imp 1103 89
+ 278 5
= 1105 280
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
imp 277 1110
imp 1111 89
imp 1104 1112
imp 287 1113
all 1114
all 1115
all 1116
all 1117
all 1118
= 246 127
imp 1120 89
all 1121
imp 1122 89
= 59 142
imp 1124 89
all 1125
imp 1126 89
imp 926 1127
imp 891 1128
all 1129
= 5 280
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
imp 277 1135
imp 1136 89
= 184 278
imp 1138 89
all 1139
imp 1140 89
* 183 291
s 1142
= 7 1143
imp 1144 89
all 1145
imp 1146 89
* 1 1143
+ 1148 5
= 539 1149
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
imp 1147 1154
imp 1155 89
= 127 1149
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
imp 1147 1161
imp 1162 89
imp 1156 1163
imp 1141 1164
all 1165
all 1166
imp 1167 89
imp 1137 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
imp 926 1173
imp 1130 1174
imp 1123 1175
all 1176
all 1177
all 1178
all 1179
imp 339 1009
all 1181
all 1182
all 1183
all 1184
imp 215 1024
all 1186
all 1187
= 403 363
imp 1189 89
all 1190
imp 1191 89
* 402 5
+ 1193 127
= 1194 278
* 402 1
+ 1196 17
= 1197 278
imp 1198 219
imp 1195 1199
imp 1192 1200
all 1201
all 1202
all 1203
all 1204
all 1205
all 1206
= 184 271
imp 1208 89
all 1209
imp 1210 89
+ 949 17
= 1212 142
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
imp 1211 1217
imp 1218 89
= 950 142
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 948 1224
imp 1225 89
imp 1226 119
imp 1219 1227
all 1228
all 1229
all 1230
all 1231
imp 339 971
all 1233
all 1234
all 1235
all 1236
= 7 273
imp 1238 89
all 1239
imp 1240 89
+ 279 5
= 278 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1241 1247
imp 1248 89
imp 1249 119
imp 287 1250
all 1251
all 1252
all 1253
all 1254
all 1255
= 143 5
imp 1257 89
all 1258
imp 1259 89
* 183 142
s 1261
= 7 1262
imp 1263 89
all 1264
imp 1265 89
* 1 1262
+ 1267 5
= 127 1268
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
imp 1266 1273
imp 1274 89
imp 1156 1275
imp 1141 1276
all 1277
all 1278
imp 1279 89
all 1280
imp 1281 89
imp 1260 1282
imp 933 1283
imp 891 1284
all 1285
all 1286
all 1287
all 1288
s 1193
= 440 1290
imp 1291 89
all 1292
imp 1293 89
* 1 1290
+ 1295 127
= 17 1296
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
imp 1294 1301
imp 1302 89
= 184 291
imp 1304 89
all 1305
imp 1306 89
* 183 539
s 1308
= 7 1309
imp 1310 89
all 1311
imp 1312 89
* 1 1309
+ 1314 5
= 432 1315
imp 1316 89
all 1317
imp 1318 89
imp 1319 89
imp 1313 1320
imp 1321 89
imp 1322 339
imp 1307 1323
all 1324
all 1325
imp 1326 89
imp 1303 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
all 1335
all 1336
all 1337
all 1338
* 183 432
s 1340
= 7 1341
imp 1342 89
all 1343
imp 1344 89
* 1 1341
+ 1346 5
= 288 1347
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
imp 1345 1352
imp 1353 89
imp 1354 1156
imp 1141 1355
all 1356
all 1357
= 184 127
imp 1359 89
all 1360
imp 1361 89
= 278 1268
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
imp 1266 1367
imp 1368 89
imp 1369 1156
imp 1362 1370
imp 1358 1371
all 1372
all 1373
all 1374
all 1375
all 1376
all 1377
all 1378
imp 1307 359
all 1380
all 1381
imp 1303 89
imp 1382 1383
imp 1384 89
imp 1385 89
imp 319 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
= 184 441
imp 1395 89
all 1396
imp 1397 89
imp 1398 359
all 1399
all 1400
* 402 127
s 1402
+ 1403 1
s 402
* 1405 5
s 1406
= 1404 1407
imp 1408 89
all 1409
imp 1410 89
* 1 1407
+ 1412 1402
= 17 1413
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
imp 1411 1418
imp 1419 89
imp 1420 89
imp 1401 1421
imp 1422 89
imp 1423 89
imp 319 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
all 1430
imp 1431 89
imp 1394 1432
all 1433
all 1434
imp 1394 89
all 1436
imp 1437 89
all 1438
+ 278 127
= 1440 291
v n11
= 184 1442
imp 1443 89
all 1444
imp 1445 89
imp 1446 359
all 1447
all 1448
* 289 5
s 1450
= 364 1451
imp 1452 89
all 1453
imp 1454 89
* 1 1451
+ 1456 278
= 17 1457
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
imp 1455 1462
imp 1463 89
imp 1464 89
imp 1449 1465
imp 1466 89
imp 1467 89
imp 319 1468
imp 1469 89
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
= 403 771
imp 1477 89
all 1478
imp 1479 89
+ 776 142
= 17 1481
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
imp 1480 1486
imp 1487 89
imp 1488 89
imp 768 1489
imp 1490 89
imp 1491 89
imp 319 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
* 59 142
= 1501 17
+ 804 1
= 1503 291
imp 1504 89
all 1505
imp 1506 89
= 142 0
imp 1507 1508
= 298 539
imp 1510 89
all 1511
imp 1512 89
= 303 640
= 184 365
imp 1515 89
all 1516
imp 1517 89
imp 1518 359
all 1519
all 1520
v n13
s 1522
* 1523 5
s 1524
= 364 1525
imp 1526 89
all 1527
imp 1528 89
* 1 1525
+ 1530 278
= 17 1531
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
imp 1529 1536
imp 1537 89
imp 1538 89
imp 1521 1539
imp 1540 89
imp 1541 89
imp 319 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
* 59 432
= 1551 17
imp 1552 89
imp 468 1553
imp 1554 89
imp 1555 89
imp 431 1556
imp 1557 89
imp 1558 89
imp 1550 1559
imp 1560 89
imp 1561 89
imp 1514 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
imp 1513 1576
imp 1577 89
imp 1509 1578
imp 1579 89
imp 1502 1580
imp 468 1581
imp 1500 1582
imp 1476 1583
imp 1441 1584
all 1585
all 1586
all 1587
all 1588
all 1589
all 1590
all 1591
= 51 0
imp 270 1593
+ 0 127
= 1595 142
= 364 806
imp 1597 89
all 1598
imp 1599 89
+ 811 278
= 17 1601
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
imp 1600 1606
imp 1607 89
imp 1608 89
imp 803 1609
imp 1610 89
imp 1611 89
imp 319 1612
imp 1613 89
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
all 1618
imp 1619 89
= 403 253
imp 1621 89
all 1622
imp 1623 89
+ 258 142
= 17 1625
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
imp 1624 1630
imp 1631 89
imp 1632 89
imp 871 1633
imp 1634 89
imp 1635 89
imp 319 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
* 59 51
= 1645 17
imp 1646 89
imp 468 1647
imp 1648 89
imp 1649 89
imp 1644 1650
imp 1651 89
imp 1652 89
imp 1620 1653
imp 1654 89
imp 1655 89
imp 1596 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
imp 112 1670
imp 1671 89
imp 1594 1672
imp 1673 89
all 1674
imp 201 89
imp 1676 219
all 1677
all 1678
= 440 253
imp 1680 89
all 1681
imp 1682 89
+ 258 127
= 17 1684
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
imp 1683 1689
imp 1690 89
imp 1691 89
imp 871 1692
imp 1693 89
imp 1694 89
imp 319 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
= 1 51
imp 1703 1704
all 1705
= 440 1407
imp 1707 89
all 1708
imp 1709 89
+ 1412 127
= 17 1711
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
imp 1710 1716
imp 1717 89
imp 1718 89
imp 1401 1719
imp 1720 89
imp 1721 89
imp 319 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
= 184 539
imp 1731 89
all 1732
imp 1733 89
imp 1734 359
all 1735
all 1736
* 363 5
s 1738
= 440 1739
imp 1740 89
all 1741
imp 1742 89
* 1 1739
+ 1744 127
= 17 1745
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
imp 1743 1750
imp 1751 89
imp 1752 89
imp 1737 1753
imp 1754 89
imp 1755 89
imp 319 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
* 183 1
= 5 1765
imp 1766 89
imp 1764 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
imp 1730 1772
all 1773
all 1774
= 403 1739
imp 1776 89
all 1777
imp 1778 89
+ 1744 142
= 17 1780
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
imp 1779 1785
imp 1786 89
imp 1787 89
imp 1737 1788
imp 1789 89
imp 1790 89
imp 319 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
imp 1764 119
imp 1799 1800
all 1801
all 1802
all 1803
imp 468 1502
imp 1500 1805
imp 1476 1806
imp 1441 1807
imp 1580 1808
all 1809
all 1810
all 1811
all 1812
all 1813
all 1814
all 1815
+ 271 17
= 1817 142
= 364 142
imp 1819 89
all 1820
imp 1821 89
= 5 0
imp 1822 1823
= 143 278
imp 1825 89
all 1826
imp 1827 89
+ 539 127
= 1829 432
= 184 1522
imp 1831 89
all 1832
imp 1833 89
imp 1834 359
all 1835
all 1836
s 1442
* 1838 5
s 1839
= 364 1840
imp 1841 89
all 1842
imp 1843 89
* 1 1840
+ 1845 278
= 17 1846
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
imp 1844 1851
imp 1852 89
imp 1853 89
imp 1837 1854
imp 1855 89
imp 1856 89
imp 319 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
= 184 304
imp 1866 89
all 1867
imp 1868 89
imp 1869 359
all 1870
all 1871
= 403 658
imp 1873 89
all 1874
imp 1875 89
+ 663 142
= 17 1877
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
imp 1876 1882
imp 1883 89
imp 1884 89
imp 1872 1885
imp 1886 89
imp 1887 89
imp 319 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
* 59 278
= 1897 17
imp 1898 89
imp 468 1899
imp 1900 89
imp 1901 89
imp 1896 1902
imp 1903 89
imp 1904 89
imp 1865 1905
imp 1906 89
imp 1907 89
imp 1830 1908
imp 1909 89
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
imp 1828 1922
imp 1923 89
imp 1824 1924
imp 1925 89
= 364 402
imp 1927 89
all 1928
imp 1929 89
imp 1930 206
= 403 278
imp 1932 89
all 1933
imp 1934 89
+ 804 127
= 1936 432
= 184 404
imp 1938 89
all 1939
imp 1940 89
imp 1941 359
all 1942
all 1943
s 641
* 1945 5
s 1946
= 403 1947
imp 1948 89
all 1949
imp 1950 89
* 1 1947
+ 1952 142
= 17 1953
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
imp 1951 1958
imp 1959 89
imp 1960 89
imp 1944 1961
imp 1962 89
imp 1963 89
imp 319 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1502 89
imp 468 1973
imp 1974 89
imp 1975 89
imp 1972 1976
imp 1977 89
imp 1978 89
imp 1865 1979
imp 1980 89
imp 1981 89
imp 1937 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1935 1996
imp 1997 89
imp 1931 1998
imp 1999 89
+ 549 1
= 2001 402
imp 2002 89
all 2003
imp 2004 89
imp 2005 231
= 1936 769
= 184 1523
imp 2008 89
all 2009
imp 2010 89
imp 2011 359
all 2012
all 2013
s 1838
* 2015 5
s 2016
= 364 2017
imp 2018 89
all 2019
imp 2020 89
* 1 2017
+ 2022 278
= 17 2023
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
imp 2021 2028
imp 2029 89
imp 2030 89
imp 2014 2031
imp 2032 89
imp 2033 89
imp 319 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
+ 278 142
* 59 2043
= 2044 17
imp 2045 89
imp 468 2046
imp 2047 89
imp 2048 89
imp 1972 2049
imp 2050 89
imp 2051 89
imp 2042 2052
imp 2053 89
imp 2054 89
imp 2007 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 1192 2069
imp 2070 89
imp 2006 2071
imp 2072 89
imp 2000 2073
imp 1926 2074
imp 1818 2075
all 2076
all 2077
all 2078
all 2079
all 2080
imp 1394 891
all 2082
all 2083
= 440 17
imp 2085 89
all 2086
imp 2087 89
imp 2088 206
imp 1500 1976
imp 2090 89
imp 2091 89
imp 1476 2092
imp 2093 89
imp 2094 89
imp 1441 2095
imp 2096 89
imp 2097 89
all 2098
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
imp 1020 2109
imp 2110 89
imp 2089 2111
imp 2112 89
imp 2113 206
imp 2088 2114
all 2115
all 2116
all 2117
= 403 127
imp 2119 89
all 2120
imp 2121 89
imp 2122 1823
= 128 142
imp 2124 89
all 2125
imp 2126 89
+ 291 127
= 2128 539
imp 1872 672
imp 2130 89
imp 2131 89
imp 319 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
= 403 1451
imp 2141 89
all 2142
imp 2143 89
+ 1456 142
= 17 2145
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
imp 2144 2150
imp 2151 89
imp 2152 89
imp 1449 2153
imp 2154 89
imp 2155 89
imp 319 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 2164 1902
imp 2165 89
imp 2166 89
imp 2140 2167
imp 2168 89
imp 2169 89
imp 2129 2170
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
imp 2127 2184
imp 2185 89
imp 2123 2186
imp 2187 89
imp 2122 206
imp 2164 1976
imp 2190 89
imp 2191 89
imp 2140 2192
imp 2193 89
imp 2194 89
imp 2129 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
imp 2127 2209
imp 2210 89
imp 2189 2211
imp 2212 89
imp 2213 119
imp 2188 2214
all 2215
all 2216
all 2217
all 2218
imp 195 1593
= 760 142
imp 831 1650
imp 2222 89
imp 2223 89
imp 1620 2224
imp 2225 89
imp 2226 89
imp 2221 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 107 2241
imp 2242 89
imp 2220 2243
imp 2244 89
all 2245
= 403 271
imp 2247 89
all 2248
imp 2249 89
imp 2250 206
= 440 142
imp 2252 89
all 2253
imp 2254 89
+ 441 127
= 2256 539
= 184 1838
imp 2258 89
all 2259
imp 2260 89
imp 2261 359
all 2262
all 2263
s 289
* 2265 5
s 2266
= 403 2267
imp 2268 89
all 2269
imp 2270 89
* 1 2267
+ 2272 142
= 17 2273
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
imp 2271 2278
imp 2279 89
imp 2280 89
imp 2264 2281
imp 2282 89
imp 2283 89
imp 319 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2292 1976
imp 2293 89
imp 2294 89
imp 2140 2295
imp 2296 89
imp 2297 89
imp 2257 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 2255 2312
imp 2313 89
imp 2251 2314
imp 2315 89
+ 1405 1
= 2317 271
imp 2318 89
all 2319
imp 2320 89
imp 2321 231
= 440 402
imp 2323 89
all 2324
imp 2325 89
= 2256 804
= 364 1947
imp 2328 89
all 2329
imp 2330 89
+ 1952 278
= 17 2332
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
imp 2331 2337
imp 2338 89
imp 2339 89
imp 1944 2340
imp 2341 89
imp 2342 89
imp 319 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 2292 2049
imp 2352 89
imp 2353 89
imp 2351 2354
imp 2355 89
imp 2356 89
imp 2327 2357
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
imp 2368 89
all 2369
imp 2370 89
imp 2326 2371
imp 2372 89
imp 2322 2373
imp 2374 89
imp 2316 2375
imp 2188 2376
all 2377
all 2378
all 2379
all 2380
imp 2113 89
all 2382
imp 2383 89
all 2384
all 2385
= 364 0
imp 2387 89
all 2388
imp 2389 89
= 7 304
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
imp 1869 2395
imp 2396 89
* 304 278
* 594 1442
* 2399 142
+ 2398 2400
* 1522 5
+ 2401 2402
* 1522 1
+ 127 2404
= 2403 2405
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
* 1442 278
* 304 142
+ 2413 2414
+ 2415 2402
+ 17 2404
= 2416 2417
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
imp 2412 2425
imp 2426 89
imp 2427 89
imp 2397 2428
imp 2429 89
imp 579 2430
imp 564 2431
imp 548 2432
imp 532 2433
imp 2390 2434
all 2435
all 2436
all 2437
all 2438
all 2439
imp 266 89
imp 513 2441
imp 2442 89
imp 2443 89
imp 2440 2444
imp 2445 89
imp 2446 89
imp 266 2447
imp 2448 89
imp 2449 89
imp 513 2450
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
imp 2461 89
all 2462
imp 2463 89
all 2464
all 2465
all 2466
+ 69 1
= 2468 127
imp 2469 89
imp 1068 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 891 2478
all 2479
all 2480
= 1 127
imp 296 2482
+ 900 5
= 2484 142
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
imp 1068 2489
imp 2490 89
imp 1123 2491
imp 2492 89
imp 2483 2493
imp 2494 89
imp 2472 2495
all 2496
all 2497
all 2498
all 2499
= 1 17
imp 1823 2501
+ 70 5
= 2503 127
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
imp 1024 2508
imp 2509 89
imp 887 2510
imp 2511 89
imp 2502 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
all 2517
all 2518
* 142 5
+ 127 2520
* 142 1
+ 17 2522
= 2521 2523
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
+ 17 2520
+ 127 2522
= 2531 2532
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2530 2539
all 2540
all 2541
all 2542
imp 296 1823
= 7 142
imp 2545 89
all 2546
imp 2547 89
+ 994 1
= 2549 142
imp 2550 89
imp 2548 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 1123 2556
imp 2557 89
imp 2544 2558
imp 2559 89
imp 2472 2560
all 2561
all 2562
all 2563
all 2564
imp 1823 206
imp 887 2475
imp 2567 89
imp 2566 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
all 2573
all 2574
= 440 278
imp 2576 89
all 2577
imp 2578 89
* 142 127
+ 2580 17
= 2581 278
imp 2582 89
imp 2579 2583
imp 2584 89
= 7 278
imp 2586 89
all 2587
imp 2588 89
+ 2520 1
= 2590 278
imp 2591 89
imp 2589 2592
imp 2593 89
= 127 5
= 17 1
imp 2596 89
imp 2595 2597
imp 2598 89
imp 2594 2599
imp 2585 2600
all 2601
all 2602
all 2603
all 2604
all 2605
all 2606
imp 2495 2472
imp 2560 2608
imp 1123 2609
all 2610
all 2611
all 2612
all 2613
imp 2495 2469
imp 2560 2615
all 2616
all 2617
all 2618
all 2619
+ 17 163
+ 142 900
= 2621 2622
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2514 2629
all 2630
all 2631
all 2632
= 246 278
imp 2634 89
all 2635
imp 2636 89
= 7 539
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
imp 1734 2642
imp 2643 89
* 539 278
* 594 291
* 2646 142
+ 2645 2647
* 432 5
+ 2648 2649
* 432 1
+ 127 2651
= 2650 2652
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
* 291 278
* 539 142
+ 2660 2661
+ 2662 2649
+ 17 2651
= 2663 2664
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
imp 2659 2672
imp 2673 89
imp 2674 89
imp 2644 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2637 2683
all 2684
all 2685
all 2686
all 2687
all 2688
= 364 394
imp 2690 89
all 2691
imp 2692 89
= 7 320
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
imp 324 2698
imp 2699 89
* 320 278
v n16
* 594 2702
* 2703 142
+ 2701 2704
v n18
* 2706 5
+ 2705 2707
* 2706 1
+ 127 2709
= 2708 2710
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
* 2702 278
* 320 142
+ 2718 2719
+ 2720 2707
+ 17 2709
= 2721 2722
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
imp 2717 2730
imp 2731 89
imp 2732 89
imp 2700 2733
imp 2734 89
imp 579 2735
imp 564 2736
imp 548 2737
imp 532 2738
imp 2693 2739
all 2740
all 2741
all 2742
all 2743
all 2744
+ 769 1
* 289 127
s 2747
= 2746 2748
imp 2749 89
all 2750
imp 2751 89
* 1 2748
+ 2753 432
= 142 2754
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
imp 2752 2759
imp 2760 89
= 1503 1451
imp 2762 89
all 2763
imp 2764 89
+ 1456 539
= 17 2766
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
imp 2765 2771
imp 2772 89
imp 2773 89
imp 2761 2774
imp 2775 89
imp 2776 89
imp 2745 2777
imp 2778 89
imp 2779 89
imp 266 2780
imp 2781 89
imp 2782 89
imp 513 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
= 7 432
imp 2798 89
all 2799
imp 2800 89
imp 2801 89
imp 436 2802
imp 2803 89
* 432 278
* 594 539
* 2806 142
+ 2805 2807
* 288 5
+ 2808 2809
* 288 1
+ 127 2811
= 2810 2812
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
* 432 142
+ 2645 2820
+ 2821 2809
+ 17 2811
= 2822 2823
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
imp 2819 2831
imp 2832 89
s 394
= 364 2834
imp 2835 89
all 2836
imp 2837 89
imp 2838 2739
all 2839
all 2840
all 2841
all 2842
all 2843
* 2265 127
s 2845
= 639 2846
imp 2847 89
all 2848
imp 2849 89
* 1 2846
+ 2851 291
= 142 2852
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
imp 2850 2857
imp 2858 89
= 364 2267
imp 2860 89
all 2861
imp 2862 89
+ 2272 278
= 17 2864
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
imp 2863 2869
imp 2870 89
imp 2871 89
imp 2859 2872
imp 2873 89
imp 2874 89
imp 2844 2875
imp 2876 89
imp 2877 89
imp 266 2878
imp 2879 89
imp 2880 89
imp 513 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2833 2895
imp 2804 2896
imp 2797 2897
all 2898
all 2899
all 2900
all 2901
all 2902
all 2903
all 2904
all 2905
= 364 304
imp 2907 89
all 2908
imp 2909 89
= 7 365
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
imp 1518 2915
imp 2916 89
* 365 278
* 594 394
* 2919 142
+ 2918 2920
* 2702 5
+ 2921 2922
* 2702 1
+ 127 2924
= 2923 2925
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
* 394 278
* 365 142
+ 2933 2934
+ 2935 2922
+ 17 2924
= 2936 2937
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
imp 2932 2945
imp 2946 89
imp 2947 89
imp 2917 2948
imp 2949 89
imp 579 2950
imp 564 2951
imp 548 2952
imp 532 2953
imp 2910 2954
all 2955
all 2956
all 2957
all 2958
all 2959
* 804 127
s 2961
= 639 2962
imp 2963 89
all 2964
imp 2965 89
* 1 2962
+ 2967 291
= 142 2968
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
imp 2966 2973
imp 2974 89
imp 2975 1609
imp 2976 89
imp 2977 89
imp 2960 2978
imp 2979 89
imp 2980 89
imp 266 2981
imp 2982 89
imp 2983 89
imp 513 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
all 2990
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
imp 3001 89
all 3002
imp 3003 89
all 3004
imp 1123 3005
all 3006
all 3007
all 3008
= 7 291
imp 3010 89
all 3011
imp 3012 89
+ 404 1
= 3014 291
imp 3015 89
all 3016
imp 3017 89
imp 3018 296
= 298 304
imp 3020 89
all 3021
imp 3022 89
= 303 365
= 184 598
imp 3025 89
all 3026
imp 3027 89
imp 3028 359
all 3029
all 3030
s 2706
* 3032 5
s 3033
= 364 3034
imp 3035 89
all 3036
imp 3037 89
* 1 3034
+ 3039 278
= 17 3040
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
imp 3038 3045
imp 3046 89
imp 3047 89
imp 3031 3048
imp 3049 89
imp 3050 89
imp 319 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
imp 3059 477
imp 3060 89
imp 3061 89
imp 3024 3062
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
imp 3023 3076
imp 3077 89
imp 3019 3078
imp 3079 89
v n22
s 3081
= 184 3082
imp 3083 89
all 3084
imp 3085 89
= 7 3082
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
imp 3086 3091
imp 3092 89
v n23
s 3094
* 3095 5
+ 597 3096
* 3095 1
+ 127 3098
= 3097 3099
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
+ 613 3096
+ 17 3098
= 3107 3108
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
imp 3106 3116
imp 3117 89
imp 3118 89
imp 3093 3119
imp 3120 89
imp 579 3121
imp 564 3122
imp 548 3123
imp 532 3124
imp 517 3125
all 3126
all 3127
all 3128
all 3129
all 3130
imp 3131 675
imp 3132 89
imp 3133 89
imp 266 3134
imp 3135 89
imp 3136 89
imp 513 3137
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
imp 3148 89
all 3149
imp 3150 89
imp 3151 697
imp 3152 89
imp 3153 89
imp 3080 3154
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
imp 3165 730
imp 3166 89
imp 3167 89
imp 287 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 3013 3176
all 3177
imp 3178 89
imp 1787 3179
imp 3180 89
imp 3181 89
imp 266 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 1507 296
imp 1550 477
imp 3192 89
imp 3193 89
imp 1514 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
imp 1513 3208
imp 3209 89
imp 3191 3210
imp 3211 89
s 320
= 184 3213
imp 3214 89
all 3215
imp 3216 89
= 7 3213
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
imp 3217 3222
imp 3223 89
+ 597 3033
* 3032 1
+ 127 3226
= 3225 3227
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
+ 613 3033
+ 17 3226
= 3235 3236
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
imp 3234 3244
imp 3245 89
imp 3246 89
imp 3224 3247
imp 3248 89
imp 579 3249
imp 564 3250
imp 548 3251
imp 532 3252
imp 517 3253
all 3254
all 3255
all 3256
all 3257
all 3258
imp 3259 675
imp 3260 89
imp 3261 89
imp 266 3262
imp 3263 89
imp 3264 89
imp 513 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3279 697
imp 3280 89
imp 3281 89
imp 3212 3282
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
s 760
+ 3294 1
* 549 5
s 3296
= 3295 3297
imp 3298 89
all 3299
imp 3300 89
* 1 3297
+ 3302 760
= 17 3303
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
imp 3301 3308
imp 3309 89
= 7 441
imp 3311 89
all 3312
imp 3313 89
imp 3314 3176
all 3315
imp 3316 89
imp 3310 3317
imp 3318 89
imp 3319 89
imp 266 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
imp 3293 3328
imp 3190 3329
all 3330
all 3331
all 3332
all 3333
all 3334
+ 1838 1
= 3336 291
imp 3337 89
all 3338
imp 3339 89
imp 3340 296
= 298 1442
imp 3342 89
all 3343
imp 3344 89
= 303 394
= 184 580
imp 3347 89
all 3348
imp 3349 89
imp 3350 359
all 3351
all 3352
* 3213 5
s 3354
= 364 3355
imp 3356 89
all 3357
imp 3358 89
* 1 3355
+ 3360 278
= 17 3361
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
imp 3359 3366
imp 3367 89
imp 3368 89
imp 3353 3369
imp 3370 89
imp 3371 89
imp 319 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 3380 477
imp 3381 89
imp 3382 89
imp 3346 3383
imp 3384 89
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
all 3395
imp 3396 89
imp 3345 3397
imp 3398 89
imp 3341 3399
imp 3400 89
v n21
s 3402
= 184 3403
imp 3404 89
all 3405
imp 3406 89
= 7 3403
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
imp 3407 3412
imp 3413 89
* 3082 5
+ 597 3415
* 3082 1
+ 127 3417
= 3416 3418
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
+ 613 3415
+ 17 3417
= 3426 3427
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
imp 3425 3435
imp 3436 89
imp 3437 89
imp 3414 3438
imp 3439 89
imp 579 3440
imp 564 3441
imp 548 3442
imp 532 3443
imp 517 3444
all 3445
all 3446
all 3447
all 3448
all 3449
imp 3450 675
imp 3451 89
imp 3452 89
imp 266 3453
imp 3454 89
imp 3455 89
imp 513 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
imp 3470 697
imp 3471 89
imp 3472 89
imp 3401 3473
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
imp 3484 730
imp 3485 89
imp 3486 89
imp 287 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
imp 2589 3495
all 3496
imp 3497 89
imp 1303 3498
imp 3499 89
imp 3500 89
imp 266 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
all 3512
all 3513
all 3514
= 127 70
imp 3516 89
imp 695 3517
imp 3518 89
imp 3519 89
imp 498 3520
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3531 730
imp 3532 89
imp 3533 89
imp 287 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
imp 270 3542
all 3543
imp 3544 89
imp 266 3545
imp 3546 89
imp 3547 89
imp 266 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
all 3556
all 3557
imp 3151 3517
imp 3559 89
imp 3560 89
imp 3080 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3572 730
imp 3573 89
imp 3574 89
imp 287 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
imp 3013 3583
all 3584
imp 3585 89
imp 1787 3586
imp 3587 89
imp 3588 89
imp 266 3589
imp 3590 89
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3279 3517
imp 3598 89
imp 3599 89
imp 3212 3600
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
imp 3314 3583
all 3612
imp 3613 89
imp 3310 3614
imp 3615 89
imp 3616 89
imp 266 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3611 3625
imp 3597 3626
all 3627
all 3628
all 3629
all 3630
all 3631
imp 3470 3517
imp 3633 89
imp 3634 89
imp 3401 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 3646 730
imp 3647 89
imp 3648 89
imp 287 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 2589 3657
all 3658
imp 3659 89
imp 1303 3660
imp 3661 89
imp 3662 89
imp 266 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
all 3674
all 3675
all 3676
= 7 363
imp 3678 89
all 3679
imp 3680 89
imp 3681 3495
all 3682
imp 3683 89
imp 1718 3684
imp 3685 89
imp 3686 89
imp 266 3687
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
= 403 443
imp 3696 89
all 3697
imp 3698 89
+ 448 142
= 17 3700
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
imp 3699 3705
imp 3706 89
+ 1523 1
= 3708 291
imp 3709 89
all 3710
imp 3711 89
imp 3712 296
= 298 1522
imp 3714 89
all 3715
imp 3716 89
= 303 2702
= 184 3402
imp 3719 89
all 3720
imp 3721 89
imp 3722 359
all 3723
all 3724
* 581 5
s 3726
= 364 3727
imp 3728 89
all 3729
imp 3730 89
* 1 3727
+ 3732 278
= 17 3733
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
imp 3731 3738
imp 3739 89
imp 3740 89
imp 3725 3741
imp 3742 89
imp 3743 89
imp 319 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3752 477
imp 3753 89
imp 3754 89
imp 3718 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 3717 3769
imp 3770 89
imp 3713 3771
imp 3772 89
= 184 3095
imp 3774 89
all 3775
imp 3776 89
= 7 3095
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
imp 3777 3782
imp 3783 89
v n24
s 3785
* 3786 5
+ 597 3787
* 3786 1
+ 127 3789
= 3788 3790
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
+ 613 3787
+ 17 3789
= 3798 3799
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
imp 3797 3807
imp 3808 89
imp 3809 89
imp 3784 3810
imp 3811 89
imp 579 3812
imp 564 3813
imp 548 3814
imp 532 3815
imp 517 3816
all 3817
all 3818
all 3819
all 3820
all 3821
imp 3822 675
imp 3823 89
imp 3824 89
imp 266 3825
imp 3826 89
imp 3827 89
imp 513 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
imp 3842 697
imp 3843 89
imp 3844 89
imp 3773 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 3856 730
imp 3857 89
imp 3858 89
imp 287 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
imp 2641 3867
all 3868
imp 3869 89
imp 3707 3870
imp 3871 89
imp 3872 89
imp 266 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
= 2746 539
imp 3882 89
all 3883
imp 3884 89
imp 3885 296
+ 539 1
= 3887 432
imp 3888 89
all 3889
imp 3890 89
+ 640 127
= 3892 1442
= 184 2702
imp 3894 89
all 3895
imp 3896 89
imp 3897 359
all 3898
all 3899
* 2834 5
s 3901
= 364 3902
imp 3903 89
all 3904
imp 3905 89
* 1 3902
+ 3907 278
= 17 3908
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
imp 3906 3913
imp 3914 89
imp 3915 89
imp 3900 3916
imp 3917 89
imp 3918 89
imp 319 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
= 403 1525
imp 3928 89
all 3929
imp 3930 89
+ 1530 142
= 17 3932
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
imp 3931 3937
imp 3938 89
imp 3939 89
imp 1521 3940
imp 3941 89
imp 3942 89
imp 319 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 3951 474
imp 3952 89
imp 3953 89
imp 3927 3954
imp 3955 89
imp 3956 89
imp 3893 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 3891 3971
imp 3972 89
imp 3886 3973
imp 3974 89
= 364 2702
imp 3976 89
all 3977
imp 3978 89
= 184 3032
imp 3980 89
all 3981
imp 3982 89
= 7 3032
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
imp 3983 3988
imp 3989 89
+ 597 3726
* 581 1
+ 127 3992
= 3991 3993
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
+ 613 3726
+ 17 3992
= 4001 4002
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
imp 4000 4010
imp 4011 89
imp 4012 89
imp 3990 4013
imp 4014 89
imp 579 4015
imp 564 4016
imp 548 4017
imp 532 4018
imp 3979 4019
all 4020
all 4021
all 4022
all 4023
all 4024
* 1838 127
s 4026
= 639 4027
imp 4028 89
all 4029
imp 4030 89
* 1 4027
+ 4032 291
= 142 4033
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
imp 4031 4038
imp 4039 89
imp 4040 1854
imp 4041 89
imp 4042 89
imp 4025 4043
imp 4044 89
imp 4045 89
imp 266 4046
imp 4047 89
imp 4048 89
imp 513 4049
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
imp 4063 697
imp 4064 89
imp 4065 89
imp 3975 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
= 17 8
imp 4078 89
imp 4077 4079
imp 4080 89
imp 4081 89
imp 3881 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 3695 4090
all 4091
all 4092
all 4093
all 4094
* 278 5
+ 142 4096
* 278 1
+ 127 4098
= 4097 4099
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
+ 127 4096
+ 17 4098
= 4107 4108
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
= 4097 4108
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 4115 4122
imp 4106 4123
all 4124
all 4125
all 4126
all 4127
= 184 17
imp 4129 89
all 4130
imp 4131 89
imp 4132 206
= 25 17
imp 4134 89
all 4135
imp 4136 89
= 1440 278
imp 796 2092
imp 4139 89
imp 4140 89
imp 4138 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
imp 4137 4155
imp 4156 89
imp 4133 4157
imp 4158 89
imp 4159 1704
all 4160
all 4161
= 7 394
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
imp 398 4167
imp 4168 89
* 594 1522
* 4170 142
+ 2933 4171
* 365 5
+ 4172 4173
* 365 1
+ 127 4175
= 4174 4176
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
all 4181
imp 4182 89
* 1522 278
* 394 142
+ 4184 4185
+ 4186 4173
+ 17 4175
= 4187 4188
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
imp 4183 4196
imp 4197 89
imp 4198 89
imp 4169 4199
imp 4200 89
imp 579 4201
imp 564 4202
imp 548 4203
imp 532 4204
imp 2390 4205
all 4206
all 4207
all 4208
all 4209
all 4210
= 639 500
imp 4212 89
all 4213
imp 4214 89
+ 505 291
= 142 4216
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
imp 4215 4221
imp 4222 89
= 364 253
imp 4224 89
all 4225
imp 4226 89
+ 258 278
= 17 4228
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
imp 4227 4233
imp 4234 89
imp 4235 89
imp 4223 4236
imp 4237 89
imp 4238 89
imp 4211 4239
imp 4240 89
imp 4241 89
imp 266 4242
imp 4243 89
imp 4244 89
imp 513 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
= 5 51
imp 4260 207
imp 4261 89
imp 4259 4262
all 4263
all 4264
all 4265
all 4266
all 4267
= 364 404
imp 4269 89
all 4270
imp 4271 89
imp 4272 2954
all 4273
all 4274
all 4275
all 4276
all 4277
s 804
* 4279 127
s 4280
= 639 4281
imp 4282 89
all 4283
imp 4284 89
* 1 4281
+ 4286 291
= 142 4287
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
imp 4285 4292
imp 4293 89
* 4279 5
s 4295
= 364 4296
imp 4297 89
all 4298
imp 4299 89
* 1 4296
+ 4301 278
= 17 4302
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
imp 4300 4307
imp 4308 89
imp 4309 89
imp 4294 4310
imp 4311 89
imp 4312 89
imp 4278 4313
imp 4314 89
imp 4315 89
imp 266 4316
imp 4317 89
imp 4318 89
imp 513 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
= 639 2748
imp 4334 89
all 4335
imp 4336 89
+ 2753 291
= 142 4338
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
imp 4337 4343
imp 4344 89
imp 4345 1465
imp 4346 89
imp 4347 89
imp 2745 4348
imp 4349 89
imp 4350 89
imp 266 4351
imp 4352 89
imp 4353 89
imp 513 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
= 403 432
imp 4369 89
all 4370
imp 4371 89
= 440 432
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
imp 4372 4377
imp 4378 89
* 432 127
* 2806 17
+ 4380 4381
+ 4382 2809
+ 278 2811
= 4383 4384
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
* 539 127
* 432 17
+ 4392 4393
+ 4394 2809
+ 142 2811
= 4395 4396
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
imp 4391 4404
imp 4405 89
imp 4406 89
imp 4379 4407
imp 4408 89
imp 4409 89
imp 4368 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4333 4418
all 4419
all 4420
all 4421
all 4422
all 4423
all 4424
= 70 5
imp 4426 89
all 4427
imp 4428 89
imp 207 123
imp 4429 4430
all 4431
all 4432
imp 231 89
all 4434
imp 4435 89
imp 4436 206
all 4437
= 900 18
imp 4439 89
all 4440
imp 4441 89
= 900 5
imp 4443 89
all 4444
imp 4445 89
imp 4442 4446
imp 904 4447
all 4448
all 4449
all 4450
imp 4442 904
imp 4446 4452
all 4453
all 4454
all 4455
+ 0 900
= 2621 4457
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
imp 4464 4429
all 4465
all 4466
+ 17 142
+ 4468 4096
+ 17 127
+ 4470 4098
= 4469 4471
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 4478 4106
all 4479
all 4480
all 4481
all 4482
imp 4106 4478
all 4484
all 4485
all 4486
all 4487
imp 4429 4464
all 4489
all 4490
+ 127 17
+ 4492 2522
= 2521 4493
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 4500 4446
imp 4446 4500
imp 4502 89
imp 4501 4503
imp 4504 89
all 4505
all 4506
all 4507
+ 4470 1
= 4509 5
imp 4510 89
all 4511
imp 4512 89
imp 201 4513
imp 2530 4514
all 4515
all 4516
all 4517
+ 5 127
= 184 4519
imp 4520 89
all 4521
imp 4522 89
imp 4523 123
imp 2530 4524
all 4525
all 4526
all 4527
imp 1068 119
imp 1362 4529
imp 2530 4530
all 4531
all 4532
all 4533
= 403 288
imp 4535 89
all 4536
imp 4537 89
= 440 288
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
imp 4538 4543
imp 4544 89
= 7 288
imp 4546 89
all 4547
imp 4548 89
imp 4549 89
imp 800 4550
imp 4551 89
* 288 539
* 594 432
* 4554 291
+ 4553 4555
* 640 5
+ 4556 4557
* 640 1
+ 278 4559
= 4558 4560
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
* 432 539
* 288 291
+ 4568 4569
+ 4570 4557
+ 142 4559
= 4571 4572
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
imp 4567 4580
imp 4581 89
+ 127 4559
= 4558 4583
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
+ 17 4559
= 4571 4591
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
imp 4590 4599
imp 4600 89
imp 4601 2599
imp 4582 4602
imp 4552 4603
imp 4545 4604
all 4605
all 4606
all 4607
all 4608
all 4609
all 4610
all 4611
all 4612
all 4613
imp 4368 2599
imp 2797 4615
all 4616
all 4617
all 4618
all 4619
all 4620
all 4621
all 4622
all 4623
+ 4279 1
= 4625 804
imp 4626 89
all 4627
imp 4628 89
imp 4629 296
= 1503 804
imp 4631 89
all 4632
imp 4633 89
+ 641 127
= 4635 641
= 184 366
imp 4637 89
all 4638
imp 4639 89
imp 4640 359
all 4641
all 4642
s 1523
* 4644 5
s 4645
= 364 4646
imp 4647 89
all 4648
imp 4649 89
* 1 4646
+ 4651 278
= 17 4652
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
imp 4650 4657
imp 4658 89
imp 4659 89
imp 4643 4660
imp 4661 89
imp 4662 89
imp 319 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
= 403 4646
imp 4672 89
all 4673
imp 4674 89
+ 4651 142
= 17 4676
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
imp 4675 4681
imp 4682 89
imp 4683 89
imp 4643 4684
imp 4685 89
imp 4686 89
imp 319 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
imp 4695 474
imp 4696 89
imp 4697 89
imp 4671 4698
imp 4699 89
imp 4700 89
imp 4636 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 4634 4715
imp 4716 89
imp 4630 4717
imp 4718 89
s 2702
= 364 4720
imp 4721 89
all 4722
imp 4723 89
= 184 4720
imp 4725 89
all 4726
imp 4727 89
= 7 4720
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
imp 4728 4733
imp 4734 89
+ 597 3354
* 3213 1
+ 127 4737
= 4736 4738
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
+ 613 3354
+ 17 4737
= 4746 4747
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
imp 4745 4755
imp 4756 89
imp 4757 89
imp 4735 4758
imp 4759 89
imp 579 4760
imp 564 4761
imp 548 4762
imp 532 4763
imp 4724 4764
all 4765
all 4766
all 4767
all 4768
all 4769
* 2015 127
s 4771
= 639 4772
imp 4773 89
all 4774
imp 4775 89
* 1 4772
+ 4777 291
= 142 4778
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
imp 4776 4783
imp 4784 89
imp 4785 2031
imp 4786 89
imp 4787 89
imp 4770 4788
imp 4789 89
imp 4790 89
imp 266 4791
imp 4792 89
imp 4793 89
imp 513 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
= 278 69
imp 4809 89
imp 4808 4810
imp 4811 89
imp 4812 89
imp 4719 4813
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
= 364 1523
imp 4825 89
all 4826
imp 4827 89
= 7 1523
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
imp 2011 4833
imp 4834 89
+ 597 3901
* 2834 1
+ 127 4837
= 4836 4838
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
+ 613 3901
+ 17 4837
= 4846 4847
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
imp 4845 4855
imp 4856 89
imp 4857 89
imp 4835 4858
imp 4859 89
imp 579 4860
imp 564 4861
imp 548 4862
imp 532 4863
imp 4828 4864
all 4865
all 4866
all 4867
all 4868
all 4869
s 769
* 4871 127
s 4872
= 639 4873
imp 4874 89
all 4875
imp 4876 89
* 1 4873
+ 4878 291
= 142 4879
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
imp 4877 4884
imp 4885 89
* 4871 5
s 4887
= 364 4888
imp 4889 89
all 4890
imp 4891 89
* 1 4888
+ 4893 278
= 17 4894
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
imp 4892 4899
imp 4900 89
imp 4901 89
imp 4886 4902
imp 4903 89
imp 4904 89
imp 4870 4905
imp 4906 89
imp 4907 89
imp 266 4908
imp 4909 89
imp 4910 89
imp 513 4911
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
imp 4925 37
imp 4824 4926
all 4927
all 4928
all 4929
all 4930
+ 148 4096
+ 4492 4098
= 4932 4933
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
imp 4106 4940
all 4941
all 4942
all 4943
all 4944
* 291 5
+ 278 4946
* 291 1
+ 142 4948
= 4947 4949
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
+ 127 4946
+ 17 4948
= 4957 4958
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
+ 1440 4946
+ 148 4948
= 4966 4967
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
all 4972
imp 4973 89
imp 4965 4974
imp 4956 4975
all 4976
all 4977
all 4978
all 4979
all 4980
+ 641 1
= 4982 291
imp 4983 89
all 4984
imp 4985 89
imp 4986 296
= 298 640
imp 4988 89
all 4989
imp 4990 89
= 303 1522
= 184 2706
imp 4993 89
all 4994
imp 4995 89
imp 4996 359
all 4997
all 4998
* 4720 5
s 5000
= 364 5001
imp 5002 89
all 5003
imp 5004 89
* 1 5001
+ 5006 278
= 17 5007
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
imp 5005 5012
imp 5013 89
imp 5014 89
imp 4999 5015
imp 5016 89
imp 5017 89
imp 319 5018
imp 5019 89
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
imp 5026 477
imp 5027 89
imp 5028 89
imp 4992 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
imp 4991 5043
imp 5044 89
imp 4987 5045
imp 5046 89
= 184 599
imp 5048 89
all 5049
imp 5050 89
= 7 599
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
imp 5051 5056
imp 5057 89
* 3403 5
+ 597 5059
* 3403 1
+ 127 5061
= 5060 5062
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
+ 613 5059
+ 17 5061
= 5070 5071
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
imp 5069 5079
imp 5080 89
imp 5081 89
imp 5058 5082
imp 5083 89
imp 579 5084
imp 564 5085
imp 548 5086
imp 532 5087
imp 517 5088
all 5089
all 5090
all 5091
all 5092
all 5093
imp 5094 675
imp 5095 89
imp 5096 89
imp 266 5097
imp 5098 89
imp 5099 89
imp 513 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
imp 5114 697
imp 5115 89
imp 5116 89
imp 5047 5117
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
imp 5128 730
imp 5129 89
imp 5130 89
imp 287 5131
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
imp 270 5139
all 5140
imp 5141 89
imp 1691 5142
imp 5143 89
imp 5144 89
imp 266 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
all 5151
imp 5152 89
imp 5153 206
all 5154
all 5155
all 5156
imp 2390 296
= 2 278
imp 5159 89
all 5160
imp 5161 89
= 1595 432
imp 1644 474
imp 5164 89
imp 5165 89
imp 1865 5166
imp 5167 89
imp 5168 89
imp 5163 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
imp 5162 5183
imp 5184 89
imp 5158 5185
imp 5186 89
= 7 366
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
imp 4640 5192
imp 5193 89
+ 597 5000
* 4720 1
+ 127 5196
= 5195 5197
imp 5198 89
all 5199
imp 5200 89
imp 5201 89
all 5202
imp 5203 89
+ 613 5000
+ 17 5196
= 5205 5206
imp 5207 89
all 5208
imp 5209 89
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
imp 5204 5214
imp 5215 89
imp 5216 89
imp 5194 5217
imp 5218 89
imp 579 5219
imp 564 5220
imp 548 5221
imp 532 5222
imp 2390 5223
all 5224
all 5225
all 5226
all 5227
all 5228
imp 5229 4239
imp 5230 89
imp 5231 89
imp 266 5232
imp 5233 89
imp 5234 89
imp 513 5235
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 5249 697
imp 5250 89
imp 5251 89
imp 5187 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
imp 5263 1704
all 5264
all 5265
all 5266
* 306 5
s 5268
= 440 5269
imp 5270 89
all 5271
imp 5272 89
* 1 5269
+ 5274 127
= 17 5275
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
imp 5273 5280
imp 5281 89
= 7 51
imp 5283 89
all 5284
imp 5285 89
imp 5286 5139
all 5287
imp 5288 89
imp 5282 5289
imp 5290 89
imp 5291 89
imp 266 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 5300 1704
all 5301
all 5302
all 5303
+ 17 900
= 2621 5305
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
all 5310
imp 5311 89
all 5312
all 5313
imp 1020 216
imp 132 206
imp 5316 89
imp 5315 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
all 5322
all 5323
imp 930 930
imp 102 5325
all 5326
imp 5327 89
imp 92 5328
imp 5329 89
imp 5330 89
imp 102 5331
imp 5332 89
all 5333
imp 1061 930
imp 1127 5335
all 5336
imp 5337 89
imp 930 5338
imp 5339 89
imp 5340 89
imp 1061 5341
imp 5342 89
imp 1127 930
imp 1061 5344
all 5345
imp 5346 89
imp 1061 5347
imp 5348 89
imp 5349 89
imp 930 5350
imp 5351 89
imp 5343 5352
all 5353
all 5354
all 5355
= 2522 127
imp 5357 89
all 5358
imp 5359 89
imp 2530 4115
imp 5360 5361
all 5362
all 5363
all 5364
all 5365
imp 1013 930
imp 1127 5367
all 5368
imp 5369 89
imp 1127 5370
imp 5371 89
imp 5372 89
imp 1061 5373
imp 5374 89
imp 1061 5367
all 5376
imp 5377 89
imp 1127 5378
imp 5379 89
imp 5380 89
imp 930 5381
imp 5382 89
imp 5375 5383
imp 4106 5384
all 5385
all 5386
all 5387
all 5388
= 127 0
= 5 17
imp 5390 5391
= 184 142
imp 5393 89
all 5394
imp 5395 89
+ 2522 17
= 5397 127
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
imp 5396 5402
imp 5403 89
imp 1005 5404
imp 5405 89
imp 5392 5406
imp 5407 89
imp 1013 5344
all 5409
imp 5410 89
imp 1061 5411
imp 5412 89
imp 5413 89
imp 1127 5414
imp 5415 89
imp 5383 5416
imp 5408 5417
all 5418
all 5419
all 5420
all 5421
imp 5343 89
all 5423
imp 5424 89
imp 1020 5425
all 5426
all 5427
all 5428
all 5425
all 5430
imp 4429 4446
imp 904 5432
all 5433
all 5434
all 5435
* 994 1
= 5437 163
imp 5438 89
all 5439
imp 5440 89
imp 4429 5441
all 5442
all 5443
all 5444
imp 296 89
imp 5441 4429
imp 5446 5447
all 5448
all 5449
all 5450
= 900 278
imp 5452 89
all 5453
imp 5454 89
= 900 142
imp 5456 89
all 5457
imp 5458 89
= 59 291
imp 5460 89
all 5461
imp 5462 89
imp 1013 1127
imp 5463 5464
all 5465
imp 5466 89
imp 5459 5467
imp 5468 89
imp 5469 89
imp 5455 5470
imp 5471 89
* 17 278
= 59 5473
imp 5474 89
all 5475
imp 5476 89
* 17 142
= 59 5478
imp 5479 89
all 5480
imp 5481 89
* 17 127
= 59 5483
imp 5484 89
all 5485
imp 5486 89
imp 5482 5487
imp 5477 5488
imp 5472 5489
all 5490
all 5491
all 5492
all 5493
all 5494
imp 119 4429
all 5496
all 5497
imp 930 1704
imp 1061 5499
all 5500
= 55 17
imp 5502 89
all 5503
imp 5504 89
= 59 51
imp 5506 89
all 5507
imp 5508 89
imp 930 5509
imp 1061 5510
all 5511
imp 5512 89
imp 97 5513
imp 5514 89
imp 5515 89
imp 5505 5516
imp 5517 89
imp 5501 5518
all 5519
all 5520
imp 1061 1704
imp 930 5522
all 5523
= 59 994
imp 5525 89
all 5526
imp 5527 89
imp 5528 1061
imp 1061 5528
imp 5530 89
imp 5529 5531
imp 5532 89
imp 5524 5533
all 5534
all 5535
all 5536
= 48 5
imp 5538 89
all 5539
imp 5540 89
imp 5541 206
all 5542
imp 930 119
imp 4429 5544
all 5545
all 5546
imp 5509 1704
all 5548
= 307 5
imp 5550 89
all 5551
imp 5552 89
imp 1704 89
= 1 5
imp 5554 5555
imp 930 5556
all 5557
imp 5558 89
imp 5553 5559
imp 5560 89
imp 5509 89
imp 5561 5562
all 5563
imp 1127 1704
imp 930 5565
all 5566
imp 5528 930
imp 930 5528
imp 5569 89
imp 5568 5570
imp 5571 89
imp 5567 5572
all 5573
all 5574
all 5575
imp 4446 132
imp 1394 5577
all 5578
all 5579
imp 5561 5580
all 5581
imp 1394 4429
imp 887 5583
all 5584
all 5585
+ 432 291
= 184 5587
imp 5588 89
all 5589
imp 5590 89
imp 5591 359
all 5592
all 5593
+ 291 142
s 5595
* 5596 5
s 5597
= 440 5598
imp 5599 89
all 5600
imp 5601 89
* 1 5598
+ 5603 127
= 17 5604
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
imp 5602 5609
imp 5610 89
imp 5611 89
imp 5594 5612
imp 5613 89
imp 5614 89
imp 319 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
imp 5623 4446
all 5624
all 5625
imp 1394 5626
all 5627
all 5628
imp 3707 89
imp 439 5630
imp 5631 89
imp 5632 89
imp 319 5633
imp 5634 89
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
imp 1764 4429
imp 5641 5642
all 5643
all 5644
imp 123 5645
all 5646
all 5647
imp 1394 4446
all 5649
imp 123 5650
imp 887 5651
all 5652
all 5653
= 307 278
imp 5655 89
all 5656
imp 5657 89
= 1 278
imp 5554 5659
imp 5463 5660
all 5661
imp 5662 89
imp 5658 5663
imp 5664 89
+ 278 1
= 5666 17
imp 5667 89
all 5668
imp 5669 89
= 4492 5
imp 5396 206
= 143 17
imp 5673 89
all 5674
imp 5675 89
= 1829 278
imp 1896 1976
imp 5678 89
imp 5679 89
imp 796 5680
imp 5681 89
imp 5682 89
imp 5677 5683
imp 5684 89
imp 5685 89
all 5686
imp 5687 89
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
imp 5676 5697
imp 5698 89
imp 5672 5699
imp 5700 89
= 4098 5
imp 5702 89
all 5703
imp 5704 89
imp 5701 5705
imp 5671 5706
imp 5670 5707
imp 2579 5708
imp 1935 5709
imp 5665 5710
all 5711
all 5712
all 5713
all 5714
all 5715
= 307 127
imp 5717 89
all 5718
imp 5719 89
imp 5554 2482
imp 1127 5721
all 5722
imp 5723 89
imp 5720 5724
imp 5725 89
imp 132 120
imp 1020 206
imp 5728 89
imp 5727 5729
imp 5730 89
imp 5731 2548
all 5732
imp 1362 206
= 2128 278
imp 796 2192
imp 5736 89
imp 5737 89
imp 5735 5738
imp 5739 89
imp 5740 89
all 5741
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
imp 132 5752
imp 5753 89
imp 5734 5754
imp 5755 89
= 2522 5
imp 5757 89
all 5758
imp 5759 89
imp 5756 5760
all 5761
imp 136 5762
imp 5733 5763
imp 1362 5764
imp 5726 5765
all 5766
all 5767
all 5768
= 307 17
imp 5770 89
all 5771
imp 5772 89
imp 5554 2501
imp 1061 5774
all 5775
imp 5776 89
imp 5773 5777
imp 5778 89
imp 2113 4446
all 5780
imp 1024 5781
imp 207 5782
imp 5779 5783
all 5784
all 5785
= 307 271
imp 5787 89
all 5788
imp 5789 89
= 59 402
imp 5791 89
all 5792
imp 5793 89
= 1 271
imp 5554 5795
imp 5794 5796
all 5797
imp 5798 89
imp 5790 5799
imp 5800 89
s 441
+ 5802 1
= 5803 278
imp 5804 89
all 5805
imp 5806 89
imp 5807 296
= 5666 441
imp 5809 89
all 5810
imp 5811 89
+ 432 127
= 5813 289
= 184 2834
imp 5815 89
all 5816
imp 5817 89
imp 5818 359
all 5819
all 5820
s 404
* 5822 5
s 5823
= 364 5824
imp 5825 89
all 5826
imp 5827 89
* 1 5824
+ 5829 278
= 17 5830
imp 5831 89
all 5832
imp 5833 89
imp 5834 89
imp 5828 5835
imp 5836 89
imp 5837 89
imp 5821 5838
imp 5839 89
imp 5840 89
imp 319 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
= 403 1840
imp 5850 89
all 5851
imp 5852 89
+ 1845 142
= 17 5854
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
imp 5853 5859
imp 5860 89
imp 5861 89
imp 1837 5862
imp 5863 89
imp 5864 89
imp 319 5865
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
imp 5873 474
imp 5874 89
imp 5875 89
imp 5849 5876
imp 5877 89
imp 5878 89
imp 5814 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
all 5888
imp 5889 89
imp 5890 89
all 5891
imp 5892 89
imp 5812 5893
imp 5894 89
imp 5808 5895
imp 5896 89
imp 2693 5223
all 5898
all 5899
all 5900
all 5901
all 5902
imp 5903 4348
imp 5904 89
imp 5905 89
imp 266 5906
imp 5907 89
imp 5908 89
imp 513 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
imp 5923 697
imp 5924 89
imp 5925 89
imp 5897 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
= 949 5
imp 5938 89
all 5939
imp 5940 89
imp 5937 5941
imp 1211 5942
imp 887 5943
imp 5801 5944
all 5945
all 5946
all 5947
= 307 6
imp 5949 89
all 5950
imp 5951 89
= 59 183
imp 5953 89
all 5954
imp 5955 89
= 1 6
imp 5554 5957
imp 5956 5958
all 5959
imp 5960 89
imp 5952 5961
imp 5962 89
= 7 183
imp 5964 89
all 5965
imp 5966 89
+ 2015 1
= 5968 291
imp 5969 89
all 5970
imp 5971 89
imp 5972 296
= 298 1838
imp 5974 89
all 5975
imp 5976 89
= 303 2834
imp 585 359
all 5979
all 5980
s 3213
* 5982 5
s 5983
= 364 5984
imp 5985 89
all 5986
imp 5987 89
* 1 5984
+ 5989 278
= 17 5990
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
imp 5988 5995
imp 5996 89
imp 5997 89
imp 5981 5998
imp 5999 89
imp 6000 89
imp 319 6001
imp 6002 89
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
imp 6009 477
imp 6010 89
imp 6011 89
imp 5978 6012
imp 6013 89
imp 6014 89
all 6015
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
imp 6023 89
all 6024
imp 6025 89
imp 5977 6026
imp 6027 89
imp 5973 6028
imp 6029 89
imp 6030 5117
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
imp 6041 730
imp 6042 89
imp 6043 89
imp 287 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
imp 3681 6052
all 6053
imp 6054 89
imp 1718 6055
imp 6056 89
imp 6057 89
imp 266 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
+ 17 1193
+ 51 1196
= 6067 6068
imp 6069 89
all 6070
imp 6071 89
imp 6072 89
all 6073
imp 6074 89
imp 6066 6075
all 6076
imp 5967 6077
all 6078
imp 5963 6079
all 6080
imp 3681 3657
all 6082
imp 6083 89
imp 1718 6084
imp 6085 89
imp 6086 89
imp 266 6087
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
all 6093
imp 6094 89
imp 3842 3517
imp 6096 89
imp 6097 89
imp 3773 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
all 6104
imp 6105 89
imp 6106 89
all 6107
imp 6108 89
imp 6109 730
imp 6110 89
imp 6111 89
imp 287 6112
imp 6113 89
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
all 6118
imp 6119 89
imp 2641 6120
all 6121
imp 6122 89
imp 3707 6123
imp 6124 89
imp 6125 89
imp 266 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
all 6132
imp 6133 89
imp 4063 3517
imp 6135 89
imp 6136 89
imp 3975 6137
imp 6138 89
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
all 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
imp 6148 4079
imp 6149 89
imp 6150 89
imp 6134 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
imp 6095 6159
all 6160
all 6161
all 6162
all 6163
= 278 70
imp 6165 89
imp 4808 6166
imp 6167 89
imp 6168 89
imp 4719 6169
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
imp 4925 2596
imp 6180 6181
all 6182
all 6183
all 6184
all 6185
imp 5114 3517
imp 6187 89
imp 6188 89
imp 5047 6189
imp 6190 89
imp 6191 89
all 6192
imp 6193 89
imp 6194 89
all 6195
imp 6196 89
imp 6197 89
all 6198
imp 6199 89
imp 6200 730
imp 6201 89
imp 6202 89
imp 287 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
imp 6208 89
all 6209
imp 6210 89
imp 270 6211
all 6212
imp 6213 89
imp 1691 6214
imp 6215 89
imp 6216 89
imp 266 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
imp 6225 206
all 6226
all 6227
all 6228
imp 5249 3517
imp 6230 89
imp 6231 89
imp 5187 6232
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
imp 6243 206
all 6244
all 6245
all 6246
imp 5286 6211
all 6248
imp 6249 89
imp 5282 6250
imp 6251 89
imp 6252 89
imp 266 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
all 6259
imp 6260 89
imp 6261 206
all 6262
all 6263
all 6264
imp 5923 3517
imp 6266 89
imp 6267 89
imp 5897 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
all 6277
imp 6278 89
imp 6279 5941
imp 1211 6280
imp 887 6281
imp 5801 6282
all 6283
all 6284
all 6285
imp 6030 6189
imp 6287 89
imp 6288 89
all 6289
imp 6290 89
imp 6291 89
all 6292
imp 6293 89
imp 6294 89
all 6295
imp 6296 89
imp 6297 730
imp 6298 89
imp 6299 89
imp 287 6300
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
imp 3681 6308
all 6309
imp 6310 89
imp 1718 6311
imp 6312 89
imp 6313 89
imp 266 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
+ 0 1196
= 6067 6323
imp 6324 89
all 6325
imp 6326 89
imp 6327 89
all 6328
imp 6329 89
imp 6322 6330
all 6331
imp 5967 6332
all 6333
imp 5963 6334
all 6335
s 4871
* 6337 5
s 6338
= 440 6339
imp 6340 89
all 6341
imp 6342 89
* 1 6339
+ 6344 127
= 17 6345
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
imp 6343 6350
imp 6351 89
= 7 2265
imp 6353 89
all 6354
imp 6355 89
s 2834
+ 6357 1
= 6358 291
imp 6359 89
all 6360
imp 6361 89
imp 6362 296
= 298 2834
imp 6364 89
all 6365
imp 6366 89
= 303 3213
imp 3086 359
all 6369
all 6370
s 599
* 6372 5
s 6373
= 364 6374
imp 6375 89
all 6376
imp 6377 89
* 1 6374
+ 6379 278
= 17 6380
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
imp 6378 6385
imp 6386 89
imp 6387 89
imp 6371 6388
imp 6389 89
imp 6390 89
imp 319 6391
imp 6392 89
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
imp 6399 477
imp 6400 89
imp 6401 89
imp 6368 6402
imp 6403 89
imp 6404 89
all 6405
imp 6406 89
imp 6407 89
all 6408
imp 6409 89
imp 6410 89
all 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
imp 6367 6416
imp 6417 89
imp 6363 6418
imp 6419 89
imp 6420 3845
imp 6421 89
imp 6422 89
all 6423
imp 6424 89
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
all 6429
imp 6430 89
imp 6431 730
imp 6432 89
imp 6433 89
imp 287 6434
imp 6435 89
imp 6436 89
all 6437
imp 6438 89
imp 6439 89
all 6440
imp 6441 89
imp 6356 6442
all 6443
imp 6444 89
imp 6352 6445
imp 6446 89
imp 6447 89
imp 266 6448
imp 6449 89
imp 6450 89
all 6451
imp 6452 89
imp 6453 89
all 6454
imp 6455 89
imp 6456 89
all 6457
s 366
+ 6459 1
= 6460 291
imp 6461 89
all 6462
imp 6463 89
imp 6464 296
= 298 366
imp 6466 89
all 6467
imp 6468 89
= 303 3032
imp 3777 359
all 6471
all 6472
s 3403
* 6474 5
s 6475
= 364 6476
imp 6477 89
all 6478
imp 6479 89
* 1 6476
+ 6481 278
= 17 6482
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
imp 6480 6487
imp 6488 89
imp 6489 89
imp 6473 6490
imp 6491 89
imp 6492 89
imp 319 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 6501 477
imp 6502 89
imp 6503 89
imp 6470 6504
imp 6505 89
imp 6506 89
all 6507
imp 6508 89
imp 6509 89
all 6510
imp 6511 89
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
imp 6469 6518
imp 6519 89
imp 6465 6520
imp 6521 89
= 184 3786
imp 6523 89
all 6524
imp 6525 89
= 7 3786
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
imp 6526 6531
imp 6532 89
v n25
s 6534
* 6535 5
+ 597 6536
* 6535 1
+ 127 6538
= 6537 6539
imp 6540 89
all 6541
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
+ 613 6536
+ 17 6538
= 6547 6548
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
all 6553
imp 6554 89
imp 6555 89
imp 6546 6556
imp 6557 89
imp 6558 89
imp 6533 6559
imp 6560 89
imp 579 6561
imp 564 6562
imp 548 6563
imp 532 6564
imp 517 6565
all 6566
all 6567
all 6568
all 6569
all 6570
imp 6571 675
imp 6572 89
imp 6573 89
imp 266 6574
imp 6575 89
imp 6576 89
imp 513 6577
imp 6578 89
imp 6579 89
all 6580
imp 6581 89
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
imp 6591 697
imp 6592 89
imp 6593 89
imp 6522 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
imp 6605 730
imp 6606 89
imp 6607 89
imp 287 6608
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
imp 6613 89
all 6614
imp 6615 89
imp 2589 6616
all 6617
imp 6618 89
imp 1303 6619
imp 6620 89
imp 6621 89
imp 266 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
= 184 6535
imp 6634 89
all 6635
imp 6636 89
= 7 6535
imp 6638 89
all 6639
imp 6640 89
imp 6641 89
imp 6637 6642
imp 6643 89
v n26
s 6645
* 6646 5
+ 597 6647
* 6646 1
+ 127 6649
= 6648 6650
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
+ 613 6647
+ 17 6649
= 6658 6659
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
all 6664
imp 6665 89
imp 6666 89
imp 6657 6667
imp 6668 89
imp 6669 89
imp 6644 6670
imp 6671 89
imp 579 6672
imp 564 6673
imp 548 6674
imp 532 6675
imp 517 6676
all 6677
all 6678
all 6679
all 6680
all 6681
imp 6682 675
imp 6683 89
imp 6684 89
imp 266 6685
imp 6686 89
imp 6687 89
imp 513 6688
imp 6689 89
imp 6690 89
all 6691
imp 6692 89
imp 6693 89
all 6694
imp 6695 89
imp 6696 89
all 6697
imp 6698 89
imp 6699 89
all 6700
imp 6701 89
imp 6702 697
imp 6703 89
imp 6704 89
imp 3401 6705
imp 6706 89
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
imp 6716 730
imp 6717 89
imp 6718 89
imp 287 6719
imp 6720 89
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
all 6725
imp 6726 89
imp 2589 6727
all 6728
imp 6729 89
imp 1303 6730
imp 6731 89
imp 6732 89
imp 266 6733
imp 6734 89
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
all 6744
hyp
spec 3514 142 6746
spec 6745 402 6747
spec 6633 1405 6748
+ 291 805
+ 51 142
* 804 1
+ 6751 6752
= 6750 6753
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
+ 278 805
+ 1595 6752
= 6761 6762
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
imp 6760 6770
imp 6771 89
s 2265
* 6773 5
s 6774
= 440 6775
imp 6776 89
all 6777
imp 6778 89
* 1 6775
+ 6780 127
= 17 6781
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
imp 6779 6786
imp 6787 89
= 7 1945
imp 6789 89
all 6790
imp 6791 89
imp 6591 3517
imp 6793 89
imp 6794 89
imp 6522 6795
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
all 6804
imp 6805 89
imp 6806 730
imp 6807 89
imp 6808 89
imp 287 6809
imp 6810 89
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
all 6815
imp 6816 89
imp 6792 6817
all 6818
imp 6819 89
imp 6788 6820
imp 6821 89
imp 6822 89
imp 266 6823
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
all 6832
s 4720
+ 6834 1
= 6835 291
imp 6836 89
all 6837
imp 6838 89
imp 6839 296
= 298 4720
imp 6841 89
all 6842
imp 6843 89
= 303 581
imp 6526 359
all 6846
all 6847
s 3082
* 6849 5
s 6850
= 364 6851
imp 6852 89
all 6853
imp 6854 89
* 1 6851
+ 6856 278
= 17 6857
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
imp 6855 6862
imp 6863 89
imp 6864 89
imp 6848 6865
imp 6866 89
imp 6867 89
imp 319 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
imp 6873 89
all 6874
imp 6875 89
imp 6876 477
imp 6877 89
imp 6878 89
imp 6845 6879
imp 6880 89
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
all 6891
imp 6892 89
imp 6844 6893
imp 6894 89
imp 6840 6895
imp 6896 89
imp 6702 3517
imp 6898 89
imp 6899 89
imp 6897 6900
imp 6901 89
imp 6902 89
all 6903
imp 6904 89
imp 6905 89
all 6906
imp 6907 89
imp 6908 89
all 6909
imp 6910 89
imp 6911 730
imp 6912 89
imp 6913 89
imp 287 6914
imp 6915 89
imp 6916 89
all 6917
imp 6918 89
imp 6919 89
all 6920
imp 6921 89
imp 2589 6922
all 6923
imp 6924 89
imp 1303 6925
imp 6926 89
imp 6927 89
imp 266 6928
imp 6929 89
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
all 6937
imp 6938 89
= 184 6646
imp 6940 89
all 6941
imp 6942 89
= 7 6646
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
imp 6943 6948
imp 6949 89
v n27
s 6951
* 6952 5
+ 597 6953
* 6952 1
+ 127 6955
= 6954 6956
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
+ 613 6953
+ 17 6955
= 6964 6965
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
imp 6963 6973
imp 6974 89
imp 6975 89
imp 6950 6976
imp 6977 89
imp 579 6978
imp 564 6979
imp 548 6980
imp 532 6981
imp 517 6982
all 6983
all 6984
all 6985
all 6986
all 6987
imp 6988 675
imp 6989 89
imp 6990 89
imp 266 6991
imp 6992 89
imp 6993 89
imp 513 6994
imp 6995 89
imp 6996 89
all 6997
imp 6998 89
imp 6999 89
all 7000
imp 7001 89
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
all 7006
imp 7007 89
imp 7008 3517
imp 7009 89
imp 7010 89
imp 3401 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
imp 7022 730
imp 7023 89
imp 7024 89
imp 287 7025
imp 7026 89
imp 7027 89
all 7028
imp 7029 89
imp 7030 89
all 7031
imp 7032 89
imp 2589 7033
all 7034
imp 7035 89
imp 1303 7036
imp 7037 89
imp 7038 89
imp 266 7039
imp 7040 89
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
all 7048
imp 7049 89
all 7050
spec 3676 278 6746
spec 7051 363 7052
spec 6939 549 7053
+ 539 770
+ 51 278
* 769 1
+ 7056 7057
= 7055 7058
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
+ 291 770
+ 0 142
+ 7067 7057
= 7066 7068
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
imp 7065 7076
imp 7077 89
= 403 2017
imp 7079 89
all 7080
imp 7081 89
+ 2022 142
= 17 7083
imp 7084 89
all 7085
imp 7086 89
imp 7087 89
imp 7082 7088
imp 7089 89
= 7 404
imp 7091 89
all 7092
imp 7093 89
+ 5982 1
= 7095 291
imp 7096 89
all 7097
imp 7098 89
imp 7099 296
= 298 3213
imp 7101 89
all 7102
imp 7103 89
= 303 599
imp 6637 359
all 7106
all 7107
s 3095
* 7109 5
s 7110
= 364 7111
imp 7112 89
all 7113
imp 7114 89
* 1 7111
+ 7116 278
= 17 7117
imp 7118 89
all 7119
imp 7120 89
imp 7121 89
imp 7115 7122
imp 7123 89
imp 7124 89
imp 7108 7125
imp 7126 89
imp 7127 89
imp 319 7128
imp 7129 89
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
all 7134
imp 7135 89
imp 7136 477
imp 7137 89
imp 7138 89
imp 7105 7139
imp 7140 89
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
imp 7104 7153
imp 7154 89
imp 7100 7155
imp 7156 89
imp 7008 697
imp 7158 89
imp 7159 89
imp 7157 7160
imp 7161 89
imp 7162 89
all 7163
imp 7164 89
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
all 7169
imp 7170 89
imp 7171 730
imp 7172 89
imp 7173 89
imp 287 7174
imp 7175 89
imp 7176 89
all 7177
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
imp 7094 7182
all 7183
imp 7184 89
imp 7090 7185
imp 7186 89
imp 7187 89
imp 266 7188
imp 7189 89
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
+ 5822 1
= 7197 404
imp 7198 89
all 7199
imp 7200 89
imp 7201 296
= 3014 404
imp 7203 89
all 7204
imp 7205 89
+ 366 127
= 7207 366
imp 5051 359
all 7209
all 7210
s 3032
* 7212 5
s 7213
= 364 7214
imp 7215 89
all 7216
imp 7217 89
* 1 7214
+ 7219 278
= 17 7220
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
imp 7218 7225
imp 7226 89
imp 7227 89
imp 7211 7228
imp 7229 89
imp 7230 89
imp 319 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
= 403 7214
imp 7240 89
all 7241
imp 7242 89
+ 7219 142
= 17 7244
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
imp 7243 7249
imp 7250 89
imp 7251 89
imp 7211 7252
imp 7253 89
imp 7254 89
imp 319 7255
imp 7256 89
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
all 7261
imp 7262 89
imp 7263 474
imp 7264 89
imp 7265 89
imp 7239 7266
imp 7267 89
imp 7268 89
imp 7208 7269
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
imp 7206 7283
imp 7284 89
imp 7202 7285
imp 7286 89
= 364 3403
imp 7288 89
all 7289
imp 7290 89
imp 7291 3444
all 7292
all 7293
all 7294
all 7295
all 7296
* 6834 127
s 7298
= 639 7299
imp 7300 89
all 7301
imp 7302 89
* 1 7299
+ 7304 291
= 142 7305
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
imp 7303 7310
imp 7311 89
* 6834 5
s 7313
= 364 7314
imp 7315 89
all 7316
imp 7317 89
* 1 7314
+ 7319 278
= 17 7320
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
imp 7318 7325
imp 7326 89
imp 7327 89
imp 7312 7328
imp 7329 89
imp 7330 89
imp 7297 7331
imp 7332 89
imp 7333 89
imp 266 7334
imp 7335 89
imp 7336 89
imp 513 7337
imp 7338 89
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
all 7346
imp 7347 89
imp 7348 89
all 7349
imp 7350 89
imp 7351 697
imp 7352 89
imp 7353 89
imp 7287 7354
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
= 127 8
imp 7366 89
imp 7365 7367
imp 7368 89
imp 7369 89
imp 7196 7370
imp 7371 89
imp 7372 89
all 7373
imp 7374 89
imp 7375 89
all 7376
= 403 6775
imp 7378 89
all 7379
imp 7380 89
+ 6780 142
= 17 7382
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
imp 7381 7387
imp 7388 89
imp 6792 6616
all 7390
imp 7391 89
imp 7389 7392
imp 7393 89
imp 7394 89
imp 266 7395
imp 7396 89
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
all 7401
imp 7402 89
s 1945
* 7404 5
s 7405
= 440 7406
imp 7407 89
all 7408
imp 7409 89
* 1 7406
+ 7411 127
= 17 7412
imp 7413 89
all 7414
imp 7415 89
imp 7416 89
imp 7410 7417
imp 7418 89
= 7 2015
imp 7420 89
all 7421
imp 7422 89
imp 6897 6705
imp 7424 89
imp 7425 89
all 7426
imp 7427 89
imp 7428 89
all 7429
imp 7430 89
imp 7431 89
all 7432
imp 7433 89
imp 7434 730
imp 7435 89
imp 7436 89
imp 287 7437
imp 7438 89
imp 7439 89
all 7440
imp 7441 89
imp 7442 89
all 7443
imp 7444 89
imp 7423 7445
all 7446
imp 7447 89
imp 7419 7448
imp 7449 89
imp 7450 89
imp 266 7451
imp 7452 89
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
= 403 5824
imp 7460 89
all 7461
imp 7462 89
+ 5829 142
= 17 7464
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
imp 7463 7469
imp 7470 89
+ 7212 1
= 7472 291
imp 7473 89
all 7474
imp 7475 89
imp 7476 296
= 298 3032
imp 7478 89
all 7479
imp 7480 89
= 303 3403
imp 6943 359
all 7483
all 7484
s 3786
* 7486 5
s 7487
= 364 7488
imp 7489 89
all 7490
imp 7491 89
* 1 7488
+ 7493 278
= 17 7494
imp 7495 89
all 7496
imp 7497 89
imp 7498 89
imp 7492 7499
imp 7500 89
imp 7501 89
imp 7485 7502
imp 7503 89
imp 7504 89
imp 319 7505
imp 7506 89
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
all 7511
imp 7512 89
imp 7513 477
imp 7514 89
imp 7515 89
imp 7482 7516
imp 7517 89
imp 7518 89
all 7519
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
imp 7481 7530
imp 7531 89
imp 7477 7532
imp 7533 89
= 184 6952
imp 7535 89
all 7536
imp 7537 89
= 7 6952
imp 7539 89
all 7540
imp 7541 89
imp 7542 89
imp 7538 7543
imp 7544 89
v n28
s 7546
* 7547 5
+ 597 7548
* 7547 1
+ 127 7550
= 7549 7551
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
+ 613 7548
+ 17 7550
= 7559 7560
imp 7561 89
all 7562
imp 7563 89
imp 7564 89
all 7565
imp 7566 89
imp 7567 89
imp 7558 7568
imp 7569 89
imp 7570 89
imp 7545 7571
imp 7572 89
imp 579 7573
imp 564 7574
imp 548 7575
imp 532 7576
imp 517 7577
all 7578
all 7579
all 7580
all 7581
all 7582
imp 7583 675
imp 7584 89
imp 7585 89
imp 266 7586
imp 7587 89
imp 7588 89
imp 513 7589
imp 7590 89
imp 7591 89
all 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
imp 7600 89
all 7601
imp 7602 89
imp 7603 697
imp 7604 89
imp 7605 89
imp 7534 7606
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
imp 7617 730
imp 7618 89
imp 7619 89
imp 287 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
all 7626
imp 7627 89
imp 4832 7628
all 7629
imp 7630 89
imp 7471 7631
imp 7632 89
imp 7633 89
imp 266 7634
imp 7635 89
imp 7636 89
all 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
+ 4644 1
= 7643 1523
imp 7644 89
all 7645
imp 7646 89
imp 7647 296
= 3708 1523
imp 7649 89
all 7650
imp 7651 89
+ 4720 127
= 7653 4720
imp 3407 359
all 7655
all 7656
s 581
* 7658 5
s 7659
= 364 7660
imp 7661 89
all 7662
imp 7663 89
* 1 7660
+ 7665 278
= 17 7666
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
imp 7664 7671
imp 7672 89
imp 7673 89
imp 7657 7674
imp 7675 89
imp 7676 89
imp 319 7677
imp 7678 89
imp 7679 89
all 7680
imp 7681 89
imp 7682 89
all 7683
imp 7684 89
= 403 7660
imp 7686 89
all 7687
imp 7688 89
+ 7665 142
= 17 7690
imp 7691 89
all 7692
imp 7693 89
imp 7694 89
imp 7689 7695
imp 7696 89
imp 7697 89
imp 7657 7698
imp 7699 89
imp 7700 89
imp 319 7701
imp 7702 89
imp 7703 89
all 7704
imp 7705 89
imp 7706 89
all 7707
imp 7708 89
imp 7709 474
imp 7710 89
imp 7711 89
imp 7685 7712
imp 7713 89
imp 7714 89
imp 7654 7715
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
imp 7726 89
all 7727
imp 7728 89
imp 7652 7729
imp 7730 89
imp 7648 7731
imp 7732 89
= 364 3082
imp 7734 89
all 7735
imp 7736 89
imp 7737 3125
all 7738
all 7739
all 7740
all 7741
all 7742
* 5982 127
s 7744
= 639 7745
imp 7746 89
all 7747
imp 7748 89
* 1 7745
+ 7750 291
= 142 7751
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
imp 7749 7756
imp 7757 89
imp 7758 5998
imp 7759 89
imp 7760 89
imp 7743 7761
imp 7762 89
imp 7763 89
imp 266 7764
imp 7765 89
imp 7766 89
imp 513 7767
imp 7768 89
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
all 7773
imp 7774 89
imp 7775 89
all 7776
imp 7777 89
imp 7778 89
all 7779
imp 7780 89
imp 7781 697
imp 7782 89
imp 7783 89
imp 7733 7784
imp 7785 89
imp 7786 89
all 7787
imp 7788 89
imp 7789 89
all 7790
imp 7791 89
imp 7792 89
all 7793
imp 7794 89
imp 7795 4079
imp 7796 89
imp 7797 89
imp 7642 7798
imp 7799 89
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
all 7804
imp 7805 89
imp 7459 7806
imp 3681 7182
all 7808
imp 7809 89
imp 1718 7810
imp 7811 89
imp 7812 89
imp 266 7813
imp 7814 89
imp 7815 89
all 7816
imp 7817 89
imp 7818 89
all 7819
imp 7820 89
+ 7658 1
= 7822 291
imp 7823 89
all 7824
imp 7825 89
imp 7826 296
= 298 581
imp 7828 89
all 7829
imp 7830 89
= 303 3082
imp 7538 359
all 7833
all 7834
s 6535
* 7836 5
s 7837
= 364 7838
imp 7839 89
all 7840
imp 7841 89
* 1 7838
+ 7843 278
= 17 7844
imp 7845 89
all 7846
imp 7847 89
imp 7848 89
imp 7842 7849
imp 7850 89
imp 7851 89
imp 7835 7852
imp 7853 89
imp 7854 89
imp 319 7855
imp 7856 89
imp 7857 89
all 7858
imp 7859 89
imp 7860 89
all 7861
imp 7862 89
imp 7863 477
imp 7864 89
imp 7865 89
imp 7832 7866
imp 7867 89
imp 7868 89
all 7869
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
imp 7831 7880
imp 7881 89
imp 7827 7882
imp 7883 89
= 184 7547
imp 7885 89
all 7886
imp 7887 89
= 7 7547
imp 7889 89
all 7890
imp 7891 89
imp 7892 89
imp 7888 7893
imp 7894 89
v n29
s 7896
* 7897 5
+ 597 7898
* 7897 1
+ 127 7900
= 7899 7901
imp 7902 89
all 7903
imp 7904 89
imp 7905 89
all 7906
imp 7907 89
+ 613 7898
+ 17 7900
= 7909 7910
imp 7911 89
all 7912
imp 7913 89
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
imp 7908 7918
imp 7919 89
imp 7920 89
imp 7895 7921
imp 7922 89
imp 579 7923
imp 564 7924
imp 548 7925
imp 532 7926
imp 517 7927
all 7928
all 7929
all 7930
all 7931
all 7932
imp 7933 675
imp 7934 89
imp 7935 89
imp 266 7936
imp 7937 89
imp 7938 89
imp 513 7939
imp 7940 89
imp 7941 89
all 7942
imp 7943 89
imp 7944 89
all 7945
imp 7946 89
imp 7947 89
all 7948
imp 7949 89
imp 7950 89
all 7951
imp 7952 89
imp 7953 697
imp 7954 89
imp 7955 89
imp 7884 7956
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
imp 7967 730
imp 7968 89
imp 7969 89
imp 287 7970
imp 7971 89
imp 7972 89
all 7973
imp 7974 89
imp 7975 89
all 7976
imp 7977 89
imp 2641 7978
all 7979
imp 7980 89
imp 3707 7981
imp 7982 89
imp 7983 89
imp 266 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
imp 7989 89
all 7990
imp 7991 89
= 6358 539
imp 7993 89
all 7994
imp 7995 89
imp 7996 296
= 3887 2834
imp 7998 89
all 7999
imp 8000 89
= 3892 3213
imp 6399 3954
imp 8003 89
imp 8004 89
imp 8002 8005
imp 8006 89
imp 8007 89
all 8008
imp 8009 89
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
all 8014
imp 8015 89
imp 8016 89
all 8017
imp 8018 89
imp 8001 8019
imp 8020 89
imp 7997 8021
imp 8022 89
imp 3979 3816
all 8024
all 8025
all 8026
all 8027
all 8028
imp 8029 4043
imp 8030 89
imp 8031 89
imp 266 8032
imp 8033 89
imp 8034 89
imp 513 8035
imp 8036 89
imp 8037 89
all 8038
imp 8039 89
imp 8040 89
all 8041
imp 8042 89
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
all 8047
imp 8048 89
imp 8049 697
imp 8050 89
imp 8051 89
imp 8023 8052
imp 8053 89
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
all 8058
imp 8059 89
imp 8060 89
all 8061
imp 8062 89
imp 8063 4079
imp 8064 89
imp 8065 89
imp 7992 8066
imp 8067 89
imp 8068 89
all 8069
imp 8070 89
imp 8071 89
all 8072
imp 8073 89
imp 7821 8074
all 8075
imp 3401 7606
imp 8077 89
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
imp 8084 89
all 8085
imp 8086 89
imp 8087 730
imp 8088 89
imp 8089 89
imp 287 8090
imp 8091 89
imp 8092 89
all 8093
imp 8094 89
imp 8095 89
all 8096
imp 8097 89
imp 3681 8098
all 8099
imp 8100 89
imp 1718 8101
imp 8102 89
imp 8103 89
imp 266 8104
imp 8105 89
imp 8106 89
all 8107
imp 8108 89
imp 8109 89
all 8110
imp 8111 89
= 184 7897
imp 8113 89
all 8114
imp 8115 89
= 7 7897
imp 8117 89
all 8118
imp 8119 89
imp 8120 89
imp 8116 8121
imp 8122 89
v n30
s 8124
* 8125 5
+ 597 8126
* 8125 1
+ 127 8128
= 8127 8129
imp 8130 89
all 8131
imp 8132 89
imp 8133 89
all 8134
imp 8135 89
+ 613 8126
+ 17 8128
= 8137 8138
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
imp 8136 8146
imp 8147 89
imp 8148 89
imp 8123 8149
imp 8150 89
imp 579 8151
imp 564 8152
imp 548 8153
imp 532 8154
imp 517 8155
all 8156
all 8157
all 8158
all 8159
all 8160
imp 8161 675
imp 8162 89
imp 8163 89
imp 266 8164
imp 8165 89
imp 8166 89
imp 513 8167
imp 8168 89
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
all 8173
imp 8174 89
imp 8175 89
all 8176
imp 8177 89
imp 8178 89
all 8179
imp 8180 89
imp 8181 697
imp 8182 89
imp 8183 89
imp 3773 8184
imp 8185 89
imp 8186 89
all 8187
imp 8188 89
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
all 8193
imp 8194 89
imp 8195 730
imp 8196 89
imp 8197 89
imp 287 8198
imp 8199 89
imp 8200 89
all 8201
imp 8202 89
imp 8203 89
all 8204
imp 8205 89
imp 2641 8206
all 8207
imp 8208 89
imp 3707 8209
imp 8210 89
imp 8211 89
imp 266 8212
imp 8213 89
imp 8214 89
all 8215
imp 8216 89
imp 8217 89
all 8218
imp 8219 89
imp 3979 6565
all 8221
all 8222
all 8223
all 8224
all 8225
imp 8226 4043
imp 8227 89
imp 8228 89
imp 266 8229
imp 8230 89
imp 8231 89
imp 513 8232
imp 8233 89
imp 8234 89
all 8235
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
imp 8246 697
imp 8247 89
imp 8248 89
imp 3975 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
imp 8254 89
all 8255
imp 8256 89
imp 8257 89
all 8258
imp 8259 89
imp 8260 4079
imp 8261 89
imp 8262 89
imp 8220 8263
imp 8264 89
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
all 8269
imp 8270 89
imp 8112 8271
all 8272
all 8273
spec 4094 291 6746
spec 8274 441 8275
spec 8076 441 8276
spec 7807 5 8277
mp 7403 8278 6746
+ 432 1450
+ 51 291
* 289 1
+ 8281 8282
= 8280 8283
imp 8284 89
all 8285
imp 8286 89
imp 8287 89
all 8288
imp 8289 89
+ 288 657
+ 51 539
* 641 1
+ 8292 8293
= 8291 8294
imp 8295 89
all 8296
imp 8297 89
imp 8298 89
all 8299
imp 8300 89
+ 278 657
= 8302 8294
imp 8303 89
all 8304
imp 8305 89
imp 8306 89
all 8307
imp 8308 89
+ 278 8293
= 8291 8310
imp 8311 89
all 8312
imp 8313 89
imp 8314 89
all 8315
imp 8316 89
+ 640 1839
* 1838 1
+ 291 8319
= 8318 8320
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
all 8325
imp 8326 89
+ 291 1839
+ 17 8319
= 8328 8329
imp 8330 89
all 8331
imp 8332 89
imp 8333 89
all 8334
imp 8335 89
= 8318 8329
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
all 8341
imp 8342 89
imp 8336 8343
imp 8327 8344
+ 1442 405
* 404 1
+ 127 8347
= 8346 8348
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
all 8353
imp 8354 89
+ 127 405
+ 17 8347
= 8356 8357
imp 8358 89
all 8359
imp 8360 89
imp 8361 89
all 8362
imp 8363 89
= 8346 8357
imp 8365 89
all 8366
imp 8367 89
imp 8368 89
all 8369
imp 8370 89
imp 8364 8371
imp 8355 8372
all 8373
+ 142 1524
* 1523 1
+ 127 8376
= 8375 8377
imp 8378 89
all 8379
imp 8380 89
imp 8381 89
all 8382
imp 8383 89
+ 127 1524
+ 17 8376
= 8385 8386
imp 8387 89
all 8388
imp 8389 89
imp 8390 89
all 8391
imp 8392 89
= 8375 8386
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
all 8398
imp 8399 89
imp 8393 8400
imp 8384 8401
all 8402
all 8403
spec 4127 769 6746
spec 8404 539 8405
spec 8374 127 8406
spec 8345 7056 8407
+ 288 8293
= 8302 8409
imp 8410 89
all 8411
imp 8412 89
imp 8413 89
all 8414
imp 8415 89
+ 17 1839
= 8417 8320
imp 8418 89
all 8419
imp 8420 89
imp 8421 89
all 8422
imp 8423 89
imp 8336 8424
+ 17 405
= 8426 8348
imp 8427 89
all 8428
imp 8429 89
imp 8430 89
all 8431
imp 8432 89
imp 8364 8433
all 8434
spec 2542 769 6746
spec 8435 127 8436
spec 8425 539 8437
+ 142 657
+ 432 8293
= 8439 8440
imp 8441 89
all 8442
imp 8443 89
imp 8444 89
all 8445
imp 8446 89
imp 8447 89
imp 8416 8448
= 364 3032
imp 8450 89
all 8451
imp 8452 89
+ 611 596
+ 8454 3726
= 8455 3993
imp 8456 89
all 8457
imp 8458 89
imp 8459 89
all 8460
imp 8461 89
* 51 142
+ 611 8463
+ 8464 3726
= 8465 4002
imp 8466 89
all 8467
imp 8468 89
imp 8469 89
all 8470
imp 8471 89
imp 8472 89
imp 8462 8473
imp 8474 89
imp 8475 89
imp 3990 8476
imp 8477 89
imp 579 8478
imp 564 8479
imp 548 8480
imp 532 8481
imp 8453 8482
all 8483
all 8484
all 8485
all 8486
all 8487
* 4644 127
s 8489
= 3014 8490
imp 8491 89
all 8492
imp 8493 89
* 1 8490
+ 8495 304
= 142 8496
imp 8497 89
all 8498
imp 8499 89
imp 8500 89
imp 8494 8501
imp 8502 89
= 3336 4646
imp 8504 89
all 8505
imp 8506 89
+ 4651 1442
= 17 8508
imp 8509 89
all 8510
imp 8511 89
imp 8512 89
imp 8507 8513
imp 8514 89
imp 8515 89
imp 8503 8516
imp 8517 89
imp 8518 89
imp 8488 8519
imp 8520 89
imp 8521 89
imp 266 8522
imp 8523 89
imp 8524 89
imp 513 8525
imp 8526 89
imp 8527 89
all 8528
imp 8529 89
imp 8530 89
all 8531
imp 8532 89
imp 8533 89
all 8534
imp 8535 89
imp 8536 89
all 8537
imp 8538 89
s 2015
* 8540 5
s 8541
= 364 8542
imp 8543 89
all 8544
imp 8545 89
* 1 8542
+ 8547 278
= 17 8548
imp 8549 89
all 8550
imp 8551 89
imp 8552 89
imp 8546 8553
imp 8554 89
= 7 5822
imp 8556 89
all 8557
imp 8558 89
imp 7157 7011
imp 8560 89
imp 8561 89
all 8562
imp 8563 89
imp 8564 89
all 8565
imp 8566 89
imp 8567 89
all 8568
imp 8569 89
imp 8570 730
imp 8571 89
imp 8572 89
imp 287 8573
imp 8574 89
imp 8575 89
all 8576
imp 8577 89
imp 8578 89
all 8579
imp 8580 89
imp 8559 8581
all 8582
imp 8583 89
imp 8555 8584
imp 8585 89
imp 8586 89
imp 266 8587
imp 8588 89
imp 8589 89
all 8590
imp 8591 89
imp 8592 89
all 8593
imp 8594 89
= 639 8542
imp 8596 89
all 8597
imp 8598 89
+ 8547 291
= 17 8600
imp 8601 89
all 8602
imp 8603 89
imp 8604 89
imp 8599 8605
imp 8606 89
imp 8559 7182
all 8608
imp 8609 89
imp 8607 8610
imp 8611 89
imp 8612 89
imp 266 8613
imp 8614 89
imp 8615 89
all 8616
imp 8617 89
imp 8618 89
all 8619
imp 8620 89
s 5822
* 8622 5
s 8623
= 1503 8624
imp 8625 89
all 8626
imp 8627 89
* 1 8624
+ 8629 539
= 17 8630
imp 8631 89
all 8632
imp 8633 89
imp 8634 89
imp 8628 8635
imp 8636 89
= 7 4644
imp 8638 89
all 8639
imp 8640 89
imp 8641 7628
all 8642
imp 8643 89
imp 8637 8644
imp 8645 89
imp 8646 89
imp 266 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
imp 8652 89
all 8653
imp 8654 89
= 639 8624
imp 8656 89
all 8657
imp 8658 89
+ 8629 291
= 17 8660
imp 8661 89
all 8662
imp 8663 89
imp 8664 89
imp 8659 8665
imp 8666 89
imp 7603 3517
imp 8668 89
imp 8669 89
imp 7534 8670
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
imp 8681 730
imp 8682 89
imp 8683 89
imp 287 8684
imp 8685 89
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
all 8690
imp 8691 89
imp 8641 8692
all 8693
imp 8694 89
imp 8667 8695
imp 8696 89
imp 8697 89
imp 266 8698
imp 8699 89
imp 8700 89
all 8701
imp 8702 89
imp 8703 89
all 8704
imp 8705 89
= 364 581
imp 8707 89
all 8708
imp 8709 89
+ 8454 600
= 8711 603
imp 8712 89
all 8713
imp 8714 89
imp 8715 89
all 8716
imp 8717 89
+ 8464 600
= 8719 615
imp 8720 89
all 8721
imp 8722 89
imp 8723 89
all 8724
imp 8725 89
imp 8726 89
imp 8718 8727
imp 8728 89
imp 8729 89
imp 592 8730
imp 8731 89
imp 579 8732
imp 564 8733
imp 548 8734
imp 532 8735
imp 8710 8736
all 8737
all 8738
all 8739
all 8740
all 8741
* 6357 127
s 8743
= 3708 8744
imp 8745 89
all 8746
imp 8747 89
* 1 8744
+ 8749 1522
= 142 8750
imp 8751 89
all 8752
imp 8753 89
imp 8754 89
imp 8748 8755
imp 8756 89
* 6357 5
s 8758
= 364 8759
imp 8760 89
all 8761
imp 8762 89
* 1 8759
+ 8764 278
= 17 8765
imp 8766 89
all 8767
imp 8768 89
imp 8769 89
imp 8763 8770
imp 8771 89
imp 8772 89
imp 8757 8773
imp 8774 89
imp 8775 89
imp 8742 8776
imp 8777 89
imp 8778 89
imp 266 8779
imp 8780 89
imp 8781 89
imp 513 8782
imp 8783 89
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
all 8788
imp 8789 89
imp 8790 89
all 8791
imp 8792 89
imp 8793 89
all 8794
imp 8795 89
+ 640 8319
= 8328 8797
imp 8798 89
all 8799
imp 8800 89
imp 8801 89
all 8802
imp 8803 89
+ 278 1839
= 8805 8329
imp 8806 89
all 8807
imp 8808 89
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
imp 8804 8813
imp 8814 89
imp 8796 8815
imp 8706 8816
imp 8655 8817
s 4644
* 8819 5
s 8820
= 2746 8821
imp 8822 89
all 8823
imp 8824 89
* 1 8821
+ 8826 432
= 17 8827
imp 8828 89
all 8829
imp 8830 89
imp 8831 89
imp 8825 8832
imp 8833 89
= 7 6357
imp 8835 89
all 8836
imp 8837 89
imp 8838 7978
all 8839
imp 8840 89
imp 8834 8841
imp 8842 89
imp 8843 89
imp 266 8844
imp 8845 89
imp 8846 89
all 8847
imp 8848 89
imp 8849 89
all 8850
imp 8851 89
= 1503 8821
imp 8853 89
all 8854
imp 8855 89
+ 8826 539
= 17 8857
imp 8858 89
all 8859
imp 8860 89
imp 8861 89
imp 8856 8862
imp 8863 89
imp 7953 3517
imp 8865 89
imp 8866 89
imp 7884 8867
imp 8868 89
imp 8869 89
all 8870
imp 8871 89
imp 8872 89
all 8873
imp 8874 89
imp 8875 89
all 8876
imp 8877 89
imp 8878 730
imp 8879 89
imp 8880 89
imp 287 8881
imp 8882 89
imp 8883 89
all 8884
imp 8885 89
imp 8886 89
all 8887
imp 8888 89
imp 8838 8889
all 8890
imp 8891 89
imp 8864 8892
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
= 364 599
imp 8904 89
all 8905
imp 8906 89
+ 8454 5059
= 8908 5062
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
+ 8464 5059
= 8916 5071
imp 8917 89
all 8918
imp 8919 89
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
imp 8915 8924
imp 8925 89
imp 8926 89
imp 5058 8927
imp 8928 89
imp 579 8929
imp 564 8930
imp 548 8931
imp 532 8932
imp 8907 8933
all 8934
all 8935
all 8936
all 8937
all 8938
* 6459 127
s 8940
= 639 8941
imp 8942 89
all 8943
imp 8944 89
* 1 8941
+ 8946 291
= 142 8947
imp 8948 89
all 8949
imp 8950 89
imp 8951 89
imp 8945 8952
imp 8953 89
* 6459 5
s 8955
= 364 8956
imp 8957 89
all 8958
imp 8959 89
* 1 8956
+ 8961 278
= 17 8962
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
imp 8960 8967
imp 8968 89
imp 8969 89
imp 8954 8970
imp 8971 89
imp 8972 89
imp 8939 8973
imp 8974 89
imp 8975 89
imp 266 8976
imp 8977 89
imp 8978 89
imp 513 8979
imp 8980 89
imp 8981 89
all 8982
imp 8983 89
imp 8984 89
all 8985
imp 8986 89
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
all 8991
imp 8992 89
+ 539 405
= 8994 8348
imp 8995 89
all 8996
imp 8997 89
imp 8998 89
all 8999
imp 9000 89
+ 291 405
= 9002 8357
imp 9003 89
all 9004
imp 9005 89
imp 9006 89
all 9007
imp 9008 89
imp 9009 89
imp 9001 9010
imp 9011 89
imp 8993 9012
imp 8903 9013
imp 8852 9014
all 9015
s 6357
* 9017 5
s 9018
= 290 9019
imp 9020 89
all 9021
imp 9022 89
* 1 9019
+ 9024 288
= 17 9025
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
imp 9023 9030
imp 9031 89
= 7 6459
imp 9033 89
all 9034
imp 9035 89
+ 6372 1
= 9037 291
imp 9038 89
all 9039
imp 9040 89
imp 9041 296
= 298 599
imp 9043 89
all 9044
imp 9045 89
= 303 3095
imp 7888 359
all 9048
all 9049
s 6646
* 9051 5
s 9052
= 364 9053
imp 9054 89
all 9055
imp 9056 89
* 1 9053
+ 9058 278
= 17 9059
imp 9060 89
all 9061
imp 9062 89
imp 9063 89
imp 9057 9064
imp 9065 89
imp 9066 89
imp 9050 9067
imp 9068 89
imp 9069 89
imp 319 9070
imp 9071 89
imp 9072 89
all 9073
imp 9074 89
imp 9075 89
all 9076
imp 9077 89
imp 9078 477
imp 9079 89
imp 9080 89
imp 9047 9081
imp 9082 89
imp 9083 89
all 9084
imp 9085 89
imp 9086 89
all 9087
imp 9088 89
imp 9089 89
all 9090
imp 9091 89
imp 9092 89
all 9093
imp 9094 89
imp 9046 9095
imp 9096 89
imp 9042 9097
imp 9098 89
imp 9099 8184
imp 9100 89
imp 9101 89
all 9102
imp 9103 89
imp 9104 89
all 9105
imp 9106 89
imp 9107 89
all 9108
imp 9109 89
imp 9110 730
imp 9111 89
imp 9112 89
imp 287 9113
imp 9114 89
imp 9115 89
all 9116
imp 9117 89
imp 9118 89
all 9119
imp 9120 89
imp 9036 9121
all 9122
imp 9123 89
imp 9032 9124
imp 9125 89
imp 9126 89
imp 266 9127
imp 9128 89
imp 9129 89
all 9130
imp 9131 89
imp 9132 89
all 9133
imp 9134 89
= 364 9019
imp 9136 89
all 9137
imp 9138 89
+ 9024 278
= 17 9140
imp 9141 89
all 9142
imp 9143 89
imp 9144 89
imp 9139 9145
imp 9146 89
imp 8181 3517
imp 9148 89
imp 9149 89
imp 9099 9150
imp 9151 89
imp 9152 89
all 9153
imp 9154 89
imp 9155 89
all 9156
imp 9157 89
imp 9158 89
all 9159
imp 9160 89
imp 9161 730
imp 9162 89
imp 9163 89
imp 287 9164
imp 9165 89
imp 9166 89
all 9167
imp 9168 89
imp 9169 89
all 9170
imp 9171 89
imp 9036 9172
all 9173
imp 9174 89
imp 9147 9175
imp 9176 89
imp 9177 89
imp 266 9178
imp 9179 89
imp 9180 89
all 9181
imp 9182 89
imp 9183 89
all 9184
imp 9185 89
+ 8454 3415
= 9187 3418
imp 9188 89
all 9189
imp 9190 89
imp 9191 89
all 9192
imp 9193 89
+ 8464 3415
= 9195 3427
imp 9196 89
all 9197
imp 9198 89
imp 9199 89
all 9200
imp 9201 89
imp 9202 89
imp 9194 9203
imp 9204 89
imp 9205 89
imp 3414 9206
imp 9207 89
imp 579 9208
imp 564 9209
imp 548 9210
imp 532 9211
imp 7291 9212
all 9213
all 9214
all 9215
all 9216
all 9217
imp 9218 7331
imp 9219 89
imp 9220 89
imp 266 9221
imp 9222 89
imp 9223 89
imp 513 9224
imp 9225 89
imp 9226 89
all 9227
imp 9228 89
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
all 9233
imp 9234 89
imp 9235 89
all 9236
imp 9237 89
+ 432 1524
= 9239 8377
imp 9240 89
all 9241
imp 9242 89
imp 9243 89
all 9244
imp 9245 89
imp 8400 89
imp 9246 9247
imp 9248 89
imp 9238 9249
imp 9186 9250
imp 9135 9251
all 9252
all 9253
s 6459
* 9255 5
s 9256
= 639 9257
imp 9258 89
all 9259
imp 9260 89
* 1 9257
+ 9262 291
= 17 9263
imp 9264 89
all 9265
imp 9266 89
imp 9267 89
imp 9261 9268
imp 9269 89
= 7 6834
imp 9271 89
all 9272
imp 9273 89
+ 6474 1
= 9275 291
imp 9276 89
all 9277
imp 9278 89
imp 9279 296
= 298 3403
imp 9281 89
all 9282
imp 9283 89
= 303 3786
imp 8116 359
all 9286
all 9287
s 6952
* 9289 5
s 9290
= 364 9291
imp 9292 89
all 9293
imp 9294 89
* 1 9291
+ 9296 278
= 17 9297
imp 9298 89
all 9299
imp 9300 89
imp 9301 89
imp 9295 9302
imp 9303 89
imp 9304 89
imp 9288 9305
imp 9306 89
imp 9307 89
imp 319 9308
imp 9309 89
imp 9310 89
all 9311
imp 9312 89
imp 9313 89
all 9314
imp 9315 89
imp 9316 477
imp 9317 89
imp 9318 89
imp 9285 9319
imp 9320 89
imp 9321 89
all 9322
imp 9323 89
imp 9324 89
all 9325
imp 9326 89
imp 9327 89
all 9328
imp 9329 89
imp 9330 89
all 9331
imp 9332 89
imp 9284 9333
imp 9334 89
imp 9280 9335
imp 9336 89
= 184 8125
imp 9338 89
all 9339
imp 9340 89
= 7 8125
imp 9342 89
all 9343
imp 9344 89
imp 9345 89
imp 9341 9346
imp 9347 89
v n31
s 9349
* 9350 5
+ 597 9351
* 9350 1
+ 127 9353
= 9352 9354
imp 9355 89
all 9356
imp 9357 89
imp 9358 89
all 9359
imp 9360 89
+ 613 9351
+ 17 9353
= 9362 9363
imp 9364 89
all 9365
imp 9366 89
imp 9367 89
all 9368
imp 9369 89
imp 9370 89
imp 9361 9371
imp 9372 89
imp 9373 89
imp 9348 9374
imp 9375 89
imp 579 9376
imp 564 9377
imp 548 9378
imp 532 9379
imp 517 9380
all 9381
all 9382
all 9383
all 9384
all 9385
imp 9386 675
imp 9387 89
imp 9388 89
imp 266 9389
imp 9390 89
imp 9391 89
imp 513 9392
imp 9393 89
imp 9394 89
all 9395
imp 9396 89
imp 9397 89
all 9398
imp 9399 89
imp 9400 89
all 9401
imp 9402 89
imp 9403 89
all 9404
imp 9405 89
imp 9406 697
imp 9407 89
imp 9408 89
imp 9337 9409
imp 9410 89
imp 9411 89
all 9412
imp 9413 89
imp 9414 89
all 9415
imp 9416 89
imp 9417 89
all 9418
imp 9419 89
imp 9420 730
imp 9421 89
imp 9422 89
imp 287 9423
imp 9424 89
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
all 9429
imp 9430 89
imp 9274 9431
all 9432
imp 9433 89
imp 9270 9434
imp 9435 89
imp 9436 89
imp 266 9437
imp 9438 89
imp 9439 89
all 9440
imp 9441 89
imp 9442 89
all 9443
imp 9444 89
= 364 9257
imp 9446 89
all 9447
imp 9448 89
+ 9262 278
= 17 9450
imp 9451 89
all 9452
imp 9453 89
imp 9454 89
imp 9449 9455
imp 9456 89
imp 9406 3517
imp 9458 89
imp 9459 89
imp 9337 9460
imp 9461 89
imp 9462 89
all 9463
imp 9464 89
imp 9465 89
all 9466
imp 9467 89
imp 9468 89
all 9469
imp 9470 89
imp 9471 730
imp 9472 89
imp 9473 89
imp 287 9474
imp 9475 89
imp 9476 89
all 9477
imp 9478 89
imp 9479 89
all 9480
imp 9481 89
imp 9274 9482
all 9483
imp 9484 89
imp 9457 9485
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
+ 8454 3096
= 9497 3099
imp 9498 89
all 9499
imp 9500 89
imp 9501 89
all 9502
imp 9503 89
+ 8464 3096
= 9505 3108
imp 9506 89
all 9507
imp 9508 89
imp 9509 89
all 9510
imp 9511 89
imp 9512 89
imp 9504 9513
imp 9514 89
imp 9515 89
imp 3093 9516
imp 9517 89
imp 579 9518
imp 564 9519
imp 548 9520
imp 532 9521
imp 7737 9522
all 9523
all 9524
all 9525
all 9526
all 9527
imp 9528 7761
imp 9529 89
imp 9530 89
imp 266 9531
imp 9532 89
imp 9533 89
imp 513 9534
imp 9535 89
imp 9536 89
all 9537
imp 9538 89
imp 9539 89
all 9540
imp 9541 89
imp 9542 89
all 9543
imp 9544 89
imp 9545 89
all 9546
imp 9547 89
+ 278 3901
= 9549 4838
imp 9550 89
all 9551
imp 9552 89
imp 9553 89
all 9554
imp 9555 89
+ 142 3901
= 9557 4847
imp 9558 89
all 9559
imp 9560 89
imp 9561 89
all 9562
imp 9563 89
imp 9564 89
imp 9556 9565
imp 9566 89
imp 9548 9567
imp 9496 9568
imp 9445 9569
all 9570
all 9571
all 9572
= 639 4296
imp 9574 89
all 9575
imp 9576 89
+ 4301 291
= 17 9578
imp 9579 89
all 9580
imp 9581 89
imp 9582 89
imp 9577 9583
imp 9584 89
= 7 769
imp 9586 89
all 9587
imp 9588 89
= 184 9350
imp 9590 89
all 9591
imp 9592 89
= 7 9350
imp 9594 89
all 9595
imp 9596 89
imp 9597 89
imp 9593 9598
imp 9599 89
v n32
s 9601
* 9602 5
+ 597 9603
* 9602 1
+ 127 9605
= 9604 9606
imp 9607 89
all 9608
imp 9609 89
imp 9610 89
all 9611
imp 9612 89
+ 613 9603
+ 17 9605
= 9614 9615
imp 9616 89
all 9617
imp 9618 89
imp 9619 89
all 9620
imp 9621 89
imp 9622 89
imp 9613 9623
imp 9624 89
imp 9625 89
imp 9600 9626
imp 9627 89
imp 579 9628
imp 564 9629
imp 548 9630
imp 532 9631
imp 517 9632
all 9633
all 9634
all 9635
all 9636
all 9637
imp 9638 675
imp 9639 89
imp 9640 89
imp 266 9641
imp 9642 89
imp 9643 89
imp 513 9644
imp 9645 89
imp 9646 89
all 9647
imp 9648 89
imp 9649 89
all 9650
imp 9651 89
imp 9652 89
all 9653
imp 9654 89
imp 9655 89
all 9656
imp 9657 89
imp 9658 697
imp 9659 89
imp 9660 89
imp 3773 9661
imp 9662 89
imp 9663 89
all 9664
imp 9665 89
imp 9666 89
all 9667
imp 9668 89
imp 9669 89
all 9670
imp 9671 89
imp 9672 730
imp 9673 89
imp 9674 89
imp 287 9675
imp 9676 89
imp 9677 89
all 9678
imp 9679 89
imp 9680 89
all 9681
imp 9682 89
imp 9589 9683
all 9684
imp 9685 89
imp 9585 9686
imp 9687 89
imp 9688 89
imp 266 9689
imp 9690 89
imp 9691 89
all 9692
imp 9693 89
imp 9694 89
all 9695
imp 9696 89
imp 9658 3517
imp 9698 89
imp 9699 89
imp 3773 9700
imp 9701 89
imp 9702 89
all 9703
imp 9704 89
imp 9705 89
all 9706
imp 9707 89
imp 9708 89
all 9709
imp 9710 89
imp 9711 730
imp 9712 89
imp 9713 89
imp 287 9714
imp 9715 89
imp 9716 89
all 9717
imp 9718 89
imp 9719 89
all 9720
imp 9721 89
imp 9589 9722
all 9723
imp 9724 89
imp 4309 9725
imp 9726 89
imp 9727 89
imp 266 9728
imp 9729 89
imp 9730 89
all 9731
imp 9732 89
imp 9733 89
all 9734
imp 9735 89
+ 8454 3787
= 9737 3790
imp 9738 89
all 9739
imp 9740 89
imp 9741 89
all 9742
imp 9743 89
+ 8464 3787
= 9745 3799
imp 9746 89
all 9747
imp 9748 89
imp 9749 89
all 9750
imp 9751 89
imp 9752 89
imp 9744 9753
imp 9754 89
imp 9755 89
imp 3784 9756
imp 9757 89
imp 579 9758
imp 564 9759
imp 548 9760
imp 532 9761
imp 2693 9762
all 9763
all 9764
all 9765
all 9766
all 9767
imp 9768 4348
imp 9769 89
imp 9770 89
imp 266 9771
imp 9772 89
imp 9773 89
imp 513 9774
imp 9775 89
imp 9776 89
all 9777
imp 9778 89
imp 9779 89
all 9780
imp 9781 89
imp 9782 89
all 9783
imp 9784 89
imp 9785 89
all 9786
imp 9787 89
+ 278 367
* 366 1
+ 127 9790
= 9789 9791
imp 9792 89
all 9793
imp 9794 89
imp 9795 89
all 9796
imp 9797 89
+ 142 367
+ 17 9790
= 9799 9800
imp 9801 89
all 9802
imp 9803 89
imp 9804 89
all 9805
imp 9806 89
imp 9807 89
imp 9798 9808
imp 9809 89
imp 9788 9810
imp 9736 9811
imp 9697 9812
all 9813
all 9814
all 9815
all 9816
imp 9589 3867
all 9818
imp 9819 89
imp 9585 9820
imp 9821 89
imp 9822 89
imp 266 9823
imp 9824 89
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
all 9829
imp 9830 89
imp 9589 6120
all 9832
imp 9833 89
imp 4309 9834
imp 9835 89
imp 9836 89
imp 266 9837
imp 9838 89
imp 9839 89
all 9840
imp 9841 89
imp 9842 89
all 9843
imp 9844 89
+ 8454 5000
= 9846 5197
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
all 9851
imp 9852 89
+ 8464 5000
= 9854 5206
imp 9855 89
all 9856
imp 9857 89
imp 9858 89
all 9859
imp 9860 89
imp 9861 89
imp 9853 9862
imp 9863 89
imp 9864 89
imp 5194 9865
imp 9866 89
imp 579 9867
imp 564 9868
imp 548 9869
imp 532 9870
imp 2693 9871
all 9872
all 9873
all 9874
all 9875
all 9876
imp 9877 4348
imp 9878 89
imp 9879 89
imp 266 9880
imp 9881 89
imp 9882 89
imp 513 9883
imp 9884 89
imp 9885 89
all 9886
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
+ 127 6752
= 6761 9898
imp 9899 89
all 9900
imp 9901 89
imp 9902 89
all 9903
imp 9904 89
+ 142 805
+ 17 6752
= 9906 9907
imp 9908 89
all 9909
imp 9910 89
imp 9911 89
all 9912
imp 9913 89
imp 9914 89
imp 9905 9915
imp 9916 89
imp 9897 9917
imp 9845 9918
imp 9831 9919
all 9920
all 9921
all 9922
all 9923
all 9924
spec 9925 432 6746
spec 9817 769 9926
spec 9573 127 9927
spec 9254 17 9928
spec 9016 539 9929
spec 8818 291 9930
mp 8621 9931 6746
mp 8595 9932 6746
mp 8539 9933 6746
mp 8416 6746 6746
intro 9935
intro 9936
mp 8449 9934 9937
intro 9938
dne 9939
mp 8416 8438 9940
mp 8317 8408 9941
+ 51 5
= 9943 246
imp 8453 4019
all 9945
all 9946
all 9947
all 9948
all 9949
= 4982 8490
imp 9951 89
all 9952
imp 9953 89
+ 8495 640
= 142 9955
imp 9956 89
all 9957
imp 9958 89
imp 9959 89
imp 9954 9960
imp 9961 89
= 290 4646
imp 9963 89
all 9964
imp 9965 89
+ 4651 288
= 17 9967
imp 9968 89
all 9969
imp 9970 89
imp 9971 89
imp 9966 9972
imp 9973 89
imp 9974 89
imp 9962 9975
imp 9976 89
imp 9977 89
imp 9950 9978
imp 9979 89
imp 9980 89
imp 266 9981
imp 9982 89
imp 9983 89
imp 513 9984
imp 9985 89
imp 9986 89
all 9987
imp 9988 89
imp 9989 89
all 9990
imp 9991 89
imp 9992 89
all 9993
imp 9994 89
imp 9995 89
all 9996
imp 9997 89
= 142 69
imp 9999 89
imp 7781 10000
imp 10001 89
imp 10002 89
imp 7733 10003
imp 10004 89
imp 10005 89
all 10006
imp 10007 89
imp 10008 89
all 10009
imp 10010 89
imp 10011 89
all 10012
imp 10013 89
imp 8710 632
all 10015
all 10016
all 10017
all 10018
all 10019
= 3336 8744
imp 10021 89
all 10022
imp 10023 89
+ 8749 1442
= 142 10025
imp 10026 89
all 10027
imp 10028 89
imp 10029 89
imp 10024 10030
imp 10031 89
imp 10032 8773
imp 10033 89
imp 10034 89
imp 10020 10035
imp 10036 89
imp 10037 89
imp 266 10038
imp 10039 89
imp 10040 89
imp 513 10041
imp 10042 89
imp 10043 89
all 10044
imp 10045 89
imp 10046 89
all 10047
imp 10048 89
imp 10049 89
all 10050
imp 10051 89
imp 10052 89
all 10053
imp 10054 89
= 5 291
imp 10055 10056
imp 10014 10057
= 6358 2834
imp 10059 89
all 10060
imp 10061 89
imp 10062 296
+ 2834 1
= 10064 2834
imp 10065 89
all 10066
imp 10067 89
+ 3213 127
= 10069 3213
= 403 6374
imp 10071 89
all 10072
imp 10073 89
+ 6379 142
= 17 10075
imp 10076 89
all 10077
imp 10078 89
imp 10079 89
imp 10074 10080
imp 10081 89
imp 10082 89
imp 6371 10083
imp 10084 89
imp 10085 89
imp 319 10086
imp 10087 89
imp 10088 89
all 10089
imp 10090 89
imp 10091 89
all 10092
imp 10093 89
imp 10094 474
imp 10095 89
imp 10096 89
imp 6399 10097
imp 10098 89
imp 10099 89
imp 10070 10100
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
imp 10068 10114
imp 10115 89
imp 10063 10116
imp 10117 89
= 364 3095
imp 10119 89
all 10120
imp 10121 89
imp 10122 3816
all 10123
all 10124
all 10125
all 10126
all 10127
* 7212 127
s 10129
= 639 10130
imp 10131 89
all 10132
imp 10133 89
* 1 10130
+ 10135 291
= 142 10136
imp 10137 89
all 10138
imp 10139 89
imp 10140 89
imp 10134 10141
imp 10142 89
imp 10143 7228
imp 10144 89
imp 10145 89
imp 10128 10146
imp 10147 89
imp 10148 89
imp 266 10149
imp 10150 89
imp 10151 89
imp 513 10152
imp 10153 89
imp 10154 89
all 10155
imp 10156 89
imp 10157 89
all 10158
imp 10159 89
imp 10160 89
all 10161
imp 10162 89
imp 10163 89
all 10164
imp 10165 89
imp 10166 4810
imp 10167 89
imp 10168 89
imp 10118 10169
imp 10170 89
imp 10171 89
all 10172
imp 10173 89
imp 10174 89
all 10175
imp 10176 89
imp 10177 89
all 10178
imp 10179 89
imp 8907 5088
all 10181
all 10182
all 10183
all 10184
all 10185
imp 10186 8973
imp 10187 89
imp 10188 89
imp 266 10189
imp 10190 89
imp 10191 89
imp 513 10192
imp 10193 89
imp 10194 89
all 10195
imp 10196 89
imp 10197 89
all 10198
imp 10199 89
imp 10200 89
all 10201
imp 10202 89
imp 10203 89
all 10204
imp 10205 89
imp 10206 37
imp 10180 10207
all 10208
= 6460 366
imp 10210 89
all 10211
imp 10212 89
imp 10213 296
+ 366 1
= 10215 366
imp 10216 89
all 10217
imp 10218 89
+ 3032 127
= 10220 3032
= 403 6476
imp 10222 89
all 10223
imp 10224 89
+ 6481 142
= 17 10226
imp 10227 89
all 10228
imp 10229 89
imp 10230 89
imp 10225 10231
imp 10232 89
imp 10233 89
imp 6473 10234
imp 10235 89
imp 10236 89
imp 319 10237
imp 10238 89
imp 10239 89
all 10240
imp 10241 89
imp 10242 89
all 10243
imp 10244 89
imp 10245 474
imp 10246 89
imp 10247 89
imp 6501 10248
imp 10249 89
imp 10250 89
imp 10221 10251
imp 10252 89
imp 10253 89
all 10254
imp 10255 89
imp 10256 89
all 10257
imp 10258 89
imp 10259 89
all 10260
imp 10261 89
imp 10262 89
all 10263
imp 10264 89
imp 10219 10265
imp 10266 89
imp 10214 10267
imp 10268 89
= 364 3786
imp 10270 89
all 10271
imp 10272 89
imp 10273 6565
all 10274
all 10275
all 10276
all 10277
all 10278
* 7658 127
s 10280
= 639 10281
imp 10282 89
all 10283
imp 10284 89
* 1 10281
+ 10286 291
= 142 10287
imp 10288 89
all 10289
imp 10290 89
imp 10291 89
imp 10285 10292
imp 10293 89
imp 10294 7674
imp 10295 89
imp 10296 89
imp 10279 10297
imp 10298 89
imp 10299 89
imp 266 10300
imp 10301 89
imp 10302 89
imp 513 10303
imp 10304 89
imp 10305 89
all 10306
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
imp 10317 4810
imp 10318 89
imp 10319 89
imp 10269 10320
imp 10321 89
imp 10322 89
all 10323
imp 10324 89
imp 10325 89
all 10326
imp 10327 89
imp 10328 89
all 10329
imp 10330 89
imp 7351 37
imp 10331 10332
all 10333
all 10334
spec 4930 432 6746
spec 10335 1 10336
spec 10209 278 10337
spec 10058 142 10338
mp 7365 10339 6746
mp 9998 10340 6746
refl 246
law 10342
subst 9944 1 278 10341 10343
+ 51 127
+ 10345 8319
= 8417 10346
imp 10347 89
all 10348
imp 10349 89
imp 10350 89
all 10351
imp 10352 89
= 1 142
refl 127
law 10355
subst 10354 127 8 6746 10356
+ 17 657
+ 17 8293
= 10358 10359
imp 10360 89
all 10361
imp 10362 89
imp 10363 89
all 10364
imp 10365 89
+ 127 657
+ 51 8293
= 10367 10368
imp 10369 89
all 10370
imp 10371 89
imp 10372 89
all 10373
imp 10374 89
+ 142 1839
+ 51 8319
= 10376 10377
imp 10378 89
all 10379
imp 10380 89
imp 10381 89
all 10382
imp 10383 89
+ 127 1839
= 10385 8329
imp 10386 89
all 10387
imp 10388 89
imp 10389 89
all 10390
imp 10391 89
+ 760 1839
+ 51 17
+ 10394 8319
= 10393 10395
imp 10396 89
all 10397
imp 10398 89
imp 10399 89
all 10400
imp 10401 89
imp 10392 10402
imp 10384 10403
+ 278 405
+ 51 8347
= 10405 10406
imp 10407 89
all 10408
imp 10409 89
imp 10410 89
all 10411
imp 10412 89
+ 1440 405
+ 10394 8347
= 10414 10415
imp 10416 89
all 10417
imp 10418 89
imp 10419 89
all 10420
imp 10421 89
imp 8364 10422
imp 10413 10423
all 10424
+ 291 1524
+ 142 8376
= 10426 10427
imp 10428 89
all 10429
imp 10430 89
imp 10431 89
all 10432
imp 10433 89
+ 2128 1524
+ 148 8376
= 10435 10436
imp 10437 89
all 10438
imp 10439 89
imp 10440 89
all 10441
imp 10442 89
imp 8393 10443
imp 10434 10444
all 10445
all 10446
+ 142 4837
= 9549 10448
imp 10449 89
all 10450
imp 10451 89
imp 10452 89
all 10453
imp 10454 89
+ 127 3901
= 10456 4847
imp 10457 89
all 10458
imp 10459 89
imp 10460 89
all 10461
imp 10462 89
+ 1440 3901
+ 148 4837
= 10464 10465
imp 10466 89
all 10467
imp 10468 89
imp 10469 89
all 10470
imp 10471 89
imp 10463 10472
imp 10455 10473
all 10474
all 10475
all 10476
spec 4980 769 6746
spec 10477 5 10478
spec 10447 51 10479
spec 10425 1 10480
spec 10404 1 10481
= 440 5824
imp 10483 89
all 10484
imp 10485 89
+ 5829 127
= 17 10487
imp 10488 89
all 10489
imp 10490 89
imp 10491 89
imp 10486 10492
imp 10493 89
imp 10494 7631
imp 10495 89
imp 10496 89
imp 266 10497
imp 10498 89
imp 10499 89
all 10500
imp 10501 89
imp 10502 89
all 10503
imp 10504 89
= 8417 10377
imp 10506 89
all 10507
imp 10508 89
imp 10509 89
all 10510
imp 10511 89
imp 10505 10512
= 290 289
imp 10514 89
all 10515
imp 10516 89
= 7 641
imp 10518 89
all 10519
imp 10520 89
imp 3681 7978
all 10522
imp 10523 89
imp 1718 10524
imp 10525 89
imp 10526 89
imp 266 10527
imp 10528 89
imp 10529 89
all 10530
imp 10531 89
imp 10532 89
all 10533
imp 10534 89
= 8426 10406
imp 10536 89
all 10537
imp 10538 89
imp 10539 89
all 10540
imp 10541 89
imp 10535 10542
all 10543
imp 10521 10544
= 307 289
imp 10546 89
all 10547
imp 10548 89
= 59 641
imp 10550 89
all 10551
imp 10552 89
= 1 289
imp 5554 10554
imp 10553 10555
all 10556
imp 10557 89
imp 10549 10558
imp 10559 89
spec 6080 432 6746
mp 10560 10561 6746
spec 10545 432 10562
spec 107 769 6746
mp 10517 10563 10564
spec 10513 5 10565
mp 7196 10566 6746
mp 10375 10482 10567
= 8417 8329
imp 10569 89
all 10570
imp 10571 89
imp 10572 89
all 10573
imp 10574 89
spec 5313 769 6746
spec 10575 1 10576
mp 10366 10568 10577
subst 10353 8 127 10357 10578
subst 8336 246 7056 10344 10579
mp 8309 9942 10580
intro 10581
mp 7366 6746 6746
intro 10583
intro 10584
mp 7368 6746 10585
intro 10586
dne 10587
mp 7366 10582 10588
intro 10589
mp 7365 6746 6746
intro 10591
intro 10592
mp 7368 6746 10593
intro 10594
dne 10595
mp 7365 10590 10596
intro 10597
mp 7369 6746 6746
intro 10599
intro 10600
mp 7371 6746 10601
intro 10602
dne 10603
mp 7369 10598 10604
intro 10605
mp 7196 6746 6746
intro 10607
intro 10608
mp 7371 6746 10609
intro 10610
dne 10611
mp 7196 10606 10612
intro 10613
mp 7372 10614 6746
mp 8301 6746 10615
intro 10616
gen 10617
mp 7374 6746 10618
intro 10619
dne 10620
mp 8290 6746 10621
intro 10622
gen 10623
mp 7377 8279 10624
intro 10625
dne 10626
mp 7065 6746 10627
imp 7094 8581
all 10629
imp 10630 89
imp 7090 10631
imp 10632 89
imp 10633 89
imp 266 10634
imp 10635 89
imp 10636 89
all 10637
imp 10638 89
imp 10639 89
all 10640
imp 10641 89
imp 7351 3517
imp 10643 89
imp 10644 89
imp 7287 10645
imp 10646 89
imp 10647 89
all 10648
imp 10649 89
imp 10650 89
all 10651
imp 10652 89
imp 10653 89
all 10654
imp 10655 89
imp 10656 4079
imp 10657 89
imp 10658 89
imp 10642 10659
imp 10660 89
imp 10661 89
all 10662
imp 10663 89
imp 10664 89
all 10665
imp 7423 6922
all 10667
imp 10668 89
imp 7419 10669
imp 10670 89
imp 10671 89
imp 266 10672
imp 10673 89
imp 10674 89
all 10675
imp 10676 89
imp 10677 89
all 10678
imp 10679 89
imp 4832 8692
all 10681
imp 10682 89
imp 7471 10683
imp 10684 89
imp 10685 89
imp 266 10686
imp 10687 89
imp 10688 89
all 10689
imp 10690 89
imp 10691 89
all 10692
imp 10693 89
imp 7781 3517
imp 10695 89
imp 10696 89
imp 7733 10697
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
imp 10708 4079
imp 10709 89
imp 10710 89
imp 10694 10711
imp 10712 89
imp 10713 89
all 10714
imp 10715 89
imp 10716 89
all 10717
imp 10718 89
imp 10680 10719
imp 3681 8581
all 10721
imp 10722 89
imp 1718 10723
imp 10724 89
imp 10725 89
imp 266 10726
imp 10727 89
imp 10728 89
all 10729
imp 10730 89
imp 10731 89
all 10732
imp 10733 89
imp 2641 8889
all 10735
imp 10736 89
imp 3707 10737
imp 10738 89
imp 10739 89
imp 266 10740
imp 10741 89
imp 10742 89
all 10743
imp 10744 89
imp 10745 89
all 10746
imp 10747 89
imp 8049 3517
imp 10749 89
imp 10750 89
imp 8023 10751
imp 10752 89
imp 10753 89
all 10754
imp 10755 89
imp 10756 89
all 10757
imp 10758 89
imp 10759 89
all 10760
imp 10761 89
imp 10762 4079
imp 10763 89
imp 10764 89
imp 10748 10765
imp 10766 89
imp 10767 89
all 10768
imp 10769 89
imp 10770 89
all 10771
imp 10772 89
imp 10734 10773
all 10774
imp 3401 8670
imp 10776 89
imp 10777 89
all 10778
imp 10779 89
imp 10780 89
all 10781
imp 10782 89
imp 10783 89
all 10784
imp 10785 89
imp 10786 730
imp 10787 89
imp 10788 89
imp 287 10789
imp 10790 89
imp 10791 89
all 10792
imp 10793 89
imp 10794 89
all 10795
imp 10796 89
imp 3681 10797
all 10798
imp 10799 89
imp 1718 10800
imp 10801 89
imp 10802 89
imp 266 10803
imp 10804 89
imp 10805 89
all 10806
imp 10807 89
imp 10808 89
all 10809
imp 10810 89
imp 3773 9150
imp 10812 89
imp 10813 89
all 10814
imp 10815 89
imp 10816 89
all 10817
imp 10818 89
imp 10819 89
all 10820
imp 10821 89
imp 10822 730
imp 10823 89
imp 10824 89
imp 287 10825
imp 10826 89
imp 10827 89
all 10828
imp 10829 89
imp 10830 89
all 10831
imp 10832 89
imp 2641 10833
all 10834
imp 10835 89
imp 3707 10836
imp 10837 89
imp 10838 89
imp 266 10839
imp 10840 89
imp 10841 89
all 10842
imp 10843 89
imp 10844 89
all 10845
imp 10846 89
imp 8246 3517
imp 10848 89
imp 10849 89
imp 3975 10850
imp 10851 89
imp 10852 89
all 10853
imp 10854 89
imp 10855 89
all 10856
imp 10857 89
imp 10858 89
all 10859
imp 10860 89
imp 10861 4079
imp 10862 89
imp 10863 89
imp 10847 10864
imp 10865 89
imp 10866 89
all 10867
imp 10868 89
imp 10869 89
all 10870
imp 10871 89
imp 10811 10872
all 10873
all 10874
spec 6163 291 6746
spec 10875 441 10876
spec 10775 441 10877
spec 10720 1 10878
mp 6831 10879 6746
+ 539 1450
+ 0 278
+ 10882 8282
= 10881 10883
imp 10884 89
all 10885
imp 10886 89
imp 10887 89
all 10888
imp 10889 89
+ 432 657
+ 0 291
+ 10892 8293
= 10891 10893
imp 10894 89
all 10895
imp 10896 89
imp 10897 89
all 10898
imp 10899 89
= 8439 10893
imp 10901 89
all 10902
imp 10903 89
imp 10904 89
all 10905
imp 10906 89
+ 142 8293
= 10891 10908
imp 10909 89
all 10910
imp 10911 89
imp 10912 89
all 10913
imp 10914 89
+ 288 1839
+ 278 8319
= 10916 10917
imp 10918 89
all 10919
imp 10920 89
imp 10921 89
all 10922
imp 10923 89
= 10916 8329
imp 10925 89
all 10926
imp 10927 89
imp 10928 89
all 10929
imp 10930 89
imp 8812 10931
imp 10924 10932
+ 640 405
= 10934 8348
imp 10935 89
all 10936
imp 10937 89
imp 10938 89
all 10939
imp 10940 89
= 10934 8357
imp 10942 89
all 10943
imp 10944 89
imp 10945 89
all 10946
imp 10947 89
imp 8364 10948
imp 10941 10949
all 10950
spec 8404 291 8405
spec 10951 17 10952
spec 10933 7067 10953
= 8417 10917
imp 10955 89
all 10956
imp 10957 89
imp 10958 89
all 10959
imp 10960 89
imp 8812 10961
spec 8435 17 8436
spec 10962 291 10963
mp 8447 6746 6746
intro 10965
intro 10966
mp 8449 9934 10967
intro 10968
dne 10969
mp 8447 10964 10970
mp 10915 10954 10971
+ 0 5
= 10973 2
= 142 70
imp 10975 89
imp 7781 10976
imp 10977 89
imp 10978 89
imp 7733 10979
imp 10980 89
imp 10981 89
all 10982
imp 10983 89
imp 10984 89
all 10985
imp 10986 89
imp 10987 89
all 10988
imp 10989 89
imp 10055 119
imp 10990 10991
imp 10166 6166
imp 10993 89
imp 10994 89
imp 10118 10995
imp 10996 89
imp 10997 89
all 10998
imp 10999 89
imp 11000 89
all 11001
imp 11002 89
imp 11003 89
all 11004
imp 11005 89
imp 10206 2596
imp 11006 11007
all 11008
imp 10317 6166
imp 11010 89
imp 11011 89
imp 10269 11012
imp 11013 89
imp 11014 89
all 11015
imp 11016 89
imp 11017 89
all 11018
imp 11019 89
imp 11020 89
all 11021
imp 11022 89
imp 7351 2596
imp 11023 11024
all 11025
all 11026
spec 6185 432 6746
spec 11027 1 11028
spec 11009 278 11029
spec 10992 142 11030
mp 10656 11031 6746
mp 9998 11032 6746
refl 2
law 11034
subst 10974 1 142 11033 11035
+ 1595 8319
= 8417 11037
imp 11038 89
all 11039
imp 11040 89
imp 11041 89
all 11042
imp 11043 89
refl 17
law 11045
subst 2482 17 8 6746 11046
+ 0 8293
= 10367 11048
imp 11049 89
all 11050
imp 11051 89
imp 11052 89
all 11053
imp 11054 89
+ 0 8319
= 10376 11056
imp 11057 89
all 11058
imp 11059 89
imp 11060 89
all 11061
imp 11062 89
+ 0 17
+ 11064 8319
= 10393 11065
imp 11066 89
all 11067
imp 11068 89
imp 11069 89
all 11070
imp 11071 89
imp 10392 11072
imp 11063 11073
+ 0 8347
= 10405 11075
imp 11076 89
all 11077
imp 11078 89
imp 11079 89
all 11080
imp 11081 89
+ 11064 8347
= 10414 11083
imp 11084 89
all 11085
imp 11086 89
imp 11087 89
all 11088
imp 11089 89
imp 8364 11090
imp 11082 11091
all 11092
spec 10447 0 10479
spec 11093 1 11094
spec 11074 1 11095
imp 10494 10683
imp 11097 89
imp 11098 89
imp 266 11099
imp 11100 89
imp 11101 89
all 11102
imp 11103 89
imp 11104 89
all 11105
imp 11106 89
= 8417 11056
imp 11108 89
all 11109
imp 11110 89
imp 11111 89
all 11112
imp 11113 89
imp 11107 11114
imp 3681 8889
all 11116
imp 11117 89
imp 1718 11118
imp 11119 89
imp 11120 89
imp 266 11121
imp 11122 89
imp 11123 89
all 11124
imp 11125 89
imp 11126 89
all 11127
imp 11128 89
= 8426 11075
imp 11130 89
all 11131
imp 11132 89
imp 11133 89
all 11134
imp 11135 89
imp 11129 11136
all 11137
imp 10521 11138
spec 6335 432 6746
mp 10560 11140 6746
spec 11139 432 11141
mp 10517 11142 10564
spec 11115 5 11143
mp 10642 11144 6746
mp 11055 11096 11145
mp 10366 11146 10577
subst 11044 8 17 11047 11147
subst 8812 2 7067 11036 11148
mp 10907 10972 11149
intro 11150
mp 4078 6746 6746
intro 11152
intro 11153
mp 10657 6746 11154
intro 11155
dne 11156
mp 4078 11151 11157
intro 11158
mp 10656 6746 6746
intro 11160
intro 11161
mp 10657 6746 11162
intro 11163
dne 11164
mp 10656 11159 11165
intro 11166
mp 10658 6746 6746
intro 11168
intro 11169
mp 10660 6746 11170
intro 11171
dne 11172
mp 10658 11167 11173
intro 11174
mp 10642 6746 6746
intro 11176
intro 11177
mp 10660 6746 11178
intro 11179
dne 11180
mp 10642 11175 11181
intro 11182
mp 10661 11183 6746
mp 10900 6746 11184
intro 11185
gen 11186
mp 10663 6746 11187
intro 11188
dne 11189
mp 10890 6746 11190
intro 11191
gen 11192
mp 10666 10880 11193
intro 11194
dne 11195
mp 7075 10628 11196
intro 11197
mp 7078 6746 11198
intro 11199
gen 11200
mp 6833 7054 11201
intro 11202
dne 11203
mp 6772 6746 11204
intro 11205
gen 11206
mp 6458 6749 11207
intro 11208
dne 11209
intro 11210
intro 11211
intro 11212
gen 11213
gen 11214
gen 11215
gen 11216
gen 11217
intro 11218
intro 11219
s 6
+ 11221 1
= 11222 183
imp 11223 89
all 11224
imp 11225 89
s 1405
* 11227 5
s 11228
= 440 11229
imp 11230 89
all 11231
imp 11232 89
* 1 11229
+ 11234 127
= 17 11235
imp 11236 89
all 11237
imp 11238 89
imp 11239 89
imp 11233 11240
imp 11241 89
= 7 549
imp 11243 89
all 11244
imp 11245 89
imp 11246 6308
all 11247
imp 11248 89
imp 11242 11249
imp 11250 89
imp 11251 89
imp 266 11252
imp 11253 89
imp 11254 89
all 11255
imp 11256 89
imp 11257 89
all 11258
imp 11259 89
imp 11260 6330
all 11261
imp 11226 11262
imp 6333 11263
all 11264
+ 1945 1
= 11266 291
imp 11267 89
all 11268
imp 11269 89
imp 11270 296
= 298 641
imp 11272 89
all 11273
imp 11274 89
= 303 1523
imp 3983 359
all 11277
all 11278
imp 11279 7328
imp 11280 89
imp 11281 89
imp 319 11282
imp 11283 89
imp 11284 89
all 11285
imp 11286 89
imp 11287 89
all 11288
imp 11289 89
imp 11290 477
imp 11291 89
imp 11292 89
imp 11276 11293
imp 11294 89
imp 11295 89
all 11296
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
imp 11275 11307
imp 11308 89
imp 11271 11309
imp 11310 89
imp 11311 3520
imp 11312 89
imp 11313 89
all 11314
imp 11315 89
imp 11316 89
all 11317
imp 11318 89
imp 11319 89
all 11320
imp 11321 89
imp 11322 730
imp 11323 89
imp 11324 89
imp 287 11325
imp 11326 89
imp 11327 89
all 11328
imp 11329 89
imp 11330 89
all 11331
imp 11332 89
imp 5286 11333
all 11334
imp 11335 89
imp 5282 11336
imp 11337 89
imp 11338 89
imp 266 11339
imp 11340 89
imp 11341 89
all 11342
imp 11343 89
imp 11344 89
all 11345
imp 11346 89
* 271 5
+ 17 11348
+ 0 949
= 11349 11350
imp 11351 89
all 11352
imp 11353 89
imp 11354 89
all 11355
imp 11356 89
imp 11347 11357
all 11358
imp 250 11359
ind 6333
imp 5286 6308
all 11362
imp 11363 89
imp 5282 11364
imp 11365 89
imp 11366 89
imp 266 11367
imp 11368 89
imp 11369 89
all 11370
imp 11371 89
imp 11372 89
all 11373
imp 11374 89
imp 11375 206
imp 5047 3635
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
imp 11387 730
imp 11388 89
imp 11389 89
imp 287 11390
imp 11391 89
imp 11392 89
all 11393
imp 11394 89
imp 11395 89
all 11396
imp 11397 89
imp 5286 11398
all 11399
imp 11400 89
imp 5282 11401
imp 11402 89
imp 11403 89
imp 266 11404
imp 11405 89
imp 11406 89
all 11407
imp 11408 89
imp 11409 89
all 11410
imp 11411 89
imp 11412 206
all 11413
spec 6264 5 6746
spec 11414 6 11415
spec 11376 1 11416
mp 11347 11417 6746
refl 1
law 11419
subst 5555 1 0 11418 11420
+ 17 1196
= 6067 11422
imp 11423 89
all 11424
imp 11425 89
imp 11426 89
all 11427
imp 11428 89
spec 5313 6 6746
spec 11429 0 11430
subst 6330 0 1 11421 11431
intro 11432
gen 11433
intro 11434
mp 11360 11361 11435
* 5802 5
s 11437
= 403 11438
imp 11439 89
all 11440
imp 11441 89
* 1 11438
+ 11443 142
= 17 11444
imp 11445 89
all 11446
imp 11447 89
imp 11448 89
imp 11442 11449
imp 11450 89
= 7 804
imp 11452 89
all 11453
imp 11454 89
= 7643 291
imp 11456 89
all 11457
imp 11458 89
imp 11459 296
= 298 1523
imp 11461 89
all 11462
imp 11463 89
= 303 4720
imp 7685 477
imp 11466 89
imp 11467 89
imp 11465 11468
imp 11469 89
imp 11470 89
all 11471
imp 11472 89
imp 11473 89
all 11474
imp 11475 89
imp 11476 89
all 11477
imp 11478 89
imp 11479 89
all 11480
imp 11481 89
imp 11464 11482
imp 11483 89
imp 11460 11484
imp 11485 89
imp 11486 3561
imp 11487 89
imp 11488 89
all 11489
imp 11490 89
imp 11491 89
all 11492
imp 11493 89
imp 11494 89
all 11495
imp 11496 89
imp 11497 730
imp 11498 89
imp 11499 89
imp 287 11500
imp 11501 89
imp 11502 89
all 11503
imp 11504 89
imp 11505 89
all 11506
imp 11507 89
imp 11455 11508
all 11509
imp 11510 89
imp 11451 11511
imp 11512 89
imp 11513 89
imp 266 11514
imp 11515 89
imp 11516 89
all 11517
imp 11518 89
imp 11519 89
all 11520
imp 11521 89
+ 4871 1
= 11523 804
imp 11524 89
all 11525
imp 11526 89
imp 11527 296
= 1503 769
imp 11529 89
all 11530
imp 11531 89
= 4635 1838
imp 4728 359
all 11534
all 11535
imp 11536 8773
imp 11537 89
imp 11538 89
imp 319 11539
imp 11540 89
imp 11541 89
all 11542
imp 11543 89
imp 11544 89
all 11545
imp 11546 89
imp 11547 4698
imp 11548 89
imp 11549 89
imp 11533 11550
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
imp 11532 11564
imp 11565 89
imp 11528 11566
imp 11567 89
imp 4724 3253
all 11569
all 11570
all 11571
all 11572
all 11573
imp 11574 4788
imp 11575 89
imp 11576 89
imp 266 11577
imp 11578 89
imp 11579 89
imp 513 11580
imp 11581 89
imp 11582 89
all 11583
imp 11584 89
imp 11585 89
all 11586
imp 11587 89
imp 11588 89
all 11589
imp 11590 89
imp 11591 89
all 11592
imp 11593 89
imp 11594 3517
imp 11595 89
imp 11596 89
imp 11568 11597
imp 11598 89
imp 11599 89
all 11600
imp 11601 89
imp 11602 89
all 11603
imp 11604 89
imp 11605 89
all 11606
imp 11607 89
imp 11608 4079
imp 11609 89
imp 11610 89
imp 11522 11611
imp 11612 89
imp 11613 89
all 11614
imp 11615 89
imp 11616 89
all 11617
s 549
* 11619 5
s 11620
= 440 11621
imp 11622 89
all 11623
imp 11624 89
* 1 11621
+ 11626 127
= 17 11627
imp 11628 89
all 11629
imp 11630 89
imp 11631 89
imp 11625 11632
imp 11633 89
= 7 5802
imp 11635 89
all 11636
imp 11637 89
= 7197 291
imp 11639 89
all 11640
imp 11641 89
imp 11642 296
= 298 404
imp 11644 89
all 11645
imp 11646 89
= 303 366
imp 7239 477
imp 11649 89
imp 11650 89
imp 11648 11651
imp 11652 89
imp 11653 89
all 11654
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
imp 11647 11665
imp 11666 89
imp 11643 11667
imp 11668 89
imp 11669 3635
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
imp 11680 730
imp 11681 89
imp 11682 89
imp 287 11683
imp 11684 89
imp 11685 89
all 11686
imp 11687 89
imp 11688 89
all 11689
imp 11690 89
imp 11638 11691
all 11692
imp 11693 89
imp 11634 11694
imp 11695 89
imp 11696 89
imp 266 11697
imp 11698 89
imp 11699 89
all 11700
imp 11701 89
imp 11702 89
all 11703
imp 11704 89
= 403 4296
imp 11706 89
all 11707
imp 11708 89
+ 4301 142
= 17 11710
imp 11711 89
all 11712
imp 11713 89
imp 11714 89
imp 11709 11715
imp 11716 89
imp 6420 6098
imp 11718 89
imp 11719 89
all 11720
imp 11721 89
imp 11722 89
all 11723
imp 11724 89
imp 11725 89
all 11726
imp 11727 89
imp 11728 730
imp 11729 89
imp 11730 89
imp 287 11731
imp 11732 89
imp 11733 89
all 11734
imp 11735 89
imp 11736 89
all 11737
imp 11738 89
imp 9589 11739
all 11740
imp 11741 89
imp 11717 11742
imp 11743 89
imp 11744 89
imp 266 11745
imp 11746 89
imp 11747 89
all 11748
imp 11749 89
imp 11750 89
all 11751
imp 11752 89
+ 2265 1
= 11754 769
imp 11755 89
all 11756
imp 11757 89
imp 11758 296
= 2746 289
imp 11760 89
all 11761
imp 11762 89
+ 1838 127
= 11764 404
imp 3217 359
all 11766
all 11767
imp 11768 8970
imp 11769 89
imp 11770 89
imp 319 11771
imp 11772 89
imp 11773 89
all 11774
imp 11775 89
imp 11776 89
all 11777
imp 11778 89
= 403 8759
imp 11780 89
all 11781
imp 11782 89
+ 8764 142
= 17 11784
imp 11785 89
all 11786
imp 11787 89
imp 11788 89
imp 11783 11789
imp 11790 89
imp 11791 89
imp 11536 11792
imp 11793 89
imp 11794 89
imp 319 11795
imp 11796 89
imp 11797 89
all 11798
imp 11799 89
imp 11800 89
all 11801
imp 11802 89
imp 11803 474
imp 11804 89
imp 11805 89
imp 11779 11806
imp 11807 89
imp 11808 89
imp 11765 11809
imp 11810 89
imp 11811 89
all 11812
imp 11813 89
imp 11814 89
all 11815
imp 11816 89
imp 11817 89
all 11818
imp 11819 89
imp 11820 89
all 11821
imp 11822 89
imp 11763 11823
imp 11824 89
imp 11759 11825
imp 11826 89
= 364 3213
imp 11828 89
all 11829
imp 11830 89
imp 11831 4019
all 11832
all 11833
all 11834
all 11835
all 11836
* 5822 127
s 11838
= 639 11839
imp 11840 89
all 11841
imp 11842 89
* 1 11839
+ 11844 291
= 142 11845
imp 11846 89
all 11847
imp 11848 89
imp 11849 89
imp 11843 11850
imp 11851 89
imp 11852 5838
imp 11853 89
imp 11854 89
imp 11837 11855
imp 11856 89
imp 11857 89
imp 266 11858
imp 11859 89
imp 11860 89
imp 513 11861
imp 11862 89
imp 11863 89
all 11864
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
imp 11875 3517
imp 11876 89
imp 11877 89
imp 11827 11878
imp 11879 89
imp 11880 89
all 11881
imp 11882 89
imp 11883 89
all 11884
imp 11885 89
imp 11886 89
all 11887
imp 11888 89
imp 11889 4079
imp 11890 89
imp 11891 89
imp 11753 11892
imp 11893 89
imp 11894 89
all 11895
imp 11896 89
imp 11897 89
all 11898
imp 11899 89
imp 11705 11900
imp 3681 11508
all 11902
imp 11903 89
imp 1718 11904
imp 11905 89
imp 11906 89
imp 266 11907
imp 11908 89
imp 11909 89
all 11910
imp 11911 89
imp 11912 89
all 11913
imp 11914 89
imp 2641 6817
all 11916
imp 11917 89
imp 3707 11918
imp 11919 89
imp 11920 89
imp 266 11921
imp 11922 89
imp 11923 89
all 11924
imp 11925 89
imp 11926 89
all 11927
imp 11928 89
= 11266 539
imp 11930 89
all 11931
imp 11932 89
imp 11933 296
= 3887 641
imp 11935 89
all 11936
imp 11937 89
= 3892 1523
imp 11290 3954
imp 11940 89
imp 11941 89
imp 11939 11942
imp 11943 89
imp 11944 89
all 11945
imp 11946 89
imp 11947 89
all 11948
imp 11949 89
imp 11950 89
all 11951
imp 11952 89
imp 11953 89
all 11954
imp 11955 89
imp 11938 11956
imp 11957 89
imp 11934 11958
imp 11959 89
imp 3979 632
all 11961
all 11962
all 11963
all 11964
all 11965
imp 11966 4043
imp 11967 89
imp 11968 89
imp 266 11969
imp 11970 89
imp 11971 89
imp 513 11972
imp 11973 89
imp 11974 89
all 11975
imp 11976 89
imp 11977 89
all 11978
imp 11979 89
imp 11980 89
all 11981
imp 11982 89
imp 11983 89
all 11984
imp 11985 89
imp 11986 3517
imp 11987 89
imp 11988 89
imp 11960 11989
imp 11990 89
imp 11991 89
all 11992
imp 11993 89
imp 11994 89
all 11995
imp 11996 89
imp 11997 89
all 11998
imp 11999 89
imp 12000 4079
imp 12001 89
imp 12002 89
imp 11929 12003
imp 12004 89
imp 12005 89
all 12006
imp 12007 89
imp 12008 89
all 12009
imp 12010 89
imp 11915 12011
all 12012
imp 3401 6098
imp 12014 89
imp 12015 89
all 12016
imp 12017 89
imp 12018 89
all 12019
imp 12020 89
imp 12021 89
all 12022
imp 12023 89
imp 12024 730
imp 12025 89
imp 12026 89
imp 287 12027
imp 12028 89
imp 12029 89
all 12030
imp 12031 89
imp 12032 89
all 12033
imp 12034 89
imp 3681 12035
all 12036
imp 12037 89
imp 1718 12038
imp 12039 89
imp 12040 89
imp 266 12041
imp 12042 89
imp 12043 89
all 12044
imp 12045 89
imp 12046 89
all 12047
imp 12048 89
imp 3773 6900
imp 12050 89
imp 12051 89
all 12052
imp 12053 89
imp 12054 89
all 12055
imp 12056 89
imp 12057 89
all 12058
imp 12059 89
imp 12060 730
imp 12061 89
imp 12062 89
imp 287 12063
imp 12064 89
imp 12065 89
all 12066
imp 12067 89
imp 12068 89
all 12069
imp 12070 89
imp 2641 12071
all 12072
imp 12073 89
imp 3707 12074
imp 12075 89
imp 12076 89
imp 266 12077
imp 12078 89
imp 12079 89
all 12080
imp 12081 89
imp 12082 89
all 12083
imp 12084 89
imp 3979 5088
all 12086
all 12087
all 12088
all 12089
all 12090
imp 12091 4043
imp 12092 89
imp 12093 89
imp 266 12094
imp 12095 89
imp 12096 89
imp 513 12097
imp 12098 89
imp 12099 89
all 12100
imp 12101 89
imp 12102 89
all 12103
imp 12104 89
imp 12105 89
all 12106
imp 12107 89
imp 12108 89
all 12109
imp 12110 89
imp 12111 3517
imp 12112 89
imp 12113 89
imp 3975 12114
imp 12115 89
imp 12116 89
all 12117
imp 12118 89
imp 12119 89
all 12120
imp 12121 89
imp 12122 89
all 12123
imp 12124 89
imp 12125 4079
imp 12126 89
imp 12127 89
imp 12085 12128
imp 12129 89
imp 12130 89
all 12131
imp 12132 89
imp 12133 89
all 12134
imp 12135 89
imp 12049 12136
all 12137
all 12138
spec 6163 17 6746
spec 12139 183 12140
spec 12013 6 12141
spec 11901 1 12142
mp 11260 12143 6746
+ 127 1738
* 363 1
+ 0 12146
= 12145 12147
imp 12148 89
all 12149
imp 12150 89
imp 12151 89
all 12152
imp 12153 89
+ 142 442
* 441 1
+ 0 12156
= 12155 12157
imp 12158 89
all 12159
imp 12160 89
imp 12161 89
all 12162
imp 12163 89
= 6761 9907
imp 12165 89
all 12166
imp 12167 89
imp 12168 89
all 12169
imp 12170 89
+ 0 0
add0 0
law 12173
+ 17 805
+ 12172 6752
= 12175 12176
imp 12177 89
all 12178
imp 12179 89
imp 12180 89
all 12181
imp 12182 89
+ 17 442
= 12184 12157
imp 12185 89
all 12186
imp 12187 89
imp 12188 89
all 12189
imp 12190 89
+ 127 442
= 12192 12157
imp 12193 89
all 12194
imp 12195 89
imp 12196 89
all 12197
imp 12198 89
+ 0 6752
= 9906 12200
imp 12201 89
all 12202
imp 12203 89
imp 12204 89
all 12205
imp 12206 89
+ 127 805
= 12208 9907
imp 12209 89
all 12210
imp 12211 89
imp 12212 89
all 12213
imp 12214 89
+ 760 805
+ 11064 6752
= 12216 12217
imp 12218 89
all 12219
imp 12220 89
imp 12221 89
all 12222
imp 12223 89
imp 12215 12224
imp 12207 12225
+ 278 770
+ 0 7057
= 12227 12228
imp 12229 89
all 12230
imp 12231 89
imp 12232 89
all 12233
imp 12234 89
+ 127 770
+ 17 7057
= 12236 12237
imp 12238 89
all 12239
imp 12240 89
imp 12241 89
all 12242
imp 12243 89
+ 1440 770
+ 11064 7057
= 12245 12246
imp 12247 89
all 12248
imp 12249 89
imp 12250 89
all 12251
imp 12252 89
imp 12244 12253
imp 12235 12254
all 12255
+ 291 1450
+ 142 8282
= 12257 12258
imp 12259 89
all 12260
imp 12261 89
imp 12262 89
all 12263
imp 12264 89
+ 127 1450
+ 17 8282
= 12266 12267
imp 12268 89
all 12269
imp 12270 89
imp 12271 89
all 12272
imp 12273 89
+ 2128 1450
+ 148 8282
= 12275 12276
imp 12277 89
all 12278
imp 12279 89
imp 12280 89
all 12281
imp 12282 89
imp 12274 12283
imp 12265 12284
all 12285
all 12286
= 8302 10908
imp 12288 89
all 12289
imp 12290 89
imp 12291 89
all 12292
imp 12293 89
= 10367 10359
imp 12295 89
all 12296
imp 12297 89
imp 12298 89
all 12299
imp 12300 89
+ 1440 657
+ 148 8293
= 12302 12303
imp 12304 89
all 12305
imp 12306 89
imp 12307 89
all 12308
imp 12309 89
imp 12301 12310
imp 12294 12311
all 12312
all 12313
all 12314
spec 4980 402 6746
spec 12315 5 12316
spec 12287 0 12317
spec 12256 1 12318
spec 12226 0 12319
= 440 4296
imp 12321 89
all 12322
imp 12323 89
+ 4301 127
= 17 12325
imp 12326 89
all 12327
imp 12328 89
imp 12329 89
imp 12324 12330
imp 12331 89
imp 12332 11742
imp 12333 89
imp 12334 89
imp 266 12335
imp 12336 89
imp 12337 89
all 12338
imp 12339 89
imp 12340 89
all 12341
imp 12342 89
= 12175 12200
imp 12344 89
all 12345
imp 12346 89
imp 12347 89
all 12348
imp 12349 89
imp 12343 12350
= 2317 363
imp 12352 89
all 12353
imp 12354 89
= 403 1405
imp 12356 89
all 12357
imp 12358 89
= 364 549
imp 12360 89
all 12361
imp 12362 89
= 2001 5
imp 12364 89
all 12365
imp 12366 89
= 364 5
imp 12368 89
all 12369
imp 12370 89
imp 12367 12371
imp 12363 12372
= 639 17
imp 12374 89
all 12375
imp 12376 89
= 639 5
imp 12378 89
all 12379
imp 12380 89
imp 123 12381
imp 12377 12382
all 12383
spec 140 271 6746
spec 12384 714 12385
spec 12373 402 12386
spec 117 271 6746
mp 12359 12387 12388
mp 12355 12389 6746
mp 1192 6746 12390
spec 12351 5 12391
mp 11522 12392 6746
mp 12199 12320 12393
= 12146 5
imp 12395 89
all 12396
imp 12397 89
= 12156 5
imp 12399 89
all 12400
imp 12401 89
imp 12402 12350
spec 4490 402 6746
spec 12403 1 12404
= 246 402
imp 12406 89
all 12407
imp 12408 89
= 307 363
imp 12410 89
all 12411
imp 12412 89
= 59 441
imp 12414 89
all 12415
imp 12416 89
= 1 363
imp 5554 12418
imp 12417 12419
all 12420
imp 12421 89
imp 12413 12422
imp 12423 89
= 307 441
imp 12425 89
all 12426
imp 12427 89
= 59 804
imp 12429 89
all 12430
imp 12431 89
= 1 441
imp 5554 12433
imp 12432 12434
all 12435
imp 12436 89
imp 12428 12437
imp 12438 89
= 246 363
imp 12440 89
all 12441
imp 12442 89
= 2001 441
imp 12444 89
all 12445
imp 12446 89
imp 11889 12402
imp 12447 12448
imp 12443 12449
imp 12439 12450
= 307 804
imp 12452 89
all 12453
imp 12454 89
= 59 769
imp 12456 89
all 12457
imp 12458 89
= 1 804
imp 5554 12460
imp 12459 12461
all 12462
imp 12463 89
imp 12455 12464
imp 12465 89
= 184 804
imp 12467 89
all 12468
imp 12469 89
= 11266 278
imp 12471 89
all 12472
imp 12473 89
imp 12474 296
= 5666 641
imp 12476 89
all 12477
imp 12478 89
= 5813 1523
imp 11290 5876
imp 12481 89
imp 12482 89
imp 12480 12483
imp 12484 89
imp 12485 89
all 12486
imp 12487 89
imp 12488 89
all 12489
imp 12490 89
imp 12491 89
all 12492
imp 12493 89
imp 12494 89
all 12495
imp 12496 89
imp 12479 12497
imp 12498 89
imp 12475 12499
imp 12500 89
imp 2693 632
all 12502
all 12503
all 12504
all 12505
all 12506
imp 12507 4348
imp 12508 89
imp 12509 89
imp 266 12510
imp 12511 89
imp 12512 89
imp 513 12513
imp 12514 89
imp 12515 89
all 12516
imp 12517 89
imp 12518 89
all 12519
imp 12520 89
imp 12521 89
all 12522
imp 12523 89
imp 12524 89
all 12525
imp 12526 89
imp 12527 3517
imp 12528 89
imp 12529 89
imp 12501 12530
imp 12531 89
imp 12532 89
all 12533
imp 12534 89
imp 12535 89
all 12536
imp 12537 89
imp 12538 89
all 12539
imp 12540 89
= 6752 5
imp 12542 89
all 12543
imp 12544 89
imp 12541 12545
imp 12470 12546
imp 887 12547
imp 12466 12548
all 12549
spec 6285 142 6746
spec 12550 271 12551
spec 12451 1 12552
mp 12424 12553 6746
spec 250 127 6746
mp 12409 12554 12555
mp 12355 12556 6746
mp 11608 12557 6746
mp 12398 12405 12558
mp 12191 12394 12559
subst 12183 8 17 11047 12560
subst 12171 12172 0 12174 12561
intro 12562
mp 11609 6746 11154
intro 12564
dne 12565
mp 4078 12563 12566
intro 12567
mp 11608 6746 6746
intro 12569
intro 12570
mp 11609 6746 12571
intro 12572
dne 12573
mp 11608 12568 12574
intro 12575
mp 11610 6746 6746
intro 12577
intro 12578
mp 11612 6746 12579
intro 12580
dne 12581
mp 11610 12576 12582
intro 12583
mp 11522 6746 6746
intro 12585
intro 12586
mp 11612 6746 12587
intro 12588
dne 12589
mp 11522 12584 12590
intro 12591
mp 11613 12592 6746
mp 12164 6746 12593
intro 12594
gen 12595
mp 11615 6746 12596
intro 12597
dne 12598
mp 12154 6746 12599
intro 12600
gen 12601
mp 11618 12144 12602
intro 12603
dne 12604
intro 12605
gen 12606
intro 12607
intro 12608
gen 12609
mp 11265 11436 12610
intro 12611
gen 12612
mp 6336 11220 12613
intro 12614
= 1196 17
imp 12616 89
all 12617
imp 12618 89
= 12146 127
imp 12620 89
all 12621
imp 12622 89
= 12156 142
imp 12624 89
all 12625
imp 12626 89
subst 10354 127 70 6746 10356
= 12156 127
imp 12629 89
all 12630
imp 12631 89
= 6752 142
imp 12633 89
all 12634
imp 12635 89
= 6752 2520
imp 12637 89
all 12638
imp 12639 89
imp 12636 12640
= 7057 17
imp 12642 89
all 12643
imp 12644 89
= 7057 69
imp 12646 89
all 12647
imp 12648 89
imp 12645 12649
all 12650
spec 911 363 6746
spec 12651 17 12652
spec 12641 1 12653
= 4625 291
imp 12655 89
all 12656
imp 12657 89
imp 12658 206
= 298 804
imp 12660 89
all 12661
imp 12662 89
= 303 641
imp 431 1976
imp 12665 89
imp 12666 89
imp 4671 12667
imp 12668 89
imp 12669 89
imp 12664 12670
imp 12671 89
imp 12672 89
all 12673
imp 12674 89
imp 12675 89
all 12676
imp 12677 89
imp 12678 89
all 12679
imp 12680 89
imp 12681 89
all 12682
imp 12683 89
imp 12663 12684
imp 12685 89
imp 12659 12686
imp 12687 89
imp 12688 12545
= 364 441
imp 12690 89
all 12691
imp 12692 89
imp 1508 89
= 11523 17
imp 12695 89
all 12696
imp 12697 89
imp 12698 206
= 25 769
imp 12700 89
all 12701
imp 12702 89
= 1440 1838
imp 11547 2092
imp 12705 89
imp 12706 89
imp 12704 12707
imp 12708 89
imp 12709 89
all 12710
imp 12711 89
imp 12712 89
all 12713
imp 12714 89
imp 12715 89
all 12716
imp 12717 89
imp 12718 89
all 12719
imp 12720 89
imp 12703 12721
imp 12722 89
imp 12699 12723
imp 12724 89
= 7057 5
imp 12726 89
all 12727
imp 12728 89
imp 12725 12729
all 12730
imp 11455 12731
imp 207 12732
imp 12466 12733
spec 5785 363 6746
spec 12734 142 12735
mp 12439 12736 6746
= 0 142
= 0 1
imp 12739 89
imp 891 12740
spec 204 0 6746
spec 12741 142 12742
mp 2637 12743 6746
refl 142
law 12745
subst 5659 142 0 6746 12746
mp 12738 12744 12747
intro 12748
mp 12694 12737 12749
mp 12693 12750 6746
spec 12689 17 12751
mp 5897 12752 6746
mp 12632 12654 12753
subst 12545 70 127 12628 12754
intro 12755
mp 3516 6746 6746
intro 12757
intro 12758
mp 6266 6746 12759
intro 12760
dne 12761
mp 3516 12756 12762
intro 12763
mp 5923 6746 6746
intro 12765
intro 12766
mp 6266 6746 12767
intro 12768
dne 12769
mp 5923 12764 12770
intro 12771
mp 6267 6746 6746
intro 12773
intro 12774
mp 6269 6746 12775
intro 12776
dne 12777
mp 6267 12772 12778
intro 12779
mp 5897 6746 6746
intro 12781
intro 12782
mp 6269 6746 12783
intro 12784
dne 12785
mp 5897 12780 12786
intro 12787
mp 6270 12788 6746
mp 12627 6746 12789
intro 12790
gen 12791
mp 6272 6746 12792
intro 12793
dne 12794
mp 12623 6746 12795
intro 12796
gen 12797
mp 6275 6746 12798
intro 12799
dne 12800
mp 12619 6746 12801
intro 12802
gen 12803
mp 6278 6746 12804
intro 12805
dne 12806
intro 12807
intro 12808
intro 12809
intro 12810
gen 12811
gen 12812
gen 12813
mp 6286 12615 12814
intro 12815
imp 270 3583
all 12817
imp 12818 89
imp 1632 12819
imp 12820 89
imp 12821 89
imp 266 12822
imp 12823 89
imp 12824 89
all 12825
imp 12826 89
imp 12827 89
all 12828
imp 12829 89
= 1503 0
imp 12831 89
all 12832
imp 12833 89
imp 12834 296
= 2 539
imp 12836 89
all 12837
imp 12838 89
= 1595 640
imp 1550 5166
imp 12841 89
imp 12842 89
imp 12840 12843
imp 12844 89
imp 12845 89
all 12846
imp 12847 89
imp 12848 89
all 12849
imp 12850 89
imp 12851 89
all 12852
imp 12853 89
imp 12854 89
all 12855
imp 12856 89
imp 12839 12857
imp 12858 89
imp 12835 12859
imp 12860 89
imp 2390 3253
all 12862
all 12863
all 12864
all 12865
all 12866
imp 12867 4239
imp 12868 89
imp 12869 89
imp 266 12870
imp 12871 89
imp 12872 89
imp 513 12873
imp 12874 89
imp 12875 89
all 12876
imp 12877 89
imp 12878 89
all 12879
imp 12880 89
imp 12881 89
all 12882
imp 12883 89
imp 12884 89
all 12885
imp 12886 89
imp 12887 3517
imp 12888 89
imp 12889 89
imp 12861 12890
imp 12891 89
imp 12892 89
all 12893
imp 12894 89
imp 12895 89
all 12896
imp 12897 89
imp 12898 89
all 12899
imp 12900 89
imp 12901 4079
imp 12902 89
imp 12903 89
imp 12830 12904
imp 12905 89
imp 12906 89
all 12907
imp 12908 89
imp 12909 89
all 12910
imp 5286 3657
all 12912
imp 12913 89
imp 5282 12914
imp 12915 89
imp 12916 89
imp 266 12917
imp 12918 89
imp 12919 89
all 12920
imp 12921 89
imp 12922 89
all 12923
imp 12924 89
imp 270 6120
all 12926
imp 12927 89
imp 1632 12928
imp 12929 89
imp 12930 89
imp 266 12931
imp 12932 89
imp 12933 89
all 12934
imp 12935 89
imp 12936 89
all 12937
imp 12938 89
= 2746 0
imp 12940 89
all 12941
imp 12942 89
imp 12943 296
= 2 432
imp 12945 89
all 12946
imp 12947 89
= 1595 1442
imp 3927 5166
imp 12950 89
imp 12951 89
imp 12949 12952
imp 12953 89
imp 12954 89
all 12955
imp 12956 89
imp 12957 89
all 12958
imp 12959 89
imp 12960 89
all 12961
imp 12962 89
imp 12963 89
all 12964
imp 12965 89
imp 12948 12966
imp 12967 89
imp 12944 12968
imp 12969 89
imp 2390 4019
all 12971
all 12972
all 12973
all 12974
all 12975
imp 12976 4239
imp 12977 89
imp 12978 89
imp 266 12979
imp 12980 89
imp 12981 89
imp 513 12982
imp 12983 89
imp 12984 89
all 12985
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
imp 12996 3517
imp 12997 89
imp 12998 89
imp 12970 12999
imp 13000 89
imp 13001 89
all 13002
imp 13003 89
imp 13004 89
all 13005
imp 13006 89
imp 13007 89
all 13008
imp 13009 89
imp 13010 4079
imp 13011 89
imp 13012 89
imp 12939 13013
imp 13014 89
imp 13015 89
all 13016
imp 13017 89
imp 13018 89
all 13019
imp 13020 89
imp 12925 13021
imp 3681 3583
all 13023
imp 13024 89
imp 1718 13025
imp 13026 89
imp 13027 89
imp 266 13028
imp 13029 89
imp 13030 89
all 13031
imp 13032 89
imp 13033 89
all 13034
imp 13035 89
= 10064 291
imp 13037 89
all 13038
imp 13039 89
imp 13040 296
= 298 394
imp 13042 89
all 13043
imp 13044 89
= 303 320
= 184 3081
imp 13047 89
all 13048
imp 13049 89
imp 13050 359
all 13051
all 13052
s 600
= 364 13054
imp 13055 89
all 13056
imp 13057 89
* 1 13054
+ 13059 278
= 17 13060
imp 13061 89
all 13062
imp 13063 89
imp 13064 89
imp 13058 13065
imp 13066 89
imp 13067 89
imp 13053 13068
imp 13069 89
imp 13070 89
imp 319 13071
imp 13072 89
imp 13073 89
all 13074
imp 13075 89
imp 13076 89
all 13077
imp 13078 89
imp 13079 477
imp 13080 89
imp 13081 89
imp 13046 13082
imp 13083 89
imp 13084 89
all 13085
imp 13086 89
imp 13087 89
all 13088
imp 13089 89
imp 13090 89
all 13091
imp 13092 89
imp 13093 89
all 13094
imp 13095 89
imp 13045 13096
imp 13097 89
imp 13041 13098
imp 13099 89
imp 13100 6795
imp 13101 89
imp 13102 89
all 13103
imp 13104 89
imp 13105 89
all 13106
imp 13107 89
imp 13108 89
all 13109
imp 13110 89
imp 13111 730
imp 13112 89
imp 13113 89
imp 287 13114
imp 13115 89
imp 13116 89
all 13117
imp 13118 89
imp 13119 89
all 13120
imp 13121 89
imp 2641 13122
all 13123
imp 13124 89
imp 3707 13125
imp 13126 89
imp 13127 89
imp 266 13128
imp 13129 89
imp 13130 89
all 13131
imp 13132 89
imp 13133 89
all 13134
imp 13135 89
= 290 539
imp 13137 89
all 13138
imp 13139 89
imp 13140 296
= 3887 288
imp 13142 89
all 13143
imp 13144 89
= 3892 304
imp 393 3954
imp 13147 89
imp 13148 89
imp 13146 13149
imp 13150 89
imp 13151 89
all 13152
imp 13153 89
imp 13154 89
all 13155
imp 13156 89
imp 13157 89
all 13158
imp 13159 89
imp 13160 89
all 13161
imp 13162 89
imp 13145 13163
imp 13164 89
imp 13141 13165
imp 13166 89
imp 13167 11989
imp 13168 89
imp 13169 89
all 13170
imp 13171 89
imp 13172 89
all 13173
imp 13174 89
imp 13175 89
all 13176
imp 13177 89
imp 13178 4079
imp 13179 89
imp 13180 89
imp 13136 13181
imp 13182 89
imp 13183 89
all 13184
imp 13185 89
imp 13186 89
all 13187
imp 13188 89
imp 13036 13189
all 13190
spec 12139 5 12140
spec 13191 0 13192
spec 13022 1 13193
mp 6261 13194 6746
= 127 1
= 18 1
= 10973 1
imp 13010 206
imp 2390 632
all 13200
all 13201
all 13202
all 13203
all 13204
imp 13205 4239
imp 13206 89
imp 13207 89
imp 266 13208
imp 13209 89
imp 13210 89
imp 513 13211
imp 13212 89
imp 13213 89
all 13214
imp 13215 89
imp 13216 89
all 13217
imp 13218 89
imp 13219 89
all 13220
imp 13221 89
imp 13222 89
all 13223
imp 13224 89
imp 13225 3517
imp 13226 89
imp 13227 89
imp 5187 13228
imp 13229 89
imp 13230 89
all 13231
imp 13232 89
imp 13233 89
all 13234
imp 13235 89
imp 13236 89
all 13237
imp 13238 89
imp 13239 206
all 13240
spec 6246 142 6746
spec 13241 127 13242
spec 13199 1 13243
mp 12901 13244 6746
subst 10974 1 0 13245 11035
subst 13198 12172 0 12174 13246
= 18 13
imp 1691 12928
imp 13249 89
imp 13250 89
imp 266 13251
imp 13252 89
imp 13253 89
all 13254
imp 13255 89
imp 13256 89
all 13257
imp 13258 89
imp 13259 206
imp 5047 6795
imp 13261 89
imp 13262 89
all 13263
imp 13264 89
imp 13265 89
all 13266
imp 13267 89
imp 13268 89
all 13269
imp 13270 89
imp 13271 730
imp 13272 89
imp 13273 89
imp 287 13274
imp 13275 89
imp 13276 89
all 13277
imp 13278 89
imp 13279 89
all 13280
imp 13281 89
imp 270 13282
all 13283
imp 13284 89
imp 1691 13285
imp 13286 89
imp 13287 89
imp 266 13288
imp 13289 89
imp 13290 89
all 13291
imp 13292 89
imp 13293 89
all 13294
imp 13295 89
imp 13296 206
all 13297
spec 6228 142 6746
spec 13298 127 13299
spec 13260 5 13300
mp 12830 13301 6746
refl 8
law 13303
subst 13248 5 0 13302 13304
subst 13197 2 0 13247 13305
subst 13196 8 0 13306 6746
intro 13307
mp 12902 6746 11154
intro 13309
dne 13310
mp 4078 13308 13311
intro 13312
mp 12901 6746 6746
intro 13314
intro 13315
mp 12902 6746 13316
intro 13317
dne 13318
mp 12901 13313 13319
intro 13320
mp 12903 6746 6746
intro 13322
intro 13323
mp 12905 6746 13324
intro 13325
dne 13326
mp 12903 13321 13327
intro 13328
mp 12830 6746 6746
intro 13330
intro 13331
mp 12905 6746 13332
intro 13333
dne 13334
mp 12830 13329 13335
intro 13336
mp 12906 13337 6746
mp 296 6746 13338
intro 13339
gen 13340
mp 12908 6746 13341
intro 13342
dne 13343
mp 1823 6746 13344
intro 13345
gen 13346
mp 12911 13195 13347
intro 13348
dne 13349
intro 13350
gen 13351
gen 13352
gen 13353
mp 6265 12816 13354
intro 13355
= 142 1
= 163 1
= 252 1
* 51 0
mul0 51
law 13361
= 252 55
imp 2390 4764
all 13364
all 13365
all 13366
all 13367
all 13368
= 1503 500
imp 13370 89
all 13371
imp 13372 89
+ 505 539
= 142 13374
imp 13375 89
all 13376
imp 13377 89
imp 13378 89
imp 13373 13379
imp 13380 89
imp 13381 4236
imp 13382 89
imp 13383 89
imp 13369 13384
imp 13385 89
imp 13386 89
imp 266 13387
imp 13388 89
imp 13389 89
imp 513 13390
imp 13391 89
imp 13392 89
all 13393
imp 13394 89
imp 13395 89
all 13396
imp 13397 89
imp 13398 89
all 13399
imp 13400 89
imp 13401 89
all 13402
imp 13403 89
= 17 51
imp 13405 207
imp 13406 89
imp 13404 13407
imp 12887 4262
all 13409
+ 593 4171
+ 13411 3726
= 13412 3993
imp 13413 89
all 13414
imp 13415 89
imp 13416 89
all 13417
imp 13418 89
+ 4184 612
+ 13420 3726
= 13421 4002
imp 13422 89
all 13423
imp 13424 89
imp 13425 89
all 13426
imp 13427 89
imp 13428 89
imp 13419 13429
imp 13430 89
imp 13431 89
imp 3990 13432
imp 13433 89
imp 579 13434
imp 564 13435
imp 548 13436
imp 532 13437
imp 2390 13438
all 13439
all 13440
all 13441
all 13442
all 13443
imp 13444 4239
imp 13445 89
imp 13446 89
imp 266 13447
imp 13448 89
imp 13449 89
imp 513 13450
imp 13451 89
imp 13452 89
all 13453
imp 13454 89
imp 13455 89
all 13456
imp 13457 89
imp 13458 89
all 13459
imp 13460 89
imp 13461 89
all 13462
imp 13463 89
imp 13464 4262
all 13465
all 13466
+ 4172 600
= 13468 603
imp 13469 89
all 13470
imp 13471 89
imp 13472 89
all 13473
imp 13474 89
+ 4186 600
= 13476 615
imp 13477 89
all 13478
imp 13479 89
imp 13480 89
all 13481
imp 13482 89
imp 13483 89
imp 13475 13484
imp 13485 89
imp 13486 89
imp 592 13487
imp 13488 89
imp 579 13489
imp 564 13490
imp 548 13491
imp 532 13492
imp 2390 13493
all 13494
all 13495
all 13496
all 13497
all 13498
imp 13499 4239
imp 13500 89
imp 13501 89
imp 266 13502
imp 13503 89
imp 13504 89
imp 513 13505
imp 13506 89
imp 13507 89
all 13508
imp 13509 89
imp 13510 89
all 13511
imp 13512 89
imp 13513 89
all 13514
imp 13515 89
imp 13516 89
all 13517
imp 13518 89
imp 13519 4262
all 13520
all 13521
all 13522
spec 4267 363 6746
spec 13523 0 13524
spec 13467 51 13525
spec 13410 5 13526
spec 13408 1 13527
mp 5249 13528 6746
mp 206 6746 6746
intro 13530
intro 13531
mp 4261 13529 13532
intro 13533
dne 13534
refl 55
law 13536
subst 13363 1 0 13535 13537
subst 13359 13360 0 13362 13538
= 163 64
imp 2390 1593
imp 1865 1653
imp 13542 89
imp 13543 89
imp 5163 13544
imp 13545 89
imp 13546 89
all 13547
imp 13548 89
imp 13549 89
all 13550
imp 13551 89
imp 13552 89
all 13553
imp 13554 89
imp 13555 89
all 13556
imp 13557 89
imp 5162 13558
imp 13559 89
imp 13541 13560
imp 13561 89
= 639 0
imp 13563 89
all 13564
imp 13565 89
imp 13566 5390
= 2 291
imp 13568 89
all 13569
imp 13570 89
= 1595 288
= 364 406
imp 13573 89
all 13574
imp 13575 89
+ 411 278
= 17 13577
imp 13578 89
all 13579
imp 13580 89
imp 13581 89
imp 13576 13582
imp 13583 89
imp 13584 89
imp 401 13585
imp 13586 89
imp 13587 89
imp 319 13588
imp 13589 89
imp 13590 89
all 13591
imp 13592 89
imp 13593 89
all 13594
imp 13595 89
* 59 539
= 13597 17
imp 13598 89
imp 468 13599
imp 13600 89
imp 13601 89
imp 1644 13602
imp 13603 89
imp 13604 89
imp 13596 13605
imp 13606 89
imp 13607 89
imp 13572 13608
imp 13609 89
imp 13610 89
all 13611
imp 13612 89
imp 13613 89
all 13614
imp 13615 89
imp 13616 89
all 13617
imp 13618 89
imp 13619 89
all 13620
imp 13621 89
imp 13571 13622
imp 13623 89
imp 13567 13624
imp 13625 89
imp 13566 206
imp 1644 1976
imp 13628 89
imp 13629 89
imp 13596 13630
imp 13631 89
imp 13632 89
imp 13572 13633
imp 13634 89
imp 13635 89
all 13636
imp 13637 89
imp 13638 89
all 13639
imp 13640 89
imp 13641 89
all 13642
imp 13643 89
imp 13644 89
all 13645
imp 13646 89
imp 13571 13647
imp 13648 89
imp 13627 13649
imp 13650 89
imp 13651 13196
imp 13626 13652
imp 12834 1823
imp 1644 1902
imp 13655 89
imp 13656 89
imp 1550 13657
imp 13658 89
imp 13659 89
imp 12840 13660
imp 13661 89
imp 13662 89
all 13663
imp 13664 89
imp 13665 89
all 13666
imp 13667 89
imp 13668 89
all 13669
imp 13670 89
imp 13671 89
all 13672
imp 13673 89
imp 12839 13674
imp 13675 89
imp 13654 13676
imp 13677 89
imp 12834 206
imp 1550 13630
imp 13680 89
imp 13681 89
imp 12840 13682
imp 13683 89
imp 13684 89
all 13685
imp 13686 89
imp 13687 89
all 13688
imp 13689 89
imp 13690 89
all 13691
imp 13692 89
imp 13693 89
all 13694
imp 13695 89
imp 12839 13696
imp 13697 89
imp 13679 13698
imp 13699 89
imp 13700 119
imp 13678 13701
all 13702
= 2746 127
imp 13704 89
all 13705
imp 13706 89
imp 13707 1823
= 128 432
imp 13709 89
all 13710
imp 13711 89
= 2128 1442
imp 3927 2167
imp 13714 89
imp 13715 89
imp 13713 13716
imp 13717 89
imp 13718 89
all 13719
imp 13720 89
imp 13721 89
all 13722
imp 13723 89
imp 13724 89
all 13725
imp 13726 89
imp 13727 89
all 13728
imp 13729 89
imp 13712 13730
imp 13731 89
imp 13708 13732
imp 13733 89
imp 13707 206
imp 3927 2192
imp 13736 89
imp 13737 89
imp 13713 13738
imp 13739 89
imp 13740 89
all 13741
imp 13742 89
imp 13743 89
all 13744
imp 13745 89
imp 13746 89
all 13747
imp 13748 89
imp 13749 89
all 13750
imp 13751 89
imp 13712 13752
imp 13753 89
imp 13735 13754
imp 13755 89
imp 13756 119
imp 13734 13757
all 13758
all 13759
spec 2218 142 6746
spec 13760 0 13761
spec 13703 17 13762
spec 13653 51 13763
mp 5187 13764 6746
spec 1674 142 6746
mp 13562 13765 13766
refl 70
law 13768
subst 13540 17 51 13767 13769
subst 13358 55 0 13539 13770
subst 13357 70 0 13771 6746
intro 13772
mp 6230 6746 12759
intro 13774
dne 13775
mp 3516 13773 13776
intro 13777
mp 5249 6746 6746
intro 13779
intro 13780
mp 6230 6746 13781
intro 13782
dne 13783
mp 5249 13778 13784
intro 13785
mp 6231 6746 6746
intro 13787
intro 13788
mp 6233 6746 13789
intro 13790
dne 13791
mp 6231 13786 13792
intro 13793
mp 5187 6746 6746
intro 13795
intro 13796
mp 6233 6746 13797
intro 13798
dne 13799
mp 5187 13794 13800
intro 13801
mp 6234 13802 6746
mp 5390 6746 13803
intro 13804
gen 13805
mp 6236 6746 13806
intro 13807
dne 13808
mp 296 6746 13809
intro 13810
gen 13811
mp 6239 6746 13812
intro 13813
dne 13814
mp 1823 6746 13815
intro 13816
gen 13817
mp 6242 6746 13818
intro 13819
dne 13820
intro 13821
gen 13822
gen 13823
gen 13824
mp 6247 13356 13825
intro 13826
* 51 17
s 13828
= 403 13829
imp 13830 89
all 13831
imp 13832 89
* 1 13829
+ 13834 142
= 127 13835
imp 13836 89
all 13837
imp 13838 89
imp 13839 89
imp 13833 13840
imp 13841 89
= 7 13829
imp 13843 89
all 13844
imp 13845 89
+ 13834 5
= 127 13847
imp 13848 89
all 13849
imp 13850 89
imp 13851 89
imp 13846 13852
imp 13853 89
imp 13854 13196
imp 13842 13855
= 184 500
imp 13857 89
all 13858
imp 13859 89
+ 505 17
= 142 13861
imp 13862 89
all 13863
imp 13864 89
imp 13865 89
imp 13860 13866
imp 13867 89
= 7 500
imp 13869 89
all 13870
imp 13871 89
+ 505 5
= 142 13873
imp 13874 89
all 13875
imp 13876 89
imp 13877 89
imp 13872 13878
imp 13879 89
imp 13880 119
imp 13868 13881
all 13882
= 291 280
imp 13884 89
all 13885
imp 13886 89
imp 13887 89
imp 277 13888
imp 13889 89
= 291 1242
imp 13891 89
all 13892
imp 13893 89
imp 13894 89
imp 1241 13895
imp 13896 89
imp 13897 119
imp 13890 13898
all 13899
all 13900
all 13901
spec 1255 5 6746
spec 13902 1 13903
spec 1253 0 13904
spec 13883 17 13905
spec 13856 0 13906
mp 1691 13907 6746
mp 266 13908 6746
intro 13909
mp 6213 6746 6746
intro 13911
intro 13912
mp 6215 6746 13913
intro 13914
dne 13915
mp 6213 13910 13916
intro 13917
mp 1691 6746 6746
intro 13919
intro 13920
mp 6215 6746 13921
intro 13922
dne 13923
mp 1691 13918 13924
intro 13925
mp 6216 6746 6746
intro 13927
intro 13928
mp 6218 6746 13929
intro 13930
dne 13931
mp 6216 13926 13932
intro 13933
mp 266 6746 6746
intro 13935
intro 13936
mp 6218 6746 13937
intro 13938
dne 13939
mp 266 13934 13940
intro 13941
mp 6219 13942 6746
mp 296 6746 13943
intro 13944
gen 13945
mp 6221 6746 13946
intro 13947
dne 13948
mp 1823 6746 13949
intro 13950
gen 13951
mp 6224 6746 13952
intro 13953
dne 13954
intro 13955
gen 13956
gen 13957
gen 13958
mp 6229 13827 13959
intro 13960
= 142 17
= 278 127
= 291 1
spec 56 127 6746
= 5 142
imp 2482 89
imp 13966 13967
= 290 4772
imp 13969 89
all 13970
imp 13971 89
+ 4777 288
= 142 13973
imp 13974 89
all 13975
imp 13976 89
imp 13977 89
imp 13972 13978
imp 13979 89
= 2746 2017
imp 13981 89
all 13982
imp 13983 89
+ 2022 432
= 17 13985
imp 13986 89
all 13987
imp 13988 89
imp 13989 89
imp 13984 13990
imp 13991 89
imp 13992 89
imp 13980 13993
imp 13994 89
imp 13995 89
imp 4770 13996
imp 13997 89
imp 13998 89
imp 266 13999
imp 14000 89
imp 14001 89
imp 513 14002
imp 14003 89
imp 14004 89
all 14005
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
imp 11831 3253
all 14017
all 14018
all 14019
all 14020
all 14021
= 1503 11839
imp 14023 89
all 14024
imp 14025 89
+ 11844 539
= 142 14027
imp 14028 89
all 14029
imp 14030 89
imp 14031 89
imp 14026 14032
imp 14033 89
= 639 5824
imp 14035 89
all 14036
imp 14037 89
+ 5829 291
= 17 14039
imp 14040 89
all 14041
imp 14042 89
imp 14043 89
imp 14038 14044
imp 14045 89
imp 14046 89
imp 14034 14047
imp 14048 89
imp 14049 89
imp 14022 14050
imp 14051 89
imp 14052 89
imp 266 14053
imp 14054 89
imp 14055 89
imp 513 14056
imp 14057 89
imp 14058 89
all 14059
imp 14060 89
imp 14061 89
all 14062
imp 14063 89
imp 14064 89
all 14065
imp 14066 89
imp 14067 89
all 14068
imp 14069 89
= 4982 11839
imp 14071 89
all 14072
imp 14073 89
+ 11844 640
= 142 14075
imp 14076 89
all 14077
imp 14078 89
imp 14079 89
imp 14074 14080
imp 14081 89
imp 14082 5838
imp 14083 89
imp 14084 89
imp 14022 14085
imp 14086 89
imp 14087 89
imp 266 14088
imp 14089 89
imp 14090 89
imp 513 14091
imp 14092 89
imp 14093 89
all 14094
imp 14095 89
imp 14096 89
all 14097
imp 14098 89
imp 14099 89
all 14100
imp 14101 89
imp 14102 89
all 14103
imp 14104 89
= 17 278
imp 14106 202
imp 14107 89
imp 14105 14108
imp 14070 14109
= 2746 8490
imp 14111 89
all 14112
imp 14113 89
+ 8495 432
= 142 14115
imp 14116 89
all 14117
imp 14118 89
imp 14119 89
imp 14114 14120
imp 14121 89
= 1503 4646
imp 14123 89
all 14124
imp 14125 89
+ 4651 539
= 17 14127
imp 14128 89
all 14129
imp 14130 89
imp 14131 89
imp 14126 14132
imp 14133 89
imp 14134 89
imp 14122 14135
imp 14136 89
imp 14137 89
imp 9950 14138
imp 14139 89
imp 14140 89
imp 266 14141
imp 14142 89
imp 14143 89
imp 513 14144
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
= 639 8490
imp 14159 89
all 14160
imp 14161 89
+ 8495 291
= 142 14163
imp 14164 89
all 14165
imp 14166 89
imp 14167 89
imp 14162 14168
imp 14169 89
imp 14170 4660
imp 14171 89
imp 14172 89
imp 9950 14173
imp 14174 89
imp 14175 89
imp 266 14176
imp 14177 89
imp 14178 89
imp 513 14179
imp 14180 89
imp 14181 89
all 14182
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
imp 14193 2599
imp 14158 14194
all 14195
= 290 8744
imp 14197 89
all 14198
imp 14199 89
+ 8749 288
= 142 14201
imp 14202 89
all 14203
imp 14204 89
imp 14205 89
imp 14200 14206
imp 14207 89
= 1503 8759
imp 14209 89
all 14210
imp 14211 89
+ 8764 539
= 17 14213
imp 14214 89
all 14215
imp 14216 89
imp 14217 89
imp 14212 14218
imp 14219 89
imp 14220 89
imp 14208 14221
imp 14222 89
imp 14223 89
imp 10020 14224
imp 14225 89
imp 14226 89
imp 266 14227
imp 14228 89
imp 14229 89
imp 513 14230
imp 14231 89
imp 14232 89
all 14233
imp 14234 89
imp 14235 89
all 14236
imp 14237 89
imp 14238 89
all 14239
imp 14240 89
imp 14241 89
all 14242
imp 14243 89
= 639 8744
imp 14245 89
all 14246
imp 14247 89
+ 8749 291
= 142 14249
imp 14250 89
all 14251
imp 14252 89
imp 14253 89
imp 14248 14254
imp 14255 89
imp 14256 8773
imp 14257 89
imp 14258 89
imp 10020 14259
imp 14260 89
imp 14261 89
imp 266 14262
imp 14263 89
imp 14264 89
imp 513 14265
imp 14266 89
imp 14267 89
all 14268
imp 14269 89
imp 14270 89
all 14271
imp 14272 89
imp 14273 89
all 14274
imp 14275 89
imp 14276 89
all 14277
imp 14278 89
= 142 5
imp 14280 2597
imp 14281 89
imp 14279 14282
imp 14244 14283
all 14284
all 14285
= 2746 8941
imp 14287 89
all 14288
imp 14289 89
+ 8946 432
= 142 14291
imp 14292 89
all 14293
imp 14294 89
imp 14295 89
imp 14290 14296
imp 14297 89
= 1503 8956
imp 14299 89
all 14300
imp 14301 89
+ 8961 539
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
imp 10186 14314
imp 14315 89
imp 14316 89
imp 266 14317
imp 14318 89
imp 14319 89
imp 513 14320
imp 14321 89
imp 14322 89
all 14323
imp 14324 89
imp 14325 89
all 14326
imp 14327 89
imp 14328 89
all 14329
imp 14330 89
imp 14331 89
all 14332
imp 14333 89
imp 10206 2599
imp 14334 14335
all 14336
all 14337
all 14338
imp 2693 3444
all 14340
all 14341
all 14342
all 14343
all 14344
imp 14345 2777
imp 14346 89
imp 14347 89
imp 266 14348
imp 14349 89
imp 14350 89
imp 513 14351
imp 14352 89
imp 14353 89
all 14354
imp 14355 89
imp 14356 89
all 14357
imp 14358 89
imp 14359 89
all 14360
imp 14361 89
imp 14362 89
all 14363
imp 14364 89
imp 14345 4348
imp 14366 89
imp 14367 89
imp 266 14368
imp 14369 89
imp 14370 89
imp 513 14371
imp 14372 89
imp 14373 89
all 14374
imp 14375 89
imp 14376 89
all 14377
imp 14378 89
imp 14379 89
all 14380
imp 14381 89
imp 14382 89
all 14383
imp 14384 89
imp 14385 2599
imp 14365 14386
all 14387
all 14388
all 14389
all 14390
+ 593 2704
+ 14392 3096
= 14393 3099
imp 14394 89
all 14395
imp 14396 89
imp 14397 89
all 14398
imp 14399 89
+ 2718 612
+ 14401 3096
= 14402 3108
imp 14403 89
all 14404
imp 14405 89
imp 14406 89
all 14407
imp 14408 89
imp 14409 89
imp 14400 14410
imp 14411 89
imp 14412 89
imp 3093 14413
imp 14414 89
imp 579 14415
imp 564 14416
imp 548 14417
imp 532 14418
imp 2693 14419
all 14420
all 14421
all 14422
all 14423
all 14424
imp 14425 2777
imp 14426 89
imp 14427 89
imp 266 14428
imp 14429 89
imp 14430 89
imp 513 14431
imp 14432 89
imp 14433 89
all 14434
imp 14435 89
imp 14436 89
all 14437
imp 14438 89
imp 14439 89
all 14440
imp 14441 89
imp 14442 89
all 14443
imp 14444 89
imp 14425 4348
imp 14446 89
imp 14447 89
imp 266 14448
imp 14449 89
imp 14450 89
imp 513 14451
imp 14452 89
imp 14453 89
all 14454
imp 14455 89
imp 14456 89
all 14457
imp 14458 89
imp 14459 89
all 14460
imp 14461 89
imp 14462 89
all 14463
imp 14464 89
imp 14465 2599
imp 14445 14466
all 14467
all 14468
all 14469
all 14470
all 14471
+ 2705 3787
= 14473 3790
imp 14474 89
all 14475
imp 14476 89
imp 14477 89
all 14478
imp 14479 89
+ 2720 3787
= 14481 3799
imp 14482 89
all 14483
imp 14484 89
imp 14485 89
all 14486
imp 14487 89
imp 14488 89
imp 14480 14489
imp 14490 89
imp 14491 89
imp 3784 14492
imp 14493 89
imp 579 14494
imp 564 14495
imp 548 14496
imp 532 14497
imp 2693 14498
all 14499
all 14500
all 14501
all 14502
all 14503
imp 14504 2777
imp 14505 89
imp 14506 89
imp 266 14507
imp 14508 89
imp 14509 89
imp 513 14510
imp 14511 89
imp 14512 89
all 14513
imp 14514 89
imp 14515 89
all 14516
imp 14517 89
imp 14518 89
all 14519
imp 14520 89
imp 14521 89
all 14522
imp 14523 89
imp 14504 4348
imp 14525 89
imp 14526 89
imp 266 14527
imp 14528 89
imp 14529 89
imp 513 14530
imp 14531 89
imp 14532 89
all 14533
imp 14534 89
imp 14535 89
all 14536
imp 14537 89
imp 14538 89
all 14539
imp 14540 89
imp 14541 89
all 14542
imp 14543 89
imp 14544 2599
imp 14524 14545
all 14546
all 14547
all 14548
all 14549
all 14550
all 14551
spec 4623 441 6746
spec 14552 0 14553
spec 14472 51 14554
spec 14391 441 14555
spec 14339 5 14556
spec 14286 1 14557
spec 14196 142 14558
spec 14110 127 14559
mp 4808 14560 6746
mp 14016 14561 6746
mp 2482 6746 6746
intro 14563
intro 14564
mp 13968 14562 14565
intro 14566
dne 14567
subst 13363 1 127 14568 13537
subst 13359 499 127 13965 14569
= 11523 769
imp 14571 89
all 14572
imp 14573 89
imp 14574 206
= 2746 769
imp 14576 89
all 14577
imp 14578 89
= 11764 1838
imp 11803 1976
imp 14581 89
imp 14582 89
imp 11547 14583
imp 14584 89
imp 14585 89
imp 14580 14586
imp 14587 89
imp 14588 89
all 14589
imp 14590 89
imp 14591 89
all 14592
imp 14593 89
imp 14594 89
all 14595
imp 14596 89
imp 14597 89
all 14598
imp 14599 89
imp 14579 14600
imp 14601 89
imp 14575 14602
imp 14603 89
imp 14604 1704
spec 4161 441 6746
spec 14605 17 14606
mp 4719 14607 6746
subst 13540 17 51 14608 13769
subst 13358 55 127 14570 14609
subst 13964 70 127 14610 6746
intro 14611
mp 6165 6746 6746
intro 14613
intro 14614
mp 6167 6746 14615
intro 14616
dne 14617
mp 6165 14612 14618
intro 14619
mp 4808 6746 6746
intro 14621
intro 14622
mp 6167 6746 14623
intro 14624
dne 14625
mp 4808 14620 14626
intro 14627
mp 6168 6746 6746
intro 14629
intro 14630
mp 6170 6746 14631
intro 14632
dne 14633
mp 6168 14628 14634
intro 14635
mp 4719 6746 6746
intro 14637
intro 14638
mp 6170 6746 14639
intro 14640
dne 14641
mp 4719 14636 14642
intro 14643
mp 6171 14644 6746
mp 13963 6746 14645
intro 14646
gen 14647
mp 6173 6746 14648
intro 14649
dne 14650
mp 13962 6746 14651
intro 14652
gen 14653
mp 6176 6746 14654
intro 14655
dne 14656
mp 2595 6746 14657
intro 14658
gen 14659
mp 6179 6746 14660
intro 14661
dne 14662
intro 14663
intro 14664
gen 14665
gen 14666
gen 14667
gen 14668
mp 6186 13961 14669
intro 14670
imp 2801 13122
all 14672
imp 14673 89
imp 819 14674
imp 14675 89
imp 14676 89
imp 266 14677
imp 14678 89
imp 14679 89
all 14680
imp 14681 89
imp 14682 89
all 14683
imp 14684 89
= 290 432
imp 14686 89
all 14687
imp 14688 89
imp 14689 296
+ 432 1
= 14691 288
imp 14692 89
all 14693
imp 14694 89
+ 1442 127
= 14696 304
= 403 3902
imp 14698 89
all 14699
imp 14700 89
+ 3907 142
= 17 14702
imp 14703 89
all 14704
imp 14705 89
imp 14706 89
imp 14701 14707
imp 14708 89
imp 14709 89
imp 3900 14710
imp 14711 89
imp 14712 89
imp 319 14713
imp 14714 89
imp 14715 89
all 14716
imp 14717 89
imp 14718 89
all 14719
imp 14720 89
imp 14721 474
imp 14722 89
imp 14723 89
imp 393 14724
imp 14725 89
imp 14726 89
imp 14697 14727
imp 14728 89
imp 14729 89
all 14730
imp 14731 89
imp 14732 89
all 14733
imp 14734 89
imp 14735 89
all 14736
imp 14737 89
imp 14738 89
all 14739
imp 14740 89
imp 14695 14741
imp 14742 89
imp 14690 14743
imp 14744 89
= 364 320
imp 14746 89
all 14747
imp 14748 89
imp 14749 632
all 14750
all 14751
all 14752
all 14753
all 14754
* 404 127
s 14756
= 639 14757
imp 14758 89
all 14759
imp 14760 89
* 1 14757
+ 14762 291
= 142 14763
imp 14764 89
all 14765
imp 14766 89
imp 14767 89
imp 14761 14768
imp 14769 89
imp 14770 13585
imp 14771 89
imp 14772 89
imp 14755 14773
imp 14774 89
imp 14775 89
imp 266 14776
imp 14777 89
imp 14778 89
imp 513 14779
imp 14780 89
imp 14781 89
all 14782
imp 14783 89
imp 14784 89
all 14785
imp 14786 89
imp 14787 89
all 14788
imp 14789 89
imp 14790 89
all 14791
imp 14792 89
imp 14793 3517
imp 14794 89
imp 14795 89
imp 14745 14796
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
imp 14807 7367
imp 14808 89
imp 14809 89
imp 14685 14810
imp 14811 89
imp 14812 89
all 14813
imp 14814 89
imp 14815 89
all 14816
imp 14817 89
= 10215 291
imp 14819 89
all 14820
imp 14821 89
imp 14822 296
= 298 365
imp 14824 89
all 14825
imp 14826 89
= 303 2706
= 184 3094
imp 14829 89
all 14830
imp 14831 89
imp 14832 359
all 14833
all 14834
s 5059
= 364 14836
imp 14837 89
all 14838
imp 14839 89
* 1 14836
+ 14841 278
= 17 14842
imp 14843 89
all 14844
imp 14845 89
imp 14846 89
imp 14840 14847
imp 14848 89
imp 14849 89
imp 14835 14850
imp 14851 89
imp 14852 89
imp 319 14853
imp 14854 89
imp 14855 89
all 14856
imp 14857 89
imp 14858 89
all 14859
imp 14860 89
imp 14861 477
imp 14862 89
imp 14863 89
imp 14828 14864
imp 14865 89
imp 14866 89
all 14867
imp 14868 89
imp 14869 89
all 14870
imp 14871 89
imp 14872 89
all 14873
imp 14874 89
imp 14875 89
all 14876
imp 14877 89
imp 14827 14878
imp 14879 89
imp 14823 14880
imp 14881 89
imp 14882 6900
imp 14883 89
imp 14884 89
all 14885
imp 14886 89
imp 14887 89
all 14888
imp 14889 89
imp 14890 89
all 14891
imp 14892 89
imp 14893 730
imp 14894 89
imp 14895 89
imp 287 14896
imp 14897 89
imp 14898 89
all 14899
imp 14900 89
imp 14901 89
all 14902
imp 14903 89
imp 4549 14904
all 14905
imp 14906 89
imp 1488 14907
imp 14908 89
imp 14909 89
imp 266 14910
imp 14911 89
imp 14912 89
all 14913
imp 14914 89
imp 14915 89
all 14916
imp 14917 89
= 4982 288
imp 14919 89
all 14920
imp 14921 89
imp 14922 296
+ 288 1
= 14924 640
imp 14925 89
all 14926
imp 14927 89
+ 304 127
= 14929 1522
= 403 368
imp 14931 89
all 14932
imp 14933 89
+ 373 142
= 17 14935
imp 14936 89
all 14937
imp 14938 89
imp 14939 89
imp 14934 14940
imp 14941 89
imp 14942 89
imp 362 14943
imp 14944 89
imp 14945 89
imp 319 14946
imp 14947 89
imp 14948 89
all 14949
imp 14950 89
imp 14951 89
all 14952
imp 14953 89
imp 14954 474
imp 14955 89
imp 14956 89
imp 5026 14957
imp 14958 89
imp 14959 89
imp 14930 14960
imp 14961 89
imp 14962 89
all 14963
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
imp 14928 14974
imp 14975 89
imp 14923 14976
imp 14977 89
= 364 2706
imp 14979 89
all 14980
imp 14981 89
imp 14982 5088
all 14983
all 14984
all 14985
all 14986
all 14987
* 1523 127
s 14989
= 639 14990
imp 14991 89
all 14992
imp 14993 89
* 1 14990
+ 14995 291
= 142 14996
imp 14997 89
all 14998
imp 14999 89
imp 15000 89
imp 14994 15001
imp 15002 89
imp 15003 1539
imp 15004 89
imp 15005 89
imp 14988 15006
imp 15007 89
imp 15008 89
imp 266 15009
imp 15010 89
imp 15011 89
imp 513 15012
imp 15013 89
imp 15014 89
all 15015
imp 15016 89
imp 15017 89
all 15018
imp 15019 89
imp 15020 89
all 15021
imp 15022 89
imp 15023 89
all 15024
imp 15025 89
imp 15026 3517
imp 15027 89
imp 15028 89
imp 14978 15029
imp 15030 89
imp 15031 89
all 15032
imp 15033 89
imp 15034 89
all 15035
imp 15036 89
imp 15037 89
all 15038
imp 15039 89
= 142 8
imp 15041 89
imp 15040 15042
imp 15043 89
imp 15044 89
imp 14918 15045
imp 15046 89
imp 15047 89
all 15048
imp 15049 89
imp 15050 89
all 15051
imp 15052 89
* 441 127
s 15054
= 184 15055
imp 15056 89
all 15057
imp 15058 89
* 1 15055
+ 15060 17
= 142 15061
imp 15062 89
all 15063
imp 15064 89
imp 15065 89
imp 15059 15066
imp 15067 89
* 5802 127
s 15069
= 713 15070
imp 15071 89
all 15072
imp 15073 89
* 1 15070
+ 15075 18
= 142 15076
imp 15077 89
all 15078
imp 15079 89
imp 15080 89
imp 15074 15081
imp 15082 89
imp 15083 89
imp 15040 15084
imp 15085 89
imp 15086 89
imp 15068 15087
imp 15088 89
imp 15089 89
all 15090
imp 15091 89
imp 15092 89
all 15093
= 403 402
imp 15095 89
all 15096
imp 15097 89
spec 6082 127 6746
spec 107 271 6746
mp 15098 15099 15100
= 7 640
imp 15102 89
all 15103
imp 15104 89
+ 4720 1
= 15106 291
imp 15107 89
all 15108
imp 15109 89
imp 15110 296
= 298 2702
imp 15112 89
all 15113
imp 15114 89
= 303 580
= 184 3785
imp 15117 89
all 15118
imp 15119 89
imp 15120 359
all 15121
all 15122
s 3415
= 364 15124
imp 15125 89
all 15126
imp 15127 89
* 1 15124
+ 15129 278
= 17 15130
imp 15131 89
all 15132
imp 15133 89
imp 15134 89
imp 15128 15135
imp 15136 89
imp 15137 89
imp 15123 15138
imp 15139 89
imp 15140 89
imp 319 15141
imp 15142 89
imp 15143 89
all 15144
imp 15145 89
imp 15146 89
all 15147
imp 15148 89
imp 15149 477
imp 15150 89
imp 15151 89
imp 15116 15152
imp 15153 89
imp 15154 89
all 15155
imp 15156 89
imp 15157 89
all 15158
imp 15159 89
imp 15160 89
all 15161
imp 15162 89
imp 15163 89
all 15164
imp 15165 89
imp 15115 15166
imp 15167 89
imp 15111 15168
imp 15169 89
imp 15170 7011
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
imp 15181 730
imp 15182 89
imp 15183 89
imp 287 15184
imp 15185 89
imp 15186 89
all 15187
imp 15188 89
imp 15189 89
all 15190
imp 15191 89
imp 15105 15192
all 15193
imp 15194 89
imp 2152 15195
imp 15196 89
imp 15197 89
imp 266 15198
imp 15199 89
imp 15200 89
all 15201
imp 15202 89
imp 15203 89
all 15204
imp 15205 89
= 3336 640
imp 15207 89
all 15208
imp 15209 89
imp 15210 296
+ 640 1
= 15212 1442
imp 15213 89
all 15214
imp 15215 89
+ 1522 127
= 15217 394
= 403 5001
imp 15219 89
all 15220
imp 15221 89
+ 5006 142
= 17 15223
imp 15224 89
all 15225
imp 15226 89
imp 15227 89
imp 15222 15228
imp 15229 89
imp 15230 89
imp 4999 15231
imp 15232 89
imp 15233 89
imp 319 15234
imp 15235 89
imp 15236 89
all 15237
imp 15238 89
imp 15239 89
all 15240
imp 15241 89
imp 15242 474
imp 15243 89
imp 15244 89
imp 3380 15245
imp 15246 89
imp 15247 89
imp 15218 15248
imp 15249 89
imp 15250 89
all 15251
imp 15252 89
imp 15253 89
all 15254
imp 15255 89
imp 15256 89
all 15257
imp 15258 89
imp 15259 89
all 15260
imp 15261 89
imp 15216 15262
imp 15263 89
imp 15211 15264
imp 15265 89
= 364 580
imp 15267 89
all 15268
imp 15269 89
imp 15270 3444
all 15271
all 15272
all 15273
all 15274
all 15275
* 2834 127
s 15277
= 639 15278
imp 15279 89
all 15280
imp 15281 89
* 1 15278
+ 15283 291
= 142 15284
imp 15285 89
all 15286
imp 15287 89
imp 15288 89
imp 15282 15289
imp 15290 89
imp 15291 3916
imp 15292 89
imp 15293 89
imp 15276 15294
imp 15295 89
imp 15296 89
imp 266 15297
imp 15298 89
imp 15299 89
imp 513 15300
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
imp 15311 89
all 15312
imp 15313 89
imp 15314 3517
imp 15315 89
imp 15316 89
imp 15266 15317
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
= 278 8
imp 15329 89
imp 15328 15330
imp 15331 89
imp 15332 89
imp 15206 15333
imp 15334 89
imp 15335 89
all 15336
imp 15337 89
imp 15338 89
all 15339
imp 15340 89
= 7 1442
imp 15342 89
all 15343
imp 15344 89
+ 3213 1
= 15346 291
imp 15347 89
all 15348
imp 15349 89
imp 15350 296
= 298 320
imp 15352 89
all 15353
imp 15354 89
= 303 598
= 184 6534
imp 15357 89
all 15358
imp 15359 89
imp 15360 359
all 15361
all 15362
s 3096
= 364 15364
imp 15365 89
all 15366
imp 15367 89
* 1 15364
+ 15369 278
= 17 15370
imp 15371 89
all 15372
imp 15373 89
imp 15374 89
imp 15368 15375
imp 15376 89
imp 15377 89
imp 15363 15378
imp 15379 89
imp 15380 89
imp 319 15381
imp 15382 89
imp 15383 89
all 15384
imp 15385 89
imp 15386 89
all 15387
imp 15388 89
imp 15389 477
imp 15390 89
imp 15391 89
imp 15356 15392
imp 15393 89
imp 15394 89
all 15395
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
imp 15355 15406
imp 15407 89
imp 15351 15408
imp 15409 89
imp 15410 8670
imp 15411 89
imp 15412 89
all 15413
imp 15414 89
imp 15415 89
all 15416
imp 15417 89
imp 15418 89
all 15419
imp 15420 89
imp 15421 730
imp 15422 89
imp 15423 89
imp 287 15424
imp 15425 89
imp 15426 89
all 15427
imp 15428 89
imp 15429 89
all 15430
imp 15431 89
imp 15345 15432
all 15433
imp 15434 89
imp 1884 15435
imp 15436 89
imp 15437 89
imp 266 15438
imp 15439 89
imp 15440 89
all 15441
imp 15442 89
imp 15443 89
all 15444
imp 15445 89
= 3014 1442
imp 15447 89
all 15448
imp 15449 89
imp 15450 296
+ 1442 1
= 15452 304
imp 15453 89
all 15454
imp 15455 89
+ 394 127
= 15457 365
= 403 3355
imp 15459 89
all 15460
imp 15461 89
+ 3360 142
= 17 15463
imp 15464 89
all 15465
imp 15466 89
imp 15467 89
imp 15462 15468
imp 15469 89
imp 15470 89
imp 3353 15471
imp 15472 89
imp 15473 89
imp 319 15474
imp 15475 89
imp 15476 89
all 15477
imp 15478 89
imp 15479 89
all 15480
imp 15481 89
imp 15482 474
imp 15483 89
imp 15484 89
imp 3059 15485
imp 15486 89
imp 15487 89
imp 15458 15488
imp 15489 89
imp 15490 89
all 15491
imp 15492 89
imp 15493 89
all 15494
imp 15495 89
imp 15496 89
all 15497
imp 15498 89
imp 15499 89
all 15500
imp 15501 89
imp 15456 15502
imp 15503 89
imp 15451 15504
imp 15505 89
= 364 598
imp 15507 89
all 15508
imp 15509 89
imp 15510 3125
all 15511
all 15512
all 15513
all 15514
all 15515
* 366 127
s 15517
= 639 15518
imp 15519 89
all 15520
imp 15521 89
* 1 15518
+ 15523 291
= 142 15524
imp 15525 89
all 15526
imp 15527 89
imp 15528 89
imp 15522 15529
imp 15530 89
imp 15531 382
imp 15532 89
imp 15533 89
imp 15516 15534
imp 15535 89
imp 15536 89
imp 266 15537
imp 15538 89
imp 15539 89
imp 513 15540
imp 15541 89
imp 15542 89
all 15543
imp 15544 89
imp 15545 89
all 15546
imp 15547 89
imp 15548 89
all 15549
imp 15550 89
imp 15551 89
all 15552
imp 15553 89
imp 15554 3517
imp 15555 89
imp 15556 89
imp 15506 15557
imp 15558 89
imp 15559 89
all 15560
imp 15561 89
imp 15562 89
all 15563
imp 15564 89
imp 15565 89
all 15566
imp 15567 89
= 291 8
imp 15569 89
imp 15568 15570
imp 15571 89
imp 15572 89
imp 15446 15573
imp 15574 89
imp 15575 89
all 15576
imp 15577 89
imp 15578 89
all 15579
imp 15580 89
imp 1464 15195
imp 15582 89
imp 15583 89
imp 266 15584
imp 15585 89
imp 15586 89
all 15587
imp 15588 89
imp 15589 89
all 15590
imp 15591 89
= 278 25
imp 15593 89
imp 15328 15594
imp 15595 89
imp 15596 89
imp 15592 15597
imp 15598 89
imp 15599 89
all 15600
imp 15601 89
spec 15579 5 6746
spec 15600 1 6746
= 278 259
imp 15605 89
all 15606
imp 15607 89
imp 15608 89
imp 257 15609
imp 15610 89
= 440 806
imp 15612 89
all 15613
imp 15614 89
+ 811 127
= 278 15616
imp 15617 89
all 15618
imp 15619 89
imp 15620 89
imp 15615 15621
imp 15622 89
= 432 280
imp 15624 89
all 15625
imp 15626 89
imp 15627 89
imp 277 15628
imp 15629 89
= 432 722
imp 15631 89
all 15632
imp 15633 89
imp 15634 89
imp 720 15635
imp 15636 89
imp 15637 89
imp 13111 15638
imp 15639 89
imp 15640 89
imp 15630 15641
imp 15642 89
imp 15643 89
all 15644
imp 15645 89
imp 15646 89
all 15647
imp 15648 89
imp 2801 15649
all 15650
imp 15651 89
imp 15623 15652
imp 15653 89
imp 15654 89
imp 15611 15655
imp 15656 89
imp 15657 89
all 15658
imp 15659 89
spec 14916 127 6746
= 246 500
imp 15662 89
all 15663
imp 15664 89
+ 505 0
= 142 15666
imp 15667 89
all 15668
imp 15669 89
imp 15670 89
imp 15665 15671
imp 15672 89
* 271 291
s 15674
= 184 15675
imp 15676 89
all 15677
imp 15678 89
* 1 15675
+ 15680 17
= 539 15681
imp 15682 89
all 15683
imp 15684 89
imp 15685 89
imp 15679 15686
imp 15687 89
* 714 291
s 15689
= 713 15690
imp 15691 89
all 15692
imp 15693 89
* 1 15690
+ 15695 18
= 539 15696
imp 15697 89
all 15698
imp 15699 89
imp 15700 89
imp 15694 15701
imp 15702 89
imp 15703 89
imp 6109 15704
imp 15705 89
imp 15706 89
imp 15688 15707
imp 15708 89
imp 15709 89
all 15710
imp 15711 89
imp 15712 89
all 15713
imp 15714 89
imp 2641 15715
all 15716
imp 15717 89
imp 15068 15718
imp 15719 89
imp 15720 89
imp 15673 15721
imp 15722 89
spec 15658 17 6746
mp 15673 6746 6746
mp 15068 6746 6746
* 271 539
s 15727
= 184 15728
imp 15729 89
all 15730
imp 15731 89
* 1 15728
+ 15733 17
= 432 15734
imp 15735 89
all 15736
imp 15737 89
imp 15738 89
imp 15732 15739
imp 15740 89
* 714 539
s 15742
= 713 15743
imp 15744 89
all 15745
imp 15746 89
* 1 15743
+ 15748 18
= 432 15749
imp 15750 89
all 15751
imp 15752 89
imp 15753 89
imp 15747 15754
imp 15755 89
imp 15756 89
imp 13111 15757
imp 15758 89
imp 15759 89
imp 15741 15760
imp 15761 89
imp 15762 89
all 15763
imp 15764 89
imp 15765 89
all 15766
imp 15767 89
imp 9589 15768
spec 15769 1 6746
= 3887 804
imp 15771 89
all 15772
imp 15773 89
= 14691 5
imp 15775 89
all 15776
imp 15777 89
imp 15778 201
imp 436 15779
= 440 5
imp 15781 89
all 15782
imp 15783 89
imp 123 15784
imp 2088 15785
all 15786
spec 140 208 6746
spec 15787 291 15788
spec 15780 441 15789
mp 2641 15790 6746
spec 117 291 6746
mp 15774 15791 15792
mp 11455 15770 15793
intro 15794
gen 15795
mp 15717 15726 15796
intro 15797
mp 15720 15725 15798
intro 15799
mp 15723 15724 15800
intro 15801
mp 15660 15661 15802
intro 15803
mp 14918 6746 15804
mp 15040 6746 6746
= 364 15070
imp 15807 89
all 15808
imp 15809 89
+ 15075 278
= 142 15811
imp 15812 89
all 15813
imp 15814 89
imp 15815 89
imp 15810 15816
imp 15817 89
* 4279 142
s 15819
= 639 15820
imp 15821 89
all 15822
imp 15823 89
* 1 15820
+ 15825 291
= 278 15826
imp 15827 89
all 15828
imp 15829 89
imp 15830 89
imp 15824 15831
imp 15832 89
= 7 15820
imp 15834 89
all 15835
imp 15836 89
+ 15825 5
= 278 15838
imp 15839 89
all 15840
imp 15841 89
imp 15842 89
imp 15837 15843
imp 15844 89
= 278 1
imp 15845 15846
imp 15833 15847
* 4871 278
s 15849
= 184 15850
imp 15851 89
all 15852
imp 15853 89
* 1 15850
+ 15855 17
= 291 15856
imp 15857 89
all 15858
imp 15859 89
imp 15860 89
imp 15854 15861
imp 15862 89
= 7 15850
imp 15864 89
all 15865
imp 15866 89
+ 15855 5
= 291 15868
imp 15869 89
all 15870
imp 15871 89
imp 15872 89
imp 15867 15873
imp 15874 89
imp 15875 119
imp 15863 15876
all 15877
= 7 15675
imp 15879 89
all 15880
imp 15881 89
+ 15680 5
= 539 15883
imp 15884 89
all 15885
imp 15886 89
imp 15887 89
imp 15882 15888
imp 15889 89
imp 15890 119
imp 15688 15891
all 15892
all 15893
= 432 1242
imp 15895 89
all 15896
imp 15897 89
imp 15898 89
imp 1241 15899
imp 15900 89
imp 15901 119
imp 15630 15902
all 15903
all 15904
all 15905
spec 1255 127 6746
spec 15906 17 15907
spec 15894 363 15908
spec 15878 142 15909
spec 15848 8 15910
mp 15818 15911 6746
mp 15083 15912 6746
mp 15041 15806 15913
intro 15914
mp 15044 15805 15915
intro 15916
mp 15047 15604 15917
intro 15918
mp 15602 15603 15919
intro 15920
intro 15921
mp 15083 6746 6746
intro 15923
intro 15924
mp 15085 6746 15925
intro 15926
dne 15927
mp 15083 15922 15928
intro 15929
intro 15806
intro 15931
mp 15085 6746 15932
intro 15933
dne 15934
mp 15040 15930 15935
intro 15936
mp 15086 6746 6746
intro 15938
intro 15939
mp 15088 6746 15940
intro 15941
dne 15942
mp 15086 15937 15943
intro 15944
intro 15726
intro 15946
mp 15088 6746 15947
intro 15948
dne 15949
mp 15068 15945 15950
intro 15951
mp 15089 15952 6746
mp 15581 6746 15953
intro 15954
gen 15955
mp 15091 6746 15956
intro 15957
dne 15958
mp 15341 6746 15959
intro 15960
gen 15961
mp 15094 15101 15962
intro 15963
dne 15964
intro 15965
mp 6083 6746 6746
intro 15967
intro 15968
mp 6085 6746 15969
intro 15970
dne 15971
mp 6083 15966 15972
intro 15973
mp 1718 6746 6746
intro 15975
intro 15976
mp 6085 6746 15977
intro 15978
dne 15979
mp 1718 15974 15980
intro 15981
mp 6086 6746 6746
intro 15983
intro 15984
mp 6088 6746 15985
intro 15986
dne 15987
mp 6086 15982 15988
intro 15989
mp 6088 6746 13937
intro 15991
dne 15992
mp 266 15990 15993
intro 15994
mp 6089 15995 6746
mp 15053 6746 15996
intro 15997
gen 15998
mp 6091 6746 15999
intro 16000
dne 16001
mp 14818 6746 16002
intro 16003
gen 16004
mp 6094 6746 16005
intro 16006
dne 16007
intro 16008
gen 16009
gen 16010
gen 16011
gen 16012
mp 6164 14671 16013
intro 16014
imp 11246 6052
all 16016
imp 16017 89
imp 11242 16018
imp 16019 89
imp 16020 89
imp 266 16021
imp 16022 89
imp 16023 89
all 16024
imp 16025 89
imp 16026 89
all 16027
imp 16028 89
imp 16029 6075
all 16030
imp 11226 16031
imp 6078 16032
all 16033
imp 11311 700
imp 16035 89
imp 16036 89
all 16037
imp 16038 89
imp 16039 89
all 16040
imp 16041 89
imp 16042 89
all 16043
imp 16044 89
imp 16045 730
imp 16046 89
imp 16047 89
imp 287 16048
imp 16049 89
imp 16050 89
all 16051
imp 16052 89
imp 16053 89
all 16054
imp 16055 89
imp 5286 16056
all 16057
imp 16058 89
imp 5282 16059
imp 16060 89
imp 16061 89
imp 266 16062
imp 16063 89
imp 16064 89
all 16065
imp 16066 89
imp 16067 89
all 16068
imp 16069 89
+ 51 949
= 11349 16071
imp 16072 89
all 16073
imp 16074 89
imp 16075 89
all 16076
imp 16077 89
imp 16070 16078
all 16079
imp 250 16080
ind 6078
imp 5286 6052
all 16083
imp 16084 89
imp 5282 16085
imp 16086 89
imp 16087 89
imp 266 16088
imp 16089 89
imp 16090 89
all 16091
imp 16092 89
imp 16093 89
all 16094
imp 16095 89
imp 16096 1704
imp 5047 3473
imp 16098 89
imp 16099 89
all 16100
imp 16101 89
imp 16102 89
all 16103
imp 16104 89
imp 16105 89
all 16106
imp 16107 89
imp 16108 730
imp 16109 89
imp 16110 89
imp 287 16111
imp 16112 89
imp 16113 89
all 16114
imp 16115 89
imp 16116 89
all 16117
imp 16118 89
imp 5286 16119
all 16120
imp 16121 89
imp 5282 16122
imp 16123 89
imp 16124 89
imp 266 16125
imp 16126 89
imp 16127 89
all 16128
imp 16129 89
imp 16130 89
all 16131
imp 16132 89
imp 16133 1704
all 16134
spec 5303 5 6746
spec 16135 6 16136
spec 16097 1 16137
mp 16070 16138 6746
subst 5555 1 51 16139 11420
spec 11429 51 11430
subst 6075 51 1 16140 16141
intro 16142
gen 16143
intro 16144
mp 16081 16082 16145
imp 11486 3154
imp 16147 89
imp 16148 89
all 16149
imp 16150 89
imp 16151 89
all 16152
imp 16153 89
imp 16154 89
all 16155
imp 16156 89
imp 16157 730
imp 16158 89
imp 16159 89
imp 287 16160
imp 16161 89
imp 16162 89
all 16163
imp 16164 89
imp 16165 89
all 16166
imp 16167 89
imp 11455 16168
all 16169
imp 16170 89
imp 11451 16171
imp 16172 89
imp 16173 89
imp 266 16174
imp 16175 89
imp 16176 89
all 16177
imp 16178 89
imp 16179 89
all 16180
imp 16181 89
imp 11594 697
imp 16183 89
imp 16184 89
imp 11568 16185
imp 16186 89
imp 16187 89
all 16188
imp 16189 89
imp 16190 89
all 16191
imp 16192 89
imp 16193 89
all 16194
imp 16195 89
imp 16196 4079
imp 16197 89
imp 16198 89
imp 16182 16199
imp 16200 89
imp 16201 89
all 16202
imp 16203 89
imp 16204 89
all 16205
imp 11669 3473
imp 16207 89
imp 16208 89
all 16209
imp 16210 89
imp 16211 89
all 16212
imp 16213 89
imp 16214 89
all 16215
imp 16216 89
imp 16217 730
imp 16218 89
imp 16219 89
imp 287 16220
imp 16221 89
imp 16222 89
all 16223
imp 16224 89
imp 16225 89
all 16226
imp 16227 89
imp 11638 16228
all 16229
imp 16230 89
imp 11634 16231
imp 16232 89
imp 16233 89
imp 266 16234
imp 16235 89
imp 16236 89
all 16237
imp 16238 89
imp 16239 89
all 16240
imp 16241 89
imp 9589 6442
all 16243
imp 16244 89
imp 11717 16245
imp 16246 89
imp 16247 89
imp 266 16248
imp 16249 89
imp 16250 89
all 16251
imp 16252 89
imp 16253 89
all 16254
imp 16255 89
imp 11875 697
imp 16257 89
imp 16258 89
imp 11827 16259
imp 16260 89
imp 16261 89
all 16262
imp 16263 89
imp 16264 89
all 16265
imp 16266 89
imp 16267 89
all 16268
imp 16269 89
imp 16270 4079
imp 16271 89
imp 16272 89
imp 16256 16273
imp 16274 89
imp 16275 89
all 16276
imp 16277 89
imp 16278 89
all 16279
imp 16280 89
imp 16242 16281
imp 3681 16168
all 16283
imp 16284 89
imp 1718 16285
imp 16286 89
imp 16287 89
imp 266 16288
imp 16289 89
imp 16290 89
all 16291
imp 16292 89
imp 16293 89
all 16294
imp 16295 89
imp 2641 6616
all 16297
imp 16298 89
imp 3707 16299
imp 16300 89
imp 16301 89
imp 266 16302
imp 16303 89
imp 16304 89
all 16305
imp 16306 89
imp 16307 89
all 16308
imp 16309 89
imp 11986 697
imp 16311 89
imp 16312 89
imp 11960 16313
imp 16314 89
imp 16315 89
all 16316
imp 16317 89
imp 16318 89
all 16319
imp 16320 89
imp 16321 89
all 16322
imp 16323 89
imp 16324 4079
imp 16325 89
imp 16326 89
imp 16310 16327
imp 16328 89
imp 16329 89
all 16330
imp 16331 89
imp 16332 89
all 16333
imp 16334 89
imp 16296 16335
all 16336
imp 3401 3845
imp 16338 89
imp 16339 89
all 16340
imp 16341 89
imp 16342 89
all 16343
imp 16344 89
imp 16345 89
all 16346
imp 16347 89
imp 16348 730
imp 16349 89
imp 16350 89
imp 287 16351
imp 16352 89
imp 16353 89
all 16354
imp 16355 89
imp 16356 89
all 16357
imp 16358 89
imp 3681 16359
all 16360
imp 16361 89
imp 1718 16362
imp 16363 89
imp 16364 89
imp 266 16365
imp 16366 89
imp 16367 89
all 16368
imp 16369 89
imp 16370 89
all 16371
imp 16372 89
imp 3773 6705
imp 16374 89
imp 16375 89
all 16376
imp 16377 89
imp 16378 89
all 16379
imp 16380 89
imp 16381 89
all 16382
imp 16383 89
imp 16384 730
imp 16385 89
imp 16386 89
imp 287 16387
imp 16388 89
imp 16389 89
all 16390
imp 16391 89
imp 16392 89
all 16393
imp 16394 89
imp 2641 16395
all 16396
imp 16397 89
imp 3707 16398
imp 16399 89
imp 16400 89
imp 266 16401
imp 16402 89
imp 16403 89
all 16404
imp 16405 89
imp 16406 89
all 16407
imp 16408 89
imp 12111 697
imp 16410 89
imp 16411 89
imp 3975 16412
imp 16413 89
imp 16414 89
all 16415
imp 16416 89
imp 16417 89
all 16418
imp 16419 89
imp 16420 89
all 16421
imp 16422 89
imp 16423 4079
imp 16424 89
imp 16425 89
imp 16409 16426
imp 16427 89
imp 16428 89
all 16429
imp 16430 89
imp 16431 89
all 16432
imp 16433 89
imp 16373 16434
all 16435
all 16436
spec 4094 17 6746
spec 16437 183 16438
spec 16337 6 16439
spec 16282 1 16440
mp 16029 16441 6746
+ 51 12146
= 12145 16443
imp 16444 89
all 16445
imp 16446 89
imp 16447 89
all 16448
imp 16449 89
+ 51 12156
= 12155 16451
imp 16452 89
all 16453
imp 16454 89
imp 16455 89
all 16456
imp 16457 89
+ 51 0
add0 51
law 16460
+ 16459 6752
= 12175 16462
imp 16463 89
all 16464
imp 16465 89
imp 16466 89
all 16467
imp 16468 89
= 12192 16451
imp 16470 89
all 16471
imp 16472 89
imp 16473 89
all 16474
imp 16475 89
+ 51 6752
= 9906 16477
imp 16478 89
all 16479
imp 16480 89
imp 16481 89
all 16482
imp 16483 89
+ 10394 6752
= 12216 16485
imp 16486 89
all 16487
imp 16488 89
imp 16489 89
all 16490
imp 16491 89
imp 12215 16492
imp 16484 16493
+ 51 7057
= 12227 16495
imp 16496 89
all 16497
imp 16498 89
imp 16499 89
all 16500
imp 16501 89
+ 10394 7057
= 12245 16503
imp 16504 89
all 16505
imp 16506 89
imp 16507 89
all 16508
imp 16509 89
imp 12244 16510
imp 16502 16511
all 16512
spec 12287 51 12317
spec 16513 1 16514
spec 16494 0 16515
imp 12332 16245
imp 16517 89
imp 16518 89
imp 266 16519
imp 16520 89
imp 16521 89
all 16522
imp 16523 89
imp 16524 89
all 16525
imp 16526 89
= 12175 16477
imp 16528 89
all 16529
imp 16530 89
imp 16531 89
all 16532
imp 16533 89
imp 16527 16534
spec 16535 5 12391
mp 16182 16536 6746
mp 16476 16516 16537
imp 16270 12402
imp 12447 16539
imp 12443 16540
imp 12439 16541
imp 12527 697
imp 16543 89
imp 16544 89
imp 12501 16545
imp 16546 89
imp 16547 89
all 16548
imp 16549 89
imp 16550 89
all 16551
imp 16552 89
imp 16553 89
all 16554
imp 16555 89
imp 16556 12545
imp 12470 16557
imp 887 16558
imp 12466 16559
all 16560
spec 5947 142 6746
spec 16561 271 16562
spec 16542 1 16563
mp 12424 16564 6746
mp 12409 16565 12555
mp 12355 16566 6746
mp 16196 16567 6746
mp 12398 12405 16568
mp 12191 16538 16569
subst 16469 8 17 11047 16570
subst 12171 16459 51 16461 16571
intro 16572
mp 16197 6746 11154
intro 16574
dne 16575
mp 4078 16573 16576
intro 16577
mp 16196 6746 6746
intro 16579
intro 16580
mp 16197 6746 16581
intro 16582
dne 16583
mp 16196 16578 16584
intro 16585
mp 16198 6746 6746
intro 16587
intro 16588
mp 16200 6746 16589
intro 16590
dne 16591
mp 16198 16586 16592
intro 16593
mp 16182 6746 6746
intro 16595
intro 16596
mp 16200 6746 16597
intro 16598
dne 16599
mp 16182 16594 16600
intro 16601
mp 16201 16602 6746
mp 16458 6746 16603
intro 16604
gen 16605
mp 16203 6746 16606
intro 16607
dne 16608
mp 16450 6746 16609
intro 16610
gen 16611
mp 16206 16442 16612
intro 16613
dne 16614
intro 16615
gen 16616
intro 16617
intro 16618
gen 16619
mp 16034 16146 16620
intro 16621
gen 16622
mp 6081 16015 16623
intro 16624
subst 10354 127 69 6746 10356
spec 12641 5 12653
mp 12632 16627 12753
subst 12545 69 127 16626 16628
intro 16629
mp 696 6746 6746
intro 16631
intro 16632
mp 5924 6746 16633
intro 16634
dne 16635
mp 696 16630 16636
intro 16637
mp 5924 6746 12767
intro 16639
dne 16640
mp 5923 16638 16641
intro 16642
mp 5925 6746 6746
intro 16644
intro 16645
mp 5927 6746 16646
intro 16647
dne 16648
mp 5925 16643 16649
intro 16650
mp 5927 6746 12783
intro 16652
dne 16653
mp 5897 16651 16654
intro 16655
mp 5928 16656 6746
mp 12627 6746 16657
intro 16658
gen 16659
mp 5930 6746 16660
intro 16661
dne 16662
mp 12623 6746 16663
intro 16664
gen 16665
mp 5933 6746 16666
intro 16667
dne 16668
mp 12619 6746 16669
intro 16670
gen 16671
mp 5936 6746 16672
intro 16673
dne 16674
intro 16675
intro 16676
intro 16677
intro 16678
gen 16679
gen 16680
gen 16681
mp 5948 16625 16682
intro 16683
imp 5319 1068
all 16685
= 307 142
imp 16687 89
all 16688
imp 16689 89
imp 5554 10354
imp 1013 16691
all 16692
imp 16693 89
imp 16690 16694
imp 16695 89
imp 5731 2589
all 16697
imp 5756 5705
all 16699
imp 1260 16700
imp 16698 16701
imp 5396 16702
imp 16696 16703
all 16704
spec 5768 5 6746
spec 16705 1 16706
spec 5766 5 16707
mp 5779 16708 6746
mp 1024 16709 6746
+ 9943 1
= 16711 127
imp 16712 89
all 16713
imp 16714 89
= 7 9943
imp 16716 89
all 16717
imp 16718 89
= 184 10394
imp 16720 89
all 16721
imp 16722 89
+ 10394 1
= 16724 5
imp 16725 89
all 16726
imp 16727 89
imp 16728 201
imp 16723 16729
spec 15787 246 15788
spec 16730 17 16731
= 208 246
= 6 1
imp 16734 201
spec 125 208 6746
spec 16735 246 16736
+ 1 51
spec 15 1 6746
spec 14 51 16739
+ 5 51
= 1 16741
= 16741 1
+ 1 0
s 16744
+ 5 0
s 16746
= 16747 208
add0 1
law 16749
refl 16745
law 16751
subst 16748 16744 1 16750 16752
addS 1 0
law 16754
subst 16743 16745 208 16753 16755
refl 16738
law 16757
subst 16742 16738 208 16756 16758
subst 16734 16738 246 16740 16759
mp 16733 16737 16760
mp 16719 16732 16761
= 19 127
imp 16763 89
all 16764
imp 16765 89
= 16711 18
imp 16767 89
all 16768
imp 16769 89
= 16724 4492
imp 16771 89
all 16772
imp 16773 89
+ 4492 1
= 16775 5
imp 16776 89
all 16777
imp 16778 89
imp 16779 16728
imp 16774 16780
+ 10345 1
= 16782 17
imp 16783 89
all 16784
imp 16785 89
= 16782 5
imp 16787 89
all 16788
imp 16789 89
imp 123 16790
imp 16786 16791
all 16792
spec 140 246 6746
spec 16793 8 16794
spec 16781 17 16795
= 16724 150
imp 16797 89
all 16798
imp 16799 89
imp 123 16800
imp 1123 16801
+ 142 5
= 16724 16803
imp 16804 89
all 16805
imp 16806 89
imp 123 16807
imp 1005 16808
all 16809
all 16802
all 16811
spec 159 51 6746
spec 16812 5 16813
spec 16810 1 16814
spec 16802 1 16815
= 0 5
imp 16817 89
= 2 17
imp 16819 89
all 16820
imp 16821 89
imp 12740 891
imp 112 16823
spec 225 0 6746
spec 16824 5 16825
spec 112 5 6746
mp 16822 16826 16827
refl 0
law 16829
subst 206 0 5 6746 16830
mp 1823 6746 16831
intro 16832
mp 16818 16828 16833
mp 887 16816 16834
spec 107 1 6746
mp 107 16835 16836
mp 16770 16796 16837
imp 13197 16779
spec 125 8 6746
spec 16839 17 16840
mp 5315 6746 6746
intro 16842
intro 16843
mp 5318 6746 16844
intro 16845
dne 16846
= 25 183
imp 16848 89
all 16849
imp 16850 89
= 128 271
imp 16852 89
all 16853
imp 16854 89
imp 15784 136
imp 16855 16856
imp 123 1260
imp 5676 16858
all 16859
spec 140 5 6746
spec 16860 6 16861
spec 16857 17 16862
spec 117 5 6746
mp 16851 16863 16864
mp 1362 16865 6746
mp 1020 16847 16866
mp 216 16841 16867
mp 16766 16838 16868
mp 16715 16762 16869
intro 16870
gen 16871
mp 16686 16710 16872
spec 107 5 6746
mp 4137 16873 16874
intro 16875
intro 16876
intro 16877
gen 16878
gen 16879
mp 5786 16684 16880
intro 16881
imp 147 129
imp 2127 206
imp 16884 89
imp 16883 16885
imp 16886 89
imp 16887 89
all 16888
= 25 142
imp 16890 89
all 16891
imp 16892 89
imp 16893 923
imp 5676 206
imp 16895 89
imp 16894 16896
imp 16897 89
imp 16898 89
all 16899
imp 16900 89
spec 5323 5 6746
spec 16901 17 16902
= 4098 17
imp 16904 89
all 16905
imp 16906 89
imp 2255 1823
= 1829 291
imp 1476 1905
imp 16910 89
imp 16911 89
imp 16909 16912
imp 16913 89
imp 16914 89
all 16915
imp 16916 89
imp 16917 89
all 16918
imp 16919 89
imp 16920 89
all 16921
imp 16922 89
imp 16923 89
all 16924
imp 16925 89
imp 147 16926
imp 16927 89
imp 16908 16928
imp 16929 89
= 5666 127
imp 16931 89
all 16932
imp 16933 89
= 307 291
imp 16935 89
all 16936
imp 16937 89
= 59 539
imp 16939 89
all 16940
imp 16941 89
= 1 291
imp 5554 16943
imp 16942 16944
all 16945
imp 16946 89
imp 16938 16947
imp 16948 89
= 364 291
imp 16950 89
all 16951
imp 16952 89
= 298 142
imp 16954 89
all 16955
imp 16956 89
= 16803 127
imp 1935 206
= 5666 142
imp 16960 89
all 16961
imp 16962 89
= 5813 539
imp 5873 1976
imp 16965 89
imp 16966 89
imp 2140 16967
imp 16968 89
imp 16969 89
imp 16964 16970
imp 16971 89
imp 16972 89
all 16973
imp 16974 89
imp 16975 89
all 16976
imp 16977 89
imp 16978 89
all 16979
imp 16980 89
imp 16981 89
all 16982
imp 16983 89
imp 16963 16984
imp 16985 89
imp 16959 16986
imp 16987 89
= 4948 5
imp 16989 89
all 16990
imp 16991 89
imp 16988 16992
imp 16958 16993
imp 16957 16994
imp 1307 16995
imp 16953 16996
imp 16949 16997
= 307 539
imp 16999 89
all 17000
imp 17001 89
= 59 432
imp 17003 89
all 17004
imp 17005 89
= 1 539
imp 5554 17007
imp 17006 17008
all 17009
imp 17010 89
imp 17002 17011
imp 17012 89
= 639 539
imp 17014 89
all 17015
imp 17016 89
= 440 539
imp 17018 89
all 17019
imp 17020 89
= 3887 17
imp 17022 89
all 17023
imp 17024 89
+ 278 17
= 17026 5
imp 1307 206
= 298 17
imp 17029 89
all 17030
imp 17031 89
= 303 278
imp 796 12667
imp 17034 89
imp 17035 89
imp 17033 17036
imp 17037 89
imp 17038 89
all 17039
imp 17040 89
imp 17041 89
all 17042
imp 17043 89
imp 17044 89
all 17045
imp 17046 89
imp 17047 89
all 17048
imp 17049 89
imp 17032 17050
imp 17051 89
imp 17028 17052
imp 17053 89
* 539 1
= 17055 5
imp 17056 89
all 17057
imp 17058 89
imp 17054 17059
imp 17027 17060
imp 17025 17061
imp 17021 17062
imp 17017 17063
imp 17013 17064
all 17065
= 307 432
imp 17067 89
all 17068
imp 17069 89
= 59 288
imp 17071 89
all 17072
imp 17073 89
= 1 432
imp 5554 17075
imp 17074 17076
all 17077
imp 17078 89
imp 17070 17079
imp 17080 89
= 1503 432
imp 17082 89
all 17083
imp 17084 89
= 14691 17
imp 17086 89
all 17087
imp 17088 89
+ 291 17
= 17090 5
imp 1734 206
= 3892 278
imp 3951 1976
imp 17094 89
imp 17095 89
imp 796 17096
imp 17097 89
imp 17098 89
imp 17093 17099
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
imp 17110 89
all 17111
imp 17112 89
imp 17025 17113
imp 17114 89
imp 17092 17115
imp 17116 89
= 2651 5
imp 17118 89
all 17119
imp 17120 89
imp 17117 17121
imp 17091 17122
imp 17089 17123
imp 4376 17124
imp 17085 17125
imp 17081 17126
all 17127
all 17128
= 307 288
imp 17130 89
all 17131
imp 17132 89
= 59 640
imp 17134 89
all 17135
imp 17136 89
= 1 288
imp 5554 17138
imp 17137 17139
all 17140
imp 17141 89
imp 17133 17142
imp 17143 89
= 14924 17
imp 17145 89
all 17146
imp 17147 89
= 2811 5
imp 17149 89
all 17150
imp 17151 89
imp 5701 17152
imp 5671 17153
imp 17148 17154
imp 4542 17155
imp 4538 17156
imp 17144 17157
all 17158
all 17159
all 17160
spec 5715 142 6746
spec 17161 127 17162
spec 17129 1 17163
spec 17066 17 17164
spec 16998 5 17165
mp 5665 17166 6746
mp 1935 17167 6746
imp 16963 144
imp 1828 206
imp 17170 89
imp 17169 17171
imp 17172 89
imp 17173 3013
spec 17174 1 6746
mp 16887 17175 6746
mp 2589 17168 17176
mp 16934 17177 6746
mp 16883 6746 6746
intro 17179
intro 17180
mp 16886 6746 17181
intro 17182
dne 17183
= 143 402
imp 17185 89
all 17186
imp 17187 89
= 5666 363
imp 17189 89
all 17190
imp 17191 89
= 5666 5
imp 17193 89
all 17194
imp 17195 89
imp 12371 17196
imp 17192 17197
= 298 5
imp 17199 89
all 17200
imp 17201 89
imp 123 17202
imp 17032 17203
all 17204
spec 140 127 6746
spec 17205 271 17206
spec 17198 17 17207
spec 117 127 6746
mp 17188 17208 17209
imp 17202 12371
imp 16953 17211
spec 12384 142 12385
spec 17212 17 17213
mp 1935 17214 6746
mp 16934 17215 6746
mp 2122 17210 17216
mp 147 17184 17217
mp 129 17178 17218
mp 16930 17219 6746
mp 16907 6746 17220
intro 17221
gen 17222
mp 16889 16903 17223
intro 17224
dne 17225
intro 17226
gen 17227
intro 17228
intro 17229
intro 17230
intro 17231
gen 17232
gen 17233
gen 17234
mp 5769 16882 17235
intro 17236
imp 1764 89
all 17238
spec 1438 5 6746
= 4948 17
imp 17241 89
all 17242
imp 17243 89
= 440 771
imp 17245 89
all 17246
imp 17247 89
+ 776 127
= 17 17249
imp 17250 89
all 17251
imp 17252 89
imp 17253 89
imp 17248 17254
imp 17255 89
imp 17256 89
imp 768 17257
imp 17258 89
imp 17259 89
imp 319 17260
imp 17261 89
imp 17262 89
all 17263
imp 17264 89
imp 17265 89
all 17266
imp 17267 89
imp 17268 89
all 17269
spec 1438 142 6746
= 17055 127
imp 17272 89
all 17273
imp 17274 89
= 2651 142
imp 17276 89
all 17277
imp 17278 89
= 2651 2520
imp 17280 89
all 17281
imp 17282 89
imp 17283 17279
imp 17279 17283
imp 17285 89
imp 17284 17286
imp 17074 5499
all 17288
* 278 17
= 59 17290
imp 17291 89
all 17292
imp 17293 89
imp 17294 1013
imp 1013 17294
imp 17296 89
imp 17295 17297
imp 17298 89
imp 5524 17299
* 291 17
= 59 17301
imp 17302 89
all 17303
imp 17304 89
imp 17305 5463
imp 5463 17305
imp 17307 89
imp 17306 17308
imp 17309 89
imp 5524 17310
all 17311
spec 5536 127 6746
spec 17312 1 17313
spec 17300 539 17314
= 2811 17
imp 17316 89
all 17317
imp 17318 89
= 1503 539
imp 17320 89
all 17321
imp 17322 89
spec 196 291 6746
= 14924 539
imp 17325 89
all 17326
imp 17327 89
= 1503 288
imp 17329 89
all 17330
imp 17331 89
= 2746 640
imp 17333 89
all 17334
imp 17335 89
= 15212 5
imp 17337 89
all 17338
imp 17339 89
= 2746 5
imp 17341 89
all 17342
imp 17343 89
imp 17340 17344
imp 17336 17345
= 290 17
imp 17347 89
all 17348
imp 17349 89
= 290 5
imp 17351 89
all 17352
imp 17353 89
imp 123 17354
imp 17350 17355
all 17356
spec 140 441 6746
spec 17357 432 17358
spec 17346 291 17359
mp 17332 17360 6746
= 440 658
imp 17362 89
all 17363
imp 17364 89
+ 663 127
= 17 17366
imp 17367 89
all 17368
imp 17369 89
imp 17370 89
imp 17365 17371
imp 17372 89
imp 17373 89
imp 1872 17374
imp 17375 89
imp 17376 89
imp 319 17377
imp 17378 89
imp 17379 89
all 17380
imp 17381 89
imp 17382 89
all 17383
imp 17384 89
= 4559 5
imp 17386 89
all 17387
imp 17388 89
= 15212 432
imp 17390 89
all 17391
imp 17392 89
imp 17389 17393
imp 17385 17394
* 1442 1
= 17396 5
imp 17397 89
all 17398
imp 17399 89
= 15452 17
imp 17401 89
all 17402
imp 17403 89
imp 17400 17404
imp 1394 17405
all 17406
spec 5581 432 6746
mp 17144 17408 6746
spec 17407 291 17409
spec 17395 5 17410
mp 2164 17411 6746
mp 17319 17412 6746
mp 17328 17361 17413
mp 17323 17324 17414
intro 17415
mp 17141 6746 6746
intro 17417
intro 17418
mp 17143 6746 17419
intro 17420
dne 17421
spec 17140 1 17422
mp 17074 17423 6746
mp 5554 17424 6746
subst 1061 1 432 17425 6746
mp 17319 17416 17426
intro 17427
dne 17428
intro 17429
intro 17430
gen 17431
mp 17289 17315 17432
mp 17284 6746 6746
intro 17434
intro 17435
mp 17287 17433 17436
intro 17437
dne 17438
* 2520 17
= 2651 17440
imp 17441 89
all 17442
imp 17443 89
imp 17444 17283
imp 17283 17444
imp 17446 89
imp 17445 17447
imp 17074 5522
all 17449
* 17290 127
= 59 17451
imp 17452 89
all 17453
imp 17454 89
imp 17455 17294
imp 17294 17455
imp 17457 89
imp 17456 17458
imp 17459 89
imp 5567 17460
* 291 127
* 17462 17
= 59 17463
imp 17464 89
all 17465
imp 17466 89
= 59 17462
imp 17468 89
all 17469
imp 17470 89
imp 17467 17471
imp 17471 17467
imp 17473 89
imp 17472 17474
imp 17475 89
imp 5524 17476
all 17477
spec 5536 900 6746
spec 17478 5 17479
spec 17461 539 17480
= 2811 127
imp 17482 89
all 17483
imp 17484 89
= 2746 432
imp 17486 89
all 17487
imp 17488 89
spec 196 539 6746
= 14924 432
imp 17491 89
all 17492
imp 17493 89
= 2746 288
imp 17495 89
all 17496
imp 17497 89
= 290 640
imp 17499 89
all 17500
imp 17501 89
imp 17340 17354
imp 17502 17503
= 4982 17
imp 17505 89
all 17506
imp 17507 89
= 4982 5
imp 17509 89
all 17510
imp 17511 89
imp 123 17512
imp 17508 17513
all 17514
spec 140 804 6746
spec 17515 432 17516
spec 17504 539 17517
mp 17498 17518 6746
= 440 1840
imp 17520 89
all 17521
imp 17522 89
+ 1845 127
= 17 17524
imp 17525 89
all 17526
imp 17527 89
imp 17528 89
imp 17523 17529
imp 17530 89
imp 17531 89
imp 1837 17532
imp 17533 89
imp 17534 89
imp 319 17535
imp 17536 89
imp 17537 89
all 17538
imp 17539 89
imp 17540 89
all 17541
imp 17542 89
= 15212 288
imp 17544 89
all 17545
imp 17546 89
imp 17389 17547
imp 17543 17548
spec 17407 539 17409
spec 17549 17 17550
mp 2140 17551 6746
mp 17485 17552 6746
mp 17494 17519 17553
mp 17489 17490 17554
intro 17555
subst 1127 1 432 17425 6746
mp 17485 17556 17557
intro 17558
dne 17559
intro 17560
intro 17561
gen 17562
mp 17450 17481 17563
mp 17445 6746 6746
intro 17565
intro 17566
mp 17448 17564 17567
intro 17568
dne 17569
* 59 127
* 900 5
* 69 142
= 17573 1
* 5 127
* 1 17575
= 1 17440
= 17440 1
* 1 127
* 17579 5
* 5 142
* 17581 17
= 17582 1
* 1 163
* 5 161
= 17585 59
* 1 142
= 2522 17587
spec 66 127 6746
spec 17588 5 17589
refl 17584
law 17591
subst 17586 163 17575 17590 17592
* 17581 1
* 5 2522
= 17594 17595
spec 86 1 6746
spec 85 127 17597
spec 17596 5 17598
subst 17583 17584 17576 17593 17599
* 1 17
= 17440 17601
spec 17588 1 17589
refl 17572
law 17604
subst 17602 900 17579 17603 17605
subst 17578 17580 17576 17600 17606
subst 17577 17572 17576 17607 17605
* 64 127
* 5 17
* 17610 1
* 5 70
= 17611 17612
spec 85 5 17597
spec 17613 127 17614
= 17573 17587
= 70 17601
spec 66 5 6746
spec 17617 1 17618
refl 17571
law 17620
subst 17616 59 64 17619 17621
subst 17574 17609 17576 17615 17622
subst 17574 17576 17572 17608 17623
= 1 17573
+ 291 278
= 17626 142
= 364 539
imp 17628 89
all 17629
imp 17630 89
imp 17631 5390
= 3887 278
imp 17633 89
all 17634
imp 17635 89
= 3892 432
imp 3951 13602
imp 17638 89
imp 17639 89
imp 1865 17640
imp 17641 89
imp 17642 89
imp 17637 17643
imp 17644 89
imp 17645 89
all 17646
imp 17647 89
imp 17648 89
all 17649
imp 17650 89
imp 17651 89
all 17652
imp 17653 89
imp 17654 89
all 17655
imp 17656 89
imp 17636 17657
imp 17658 89
imp 17632 17659
imp 17660 89
= 639 432
imp 17662 89
all 17663
imp 17664 89
imp 17665 1508
= 14691 291
imp 17667 89
all 17668
imp 17669 89
= 14696 288
imp 14721 1556
imp 17672 89
imp 17673 89
imp 13596 17674
imp 17675 89
imp 17676 89
imp 17671 17677
imp 17678 89
imp 17679 89
all 17680
imp 17681 89
imp 17682 89
all 17683
imp 17684 89
imp 17685 89
all 17686
imp 17687 89
imp 17688 89
all 17689
imp 17690 89
imp 17670 17691
imp 17692 89
imp 17666 17693
imp 17694 89
+ 539 291
= 17696 278
= 639 771
imp 17698 89
all 17699
imp 17700 89
+ 776 291
= 17 17702
imp 17703 89
all 17704
imp 17705 89
imp 17706 89
imp 17701 17707
imp 17708 89
imp 17709 89
imp 768 17710
imp 17711 89
imp 17712 89
imp 319 17713
imp 17714 89
imp 17715 89
all 17716
imp 17717 89
imp 17718 89
all 17719
imp 17720 89
= 440 1451
imp 17722 89
all 17723
imp 17724 89
+ 1456 127
= 17 17726
imp 17727 89
all 17728
imp 17729 89
imp 17730 89
imp 17725 17731
imp 17732 89
imp 17733 89
imp 1449 17734
imp 17735 89
imp 17736 89
imp 319 17737
imp 17738 89
imp 17739 89
all 17740
imp 17741 89
imp 17742 89
all 17743
imp 17744 89
* 70 142
= 17746 127
imp 17745 17747
imp 2140 17748
imp 17721 17749
imp 17697 17750
imp 17695 17751
= 278 0
imp 17332 17753
= 14929 640
* 59 288
= 17756 17
imp 17757 89
imp 468 17758
imp 17759 89
imp 17760 89
imp 14954 17761
imp 17762 89
imp 17763 89
imp 1550 17764
imp 17765 89
imp 17766 89
imp 17755 17767
imp 17768 89
imp 17769 89
all 17770
imp 17771 89
imp 17772 89
all 17773
imp 17774 89
imp 17775 89
all 17776
imp 17777 89
imp 17778 89
all 17779
imp 17780 89
imp 17328 17781
imp 17782 89
imp 17754 17783
imp 17784 89
+ 432 539
= 17786 291
imp 1449 2774
imp 17788 89
imp 17789 89
imp 319 17790
imp 17791 89
imp 17792 89
all 17793
imp 17794 89
imp 17795 89
all 17796
imp 17797 89
= 1897 142
imp 17385 17799
imp 5873 17800
imp 17798 17801
imp 17787 17802
imp 17785 17803
all 17804
= 291 0
imp 17336 17806
= 15217 1442
* 59 640
= 17809 17
imp 17810 89
imp 468 17811
imp 17812 89
imp 17813 89
imp 15242 17814
imp 17815 89
imp 17816 89
imp 3927 17817
imp 17818 89
imp 17819 89
imp 17808 17820
imp 17821 89
imp 17822 89
all 17823
imp 17824 89
imp 17825 89
all 17826
imp 17827 89
imp 17828 89
all 17829
imp 17830 89
imp 17831 89
all 17832
imp 17833 89
imp 17393 17834
imp 17835 89
imp 17807 17836
imp 17837 89
+ 288 432
= 17839 539
imp 17543 470
imp 431 17841
imp 2140 17842
imp 17840 17843
imp 17838 17844
all 17845
all 17846
= 290 1442
imp 17848 89
all 17849
imp 17850 89
= 539 0
imp 17851 17852
= 15452 288
imp 17854 89
all 17855
imp 17856 89
= 15457 304
* 59 1442
= 17859 17
imp 17860 89
imp 468 17861
imp 17862 89
imp 17863 89
imp 15482 17864
imp 17865 89
imp 17866 89
imp 393 17867
imp 17868 89
imp 17869 89
imp 17858 17870
imp 17871 89
imp 17872 89
all 17873
imp 17874 89
imp 17875 89
all 17876
imp 17877 89
imp 17878 89
all 17879
imp 17880 89
imp 17881 89
all 17882
imp 17883 89
imp 17857 17884
imp 17885 89
imp 17853 17886
imp 17887 89
imp 468 13598
imp 3951 17889
imp 1865 17890
imp 17637 17891
imp 17888 17892
all 17893
all 17894
all 17895
= 4982 304
imp 17897 89
all 17898
imp 17899 89
imp 17900 1508
+ 304 1
= 17902 640
imp 17903 89
all 17904
imp 17905 89
+ 365 127
= 17907 1522
= 403 3034
imp 17909 89
all 17910
imp 17911 89
+ 3039 142
= 17 17913
imp 17914 89
all 17915
imp 17916 89
imp 17917 89
imp 17912 17918
imp 17919 89
imp 17920 89
imp 3031 17921
imp 17922 89
imp 17923 89
imp 319 17924
imp 17925 89
imp 17926 89
all 17927
imp 17928 89
imp 17929 89
all 17930
imp 17931 89
imp 17932 1556
imp 17933 89
imp 17934 89
imp 5026 17935
imp 17936 89
imp 17937 89
imp 17908 17938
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
imp 17906 17952
imp 17953 89
imp 17901 17954
imp 17955 89
imp 14721 1805
imp 13596 17957
imp 17671 17958
imp 17956 17959
all 17960
all 17961
all 17962
all 17963
imp 3340 1508
imp 3380 1559
imp 17966 89
imp 17967 89
imp 3346 17968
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
imp 3345 17982
imp 17983 89
imp 17965 17984
imp 17985 89
= 1440 640
imp 1550 1806
imp 17987 17988
imp 17986 17989
all 17990
all 17991
all 17992
all 17993
all 17994
spec 1815 142 6746
spec 17995 291 17996
spec 17964 127 17997
spec 17896 278 17998
spec 17847 17 17999
spec 17805 5 18000
spec 17752 1 18001
mp 17661 18002 6746
mp 17627 18003 6746
mp 1620 18004 6746
mp 2164 18005 6746
mp 17268 18006 6746
subst 17625 17571 17 18007 17621
imp 17268 17152
= 14691 278
imp 18010 89
all 18011
imp 18012 89
= 246 432
imp 18014 89
all 18015
imp 18016 89
= 246 288
imp 18018 89
all 18019
imp 18020 89
= 14924 5
imp 18022 89
all 18023
imp 18024 89
imp 1394 17389
all 18026
imp 18025 18027
imp 18021 18028
spec 5653 539 6746
spec 18029 142 18030
= 246 306
imp 18032 89
all 18033
imp 18034 89
imp 5553 891
imp 18035 18036
imp 123 891
imp 887 18038
all 18039
spec 140 51 6746
spec 18040 306 18041
spec 18037 539 18042
spec 117 51 6746
mp 18035 18043 18044
mp 17070 6746 6746
intro 18046
intro 18047
mp 17080 6746 18048
intro 18049
dne 18050
mp 17070 18045 18051
mp 18017 18031 18052
mp 18013 18053 6746
spec 18009 17 18054
mp 1620 18055 6746
subst 17152 17 17571 18008 18056
subst 17152 17571 17572 17624 18057
mp 17444 17570 18058
mp 17283 17439 18059
mp 17279 6746 18060
intro 18061
gen 18062
mp 17270 17271 18063
intro 18064
dne 18065
mp 17275 6746 18066
intro 18067
gen 18068
mp 17270 17271 18069
intro 18070
dne 18071
mp 17244 6746 18072
intro 18073
gen 18074
mp 17239 17240 18075
intro 18076
dne 18077
intro 18078
intro 18079
intro 18080
intro 18081
intro 18082
intro 18083
gen 18084
gen 18085
gen 18086
gen 18087
gen 18088
mp 5716 17237 18089
intro 18090
imp 468 89
all 18092
spec 1438 17 6746
= 2522 17
imp 18095 89
all 18096
imp 18097 89
imp 4429 5705
imp 16907 18099
imp 4429 16992
imp 17244 18101
all 18102
spec 5435 127 6746
spec 18103 1 18104
spec 18100 5 18105
= 17 15616
imp 18107 89
all 18108
imp 18109 89
imp 18110 89
imp 15615 18111
imp 18112 89
imp 18113 89
imp 803 18114
imp 18115 89
imp 18116 89
imp 319 18117
imp 18118 89
imp 18119 89
all 18120
imp 18121 89
imp 18122 89
all 18123
imp 18124 89
imp 18125 5705
imp 2637 18126
spec 5585 127 6746
spec 18127 1 18128
mp 1005 18129 6746
mp 468 18130 6746
mp 5760 18106 18131
imp 468 4429
imp 831 18133
imp 18125 4429
imp 1500 18135
all 18136
imp 2164 5642
all 18138
all 18139
imp 17196 18140
spec 5647 127 6746
spec 18141 17 18142
mp 147 18143 6746
spec 18137 1 18144
spec 18134 5 18145
mp 468 18146 6746
mp 1799 18147 6746
mp 930 18132 18148
mp 18098 6746 18149
intro 18150
gen 18151
mp 18093 18094 18152
intro 18153
dne 18154
intro 18155
gen 18156
intro 18157
intro 18158
gen 18159
gen 18160
mp 5654 18091 18161
intro 18162
+ 288 278
= 184 18164
imp 18165 89
all 18166
imp 18167 89
imp 18168 359
all 18169
all 18170
s 1829
* 18172 5
s 18173
= 403 18174
imp 18175 89
all 18176
imp 18177 89
* 1 18174
+ 18179 142
= 17 18180
imp 18181 89
all 18182
imp 18183 89
imp 18184 89
imp 18178 18185
imp 18186 89
imp 18187 89
imp 18171 18188
imp 18189 89
imp 18190 89
imp 319 18191
imp 18192 89
imp 18193 89
all 18194
imp 18195 89
imp 18196 89
all 18197
imp 18198 89
+ 640 291
= 184 18200
imp 18201 89
all 18202
imp 18203 89
imp 18204 359
all 18205
all 18206
+ 432 142
s 18208
* 18209 5
s 18210
= 440 18211
imp 18212 89
all 18213
imp 18214 89
* 1 18211
+ 18216 127
= 17 18217
imp 18218 89
all 18219
imp 18220 89
imp 18221 89
imp 18215 18222
imp 18223 89
imp 18224 89
imp 18207 18225
imp 18226 89
imp 18227 89
imp 319 18228
imp 18229 89
imp 18230 89
all 18231
imp 18232 89
imp 18233 89
all 18234
imp 18235 89
imp 18236 5760
+ 1442 291
= 184 18238
imp 18239 89
all 18240
imp 18241 89
imp 18242 359
all 18243
all 18244
+ 288 142
s 18246
* 18247 5
s 18248
= 440 18249
imp 18250 89
all 18251
imp 18252 89
* 1 18249
+ 18254 127
= 17 18255
imp 18256 89
all 18257
imp 18258 89
imp 18259 89
imp 18253 18260
imp 18261 89
imp 18262 89
imp 18245 18263
imp 18264 89
imp 18265 89
imp 319 18266
imp 18267 89
imp 18268 89
all 18269
imp 18270 89
imp 18271 89
all 18272
imp 18273 89
imp 18274 5705
all 18275
+ 304 291
= 184 18277
imp 18278 89
all 18279
imp 18280 89
imp 18281 359
all 18282
all 18283
+ 640 142
s 18285
* 18286 5
s 18287
= 440 18288
imp 18289 89
all 18290
imp 18291 89
* 1 18288
+ 18293 127
= 17 18294
imp 18295 89
all 18296
imp 18297 89
imp 18298 89
imp 18292 18299
imp 18300 89
imp 18301 89
imp 18284 18302
imp 18303 89
imp 18304 89
imp 319 18305
imp 18306 89
imp 18307 89
all 18308
imp 18309 89
imp 18310 89
all 18311
imp 18312 89
imp 18313 4446
all 18314
all 18315
imp 17268 18316
spec 5628 142 6746
spec 18317 17 18318
mp 1620 18319 6746
spec 18276 1 18320
spec 18237 5 18321
imp 1141 359
all 18323
all 18324
s 11348
= 364 18326
imp 18327 89
all 18328
imp 18329 89
* 1 18326
+ 18331 278
= 17 18332
imp 18333 89
all 18334
imp 18335 89
imp 18336 89
imp 18330 18337
imp 18338 89
imp 18339 89
imp 18325 18340
imp 18341 89
imp 18342 89
imp 319 18343
imp 18344 89
imp 18345 89
all 18346
imp 18347 89
imp 18348 89
all 18349
imp 18350 89
= 1 1105
refl 143
law 18353
subst 18352 143 127 6746 18354
subst 18351 127 143 18355 6746
mp 18199 18322 18356
mp 904 6746 18357
intro 18358
gen 18359
mp 146 6746 18360
intro 18361
dne 18362
intro 18363
intro 18364
gen 18365
gen 18366
intro 18367
gen 18368
gen 18369
mp 5648 18163 18370
intro 18371
+ 432 441
= 184 18373
imp 18374 89
all 18375
imp 18376 89
imp 18377 359
all 18378
all 18379
+ 291 402
s 18381
* 18382 5
s 18383
= 440 18384
imp 18385 89
all 18386
imp 18387 89
* 1 18384
+ 18389 127
= 17 18390
imp 18391 89
all 18392
imp 18393 89
imp 18394 89
imp 18388 18395
imp 18396 89
imp 18397 89
imp 18380 18398
imp 18399 89
imp 18400 89
imp 319 18401
imp 18402 89
imp 18403 89
all 18404
imp 18405 89
imp 18406 89
all 18407
imp 18408 89
imp 18409 4446
all 18410
imp 5625 18411
all 18412
+ 539 0
= 184 18414
imp 18415 89
all 18416
imp 18417 89
imp 18418 359
all 18419
all 18420
+ 278 0
s 18422
* 18423 5
s 18424
= 440 18425
imp 18426 89
all 18427
imp 18428 89
* 1 18425
+ 18430 127
= 17 18431
imp 18432 89
all 18433
imp 18434 89
imp 18435 89
imp 18429 18436
imp 18437 89
imp 18438 89
imp 18421 18439
imp 18440 89
imp 18441 89
imp 319 18442
imp 18443 89
imp 18444 89
all 18445
imp 18446 89
imp 18447 89
all 18448
imp 18449 89
imp 18450 4429
all 18451
ind 5625
imp 2596 4446
spec 5497 5 6746
spec 18454 1 18455
= 364 443
imp 18457 89
all 18458
imp 18459 89
+ 448 278
= 17 18461
imp 18462 89
all 18463
imp 18464 89
imp 18465 89
imp 18460 18466
imp 18467 89
imp 18468 89
imp 439 18469
imp 18470 89
imp 18471 89
imp 319 18472
imp 18473 89
imp 18474 89
all 18475
imp 18476 89
imp 18477 89
all 18478
imp 18479 89
imp 468 2596
imp 18480 18481
imp 18125 119
imp 831 18483
all 18484
spec 1803 17 6746
spec 18485 5 18486
spec 18482 1 18487
mp 1799 18488 6746
= 403 18326
imp 18490 89
all 18491
imp 18492 89
+ 18331 142
= 17 18494
imp 18495 89
all 18496
imp 18497 89
imp 18498 89
imp 18493 18499
imp 18500 89
imp 18501 89
imp 18325 18502
imp 18503 89
imp 18504 89
imp 319 18505
imp 18506 89
imp 18507 89
all 18508
imp 18509 89
imp 18510 89
all 18511
imp 18512 89
+ 17 0
add0 17
law 18515
subst 18513 18514 17 18516 6746
mp 1764 18489 18517
mp 119 18456 18518
intro 18519
gen 18520
mp 18452 18453 18521
+ 288 539
= 184 18523
imp 18524 89
all 18525
imp 18526 89
imp 18527 359
all 18528
all 18529
+ 539 278
s 18531
* 18532 5
s 18533
= 440 18534
imp 18535 89
all 18536
imp 18537 89
* 1 18534
+ 18539 127
= 17 18540
imp 18541 89
all 18542
imp 18543 89
imp 18544 89
imp 18538 18545
imp 18546 89
imp 18547 89
imp 18530 18548
imp 18549 89
imp 18550 89
imp 319 18551
imp 18552 89
imp 18553 89
all 18554
imp 18555 89
imp 18556 89
all 18557
imp 18558 89
s 148
* 18560 1
= 5 18561
imp 18562 89
imp 18559 18563
imp 18564 89
imp 18565 89
all 18566
s 5587
= 184 18568
imp 18569 89
all 18570
imp 18571 89
imp 18572 359
all 18573
all 18574
s 5596
* 18576 5
s 18577
= 440 18578
imp 18579 89
all 18580
imp 18581 89
* 1 18578
+ 18583 127
= 17 18584
imp 18585 89
all 18586
imp 18587 89
imp 18588 89
imp 18582 18589
imp 18590 89
imp 18591 89
imp 18575 18592
imp 18593 89
imp 18594 89
imp 319 18595
imp 18596 89
imp 18597 89
all 18598
imp 18599 89
imp 18600 89
all 18601
imp 18602 89
s 18523
= 184 18604
imp 18605 89
all 18606
imp 18607 89
imp 18608 359
all 18609
all 18610
s 18532
* 18612 5
s 18613
= 440 18614
imp 18615 89
all 18616
imp 18617 89
* 1 18614
+ 18619 127
= 17 18620
imp 18621 89
all 18622
imp 18623 89
imp 18624 89
imp 18618 18625
imp 18626 89
imp 18627 89
imp 18611 18628
imp 18629 89
imp 18630 89
imp 319 18631
imp 18632 89
imp 18633 89
all 18634
imp 18635 89
imp 18636 89
all 18637
imp 18638 89
+ 640 432
= 184 18640
imp 18641 89
all 18642
imp 18643 89
imp 18644 359
all 18645
all 18646
* 18568 5
s 18648
= 440 18649
imp 18650 89
all 18651
imp 18652 89
* 1 18649
+ 18654 127
= 17 18655
imp 18656 89
all 18657
imp 18658 89
imp 18659 89
imp 18653 18660
imp 18661 89
imp 18662 89
imp 18647 18663
imp 18664 89
imp 18665 89
imp 319 18666
imp 18667 89
imp 18668 89
all 18669
imp 18670 89
imp 18671 89
all 18672
imp 18673 89
s 1440
* 18675 1
= 5 18676
imp 18677 89
imp 18674 18678
imp 18679 89
imp 18680 89
all 18681
imp 18682 89
imp 18639 18683
spec 1774 150 6746
spec 18684 1 18685
+ 127 6
s 150
+ 142 183
= 18689 1
+ 51 4519
= 1 18560
= 18560 1
+ 4519 51
+ 4468 51
= 18695 1
+ 5 10345
+ 17 246
+ 51 25
= 18698 18699
+ 127 8
+ 5 128
= 18701 18702
all 18703
spec 34 5 6746
spec 18704 51 18705
spec 18700 127 18706
+ 127 51
+ 5 18708
+ 142 51
+ 17 18710
= 18711 25
+ 1 142
= 143 18713
spec 15 127 6746
spec 18714 51 18715
refl 18709
law 18717
subst 18712 18708 10345 18716 18718
+ 4468 1
+ 17 143
= 18720 18721
= 174 18701
all 18723
spec 23 5 6746
spec 18724 127 18725
spec 18722 51 18726
subst 18696 18709 18697 18719 18727
subst 18696 18697 18691 18707 18728
s 4519
= 1 18695
+ 4519 0
s 18732
+ 4468 0
s 18734
= 18735 208
add0 4519
law 18737
refl 18733
law 18739
subst 18736 18732 4519 18738 18740
addS 4519 0
law 18742
subst 18696 18733 18730 18741 18743
refl 18694
law 18745
subst 18731 18694 18730 18744 18746
= 18560 208
spec 18714 5 18715
refl 18688
law 18750
subst 18748 150 4519 18749 18751
subst 18693 18730 18694 18747 18752
subst 18693 18694 18691 18729 18753
subst 18692 18688 18691 18754 18751
+ 127 9943
+ 142 10394
= 18757 1
+ 51 150
+ 51 148
= 18760 246
refl 18759
law 18762
subst 18761 150 4519 18749 18763
+ 142 246
+ 51 143
= 18765 18766
+ 278 8
+ 5 5666
= 18768 18769
all 18770
spec 34 127 6746
spec 18771 51 18772
spec 18767 5 18773
subst 18758 18759 18691 18764 18774
= 18689 143
= 183 1
= 25 42
spec 15 5 6746
spec 18778 51 18779
+ 17 51
= 1 18781
= 18781 1
s 18514
= 18784 208
add0 5
law 18786
refl 16747
law 18788
subst 18785 16746 5 18787 18789
addS 5 0
law 18791
subst 18783 16747 6 18790 18792
refl 16741
law 18794
subst 18782 16741 6 18793 18795
subst 18777 16741 9943 18780 18796
refl 18687
law 18798
subst 18776 6 9943 18797 18799
subst 18690 18756 18691 18775 18800
subst 18690 18691 18688 18755 18801
subst 18513 18687 18688 18802 6746
mp 18603 18686 18803
refl 5
law 18805
subst 2501 5 18561 6746 18806
* 1 18560
* 5 18675
= 18809 1
+ 17601 17587
+ 1 18811
* 18675 5
= 1 18813
= 18813 1
+ 51 4468
* 18816 1
+ 127 278
+ 51 18818
* 18819 5
= 18820 1
* 4468 1
+ 55 18822
* 18818 5
+ 252 18824
= 18825 1
+ 1 18822
+ 5 18824
= 18828 8
= 18824 1
+ 70 2522
+ 163 4096
= 18832 1
+ 17601 2522
+ 17575 4096
+ 17575 1
= 18835 18836
* 1 278
= 4098 18838
spec 66 142 6746
spec 18839 1 18840
refl 18834
law 18842
subst 18837 2522 17587 18841 18843
+ 1 4096
= 18832 18845
= 900 17579
spec 66 17 6746
spec 18847 1 18848
refl 18831
law 18850
subst 18846 70 17601 18849 18851
subst 18833 18834 18811 18844 18852
* 18818 1
+ 900 4098
= 18854 18855
* 16803 1
+ 2522 59
= 18857 18858
all 18859
spec 80 17 6746
spec 18860 142 18861
spec 18856 1 18862
subst 18830 18831 18811 18853 18863
refl 18827
law 18865
subst 18829 18822 18811 18864 18866
+ 1 18824
= 18825 18868
spec 56 1 6746
refl 18823
law 18871
subst 18869 55 1 18870 18872
subst 18826 18827 18812 18867 18873
* 18819 1
+ 55 18854
= 18875 18876
* 9943 1
+ 55 59
= 18878 18879
all 18880
spec 80 51 6746
spec 18881 4468 18882
spec 18877 1 18883
subst 18821 18823 18812 18874 18884
= 18813 64
= 18675 1
+ 18818 51
= 18888 1
+ 17 6751
+ 127 246
+ 51 128
= 18891 18892
+ 142 8
+ 5 143
= 18894 18895
all 18896
spec 34 17 6746
spec 18897 51 18898
spec 18893 142 18899
+ 278 51
+ 127 18901
= 18902 128
+ 1 278
= 5666 18904
spec 15 142 6746
spec 18905 51 18906
refl 18711
law 18908
subst 18903 18710 6751 18907 18909
+ 18818 1
+ 127 5666
= 18911 18912
+ 16803 1
= 18914 18894
all 18915
spec 23 17 6746
spec 18916 142 18917
spec 18913 51 18918
subst 18889 18711 18890 18910 18919
subst 18889 18890 18816 18900 18920
s 4468
= 1 18888
+ 18818 0
s 18924
= 18925 208
add0 4468
law 18927
refl 18735
law 18929
subst 18926 18734 4468 18928 18930
addS 4468 0
law 18932
subst 18889 18735 18922 18931 18933
refl 18695
law 18935
subst 18923 18695 18922 18934 18936
= 18675 208
spec 18905 17 18906
refl 18560
law 18940
subst 18938 148 4468 18939 18941
subst 18887 18922 18695 18937 18942
subst 18887 18695 18816 18921 18943
refl 18561
law 18945
subst 18886 18560 18816 18944 18946
subst 18815 18817 18812 18885 18947
subst 18814 18561 18812 18948 18946
* 1 18816
* 5 18819
= 18951 1
* 1 4468
+ 52 18953
* 5 51
* 5 18818
+ 18955 18956
= 18957 1
+ 1 18953
+ 5 18956
= 18960 8
* 5 128
+ 17575 59
= 18962 18963
spec 74 1 6746
spec 73 17 18965
spec 18964 142 18966
refl 18959
law 18968
subst 18961 18953 18811 18967 18969
+ 1 18956
= 18957 18971
spec 53 1 6746
refl 18954
law 18974
subst 18972 52 1 18973 18975
subst 18958 18959 18812 18970 18976
* 5 246
+ 18955 59
= 18978 18979
spec 73 51 18965
spec 18980 4468 18981
subst 18952 18954 18812 18977 18982
= 18809 59
refl 18808
law 18985
subst 18984 18560 18816 18944 18986
subst 18810 18950 18812 18983 18987
subst 18810 18812 18561 18949 18988
= 4098 69
imp 18990 89
all 18991
imp 18992 89
imp 16907 18993
= 4948 69
imp 18995 89
all 18996
imp 18997 89
imp 17244 18998
all 18999
spec 911 127 6746
spec 19000 1 19001
spec 18994 18560 19002
imp 18674 5705
spec 19004 1 6746
mp 18559 19005 6746
mp 5760 19003 19006
subst 5705 18808 18561 18989 19007
subst 5705 18561 5 18807 19008
intro 19009
mp 18562 6746 6746
intro 19011
intro 19012
mp 18564 6746 19013
intro 19014
dne 19015
mp 18562 19010 19016
intro 19017
mp 18559 6746 6746
intro 19019
intro 19020
mp 18564 6746 19021
intro 19022
dne 19023
mp 18559 19018 19024
intro 19025
mp 18565 19026 6746
mp 18098 6746 19027
intro 19028
gen 19029
mp 18567 18804 19030
intro 19031
dne 19032
intro 19033
gen 19034
intro 19035
gen 19036
mp 18413 18522 19037
intro 19038
gen 19039
gen 19040
mp 5629 18372 19041
intro 19042
= 17 208
imp 19044 89
all 19045
spec 983 5 6746
mp 887 19047 6746
= 17 58
imp 19049 89
imp 1394 19050
imp 19051 89
imp 19052 89
all 19053
= 184 363
imp 19055 89
all 19056
imp 19057 89
imp 19058 359
all 19059
all 19060
* 714 5
s 19062
= 403 19063
imp 19064 89
all 19065
imp 19066 89
* 1 19063
+ 19068 142
= 17 19069
imp 19070 89
all 19071
imp 19072 89
imp 19073 89
imp 19067 19074
imp 19075 89
imp 19076 89
imp 19061 19077
imp 19078 89
imp 19079 89
imp 319 19080
imp 19081 89
imp 19082 89
all 19083
imp 19084 89
imp 19085 89
all 19086
imp 19087 89
spec 1774 1 6746
spec 1773 5 19089
subst 18351 17 208 6746 6746
mp 19088 19090 19091
spec 5358 1 6746
= 2520 1
subst 2482 17 58 6746 11046
= 2520 64
refl 900
law 19097
subst 19096 127 6 6746 19098
subst 19094 58 17 19095 19099
mp 901 19093 19100
intro 19101
intro 19102
mp 19049 6746 6746
intro 19104
intro 19105
mp 19051 6746 19106
intro 19107
dne 19108
mp 19049 19103 19109
intro 19110
mp 1394 6746 6746
intro 19112
intro 19113
mp 19051 6746 19114
intro 19115
dne 19116
mp 1394 19111 19117
intro 19118
mp 19052 19119 6746
mp 5360 6746 19120
intro 19121
gen 19122
mp 19054 19092 19123
intro 19124
dne 19125
mp 904 6746 19126
intro 19127
gen 19128
mp 19046 19048 19129
intro 19130
dne 19131
intro 19132
intro 19133
gen 19134
gen 19135
mp 5586 19043 19136
intro 19137
= 128 183
imp 19139 89
all 19140
imp 19141 89
imp 4446 19142
imp 1730 19143
all 19144
imp 5579 19145
all 19146
= 25 0
imp 19148 89
all 19149
imp 19150 89
imp 4429 19151
imp 1703 19152
all 19153
ind 5579
= 70 51
imp 19156 89
all 19157
imp 19158 89
spec 5563 5 6746
mp 5779 19160 6746
spec 1705 1 6746
mp 1703 19162 6746
subst 4446 1 51 19163 6746
mp 19159 19161 19164
intro 19165
dne 19166
intro 19167
intro 19168
gen 19169
mp 19154 19155 19170
imp 12470 359
all 19172
all 19173
= 440 3297
imp 19175 89
all 19176
imp 19177 89
+ 3302 127
= 17 19179
imp 19180 89
all 19181
imp 19182 89
imp 19183 89
imp 19178 19184
imp 19185 89
imp 19186 89
imp 19174 19187
imp 19188 89
imp 19189 89
imp 319 19190
imp 19191 89
imp 19192 89
all 19193
imp 19194 89
imp 19195 89
all 19196
imp 19197 89
= 5 949
imp 19199 89
imp 468 19200
imp 19201 89
imp 19202 89
all 19203
imp 19204 89
imp 19198 19205
spec 1774 5 6746
spec 19206 1 19207
mp 1730 19208 6746
= 143 271
imp 19210 89
all 19211
imp 19212 89
= 2522 271
imp 19214 89
all 19215
imp 19216 89
imp 19217 89
imp 1260 17196
imp 16963 19219
spec 17205 17 17206
spec 19220 183 19221
imp 5705 16963
imp 468 19223
spec 19224 1 6746
mp 1764 19225 6746
= 2522 11348
imp 19227 89
all 19228
imp 19229 89
imp 19230 5760
imp 5760 19230
imp 19232 89
imp 19231 19233
imp 5794 1704
imp 1013 19235
all 19236
= 59 363
imp 19238 89
all 19239
imp 19240 89
imp 19241 1704
imp 930 19242
all 19243
* 402 17
= 59 19245
imp 19246 89
all 19247
imp 19248 89
imp 19249 930
imp 930 19249
imp 19251 89
imp 19250 19252
imp 19253 89
imp 19244 19254
imp 12417 1704
imp 930 19256
all 19257
* 363 17
= 59 19259
imp 19260 89
all 19261
imp 19262 89
imp 19263 930
imp 930 19263
imp 19265 89
imp 19264 19266
imp 19267 89
imp 19258 19268
all 19269
spec 5575 183 6746
spec 19270 1 19271
spec 19255 127 19272
= 4098 402
imp 19274 89
all 19275
imp 19276 89
mp 5662 6746 6746
intro 19278
intro 19279
mp 5664 6746 19280
intro 19281
dne 19282
spec 5661 1 19283
mp 1013 19284 6746
mp 5554 19285 6746
subst 19241 1 142 19286 6746
mp 19277 6746 19287
intro 19288
dne 19289
intro 19290
intro 19291
gen 19292
mp 19237 19273 19293
mp 19231 6746 6746
intro 19295
intro 19296
mp 19234 19294 19297
intro 19298
dne 19299
subst 5705 5 1765 6746 6746
mp 19230 19300 19301
mp 5760 19226 19302
mp 147 19222 19303
spec 117 17 6746
mp 16855 19304 19305
mp 19213 6746 19306
intro 19307
= 183 0
imp 19309 89
imp 207 17196
imp 5705 19311
spec 4432 127 6746
spec 19312 183 19313
mp 19217 19314 6746
nz 17
law 19316
mp 19310 19315 19317
mp 19213 6746 19318
intro 19319
mp 19218 19308 19320
intro 19321
dne 19322
intro 19323
mp 1766 6746 6746
intro 19325
intro 19326
mp 1768 6746 19327
intro 19328
dne 19329
mp 1766 19324 19330
intro 19331
mp 1764 6746 6746
intro 19333
intro 19334
mp 1768 6746 19335
intro 19336
dne 19337
mp 1764 19332 19338
intro 19339
mp 1769 19340 6746
mp 19213 6746 19341
intro 19342
gen 19343
mp 1771 19209 19344
intro 19345
dne 19346
intro 19347
intro 19348
gen 19349
intro 19350
gen 19351
mp 19147 19171 19352
intro 19353
gen 19354
mp 5582 19138 19355
intro 19356
imp 5487 930
imp 930 5487
imp 19359 89
imp 19358 19360
imp 1013 1704
imp 930 19362
all 19363
* 127 142
= 59 19365
imp 19366 89
all 19367
imp 19368 89
imp 19369 1061
imp 1061 19369
imp 19371 89
imp 19370 19372
imp 19373 89
imp 19364 19374
= 59 161
imp 19376 89
all 19377
imp 19378 89
imp 19379 1127
imp 1127 19379
imp 19381 89
imp 19380 19382
imp 19383 89
imp 5524 19384
all 19385
spec 5536 5 6746
spec 19386 17 19387
spec 19375 1 19388
mp 5567 19389 6746
mp 19358 6746 6746
intro 19391
intro 19392
mp 19361 19390 19393
intro 19394
dne 19395
spec 18847 5 18848
subst 4429 69 17610 19397 6746
mp 5487 19396 19398
intro 19399
mp 5568 6746 19400
= 1 994
refl 69
law 19403
subst 19402 69 17610 19397 19404
= 70 127
imp 19406 89
all 19407
imp 19408 89
= 70 163
imp 19410 89
all 19411
imp 19412 89
imp 19409 19413
spec 911 1 6746
spec 910 5 19415
spec 19414 17 19416
mp 930 19417 6746
subst 4429 17610 69 19405 19418
intro 19419
mp 5569 19401 19420
intro 19421
intro 19422
gen 19423
gen 19424
gen 19425
mp 5576 19357 19426
intro 19427
= 51 1
imp 19429 89
imp 5553 19430
spec 204 51 6746
spec 19431 1 19432
mp 5553 6746 6746
intro 19434
intro 19435
mp 5560 6746 19436
intro 19437
dne 19438
mp 5553 19433 19439
subst 5555 1 51 6746 11420
mp 19429 19440 19441
intro 19442
spec 5548 1 6746
mp 5509 19444 6746
mp 1704 19443 19445
intro 19446
intro 19447
gen 19448
mp 5564 19428 19449
intro 19450
spec 5546 1 6746
spec 5545 51 19452
mp 5509 19453 6746
spec 97 1 6746
mp 97 19454 19455
intro 19456
gen 19457
mp 5549 19451 19458
intro 19459
imp 1823 89
imp 926 2596
imp 136 19462
spec 229 5 6746
spec 19463 1 19464
imp 207 136
imp 4446 19466
spec 4432 5 6746
spec 19467 1 19468
mp 4429 19469 6746
mp 207 19470 6746
mp 123 19465 19471
spec 4432 1 6746
spec 4431 5 19473
mp 930 19474 6746
mp 19461 19475 6746
mp 219 19472 19476
mp 119 6746 19477
intro 19478
subst 2501 5 0 6746 18806
subst 119 0 5 19480 6746
intro 19481
= 48 17
imp 19483 89
all 19484
imp 19485 89
spec 5542 5 6746
subst 1061 1 0 6746 6746
mp 19486 19487 19488
mp 1823 19482 19489
subst 5555 1 5 19490 11420
mp 119 6746 19491
intro 19492
mp 207 19479 19493
intro 19494
dne 19495
mp 119 6746 19496
intro 19497
subst 5555 1 0 6746 11420
subst 2596 0 1 19499 6746
intro 19500
spec 5542 1 6746
subst 930 5 0 6746 6746
mp 5541 19502 19503
mp 206 19501 19504
mp 119 6746 19505
intro 19506
mp 19461 19498 19507
intro 19508
dne 19509
intro 19510
intro 19511
gen 19512
gen 19513
mp 5547 19460 19514
intro 19515
spec 49 1 6746
* 0 5
= 1 19518
refl 48
law 19520
subst 19519 48 5 6746 19521
subst 2596 48 0 19517 19522
mp 1823 6746 19523
intro 19524
gen 19525
mp 5540 6746 19526
intro 19527
dne 19528
intro 19529
gen 19530
mp 5543 19516 19531
intro 19532
* 17 51
spec 53 17 6746
= 59 163
imp 19536 89
all 19537
imp 19538 89
imp 1061 5509
imp 930 19540
all 19541
imp 19542 89
imp 5505 19543
imp 19544 89
imp 19545 89
imp 97 19546
imp 19547 89
= 55 127
imp 19549 89
all 19550
imp 19551 89
imp 1127 5509
imp 1061 19553
all 19554
imp 19555 89
imp 19552 19556
imp 19557 89
imp 19558 89
imp 5505 19559
imp 19560 89
= 59 2580
imp 19562 89
all 19563
imp 19564 89
* 142 51
= 59 19566
imp 19567 89
all 19568
imp 19569 89
imp 19565 19570
imp 19379 19571
imp 19561 19572
= 55 142
imp 19574 89
all 19575
imp 19576 89
imp 1013 5509
imp 1127 19578
all 19579
imp 19580 89
imp 19577 19581
imp 19582 89
imp 19583 89
imp 19552 19584
imp 19585 89
= 59 19534
imp 19587 89
all 19588
imp 19589 89
imp 5482 19590
imp 5487 19591
imp 19586 19592
all 19593
imp 5463 1127
imp 1013 19595
all 19596
imp 19597 89
imp 5455 19598
imp 19599 89
imp 19600 89
imp 5459 19601
imp 19602 89
imp 5477 5487
imp 5482 19604
imp 19603 19605
all 19606
all 19607
spec 5494 1 6746
spec 5493 5 19609
spec 19608 51 19610
spec 19594 17 19611
spec 19573 1 19612
spec 5520 1 6746
spec 5519 5 19614
mp 5524 19615 6746
mp 19548 19613 19616
= 17601 70
spec 19537 17 6746
= 1 163
subst 19620 70 17601 18849 13769
mp 19618 19619 19621
intro 19622
mp 19539 19617 19623
mp 5528 19624 6746
subst 4429 19534 17 19535 19625
intro 19626
mp 5529 6746 19627
= 70 142
imp 19629 89
all 19630
imp 19631 89
= 70 2520
imp 19633 89
all 19634
imp 19635 89
imp 19632 19636
spec 910 17 19415
spec 19637 5 19638
mp 1061 19639 6746
intro 19640
mp 5530 19628 19641
intro 19642
intro 19643
gen 19644
gen 19645
gen 19646
mp 5537 19533 19647
intro 19648
spec 97 5 6746
mp 5505 6746 19650
mp 97 6746 19455
spec 5497 1 6746
spec 5496 51 19653
imp 1127 5522
spec 19655 1 6746
mp 1061 19656 6746
mp 930 19657 6746
mp 1704 19654 19658
intro 19659
intro 19660
gen 19661
mp 5512 19652 19662
intro 19663
mp 5515 19651 19664
intro 19665
intro 19666
gen 19667
gen 19668
mp 5521 19649 19669
intro 19670
spec 92 5 6746
subst 4446 5 1 6746 19672
intro 19673
gen 19674
gen 19675
mp 5498 19671 19676
intro 19677
* 127 291
= 59 19679
imp 19680 89
all 19681
imp 19682 89
* 127 278
= 59 19684
imp 19685 89
all 19686
imp 19687 89
* 142 539
= 59 19689
imp 19690 89
all 19691
imp 19692 89
* 142 291
= 59 19694
imp 19695 89
all 19696
imp 19697 89
imp 19698 930
imp 19693 19699
all 19700
imp 19701 89
imp 19688 19702
imp 19703 89
imp 19704 89
imp 19683 19705
imp 19706 89
imp 19707 89
all 19708
* 278 432
= 59 19710
imp 19711 89
all 19712
imp 19713 89
imp 19714 5335
all 19715
imp 19716 89
imp 930 19717
imp 19718 89
imp 19719 89
imp 19693 19720
imp 19721 89
imp 19722 89
all 19723
imp 19724 89
spec 5430 17581 6746
spec 19725 17575 19726
= 70 19365
imp 19728 89
all 19729
imp 19730 89
= 900 19684
imp 19732 89
all 19733
imp 19734 89
= 900 19679
imp 19736 89
all 19737
imp 19738 89
mp 19704 6746 6746
intro 19740
intro 19741
mp 19706 6746 19742
intro 19743
dne 19744
mp 19701 6746 6746
intro 19746
intro 19747
mp 19703 19745 19748
intro 19749
dne 19750
spec 19700 17 19751
= 5473 5473
spec 19737 278 6746
refl 5473
law 19755
mp 19753 19754 19756
intro 19757
mp 19739 19752 19758
= 5478 5478
spec 19733 142 6746
refl 5478
law 19762
mp 19760 19761 19763
intro 19764
mp 19735 19759 19765
* 142 278
= 900 19767
imp 19768 89
all 19769
imp 19770 89
= 70 19767
imp 19772 89
all 19773
imp 19774 89
imp 4446 5760
imp 5360 19776
all 18100
spec 5435 17 6746
spec 19778 5 19779
spec 19777 19365 19780
= 900 19694
imp 19782 89
all 19783
imp 19784 89
= 900 19689
imp 19786 89
all 19787
imp 19788 89
* 278 539
= 59 19790
imp 19791 89
all 19792
imp 19793 89
imp 19794 1061
imp 19714 19795
= 70 19694
imp 19797 89
all 19798
imp 19799 89
all 19796
imp 19801 89
imp 19800 19802
= 70 19689
imp 19804 89
all 19805
imp 19806 89
imp 19803 89
imp 19808 89
imp 19807 19809
mp 19808 6746 6746
intro 19811
intro 19812
mp 19810 6746 19813
intro 19814
dne 19815
mp 19801 6746 6746
intro 19817
intro 19818
mp 19803 19816 19819
intro 19820
dne 19821
spec 19796 17 19822
mp 19789 19823 6746
mp 19785 19824 6746
mp 904 19781 19825
* 278 291
= 59 19827
imp 19828 89
all 19829
imp 19830 89
* 17290 1
= 19832 4096
imp 19833 89
all 19834
imp 19835 89
imp 4429 19836
* 17301 1
= 19838 4946
imp 19839 89
all 19840
imp 19841 89
imp 4429 19842
all 19843
spec 5444 127 6746
spec 19844 1 19845
spec 19837 142 19846
imp 16942 5463
imp 17006 19848
= 4098 291
imp 19850 89
all 19851
imp 19852 89
all 19849
imp 19854 89
imp 19853 19855
= 4098 539
imp 19857 89
all 19858
imp 19859 89
imp 19856 89
imp 19861 89
imp 19860 19862
mp 19861 6746 6746
intro 19864
intro 19865
mp 19863 6746 19866
intro 19867
dne 19868
mp 19854 6746 6746
intro 19870
intro 19871
mp 19856 19869 19872
intro 19873
dne 19874
spec 19849 1 19875
* 2520 1
= 19877 19689
imp 19878 89
all 19879
imp 19880 89
imp 5390 89
imp 19836 4429
imp 12694 19883
imp 17753 89
imp 19842 4429
imp 19885 19886
all 19887
spec 5450 127 6746
spec 19888 1 19889
spec 19884 291 19890
mp 19882 19891 6746
= 1 2520
subst 19893 900 5 6746 19098
mp 19807 6746 6746
intro 19895
intro 19896
mp 19810 6746 19897
intro 19898
dne 19899
subst 19714 5 900 19894 19900
mp 19881 19892 19901
mp 16942 19876 19902
= 19877 19694
imp 19904 89
all 19905
imp 19906 89
spec 19884 278 19890
mp 19882 19908 6746
mp 19800 6746 6746
intro 19910
intro 19911
mp 19803 19816 19912
intro 19913
dne 19914
subst 19794 5 900 19894 19915
mp 19907 19909 19916
mp 5463 19903 19917
mp 1013 19847 19918
subst 19831 900 5 6746 19919
mp 19775 19826 19920
mp 19771 6746 19921
intro 19922
gen 19923
mp 4445 19766 19924
intro 19925
dne 19926
mp 19731 6746 19927
intro 19928
gen 19929
mp 19709 19727 19930
intro 19931
dne 19932
mp 5487 6746 19933
intro 19934
= 1 5483
= 17579 0
spec 49 17 6746
subst 19937 0 5 19480 19938
refl 17610
law 19940
subst 19936 17610 0 19939 19941
spec 102 1 6746
subst 4429 0 17610 19942 19943
mp 5487 6746 19944
intro 19945
mp 19461 19935 19946
intro 19947
dne 19948
intro 19949
intro 19950
intro 19951
gen 19952
gen 19953
gen 19954
gen 19955
gen 19956
mp 5495 19678 19957
intro 19958
spec 902 1 6746
= 142 208
imp 19961 89
all 19962
spec 213 127 6746
mp 19882 19964 6746
= 163 17
* 163 208
= 19967 235
* 161 208
* 127 208
= 19969 19970
= 161 127
imp 19971 19972
* 278 127
* 19974 208
= 19975 236
= 19974 5
imp 19976 19977
all 19978
spec 244 163 6746
spec 19979 17 19980
spec 19973 1 19981
* 161 1
= 19983 900
* 161 278
= 19985 1
* 2580 5
* 278 142
* 19988 17
= 19989 1
spec 18839 17 18840
subst 19990 161 5478 19991 6746
* 5 19365
= 1 19989
* 19365 5
* 19767 17
= 19996 1
* 127 17581
* 142 5473
= 19999 1
* 17575 142
* 5478 1
* 17 2522
= 20002 20003
* 163 1
* 127 59
= 20005 20006
all 20007
spec 86 5 6746
spec 20008 127 20009
spec 20004 142 20010
* 163 142
= 19985 18838
refl 20012
law 20014
subst 20013 163 17575 17590 20015
= 1 19985
* 142 70
= 19983 20018
* 4096 1
* 278 59
= 20020 20021
all 20022
spec 86 127 6746
spec 20023 5 20024
spec 20019 142 20025
subst 20017 20012 19998 20026 20015
subst 20000 20012 20001 20016 20027
subst 20000 20001 19993 20011 20028
* 127 2520
* 142 17290
= 20031 2522
spec 18839 5 18840
refl 20030
law 20034
subst 20032 2520 17581 20033 20035
* 19767 1
* 142 4098
= 20037 20038
spec 20023 142 20024
spec 20039 5 20040
subst 19997 20030 19998 20036 20041
subst 19997 19998 19993 20029 20042
= 19989 17601
spec 18839 127 18840
refl 19987
law 20046
subst 20044 2580 19365 20045 20047
subst 19990 19995 19993 20043 20048
subst 19994 19987 19993 20049 20047
subst 19986 20001 19993 20011 20016
subst 19986 19993 19987 20050 20051
subst 19986 19987 5478 19992 20052
subst 19984 142 208 6746 20053
mp 19968 19982 20054
mp 19966 6746 20055
intro 20056
gen 20057
mp 19963 19965 20058
intro 20059
dne 20060
mp 4426 19960 20061
intro 20062
mp 904 6746 20063
intro 20064
gen 20065
mp 5440 6746 20066
intro 20067
dne 20068
intro 20069
intro 20070
gen 20071
gen 20072
gen 20073
mp 5451 19959 20074
intro 20075
* 2580 1
= 20077 161
imp 20078 89
all 20079
imp 20080 89
spec 20079 1 6746
= 19987 1
* 127 70
* 142 163
= 20085 2522
refl 20084
law 20087
subst 20086 70 5 6746 20088
* 1 5483
= 1 20085
= 20085 1
* 127 17601
* 142 17575
= 20094 1
* 1 994
* 5 2580
= 20097 59
spec 17588 17 17589
refl 20096
law 20100
subst 20098 994 5483 20099 20101
* 17579 17
spec 17596 17 17598
* 900 17
* 2520 127
= 20106 17579
refl 20105
law 20108
subst 20107 900 17579 17603 20109
= 1 20106
* 142 59
= 19877 20112
spec 20023 1 20024
spec 20113 17 20114
subst 20111 20105 20093 20115 20109
subst 20095 20105 20103 20110 20116
subst 20095 20103 20096 20104 20117
subst 20095 20096 20090 20102 20118
subst 20086 70 17601 18849 20088
subst 20092 20093 20090 20119 20120
subst 20091 20084 20090 20121 20088
* 5483 1
= 19995 1
* 17 17579
= 19998 1
* 17601 127
* 17575 1
* 5 900
= 20128 20129
spec 85 17 17597
spec 20130 127 20131
* 70 127
= 20012 17587
refl 20133
law 20135
subst 20134 70 17601 18849 20136
= 1 20012
all 20113
spec 86 17 6746
spec 20139 1 20140
spec 20007 127 20141
subst 20138 20133 20125 20142 20136
subst 20126 20133 20127 20137 20143
subst 20126 20127 20090 20132 20144
* 17 900
= 20030 900
refl 20146
law 20148
subst 20147 900 17579 17603 20149
* 19365 1
* 127 2522
= 20151 20152
spec 20139 127 20140
spec 20153 1 20154
subst 20124 20146 20125 20150 20155
subst 20124 20125 20090 20145 20156
= 19987 64
refl 5437
law 20159
subst 20158 994 5483 20099 20160
subst 20083 20123 20090 20157 20161
subst 20083 20090 20084 20122 20162
subst 20083 20084 163 20089 20163
mp 5438 20082 20164
intro 20165
mp 20081 6746 20166
intro 20167
gen 20168
mp 4428 6746 20169
intro 20170
dne 20171
intro 20172
gen 20173
gen 20174
gen 20175
mp 5445 20076 20176
intro 20177
= 4098 127
imp 20179 89
all 20180
imp 20181 89
= 20112 17
spec 20180 59 6746
* 278 69
= 20185 1
* 17290 5
= 20187 1
= 20187 64
refl 19877
law 20190
subst 20189 2520 127 6746 20191
subst 20188 900 17 6746 20192
= 1 20187
* 278 70
= 19832 20195
* 4946 1
* 291 59
= 20197 20198
all 20199
spec 86 142 6746
spec 20200 5 20201
spec 20196 1 20202
subst 20194 19877 20112 20203 20191
subst 20186 19877 17 20193 20204
mp 20183 20184 20205
intro 20206
mp 20182 6746 20207
intro 20208
gen 20209
mp 903 6746 20210
intro 20211
dne 20212
mp 18098 6746 20213
intro 20214
gen 20215
mp 903 6746 20216
intro 20217
dne 20218
intro 20219
intro 20220
gen 20221
gen 20222
gen 20223
mp 5436 20178 20224
intro 20225
= 128 127
imp 20227 89
all 20228
imp 20229 89
imp 1013 5335
all 20231
imp 20232 89
imp 930 20233
imp 20234 89
imp 20235 89
imp 1127 20236
imp 20237 89
imp 20238 89
all 20239
imp 20240 89
imp 20230 20241
imp 16893 5425
all 20243
spec 5428 5 6746
spec 20244 5 20245
spec 20242 1 20246
mp 4137 20247 16874
gen 20248
gen 20249
mp 5431 20226 20250
intro 20251
= 25 271
imp 20253 89
all 20254
imp 20255 89
imp 20256 5425
all 20257
all 20258
imp 5428 20259
all 20260
imp 19151 5425
all 20262
all 20263
ind 5428
imp 1061 5325
all 20266
imp 20267 89
imp 92 20268
imp 20269 89
imp 20270 89
imp 930 20271
imp 20272 89
spec 5423 1 6746
= 70 17
imp 20275 89
all 20276
imp 20277 89
imp 1061 1061
imp 930 20279
all 20280
imp 20281 89
imp 20278 20282
imp 20283 89
imp 20284 89
imp 4429 20285
imp 20286 89
spec 4437 5 6746
mp 19151 20288 6746
subst 2501 5 0 20289 18806
spec 5333 1 6746
subst 20287 0 5 20290 20291
mp 20273 20274 20292
intro 20293
intro 20294
gen 20295
gen 20296
mp 20264 20265 20297
imp 296 5555
= 2484 17
imp 20300 89
all 20301
imp 20302 89
imp 20303 89
imp 1068 20304
imp 20305 89
imp 1123 20306
imp 20307 89
imp 20299 20308
imp 20309 89
imp 20310 89
all 20311
spec 2518 1 6746
spec 2517 5 20313
imp 5416 89
all 20315
imp 20316 89
imp 5383 89
all 20318
= 25 278
imp 20320 89
all 20321
imp 20322 89
imp 20323 5425
= 25 291
imp 20325 89
all 20326
imp 20327 89
imp 20328 5425
all 20329
spec 20330 1 6746
spec 20324 17 20331
= 7 402
imp 20333 89
all 20334
imp 20335 89
spec 914 1 6746
spec 913 127 20337
= 128 402
imp 20339 89
all 20340
imp 20341 89
imp 1260 201
imp 5396 20343
spec 15787 17 15788
spec 20344 271 20345
mp 20307 6746 6746
intro 20347
intro 20348
mp 20309 6746 20349
intro 20350
dne 20351
= 0 17
imp 20353 89
= 2 127
imp 20355 89
all 20356
imp 20357 89
spec 16824 17 16825
spec 112 17 6746
mp 20358 20359 20360
subst 206 0 17 6746 16830
mp 296 6746 20362
intro 20363
mp 20354 20361 20364
mp 1123 20352 20365
mp 1068 6746 6746
intro 20367
intro 20368
mp 20305 20366 20369
intro 20370
dne 20371
mp 1068 20346 20372
mp 20342 20373 6746
mp 20336 20338 20374
mp 1009 20332 20375
imp 5463 5367
all 20377
imp 20378 89
imp 1127 20379
imp 20380 89
imp 20381 89
imp 1013 20382
imp 20383 89
imp 20384 89
all 20385
imp 20386 89
spec 20385 1 6746
= 17 127
imp 1508 20389
+ 4098 127
= 20391 142
imp 20392 89
all 20393
imp 20394 89
imp 20395 89
imp 2579 20396
imp 20397 89
imp 2637 20398
imp 20399 89
imp 20390 20400
imp 20401 89
imp 5463 930
imp 1127 20403
all 20404
imp 20405 89
imp 1013 20406
imp 20407 89
imp 20408 89
imp 1061 20409
imp 20410 89
imp 20411 20384
imp 20402 20412
imp 17753 13966
= 246 291
imp 20415 89
all 20416
imp 20417 89
+ 4948 17
= 20419 278
imp 20420 89
all 20421
imp 20422 89
imp 20423 89
imp 1307 20424
imp 20425 89
imp 20418 20426
imp 20427 89
imp 20414 20428
imp 20429 89
imp 16942 930
imp 1061 20431
all 20432
imp 20433 89
imp 5463 20434
imp 20435 89
imp 20436 89
imp 930 20437
imp 20438 89
imp 16942 20403
all 20440
imp 20441 89
imp 1013 20442
imp 20443 89
imp 20444 89
imp 5463 20445
imp 20446 89
imp 20439 20447
imp 20430 20448
all 20449
imp 17806 5391
= 246 539
imp 20452 89
all 20453
imp 20454 89
+ 17055 17
= 20456 127
imp 20457 89
all 20458
imp 20459 89
imp 20460 89
imp 1734 20461
imp 20462 89
imp 20455 20463
imp 20464 89
imp 20451 20465
imp 20466 89
imp 17006 930
imp 1061 20468
all 20469
imp 20470 89
imp 16942 20471
imp 20472 89
imp 20473 89
imp 930 20474
imp 20475 89
imp 17006 5344
all 20477
imp 20478 89
imp 1061 20479
imp 20480 89
imp 20481 89
imp 16942 20482
imp 20483 89
imp 20476 20484
imp 20467 20485
all 20486
all 20487
spec 5421 127 6746
spec 20488 17 20489
spec 20450 5 20490
spec 20413 1 20491
mp 5408 20492 6746
mp 5383 20493 6746
mp 5416 20388 20494
intro 20495
mp 20387 6746 20496
intro 20497
gen 20498
mp 20319 20376 20499
intro 20500
dne 20501
mp 20317 6746 20502
intro 20503
gen 20504
mp 20312 20314 20505
intro 20506
dne 20507
mp 5425 6746 20508
intro 20509
subst 20287 0 5 19480 20291
mp 20273 20274 20511
intro 20512
mp 5425 6746 20513
intro 20514
mp 19461 20510 20515
intro 20516
dne 20517
intro 20518
gen 20519
gen 20520
intro 20521
gen 20522
mp 20261 20298 20523
mp 5429 20252 20524
intro 20525
imp 1013 20403
all 20527
imp 20528 89
imp 1013 20529
imp 20530 89
imp 20531 89
imp 1127 20532
imp 20533 89
imp 20534 20384
imp 5463 5335
all 20536
imp 20537 89
imp 930 20538
imp 20539 89
imp 20540 89
imp 1013 20541
imp 20542 89
imp 1061 20403
all 20544
imp 20545 89
imp 1013 20546
imp 20547 89
imp 20548 89
imp 930 20549
imp 20550 89
imp 20543 20551
all 20552
spec 5355 17 6746
spec 20553 127 20554
spec 20535 1 20555
+ 142 4098
= 4107 20557
imp 20558 89
all 20559
imp 20560 89
imp 20561 89
all 20562
imp 20563 89
+ 142 4946
+ 278 4948
= 20565 20566
imp 20567 89
all 20568
imp 20569 89
imp 20570 89
all 20571
imp 20572 89
imp 20411 20534
imp 20573 20574
* 539 5
+ 278 20576
+ 127 17055
= 20577 20578
imp 20579 89
all 20580
imp 20581 89
imp 20582 89
all 20583
imp 20584 89
imp 1013 20431
all 20586
imp 20587 89
imp 5463 20588
imp 20589 89
imp 20590 89
imp 1127 20591
imp 20592 89
imp 20593 20439
imp 20585 20594
all 20595
+ 142 2649
= 20597 2652
imp 20598 89
all 20599
imp 20600 89
imp 20601 89
all 20602
imp 20603 89
imp 1127 20468
all 20605
imp 20606 89
imp 16942 20607
imp 20608 89
imp 20609 89
imp 1061 20610
imp 20611 89
imp 20612 20476
imp 20604 20613
all 20614
all 20615
spec 5388 127 6746
spec 20616 5 20617
spec 20596 17 20618
spec 20575 1 20619
imp 1508 2482
+ 4098 5
= 20622 142
imp 20623 89
all 20624
imp 20625 89
imp 20626 89
imp 2589 20627
imp 20628 89
imp 2637 20629
imp 20630 89
imp 20621 20631
imp 20632 89
+ 17 4946
= 20634 20566
imp 20635 89
all 20636
imp 20637 89
imp 20638 89
all 20639
imp 20640 89
imp 20633 20641
imp 1823 10354
= 2503 278
imp 20644 89
all 20645
imp 20646 89
imp 20647 89
imp 1024 20648
imp 20649 89
imp 887 20650
imp 20651 89
imp 20643 20652
imp 20653 89
+ 291 900
= 2621 20655
imp 20656 89
all 20657
imp 20658 89
imp 20659 89
all 20660
imp 20661 89
imp 20654 20662
all 20663
spec 2632 17 6746
spec 20664 127 20665
spec 20642 5 20666
mp 5408 20667 6746
mp 20564 20620 20668
mp 5383 20669 6746
mp 5375 20556 20670
intro 20671
intro 20672
gen 20673
gen 20674
gen 20675
gen 20676
mp 5422 20526 20677
intro 20678
+ 127 69
+ 0 70
= 20680 20681
imp 20682 89
all 20683
imp 20684 89
imp 20685 89
all 20686
imp 20687 89
spec 4466 1 6746
spec 4465 5 20689
+ 142 69
= 20691 20681
imp 20692 89
all 20693
imp 20694 89
imp 20695 89
all 20696
imp 20697 89
+ 142 70
= 20680 20699
imp 20700 89
all 20701
imp 20702 89
imp 20703 89
all 20704
imp 20705 89
+ 142 163
+ 278 900
= 20707 20708
imp 20709 89
all 20710
imp 20711 89
imp 20712 89
all 20713
imp 20714 89
+ 278 163
= 20716 5305
imp 20717 89
all 20718
imp 20719 89
imp 20720 89
all 20721
imp 20722 89
= 20707 5305
imp 20724 89
all 20725
imp 20726 89
imp 20727 89
all 20728
imp 20729 89
imp 20723 20730
imp 20715 20731
+ 278 2520
= 20733 2532
imp 20734 89
all 20735
imp 20736 89
imp 20737 89
all 20738
imp 20739 89
= 20733 2523
imp 20741 89
all 20742
imp 20743 89
imp 20744 89
all 20745
imp 20746 89
imp 2530 20747
imp 20740 20748
all 20749
spec 4127 1 6746
spec 4126 5 20751
spec 20750 17 20752
spec 20732 0 20753
+ 127 70
= 20691 20755
imp 20756 89
all 20757
imp 20758 89
imp 20759 89
all 20760
imp 20761 89
= 2621 20708
imp 20763 89
all 20764
imp 20765 89
imp 20766 89
all 20767
imp 20768 89
imp 20723 20769
spec 2542 1 6746
spec 2541 17 20771
spec 20770 5 20772
= 70 278
imp 20774 89
all 20775
imp 20776 89
= 4947 4958
imp 20778 89
all 20779
imp 20780 89
imp 20781 89
all 20782
imp 20783 89
imp 20784 20723
imp 20777 20785
= 900 291
imp 20787 89
all 20788
imp 20789 89
+ 127 20576
+ 17 17055
= 20791 20792
imp 20793 89
all 20794
imp 20795 89
imp 20796 89
all 20797
imp 20798 89
imp 20799 2530
imp 20790 20800
all 20801
spec 5365 1 6746
spec 5364 127 20803
spec 20802 17 20804
spec 20786 5 20805
mp 5372 6746 6746
intro 20807
intro 20808
mp 5374 6746 20809
intro 20810
dne 20811
mp 1127 6746 6746
intro 20813
intro 20814
mp 5371 20812 20815
intro 20816
dne 20817
mp 1127 20806 20818
mp 4106 20819 6746
mp 20762 20773 20820
mp 20706 20754 20821
spec 4490 1 6746
spec 4489 17 20823
mp 1061 6746 6746
intro 20825
intro 20826
mp 5374 6746 20827
intro 20828
dne 20829
mp 1061 20824 20830
mp 20698 20822 20831
mp 20688 20690 20832
mp 930 6746 20833
mp 1127 6746 20818
imp 5463 1061
imp 1013 20836
all 20837
imp 20838 89
imp 20777 20839
imp 20840 89
imp 20841 89
imp 19632 20842
mp 20841 6746 6746
intro 20844
intro 20845
mp 20843 6746 20846
intro 20847
dne 20848
mp 20838 6746 6746
intro 20850
intro 20851
mp 20840 20849 20852
intro 20853
dne 20854
spec 20837 1 20855
+ 278 69
= 20857 20681
imp 20858 89
all 20859
imp 20860 89
imp 20861 89
all 20862
imp 20863 89
spec 4465 127 20689
= 20857 20699
imp 20866 89
all 20867
imp 20868 89
imp 20869 89
all 20870
imp 20871 89
+ 291 163
= 20873 20708
imp 20874 89
all 20875
imp 20876 89
imp 20877 89
all 20878
imp 20879 89
= 20873 5305
imp 20881 89
all 20882
imp 20883 89
imp 20884 89
all 20885
imp 20886 89
imp 20723 20887
imp 20880 20888
+ 539 2520
= 20890 2532
imp 20891 89
all 20892
imp 20893 89
imp 20894 89
all 20895
imp 20896 89
= 20890 2523
imp 20898 89
all 20899
imp 20900 89
imp 20901 89
all 20902
imp 20903 89
imp 2530 20904
imp 20897 20905
all 20906
spec 4126 127 20751
spec 20907 17 20908
spec 20889 0 20909
+ 278 70
= 20691 20911
imp 20912 89
all 20913
imp 20914 89
imp 20915 89
all 20916
imp 20917 89
spec 20770 127 20772
= 70 291
imp 20920 89
all 20921
imp 20922 89
= 20577 20792
imp 20924 89
all 20925
imp 20926 89
imp 20927 89
all 20928
imp 20929 89
imp 20930 20723
imp 20923 20931
= 900 539
imp 20933 89
all 20934
imp 20935 89
+ 127 2649
= 20937 2664
imp 20938 89
all 20939
imp 20940 89
imp 20941 89
all 20942
imp 20943 89
imp 20944 2530
imp 20936 20945
all 20946
spec 5364 142 20803
spec 20947 17 20948
spec 20932 127 20949
mp 1013 20950 6746
+ 291 20576
= 20952 20792
imp 20953 89
all 20954
imp 20955 89
imp 20956 89
all 20957
imp 20958 89
+ 17 20576
+ 291 17055
= 20960 20961
imp 20962 89
all 20963
imp 20964 89
imp 20965 89
all 20966
imp 20967 89
imp 20959 20968
+ 17 2649
= 20970 2652
imp 20971 89
all 20972
imp 20973 89
imp 20974 89
all 20975
imp 20976 89
imp 20944 20977
all 20978
spec 2542 142 6746
spec 20979 127 20980
spec 20969 17 20981
mp 4956 20982 6746
mp 20573 20951 20983
mp 20918 20919 20984
mp 20872 20910 20985
mp 1061 20824 6746
mp 20698 20986 20987
mp 20864 20865 20988
mp 1127 20856 20989
mp 1013 20990 6746
intro 20991
intro 20992
gen 20993
mp 5377 20835 20994
intro 20995
mp 5380 20834 20996
intro 20997
intro 20998
intro 20999
gen 21000
gen 21001
gen 21002
gen 21003
mp 5389 20679 21004
intro 21005
+ 127 4948
= 20565 21007
imp 21008 89
all 21009
imp 21010 89
imp 21011 89
all 21012
imp 21013 89
+ 142 17055
= 20577 21015
imp 21016 89
all 21017
imp 21018 89
imp 21019 89
all 21020
imp 21021 89
+ 291 2649
+ 278 2651
= 21023 21024
imp 21025 89
all 21026
imp 21027 89
imp 21028 89
all 21029
imp 21030 89
* 539 994
+ 278 21032
= 21033 21015
imp 21034 89
all 21035
imp 21036 89
spec 21029 69 6746
* 291 69
+ 142 21039
* 291 70
+ 127 21041
= 21040 21042
spec 21035 70 6746
= 21033 1
* 17301 5
+ 142 21046
* 4392 17
+ 278 21048
= 21049 1
+ 278 17301
= 21051 1
= 20565 1
+ 127 19838
* 4392 5
+ 142 21055
= 21056 1
* 17 291
* 1 21058
+ 21059 127
* 539 163
+ 142 21061
= 1 21062
= 21062 1
+ 127 21059
spec 18714 21059 18715
= 21062 143
= 21061 1
* 291 17601
* 539 17575
= 21070 1
* 1 17301
* 5 4392
= 21073 59
* 1 539
= 17055 21075
spec 66 291 6746
spec 21076 17 21077
refl 21072
law 21079
subst 21074 17301 21058 21078 21080
* 1 291
* 21082 17
* 5 539
* 21084 1
* 5 17055
= 21085 21086
spec 85 291 17597
spec 21087 17 21088
* 4948 17
* 20576 127
= 21091 17579
spec 21076 1 21077
refl 21090
law 21094
subst 21092 4948 21082 21093 21095
= 1 21091
* 20576 1
* 539 59
= 21098 21099
* 2649 1
* 432 59
= 21101 21102
all 21103
spec 86 291 6746
spec 21104 1 21105
spec 21100 17 21106
subst 21097 21090 21069 21107 21095
subst 21071 21090 21083 21096 21108
subst 21071 21083 21072 21089 21109
subst 21071 21072 21059 21081 21110
= 21061 17055
refl 21041
law 21113
subst 21112 70 17601 18849 21114
subst 21068 21069 21059 21111 21115
refl 21042
law 21117
subst 21067 21041 21059 21116 21118
subst 21064 21065 21060 21066 21119
subst 21063 21042 21060 21120 21118
= 21056 143
= 21055 1
* 21058 1
* 127 539
* 21125 5
= 21126 1
* 17 21082
* 127 21084
= 21129 1
* 17601 291
spec 20130 291 20131
* 70 291
* 163 539
= 21134 21075
refl 21133
law 21136
subst 21135 70 17601 18849 21137
= 1 21134
spec 20007 291 20141
subst 21139 21133 21128 21140 21137
subst 21130 21133 21131 21138 21141
subst 21130 21131 21059 21132 21142
* 17 4948
* 127 20576
= 21145 900
refl 21144
law 21147
subst 21146 4948 21082 21093 21148
* 21125 1
* 127 17055
= 21150 21151
spec 20139 291 20140
spec 21152 1 21153
subst 21127 21144 21128 21149 21154
subst 21127 21128 21059 21143 21155
= 21055 64
refl 19838
law 21158
subst 21157 17301 21058 21078 21159
subst 21123 21124 21059 21156 21160
refl 21054
law 21162
subst 21122 19838 21059 21161 21163
subst 21057 21065 21060 21066 21164
subst 21057 21060 21042 21121 21165
+ 142 64
= 20565 21167
= 1 4392
refl 17301
law 21170
subst 21169 17301 278 6746 21171
refl 4099
law 21173
subst 21168 278 17301 21172 21174
subst 21053 21054 21042 21166 21175
subst 21052 4099 21042 21176 6746
+ 278 17601
= 21049 21178
refl 21047
law 21180
subst 21179 17301 278 6746 21181
subst 21050 4097 21042 21177 21182
* 5 21058
+ 21184 142
= 1 21049
+ 142 21184
spec 18905 21184 18906
= 21049 5666
= 21048 1
* 21058 5
* 21125 17
= 21192 1
* 5 291
* 17 21194
* 17 539
* 127 21196
= 21197 1
* 17610 291
= 20123 20146
spec 20008 17 20009
spec 21200 291 21201
* 69 291
* 994 539
= 21204 21075
refl 21203
law 21206
subst 21205 69 17610 19397 21207
= 1 21204
= 5437 20084
spec 20139 5 20140
spec 21210 291 21211
subst 21209 21203 21195 21212 21207
subst 21198 21203 21199 21208 21213
subst 21198 21199 21184 21202 21214
* 17 4946
* 539 17
* 127 21217
= 21218 900
spec 21076 5 21077
refl 21216
law 21221
subst 21219 4946 21194 21220 21222
spec 21152 5 21153
subst 21193 21216 21195 21223 21224
subst 21193 21195 21184 21215 21225
= 21048 17601
refl 21046
law 21228
subst 21227 17301 21058 21078 21229
subst 21190 21191 21184 21226 21230
subst 21189 21046 21184 21231 21181
subst 21050 21187 21185 21188 21232
subst 21186 21047 21185 21233 21181
= 21033 5666
= 21032 1
* 291 17610
* 539 5483
= 21238 1
* 5 17301
* 17 4392
= 21241 70
refl 21240
law 21243
subst 21242 17301 21058 21078 21244
* 21194 17
* 21196 1
* 17 17055
= 21247 21248
spec 20008 291 20009
spec 21249 17 21250
* 4946 17
* 21217 127
= 21253 17579
refl 21252
law 21255
subst 21254 4946 21194 21220 21256
= 1 21253
* 21217 1
* 539 70
= 21259 21260
spec 21104 5 21105
spec 21261 17 21262
subst 21258 21252 21237 21263 21256
subst 21239 21252 21246 21257 21264
subst 21239 21246 21240 21251 21265
subst 21239 21240 21184 21245 21266
= 21032 17055
refl 21039
law 21269
subst 21268 69 17610 19397 21270
subst 21236 21237 21184 21267 21271
refl 21040
law 21273
subst 21235 21039 21184 21272 21274
subst 21045 21187 21185 21188 21275
subst 21045 21185 21047 21234 21276
subst 21045 21047 21042 21183 21277
mp 21043 21044 21278
intro 21279
mp 21037 21038 21280
intro 21281
mp 21031 6746 21282
intro 21283
gen 21284
mp 4102 6746 21285
intro 21286
dne 21287
mp 21022 6746 21288
intro 21289
gen 21290
mp 4105 6746 21291
intro 21292
dne 21293
mp 21014 6746 21294
intro 21295
gen 21296
mp 5359 6746 21297
intro 21298
dne 21299
intro 21300
intro 21301
gen 21302
gen 21303
gen 21304
gen 21305
mp 5366 21006 21306
intro 21307
mp 5340 6746 6746
intro 21309
intro 21310
mp 5342 6746 21311
intro 21312
dne 21313
mp 930 6746 6746
intro 21315
intro 21316
mp 5339 21314 21317
intro 21318
dne 21319
mp 930 6746 21320
mp 5342 6746 20827
intro 21322
dne 21323
mp 1061 6746 21324
imp 1127 1061
imp 1013 21326
all 21327
imp 21328 89
imp 19409 21329
imp 21330 89
imp 21331 89
imp 19632 21332
mp 21331 6746 6746
intro 21334
intro 21335
mp 21333 6746 21336
intro 21337
dne 21338
mp 21328 6746 6746
intro 21340
intro 21341
mp 21330 21339 21342
intro 21343
dne 21344
spec 21327 1 21345
mp 1127 21346 6746
mp 1061 21347 6746
intro 21348
intro 21349
gen 21350
mp 5346 21325 21351
intro 21352
mp 5349 21321 21353
intro 21354
intro 21355
gen 21356
gen 21357
gen 21358
mp 5356 21308 21359
intro 21360
mp 102 6746 19943
spec 92 1 6746
mp 92 6746 21363
intro 6746
intro 21365
gen 21366
mp 5327 21364 21367
intro 21368
mp 5330 21362 21369
intro 21370
gen 21371
mp 5334 21361 21372
intro 21373
imp 934 926
spec 221 5 6746
spec 21375 1 21376
mp 215 21377 6746
imp 2127 1017
imp 147 206
imp 21380 89
imp 21379 21381
imp 21382 89
imp 21383 89
all 21384
imp 21385 89
spec 21384 1 6746
mp 5315 6746 21365
mp 132 6746 6746
intro 21389
dne 21390
intro 21391
mp 5316 21388 21392
intro 21393
mp 5319 21387 21394
intro 21395
mp 21386 6746 21396
intro 21397
gen 21398
mp 218 21378 21399
intro 21400
dne 21401
mp 5322 6746 21402
intro 21403
= 16744 5
imp 219 21405
imp 123 758
imp 21407 89
imp 21406 21408
imp 21409 89
spec 5320 0 6746
= 16746 1
spec 229 1 6746
spec 228 5 21413
mp 219 21414 6746
mp 123 21415 6746
subst 21412 1 5 21416 16750
intro 21417
mp 21406 6746 21418
intro 16830
mp 21407 21419 21420
intro 21421
mp 21410 21411 21422
intro 21423
mp 5322 6746 21424
intro 21425
mp 215 21404 21426
intro 21427
dne 21428
gen 21429
gen 21430
mp 5324 21374 21431
intro 21432
* 17 0
+ 5 21434
+ 5 70
= 21435 21436
imp 21437 89
all 21438
imp 21439 89
spec 5310 0 6746
* 5 0
+ 1 21442
= 21443 21443
spec 21438 0 6746
refl 21443
law 21446
mp 21444 21445 21447
intro 21448
mp 21440 21441 21449
intro 21450
gen 21451
gen 21452
mp 5314 21433 21453
intro 21454
imp 270 3176
all 21456
imp 21457 89
imp 1632 21458
imp 21459 89
imp 21460 89
imp 266 21461
imp 21462 89
imp 21463 89
all 21464
imp 21465 89
imp 21466 89
all 21467
imp 21468 89
imp 12887 697
imp 21470 89
imp 21471 89
imp 12861 21472
imp 21473 89
imp 21474 89
all 21475
imp 21476 89
imp 21477 89
all 21478
imp 21479 89
imp 21480 89
all 21481
imp 21482 89
imp 21483 4079
imp 21484 89
imp 21485 89
imp 21469 21486
imp 21487 89
imp 21488 89
all 21489
imp 21490 89
imp 21491 89
all 21492
imp 5286 3495
all 21494
imp 21495 89
imp 5282 21496
imp 21497 89
imp 21498 89
imp 266 21499
imp 21500 89
imp 21501 89
all 21502
imp 21503 89
imp 21504 89
all 21505
imp 21506 89
imp 270 3867
all 21508
imp 21509 89
imp 1632 21510
imp 21511 89
imp 21512 89
imp 266 21513
imp 21514 89
imp 21515 89
all 21516
imp 21517 89
imp 21518 89
all 21519
imp 21520 89
imp 12996 697
imp 21522 89
imp 21523 89
imp 12970 21524
imp 21525 89
imp 21526 89
all 21527
imp 21528 89
imp 21529 89
all 21530
imp 21531 89
imp 21532 89
all 21533
imp 21534 89
imp 21535 4079
imp 21536 89
imp 21537 89
imp 21521 21538
imp 21539 89
imp 21540 89
all 21541
imp 21542 89
imp 21543 89
all 21544
imp 21545 89
imp 21507 21546
imp 3681 3176
all 21548
imp 21549 89
imp 1718 21550
imp 21551 89
imp 21552 89
imp 266 21553
imp 21554 89
imp 21555 89
all 21556
imp 21557 89
imp 21558 89
all 21559
imp 21560 89
imp 13100 6594
imp 21562 89
imp 21563 89
all 21564
imp 21565 89
imp 21566 89
all 21567
imp 21568 89
imp 21569 89
all 21570
imp 21571 89
imp 21572 730
imp 21573 89
imp 21574 89
imp 287 21575
imp 21576 89
imp 21577 89
all 21578
imp 21579 89
imp 21580 89
all 21581
imp 21582 89
imp 2641 21583
all 21584
imp 21585 89
imp 3707 21586
imp 21587 89
imp 21588 89
imp 266 21589
imp 21590 89
imp 21591 89
all 21592
imp 21593 89
imp 21594 89
all 21595
imp 21596 89
imp 13167 16313
imp 21598 89
imp 21599 89
all 21600
imp 21601 89
imp 21602 89
all 21603
imp 21604 89
imp 21605 89
all 21606
imp 21607 89
imp 21608 4079
imp 21609 89
imp 21610 89
imp 21597 21611
imp 21612 89
imp 21613 89
all 21614
imp 21615 89
imp 21616 89
all 21617
imp 21618 89
imp 21561 21619
all 21620
spec 16437 5 16438
spec 21621 0 21622
spec 21547 1 21623
mp 5300 21624 6746
+ 0 51
spec 3 51 6746
imp 21535 1704
imp 13225 697
imp 21629 89
imp 21630 89
imp 5187 21631
imp 21632 89
imp 21633 89
all 21634
imp 21635 89
imp 21636 89
all 21637
imp 21638 89
imp 21639 89
all 21640
imp 21641 89
imp 21642 1704
all 21643
spec 5266 142 6746
spec 21644 127 21645
spec 21628 1 21646
mp 21483 21647 6746
subst 10974 1 51 21648 11035
subst 13198 21626 51 21627 21649
imp 1691 21510
imp 21651 89
imp 21652 89
imp 266 21653
imp 21654 89
imp 21655 89
all 21656
imp 21657 89
imp 21658 89
all 21659
imp 21660 89
imp 21661 206
imp 5047 6594
imp 21663 89
imp 21664 89
all 21665
imp 21666 89
imp 21667 89
all 21668
imp 21669 89
imp 21670 89
all 21671
imp 21672 89
imp 21673 730
imp 21674 89
imp 21675 89
imp 287 21676
imp 21677 89
imp 21678 89
all 21679
imp 21680 89
imp 21681 89
all 21682
imp 21683 89
imp 270 21684
all 21685
imp 21686 89
imp 1691 21687
imp 21688 89
imp 21689 89
imp 266 21690
imp 21691 89
imp 21692 89
all 21693
imp 21694 89
imp 21695 89
all 21696
imp 21697 89
imp 21698 206
all 21699
spec 5156 142 6746
spec 21700 127 21701
spec 21662 5 21702
mp 21469 21703 6746
subst 13248 5 0 21704 13304
subst 13197 2 51 21650 21705
subst 13196 8 51 21706 6746
intro 21707
mp 21484 6746 11154
intro 21709
dne 21710
mp 4078 21708 21711
intro 21712
mp 21483 6746 6746
intro 21714
intro 21715
mp 21484 6746 21716
intro 21717
dne 21718
mp 21483 21713 21719
intro 21720
mp 21485 6746 6746
intro 21722
intro 21723
mp 21487 6746 21724
intro 21725
dne 21726
mp 21485 21721 21727
intro 21728
mp 21469 6746 6746
intro 21730
intro 21731
mp 21487 6746 21732
intro 21733
dne 21734
mp 21469 21729 21735
intro 21736
mp 21488 21737 6746
mp 13405 6746 21738
intro 21739
gen 21740
mp 21490 6746 21741
intro 21742
dne 21743
mp 4260 6746 21744
intro 21745
gen 21746
mp 21493 21625 21747
intro 21748
dne 21749
intro 21750
gen 21751
gen 21752
gen 21753
mp 5304 21455 21754
intro 21755
= 127 51
= 994 1
= 13828 1
* 51 51
spec 56 51 6746
= 13828 55
mp 4260 6746 6746
intro 21763
intro 21764
mp 4261 13529 21765
intro 21766
dne 21767
refl 252
law 21769
subst 21762 5 51 21768 21770
subst 21759 21760 51 21761 21771
= 994 17601
subst 21773 17 51 13767 19404
subst 21758 252 51 21772 21774
subst 13357 69 51 21775 6746
intro 21776
mp 5250 6746 16633
intro 21778
dne 21779
mp 696 21777 21780
intro 21781
mp 5250 6746 13781
intro 21783
dne 21784
mp 5249 21782 21785
intro 21786
mp 5251 6746 6746
intro 21788
intro 21789
mp 5253 6746 21790
intro 21791
dne 21792
mp 5251 21787 21793
intro 21794
mp 5253 6746 13797
intro 21796
dne 21797
mp 5187 21795 21798
intro 21799
mp 5254 21800 6746
mp 21757 6746 21801
intro 21802
gen 21803
mp 5256 6746 21804
intro 21805
dne 21806
mp 13405 6746 21807
intro 21808
gen 21809
mp 5259 6746 21810
intro 21811
dne 21812
mp 4260 6746 21813
intro 21814
gen 21815
mp 5262 6746 21816
intro 21817
dne 21818
intro 21819
gen 21820
gen 21821
gen 21822
mp 5267 21756 21823
intro 21824
mp 5141 6746 6746
intro 21826
intro 21827
mp 5143 6746 21828
intro 21829
dne 21830
mp 5141 13910 21831
intro 21832
mp 5143 6746 13921
intro 21834
dne 21835
mp 1691 21833 21836
intro 21837
mp 5144 6746 6746
intro 21839
intro 21840
mp 5146 6746 21841
intro 21842
dne 21843
mp 5144 21838 21844
intro 21845
mp 5146 6746 13937
intro 21847
dne 21848
mp 266 21846 21849
intro 21850
mp 5147 21851 6746
mp 296 6746 21852
intro 21853
gen 21854
mp 5149 6746 21855
intro 21856
dne 21857
mp 1823 6746 21858
intro 21859
gen 21860
mp 5152 6746 21861
intro 21862
dne 21863
intro 21864
gen 21865
gen 21866
gen 21867
mp 5157 21825 21868
intro 21869
+ 760 4946
= 21871 4967
imp 21872 89
all 21873
imp 21874 89
imp 21875 89
all 21876
imp 21877 89
+ 760 4948
= 4966 21879
imp 21880 89
all 21881
imp 21882 89
imp 21883 89
all 21884
imp 21885 89
+ 5595 20576
+ 2043 17055
= 21887 21888
imp 21889 89
all 21890
imp 21891 89
imp 21892 89
all 21893
imp 21894 89
+ 2043 20576
= 21896 20792
imp 21897 89
all 21898
imp 21899 89
imp 21900 89
all 21901
imp 21902 89
= 21887 20792
imp 21904 89
all 21905
imp 21906 89
imp 21907 89
all 21908
imp 21909 89
imp 21903 21910
imp 21895 21911
+ 18531 2649
= 21913 2652
imp 21914 89
all 21915
imp 21916 89
imp 21917 89
all 21918
imp 21919 89
= 21913 2664
imp 21921 89
all 21922
imp 21923 89
imp 21924 89
all 21925
imp 21926 89
imp 20944 21927
imp 21920 21928
all 21929
+ 142 2809
= 21931 2812
imp 21932 89
all 21933
imp 21934 89
imp 21935 89
all 21936
imp 21937 89
+ 127 2809
= 21939 2823
imp 21940 89
all 21941
imp 21942 89
imp 21943 89
all 21944
imp 21945 89
= 21931 2823
imp 21947 89
all 21948
imp 21949 89
imp 21950 89
all 21951
imp 21952 89
imp 21946 21953
imp 21938 21954
all 21955
all 21956
spec 4127 142 6746
spec 21957 150 21958
spec 21930 18 21959
spec 21912 25 21960
+ 278 17055
= 20952 21962
imp 21963 89
all 21964
imp 21965 89
imp 21966 89
all 21967
imp 21968 89
+ 17090 20576
+ 17026 17055
= 21970 21971
imp 21972 89
all 21973
imp 21974 89
imp 21975 89
all 21976
imp 21977 89
imp 21969 21978
+ 539 2649
= 21980 2652
imp 21981 89
all 21982
imp 21983 89
imp 21984 89
all 21985
imp 21986 89
+ 539 17
+ 21988 2649
+ 4492 2651
= 21989 21990
imp 21991 89
all 21992
imp 21993 89
imp 21994 89
all 21995
imp 21996 89
imp 21987 21997
all 21998
+ 148 2809
+ 4492 2811
= 22000 22001
imp 22002 89
all 22003
imp 22004 89
imp 22005 89
all 22006
imp 22007 89
imp 21938 22008
all 22009
all 22010
spec 4944 142 6746
spec 22011 127 22012
spec 21999 17 22013
spec 21979 5 22014
mp 4956 22015 6746
mp 21886 21961 22016
+ 142 20576
= 22018 20578
imp 22019 89
all 22020
imp 22021 89
imp 22022 89
all 22023
imp 22024 89
+ 4468 20576
+ 4470 17055
= 22026 22027
imp 22028 89
all 22029
imp 22030 89
imp 22031 89
all 22032
imp 22033 89
imp 22025 22034
+ 278 2649
= 22036 2652
imp 22037 89
all 22038
imp 22039 89
imp 22040 89
all 22041
imp 22042 89
+ 17 278
+ 22044 2649
+ 4470 2651
= 22045 22046
imp 22047 89
all 22048
imp 22049 89
imp 22050 89
all 22051
imp 22052 89
imp 22043 22053
all 22054
+ 4468 2809
+ 4470 2811
= 22056 22057
imp 22058 89
all 22059
imp 22060 89
imp 22061 89
all 22062
imp 22063 89
imp 21938 22064
all 22065
all 22066
spec 4487 142 6746
spec 22067 5 22068
spec 22055 1 22069
spec 22035 17 22070
mp 4965 22071 6746
mp 21878 22017 22072
intro 22073
intro 22074
gen 22075
gen 22076
gen 22077
gen 22078
gen 22079
mp 4981 21870 22080
intro 22081
+ 1440 17301
= 22083 21879
imp 22084 89
all 22085
imp 22086 89
spec 21893 5 6746
spec 22085 1 6746
= 22083 1
+ 4097 17
+ 21051 127
= 22092 1
+ 4099 17
+ 20565 127
= 22095 1
+ 18838 4470
= 1 21871
= 21871 1
+ 4470 18838
+ 127 142
+ 22101 21194
= 22102 1
+ 18838 127
+ 17 22104
+ 21194 1
+ 127 22106
+ 21194 128
= 22107 22108
spec 18897 18838 18898
spec 22109 127 22110
+ 127 18838
+ 17 22112
+ 142 21194
+ 127 22114
= 22115 128
spec 18714 18838 18715
refl 22113
law 22118
subst 22116 22112 22104 22117 22119
+ 22101 1
+ 127 143
= 22121 22122
spec 18916 127 18917
spec 22123 18838 22124
subst 22103 22113 22105 22120 22125
subst 22103 22105 22097 22111 22126
+ 22101 4946
= 22128 22121
= 4948 21082
spec 66 278 6746
spec 22130 1 22131
refl 4471
law 22133
subst 22129 4098 18838 22132 22134
+ 1 4946
= 21871 22136
spec 18714 17 18715
refl 4933
law 22139
subst 22137 4492 4470 22138 22140
subst 22099 4471 22100 22135 22141
subst 22099 22100 22097 22127 22142
subst 22098 4933 22097 22143 22140
+ 22104 17
+ 21194 142
+ 22146 127
= 22147 1
+ 18838 4492
+ 21194 760
= 22150 22106
refl 22149
law 22152
subst 22151 4492 4470 22138 22153
+ 22146 1
+ 21194 143
= 22155 22156
+ 21196 5
+ 22158 1
+ 21196 8
= 22159 22160
all 22161
spec 23 18838 6746
spec 22162 127 22163
spec 22157 17 22164
subst 22148 22149 22097 22154 22165
+ 1 127
= 22095 22167
= 20565 143
subst 22169 4098 18838 22132 21174
subst 21053 22112 22104 22117 22170
refl 22094
law 22172
subst 22168 4099 22104 22171 22173
subst 22096 22145 22097 22166 22174
subst 22096 22097 4933 22144 22175
= 22092 22167
refl 22091
law 22178
subst 22177 4097 4099 6746 22179
subst 22093 22094 4933 22176 22180
* 5 278
+ 22182 4468
= 1 22092
+ 22182 142
+ 22185 17
+ 21058 278
+ 22187 127
= 22188 1
+ 22182 148
+ 21058 1440
+ 21058 1
= 22191 22192
refl 22190
law 22194
subst 22193 148 4468 18939 22195
+ 22187 1
+ 21058 5666
= 22197 22198
+ 21125 5
+ 22200 1
+ 21125 8
= 22201 22202
all 22203
spec 23 22182 6746
spec 22204 142 22205
spec 22199 17 22206
subst 22189 22190 22183 22196 22207
+ 142 22182
spec 18905 22182 18906
= 21051 5666
spec 22130 5 22131
refl 4097
law 22213
subst 22211 4096 22182 22212 22214
subst 21052 22209 22185 22210 22215
subst 22177 4097 22185 22216 22179
subst 22093 22186 22183 22208 22217
subst 22184 22091 22183 22218 22179
+ 4468 22182
+ 18818 21058
= 22221 1
+ 17 22185
+ 127 22192
+ 21058 128
= 22224 22225
spec 18897 22182 18898
spec 22226 142 22227
+ 17 22209
+ 278 21058
+ 127 22230
= 22231 128
refl 22229
law 22233
subst 22232 22209 22185 22210 22234
spec 18913 22182 18918
subst 22222 22229 22223 22235 22236
subst 22222 22223 22183 22228 22237
+ 18818 17301
= 22239 18911
refl 4469
law 22241
subst 22240 4096 22182 22212 22242
+ 1 17301
= 22083 22244
refl 4932
law 22246
subst 22245 148 4468 18939 22247
subst 22090 4469 22220 22243 22248
subst 22090 22220 22183 22238 22249
subst 22090 22183 22091 22219 22250
subst 22090 22091 4933 22181 22251
mp 4934 22089 22252
intro 22253
mp 22087 22088 22254
intro 22255
mp 21895 6746 22256
intro 22257
gen 22258
mp 4102 6746 22259
intro 22260
dne 22261
mp 21886 6746 22262
intro 22263
gen 22264
mp 4105 6746 22265
intro 22266
dne 22267
intro 22268
gen 22269
gen 22270
gen 22271
gen 22272
mp 4945 22082 22273
intro 22274
= 127 17
= 142 127
= 278 142
spec 56 142 6746
mp 13966 6746 6746
intro 22280
intro 22281
mp 13968 14562 22282
intro 22283
dne 22284
subst 21762 5 142 22285 21770
subst 21759 8463 142 22279 22286
subst 21773 17 51 14608 19404
subst 21758 252 142 22287 22288
subst 13964 69 142 22289 6746
intro 22290
mp 4809 6746 6746
intro 22292
intro 22293
mp 4811 6746 22294
intro 22295
dne 22296
mp 4809 22291 22297
intro 22298
mp 4811 6746 14623
intro 22300
dne 22301
mp 4808 22299 22302
intro 22303
mp 4812 6746 6746
intro 22305
intro 22306
mp 4814 6746 22307
intro 22308
dne 22309
mp 4812 22304 22310
intro 22311
mp 4814 6746 14639
intro 22313
dne 22314
mp 4719 22312 22315
intro 22316
mp 4815 22317 6746
mp 22278 6746 22318
intro 22319
gen 22320
mp 4817 6746 22321
intro 22322
dne 22323
mp 22277 6746 22324
intro 22325
gen 22326
mp 4820 6746 22327
intro 22328
dne 22329
mp 22276 6746 22330
intro 22331
gen 22332
mp 4823 6746 22333
intro 22334
dne 22335
intro 22336
intro 22337
gen 22338
gen 22339
gen 22340
gen 22341
mp 4931 22275 22342
intro 22343
= 2746 2846
imp 22345 89
all 22346
imp 22347 89
+ 2851 432
= 142 22349
imp 22350 89
all 22351
imp 22352 89
imp 22353 89
imp 22348 22354
imp 22355 89
= 1503 2267
imp 22357 89
all 22358
imp 22359 89
+ 2272 539
= 17 22361
imp 22362 89
all 22363
imp 22364 89
imp 22365 89
imp 22360 22366
imp 22367 89
imp 22368 89
imp 22356 22369
imp 22370 89
imp 22371 89
imp 2844 22372
imp 22373 89
imp 22374 89
imp 266 22375
imp 22376 89
imp 22377 89
imp 513 22378
imp 22379 89
imp 22380 89
all 22381
imp 22382 89
imp 22383 89
all 22384
imp 22385 89
imp 22386 89
all 22387
imp 22388 89
imp 22389 89
all 22390
imp 22391 89
imp 2895 2599
imp 22392 22393
all 22394
all 22395
all 22396
all 22397
imp 4620 22398
all 22399
= 7 2702
imp 22401 89
all 22402
imp 22403 89
imp 22404 89
imp 3897 22405
imp 22406 89
* 594 365
* 22408 142
+ 2718 22409
* 320 5
+ 22410 22411
* 320 1
+ 127 22413
= 22412 22414
imp 22415 89
all 22416
imp 22417 89
imp 22418 89
all 22419
imp 22420 89
* 2702 142
+ 2918 22422
+ 22423 22411
+ 17 22413
= 22424 22425
imp 22426 89
all 22427
imp 22428 89
imp 22429 89
all 22430
imp 22431 89
imp 22432 89
imp 22421 22433
imp 22434 89
imp 22435 89
imp 22407 22436
imp 22437 89
imp 579 22438
imp 564 22439
imp 548 22440
imp 532 22441
imp 2390 22442
all 22443
all 22444
all 22445
all 22446
all 22447
= 2746 500
imp 22449 89
all 22450
imp 22451 89
+ 505 432
= 142 22453
imp 22454 89
all 22455
imp 22456 89
imp 22457 89
imp 22452 22458
imp 22459 89
= 1503 253
imp 22461 89
all 22462
imp 22463 89
+ 258 539
= 17 22465
imp 22466 89
all 22467
imp 22468 89
imp 22469 89
imp 22464 22470
imp 22471 89
imp 22472 89
imp 22460 22473
imp 22474 89
imp 22475 89
imp 22448 22476
imp 22477 89
imp 22478 89
imp 266 22479
imp 22480 89
imp 22481 89
imp 513 22482
imp 22483 89
imp 22484 89
all 22485
imp 22486 89
imp 22487 89
all 22488
imp 22489 89
imp 22490 89
all 22491
imp 22492 89
imp 22493 89
all 22494
imp 22495 89
imp 22448 4239
imp 22497 89
imp 22498 89
imp 266 22499
imp 22500 89
imp 22501 89
imp 513 22502
imp 22503 89
imp 22504 89
all 22505
imp 22506 89
imp 22507 89
all 22508
imp 22509 89
imp 22510 89
all 22511
imp 22512 89
imp 22513 89
all 22514
imp 22515 89
imp 22516 2599
imp 22496 22517
all 22518
all 22519
all 22520
all 22521
ind 4620
imp 2390 2739
all 22524
all 22525
all 22526
all 22527
all 22528
imp 22529 13384
imp 22530 89
imp 22531 89
imp 266 22532
imp 22533 89
imp 22534 89
imp 513 22535
imp 22536 89
imp 22537 89
all 22538
imp 22539 89
imp 22540 89
all 22541
imp 22542 89
imp 22543 89
all 22544
imp 22545 89
imp 22546 89
all 22547
imp 22548 89
imp 22549 13407
= 7 2706
imp 22551 89
all 22552
imp 22553 89
imp 22554 89
imp 4996 22555
imp 22556 89
* 2706 278
* 594 320
* 22559 142
+ 22558 22560
* 580 5
+ 22561 22562
* 580 1
+ 127 22564
= 22563 22565
imp 22566 89
all 22567
imp 22568 89
imp 22569 89
all 22570
imp 22571 89
* 2706 142
+ 2701 22573
+ 22574 22562
+ 17 22564
= 22575 22576
imp 22577 89
all 22578
imp 22579 89
imp 22580 89
all 22581
imp 22582 89
imp 22583 89
imp 22572 22584
imp 22585 89
imp 22586 89
imp 22557 22587
imp 22588 89
imp 579 22589
imp 564 22590
imp 548 22591
imp 532 22592
imp 2390 22593
all 22594
all 22595
all 22596
all 22597
all 22598
imp 22599 4239
imp 22600 89
imp 22601 89
imp 266 22602
imp 22603 89
imp 22604 89
imp 513 22605
imp 22606 89
imp 22607 89
all 22608
imp 22609 89
imp 22610 89
all 22611
imp 22612 89
imp 22613 89
all 22614
imp 22615 89
imp 22616 89
all 22617
imp 22618 89
imp 22619 4262
all 22620
= 7 580
imp 22622 89
all 22623
imp 22624 89
imp 22625 89
imp 3350 22626
imp 22627 89
* 580 278
+ 22629 4171
* 598 5
+ 22630 22631
* 598 1
+ 127 22633
= 22632 22634
imp 22635 89
all 22636
imp 22637 89
imp 22638 89
all 22639
imp 22640 89
* 580 142
+ 4184 22642
+ 22643 22631
+ 17 22633
= 22644 22645
imp 22646 89
all 22647
imp 22648 89
imp 22649 89
all 22650
imp 22651 89
imp 22652 89
imp 22641 22653
imp 22654 89
imp 22655 89
imp 22628 22656
imp 22657 89
imp 579 22658
imp 564 22659
imp 548 22660
imp 532 22661
imp 2390 22662
all 22663
all 22664
all 22665
all 22666
all 22667
imp 22668 4239
imp 22669 89
imp 22670 89
imp 266 22671
imp 22672 89
imp 22673 89
imp 513 22674
imp 22675 89
imp 22676 89
all 22677
imp 22678 89
imp 22679 89
all 22680
imp 22681 89
imp 22682 89
all 22683
imp 22684 89
imp 22685 89
all 22686
imp 22687 89
imp 22688 4262
all 22689
all 22690
= 7 598
imp 22692 89
all 22693
imp 22694 89
imp 22695 89
imp 3028 22696
imp 22697 89
* 3402 5
+ 4172 22699
* 3402 1
+ 127 22701
= 22700 22702
imp 22703 89
all 22704
imp 22705 89
imp 22706 89
all 22707
imp 22708 89
+ 4186 22699
+ 17 22701
= 22710 22711
imp 22712 89
all 22713
imp 22714 89
imp 22715 89
all 22716
imp 22717 89
imp 22718 89
imp 22709 22719
imp 22720 89
imp 22721 89
imp 22698 22722
imp 22723 89
imp 579 22724
imp 564 22725
imp 548 22726
imp 532 22727
imp 2390 22728
all 22729
all 22730
all 22731
all 22732
all 22733
imp 22734 4239
imp 22735 89
imp 22736 89
imp 266 22737
imp 22738 89
imp 22739 89
imp 513 22740
imp 22741 89
imp 22742 89
all 22743
imp 22744 89
imp 22745 89
all 22746
imp 22747 89
imp 22748 89
all 22749
imp 22750 89
imp 22751 89
all 22752
imp 22753 89
imp 22754 4262
all 22755
all 22756
all 22757
spec 4267 291 6746
spec 22758 278 22759
spec 22691 142 22760
spec 22621 5 22761
spec 22550 1 22762
mp 22516 22763 6746
mp 4261 22764 21765
intro 22765
dne 22766
subst 2501 5 51 22767 18806
imp 21757 5446
= 290 500
imp 22770 89
all 22771
imp 22772 89
+ 505 288
= 142 22774
imp 22775 89
all 22776
imp 22777 89
imp 22778 89
imp 22773 22779
imp 22780 89
imp 22781 4236
imp 22782 89
imp 22783 89
imp 22529 22784
imp 22785 89
imp 22786 89
imp 266 22787
imp 22788 89
imp 22789 89
imp 513 22790
imp 22791 89
imp 22792 89
all 22793
imp 22794 89
imp 22795 89
all 22796
imp 22797 89
imp 22798 89
all 22799
imp 22800 89
imp 22801 89
all 22802
imp 22803 89
= 142 51
imp 22805 207
imp 22806 89
imp 22804 22807
spec 22621 127 22761
spec 22808 17 22809
mp 22496 22810 6746
mp 21757 6746 6746
intro 22812
intro 22813
mp 22769 22811 22814
intro 22815
dne 22816
subst 13357 51 5 22768 22817
mp 2595 6746 22818
mp 4261 22764 13532
intro 22820
dne 22821
subst 5555 1 0 22822 11420
mp 296 6746 6746
intro 22824
intro 22825
mp 22769 22811 22826
intro 22827
dne 22828
subst 13196 0 1 22823 22829
mp 2596 22819 22830
intro 22831
intro 22832
intro 22833
gen 22834
gen 22835
gen 22836
gen 22837
mp 22522 22523 22838
* 594 2706
* 22840 142
+ 22629 22841
+ 22842 22631
= 22843 22634
imp 22844 89
all 22845
imp 22846 89
imp 22847 89
all 22848
imp 22849 89
+ 22558 22642
+ 22851 22631
= 22852 22645
imp 22853 89
all 22854
imp 22855 89
imp 22856 89
all 22857
imp 22858 89
imp 22859 89
imp 22850 22860
imp 22861 89
imp 22862 89
imp 22628 22863
imp 22864 89
imp 579 22865
imp 564 22866
imp 548 22867
imp 532 22868
imp 3979 22869
all 22870
all 22871
all 22872
all 22873
all 22874
imp 22875 4043
imp 22876 89
imp 22877 89
imp 266 22878
imp 22879 89
imp 22880 89
imp 513 22881
imp 22882 89
imp 22883 89
all 22884
imp 22885 89
imp 22886 89
all 22887
imp 22888 89
imp 22889 89
all 22890
imp 22891 89
imp 22892 89
all 22893
imp 22894 89
= 639 640
imp 22896 89
all 22897
imp 22898 89
= 364 640
imp 22900 89
all 22901
imp 22902 89
imp 22903 89
imp 22899 22904
imp 22905 89
* 640 127
* 594 288
* 22908 17
+ 22907 22909
* 1442 5
+ 22910 22911
+ 539 17396
= 22912 22913
imp 22914 89
all 22915
imp 22916 89
imp 22917 89
all 22918
imp 22919 89
* 288 127
* 640 17
+ 22921 22922
+ 22923 22911
+ 291 17396
= 22924 22925
imp 22926 89
all 22927
imp 22928 89
imp 22929 89
all 22930
imp 22931 89
imp 22932 89
imp 22920 22933
imp 22934 89
imp 22935 89
imp 22906 22936
imp 22937 89
imp 22938 89
imp 22895 22939
imp 22940 89
imp 22941 89
all 22942
imp 22943 89
imp 22944 89
all 22945
= 364 366
imp 22947 89
all 22948
imp 22949 89
imp 22950 22593
all 22951
all 22952
all 22953
all 22954
all 22955
* 1945 127
s 22957
= 290 22958
imp 22959 89
all 22960
imp 22961 89
* 1 22958
+ 22963 288
= 142 22964
imp 22965 89
all 22966
imp 22967 89
imp 22968 89
imp 22962 22969
imp 22970 89
imp 22971 2340
imp 22972 89
imp 22973 89
imp 22956 22974
imp 22975 89
imp 22976 89
imp 266 22977
imp 22978 89
imp 22979 89
imp 513 22980
imp 22981 89
imp 22982 89
all 22983
imp 22984 89
imp 22985 89
all 22986
imp 22987 89
imp 22988 89
all 22989
imp 22990 89
imp 22991 89
all 22992
imp 22993 89
* 598 278
* 594 580
* 22996 142
+ 22995 22997
+ 22998 22699
= 22999 22702
imp 23000 89
all 23001
imp 23002 89
imp 23003 89
all 23004
imp 23005 89
* 598 142
+ 22629 23007
+ 23008 22699
= 23009 22711
imp 23010 89
all 23011
imp 23012 89
imp 23013 89
all 23014
imp 23015 89
imp 23016 89
imp 23006 23017
imp 23018 89
imp 23019 89
imp 22698 23020
imp 23021 89
imp 579 23022
imp 564 23023
imp 548 23024
imp 532 23025
imp 14749 23026
all 23027
all 23028
all 23029
all 23030
all 23031
imp 23032 14773
imp 23033 89
imp 23034 89
imp 266 23035
imp 23036 89
imp 23037 89
imp 513 23038
imp 23039 89
imp 23040 89
all 23041
imp 23042 89
imp 23043 89
all 23044
imp 23045 89
imp 23046 89
all 23047
imp 23048 89
imp 23049 89
all 23050
imp 23051 89
= 1503 1442
imp 23053 89
all 23054
imp 23055 89
= 440 1442
imp 23057 89
all 23058
imp 23059 89
imp 23060 89
imp 23056 23061
imp 23062 89
* 1442 127
* 594 640
* 23065 17
+ 23064 23066
* 304 5
+ 23067 23068
* 304 1
+ 432 23070
= 23069 23071
imp 23072 89
all 23073
imp 23074 89
imp 23075 89
all 23076
imp 23077 89
* 1442 17
+ 22907 23079
+ 23080 23068
+ 142 23070
= 23081 23082
imp 23083 89
all 23084
imp 23085 89
imp 23086 89
all 23087
imp 23088 89
imp 23089 89
imp 23078 23090
imp 23091 89
imp 23092 89
imp 23063 23093
imp 23094 89
imp 23095 89
imp 23052 23096
imp 23097 89
imp 23098 89
all 23099
imp 23100 89
imp 23101 89
all 23102
imp 23103 89
imp 22994 23104
imp 4724 22869
all 23106
all 23107
all 23108
all 23109
all 23110
imp 23111 4788
imp 23112 89
imp 23113 89
imp 266 23114
imp 23115 89
imp 23116 89
imp 513 23117
imp 23118 89
imp 23119 89
all 23120
imp 23121 89
imp 23122 89
all 23123
imp 23124 89
imp 23125 89
all 23126
imp 23127 89
imp 23128 89
all 23129
imp 23130 89
= 7 3402
imp 23132 89
all 23133
imp 23134 89
imp 23135 89
imp 3722 23136
imp 23137 89
* 3402 278
* 594 598
* 23140 142
+ 23139 23141
* 3081 5
+ 23142 23143
* 3081 1
+ 127 23145
= 23144 23146
imp 23147 89
all 23148
imp 23149 89
imp 23150 89
all 23151
imp 23152 89
* 3402 142
+ 22995 23154
+ 23155 23143
+ 17 23145
= 23156 23157
imp 23158 89
all 23159
imp 23160 89
imp 23161 89
all 23162
imp 23163 89
imp 23164 89
imp 23153 23165
imp 23166 89
imp 23167 89
imp 23138 23168
imp 23169 89
imp 579 23170
imp 564 23171
imp 548 23172
imp 532 23173
imp 14982 23174
all 23175
all 23176
all 23177
all 23178
all 23179
imp 23180 15006
imp 23181 89
imp 23182 89
imp 266 23183
imp 23184 89
imp 23185 89
imp 513 23186
imp 23187 89
imp 23188 89
all 23189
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
= 403 304
imp 23201 89
all 23202
imp 23203 89
= 440 304
imp 23205 89
all 23206
imp 23207 89
imp 23208 89
imp 23204 23209
imp 23210 89
* 304 127
* 2399 17
+ 23212 23213
+ 23214 2402
+ 278 2404
= 23215 23216
imp 23217 89
all 23218
imp 23219 89
imp 23220 89
all 23221
imp 23222 89
* 304 17
+ 23064 23224
+ 23225 2402
+ 142 2404
= 23226 23227
imp 23228 89
all 23229
imp 23230 89
imp 23231 89
all 23232
imp 23233 89
imp 23234 89
imp 23223 23235
imp 23236 89
imp 23237 89
imp 23211 23238
imp 23239 89
imp 23240 89
imp 23200 23241
imp 23242 89
imp 23243 89
all 23244
imp 23245 89
imp 23246 89
all 23247
imp 23248 89
imp 23131 23249
all 23250
imp 4272 23026
all 23252
all 23253
all 23254
all 23255
all 23256
imp 23257 4313
imp 23258 89
imp 23259 89
imp 266 23260
imp 23261 89
imp 23262 89
imp 513 23263
imp 23264 89
imp 23265 89
all 23266
imp 23267 89
imp 23268 89
all 23269
imp 23270 89
imp 23271 89
all 23272
imp 23273 89
imp 23274 89
all 23275
imp 23276 89
= 7 3081
imp 23278 89
all 23279
imp 23280 89
imp 23281 89
imp 13050 23282
imp 23283 89
* 3081 278
* 594 3402
* 23286 142
+ 23285 23287
* 3094 5
+ 23288 23289
* 3094 1
+ 127 23291
= 23290 23292
imp 23293 89
all 23294
imp 23295 89
imp 23296 89
all 23297
imp 23298 89
* 3081 142
+ 23139 23300
+ 23301 23289
+ 17 23291
= 23302 23303
imp 23304 89
all 23305
imp 23306 89
imp 23307 89
all 23308
imp 23309 89
imp 23310 89
imp 23299 23311
imp 23312 89
imp 23313 89
imp 23284 23314
imp 23315 89
imp 579 23316
imp 564 23317
imp 548 23318
imp 532 23319
imp 2693 23320
all 23321
all 23322
all 23323
all 23324
all 23325
imp 23326 4348
imp 23327 89
imp 23328 89
imp 266 23329
imp 23330 89
imp 23331 89
imp 513 23332
imp 23333 89
imp 23334 89
all 23335
imp 23336 89
imp 23337 89
all 23338
imp 23339 89
imp 23340 89
all 23341
imp 23342 89
imp 23343 89
all 23344
imp 23345 89
= 403 1522
imp 23347 89
all 23348
imp 23349 89
= 440 1522
imp 23351 89
all 23352
imp 23353 89
imp 23354 89
imp 23350 23355
imp 23356 89
* 1522 127
* 594 304
* 23359 17
+ 23358 23360
* 394 5
+ 23361 23362
* 394 1
+ 278 23364
= 23363 23365
imp 23366 89
all 23367
imp 23368 89
imp 23369 89
all 23370
imp 23371 89
* 1522 17
+ 23212 23373
+ 23374 23362
+ 142 23364
= 23375 23376
imp 23377 89
all 23378
imp 23379 89
imp 23380 89
all 23381
imp 23382 89
imp 23383 89
imp 23372 23384
imp 23385 89
imp 23386 89
imp 23357 23387
imp 23388 89
imp 23389 89
imp 23346 23390
imp 23391 89
imp 23392 89
all 23393
imp 23394 89
imp 23395 89
all 23396
imp 23397 89
imp 23277 23398
all 23399
all 23400
+ 23139 2920
+ 23402 23143
= 23403 23146
imp 23404 89
all 23405
imp 23406 89
imp 23407 89
all 23408
imp 23409 89
+ 2933 23154
+ 23411 23143
= 23412 23157
imp 23413 89
all 23414
imp 23415 89
imp 23416 89
all 23417
imp 23418 89
imp 23419 89
imp 23410 23420
imp 23421 89
imp 23422 89
imp 23138 23423
imp 23424 89
imp 579 23425
imp 564 23426
imp 548 23427
imp 532 23428
imp 4272 23429
all 23430
all 23431
all 23432
all 23433
all 23434
imp 23435 4313
imp 23436 89
imp 23437 89
imp 266 23438
imp 23439 89
imp 23440 89
imp 513 23441
imp 23442 89
imp 23443 89
all 23444
imp 23445 89
imp 23446 89
all 23447
imp 23448 89
imp 23449 89
all 23450
imp 23451 89
imp 23452 89
all 23453
imp 23454 89
= 7 3094
imp 23456 89
all 23457
imp 23458 89
imp 23459 89
imp 14832 23460
imp 23461 89
* 3094 278
+ 23463 2704
* 3785 5
+ 23464 23465
* 3785 1
+ 127 23467
= 23466 23468
imp 23469 89
all 23470
imp 23471 89
imp 23472 89
all 23473
imp 23474 89
* 3094 142
+ 2718 23476
+ 23477 23465
+ 17 23467
= 23478 23479
imp 23480 89
all 23481
imp 23482 89
imp 23483 89
all 23484
imp 23485 89
imp 23486 89
imp 23475 23487
imp 23488 89
imp 23489 89
imp 23462 23490
imp 23491 89
imp 579 23492
imp 564 23493
imp 548 23494
imp 532 23495
imp 2693 23496
all 23497
all 23498
all 23499
all 23500
all 23501
imp 23502 4348
imp 23503 89
imp 23504 89
imp 266 23505
imp 23506 89
imp 23507 89
imp 513 23508
imp 23509 89
imp 23510 89
all 23511
imp 23512 89
imp 23513 89
all 23514
imp 23515 89
imp 23516 89
all 23517
imp 23518 89
imp 23519 89
all 23520
imp 23521 89
= 403 394
imp 23523 89
all 23524
imp 23525 89
= 440 394
imp 23527 89
all 23528
imp 23529 89
imp 23530 89
imp 23526 23531
imp 23532 89
* 394 127
+ 23534 4381
+ 23535 4173
+ 278 4175
= 23536 23537
imp 23538 89
all 23539
imp 23540 89
imp 23541 89
all 23542
imp 23543 89
* 394 17
+ 4392 23545
+ 23546 4173
+ 142 4175
= 23547 23548
imp 23549 89
all 23550
imp 23551 89
imp 23552 89
all 23553
imp 23554 89
imp 23555 89
imp 23544 23556
imp 23557 89
imp 23558 89
imp 23533 23559
imp 23560 89
imp 23561 89
imp 23522 23562
imp 23563 89
imp 23564 89
all 23565
imp 23566 89
imp 23567 89
all 23568
imp 23569 89
imp 23455 23570
all 23571
all 23572
all 23573
+ 2921 23289
= 23575 23292
imp 23576 89
all 23577
imp 23578 89
imp 23579 89
all 23580
imp 23581 89
+ 2935 23289
= 23583 23303
imp 23584 89
all 23585
imp 23586 89
imp 23587 89
all 23588
imp 23589 89
imp 23590 89
imp 23582 23591
imp 23592 89
imp 23593 89
imp 23284 23594
imp 23595 89
imp 579 23596
imp 564 23597
imp 548 23598
imp 532 23599
imp 4272 23600
all 23601
all 23602
all 23603
all 23604
all 23605
imp 23606 4313
imp 23607 89
imp 23608 89
imp 266 23609
imp 23610 89
imp 23611 89
imp 513 23612
imp 23613 89
imp 23614 89
all 23615
imp 23616 89
imp 23617 89
all 23618
imp 23619 89
imp 23620 89
all 23621
imp 23622 89
imp 23623 89
all 23624
imp 23625 89
= 7 3785
imp 23627 89
all 23628
imp 23629 89
imp 23630 89
imp 15120 23631
imp 23632 89
* 6534 5
+ 2705 23634
* 6534 1
+ 127 23636
= 23635 23637
imp 23638 89
all 23639
imp 23640 89
imp 23641 89
all 23642
imp 23643 89
+ 2720 23634
+ 17 23636
= 23645 23646
imp 23647 89
all 23648
imp 23649 89
imp 23650 89
all 23651
imp 23652 89
imp 23653 89
imp 23644 23654
imp 23655 89
imp 23656 89
imp 23633 23657
imp 23658 89
imp 579 23659
imp 564 23660
imp 548 23661
imp 532 23662
imp 2693 23663
all 23664
all 23665
all 23666
all 23667
all 23668
imp 23669 4348
imp 23670 89
imp 23671 89
imp 266 23672
imp 23673 89
imp 23674 89
imp 513 23675
imp 23676 89
imp 23677 89
all 23678
imp 23679 89
imp 23680 89
all 23681
imp 23682 89
imp 23683 89
all 23684
imp 23685 89
imp 23686 89
all 23687
imp 23688 89
= 403 365
imp 23690 89
all 23691
imp 23692 89
= 440 365
imp 23694 89
all 23695
imp 23696 89
imp 23697 89
imp 23693 23698
imp 23699 89
+ 4382 2922
+ 278 2924
= 23701 23702
imp 23703 89
all 23704
imp 23705 89
imp 23706 89
all 23707
imp 23708 89
+ 4394 2922
+ 142 2924
= 23710 23711
imp 23712 89
all 23713
imp 23714 89
imp 23715 89
all 23716
imp 23717 89
imp 23718 89
imp 23709 23719
imp 23720 89
imp 23721 89
imp 23700 23722
imp 23723 89
imp 23724 89
imp 23689 23725
imp 23726 89
imp 23727 89
all 23728
imp 23729 89
imp 23730 89
all 23731
imp 23732 89
imp 23626 23733
all 23734
all 23735
all 23736
all 23737
spec 4424 539 6746
spec 23738 291 23739
spec 23574 278 23740
spec 23401 142 23741
spec 23251 127 23742
spec 23105 17 23743
mp 22392 23744 6746
imp 2595 89
imp 13962 23746
imp 23747 89
imp 13962 89
imp 13963 23749
imp 23750 89
= 639 304
imp 23752 89
all 23753
imp 23754 89
imp 2910 89
imp 23755 23756
imp 23757 89
+ 539 2404
= 23215 23759
imp 23760 89
all 23761
imp 23762 89
imp 23763 89
all 23764
imp 23765 89
+ 291 2404
= 23226 23767
imp 23768 89
all 23769
imp 23770 89
imp 23771 89
all 23772
imp 23773 89
imp 23774 89
imp 23766 23775
imp 23776 89
imp 23777 89
imp 23758 23778
imp 23779 89
imp 23780 89
imp 23200 23781
imp 23782 89
imp 23783 89
all 23784
imp 23785 89
imp 23786 89
all 23787
= 2746 4772
imp 23789 89
all 23790
imp 23791 89
+ 4777 432
= 142 23793
imp 23794 89
all 23795
imp 23796 89
imp 23797 89
imp 23792 23798
imp 23799 89
= 1503 2017
imp 23801 89
all 23802
imp 23803 89
+ 2022 539
= 17 23805
imp 23806 89
all 23807
imp 23808 89
imp 23809 89
imp 23804 23810
imp 23811 89
imp 23812 89
imp 23800 23813
imp 23814 89
imp 23815 89
imp 23111 23816
imp 23817 89
imp 23818 89
imp 266 23819
imp 23820 89
imp 23821 89
imp 513 23822
imp 23823 89
imp 23824 89
all 23825
imp 23826 89
imp 23827 89
all 23828
imp 23829 89
imp 23830 89
all 23831
imp 23832 89
imp 23833 89
all 23834
imp 23835 89
imp 11831 23026
all 23837
all 23838
all 23839
all 23840
all 23841
= 290 11839
imp 23843 89
all 23844
imp 23845 89
+ 11844 288
= 142 23847
imp 23848 89
all 23849
imp 23850 89
imp 23851 89
imp 23846 23852
imp 23853 89
imp 23854 5838
imp 23855 89
imp 23856 89
imp 23842 23857
imp 23858 89
imp 23859 89
imp 266 23860
imp 23861 89
imp 23862 89
imp 513 23863
imp 23864 89
imp 23865 89
all 23866
imp 23867 89
imp 23868 89
all 23869
imp 23870 89
imp 23871 89
all 23872
imp 23873 89
imp 23874 89
all 23875
imp 23876 89
imp 15270 23320
all 23878
all 23879
all 23880
all 23881
all 23882
imp 23883 15294
imp 23884 89
imp 23885 89
imp 266 23886
imp 23887 89
imp 23888 89
imp 513 23889
imp 23890 89
imp 23891 89
all 23892
imp 23893 89
imp 23894 89
all 23895
imp 23896 89
imp 23897 89
all 23898
imp 23899 89
imp 23900 89
all 23901
imp 23902 89
= 1503 1522
imp 23904 89
all 23905
imp 23906 89
imp 23907 23355
imp 23908 89
+ 432 23364
= 23363 23910
imp 23911 89
all 23912
imp 23913 89
imp 23914 89
all 23915
imp 23916 89
imp 23917 23384
imp 23918 89
imp 23919 89
imp 23909 23920
imp 23921 89
imp 23922 89
imp 23903 23923
imp 23924 89
imp 23925 89
all 23926
imp 23927 89
imp 23928 89
all 23929
imp 23930 89
imp 23877 23931
imp 8453 23174
all 23933
all 23934
all 23935
all 23936
all 23937
imp 23938 14173
imp 23939 89
imp 23940 89
imp 266 23941
imp 23942 89
imp 23943 89
imp 513 23944
imp 23945 89
imp 23946 89
all 23947
imp 23948 89
imp 23949 89
all 23950
imp 23951 89
imp 23952 89
all 23953
imp 23954 89
imp 23955 89
all 23956
imp 23957 89
* 594 3081
* 23959 142
+ 23463 23960
+ 23961 23465
= 23962 23468
imp 23963 89
all 23964
imp 23965 89
imp 23966 89
all 23967
imp 23968 89
+ 23285 23476
+ 23970 23465
= 23971 23479
imp 23972 89
all 23973
imp 23974 89
imp 23975 89
all 23976
imp 23977 89
imp 23978 89
imp 23969 23979
imp 23980 89
imp 23981 89
imp 23462 23982
imp 23983 89
imp 579 23984
imp 564 23985
imp 548 23986
imp 532 23987
imp 15510 23988
all 23989
all 23990
all 23991
all 23992
all 23993
imp 23994 15534
imp 23995 89
imp 23996 89
imp 266 23997
imp 23998 89
imp 23999 89
imp 513 24000
imp 24001 89
imp 24002 89
all 24003
imp 24004 89
imp 24005 89
all 24006
imp 24007 89
imp 24008 89
all 24009
imp 24010 89
imp 24011 89
all 24012
imp 24013 89
* 4170 17
+ 23534 24015
+ 24016 4173
= 24017 23537
imp 24018 89
all 24019
imp 24020 89
imp 24021 89
all 24022
imp 24023 89
+ 23358 23545
+ 24025 4173
= 24026 23548
imp 24027 89
all 24028
imp 24029 89
imp 24030 89
all 24031
imp 24032 89
imp 24033 89
imp 24024 24034
imp 24035 89
imp 24036 89
imp 23533 24037
imp 24038 89
imp 24039 89
imp 24014 24040
imp 24041 89
imp 24042 89
all 24043
imp 24044 89
imp 24045 89
all 24046
imp 24047 89
imp 23958 24048
all 24049
imp 4272 23320
all 24051
all 24052
all 24053
all 24054
all 24055
imp 24056 4313
imp 24057 89
imp 24058 89
imp 266 24059
imp 24060 89
imp 24061 89
imp 513 24062
imp 24063 89
imp 24064 89
all 24065
imp 24066 89
imp 24067 89
all 24068
imp 24069 89
imp 24070 89
all 24071
imp 24072 89
imp 24073 89
all 24074
imp 24075 89
* 3785 278
* 594 3094
* 24078 142
+ 24077 24079
+ 24080 23634
= 24081 23637
imp 24082 89
all 24083
imp 24084 89
imp 24085 89
all 24086
imp 24087 89
* 3785 142
+ 23463 24089
+ 24090 23634
= 24091 23646
imp 24092 89
all 24093
imp 24094 89
imp 24095 89
all 24096
imp 24097 89
imp 24098 89
imp 24088 24099
imp 24100 89
imp 24101 89
imp 23633 24102
imp 24103 89
imp 579 24104
imp 564 24105
imp 548 24106
imp 532 24107
imp 2693 24108
all 24109
all 24110
all 24111
all 24112
all 24113
imp 24114 4348
imp 24115 89
imp 24116 89
imp 266 24117
imp 24118 89
imp 24119 89
imp 513 24120
imp 24121 89
imp 24122 89
all 24123
imp 24124 89
imp 24125 89
all 24126
imp 24127 89
imp 24128 89
all 24129
imp 24130 89
imp 24131 89
all 24132
imp 24133 89
* 365 127
* 2919 17
+ 24135 24136
+ 24137 2922
= 24138 23702
imp 24139 89
all 24140
imp 24141 89
imp 24142 89
all 24143
imp 24144 89
* 365 17
+ 23534 24146
+ 24147 2922
= 24148 23711
imp 24149 89
all 24150
imp 24151 89
imp 24152 89
all 24153
imp 24154 89
imp 24155 89
imp 24145 24156
imp 24157 89
imp 24158 89
imp 23700 24159
imp 24160 89
imp 24161 89
imp 24134 24162
imp 24163 89
imp 24164 89
all 24165
imp 24166 89
imp 24167 89
all 24168
imp 24169 89
imp 24076 24170
all 24171
all 24172
+ 23463 2920
+ 24174 23465
= 24175 23468
imp 24176 89
all 24177
imp 24178 89
imp 24179 89
all 24180
imp 24181 89
+ 2933 23476
+ 24183 23465
= 24184 23479
imp 24185 89
all 24186
imp 24187 89
imp 24188 89
all 24189
imp 24190 89
imp 24191 89
imp 24182 24192
imp 24193 89
imp 24194 89
imp 23462 24195
imp 24196 89
imp 579 24197
imp 564 24198
imp 548 24199
imp 532 24200
imp 4272 24201
all 24202
all 24203
all 24204
all 24205
all 24206
imp 24207 4313
imp 24208 89
imp 24209 89
imp 266 24210
imp 24211 89
imp 24212 89
imp 513 24213
imp 24214 89
imp 24215 89
all 24216
imp 24217 89
imp 24218 89
all 24219
imp 24220 89
imp 24221 89
all 24222
imp 24223 89
imp 24224 89
all 24225
imp 24226 89
= 7 6534
imp 24228 89
all 24229
imp 24230 89
imp 24231 89
imp 15360 24232
imp 24233 89
* 6534 278
+ 24235 2704
* 6645 5
+ 24236 24237
* 6645 1
+ 127 24239
= 24238 24240
imp 24241 89
all 24242
imp 24243 89
imp 24244 89
all 24245
imp 24246 89
* 6534 142
+ 2718 24248
+ 24249 24237
+ 17 24239
= 24250 24251
imp 24252 89
all 24253
imp 24254 89
imp 24255 89
all 24256
imp 24257 89
imp 24258 89
imp 24247 24259
imp 24260 89
imp 24261 89
imp 24234 24262
imp 24263 89
imp 579 24264
imp 564 24265
imp 548 24266
imp 532 24267
imp 2693 24268
all 24269
all 24270
all 24271
all 24272
all 24273
imp 24274 4348
imp 24275 89
imp 24276 89
imp 266 24277
imp 24278 89
imp 24279 89
imp 513 24280
imp 24281 89
imp 24282 89
all 24283
imp 24284 89
imp 24285 89
all 24286
imp 24287 89
imp 24288 89
all 24289
imp 24290 89
imp 24291 89
all 24292
imp 24293 89
= 403 2702
imp 24295 89
all 24296
imp 24297 89
= 440 2702
imp 24299 89
all 24300
imp 24301 89
imp 24302 89
imp 24298 24303
imp 24304 89
* 2702 127
+ 24306 4381
+ 24307 22411
+ 278 22413
= 24308 24309
imp 24310 89
all 24311
imp 24312 89
imp 24313 89
all 24314
imp 24315 89
* 2702 17
+ 4392 24317
+ 24318 22411
+ 142 22413
= 24319 24320
imp 24321 89
all 24322
imp 24323 89
imp 24324 89
all 24325
imp 24326 89
imp 24327 89
imp 24316 24328
imp 24329 89
imp 24330 89
imp 24305 24331
imp 24332 89
imp 24333 89
imp 24294 24334
imp 24335 89
imp 24336 89
all 24337
imp 24338 89
imp 24339 89
all 24340
imp 24341 89
imp 24227 24342
all 24343
all 24344
all 24345
+ 2921 23634
= 24347 23637
imp 24348 89
all 24349
imp 24350 89
imp 24351 89
all 24352
imp 24353 89
+ 2935 23634
= 24355 23646
imp 24356 89
all 24357
imp 24358 89
imp 24359 89
all 24360
imp 24361 89
imp 24362 89
imp 24354 24363
imp 24364 89
imp 24365 89
imp 23633 24366
imp 24367 89
imp 579 24368
imp 564 24369
imp 548 24370
imp 532 24371
imp 4272 24372
all 24373
all 24374
all 24375
all 24376
all 24377
imp 24378 4313
imp 24379 89
imp 24380 89
imp 266 24381
imp 24382 89
imp 24383 89
imp 513 24384
imp 24385 89
imp 24386 89
all 24387
imp 24388 89
imp 24389 89
all 24390
imp 24391 89
imp 24392 89
all 24393
imp 24394 89
imp 24395 89
all 24396
imp 24397 89
= 184 6645
imp 24399 89
all 24400
imp 24401 89
= 7 6645
imp 24403 89
all 24404
imp 24405 89
imp 24406 89
imp 24402 24407
imp 24408 89
* 6951 5
+ 2705 24410
* 6951 1
+ 127 24412
= 24411 24413
imp 24414 89
all 24415
imp 24416 89
imp 24417 89
all 24418
imp 24419 89
+ 2720 24410
+ 17 24412
= 24421 24422
imp 24423 89
all 24424
imp 24425 89
imp 24426 89
all 24427
imp 24428 89
imp 24429 89
imp 24420 24430
imp 24431 89
imp 24432 89
imp 24409 24433
imp 24434 89
imp 579 24435
imp 564 24436
imp 548 24437
imp 532 24438
imp 2693 24439
all 24440
all 24441
all 24442
all 24443
all 24444
imp 24445 4348
imp 24446 89
imp 24447 89
imp 266 24448
imp 24449 89
imp 24450 89
imp 513 24451
imp 24452 89
imp 24453 89
all 24454
imp 24455 89
imp 24456 89
all 24457
imp 24458 89
imp 24459 89
all 24460
imp 24461 89
imp 24462 89
all 24463
imp 24464 89
= 403 320
imp 24466 89
all 24467
imp 24468 89
= 440 320
imp 24470 89
all 24471
imp 24472 89
imp 24473 89
imp 24469 24474
imp 24475 89
+ 4382 2707
+ 278 2709
= 24477 24478
imp 24479 89
all 24480
imp 24481 89
imp 24482 89
all 24483
imp 24484 89
+ 4394 2707
+ 142 2709
= 24486 24487
imp 24488 89
all 24489
imp 24490 89
imp 24491 89
all 24492
imp 24493 89
imp 24494 89
imp 24485 24495
imp 24496 89
imp 24497 89
imp 24476 24498
imp 24499 89
imp 24500 89
imp 24465 24501
imp 24502 89
imp 24503 89
all 24504
imp 24505 89
imp 24506 89
all 24507
imp 24508 89
imp 24398 24509
all 24510
all 24511
all 24512
all 24513
spec 4424 288 6746
spec 24514 432 24515
spec 24346 539 24516
spec 24173 291 24517
spec 24050 127 24518
spec 23932 17 24519
mp 23836 24520 6746
= 291 142
imp 13963 89
imp 24522 24523
imp 24524 89
= 539 278
imp 24522 89
imp 24526 24527
imp 24528 89
= 2403 23759
imp 24530 89
all 24531
imp 24532 89
imp 24533 89
all 24534
imp 24535 89
= 2416 23767
imp 24537 89
all 24538
imp 24539 89
imp 24540 89
all 24541
imp 24542 89
imp 24543 89
imp 24536 24544
imp 24545 89
+ 288 2404
= 2403 24547
imp 24548 89
all 24549
imp 24550 89
imp 24551 89
all 24552
imp 24553 89
+ 432 2404
= 2416 24555
imp 24556 89
all 24557
imp 24558 89
imp 24559 89
all 24560
imp 24561 89
imp 24562 89
imp 24554 24563
imp 24564 89
= 2746 304
imp 24566 89
all 24567
imp 24568 89
= 1503 304
imp 24570 89
all 24571
imp 24572 89
imp 24573 89
imp 24569 24574
imp 24575 89
= 290 1522
imp 24577 89
all 24578
imp 24579 89
= 2746 1522
imp 24581 89
all 24582
imp 24583 89
imp 24584 89
imp 24580 24585
imp 24586 89
= 7 1522
imp 24588 89
all 24589
imp 24590 89
imp 24591 89
imp 23907 24592
imp 24593 89
* 1522 291
* 23359 278
+ 24595 24596
+ 24597 23362
+ 640 23364
= 24598 24599
imp 24600 89
all 24601
imp 24602 89
imp 24603 89
all 24604
imp 24605 89
* 304 291
+ 24607 4184
+ 24608 23362
+ 288 23364
= 24609 24610
imp 24611 89
all 24612
imp 24613 89
imp 24614 89
all 24615
imp 24616 89
imp 24617 89
imp 24606 24618
imp 24619 89
= 24598 23910
imp 24621 89
all 24622
imp 24623 89
imp 24624 89
all 24625
imp 24626 89
+ 17 23364
= 24609 24628
imp 24629 89
all 24630
imp 24631 89
imp 24632 89
all 24633
imp 24634 89
imp 24635 89
imp 24627 24636
imp 24637 89
= 432 291
= 539 1
imp 24640 89
imp 24639 24641
imp 24642 89
imp 24638 24643
imp 24620 24644
imp 24594 24645
imp 24587 24646
= 4982 394
imp 24648 89
all 24649
imp 24650 89
= 290 394
imp 24652 89
all 24653
imp 24654 89
imp 24655 89
imp 24651 24656
imp 24657 89
* 394 539
* 4170 291
+ 24659 24660
+ 24661 4173
+ 1442 4175
= 24662 24663
imp 24664 89
all 24665
imp 24666 89
imp 24667 89
all 24668
imp 24669 89
* 1522 539
* 394 291
+ 24671 24672
+ 24673 4173
+ 640 4175
= 24674 24675
imp 24676 89
all 24677
imp 24678 89
imp 24679 89
all 24680
imp 24681 89
imp 24682 89
imp 24670 24683
imp 24684 89
= 24662 4176
imp 24686 89
all 24687
imp 24688 89
imp 24689 89
all 24690
imp 24691 89
= 24674 4188
imp 24693 89
all 24694
imp 24695 89
imp 24696 89
all 24697
imp 24698 89
imp 24699 89
imp 24692 24700
imp 24701 89
= 288 5
= 432 1
imp 24704 89
imp 24703 24705
imp 24706 89
imp 24702 24707
imp 24685 24708
imp 4169 24709
imp 24658 24710
all 24711
= 3336 365
imp 24713 89
all 24714
imp 24715 89
imp 24716 23698
imp 24717 89
* 365 432
* 2919 539
+ 24719 24720
+ 24721 2922
+ 304 2924
= 24722 24723
imp 24724 89
all 24725
imp 24726 89
imp 24727 89
all 24728
imp 24729 89
* 394 432
* 365 539
+ 24731 24732
+ 24733 2922
= 24734 23711
imp 24735 89
all 24736
imp 24737 89
imp 24738 89
all 24739
imp 24740 89
imp 24741 89
imp 24730 24742
imp 24743 89
= 24722 2925
imp 24745 89
all 24746
imp 24747 89
imp 24748 89
all 24749
imp 24750 89
= 24734 2937
imp 24752 89
all 24753
imp 24754 89
imp 24755 89
all 24756
imp 24757 89
imp 24758 89
imp 24751 24759
imp 24760 89
= 640 5
imp 24762 2597
imp 24763 89
imp 24761 24764
imp 24744 24765
imp 2917 24766
imp 24718 24767
all 24768
all 24769
* 2702 288
* 22408 432
+ 24771 24772
+ 24773 22411
= 24774 24309
imp 24775 89
all 24776
imp 24777 89
imp 24778 89
all 24779
imp 24780 89
* 365 288
* 2702 432
+ 24782 24783
+ 24784 22411
= 24785 24320
imp 24786 89
all 24787
imp 24788 89
imp 24789 89
all 24790
imp 24791 89
imp 24792 89
imp 24781 24793
imp 24794 89
= 24774 22414
imp 24796 89
all 24797
imp 24798 89
imp 24799 89
all 24800
imp 24801 89
= 24785 22425
imp 24803 89
all 24804
imp 24805 89
imp 24806 89
all 24807
imp 24808 89
imp 24809 89
imp 24802 24810
imp 24811 89
imp 24812 2599
imp 24795 24813
imp 22407 24814
imp 24305 24815
all 24816
all 24817
all 24818
* 320 640
* 2703 291
+ 24820 24821
+ 24822 2707
= 24823 24478
imp 24824 89
all 24825
imp 24826 89
imp 24827 89
all 24828
imp 24829 89
* 2702 640
* 320 291
+ 24831 24832
+ 24833 2707
= 24834 24487
imp 24835 89
all 24836
imp 24837 89
imp 24838 89
all 24839
imp 24840 89
imp 24841 89
imp 24830 24842
imp 24843 89
= 24823 2710
imp 24845 89
all 24846
imp 24847 89
imp 24848 89
all 24849
imp 24850 89
= 24834 2722
imp 24852 89
all 24853
imp 24854 89
imp 24855 89
all 24856
imp 24857 89
imp 24858 89
imp 24851 24859
imp 24860 89
imp 24861 2599
imp 24844 24862
imp 2700 24863
imp 24476 24864
all 24865
all 24866
all 24867
all 24868
= 403 2706
imp 24870 89
all 24871
imp 24872 89
= 440 2706
imp 24874 89
all 24875
imp 24876 89
imp 24877 89
imp 24873 24878
imp 24879 89
* 2706 539
* 22559 291
+ 24881 24882
+ 24883 22562
+ 278 22564
= 24884 24885
imp 24886 89
all 24887
imp 24888 89
imp 24889 89
all 24890
imp 24891 89
* 320 539
* 2706 291
+ 24893 24894
+ 24895 22562
+ 142 22564
= 24896 24897
imp 24898 89
all 24899
imp 24900 89
imp 24901 89
all 24902
imp 24903 89
imp 24904 89
imp 24892 24905
imp 24906 89
= 24884 22565
imp 24908 89
all 24909
imp 24910 89
imp 24911 89
all 24912
imp 24913 89
= 24896 22576
imp 24915 89
all 24916
imp 24917 89
imp 24918 89
all 24919
imp 24920 89
imp 24921 89
imp 24914 24922
imp 24923 89
imp 24924 2599
imp 24907 24925
imp 22557 24926
imp 24880 24927
all 24928
all 24929
all 24930
all 24931
all 24932
= 403 580
imp 24934 89
all 24935
imp 24936 89
= 440 580
imp 24938 89
all 24939
imp 24940 89
imp 24941 89
imp 24937 24942
imp 24943 89
* 580 539
+ 24945 4555
+ 24946 22631
+ 278 22633
= 24947 24948
imp 24949 89
all 24950
imp 24951 89
imp 24952 89
all 24953
imp 24954 89
* 580 291
+ 4568 24956
+ 24957 22631
+ 142 22633
= 24958 24959
imp 24960 89
all 24961
imp 24962 89
imp 24963 89
all 24964
imp 24965 89
imp 24966 89
imp 24955 24967
imp 24968 89
= 24947 22634
imp 24970 89
all 24971
imp 24972 89
imp 24973 89
all 24974
imp 24975 89
= 24958 22645
imp 24977 89
all 24978
imp 24979 89
imp 24980 89
all 24981
imp 24982 89
imp 24983 89
imp 24976 24984
imp 24985 89
imp 24986 2599
imp 24969 24987
imp 22628 24988
imp 24944 24989
all 24990
all 24991
all 24992
all 24993
all 24994
all 24995
= 403 598
imp 24997 89
all 24998
imp 24999 89
= 440 598
imp 25001 89
all 25002
imp 25003 89
imp 25004 89
imp 25000 25005
imp 25006 89
+ 4556 22699
+ 278 22701
= 25008 25009
imp 25010 89
all 25011
imp 25012 89
imp 25013 89
all 25014
imp 25015 89
+ 4570 22699
+ 142 22701
= 25017 25018
imp 25019 89
all 25020
imp 25021 89
imp 25022 89
all 25023
imp 25024 89
imp 25025 89
imp 25016 25026
imp 25027 89
= 25008 22702
imp 25029 89
all 25030
imp 25031 89
imp 25032 89
all 25033
imp 25034 89
= 25017 22711
imp 25036 89
all 25037
imp 25038 89
imp 25039 89
all 25040
imp 25041 89
imp 25042 89
imp 25035 25043
imp 25044 89
imp 25045 2599
imp 25028 25046
imp 22698 25047
imp 25007 25048
all 25049
all 25050
all 25051
all 25052
all 25053
all 25054
all 25055
spec 4613 1442 6746
spec 25056 640 25057
spec 24996 288 25058
spec 24933 127 25059
spec 24869 17 25060
spec 24819 539 25061
spec 24770 291 25062
spec 24712 278 25063
spec 24647 142 25064
mp 24576 25065 6746
mp 23758 25066 6746
mp 24565 25067 6746
+ 23373 24596
+ 25069 23362
= 25070 23910
imp 25071 89
all 25072
imp 25073 89
imp 25074 89
all 25075
imp 25076 89
+ 23224 4184
+ 25078 23362
+ 539 23364
= 25079 25080
imp 25081 89
all 25082
imp 25083 89
imp 25084 89
all 25085
imp 25086 89
imp 25087 89
imp 25077 25088
imp 25089 89
= 2746 14990
imp 25091 89
all 25092
imp 25093 89
+ 14995 432
= 142 25095
imp 25096 89
all 25097
imp 25098 89
imp 25099 89
imp 25094 25100
imp 25101 89
= 1503 1525
imp 25103 89
all 25104
imp 25105 89
+ 1530 539
= 17 25107
imp 25108 89
all 25109
imp 25110 89
imp 25111 89
imp 25106 25112
imp 25113 89
imp 25114 89
imp 25102 25115
imp 25116 89
imp 25117 89
imp 23180 25118
imp 25119 89
imp 25120 89
imp 266 25121
imp 25122 89
imp 25123 89
imp 513 25124
imp 25125 89
imp 25126 89
all 25127
imp 25128 89
imp 25129 89
all 25130
imp 25131 89
imp 25132 89
all 25133
imp 25134 89
imp 25135 89
all 25136
imp 25137 89
= 290 15278
imp 25139 89
all 25140
imp 25141 89
+ 15283 288
= 142 25143
imp 25144 89
all 25145
imp 25146 89
imp 25147 89
imp 25142 25148
imp 25149 89
= 2746 3902
imp 25151 89
all 25152
imp 25153 89
+ 3907 432
= 17 25155
imp 25156 89
all 25157
imp 25158 89
imp 25159 89
imp 25154 25160
imp 25161 89
imp 25162 89
imp 25150 25163
imp 25164 89
imp 25165 89
imp 23883 25166
imp 25167 89
imp 25168 89
imp 266 25169
imp 25170 89
imp 25171 89
imp 513 25172
imp 25173 89
imp 25174 89
all 25175
imp 25176 89
imp 25177 89
all 25178
imp 25179 89
imp 25180 89
all 25181
imp 25182 89
imp 25183 89
all 25184
imp 25185 89
= 1503 15278
imp 25187 89
all 25188
imp 25189 89
+ 15283 539
= 142 25191
imp 25192 89
all 25193
imp 25194 89
imp 25195 89
imp 25190 25196
imp 25197 89
imp 25198 3916
imp 25199 89
imp 25200 89
imp 23883 25201
imp 25202 89
imp 25203 89
imp 266 25204
imp 25205 89
imp 25206 89
imp 513 25207
imp 25208 89
imp 25209 89
all 25210
imp 25211 89
imp 25212 89
all 25213
imp 25214 89
imp 25215 89
all 25216
imp 25217 89
imp 25218 89
all 25219
imp 25220 89
imp 13196 89
imp 13962 25222
imp 25223 89
imp 25221 25224
imp 25186 25225
= 4982 15518
imp 25227 89
all 25228
imp 25229 89
+ 15523 640
= 142 25231
imp 25232 89
all 25233
imp 25234 89
imp 25235 89
imp 25230 25236
imp 25237 89
= 290 368
imp 25239 89
all 25240
imp 25241 89
+ 373 288
= 17 25243
imp 25244 89
all 25245
imp 25246 89
imp 25247 89
imp 25242 25248
imp 25249 89
imp 25250 89
imp 25238 25251
imp 25252 89
imp 25253 89
imp 23994 25254
imp 25255 89
imp 25256 89
imp 266 25257
imp 25258 89
imp 25259 89
imp 513 25260
imp 25261 89
imp 25262 89
all 25263
imp 25264 89
imp 25265 89
all 25266
imp 25267 89
imp 25268 89
all 25269
imp 25270 89
imp 25271 89
all 25272
imp 25273 89
= 278 5
imp 13357 89
imp 25275 25276
imp 25277 89
imp 24014 25278
imp 25274 25279
all 25280
= 364 3402
imp 25282 89
all 25283
imp 25284 89
imp 25285 24108
all 25286
all 25287
all 25288
all 25289
all 25290
* 4720 127
s 25292
= 3336 25293
imp 25294 89
all 25295
imp 25296 89
* 1 25293
+ 25298 1442
= 142 25299
imp 25300 89
all 25301
imp 25302 89
imp 25303 89
imp 25297 25304
imp 25305 89
= 1503 5001
imp 25307 89
all 25308
imp 25309 89
+ 5006 539
= 17 25311
imp 25312 89
all 25313
imp 25314 89
imp 25315 89
imp 25310 25316
imp 25317 89
imp 25318 89
imp 25306 25319
imp 25320 89
imp 25321 89
imp 25291 25322
imp 25323 89
imp 25324 89
imp 266 25325
imp 25326 89
imp 25327 89
imp 513 25328
imp 25329 89
imp 25330 89
all 25331
imp 25332 89
imp 25333 89
all 25334
imp 25335 89
imp 25336 89
all 25337
imp 25338 89
imp 25339 89
all 25340
imp 25341 89
= 639 25293
imp 25343 89
all 25344
imp 25345 89
+ 25298 291
= 142 25347
imp 25348 89
all 25349
imp 25350 89
imp 25351 89
imp 25346 25352
imp 25353 89
imp 25354 5015
imp 25355 89
imp 25356 89
imp 25291 25357
imp 25358 89
imp 25359 89
imp 266 25360
imp 25361 89
imp 25362 89
imp 513 25363
imp 25364 89
imp 25365 89
all 25366
imp 25367 89
imp 25368 89
all 25369
imp 25370 89
imp 25371 89
all 25372
imp 25373 89
imp 25374 89
all 25375
imp 25376 89
= 291 5
imp 25378 2597
imp 25379 89
imp 25377 25380
imp 25342 25381
all 25382
all 25383
= 364 3081
imp 25385 89
all 25386
imp 25387 89
* 594 3785
* 25389 142
+ 24235 25390
+ 25391 24237
= 25392 24240
imp 25393 89
all 25394
imp 25395 89
imp 25396 89
all 25397
imp 25398 89
+ 24077 24248
+ 25400 24237
= 25401 24251
imp 25402 89
all 25403
imp 25404 89
imp 25405 89
all 25406
imp 25407 89
imp 25408 89
imp 25399 25409
imp 25410 89
imp 25411 89
imp 24234 25412
imp 25413 89
imp 579 25414
imp 564 25415
imp 548 25416
imp 532 25417
imp 25388 25418
all 25419
all 25420
all 25421
all 25422
all 25423
* 3213 127
s 25425
= 2746 25426
imp 25427 89
all 25428
imp 25429 89
* 1 25426
+ 25431 432
= 142 25432
imp 25433 89
all 25434
imp 25435 89
imp 25436 89
imp 25430 25437
imp 25438 89
= 1503 3355
imp 25440 89
all 25441
imp 25442 89
+ 3360 539
= 17 25444
imp 25445 89
all 25446
imp 25447 89
imp 25448 89
imp 25443 25449
imp 25450 89
imp 25451 89
imp 25439 25452
imp 25453 89
imp 25454 89
imp 25424 25455
imp 25456 89
imp 25457 89
imp 266 25458
imp 25459 89
imp 25460 89
imp 513 25461
imp 25462 89
imp 25463 89
all 25464
imp 25465 89
imp 25466 89
all 25467
imp 25468 89
imp 25469 89
all 25470
imp 25471 89
imp 25472 89
all 25473
imp 25474 89
= 639 25426
imp 25476 89
all 25477
imp 25478 89
+ 25431 291
= 142 25480
imp 25481 89
all 25482
imp 25483 89
imp 25484 89
imp 25479 25485
imp 25486 89
imp 25487 3369
imp 25488 89
imp 25489 89
imp 25424 25490
imp 25491 89
imp 25492 89
imp 266 25493
imp 25494 89
imp 25495 89
imp 513 25496
imp 25497 89
imp 25498 89
all 25499
imp 25500 89
imp 25501 89
all 25502
imp 25503 89
imp 25504 89
all 25505
imp 25506 89
imp 25507 89
all 25508
imp 25509 89
imp 25510 2599
imp 25475 25511
all 25512
all 25513
all 25514
spec 25515 127 6746
spec 25384 17 25516
spec 25281 5 25517
spec 25226 1 25518
mp 25138 25519 6746
mp 23200 25520 6746
mp 2595 6746 6746
intro 25522
intro 25523
mp 2598 25521 25524
intro 25525
dne 25526
subst 10354 127 5 25527 10356
* 1522 142
+ 25529 23360
+ 25530 23362
= 25531 23910
imp 25532 89
all 25533
imp 25534 89
imp 25535 89
all 25536
imp 25537 89
+ 2414 23373
+ 25539 23362
= 25540 25080
imp 25541 89
all 25542
imp 25543 89
imp 25544 89
all 25545
imp 25546 89
imp 25547 89
imp 25538 25548
imp 25549 89
mp 2596 6746 6746
intro 25551
intro 25552
mp 2598 25521 25553
intro 25554
dne 25555
subst 2482 17 1 25556 11046
subst 25550 1 17 25557 6746
subst 25090 5 127 25528 25558
mp 24546 25068 25559
intro 25560
mp 23777 6746 6746
intro 25562
intro 25563
mp 23779 6746 25564
intro 25565
dne 25566
mp 23777 25561 25567
intro 25568
mp 23758 6746 6746
intro 25570
intro 25571
mp 23779 6746 25572
intro 25573
dne 25574
mp 23758 25569 25575
intro 25576
mp 23780 6746 6746
intro 25578
intro 25579
mp 23782 6746 25580
intro 25581
dne 25582
mp 23780 25577 25583
intro 25584
mp 23200 6746 6746
intro 25586
intro 25587
mp 23782 6746 25588
intro 25589
dne 25590
mp 23200 25585 25591
intro 25592
mp 23783 25593 6746
mp 24529 6746 25594
intro 25595
gen 25596
mp 23785 6746 25597
intro 25598
dne 25599
mp 24525 6746 25600
intro 25601
gen 25602
mp 23788 24521 25603
intro 25604
dne 25605
intro 25606
mp 22935 6746 6746
intro 25608
intro 25609
mp 22937 6746 25610
intro 25611
dne 25612
mp 22935 25607 25613
intro 25614
mp 22906 6746 6746
intro 25616
intro 25617
mp 22937 6746 25618
intro 25619
dne 25620
mp 22906 25615 25621
intro 25622
mp 22938 6746 6746
intro 25624
intro 25625
mp 22940 6746 25626
intro 25627
dne 25628
mp 22938 25623 25629
intro 25630
mp 22895 6746 6746
intro 25632
intro 25633
mp 22940 6746 25634
intro 25635
dne 25636
mp 22895 25631 25637
intro 25638
mp 22941 25639 6746
mp 23751 6746 25640
intro 25641
gen 25642
mp 22943 6746 25643
intro 25644
dne 25645
mp 23748 6746 25646
intro 25647
gen 25648
mp 22946 23745 25649
intro 25650
dne 25651
intro 25652
intro 25653
gen 25654
gen 25655
gen 25656
gen 25657
intro 25658
gen 25659
mp 22400 22839 25660
gen 25661
gen 25662
gen 25663
mp 4624 22344 25664
intro 25665
+ 278 4557
= 25667 4583
imp 25668 89
all 25669
imp 25670 89
imp 25671 89
all 25672
imp 25673 89
+ 291 22911
+ 17 17396
= 25675 25676
imp 25677 89
all 25678
imp 25679 89
imp 25680 89
all 25681
imp 25682 89
imp 15105 13357
imp 22903 25684
imp 25683 25685
+ 127 23068
+ 17 23070
= 25687 25688
imp 25689 89
all 25690
imp 25691 89
imp 25692 89
all 25693
imp 25694 89
imp 15345 119
imp 1446 25696
imp 25695 25697
all 25698
spec 4533 432 6746
spec 25699 127 25700
spec 25686 5 25701
+ 4556 4559
= 25667 25703
imp 25704 89
all 25705
imp 25706 89
imp 25707 89
all 25708
imp 25709 89
* 640 432
* 22908 539
+ 25711 25712
+ 25713 17396
= 25675 25714
imp 25715 89
all 25716
imp 25717 89
imp 25718 89
all 25719
imp 25720 89
+ 25713 22911
= 25722 25676
imp 25723 89
all 25724
imp 25725 89
imp 25726 89
all 25727
imp 25728 89
imp 25729 25683
imp 25721 25730
+ 539 23068
+ 127 23070
= 25732 25733
imp 25734 89
all 25735
imp 25736 89
imp 25737 89
all 25738
imp 25739 89
= 25732 25688
imp 25741 89
all 25742
imp 25743 89
imp 25744 89
all 25745
imp 25746 89
imp 25695 25747
imp 25740 25748
all 25749
+ 142 2402
= 25751 2405
imp 25752 89
all 25753
imp 25754 89
imp 25755 89
all 25756
imp 25757 89
+ 127 2402
= 25759 2417
imp 25760 89
all 25761
imp 25762 89
imp 25763 89
all 25764
imp 25765 89
= 25751 2417
imp 25767 89
all 25768
imp 25769 89
imp 25770 89
all 25771
imp 25772 89
imp 25766 25773
imp 25758 25774
all 25775
all 25776
spec 4127 432 6746
spec 25777 127 25778
spec 25750 2648 25779
spec 25731 5 25780
+ 17 22911
= 25782 25714
imp 25783 89
all 25784
imp 25785 89
imp 25786 89
all 25787
imp 25788 89
imp 25729 25789
+ 17 23068
= 25791 25733
imp 25792 89
all 25793
imp 25794 89
imp 25795 89
all 25796
imp 25797 89
imp 25695 25798
all 25799
spec 2542 432 6746
spec 25800 2648 25801
spec 25790 127 25802
mp 4567 6746 6746
intro 25804
intro 25805
mp 4581 6746 25806
intro 25807
dne 25808
mp 4567 25803 25809
mp 25710 25781 25810
mp 4590 6746 6746
intro 25812
intro 25813
mp 4600 6746 25814
intro 25815
dne 25816
mp 4590 25811 25817
mp 25674 25702 25818
mp 4538 6746 6746
intro 25820
intro 25821
mp 4544 6746 25822
intro 25823
dne 25824
mp 4538 25819 25825
mp 800 6746 6746
intro 25827
intro 25828
mp 4551 6746 25829
intro 25830
dne 25831
mp 800 25826 25832
mp 2595 6746 25833
+ 142 4557
= 25835 4591
imp 25836 89
all 25837
imp 25838 89
imp 25839 89
all 25840
imp 25841 89
+ 278 22911
= 25843 25676
imp 25844 89
all 25845
imp 25846 89
imp 25847 89
all 25848
imp 25849 89
= 403 640
imp 25851 89
all 25852
imp 25853 89
imp 15105 13196
imp 25854 25855
imp 25850 25856
spec 25699 17 25700
spec 25857 1 25858
+ 4570 4559
= 25835 25860
imp 25861 89
all 25862
imp 25863 89
imp 25864 89
all 25865
imp 25866 89
* 288 432
* 640 539
+ 25868 25869
+ 25870 17396
= 25843 25871
imp 25872 89
all 25873
imp 25874 89
imp 25875 89
all 25876
imp 25877 89
+ 25870 22911
= 25879 25676
imp 25880 89
all 25881
imp 25882 89
imp 25883 89
all 25884
imp 25885 89
imp 25886 25850
imp 25878 25887
+ 291 23068
= 25889 25733
imp 25890 89
all 25891
imp 25892 89
imp 25893 89
all 25894
imp 25895 89
= 25889 25688
imp 25897 89
all 25898
imp 25899 89
imp 25900 89
all 25901
imp 25902 89
imp 25695 25903
imp 25896 25904
all 25905
spec 25777 17 25778
spec 25906 2662 25907
spec 25888 1 25908
= 25782 25871
imp 25910 89
all 25911
imp 25912 89
imp 25913 89
all 25914
imp 25915 89
imp 25886 25916
spec 25800 2662 25801
spec 25917 17 25918
mp 4579 6746 6746
intro 25920
intro 25921
mp 4581 6746 25922
intro 25923
dne 25924
mp 4579 25919 25925
mp 25867 25909 25926
mp 4598 6746 6746
intro 25928
intro 25929
mp 4600 6746 25930
intro 25931
dne 25932
mp 4598 25927 25933
mp 25842 25859 25934
mp 4542 6746 6746
intro 25936
intro 25937
mp 4544 6746 25938
intro 25939
dne 25940
mp 4542 25935 25941
mp 4549 6746 6746
intro 25943
intro 25944
mp 4551 6746 25945
intro 25946
dne 25947
mp 4549 25942 25948
mp 2596 25834 25949
intro 25950
intro 25951
intro 25952
intro 25953
intro 25954
gen 25955
gen 25956
gen 25957
gen 25958
gen 25959
gen 25960
gen 25961
gen 25962
gen 25963
mp 4614 25666 25964
intro 25965
+ 5 142
= 440 25967
imp 25968 89
all 25969
imp 25970 89
imp 25971 136
imp 4122 25972
+ 5 278
= 184 25974
imp 25975 89
all 25976
imp 25977 89
imp 25978 123
imp 4965 25979
all 25980
spec 4527 17 6746
spec 25981 5 25982
spec 25973 1 25983
mp 2530 25984 6746
= 128 4519
imp 25986 89
all 25987
imp 25988 89
imp 1260 15784
imp 2255 25990
= 403 17
imp 25992 89
all 25993
imp 25994 89
= 403 5
imp 25996 89
all 25997
imp 25998 89
imp 123 25999
imp 25995 26000
all 26001
spec 140 6 6746
spec 26002 17 26003
spec 25991 42 26004
mp 1362 26005 6746
spec 25987 1 6746
= 128 22167
spec 15 17 6746
spec 26008 1 26009
mp 18778 26007 26010
intro 26011
mp 25989 26006 26012
mp 4523 25985 26013
mp 123 19465 26014
= 7 4470
imp 26016 89
all 26017
imp 26018 89
= 184 25967
imp 26020 89
all 26021
imp 26022 89
imp 26023 123
imp 4115 26024
spec 25981 1 25982
spec 26025 5 26026
+ 17 4096
= 26028 20557
imp 26029 89
all 26030
imp 26031 89
imp 26032 89
all 26033
imp 26034 89
imp 4122 26035
= 20634 21007
imp 26037 89
all 26038
imp 26039 89
imp 26040 89
all 26041
imp 26042 89
imp 4965 26043
all 26044
spec 2542 17 6746
spec 26045 5 26046
spec 26036 1 26047
mp 2530 26048 6746
mp 2539 26027 26049
= 128 4470
imp 26051 89
all 26052
imp 26053 89
+ 5 17
spec 20344 26055 20345
mp 1068 26056 6746
= 18 26055
spec 26052 5 6746
spec 26008 5 26009
mp 26058 26059 26060
intro 26061
mp 26054 26057 26062
mp 26019 26050 26063
mp 219 26015 26064
intro 26065
intro 26066
intro 26067
gen 26068
gen 26069
gen 26070
mp 4534 25966 26071
intro 26072
spec 196 5 6746
+ 4519 1
= 26075 17
imp 26076 89
all 26077
imp 26078 89
= 440 4468
imp 26080 89
all 26081
imp 26082 89
= 18720 5
imp 26084 89
all 26085
imp 26086 89
imp 26087 15784
imp 26083 26088
spec 26002 42 26003
spec 26089 5 26090
mp 4523 26091 6746
imp 201 26087
imp 4115 26093
+ 22044 1
= 26095 5
imp 26096 89
all 26097
imp 26098 89
imp 201 26099
imp 4965 26100
all 26101
spec 4517 17 6746
spec 26102 1 26103
spec 26094 5 26104
mp 2539 26105 26049
imp 934 1068
spec 1187 5 6746
spec 26107 1 26108
mp 215 26109 6746
mp 1024 26106 26110
mp 26079 26092 26111
mp 4132 26074 26112
intro 26113
dne 26114
intro 26115
intro 26116
gen 26117
gen 26118
gen 26119
mp 4528 26073 26120
intro 26121
spec 16857 1 16862
mp 16851 26123 16864
mp 201 26124 6746
= 22121 17
imp 26126 89
all 26127
imp 26128 89
= 174 17
imp 26130 89
all 26131
imp 26132 89
= 22121 150
imp 26134 89
all 26135
imp 26136 89
+ 142 278
+ 26138 1
= 26139 148
imp 26140 89
all 26141
imp 26142 89
= 149 5
imp 26144 89
all 26145
imp 26146 89
= 26139 5
imp 26148 89
all 26149
imp 26150 89
imp 26147 26151
imp 26143 26152
+ 278 291
+ 26154 1
= 26155 17
imp 26156 89
all 26157
imp 26158 89
= 26155 5
imp 26160 89
all 26161
imp 26162 89
imp 123 26163
imp 26159 26164
all 26165
spec 140 4470 6746
spec 26166 25 26167
spec 26153 5 26168
= 143 142
imp 26170 89
all 26171
imp 26172 89
= 26139 16803
imp 26174 89
all 26175
imp 26176 89
imp 17196 26177
imp 26173 26178
= 5666 278
imp 26180 89
all 26181
imp 26182 89
+ 17026 1
= 26184 1105
imp 26185 89
all 26186
imp 26187 89
imp 123 26188
imp 26183 26189
all 26190
= 298 127
imp 26192 89
all 26193
imp 26194 89
+ 17090 1
= 26196 150
imp 26197 89
all 26198
imp 26199 89
imp 123 26200
imp 26195 26201
all 26202
all 26203
spec 159 17 6746
spec 26204 17 26205
spec 26191 127 26206
spec 26179 1 26207
spec 107 17 6746
mp 20230 26208 26209
spec 19312 1 19313
+ 148 4098
= 4097 26212
imp 26213 89
all 26214
imp 26215 89
imp 26216 89
all 26217
imp 26218 89
imp 26219 5760
imp 5760 26219
imp 26221 89
imp 26220 26222
+ 17026 4948
= 4947 26224
imp 26225 89
all 26226
imp 26227 89
imp 26228 89
all 26229
imp 26230 89
imp 26231 5705
imp 5705 26231
imp 26233 89
imp 26232 26234
imp 26235 89
+ 4492 17055
= 20791 26237
imp 26238 89
all 26239
imp 26240 89
imp 26241 89
all 26242
imp 26243 89
imp 26244 16992
imp 16992 26244
imp 26246 89
imp 26245 26247
imp 26248 89
all 26249
spec 4507 127 6746
spec 26250 17 26251
spec 26236 1 26252
mp 26220 6746 6746
intro 26254
intro 26255
mp 26223 26253 26256
intro 26257
dne 26258
= 1 150
refl 25
law 26261
subst 26260 25 5 6746 26262
subst 20784 5 25 26263 6746
mp 26219 26259 26264
mp 5760 26211 26265
mp 207 26266 6746
mp 1260 26210 26267
mp 26137 26169 26268
= 150 1
imp 26270 26147
spec 125 25 6746
spec 26271 5 26272
mp 120 26273 6746
mp 26133 26269 26274
intro 26275
imp 25999 25222
spec 204 17 6746
spec 26277 5 26278
mp 2088 26279 6746
+ 127 0
= 26281 1
= 26281 128
refl 18514
law 26284
subst 26283 0 1 19499 26285
subst 26282 25 5 6746 26286
= 1 26281
subst 26288 18514 17 18516 26285
subst 13196 18514 5 26287 26289
mp 37 26280 26290
intro 26291
mp 207 26276 26292
mp 26129 6746 26293
intro 26294
gen 26295
mp 122 26125 26296
intro 26297
dne 26298
intro 26299
intro 26300
gen 26301
gen 26302
gen 26303
mp 4518 26122 26304
intro 26305
+ 0 2522
= 2531 26307
imp 26308 89
all 26309
imp 26310 89
imp 26311 89
all 26312
imp 26313 89
+ 0 4098
= 26028 26315
imp 26316 89
all 26317
imp 26318 89
imp 26319 89
all 26320
imp 26321 89
imp 26322 5760
spec 4466 17 6746
spec 26323 1 26324
+ 4492 2520
+ 26281 2522
= 26326 26327
imp 26328 89
all 26329
imp 26330 89
imp 26331 89
all 26332
imp 26333 89
+ 4470 4096
+ 18514 4098
= 26335 26336
imp 26337 89
all 26338
imp 26339 89
imp 26340 89
all 26341
imp 26342 89
= 4107 26315
imp 26344 89
all 26345
imp 26346 89
imp 26347 89
all 26348
imp 26349 89
imp 26343 26350
+ 4468 4946
+ 4470 4948
= 26352 26353
imp 26354 89
all 26355
imp 26356 89
imp 26357 89
all 26358
imp 26359 89
imp 26360 21014
all 26361
imp 22034 22025
all 26363
all 26364
spec 4482 17 6746
spec 26365 1 26366
spec 26362 0 26367
spec 26351 5 26368
+ 760 4096
= 26370 4108
imp 26371 89
all 26372
imp 26373 89
imp 26374 89
all 26375
imp 26376 89
= 1 18514
refl 16746
law 26379
subst 26378 16746 5 18787 26380
spec 26036 8 26047
mp 4500 26382 6746
subst 26035 8 8 13304 26383
subst 26377 5 16746 26381 26384
mp 26334 26369 26385
mp 26314 26325 26386
intro 26387
mp 4501 6746 26388
= 26326 2532
imp 26390 89
all 26391
imp 26392 89
imp 26393 89
all 26394
imp 26395 89
+ 760 4098
= 26028 26397
imp 26398 89
all 26399
imp 26400 89
imp 26401 89
all 26402
imp 26403 89
imp 26377 26404
spec 26045 8 26046
spec 26405 5 26406
+ 142 0
+ 26408 4098
= 26028 26409
imp 26410 89
all 26411
imp 26412 89
imp 26413 89
all 26414
imp 26415 89
imp 26350 26343
imp 21014 26360
all 26418
all 22035
all 26420
spec 4487 17 6746
spec 26421 1 26422
spec 26419 0 26423
spec 26417 5 26424
imp 5760 26322
spec 4490 17 6746
spec 26426 1 26427
mp 4446 26428 6746
mp 26314 26425 26429
subst 26416 8 8 13304 26430
subst 26377 16746 5 18787 26431
mp 26396 26407 26432
intro 26433
mp 4502 26389 26434
intro 26435
gen 26436
gen 26437
gen 26438
mp 4508 26306 26439
intro 26440
= 2521 26307
imp 26442 89
all 26443
imp 26444 89
imp 26445 89
all 26446
imp 26447 89
* 127 0
+ 17 26449
= 26450 4457
imp 26451 89
all 26452
imp 26453 89
spec 26446 0 6746
= 21435 20681
spec 26452 1 6746
= 26450 1
+ 0 163
= 1 26459
= 26459 1
+ 0 17601
spec 3 17601 6746
= 26459 2
refl 20681
law 26465
subst 26464 70 17601 18849 26466
subst 26461 26462 17601 26463 26467
subst 26460 20681 17601 26468 26466
subst 13358 17601 20681 26469 18849
subst 19620 70 5 6746 13769
subst 2596 70 20681 26470 26471
= 26450 25
mul0 17
law 26474
refl 21435
law 26476
subst 26473 21434 0 26475 26477
subst 26458 16746 5 18787 26478
subst 26458 5 20681 26472 26479
mp 26456 26457 26480
intro 26481
mp 26454 26455 26482
intro 26483
mp 26448 6746 26484
intro 26485
gen 26486
mp 4428 6746 26487
intro 26488
dne 26489
intro 26490
gen 26491
gen 26492
mp 4491 26441 26493
intro 26494
+ 18818 4946
+ 22101 4948
= 26496 26497
imp 26498 89
all 26499
imp 26500 89
imp 26501 89
all 26502
imp 26503 89
+ 142 291
+ 26505 20576
+ 26138 17055
= 26506 26507
imp 26508 89
all 26509
imp 26510 89
imp 26511 89
all 26512
imp 26513 89
= 22239 26497
imp 26515 89
all 26516
imp 26517 89
spec 26512 5 6746
spec 26516 1 6746
= 22239 1
+ 17 4097
+ 127 21051
= 26523 1
+ 17 4099
+ 127 20565
= 26526 1
= 1 22128
= 22128 1
subst 26529 22100 22097 22127 22135
subst 26528 4471 22097 26530 22134
= 26526 128
refl 26525
law 26533
subst 26532 4099 22104 22171 26534
subst 26527 22105 22097 22111 26535
subst 26527 22097 4471 26531 26536
= 26523 128
refl 26522
law 26539
subst 26538 4097 4099 6746 26540
subst 26524 26525 4471 26537 26541
= 1 26523
subst 26538 4097 22185 22216 26540
subst 26524 22223 22183 22228 26544
subst 26543 26522 22183 26545 26540
subst 26521 22220 22183 22238 22243
subst 26521 22183 26522 26546 26547
subst 26521 26522 4471 26542 26548
mp 4472 26520 26549
intro 26550
mp 26518 26519 26551
intro 26552
mp 26514 6746 26553
intro 26554
gen 26555
mp 4102 6746 26556
intro 26557
dne 26558
mp 26504 6746 26559
intro 26560
gen 26561
mp 4105 6746 26562
intro 26563
dne 26564
intro 26565
gen 26566
gen 26567
gen 26568
gen 26569
mp 4488 26495 26570
intro 26571
= 21051 4949
imp 26573 89
all 26574
imp 26575 89
spec 21967 5 6746
spec 26574 1 6746
= 26522 26525
+ 1 21051
+ 1 20565
= 26580 26581
= 21051 20565
imp 26582 26583
+ 291 4392
+ 1 26585
= 26586 13
= 26585 5
imp 26587 26588
all 26589
spec 46 4097 6746
spec 26590 4099 26591
spec 26584 17 26592
= 1 26526
subst 26594 26525 22097 26536 26534
subst 26529 22097 26525 26595 26530
subst 26521 4471 26525 26596 6746
= 1 22239
subst 26598 4469 22183 26547 22242
subst 26524 22183 4469 26599 26545
subst 26524 4469 26525 26597 26600
mp 26579 26593 26601
mp 4100 26578 26602
intro 26603
mp 26576 26577 26604
intro 26605
mp 21969 6746 26606
intro 26607
gen 26608
mp 4474 6746 26609
intro 26610
dne 26611
mp 4956 6746 26612
intro 26613
gen 26614
mp 4477 6746 26615
intro 26616
dne 26617
intro 26618
gen 26619
gen 26620
gen 26621
gen 26622
mp 4483 26572 26623
intro 26624
+ 127 161
= 2522 26626
imp 26627 89
all 26628
imp 26629 89
= 2522 161
imp 26631 89
all 26632
imp 26633 89
= 4098 16803
imp 26635 89
all 26636
imp 26637 89
= 4098 142
imp 26639 89
all 26640
imp 26641 89
imp 26638 26642
imp 5705 26643
= 4948 18
imp 26645 89
all 26646
imp 26647 89
imp 26648 17244
imp 16992 26649
all 26650
spec 4455 127 6746
spec 26651 17 26652
spec 26644 163 26653
= 163 163
spec 26632 5 6746
refl 163
law 26657
mp 26655 26656 26658
intro 26659
mp 26634 26654 26660
= 900 2621
spec 26628 1 6746
= 1 26626
refl 2621
law 26665
subst 26664 2621 4457 6746 26666
+ 0 2520
= 1 26668
= 26668 1
+ 0 17579
spec 3 17579 6746
= 26668 2
refl 4457
law 26674
subst 26673 900 17579 17603 26675
subst 26670 26671 17579 26672 26676
subst 26669 4457 17579 26677 26675
subst 19094 17579 4457 26678 17603
subst 19094 4457 2621 26667 26679
mp 26662 26663 26680
intro 26681
mp 26630 26661 26682
mp 5360 6746 26683
intro 26684
gen 26685
mp 4460 6746 26686
intro 26687
dne 26688
mp 904 6746 26689
intro 26690
gen 26691
mp 4463 6746 26692
intro 26693
dne 26694
intro 26695
gen 26696
gen 26697
mp 4467 26625 26698
intro 26699
= 900 26055
imp 26701 89
all 26702
imp 26703 89
= 2522 18
imp 26705 89
all 26706
imp 26707 89
imp 26708 5760
imp 18098 26709
= 4098 18
imp 26711 89
all 26712
imp 26713 89
imp 26714 5705
imp 16907 26715
all 26716
spec 4450 17 6746
spec 26717 1 26718
spec 26710 5 26719
mp 4446 26720 6746
spec 18778 1 18779
subst 5760 8 13 26722 6746
mp 26704 26721 26723
intro 26724
intro 26725
gen 26726
gen 26727
gen 26728
mp 4456 26700 26729
intro 26730
= 2522 4492
imp 26732 89
all 26733
+ 760 1
= 26735 142
imp 26736 89
all 26737
imp 26738 89
subst 2482 17 0 6746 11046
spec 102 142 6746
subst 16992 0 17 26740 26741
intro 26742
= 128 0
imp 26744 89
all 26745
imp 26746 89
spec 4437 17 6746
= 22121 7067
imp 26749 89
all 26750
imp 26751 89
= 18914 10973
imp 26753 89
all 26754
imp 26755 89
= 143 0
imp 26757 89
all 26758
imp 26759 89
imp 26756 26760
+ 1105 1
= 26762 18
imp 26763 89
all 26764
imp 26765 89
imp 26766 5670
all 26767
spec 181 17 6746
spec 26768 0 26769
spec 26761 127 26770
= 26735 7067
imp 26772 89
all 26773
imp 26774 89
= 22121 760
imp 26776 89
all 26777
imp 26778 89
= 26139 2043
imp 26780 89
all 26781
imp 26782 89
+ 2043 1
= 26784 5
imp 26785 89
all 26786
imp 26787 89
imp 26788 26151
imp 26783 26789
spec 26166 4492 26167
spec 26790 1595 26791
= 4470 4492
= 22101 1
imp 26794 26151
spec 125 4470 6746
spec 26795 4492 26796
= 1 760
refl 4492
law 26799
subst 26798 4492 4470 22138 26800
mp 26793 26797 26801
mp 26779 26792 26802
= 143 7067
imp 26804 89
all 26805
imp 26806 89
= 26784 278
imp 26808 89
all 26809
imp 26810 89
imp 17196 26788
imp 26811 26812
+ 17626 1
= 26814 17
imp 26815 89
all 26816
imp 26817 89
= 26814 5
imp 26819 89
all 26820
imp 26821 89
imp 123 26822
imp 26818 26823
all 26824
spec 140 4492 6746
spec 26825 127 26826
spec 26813 1595 26827
mp 26739 26828 6746
= 127 1595
imp 13357 17196
spec 125 127 6746
spec 26831 1595 26832
= 1 7067
spec 3 127 6746
refl 1595
law 26836
subst 26834 1595 127 26835 26837
mp 26830 26833 26838
mp 26807 26829 26839
mp 26775 26803 26840
mp 26752 26771 26841
mp 26747 26748 26842
mp 296 26743 26843
intro 26844
+ 4096 1
= 26846 142
imp 26847 89
all 26848
imp 26849 89
= 26735 4096
imp 26851 89
all 26852
imp 26853 89
= 26784 17301
imp 26855 89
all 26856
imp 26857 89
+ 17301 1
= 26859 5
imp 26860 89
all 26861
imp 26862 89
imp 26863 26788
imp 26858 26864
spec 26825 2522 26826
spec 26865 127 26866
= 4492 2522
= 760 1
imp 26869 26788
spec 125 4492 6746
spec 26870 2522 26871
= 1 4096
refl 2522
law 26874
subst 26873 2522 4492 6746 26875
mp 26868 26872 26876
mp 26854 26867 26877
+ 17290 1
= 26879 142
imp 26880 89
all 26881
imp 26882 89
= 26846 17290
imp 26884 89
all 26885
imp 26886 89
= 26859 17462
imp 26888 89
all 26889
imp 26890 89
+ 17462 1
= 26892 5
imp 26893 89
all 26894
imp 26895 89
imp 26896 26863
imp 26891 26897
+ 4392 1
= 26899 17
imp 26900 89
all 26901
imp 26902 89
= 26899 5
imp 26904 89
all 26905
imp 26906 89
imp 123 26907
imp 26903 26908
all 26909
spec 140 2522 6746
spec 26910 2520 26911
spec 26898 127 26912
= 298 291
imp 26914 89
all 26915
imp 26916 89
= 26859 4946
imp 26918 89
all 26919
imp 26920 89
imp 123 26921
imp 26917 26922
= 3887 539
imp 26924 89
all 26925
imp 26926 89
+ 21217 1
= 26928 20576
imp 26929 89
all 26930
imp 26931 89
imp 123 26932
imp 26927 26933
all 26934
= 14691 127
imp 26936 89
all 26937
imp 26938 89
+ 4393 1
= 26940 163
imp 26941 89
all 26942
imp 26943 89
imp 123 26944
imp 26939 26945
all 26946
all 26947
spec 172 142 6746
spec 26948 142 26949
spec 26935 1 26950
spec 26923 5 26951
spec 107 142 6746
mp 26183 26952 26953
mp 219 26954 21378
mp 26887 26913 26955
= 2520 127
= 17290 1
imp 26958 26896
spec 125 2520 6746
spec 26959 127 26960
mp 26957 26961 6746
mp 26883 26956 26962
mp 26850 26878 26963
mp 26739 26845 26964
mp 20182 6746 26965
intro 26966
= 4948 142
imp 26968 89
all 26969
imp 26970 89
spec 26969 1 6746
= 20557 760
= 22136 18713
= 4946 142
imp 26974 26975
+ 1 21217
= 26977 13
= 21217 5
imp 26978 26979
all 26980
spec 46 4098 6746
spec 26981 127 26982
spec 26976 142 26983
= 4947 1
+ 17290 4098
+ 17462 4946
= 26987 1
* 278 25
* 291 150
= 26990 1
= 26990 4948
refl 26989
law 26993
subst 26992 25 5 6746 26994
subst 26991 4096 760 6746 26995
= 1 26990
* 291 128
+ 17462 4948
= 26998 26999
* 539 8
+ 20576 17055
= 27001 27002
all 27003
spec 74 278 6746
spec 27004 17 27005
spec 27000 1 27006
subst 26997 26989 26986 27007 26994
subst 26988 26989 760 26996 27008
= 4947 22136
= 1 17462
refl 17290
law 27012
subst 27011 17290 142 6746 27013
refl 20557
law 27015
subst 27010 142 17290 27014 27016
subst 26985 26986 760 27009 27017
mp 26973 26984 27018
mp 20179 26972 27019
intro 27020
mp 26971 6746 27021
intro 27022
gen 27023
mp 122 6746 27024
intro 27025
dne 27026
mp 20182 6746 27027
intro 27028
mp 215 26967 27029
intro 27030
dne 27031
mp 20182 6746 27032
intro 27033
gen 27034
mp 26734 6746 27035
intro 27036
dne 27037
mp 18098 6746 27038
intro 27039
gen 27040
mp 903 6746 27041
intro 27042
dne 27043
intro 27044
intro 27045
gen 27046
gen 27047
gen 27048
mp 4451 26731 27049
intro 27050
spec 228 0 21413
mp 4436 27052 6746
spec 112 1 6746
mp 112 27053 27054
intro 27055
gen 27056
mp 4438 27051 27057
intro 27058
+ 163 1
= 27060 17
imp 27061 89
all 27062
imp 27063 89
= 128 163
imp 27065 89
all 27066
imp 27067 89
= 143 161
imp 27069 89
all 27070
imp 27071 89
= 162 5
imp 27073 89
all 27074
imp 27075 89
imp 27076 1260
imp 27072 27077
imp 123 17196
imp 5670 27079
all 27080
spec 140 17 6746
spec 27081 70 27082
spec 27078 5 27083
= 143 2520
imp 27085 89
all 27086
imp 27087 89
imp 891 27088
spec 921 17 6746
spec 27089 1 27090
spec 16824 1 16825
mp 112 27092 27054
subst 206 0 1 6746 16830
mp 206 6746 27094
intro 27095
mp 12740 27093 27096
mp 891 27091 27097
mp 27068 27084 27098
imp 13358 27076
spec 125 70 6746
spec 27100 5 27101
mp 4426 27102 6746
mp 27064 27099 27103
intro 27104
= 163 900
subst 27106 1 0 6746 13769
subst 13358 21434 0 26475 27107
subst 2596 70 0 27108 26471
mp 1823 6746 27109
intro 27110
mp 207 27105 27111
mp 132 6746 27112
intro 27113
gen 27114
mp 4428 6746 27115
intro 27116
dne 27117
intro 27118
intro 27119
gen 27120
gen 27121
mp 4433 27059 27122
intro 27123
imp 517 22593
all 27125
all 27126
all 27127
all 27128
all 27129
imp 27130 675
imp 27131 89
imp 27132 89
imp 266 27133
imp 27134 89
imp 27135 89
imp 513 27136
imp 27137 89
imp 27138 89
all 27139
imp 27140 89
imp 27141 89
all 27142
imp 27143 89
imp 27144 89
all 27145
imp 27146 89
imp 27147 89
all 27148
imp 27149 89
= 364 288
imp 27151 89
all 27152
imp 27153 89
imp 4538 89
imp 27154 27155
imp 27156 89
* 4554 17
+ 22921 27158
+ 27159 4557
+ 291 4559
= 27160 27161
imp 27162 89
all 27163
imp 27164 89
imp 27165 89
all 27166
imp 27167 89
* 288 17
+ 4380 27169
+ 27170 4557
= 27171 4560
imp 27172 89
all 27173
imp 27174 89
imp 27175 89
all 27176
imp 27177 89
imp 27178 89
imp 27168 27179
imp 27180 89
imp 27181 89
imp 27157 27182
imp 27183 89
imp 27184 89
imp 27150 27185
imp 27186 89
imp 27187 89
all 27188
imp 27189 89
imp 27190 89
all 27191
imp 27192 89
imp 22946 89
= 639 1442
imp 27195 89
all 27196
imp 27197 89
imp 27198 89
imp 23056 27199
imp 27200 89
+ 539 23070
= 23081 27202
imp 27203 89
all 27204
imp 27205 89
imp 27206 89
all 27207
imp 27208 89
imp 27209 89
imp 23078 27210
imp 27211 89
imp 27212 89
imp 27201 27213
imp 27214 89
imp 27215 89
imp 23052 27216
imp 27217 89
imp 27218 89
all 27219
imp 27220 89
imp 27221 89
all 27222
imp 27223 89
= 23215 24547
imp 27225 89
all 27226
imp 27227 89
imp 27228 89
all 27229
imp 27230 89
= 23226 24555
imp 27232 89
all 27233
imp 27234 89
imp 27235 89
all 27236
imp 27237 89
imp 27238 89
imp 27231 27239
imp 27240 89
imp 27241 89
imp 24576 27242
imp 27243 89
imp 27244 89
imp 23200 27245
imp 27246 89
imp 27247 89
all 27248
imp 27249 89
imp 27250 89
all 27251
imp 27252 89
* 769 142
s 27254
= 7 27255
imp 27256 89
all 27257
imp 27258 89
* 1 27255
+ 27260 5
= 278 27261
imp 27262 89
all 27263
imp 27264 89
imp 27265 89
imp 27259 27266
imp 27267 89
imp 27268 89
all 27269
= 7 1026
imp 27271 89
all 27272
imp 27273 89
* 1 1026
+ 27275 5
= 291 27276
imp 27277 89
all 27278
imp 27279 89
imp 27280 89
imp 27274 27281
imp 27282 89
imp 27283 89
all 27284
imp 27285 89
= 539 332
imp 27287 89
all 27288
imp 27289 89
imp 27290 89
imp 330 27291
imp 27292 89
imp 27293 89
all 27294
imp 27295 89
all 27296
spec 981 127 6746
spec 27297 17 27298
spec 27286 291 27299
= 23363 24599
imp 27301 89
all 27302
imp 27303 89
imp 27304 89
all 27305
imp 27306 89
= 23375 24610
imp 27308 89
all 27309
imp 27310 89
imp 27311 89
all 27312
imp 27313 89
imp 27314 89
imp 27307 27315
imp 27316 89
imp 27317 89
imp 24587 27318
imp 27319 89
imp 27320 89
imp 23903 27321
imp 27322 89
imp 27323 89
all 27324
imp 27325 89
imp 27326 89
all 27327
imp 27328 89
= 7 2748
imp 27330 89
all 27331
imp 27332 89
+ 2753 5
= 142 27334
imp 27335 89
all 27336
imp 27337 89
imp 27338 89
imp 27333 27339
imp 27340 89
imp 27341 89
all 27342
imp 1369 89
all 27344
imp 27345 89
= 291 332
imp 27347 89
all 27348
imp 27349 89
imp 27350 89
imp 330 27351
imp 27352 89
imp 27353 89
all 27354
imp 27355 89
all 27356
spec 981 17 6746
spec 27357 5 27358
spec 27346 539 27359
= 24017 24663
imp 27361 89
all 27362
imp 27363 89
imp 27364 89
all 27365
imp 27366 89
= 24026 24675
imp 27368 89
all 27369
imp 27370 89
imp 27371 89
all 27372
imp 27373 89
imp 27374 89
imp 27367 27375
imp 27376 89
imp 27377 89
imp 24658 27378
imp 27379 89
imp 27380 89
imp 24014 27381
imp 27382 89
imp 27383 89
all 27384
imp 27385 89
imp 27386 89
all 27387
imp 27388 89
= 25531 24599
imp 27390 89
all 27391
imp 27392 89
imp 27393 89
all 27394
imp 27395 89
= 25540 24610
imp 27397 89
all 27398
imp 27399 89
imp 27400 89
all 27401
imp 27402 89
imp 27403 89
imp 27396 27404
imp 27405 89
imp 27406 89
imp 24587 27407
imp 27408 89
imp 27409 89
imp 25221 27410
imp 27411 89
imp 27412 89
all 27413
imp 27414 89
spec 27387 5 6746
spec 27413 1 6746
= 288 506
imp 27418 89
all 27419
imp 27420 89
imp 27421 89
imp 504 27422
imp 27423 89
= 394 525
imp 27425 89
all 27426
imp 27427 89
imp 27428 89
imp 523 27429
imp 27430 89
= 394 557
imp 27432 89
all 27433
imp 27434 89
imp 27435 89
imp 555 27436
imp 27437 89
imp 27438 23023
imp 548 27439
imp 27431 27440
imp 14749 27441
all 27442
all 27443
all 27444
all 27445
all 27446
= 364 14757
imp 27448 89
all 27449
imp 27450 89
+ 14762 278
= 288 27452
imp 27453 89
all 27454
imp 27455 89
imp 27456 89
imp 27451 27457
imp 27458 89
imp 27459 420
imp 27460 89
imp 27461 89
imp 27447 27462
imp 27463 89
imp 27464 89
imp 266 27465
imp 27466 89
imp 27467 89
imp 27424 27468
imp 27469 89
imp 27470 89
all 27471
imp 27472 89
imp 27473 89
all 27474
imp 27475 89
imp 27476 89
all 27477
imp 27478 89
spec 23198 278 6746
* 51 539
s 27481
= 307 27482
imp 27483 89
all 27484
imp 27485 89
* 1 27482
+ 27487 51
= 432 27488
imp 27489 89
all 27490
imp 27491 89
imp 27492 89
imp 27486 27493
imp 27494 89
* 363 304
s 27496
= 403 27497
imp 27498 89
all 27499
imp 27500 89
* 1 27497
+ 27502 142
= 1522 27503
imp 27504 89
all 27505
imp 27506 89
imp 27507 89
imp 27501 27508
imp 27509 89
* 549 304
s 27511
= 184 27512
imp 27513 89
all 27514
imp 27515 89
* 1 27512
+ 27517 17
= 1522 27518
imp 27519 89
all 27520
imp 27521 89
imp 27522 89
imp 27516 27523
imp 27524 89
imp 27525 22866
imp 548 27526
imp 27510 27527
imp 3979 27528
all 27529
all 27530
all 27531
all 27532
all 27533
* 1838 539
s 27535
= 403 27536
imp 27537 89
all 27538
imp 27539 89
* 1 27536
+ 27541 142
= 432 27542
imp 27543 89
all 27544
imp 27545 89
imp 27546 89
imp 27540 27547
imp 27548 89
imp 27549 17532
imp 27550 89
imp 27551 89
imp 27534 27552
imp 27553 89
imp 27554 89
imp 266 27555
imp 27556 89
imp 27557 89
imp 27495 27558
imp 27559 89
imp 27560 89
all 27561
imp 27562 89
imp 27563 89
all 27564
imp 27565 89
spec 27477 142 6746
* 51 291
s 27568
= 307 27569
imp 27570 89
all 27571
imp 27572 89
* 1 27569
+ 27574 51
= 539 27575
imp 27576 89
all 27577
imp 27578 89
imp 27579 89
imp 27573 27580
imp 27581 89
* 363 1442
s 27583
= 403 27584
imp 27585 89
all 27586
imp 27587 89
* 1 27584
+ 27589 142
= 304 27590
imp 27591 89
all 27592
imp 27593 89
imp 27594 89
imp 27588 27595
imp 27596 89
= 640 541
imp 27598 89
all 27599
imp 27600 89
imp 27601 89
imp 538 27602
imp 27603 89
* 549 1442
s 27605
= 184 27606
imp 27607 89
all 27608
imp 27609 89
* 1 27606
+ 27611 17
= 304 27612
imp 27613 89
all 27614
imp 27615 89
imp 27616 89
imp 27610 27617
imp 27618 89
= 640 572
imp 27620 89
all 27621
imp 27622 89
imp 27623 89
imp 570 27624
imp 27625 89
imp 27626 22589
imp 27619 27627
imp 27604 27628
imp 27597 27629
imp 517 27630
all 27631
all 27632
all 27633
all 27634
all 27635
* 641 291
s 27637
= 440 27638
imp 27639 89
all 27640
imp 27641 89
* 1 27638
+ 27643 127
= 539 27644
imp 27645 89
all 27646
imp 27647 89
imp 27648 89
imp 27642 27649
imp 27650 89
= 184 658
imp 27652 89
all 27653
imp 27654 89
+ 663 17
= 278 27656
imp 27657 89
all 27658
imp 27659 89
imp 27660 89
imp 27655 27661
imp 27662 89
imp 27663 89
imp 27651 27664
imp 27665 89
imp 27666 89
imp 27636 27667
imp 27668 89
imp 27669 89
imp 15611 27670
imp 27671 89
imp 27672 89
imp 27582 27673
imp 27674 89
imp 27675 89
all 27676
imp 27677 89
spec 27564 127 6746
s 611
= 307 27680
imp 27681 89
all 27682
imp 27683 89
* 1 27680
+ 27685 51
= 291 27686
imp 27687 89
all 27688
imp 27689 89
imp 27690 89
imp 27684 27691
imp 27692 89
* 363 640
s 27694
= 403 27695
imp 27696 89
all 27697
imp 27698 89
* 1 27695
+ 27700 142
= 1442 27701
imp 27702 89
all 27703
imp 27704 89
imp 27705 89
imp 27699 27706
imp 27707 89
= 440 519
imp 27709 89
all 27710
imp 27711 89
+ 524 127
= 288 27713
imp 27714 89
all 27715
imp 27716 89
imp 27717 89
imp 27712 27718
imp 27719 89
* 549 640
s 27721
= 184 27722
imp 27723 89
all 27724
imp 27725 89
* 1 27722
+ 27727 17
= 1442 27728
imp 27729 89
all 27730
imp 27731 89
imp 27732 89
imp 27726 27733
imp 27734 89
= 7 551
imp 27736 89
all 27737
imp 27738 89
+ 556 5
= 288 27740
imp 27741 89
all 27742
imp 27743 89
imp 27744 89
imp 27739 27745
imp 27746 89
imp 27747 2735
imp 27735 27748
imp 27720 27749
imp 27708 27750
imp 2693 27751
all 27752
all 27753
all 27754
all 27755
all 27756
* 289 278
s 27758
= 184 27759
imp 27760 89
all 27761
imp 27762 89
* 1 27759
+ 27764 17
= 291 27765
imp 27766 89
all 27767
imp 27768 89
imp 27769 89
imp 27763 27770
imp 27771 89
imp 27772 27342
imp 27773 89
imp 27774 89
imp 27757 27775
imp 27776 89
imp 27777 89
imp 15673 27778
imp 27779 89
imp 27780 89
imp 27693 27781
imp 27782 89
spec 27676 17 6746
mp 27693 6746 6746
= 639 366
imp 27786 89
all 27787
imp 27788 89
* 441 1442
s 27790
= 364 27791
imp 27792 89
all 27793
imp 27794 89
* 1 27791
+ 27796 278
= 304 27797
imp 27798 89
all 27799
imp 27800 89
imp 27801 89
imp 27795 27802
imp 27803 89
* 441 288
s 27805
= 403 27806
imp 27807 89
all 27808
imp 27809 89
* 1 27806
+ 27811 142
= 640 27812
imp 27813 89
all 27814
imp 27815 89
imp 27816 89
imp 27810 27817
imp 27818 89
* 5802 1442
s 27820
= 440 27821
imp 27822 89
all 27823
imp 27824 89
* 1 27821
+ 27826 127
= 304 27827
imp 27828 89
all 27829
imp 27830 89
imp 27831 89
imp 27825 27832
imp 27833 89
* 5802 288
s 27835
= 7 27836
imp 27837 89
all 27838
imp 27839 89
* 1 27836
+ 27841 5
= 640 27842
imp 27843 89
all 27844
imp 27845 89
imp 27846 89
imp 27840 27847
imp 27848 89
imp 24877 22555
imp 27850 89
* 22559 278
+ 24894 27852
+ 27853 22562
= 27854 24897
imp 27855 89
all 27856
imp 27857 89
imp 27858 89
all 27859
imp 27860 89
+ 24832 22558
+ 27862 22562
= 27863 22576
imp 27864 89
all 27865
imp 27866 89
imp 27867 89
all 27868
imp 27869 89
imp 27870 89
imp 27861 27871
imp 27872 89
imp 27873 89
imp 27851 27874
imp 27875 89
imp 27849 27876
imp 27834 27877
imp 27819 27878
imp 27804 27879
imp 27789 27880
= 1503 4720
imp 27882 89
all 27883
imp 27884 89
* 804 304
s 27886
= 639 27887
imp 27888 89
all 27889
imp 27890 89
* 1 27887
+ 27892 291
= 1522 27893
imp 27894 89
all 27895
imp 27896 89
imp 27897 89
imp 27891 27898
imp 27899 89
* 804 640
s 27901
= 364 27902
imp 27903 89
all 27904
imp 27905 89
* 1 27902
+ 27907 278
= 1442 27908
imp 27909 89
all 27910
imp 27911 89
imp 27912 89
imp 27906 27913
imp 27914 89
* 4279 304
s 27916
= 184 27917
imp 27918 89
all 27919
imp 27920 89
* 1 27917
+ 27922 17
= 1522 27923
imp 27924 89
all 27925
imp 27926 89
imp 27927 89
imp 27921 27928
imp 27929 89
* 4279 640
s 27931
= 7 27932
imp 27933 89
all 27934
imp 27935 89
* 1 27932
+ 27937 5
= 1442 27938
imp 27939 89
all 27940
imp 27941 89
imp 27942 89
imp 27936 27943
imp 27944 89
* 22840 291
+ 24945 27946
+ 27947 22631
= 27948 22634
imp 27949 89
all 27950
imp 27951 89
imp 27952 89
all 27953
imp 27954 89
+ 24881 24956
+ 27956 22631
= 27957 22645
imp 27958 89
all 27959
imp 27960 89
imp 27961 89
all 27962
imp 27963 89
imp 27964 89
imp 27955 27965
imp 27966 89
imp 27967 89
imp 22628 27968
imp 27969 89
imp 27945 27970
imp 27930 27971
imp 27915 27972
imp 27900 27973
imp 27885 27974
all 27975
= 2746 3213
imp 27977 89
all 27978
imp 27979 89
* 769 1522
s 27981
= 1503 27982
imp 27983 89
all 27984
imp 27985 89
* 1 27982
+ 27987 539
= 394 27988
imp 27989 89
all 27990
imp 27991 89
imp 27992 89
imp 27986 27993
imp 27994 89
* 769 1442
s 27996
= 440 27997
imp 27998 89
all 27999
imp 28000 89
* 1 27997
+ 28002 127
= 304 28003
imp 28004 89
all 28005
imp 28006 89
imp 28007 89
imp 28001 28008
imp 28009 89
* 4871 1522
s 28011
= 184 28012
imp 28013 89
all 28014
imp 28015 89
* 1 28012
+ 28017 17
= 394 28018
imp 28019 89
all 28020
imp 28021 89
imp 28022 89
imp 28016 28023
imp 28024 89
* 4871 1442
s 28026
= 7 28027
imp 28028 89
all 28029
imp 28030 89
* 1 28027
+ 28032 5
= 304 28033
imp 28034 89
all 28035
imp 28036 89
imp 28037 89
imp 28031 28038
imp 28039 89
* 598 432
+ 28041 22997
+ 28042 22699
= 28043 22702
imp 28044 89
all 28045
imp 28046 89
imp 28047 89
all 28048
imp 28049 89
* 580 432
+ 28051 23007
+ 28052 22699
= 28053 22711
imp 28054 89
all 28055
imp 28056 89
imp 28057 89
all 28058
imp 28059 89
imp 28060 89
imp 28050 28061
imp 28062 89
imp 28063 89
imp 22698 28064
imp 28065 89
imp 28040 28066
imp 28025 28067
imp 28010 28068
imp 27995 28069
imp 27980 28070
all 28071
all 28072
= 290 3032
imp 28074 89
all 28075
imp 28076 89
* 289 394
s 28078
= 403 28079
imp 28080 89
all 28081
imp 28082 89
* 1 28079
+ 28084 142
= 365 28085
imp 28086 89
all 28087
imp 28088 89
imp 28089 89
imp 28083 28090
imp 28091 89
* 289 304
s 28093
= 440 28094
imp 28095 89
all 28096
imp 28097 89
* 1 28094
+ 28099 127
= 1522 28100
imp 28101 89
all 28102
imp 28103 89
imp 28104 89
imp 28098 28105
imp 28106 89
* 2265 394
s 28108
= 184 28109
imp 28110 89
all 28111
imp 28112 89
* 1 28109
+ 28114 17
= 365 28115
imp 28116 89
all 28117
imp 28118 89
imp 28119 89
imp 28113 28120
imp 28121 89
* 2265 304
s 28123
= 7 28124
imp 28125 89
all 28126
imp 28127 89
* 1 28124
+ 28129 5
= 1522 28130
imp 28131 89
all 28132
imp 28133 89
imp 28134 89
imp 28128 28135
imp 28136 89
imp 28137 23170
imp 28122 28138
imp 28107 28139
imp 28092 28140
imp 28077 28141
all 28142
all 28143
all 28144
* 363 365
s 28146
= 403 28147
imp 28148 89
all 28149
imp 28150 89
* 1 28147
+ 28152 142
= 2702 28153
imp 28154 89
all 28155
imp 28156 89
imp 28157 89
imp 28151 28158
imp 28159 89
* 363 1522
s 28161
= 440 28162
imp 28163 89
all 28164
imp 28165 89
* 1 28162
+ 28167 127
= 394 28168
imp 28169 89
all 28170
imp 28171 89
imp 28172 89
imp 28166 28173
imp 28174 89
* 549 365
s 28176
= 184 28177
imp 28178 89
all 28179
imp 28180 89
* 1 28177
+ 28182 17
= 2702 28183
imp 28184 89
all 28185
imp 28186 89
imp 28187 89
imp 28181 28188
imp 28189 89
* 549 1522
s 28191
= 7 28192
imp 28193 89
all 28194
imp 28195 89
* 1 28192
+ 28197 5
= 394 28198
imp 28199 89
all 28200
imp 28201 89
imp 28202 89
imp 28196 28203
imp 28204 89
imp 28205 23316
imp 28190 28206
imp 28175 28207
imp 28160 28208
imp 8710 28209
all 28210
all 28211
all 28212
all 28213
spec 28214 142 6746
spec 28145 127 28215
spec 28073 17 28216
spec 27976 5 28217
spec 27881 1 28218
+ 394 1
= 28220 2834
imp 28221 89
all 28222
imp 28223 89
= 639 365
imp 28225 89
all 28226
imp 28227 89
+ 365 1
= 28229 5
imp 28230 89
all 28231
imp 28232 89
imp 28233 12381
imp 28228 28234
= 1503 17
imp 28236 89
all 28237
imp 28238 89
= 1503 5
imp 28240 89
all 28241
imp 28242 89
imp 123 28243
imp 28239 28244
all 28245
spec 140 402 6746
spec 28246 1522 28247
spec 28235 1523 28248
mp 2693 28249 6746
spec 117 1522 6746
mp 28224 28250 28251
mp 2838 28219 28252
mp 27708 28253 6746
mp 27720 28254 6746
mp 27735 28255 6746
mp 27747 28256 6746
intro 28257
intro 28258
intro 28259
intro 28260
intro 28261
gen 28262
gen 28263
gen 28264
gen 28265
gen 28266
mp 27757 6746 28267
mp 27772 6746 6746
mp 27341 28269 6746
intro 28270
mp 27774 28268 28271
intro 28272
mp 27777 15725 28273
intro 28274
mp 27780 27785 28275
intro 28276
mp 27783 27784 28277
intro 28278
mp 27678 27679 28279
intro 28280
mp 27566 27567 28281
intro 28282
mp 27479 27480 28283
intro 28284
mp 23200 6746 28285
= 1503 2846
imp 28287 89
all 28288
imp 28289 89
+ 2851 539
= 142 28291
imp 28292 89
all 28293
imp 28294 89
imp 28295 89
imp 28290 28296
imp 28297 89
* 2265 278
s 28299
= 2746 28300
imp 28301 89
all 28302
imp 28303 89
* 1 28300
+ 28305 432
= 291 28306
imp 28307 89
all 28308
imp 28309 89
imp 28310 89
imp 28304 28311
imp 28312 89
= 4982 641
imp 28314 89
all 28315
imp 28316 89
* 641 142
s 28318
= 184 28319
imp 28320 89
all 28321
imp 28322 89
* 1 28319
+ 28324 17
= 278 28325
imp 28326 89
all 28327
imp 28328 89
imp 28329 89
imp 28323 28330
imp 28331 89
* 1945 291
s 28333
= 290 28334
imp 28335 89
all 28336
imp 28337 89
* 1 28334
+ 28339 288
= 539 28340
imp 28341 89
all 28342
imp 28343 89
imp 28344 89
imp 28338 28345
imp 28346 89
* 1945 142
s 28348
= 7 28349
imp 28350 89
all 28351
imp 28352 89
* 1 28349
+ 28354 5
= 278 28355
imp 28356 89
all 28357
imp 28358 89
imp 28359 89
imp 28353 28360
imp 28361 89
imp 24580 24592
imp 28363 89
* 23359 127
+ 25529 28365
+ 28366 23362
= 28367 24599
imp 28368 89
all 28369
imp 28370 89
imp 28371 89
all 28372
imp 28373 89
+ 2414 23358
+ 28375 23362
= 28376 24628
imp 28377 89
all 28378
imp 28379 89
imp 28380 89
all 28381
imp 28382 89
imp 28383 89
imp 28374 28384
imp 28385 89
imp 28386 89
imp 28364 28387
imp 28388 89
imp 28362 28389
imp 28347 28390
imp 28332 28391
imp 27651 28392
imp 28317 28393
= 3336 1838
imp 28395 89
all 28396
imp 28397 89
* 1838 278
s 28399
= 440 28400
imp 28401 89
all 28402
imp 28403 89
* 1 28400
+ 28405 127
= 291 28406
imp 28407 89
all 28408
imp 28409 89
imp 28410 89
imp 28404 28411
imp 28412 89
* 2015 539
s 28414
= 184 28415
imp 28416 89
all 28417
imp 28418 89
* 1 28415
+ 28420 17
= 432 28421
imp 28422 89
all 28423
imp 28424 89
imp 28425 89
imp 28419 28426
imp 28427 89
* 2015 278
s 28429
= 7 28430
imp 28431 89
all 28432
imp 28433 89
* 1 28430
+ 28435 5
= 291 28436
imp 28437 89
all 28438
imp 28439 89
imp 28440 89
imp 28434 28441
imp 28442 89
imp 28443 4201
imp 28428 28444
imp 28413 28445
imp 27549 28446
imp 28398 28447
all 28448
* 404 432
s 28450
= 364 28451
imp 28452 89
all 28453
imp 28454 89
* 1 28451
+ 28456 278
= 288 28457
imp 28458 89
all 28459
imp 28460 89
imp 28461 89
imp 28455 28462
imp 28463 89
* 404 291
s 28465
= 440 28466
imp 28467 89
all 28468
imp 28469 89
* 1 28466
+ 28471 127
= 539 28472
imp 28473 89
all 28474
imp 28475 89
imp 28476 89
imp 28470 28477
imp 28478 89
* 5822 432
s 28480
= 184 28481
imp 28482 89
all 28483
imp 28484 89
* 1 28481
+ 28486 17
= 288 28487
imp 28488 89
all 28489
imp 28490 89
imp 28491 89
imp 28485 28492
imp 28493 89
* 5822 291
s 28495
= 7 28496
imp 28497 89
all 28498
imp 28499 89
* 1 28496
+ 28501 5
= 539 28502
imp 28503 89
all 28504
imp 28505 89
imp 28506 89
imp 28500 28507
imp 28508 89
* 365 291
+ 28510 2920
+ 28511 2922
= 28512 2925
imp 28513 89
all 28514
imp 28515 89
imp 28516 89
all 28517
imp 28518 89
+ 24672 2934
+ 28520 2922
= 28521 2937
imp 28522 89
all 28523
imp 28524 89
imp 28525 89
all 28526
imp 28527 89
imp 28528 89
imp 28519 28529
imp 28530 89
imp 28531 89
imp 2917 28532
imp 28533 89
imp 28509 28534
imp 28494 28535
imp 28479 28536
imp 28464 28537
imp 7206 28538
all 28539
all 28540
* 1523 288
s 28542
= 403 28543
imp 28544 89
all 28545
imp 28546 89
* 1 28543
+ 28548 142
= 640 28549
imp 28550 89
all 28551
imp 28552 89
imp 28553 89
imp 28547 28554
imp 28555 89
* 1523 539
s 28557
= 440 28558
imp 28559 89
all 28560
imp 28561 89
* 1 28558
+ 28563 127
= 432 28564
imp 28565 89
all 28566
imp 28567 89
imp 28568 89
imp 28562 28569
imp 28570 89
* 4644 288
s 28572
= 184 28573
imp 28574 89
all 28575
imp 28576 89
* 1 28573
+ 28578 17
= 640 28579
imp 28580 89
all 28581
imp 28582 89
imp 28583 89
imp 28577 28584
imp 28585 89
* 4644 539
s 28587
= 7 28588
imp 28589 89
all 28590
imp 28591 89
* 1 28588
+ 28593 5
= 432 28594
imp 28595 89
all 28596
imp 28597 89
imp 28598 89
imp 28592 28599
imp 28600 89
imp 28601 22438
imp 28586 28602
imp 28571 28603
imp 28556 28604
imp 7652 28605
all 28606
all 28607
all 28608
imp 2838 27751
all 28610
all 28611
all 28612
all 28613
spec 28614 432 6746
spec 28609 5 28615
spec 28541 1 28616
spec 28449 539 28617
spec 28394 291 28618
mp 10517 28619 10564
mp 27772 28620 6746
mp 27341 28621 6746
mp 28313 28622 6746
mp 28298 28623 6746
mp 27244 28286 28624
intro 28625
mp 27247 27417 28626
intro 28627
mp 27415 27416 28628
intro 28629
mp 27389 6746 28630
intro 28631
gen 28632
mp 27343 27360 28633
intro 28634
dne 28635
mp 27329 6746 28636
intro 28637
gen 28638
mp 27270 27300 28639
intro 28640
dne 28641
intro 28642
mp 4309 6746 6746
intro 28644
intro 28645
mp 4311 6746 28646
intro 28647
dne 28648
mp 4309 28643 28649
intro 28650
mp 4294 6746 6746
intro 28652
intro 28653
mp 4311 6746 28654
intro 28655
dne 28656
mp 4294 28651 28657
intro 28658
mp 4312 6746 6746
intro 28660
intro 28661
mp 4314 6746 28662
intro 28663
dne 28664
mp 4312 28659 28665
intro 28666
mp 4278 6746 6746
intro 28668
intro 28669
mp 4314 6746 28670
intro 28671
dne 28672
mp 4278 28667 28673
intro 28674
mp 4315 6746 6746
intro 28676
intro 28677
mp 4317 6746 28678
intro 28679
dne 28680
mp 4315 28675 28681
intro 28682
mp 4317 6746 13937
intro 28684
dne 28685
mp 266 28683 28686
intro 28687
mp 4318 6746 6746
intro 28689
intro 28690
mp 4320 6746 28691
intro 28692
dne 28693
mp 4318 28688 28694
intro 28695
mp 513 6746 6746
intro 28697
intro 28698
mp 4320 6746 28699
intro 28700
dne 28701
mp 513 28696 28702
intro 28703
mp 4321 28704 6746
mp 27253 6746 28705
intro 28706
gen 28707
mp 4323 6746 28708
intro 28709
dne 28710
mp 27224 6746 28711
intro 28712
gen 28713
mp 4326 6746 28714
intro 28715
dne 28716
mp 27194 6746 28717
intro 28718
gen 28719
mp 4329 6746 28720
intro 28721
dne 28722
mp 27193 6746 28723
intro 28724
gen 28725
mp 4332 6746 28726
intro 28727
dne 28728
intro 28729
gen 28730
gen 28731
gen 28732
gen 28733
gen 28734
gen 28735
mp 4425 27124 28736
intro 28737
imp 13405 19461
imp 28739 89
imp 22769 89
imp 22805 19882
imp 28742 89
= 278 51
imp 28744 12694
imp 28745 89
s 8463
= 1503 28747
imp 28748 89
all 28749
imp 28750 89
* 1 28747
+ 28752 539
= 278 28753
imp 28754 89
all 28755
imp 28756 89
imp 28757 89
imp 28751 28758
imp 28759 89
= 7 28747
imp 28761 89
all 28762
imp 28763 89
+ 28752 5
= 278 28765
imp 28766 89
all 28767
imp 28768 89
imp 28769 89
imp 28764 28770
imp 28771 89
imp 28772 13964
imp 28760 28773
= 184 27680
imp 28775 89
all 28776
imp 28777 89
+ 27685 17
= 291 28779
imp 28780 89
all 28781
imp 28782 89
imp 28783 89
imp 28778 28784
imp 28785 89
= 7 27680
imp 28787 89
all 28788
imp 28789 89
+ 27685 5
= 291 28791
imp 28792 89
all 28793
imp 28794 89
imp 28795 89
imp 28790 28796
imp 28797 89
imp 28798 119
imp 28786 28799
all 28800
spec 15894 0 15908
spec 28801 278 28802
spec 28774 51 28803
mp 4223 28804 6746
mp 513 28805 6746
mp 28744 6746 28806
= 639 13829
imp 28808 89
all 28809
imp 28810 89
+ 13834 291
= 127 28812
imp 28813 89
all 28814
imp 28815 89
imp 28816 89
imp 28811 28817
imp 28818 89
imp 13854 15846
imp 28819 28820
spec 13883 142 13905
spec 28821 0 28822
mp 4235 28823 6746
mp 266 28824 6746
mp 1508 28807 28825
intro 28826
intro 28827
mp 4235 6746 6746
intro 28829
intro 28830
mp 4237 6746 28831
intro 28832
dne 28833
mp 4235 28828 28834
intro 28835
mp 4223 6746 6746
intro 28837
intro 28838
mp 4237 6746 28839
intro 28840
dne 28841
mp 4223 28836 28842
intro 28843
mp 4238 6746 6746
intro 28845
intro 28846
mp 4240 6746 28847
intro 28848
dne 28849
mp 4238 28844 28850
intro 28851
mp 4211 6746 6746
intro 28853
intro 28854
mp 4240 6746 28855
intro 28856
dne 28857
mp 4211 28852 28858
intro 28859
mp 4241 6746 6746
intro 28861
intro 28862
mp 4243 6746 28863
intro 28864
dne 28865
mp 4241 28860 28866
intro 28867
mp 4243 6746 13937
intro 28869
dne 28870
mp 266 28868 28871
intro 28872
mp 4244 6746 6746
intro 28874
intro 28875
mp 4246 6746 28876
intro 28877
dne 28878
mp 4244 28873 28879
intro 28880
mp 4246 6746 28699
intro 28882
dne 28883
mp 513 28881 28884
intro 28885
mp 4247 28886 6746
mp 28746 6746 28887
intro 28888
gen 28889
mp 4249 6746 28890
intro 28891
dne 28892
mp 28743 6746 28893
intro 28894
gen 28895
mp 4252 6746 28896
intro 28897
dne 28898
mp 28741 6746 28899
intro 28900
gen 28901
mp 4255 6746 28902
intro 28903
dne 28904
mp 28740 6746 28905
intro 28906
gen 28907
mp 4258 6746 28908
intro 28909
dne 28910
intro 28911
gen 28912
gen 28913
gen 28914
gen 28915
gen 28916
mp 4268 28738 28917
intro 28918
imp 4132 1593
imp 1500 1650
imp 28921 89
imp 28922 89
imp 796 28923
imp 28924 89
imp 28925 89
imp 4138 28926
imp 28927 89
imp 28928 89
all 28929
imp 28930 89
imp 28931 89
all 28932
imp 28933 89
imp 28934 89
all 28935
imp 28936 89
imp 28937 89
all 28938
imp 28939 89
imp 4137 28940
imp 28941 89
imp 28920 28942
imp 28943 89
= 440 127
imp 28945 89
all 28946
imp 28947 89
imp 28948 1823
= 2128 291
imp 1476 2167
imp 28951 89
imp 28952 89
imp 28950 28953
imp 28954 89
imp 28955 89
all 28956
imp 28957 89
imp 28958 89
all 28959
imp 28960 89
imp 28961 89
all 28962
imp 28963 89
imp 28964 89
all 28965
imp 28966 89
imp 20230 28967
imp 28968 89
imp 28949 28969
imp 28970 89
imp 28948 206
imp 1476 2192
imp 28973 89
imp 28974 89
imp 28950 28975
imp 28976 89
imp 28977 89
all 28978
imp 28979 89
imp 28980 89
all 28981
imp 28982 89
imp 28983 89
all 28984
imp 28985 89
imp 28986 89
all 28987
imp 28988 89
imp 20230 28989
imp 28990 89
imp 28972 28991
imp 28992 89
imp 28993 119
imp 28971 28994
= 403 142
imp 28996 89
all 28997
imp 28998 89
imp 28999 1823
= 1829 539
imp 2140 1905
imp 29002 89
imp 29003 89
imp 29001 29004
imp 29005 89
imp 29006 89
all 29007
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
imp 26173 29018
imp 29019 89
imp 29000 29020
imp 29021 89
imp 28999 206
imp 2140 5680
imp 29024 89
imp 29025 89
imp 29001 29026
imp 29027 89
imp 29028 89
all 29029
imp 29030 89
imp 29031 89
all 29032
imp 29033 89
imp 29034 89
all 29035
imp 29036 89
imp 29037 89
all 29038
imp 29039 89
imp 26173 29040
imp 29041 89
imp 29023 29042
imp 29043 89
imp 29044 119
imp 29022 29045
all 29046
= 364 127
imp 29048 89
all 29049
imp 29050 89
imp 29051 1823
= 128 278
imp 29053 89
all 29054
imp 29055 89
= 2128 432
imp 1865 2167
imp 29058 89
imp 29059 89
imp 29057 29060
imp 29061 89
imp 29062 89
all 29063
imp 29064 89
imp 29065 89
all 29066
imp 29067 89
imp 29068 89
all 29069
imp 29070 89
imp 29071 89
all 29072
imp 29073 89
imp 29056 29074
imp 29075 89
imp 29052 29076
imp 29077 89
imp 29051 206
imp 1865 2192
imp 29080 89
imp 29081 89
imp 29057 29082
imp 29083 89
imp 29084 89
all 29085
imp 29086 89
imp 29087 89
all 29088
imp 29089 89
imp 29090 89
all 29091
imp 29092 89
imp 29093 89
all 29094
imp 29095 89
imp 29056 29096
imp 29097 89
imp 29079 29098
imp 29099 89
imp 29100 119
imp 29078 29101
all 29102
all 29103
spec 2218 5 6746
spec 29104 5 29105
spec 29047 1 29106
spec 28995 51 29107
mp 4159 29108 6746
spec 2245 5 6746
mp 28944 29109 29110
intro 29111
gen 29112
gen 29113
mp 4162 28919 29114
intro 29115
= 4947 21007
imp 29117 89
all 29118
imp 29119 89
imp 29120 89
all 29121
imp 29122 89
= 20952 21015
imp 29124 89
all 29125
imp 29126 89
imp 29127 89
all 29128
imp 29129 89
= 21980 21024
imp 29131 89
all 29132
imp 29133 89
imp 29134 89
all 29135
imp 29136 89
+ 432 2809
+ 291 2811
= 29138 29139
imp 29140 89
all 29141
imp 29142 89
imp 29143 89
all 29144
imp 29145 89
* 432 148
+ 539 29147
= 29148 21024
imp 29149 89
all 29150
imp 29151 89
spec 29144 150 6746
* 539 150
+ 291 29154
* 539 25
+ 142 29156
= 29155 29157
spec 29150 25 6746
= 29148 1
+ 26585 20576
+ 539 2820
+ 29162 4393
= 29163 1
+ 278 21217
+ 29165 20576
+ 291 4380
+ 29167 4393
= 29168 1
+ 20577 21217
+ 291 4393
+ 29171 4380
= 29172 1
+ 21015 21217
+ 22036 4380
= 29175 1
+ 21196 142
+ 21075 29177
* 432 150
+ 278 29179
= 1 29180
= 29180 1
+ 21075 21196
+ 142 29183
* 5 432
* 127 432
+ 29185 29186
+ 278 29187
= 29188 1
+ 142 21196
+ 21075 29190
+ 278 29186
+ 29185 29192
+ 29185 1
= 29193 29194
spec 18905 21196 18906
refl 29191
law 29197
subst 29195 29190 29177 29196 29198
+ 278 29194
+ 29185 5666
= 29200 29201
+ 291 8
+ 5 298
= 29203 29204
all 29205
spec 34 142 6746
spec 29206 21075 29207
spec 29202 21196 29208
subst 29189 29191 29178 29199 29209
= 29180 5666
= 29179 1
* 539 42
* 432 4519
= 29214 1
+ 17055 21217
+ 2649 4380
= 29217 1
+ 21075 21217
+ 29185 4380
= 29220 29194
* 1 432
= 2651 29222
spec 66 539 6746
spec 29223 17 29224
refl 29219
law 29226
subst 29221 21217 21196 29225 29227
+ 1 4380
= 29217 29229
spec 29223 1 29224
refl 29216
law 29232
subst 29230 17055 21075 29231 29233
subst 29218 29219 29183 29228 29234
* 432 8
+ 2649 2651
= 29236 29237
* 288 8
+ 2809 2811
= 29239 29240
all 29241
spec 74 539 6746
spec 29242 1 29243
spec 29238 17 29244
subst 29215 29216 29183 29235 29245
= 29179 2651
refl 29156
law 29248
subst 29247 25 42 26010 29249
subst 29212 29213 29183 29246 29250
refl 29157
law 29252
subst 29211 29156 29183 29251 29253
subst 29182 29184 29178 29210 29254
subst 29181 29157 29178 29255 29253
+ 21075 142
+ 29257 21196
+ 29185 278
+ 29259 29186
= 29260 1
+ 29259 1
= 29262 29201
* 17 288
+ 29264 5
+ 29265 1
+ 29264 8
= 29266 29267
all 29268
spec 23 21075 6746
spec 29269 142 29270
spec 29263 21196 29271
subst 29261 29191 29178 29199 29272
+ 29257 21217
+ 29259 4380
= 29275 29262
refl 29274
law 29277
subst 29276 21217 21196 29225 29278
= 29175 29229
= 22036 1
+ 142 21075
spec 18905 21075 18906
= 22036 5666
refl 21015
law 29285
subst 29284 17055 21075 29231 29286
subst 29281 29282 29257 29283 29287
refl 29174
law 29289
subst 29280 21015 29257 29288 29290
subst 29176 29274 29258 29279 29291
subst 29176 29258 29178 29273 29292
subst 29176 29178 29157 29256 29293
= 29172 29229
refl 29170
law 29296
subst 29295 20577 21015 6746 29297
subst 29173 29174 29157 29294 29298
+ 21196 278
+ 21084 29300
= 1 29172
+ 21084 278
+ 29303 21196
* 17 432
+ 29305 291
+ 29306 29186
= 29307 1
+ 278 21196
+ 21084 29309
+ 291 29186
+ 29305 29311
+ 29305 1
= 29312 29313
+ 1 291
= 298 29315
spec 15 278 6746
spec 29316 21196 29317
refl 29310
law 29319
subst 29314 29309 29300 29318 29320
+ 29306 1
+ 29305 298
= 29322 29323
* 127 288
+ 29325 5
+ 29326 1
+ 29325 8
= 29327 29328
all 29329
spec 23 21084 6746
spec 29330 278 29331
spec 29324 21196 29332
subst 29308 29310 29301 29321 29333
+ 29303 21217
+ 29306 4380
= 29336 29322
refl 29335
law 29338
subst 29337 21217 21196 29225 29339
= 29171 1
+ 278 21084
spec 29316 21084 29317
= 29171 298
spec 29223 5 29224
refl 20577
law 29346
subst 29344 20576 21084 29345 29347
subst 29341 29342 29303 29343 29348
subst 29295 20577 29303 29349 29297
subst 29173 29335 29304 29340 29350
subst 29173 29304 29301 29334 29351
subst 29302 29170 29301 29352 29297
+ 29300 21084
+ 29186 291
+ 29355 29305
= 29356 1
+ 21196 29303
+ 29186 29313
+ 29186 1
+ 29305 29360
= 29359 29361
* 142 288
+ 29363 8
+ 29363 1
+ 5 29365
= 29364 29366
all 29367
spec 34 21196 6746
spec 29368 21084 29369
spec 29362 278 29370
+ 21196 29342
+ 291 29305
+ 29186 29373
= 29374 29360
refl 29372
law 29376
subst 29375 29342 29303 29343 29377
+ 29355 1
+ 29186 298
= 29379 29380
+ 29363 5
+ 29382 1
= 29383 29364
all 29384
spec 23 21196 6746
spec 29385 278 29386
spec 29381 21084 29387
subst 29357 29372 29358 29378 29388
subst 29357 29358 29301 29371 29389
+ 29300 20576
+ 29355 4393
= 29392 29379
refl 29391
law 29394
subst 29393 20576 21084 29345 29395
+ 1 4393
= 29168 29397
= 29167 1
= 29167 298
refl 29165
law 29401
subst 29400 21217 21196 29225 29402
subst 29399 29309 29300 29318 29403
refl 29166
law 29405
subst 29398 29165 29300 29404 29406
subst 29169 29391 29354 29396 29407
subst 29169 29354 29301 29390 29408
subst 29169 29301 29170 29353 29409
subst 29169 29170 29157 29299 29410
= 29163 29397
refl 29161
law 29413
subst 29412 26585 29165 6746 29414
subst 29164 29166 29157 29411 29415
+ 21125 291
+ 21084 29417
= 1 29163
+ 29417 21084
* 142 432
+ 29421 539
+ 29422 29305
= 29423 1
+ 21084 291
+ 21125 29425
+ 29421 29313
+ 29421 1
+ 29305 29428
= 29427 29429
* 278 288
+ 29431 8
+ 29431 1
+ 5 29433
= 29432 29434
all 29435
spec 34 21125 6746
spec 29436 21084 29437
spec 29430 291 29438
+ 291 21084
+ 21125 29440
+ 539 29305
+ 29421 29442
= 29443 29428
+ 1 539
= 3887 29445
spec 15 291 6746
spec 29446 21084 29447
refl 29441
law 29449
subst 29444 29440 29425 29448 29450
+ 29422 1
+ 29421 3887
= 29452 29453
+ 29431 5
+ 29455 1
= 29456 29432
all 29457
spec 23 21125 6746
spec 29458 291 29459
spec 29454 21084 29460
subst 29424 29441 29426 29451 29461
subst 29424 29426 29418 29439 29462
+ 29417 20576
+ 29422 4393
= 29465 29452
refl 29464
law 29467
subst 29466 20576 21084 29345 29468
= 29162 1
+ 291 21125
spec 29446 21125 29447
= 29162 3887
spec 29223 127 29224
refl 26585
law 29475
subst 29473 4392 21125 29474 29476
subst 29470 29471 29417 29472 29477
subst 29412 26585 29417 29478 29414
subst 29164 29464 29420 29469 29479
subst 29164 29420 29418 29463 29480
subst 29419 29161 29418 29481 29414
+ 21084 21125
+ 291 29483
+ 29305 29421
+ 539 29485
= 29486 1
+ 21084 29471
+ 539 29421
+ 29305 29489
= 29490 29313
refl 29488
law 29492
subst 29491 29471 29417 29472 29493
+ 539 29313
+ 29305 3887
= 29495 29496
+ 432 8
+ 5 14691
= 29498 29499
all 29500
spec 34 291 6746
spec 29501 21084 29502
spec 29497 21125 29503
subst 29487 29488 29418 29494 29504
= 29148 3887
= 29147 1
* 539 4519
* 432 4468
= 29509 1
+ 20576 4392
+ 4393 2820
= 29512 1
+ 21084 4392
+ 29305 2820
= 29515 29313
refl 29514
law 29517
subst 29516 4392 21125 29474 29518
+ 1 2820
= 29512 29520
refl 29511
law 29522
subst 29521 20576 21084 29345 29523
subst 29513 29514 29483 29519 29524
* 432 25
+ 4393 2651
= 29526 29527
spec 29242 5 29243
spec 29528 127 29529
subst 29510 29511 29483 29525 29530
= 29147 2651
refl 29154
law 29533
subst 29532 150 4519 18749 29534
subst 29507 29508 29483 29531 29535
refl 29155
law 29537
subst 29506 29154 29483 29536 29538
subst 29160 29484 29418 29505 29539
subst 29160 29418 29161 29482 29540
subst 29160 29161 29157 29416 29541
mp 29158 29159 29542
intro 29543
mp 29152 29153 29544
intro 29545
mp 29146 6746 29546
intro 29547
gen 29548
mp 21018 6746 29549
intro 29550
dne 29551
mp 29137 6746 29552
intro 29553
gen 29554
mp 21021 6746 29555
intro 29556
dne 29557
mp 29130 6746 29558
intro 29559
gen 29560
mp 4102 6746 29561
intro 29562
dne 29563
mp 29123 6746 29564
intro 29565
gen 29566
mp 4105 6746 29567
intro 29568
dne 29569
intro 29570
intro 29571
gen 29572
gen 29573
gen 29574
gen 29575
mp 4128 29116 29576
intro 29577
imp 2801 21583
all 29579
imp 29580 89
imp 819 29581
imp 29582 89
imp 29583 89
imp 266 29584
imp 29585 89
imp 29586 89
all 29587
imp 29588 89
imp 29589 89
all 29590
imp 29591 89
imp 14793 697
imp 29593 89
imp 29594 89
imp 14745 29595
imp 29596 89
imp 29597 89
all 29598
imp 29599 89
imp 29600 89
all 29601
imp 29602 89
imp 29603 89
all 29604
imp 29605 89
imp 29606 7367
imp 29607 89
imp 29608 89
imp 29592 29609
imp 29610 89
imp 29611 89
all 29612
imp 29613 89
imp 29614 89
all 29615
imp 29616 89
imp 14882 6705
imp 29618 89
imp 29619 89
all 29620
imp 29621 89
imp 29622 89
all 29623
imp 29624 89
imp 29625 89
all 29626
imp 29627 89
imp 29628 730
imp 29629 89
imp 29630 89
imp 287 29631
imp 29632 89
imp 29633 89
all 29634
imp 29635 89
imp 29636 89
all 29637
imp 29638 89
imp 4549 29639
all 29640
imp 29641 89
imp 1488 29642
imp 29643 89
imp 29644 89
imp 266 29645
imp 29646 89
imp 29647 89
all 29648
imp 29649 89
imp 29650 89
all 29651
imp 29652 89
imp 15026 697
imp 29654 89
imp 29655 89
imp 14978 29656
imp 29657 89
imp 29658 89
all 29659
imp 29660 89
imp 29661 89
all 29662
imp 29663 89
imp 29664 89
all 29665
imp 29666 89
imp 29667 15042
imp 29668 89
imp 29669 89
imp 29653 29670
imp 29671 89
imp 29672 89
all 29673
imp 29674 89
imp 29675 89
all 29676
imp 29677 89
imp 29667 15084
imp 29679 89
imp 29680 89
imp 15068 29681
imp 29682 89
imp 29683 89
all 29684
imp 29685 89
imp 29686 89
all 29687
spec 3682 127 6746
mp 15098 29689 15100
imp 15170 7160
imp 29691 89
imp 29692 89
all 29693
imp 29694 89
imp 29695 89
all 29696
imp 29697 89
imp 29698 89
all 29699
imp 29700 89
imp 29701 730
imp 29702 89
imp 29703 89
imp 287 29704
imp 29705 89
imp 29706 89
all 29707
imp 29708 89
imp 29709 89
all 29710
imp 29711 89
imp 15105 29712
all 29713
imp 29714 89
imp 2152 29715
imp 29716 89
imp 29717 89
imp 266 29718
imp 29719 89
imp 29720 89
all 29721
imp 29722 89
imp 29723 89
all 29724
imp 29725 89
imp 15314 697
imp 29727 89
imp 29728 89
imp 15266 29729
imp 29730 89
imp 29731 89
all 29732
imp 29733 89
imp 29734 89
all 29735
imp 29736 89
imp 29737 89
all 29738
imp 29739 89
imp 29740 15330
imp 29741 89
imp 29742 89
imp 29726 29743
imp 29744 89
imp 29745 89
all 29746
imp 29747 89
imp 29748 89
all 29749
imp 29750 89
imp 15410 7606
imp 29752 89
imp 29753 89
all 29754
imp 29755 89
imp 29756 89
all 29757
imp 29758 89
imp 29759 89
all 29760
imp 29761 89
imp 29762 730
imp 29763 89
imp 29764 89
imp 287 29765
imp 29766 89
imp 29767 89
all 29768
imp 29769 89
imp 29770 89
all 29771
imp 29772 89
imp 15345 29773
all 29774
imp 29775 89
imp 1884 29776
imp 29777 89
imp 29778 89
imp 266 29779
imp 29780 89
imp 29781 89
all 29782
imp 29783 89
imp 29784 89
all 29785
imp 29786 89
imp 15554 697
imp 29788 89
imp 29789 89
imp 15506 29790
imp 29791 89
imp 29792 89
all 29793
imp 29794 89
imp 29795 89
all 29796
imp 29797 89
imp 29798 89
all 29799
imp 29800 89
imp 29801 15570
imp 29802 89
imp 29803 89
imp 29787 29804
imp 29805 89
imp 29806 89
all 29807
imp 29808 89
imp 29809 89
all 29810
imp 29811 89
imp 1464 29715
imp 29813 89
imp 29814 89
imp 266 29815
imp 29816 89
imp 29817 89
all 29818
imp 29819 89
imp 29820 89
all 29821
imp 29822 89
imp 29740 15594
imp 29824 89
imp 29825 89
imp 29823 29826
imp 29827 89
imp 29828 89
all 29829
imp 29830 89
spec 29810 5 6746
spec 29829 1 6746
imp 21572 15638
imp 29834 89
imp 29835 89
imp 15630 29836
imp 29837 89
imp 29838 89
all 29839
imp 29840 89
imp 29841 89
all 29842
imp 29843 89
imp 2801 29844
all 29845
imp 29846 89
imp 15623 29847
imp 29848 89
imp 29849 89
imp 15611 29850
imp 29851 89
imp 29852 89
all 29853
imp 29854 89
spec 29651 127 6746
imp 3856 15704
imp 29857 89
imp 29858 89
imp 15688 29859
imp 29860 89
imp 29861 89
all 29862
imp 29863 89
imp 29864 89
all 29865
imp 29866 89
imp 2641 29867
all 29868
imp 29869 89
imp 15068 29870
imp 29871 89
imp 29872 89
imp 15673 29873
imp 29874 89
spec 29853 17 6746
imp 21572 15757
imp 29877 89
imp 29878 89
imp 15741 29879
imp 29880 89
imp 29881 89
all 29882
imp 29883 89
imp 29884 89
all 29885
imp 29886 89
imp 9589 29887
spec 29888 1 6746
mp 11455 29889 15793
intro 29890
gen 29891
mp 29869 15726 29892
intro 29893
mp 29872 15725 29894
intro 29895
mp 29875 29876 29896
intro 29897
mp 29855 29856 29898
intro 29899
mp 29653 6746 29900
mp 29667 6746 6746
mp 15041 29902 15913
intro 29903
mp 29669 29901 29904
intro 29905
mp 29672 29833 29906
intro 29907
mp 29831 29832 29908
intro 29909
intro 29910
mp 29679 6746 15925
intro 29912
dne 29913
mp 15083 29911 29914
intro 29915
intro 29902
intro 29917
mp 29679 6746 29918
intro 29919
dne 29920
mp 29667 29916 29921
intro 29922
mp 29680 6746 6746
intro 29924
intro 29925
mp 29682 6746 29926
intro 29927
dne 29928
mp 29680 29923 29929
intro 29930
mp 29682 6746 15947
intro 29932
dne 29933
mp 15068 29931 29934
intro 29935
mp 29683 29936 6746
mp 29812 6746 29937
intro 29938
gen 29939
mp 29685 6746 29940
intro 29941
dne 29942
mp 29751 6746 29943
intro 29944
gen 29945
mp 29688 29690 29946
intro 29947
dne 29948
intro 29949
mp 3683 6746 6746
intro 29951
intro 29952
mp 3685 6746 29953
intro 29954
dne 29955
mp 3683 29950 29956
intro 29957
mp 3685 6746 15977
intro 29959
dne 29960
mp 1718 29958 29961
intro 29962
mp 3686 6746 6746
intro 29964
intro 29965
mp 3688 6746 29966
intro 29967
dne 29968
mp 3686 29963 29969
intro 29970
mp 3688 6746 13937
intro 29972
dne 29973
mp 266 29971 29974
intro 29975
mp 3689 29976 6746
mp 29678 6746 29977
intro 29978
gen 29979
mp 3691 6746 29980
intro 29981
dne 29982
mp 29617 6746 29983
intro 29984
gen 29985
mp 3694 6746 29986
intro 29987
dne 29988
intro 29989
gen 29990
gen 29991
gen 29992
gen 29993
mp 4095 29578 29994
intro 29995
imp 6095 89
all 29997
imp 29998 89
imp 3674 29999
all 30000
imp 6225 89
all 30002
imp 30003 89
ind 3674
spec 30002 0 6746
imp 498 6189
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
imp 30017 730
imp 30018 89
imp 30019 89
imp 287 30020
imp 30021 89
imp 30022 89
all 30023
imp 30024 89
imp 30025 89
all 30026
imp 30027 89
imp 270 30028
all 30029
imp 30030 89
imp 266 30031
imp 30032 89
imp 30033 89
imp 266 30034
imp 30035 89
imp 30036 89
all 30037
imp 30038 89
imp 30039 89
all 30040
imp 30041 89
spec 3557 5 6746
spec 30042 1 30043
mp 3556 30006 30044
intro 30045
mp 30004 30005 30046
imp 19186 3614
imp 30048 89
imp 30049 89
imp 266 30050
imp 30051 89
imp 30052 89
all 30053
imp 30054 89
imp 30055 89
all 30056
imp 30057 89
imp 30058 89
all 30059
imp 30060 89
imp 3611 89
all 30062
imp 2213 89
all 30064
= 364 17
imp 30066 89
all 30067
imp 30068 89
imp 30069 206
= 1440 432
imp 1865 2092
imp 30072 89
imp 30073 89
imp 30071 30074
imp 30075 89
imp 30076 89
all 30077
imp 30078 89
imp 30079 89
all 30080
imp 30081 89
imp 30082 89
all 30083
imp 30084 89
imp 30085 89
all 30086
imp 30087 89
imp 20323 30088
imp 30089 89
imp 30070 30090
imp 30091 89
imp 30092 89
all 30093
imp 30094 89
spec 2385 17 6746
spec 30095 5 30096
imp 6148 89
all 30098
imp 30099 89
imp 2693 4764
all 30101
all 30102
all 30103
all 30104
all 30105
imp 30106 4348
imp 30107 89
imp 30108 89
imp 266 30109
imp 30110 89
imp 30111 89
imp 513 30112
imp 30113 89
imp 30114 89
all 30115
imp 30116 89
imp 30117 89
all 30118
imp 30119 89
imp 30120 89
all 30121
imp 30122 89
imp 30123 89
all 30124
imp 30125 89
imp 30126 89
all 30127
imp 30128 89
imp 30129 89
all 30130
imp 2910 3253
all 30132
all 30133
all 30134
all 30135
all 30136
imp 30137 2978
imp 30138 89
imp 30139 89
imp 266 30140
imp 30141 89
imp 30142 89
imp 513 30143
imp 30144 89
imp 30145 89
all 30146
imp 30147 89
imp 30148 89
all 30149
imp 30150 89
imp 30151 89
all 30152
imp 30153 89
imp 30154 89
all 30155
imp 30156 89
imp 30157 89
all 30158
imp 30159 89
imp 30160 89
all 30161
imp 30162 89
= 246 441
imp 30164 89
all 30165
imp 30166 89
+ 593 2920
+ 30168 3726
= 30169 3993
imp 30170 89
all 30171
imp 30172 89
imp 30173 89
all 30174
imp 30175 89
+ 2933 612
+ 30177 3726
= 30178 4002
imp 30179 89
all 30180
imp 30181 89
imp 30182 89
all 30183
imp 30184 89
imp 30185 89
imp 30176 30186
imp 30187 89
imp 30188 89
imp 3990 30189
imp 30190 89
imp 579 30191
imp 564 30192
imp 548 30193
imp 532 30194
imp 2910 30195
all 30196
all 30197
all 30198
all 30199
all 30200
imp 30201 2978
imp 30202 89
imp 30203 89
imp 266 30204
imp 30205 89
imp 30206 89
imp 513 30207
imp 30208 89
imp 30209 89
all 30210
imp 30211 89
imp 30212 89
all 30213
imp 30214 89
imp 30215 89
all 30216
imp 30217 89
imp 30218 89
all 30219
imp 30220 89
imp 30221 89
all 30222
imp 30223 89
imp 30224 89
all 30225
imp 30226 89
all 30227
imp 30167 30228
= 246 804
imp 30230 89
all 30231
imp 30232 89
+ 2921 600
= 30234 603
imp 30235 89
all 30236
imp 30237 89
imp 30238 89
all 30239
imp 30240 89
+ 2935 600
= 30242 615
imp 30243 89
all 30244
imp 30245 89
imp 30246 89
all 30247
imp 30248 89
imp 30249 89
imp 30241 30250
imp 30251 89
imp 30252 89
imp 592 30253
imp 30254 89
imp 579 30255
imp 564 30256
imp 548 30257
imp 532 30258
imp 2910 30259
all 30260
all 30261
all 30262
all 30263
all 30264
imp 30265 2978
imp 30266 89
imp 30267 89
imp 266 30268
imp 30269 89
imp 30270 89
imp 513 30271
imp 30272 89
imp 30273 89
all 30274
imp 30275 89
imp 30276 89
all 30277
imp 30278 89
imp 30279 89
all 30280
imp 30281 89
imp 30282 89
all 30283
imp 30284 89
imp 30285 89
all 30286
imp 30287 89
imp 30288 89
all 30289
imp 30290 89
all 30291
imp 30233 30292
all 30293
spec 3008 402 6746
spec 30294 0 30295
spec 30229 51 30296
spec 250 142 6746
mp 12443 30297 30298
spec 30163 17 30299
imp 14807 89
all 30301
imp 30302 89
imp 15040 89
all 30304
imp 30305 89
= 19974 70
imp 30307 89
imp 14793 30308
imp 30309 89
imp 30310 89
imp 14745 30311
imp 30312 89
imp 30313 89
all 30314
imp 30315 89
imp 30316 89
all 30317
imp 30318 89
imp 30319 89
all 30320
imp 30321 89
spec 30304 70 6746
imp 3885 1508
imp 3951 1556
imp 30325 89
imp 30326 89
imp 3927 30327
imp 30328 89
imp 30329 89
imp 3893 30330
imp 30331 89
imp 30332 89
all 30333
imp 30334 89
imp 30335 89
all 30336
imp 30337 89
imp 30338 89
all 30339
imp 30340 89
imp 30341 89
all 30342
imp 30343 89
imp 3891 30344
imp 30345 89
imp 30324 30346
imp 30347 89
= 161 2522
imp 30349 89
imp 4063 30350
imp 30351 89
imp 30352 89
imp 30348 30353
imp 30354 89
imp 30355 89
all 30356
imp 30357 89
imp 30358 89
all 30359
imp 30360 89
spec 30320 17 6746
imp 1507 5390
imp 431 13602
imp 30364 89
imp 30365 89
imp 1550 30366
imp 30367 89
imp 30368 89
imp 1514 30369
imp 30370 89
imp 30371 89
all 30372
imp 30373 89
imp 30374 89
all 30375
imp 30376 89
imp 30377 89
all 30378
imp 30379 89
imp 30380 89
all 30381
imp 30382 89
imp 1513 30383
imp 30384 89
imp 30363 30385
imp 30386 89
= 1503 643
imp 30388 89
all 30389
imp 30390 89
+ 648 539
= 142 30392
imp 30393 89
all 30394
imp 30395 89
imp 30396 89
imp 30391 30397
imp 30398 89
imp 30399 672
imp 30400 89
imp 30401 89
imp 3259 30402
imp 30403 89
imp 30404 89
imp 266 30405
imp 30406 89
imp 30407 89
imp 513 30408
imp 30409 89
imp 30410 89
all 30411
imp 30412 89
imp 30413 89
all 30414
imp 30415 89
imp 30416 89
all 30417
imp 30418 89
imp 30419 89
all 30420
imp 30421 89
imp 27106 89
imp 30422 30423
imp 30424 89
imp 30425 89
imp 30387 30426
imp 30427 89
imp 30428 89
all 30429
imp 30430 89
spec 30359 5 6746
= 639 278
imp 30433 89
all 30434
imp 30435 89
imp 30436 296
= 5666 291
imp 30438 89
all 30439
imp 30440 89
= 5813 288
imp 13596 5876
imp 30443 89
imp 30444 89
imp 30442 30445
imp 30446 89
imp 30447 89
all 30448
imp 30449 89
imp 30450 89
all 30451
imp 30452 89
imp 30453 89
all 30454
imp 30455 89
imp 30456 89
all 30457
imp 30458 89
imp 30441 30459
imp 30460 89
imp 30437 30461
imp 30462 89
= 70 70
imp 30464 89
imp 30126 30465
imp 30466 89
imp 30467 89
imp 30463 30468
imp 30469 89
spec 30429 1 6746
mp 30463 6746 6746
mp 30126 6746 6746
mp 30464 30473 13769
intro 30474
mp 30467 30472 30475
intro 30476
mp 30470 30471 30477
intro 30478
mp 30431 30432 30479
intro 30480
mp 30361 30362 30481
intro 30482
mp 30322 30323 30483
intro 30484
mp 30306 6746 30485
intro 30486
gen 30487
mp 30128 6746 30488
intro 30489
dne 30490
mp 30303 6746 30491
intro 30492
gen 30493
mp 30131 30300 30494
intro 30495
dne 30496
mp 30100 6746 30497
intro 30498
gen 30499
mp 30065 30097 30500
intro 30501
dne 30502
= 440 11438
imp 30504 89
all 30505
imp 30506 89
+ 11443 127
= 17 30508
imp 30509 89
all 30510
imp 30511 89
imp 30512 89
imp 30507 30513
imp 30514 89
imp 11455 6120
all 30516
imp 30517 89
imp 30515 30518
imp 30519 89
imp 30520 89
imp 266 30521
imp 30522 89
imp 30523 89
all 30524
imp 30525 89
imp 30526 89
all 30527
imp 30528 89
imp 30529 89
all 30530
imp 30531 89
spec 30530 8 6746
imp 18468 6123
imp 30534 89
imp 30535 89
imp 266 30536
imp 30537 89
imp 30538 89
all 30539
imp 30540 89
imp 30541 89
all 30542
imp 30543 89
+ 18675 1
= 30545 11438
imp 30546 89
all 30547
imp 30548 89
+ 11443 1440
= 17 30550
imp 30551 89
all 30552
imp 30553 89
imp 30554 89
imp 30549 30555
imp 30556 89
imp 30557 30518
imp 30558 89
imp 30559 89
imp 266 30560
imp 30561 89
imp 30562 89
all 30563
imp 30564 89
imp 30565 89
all 30566
imp 30567 89
imp 6148 30568
imp 30544 30569
= 3295 4296
imp 30571 89
all 30572
imp 30573 89
+ 4301 760
= 17 30575
imp 30576 89
all 30577
imp 30578 89
imp 30579 89
imp 30574 30580
imp 30581 89
imp 9589 13122
all 30583
imp 30584 89
imp 30582 30585
imp 30586 89
imp 30587 89
imp 266 30588
imp 30589 89
imp 30590 89
all 30591
imp 30592 89
imp 30593 89
all 30594
imp 30595 89
imp 14807 30596
imp 14685 30597
all 30598
imp 3013 14904
all 30600
imp 30601 89
imp 1787 30602
imp 30603 89
imp 30604 89
imp 266 30605
imp 30606 89
imp 30607 89
all 30608
imp 30609 89
imp 30610 89
all 30611
imp 30612 89
imp 3314 14904
all 30614
imp 30615 89
imp 3310 30616
imp 30617 89
imp 30618 89
imp 266 30619
imp 30620 89
imp 30621 89
all 30622
imp 30623 89
imp 30624 89
all 30625
imp 30626 89
imp 6200 30627
imp 30613 30628
all 30629
all 30630
imp 3080 7011
imp 30632 89
imp 30633 89
all 30634
imp 30635 89
imp 30636 89
all 30637
imp 30638 89
imp 30639 89
all 30640
imp 30641 89
imp 30642 730
imp 30643 89
imp 30644 89
imp 287 30645
imp 30646 89
imp 30647 89
all 30648
imp 30649 89
imp 30650 89
all 30651
imp 30652 89
imp 3013 30653
all 30654
imp 30655 89
imp 1787 30656
imp 30657 89
imp 30658 89
imp 266 30659
imp 30660 89
imp 30661 89
all 30662
imp 30663 89
imp 30664 89
all 30665
imp 30666 89
imp 3212 3635
imp 30668 89
imp 30669 89
all 30670
imp 30671 89
imp 30672 89
all 30673
imp 30674 89
imp 30675 89
all 30676
imp 30677 89
imp 3314 30653
all 30679
imp 30680 89
imp 3310 30681
imp 30682 89
imp 30683 89
imp 266 30684
imp 30685 89
imp 30686 89
all 30687
imp 30688 89
imp 30689 89
all 30690
imp 30691 89
imp 30678 30692
imp 30667 30693
all 30694
all 30695
all 30696
spec 3631 142 6746
spec 30697 127 30698
spec 30631 17 30699
spec 30599 5 30700
spec 30570 1 30701
mp 3597 30702 6746
mp 3611 30703 6746
mp 3625 30533 30704
intro 30705
mp 30532 6746 30706
intro 30707
gen 30708
mp 30063 30503 30709
intro 30710
dne 30711
mp 30061 6746 30712
intro 30713
gen 30714
mp 3673 6746 30715
intro 30716
dne 30717
intro 30718
gen 30719
mp 30001 30047 30720
gen 30721
gen 30722
mp 3677 29996 30723
intro 30724
s 2043
+ 30726 1
= 30727 11438
imp 30728 89
all 30729
imp 30730 89
+ 11443 2043
= 17 30732
imp 30733 89
all 30734
imp 30735 89
imp 30736 89
imp 30731 30737
imp 30738 89
imp 30739 30518
imp 30740 89
imp 30741 89
imp 266 30742
imp 30743 89
imp 30744 89
all 30745
imp 30746 89
imp 30747 89
all 30748
imp 30749 89
s 17626
+ 30751 1
= 30752 4296
imp 30753 89
all 30754
imp 30755 89
+ 4301 17626
= 17 30757
imp 30758 89
all 30759
imp 30760 89
imp 30761 89
imp 30756 30762
imp 30763 89
imp 30764 30585
imp 30765 89
imp 30766 89
imp 266 30767
imp 30768 89
imp 30769 89
all 30770
imp 30771 89
imp 30772 89
all 30773
imp 30774 89
= 184 289
imp 30776 89
all 30777
imp 30778 89
imp 27283 339
imp 30779 30780
all 30781
all 30782
imp 30783 89
imp 30764 30784
imp 30785 89
imp 30786 89
all 30787
imp 30788 89
imp 30789 89
all 30790
= 440 4888
imp 30792 89
all 30793
imp 30794 89
+ 4893 127
= 17 30796
imp 30797 89
all 30798
imp 30799 89
imp 30800 89
imp 30795 30801
imp 30802 89
= 184 641
imp 30804 89
all 30805
imp 30806 89
imp 1156 339
imp 30807 30808
all 30809
all 30810
imp 30811 89
imp 30803 30812
imp 30813 89
imp 30814 89
all 30815
imp 30816 89
imp 30817 89
all 30818
imp 30819 89
= 288 1315
imp 30821 89
all 30822
imp 30823 89
imp 30824 89
imp 1313 30825
imp 30826 89
imp 30827 339
imp 1307 30828
all 30829
all 30830
imp 30831 89
imp 1303 30832
imp 30833 89
imp 30834 89
all 30835
imp 30836 89
imp 30837 89
all 30838
imp 30839 89
all 30840
all 30841
spec 1338 5 6746
spec 30842 1 30843
spec 1336 402 30844
spec 30820 4492 30845
s 17696
+ 30847 1
= 30848 4888
imp 30849 89
all 30850
imp 30851 89
+ 4893 17696
= 17 30853
imp 30854 89
all 30855
imp 30856 89
imp 30857 89
imp 30852 30858
imp 30859 89
= 7 289
imp 30861 89
all 30862
imp 30863 89
imp 30864 14904
all 30865
imp 30866 89
imp 30860 30867
imp 30868 89
imp 30869 89
imp 266 30870
imp 30871 89
imp 30872 89
all 30873
imp 30874 89
imp 30875 89
all 30876
imp 30877 89
s 17786
+ 30879 1
= 30880 2267
imp 30881 89
all 30882
imp 30883 89
+ 2272 17786
= 17 30885
imp 30886 89
all 30887
imp 30888 89
imp 30889 89
imp 30884 30890
imp 30891 89
imp 10521 15192
all 30893
imp 30894 89
imp 30892 30895
imp 30896 89
imp 30897 89
imp 266 30898
imp 30899 89
imp 30900 89
all 30901
imp 30902 89
imp 30903 89
all 30904
imp 30905 89
= 127 259
imp 30907 89
all 30908
imp 30909 89
imp 30910 89
imp 257 30911
imp 30912 89
= 127 30853
imp 30914 89
all 30915
imp 30916 89
imp 30917 89
imp 30852 30918
imp 30919 89
= 291 722
imp 30921 89
all 30922
imp 30923 89
imp 30924 89
imp 720 30925
imp 30926 89
imp 30927 89
imp 14893 30928
imp 30929 89
imp 30930 89
imp 13890 30931
imp 30932 89
imp 30933 89
all 30934
imp 30935 89
imp 30936 89
all 30937
imp 30938 89
imp 30864 30939
all 30940
imp 30941 89
imp 30920 30942
imp 30943 89
imp 30944 89
imp 30913 30945
imp 30946 89
imp 30947 89
all 30948
imp 30949 89
spec 30904 5 6746
spec 30948 1 6746
= 246 769
imp 30953 89
all 30954
imp 30955 89
imp 28772 13854
imp 30956 30957
spec 30782 0 6746
spec 30958 0 30959
spec 250 291 6746
mp 30233 30960 30961
mp 15673 30962 6746
mp 266 6746 30963
mp 30764 6746 6746
imp 17007 89
imp 13111 15704
imp 30967 89
imp 30968 89
imp 15688 30969
imp 30970 89
imp 30971 89
all 30972
imp 30973 89
imp 30974 89
all 30975
imp 14893 15757
imp 30977 89
imp 30978 89
imp 15741 30979
imp 30980 89
imp 30981 89
all 30982
imp 30983 89
imp 30984 89
all 30985
imp 30986 89
imp 4549 30987
spec 30988 1 6746
mp 2801 30989 6746
* 402 278
s 30991
= 184 30992
imp 30993 89
all 30994
imp 30995 89
* 1 30992
+ 30997 17
= 291 30998
imp 30999 89
all 31000
imp 31001 89
imp 31002 89
imp 30996 31003
imp 31004 89
= 10215 539
imp 31006 89
all 31007
imp 31008 89
imp 31009 296
= 3887 365
imp 31011 89
all 31012
imp 31013 89
= 3892 2706
imp 14861 3954
imp 31016 89
imp 31017 89
imp 31015 31018
imp 31019 89
imp 31020 89
all 31021
imp 31022 89
imp 31023 89
all 31024
imp 31025 89
imp 31026 89
all 31027
imp 31028 89
imp 31029 89
all 31030
imp 31031 89
imp 31014 31032
imp 31033 89
imp 31010 31034
imp 31035 89
imp 3979 6676
all 31037
all 31038
all 31039
all 31040
all 31041
imp 31042 4043
imp 31043 89
imp 31044 89
imp 266 31045
imp 31046 89
imp 31047 89
imp 513 31048
imp 31049 89
imp 31050 89
all 31051
imp 31052 89
imp 31053 89
all 31054
imp 31055 89
imp 31056 89
all 31057
imp 31058 89
imp 31059 89
all 31060
imp 31061 89
imp 31062 3517
imp 31063 89
imp 31064 89
imp 31036 31065
imp 31066 89
imp 31067 89
all 31068
imp 31069 89
imp 31070 89
all 31071
imp 31072 89
imp 31073 89
all 31074
imp 31075 89
* 1405 278
s 31077
= 713 31078
imp 31079 89
all 31080
imp 31081 89
* 1 31078
+ 31083 18
= 291 31084
imp 31085 89
all 31086
imp 31087 89
imp 31088 89
imp 31082 31089
imp 31090 89
imp 31091 89
imp 31076 31092
imp 31093 89
imp 31094 89
imp 31005 31095
imp 31096 89
imp 31097 89
all 31098
imp 31099 89
imp 31100 89
all 31101
imp 31102 89
= 184 534
imp 31104 89
all 31105
imp 31106 89
+ 540 17
= 539 31108
imp 31109 89
all 31110
imp 31111 89
imp 31112 89
imp 31107 31113
imp 31114 89
= 15106 432
imp 31116 89
all 31117
imp 31118 89
imp 31119 296
= 14691 2702
imp 31121 89
all 31122
imp 31123 89
= 14696 580
imp 15149 14724
imp 31126 89
imp 31127 89
imp 31125 31128
imp 31129 89
imp 31130 89
all 31131
imp 31132 89
imp 31133 89
all 31134
imp 31135 89
imp 31136 89
all 31137
imp 31138 89
imp 31139 89
all 31140
imp 31141 89
imp 31124 31142
imp 31143 89
imp 31120 31144
imp 31145 89
imp 14749 6982
all 31147
all 31148
all 31149
all 31150
all 31151
imp 31152 14773
imp 31153 89
imp 31154 89
imp 266 31155
imp 31156 89
imp 31157 89
imp 513 31158
imp 31159 89
imp 31160 89
all 31161
imp 31162 89
imp 31163 89
all 31164
imp 31165 89
imp 31166 89
all 31167
imp 31168 89
imp 31169 89
all 31170
imp 31171 89
imp 31172 3517
imp 31173 89
imp 31174 89
imp 31146 31175
imp 31176 89
imp 31177 89
all 31178
imp 31179 89
imp 31180 89
all 31181
imp 31182 89
imp 31183 89
all 31184
imp 31185 89
= 713 566
imp 31187 89
all 31188
imp 31189 89
+ 571 18
= 539 31191
imp 31192 89
all 31193
imp 31194 89
imp 31195 89
imp 31190 31196
imp 31197 89
imp 31198 89
imp 31186 31199
imp 31200 89
imp 31201 89
imp 31115 31202
imp 31203 89
imp 31204 89
all 31205
imp 31206 89
imp 31207 89
all 31208
imp 31209 89
= 440 30992
imp 31211 89
all 31212
imp 31213 89
+ 30997 127
= 291 31215
imp 31216 89
all 31217
imp 31218 89
imp 31219 89
imp 31214 31220
imp 31221 89
+ 18688 1
= 31223 31078
imp 31224 89
all 31225
imp 31226 89
+ 31083 150
= 291 31228
imp 31229 89
all 31230
imp 31231 89
imp 31232 89
imp 31227 31233
imp 31234 89
imp 31235 89
imp 31076 31236
imp 31237 89
imp 31238 89
imp 31222 31239
imp 31240 89
imp 31241 89
all 31242
imp 31243 89
spec 31208 5 6746
spec 31242 1 6746
= 440 641
imp 31247 89
all 31248
imp 31249 89
= 403 1838
imp 31251 89
all 31252
imp 31253 89
* 402 539
s 31255
= 7 31256
imp 31257 89
all 31258
imp 31259 89
* 1 31256
+ 31261 5
= 432 31262
imp 31263 89
all 31264
imp 31265 89
imp 31266 89
imp 31260 31267
imp 31268 89
= 7 30992
imp 31270 89
all 31271
imp 31272 89
+ 30997 5
= 291 31274
imp 31275 89
all 31276
imp 31277 89
imp 31278 89
imp 31273 31279
imp 31280 89
imp 31269 31281
imp 31254 31282
imp 1941 1355
all 31284
spec 31285 17 6746
spec 31283 5 31286
mp 31250 31287 6746
mp 15688 31288 6746
mp 287 6746 31289
mp 13111 6746 6746
+ 714 1
= 31292 641
imp 31293 89
all 31294
imp 31295 89
= 2317 1838
imp 31297 89
all 31298
imp 31299 89
* 1405 539
s 31301
= 7 31302
imp 31303 89
all 31304
imp 31305 89
* 1 31302
+ 31307 5
= 432 31308
imp 31309 89
all 31310
imp 31311 89
imp 31312 89
imp 31306 31313
imp 31314 89
= 7 31078
imp 31316 89
all 31317
imp 31318 89
+ 31083 5
= 291 31320
imp 31321 89
all 31322
imp 31323 89
imp 31324 89
imp 31319 31325
imp 31326 89
imp 31315 31327
imp 31300 31328
spec 31285 183 6746
spec 31329 8 31330
= 440 640
imp 31332 89
all 31333
imp 31334 89
= 2317 6
imp 31336 89
all 31337
imp 31338 89
imp 25999 31339
spec 190 183 6746
spec 31340 288 31341
mp 31335 31342 6746
mp 31296 31331 31343
mp 15703 31344 6746
mp 729 31291 31345
intro 31346
mp 13113 31290 31347
intro 31348
mp 13116 31246 31349
intro 31350
mp 31244 31245 31351
intro 31352
intro 31353
mp 15703 6746 6746
intro 31355
intro 31356
mp 30967 6746 31357
intro 31358
dne 31359
mp 15703 31354 31360
intro 31361
intro 31291
intro 31363
mp 30967 6746 31364
intro 31365
dne 31366
mp 13111 31362 31367
intro 31368
mp 30968 6746 6746
intro 31370
intro 31371
mp 30970 6746 31372
intro 31373
dne 31374
mp 30968 31369 31375
intro 31376
mp 15688 6746 6746
intro 31378
intro 31379
mp 30970 6746 31380
intro 31381
dne 31382
mp 15688 31377 31383
intro 31384
mp 30971 31385 6746
mp 31210 6746 31386
intro 31387
gen 31388
mp 30973 6746 31389
intro 31390
dne 31391
mp 31103 6746 31392
intro 31393
gen 31394
mp 30976 30990 31395
intro 31396
dne 31397
intro 31398
= 8 432
imp 31400 89
all 31401
imp 31402 89
spec 225 1 6746
spec 224 539 31404
spec 913 539 20337
mp 9589 31406 6746
mp 31403 31405 31407
mp 30966 31408 6746
mp 2801 31399 31409
mp 13122 6746 31410
intro 31411
= 184 1029
imp 31413 89
all 31414
imp 31415 89
* 1 1029
+ 31417 17
= 291 31418
imp 31419 89
all 31420
imp 31421 89
imp 31422 89
imp 31416 31423
imp 31424 89
* 714 278
s 31426
= 713 31427
imp 31428 89
all 31429
imp 31430 89
* 1 31427
+ 31432 18
= 291 31433
imp 31434 89
all 31435
imp 31436 89
imp 31437 89
imp 31431 31438
imp 31439 89
imp 31440 89
imp 14893 31441
imp 31442 89
imp 31443 89
imp 31425 31444
imp 31445 89
imp 31446 89
all 31447
imp 31448 89
imp 31449 89
all 31450
imp 31451 89
subst 5555 1 539 6746 11420
= 3708 304
imp 31454 89
all 31455
imp 31456 89
imp 31457 296
= 17902 1522
imp 31459 89
all 31460
imp 31461 89
= 17907 2702
imp 17932 474
imp 31464 89
imp 31465 89
imp 3752 31466
imp 31467 89
imp 31468 89
imp 31463 31469
imp 31470 89
imp 31471 89
all 31472
imp 31473 89
imp 31474 89
all 31475
imp 31476 89
imp 31477 89
all 31478
imp 31479 89
imp 31480 89
all 31481
imp 31482 89
imp 31462 31483
imp 31484 89
imp 31458 31485
imp 31486 89
imp 25285 3816
all 31488
all 31489
all 31490
all 31491
all 31492
imp 31493 25357
imp 31494 89
imp 31495 89
imp 266 31496
imp 31497 89
imp 31498 89
imp 513 31499
imp 31500 89
imp 31501 89
all 31502
imp 31503 89
imp 31504 89
all 31505
imp 31506 89
imp 31507 89
all 31508
imp 31509 89
imp 31510 89
all 31511
imp 31512 89
imp 31513 3517
imp 31514 89
imp 31515 89
imp 31487 31516
imp 31517 89
imp 31518 89
all 31519
imp 31520 89
imp 31521 89
all 31522
imp 31523 89
imp 31524 89
all 31525
imp 31526 89
+ 432 5
s 31528
+ 31529 1
= 31530 2846
imp 31531 89
all 31532
imp 31533 89
+ 2851 31528
= 142 31535
imp 31536 89
all 31537
imp 31538 89
imp 31539 89
imp 31534 31540
imp 31541 89
imp 31542 89
imp 31527 31543
imp 31544 89
imp 31545 89
imp 2761 31546
imp 31547 89
imp 31548 89
all 31549
imp 31550 89
= 10064 1522
imp 31552 89
all 31553
imp 31554 89
imp 31555 296
+ 1522 1
= 31557 394
imp 31558 89
all 31559
imp 31560 89
+ 2702 127
= 31562 320
= 403 3727
imp 31564 89
all 31565
imp 31566 89
+ 3732 142
= 17 31568
imp 31569 89
all 31570
imp 31571 89
imp 31572 89
imp 31567 31573
imp 31574 89
imp 31575 89
imp 3725 31576
imp 31577 89
imp 31578 89
imp 319 31579
imp 31580 89
imp 31581 89
all 31582
imp 31583 89
imp 31584 89
all 31585
imp 31586 89
imp 31587 474
imp 31588 89
imp 31589 89
imp 13079 31590
imp 31591 89
imp 31592 89
imp 31563 31593
imp 31594 89
imp 31595 89
all 31596
imp 31597 89
imp 31598 89
all 31599
imp 31600 89
imp 31601 89
all 31602
imp 31603 89
imp 31604 89
all 31605
imp 31606 89
imp 31561 31607
imp 31608 89
imp 31556 31609
imp 31610 89
imp 25388 6565
all 31612
all 31613
all 31614
all 31615
all 31616
imp 31617 25490
imp 31618 89
imp 31619 89
imp 266 31620
imp 31621 89
imp 31622 89
imp 513 31623
imp 31624 89
imp 31625 89
all 31626
imp 31627 89
imp 31628 89
all 31629
imp 31630 89
imp 31631 89
all 31632
imp 31633 89
imp 31634 89
all 31635
imp 31636 89
imp 31637 3517
imp 31638 89
imp 31639 89
imp 31611 31640
imp 31641 89
imp 31642 89
all 31643
imp 31644 89
imp 31645 89
all 31646
imp 31647 89
imp 31648 89
all 31649
imp 31650 89
= 713 28349
imp 31652 89
all 31653
imp 31654 89
+ 28354 18
= 278 31656
imp 31657 89
all 31658
imp 31659 89
imp 31660 89
imp 31655 31661
imp 31662 89
imp 31663 89
imp 31651 31664
imp 31665 89
imp 31666 89
imp 28332 31667
imp 31668 89
imp 31669 89
all 31670
imp 31671 89
imp 31672 89
spec 31673 291 6746
* 769 17
s 31675
= 1503 31676
imp 31677 89
all 31678
imp 31679 89
* 1 31676
+ 31681 539
= 127 31682
imp 31683 89
all 31684
imp 31685 89
imp 31686 89
imp 31680 31687
imp 31688 89
= 432 70
imp 31690 89
imp 15554 31691
imp 31692 89
imp 31693 89
imp 15506 31694
imp 31695 89
imp 31696 89
all 31697
imp 31698 89
imp 31699 89
all 31700
imp 31701 89
imp 31702 89
all 31703
imp 31704 89
* 4871 17
s 31706
= 30848 31707
imp 31708 89
all 31709
imp 31710 89
* 1 31707
+ 31712 17696
= 127 31713
imp 31714 89
all 31715
imp 31716 89
imp 31717 89
imp 31711 31718
imp 31719 89
imp 31720 89
imp 31705 31721
imp 31722 89
imp 31723 89
imp 31689 31724
imp 31725 89
spec 31549 278 6746
= 1503 27255
imp 31728 89
all 31729
imp 31730 89
+ 27260 539
= 278 31732
imp 31733 89
all 31734
imp 31735 89
imp 31736 89
imp 31731 31737
imp 31738 89
= 7 27759
imp 31740 89
all 31741
imp 31742 89
+ 27764 5
= 291 31744
imp 31745 89
all 31746
imp 31747 89
imp 31748 89
imp 31743 31749
imp 31750 89
imp 31751 27341
imp 10517 31752
imp 1156 1369
imp 30807 31754
all 31755
spec 31756 539 6746
spec 31753 291 31757
spec 107 804 6746
mp 14579 31758 31759
mp 31739 31760 6746
mp 31689 6746 31761
mp 31705 6746 6746
mp 31720 31763 6746
intro 31764
mp 31723 31762 31765
intro 31766
mp 31726 31727 31767
intro 31768
mp 31551 31674 31769
intro 31770
subst 31452 539 1 31453 31771
mp 13122 6746 31772
intro 31773
mp 30966 31412 31774
intro 31775
dne 31776
intro 31777
gen 31778
mp 30584 30965 31779
intro 31780
mp 30766 30964 31781
intro 31782
mp 30769 30952 31783
intro 31784
mp 30950 30951 31785
intro 31786
intro 31787
mp 30783 6746 6746
intro 31789
intro 31790
mp 30785 6746 31791
intro 31792
dne 31793
mp 30783 31788 31794
intro 31795
intro 30965
intro 31797
mp 30785 6746 31798
intro 31799
dne 31800
mp 30764 31796 31801
intro 31802
mp 30786 31803 6746
mp 30906 6746 31804
intro 31805
gen 31806
mp 30788 6746 31807
intro 31808
dne 31809
mp 30878 6746 31810
intro 31811
gen 31812
mp 30791 30846 31813
intro 31814
dne 31815
intro 31816
mp 3585 6746 6746
intro 31818
intro 31819
mp 3587 6746 31820
intro 31821
dne 31822
mp 3585 31817 31823
intro 31824
mp 1787 6746 6746
intro 31826
intro 31827
mp 3587 6746 31828
intro 31829
dne 31830
mp 1787 31825 31831
intro 31832
mp 3588 6746 6746
intro 31834
intro 31835
mp 3590 6746 31836
intro 31837
dne 31838
mp 3588 31833 31839
intro 31840
mp 3590 6746 13937
intro 31842
dne 31843
mp 266 31841 31844
intro 31845
mp 3591 31846 6746
mp 30775 6746 31847
intro 31848
gen 31849
mp 3593 6746 31850
intro 31851
dne 31852
mp 30750 6746 31853
intro 31854
gen 31855
mp 3596 6746 31856
intro 31857
dne 31858
intro 31859
intro 31860
gen 31861
gen 31862
gen 31863
gen 31864
gen 31865
mp 3632 30725 31866
intro 31867
= 0 259
imp 31869 89
all 31870
imp 31871 89
imp 31872 89
imp 257 31873
imp 31874 89
= 0 280
imp 31876 89
all 31877
imp 31878 89
imp 31879 89
imp 277 31880
imp 31881 89
= 2746 291
imp 31883 89
all 31884
imp 31885 89
imp 31886 296
= 298 432
imp 31888 89
all 31889
imp 31890 89
= 303 1442
imp 3927 477
imp 31893 89
imp 31894 89
imp 31892 31895
imp 31896 89
imp 31897 89
all 31898
imp 31899 89
imp 31900 89
all 31901
imp 31902 89
imp 31903 89
all 31904
imp 31905 89
imp 31906 89
all 31907
imp 31908 89
imp 31891 31909
imp 31910 89
imp 31887 31911
imp 31912 89
imp 517 4019
all 31914
all 31915
all 31916
all 31917
all 31918
imp 31919 675
imp 31920 89
imp 31921 89
imp 266 31922
imp 31923 89
imp 31924 89
imp 513 31925
imp 31926 89
imp 31927 89
all 31928
imp 31929 89
imp 31930 89
all 31931
imp 31932 89
imp 31933 89
all 31934
imp 31935 89
imp 31936 89
all 31937
imp 31938 89
imp 31939 3517
imp 31940 89
imp 31941 89
imp 31913 31942
imp 31943 89
imp 31944 89
all 31945
imp 31946 89
imp 31947 89
all 31948
imp 31949 89
imp 31950 89
all 31951
imp 31952 89
= 0 722
imp 31954 89
all 31955
imp 31956 89
imp 31957 89
imp 720 31958
imp 31959 89
imp 31960 89
imp 31953 31961
imp 31962 89
imp 31963 89
imp 31882 31964
imp 31965 89
imp 31966 89
all 31967
imp 31968 89
imp 31969 89
all 31970
imp 31971 89
imp 270 31972
all 31973
imp 31974 89
imp 31875 31975
imp 31976 89
imp 31977 89
imp 31875 31978
imp 31979 89
imp 31980 89
all 31981
imp 31982 89
spec 3554 0 6746
s 13360
= 246 31985
imp 31986 89
all 31987
imp 31988 89
* 1 31985
+ 31990 0
= 0 31991
imp 31992 89
all 31993
imp 31994 89
imp 31995 89
imp 31989 31996
imp 31997 89
* 271 0
s 31999
= 184 32000
imp 32001 89
all 32002
imp 32003 89
* 1 32000
+ 32005 17
= 0 32006
imp 32007 89
all 32008
imp 32009 89
imp 32010 89
imp 32004 32011
imp 32012 89
* 714 0
s 32014
= 713 32015
imp 32016 89
all 32017
imp 32018 89
* 1 32015
+ 32020 18
= 0 32021
imp 32022 89
all 32023
imp 32024 89
imp 32025 89
imp 32019 32026
imp 32027 89
imp 32028 89
imp 3611 32029
imp 32030 89
imp 32031 89
imp 32013 32032
imp 32033 89
imp 32034 89
all 32035
imp 32036 89
imp 32037 89
all 32038
imp 32039 89
imp 270 32040
all 32041
imp 32042 89
imp 31998 32043
imp 32044 89
imp 32045 89
imp 31998 32046
imp 32047 89
spec 31981 0 6746
spec 250 13360 6746
mp 31989 6746 32050
* 0 31985
+ 32052 0
= 0 32053
spec 31993 0 6746
= 1 32053
= 32053 1
= 32053 16744
= 32052 1
* 0 51
spec 49 51 6746
= 32052 48
= 31985 208
refl 31985
law 32064
subst 32063 13360 0 13362 32065
refl 32052
law 32067
subst 32062 31985 51 32066 32068
subst 32059 32060 0 32061 32069
refl 32053
law 32071
subst 32058 32052 0 32070 32072
subst 32057 12172 0 12174 32073
subst 32056 32053 0 32074 32072
mp 32054 32055 32075
intro 32076
mp 31995 32051 32077
intro 32078
mp 31998 6746 32079
spec 196 1 6746
imp 112 201
imp 868 32082
spec 15787 0 15788
spec 32083 1 32084
mp 270 32085 6746
mp 112 32086 27054
mp 195 32081 32087
intro 32088
dne 32089
intro 32090
gen 32091
mp 32042 32080 32092
intro 32093
mp 32045 32080 32094
intro 32095
mp 32048 32049 32096
intro 32097
mp 31983 31984 32098
intro 32099
gen 32100
gen 32101
mp 3558 31868 32102
intro 32103
imp 3695 89
all 32105
imp 32106 89
imp 3512 32107
all 32108
imp 5153 89
all 32110
imp 32111 89
ind 3512
spec 32110 0 6746
imp 498 5117
imp 32115 89
imp 32116 89
all 32117
imp 32118 89
imp 32119 89
all 32120
imp 32121 89
imp 32122 89
all 32123
imp 32124 89
imp 32125 730
imp 32126 89
imp 32127 89
imp 287 32128
imp 32129 89
imp 32130 89
all 32131
imp 32132 89
imp 32133 89
all 32134
imp 32135 89
imp 270 32136
all 32137
imp 32138 89
imp 266 32139
imp 32140 89
imp 32141 89
imp 266 32142
imp 32143 89
imp 32144 89
all 32145
imp 32146 89
imp 32147 89
all 32148
imp 32149 89
spec 756 5 6746
spec 32150 1 32151
mp 755 32114 32152
intro 32153
mp 32112 32113 32154
imp 19186 3317
imp 32156 89
imp 32157 89
imp 266 32158
imp 32159 89
imp 32160 89
all 32161
imp 32162 89
imp 32163 89
all 32164
imp 32165 89
imp 32166 89
all 32167
imp 32168 89
imp 3293 89
all 32170
imp 4077 89
all 32172
imp 32173 89
imp 29606 89
all 32175
imp 32176 89
imp 29667 89
all 32178
imp 32179 89
= 19988 69
imp 32181 89
imp 14793 32182
imp 32183 89
imp 32184 89
imp 14745 32185
imp 32186 89
imp 32187 89
all 32188
imp 32189 89
imp 32190 89
all 32191
imp 32192 89
imp 32193 89
all 32194
imp 32195 89
spec 32178 69 6746
= 2580 2520
imp 32198 89
imp 4063 32199
imp 32200 89
imp 32201 89
imp 30348 32202
imp 32203 89
imp 32204 89
all 32205
imp 32206 89
imp 32207 89
all 32208
imp 32209 89
spec 32194 17 6746
= 994 994
imp 32212 89
imp 30422 32213
imp 32214 89
imp 32215 89
imp 30387 32216
imp 32217 89
imp 32218 89
all 32219
imp 32220 89
spec 32208 5 6746
= 69 69
imp 32223 89
imp 30126 32224
imp 32225 89
imp 32226 89
imp 30463 32227
imp 32228 89
spec 32219 1 6746
mp 32223 30473 19404
intro 32231
mp 32226 30472 32232
intro 32233
mp 32229 32230 32234
intro 32235
mp 32221 32222 32236
intro 32237
mp 32210 32211 32238
intro 32239
mp 32196 32197 32240
intro 32241
mp 32180 6746 32242
intro 32243
gen 32244
mp 30128 6746 32245
intro 32246
dne 32247
mp 32177 6746 32248
intro 32249
gen 32250
mp 30131 30300 32251
intro 32252
dne 32253
mp 32174 6746 32254
intro 32255
gen 32256
mp 30065 30097 32257
intro 32258
dne 32259
imp 11455 3867
all 32261
imp 32262 89
imp 30515 32263
imp 32264 89
imp 32265 89
imp 266 32266
imp 32267 89
imp 32268 89
all 32269
imp 32270 89
imp 32271 89
all 32272
imp 32273 89
imp 32274 89
all 32275
imp 32276 89
spec 32275 8 6746
imp 18468 3870
imp 32279 89
imp 32280 89
imp 266 32281
imp 32282 89
imp 32283 89
all 32284
imp 32285 89
imp 32286 89
all 32287
imp 32288 89
imp 30557 32263
imp 32290 89
imp 32291 89
imp 266 32292
imp 32293 89
imp 32294 89
all 32295
imp 32296 89
imp 32297 89
all 32298
imp 32299 89
imp 4077 32300
imp 32289 32301
imp 9589 21583
all 32303
imp 32304 89
imp 30582 32305
imp 32306 89
imp 32307 89
imp 266 32308
imp 32309 89
imp 32310 89
all 32311
imp 32312 89
imp 32313 89
all 32314
imp 32315 89
imp 29606 32316
imp 29592 32317
all 32318
imp 3013 29639
all 32320
imp 32321 89
imp 1787 32322
imp 32323 89
imp 32324 89
imp 266 32325
imp 32326 89
imp 32327 89
all 32328
imp 32329 89
imp 32330 89
all 32331
imp 32332 89
imp 3314 29639
all 32334
imp 32335 89
imp 3310 32336
imp 32337 89
imp 32338 89
imp 266 32339
imp 32340 89
imp 32341 89
all 32342
imp 32343 89
imp 32344 89
all 32345
imp 32346 89
imp 5128 32347
imp 32333 32348
all 32349
all 32350
imp 3080 7160
imp 32352 89
imp 32353 89
all 32354
imp 32355 89
imp 32356 89
all 32357
imp 32358 89
imp 32359 89
all 32360
imp 32361 89
imp 32362 730
imp 32363 89
imp 32364 89
imp 287 32365
imp 32366 89
imp 32367 89
all 32368
imp 32369 89
imp 32370 89
all 32371
imp 32372 89
imp 3013 32373
all 32374
imp 32375 89
imp 1787 32376
imp 32377 89
imp 32378 89
imp 266 32379
imp 32380 89
imp 32381 89
all 32382
imp 32383 89
imp 32384 89
all 32385
imp 32386 89
imp 3212 3473
imp 32388 89
imp 32389 89
all 32390
imp 32391 89
imp 32392 89
all 32393
imp 32394 89
imp 32395 89
all 32396
imp 32397 89
imp 3314 32373
all 32399
imp 32400 89
imp 3310 32401
imp 32402 89
imp 32403 89
imp 266 32404
imp 32405 89
imp 32406 89
all 32407
imp 32408 89
imp 32409 89
all 32410
imp 32411 89
imp 32398 32412
imp 32387 32413
all 32414
all 32415
all 32416
spec 3334 142 6746
spec 32417 127 32418
spec 32351 17 32419
spec 32319 5 32420
spec 32302 1 32421
mp 3190 32422 6746
mp 3293 32423 6746
mp 3328 32278 32424
intro 32425
mp 32277 6746 32426
intro 32427
gen 32428
mp 32171 32260 32429
intro 32430
dne 32431
mp 32169 6746 32432
intro 32433
gen 32434
mp 3511 6746 32435
intro 32436
dne 32437
intro 32438
gen 32439
mp 32109 32155 32440
gen 32441
gen 32442
mp 3515 32104 32443
intro 32444
imp 30739 32263
imp 32446 89
imp 32447 89
imp 266 32448
imp 32449 89
imp 32450 89
all 32451
imp 32452 89
imp 32453 89
all 32454
imp 32455 89
imp 30764 32305
imp 32457 89
imp 32458 89
imp 266 32459
imp 32460 89
imp 32461 89
all 32462
imp 32463 89
imp 32464 89
all 32465
imp 32466 89
imp 30864 29639
all 32468
imp 32469 89
imp 30860 32470
imp 32471 89
imp 32472 89
imp 266 32473
imp 32474 89
imp 32475 89
all 32476
imp 32477 89
imp 32478 89
all 32479
imp 32480 89
imp 10521 29712
all 32482
imp 32483 89
imp 30892 32484
imp 32485 89
imp 32486 89
imp 266 32487
imp 32488 89
imp 32489 89
all 32490
imp 32491 89
imp 32492 89
all 32493
imp 32494 89
imp 29628 30928
imp 32496 89
imp 32497 89
imp 13890 32498
imp 32499 89
imp 32500 89
all 32501
imp 32502 89
imp 32503 89
all 32504
imp 32505 89
imp 30864 32506
all 32507
imp 32508 89
imp 30920 32509
imp 32510 89
imp 32511 89
imp 30913 32512
imp 32513 89
imp 32514 89
all 32515
imp 32516 89
spec 32493 5 6746
spec 32515 1 6746
imp 21572 15704
imp 32520 89
imp 32521 89
imp 15688 32522
imp 32523 89
imp 32524 89
all 32525
imp 32526 89
imp 32527 89
all 32528
imp 29628 15757
imp 32530 89
imp 32531 89
imp 15741 32532
imp 32533 89
imp 32534 89
all 32535
imp 32536 89
imp 32537 89
all 32538
imp 32539 89
imp 4549 32540
spec 32541 1 6746
mp 2801 32542 6746
imp 31062 697
imp 32544 89
imp 32545 89
imp 31036 32546
imp 32547 89
imp 32548 89
all 32549
imp 32550 89
imp 32551 89
all 32552
imp 32553 89
imp 32554 89
all 32555
imp 32556 89
imp 32557 31092
imp 32558 89
imp 32559 89
imp 31005 32560
imp 32561 89
imp 32562 89
all 32563
imp 32564 89
imp 32565 89
all 32566
imp 32567 89
imp 31172 697
imp 32569 89
imp 32570 89
imp 31146 32571
imp 32572 89
imp 32573 89
all 32574
imp 32575 89
imp 32576 89
all 32577
imp 32578 89
imp 32579 89
all 32580
imp 32581 89
imp 32582 31199
imp 32583 89
imp 32584 89
imp 31115 32585
imp 32586 89
imp 32587 89
all 32588
imp 32589 89
imp 32590 89
all 32591
imp 32592 89
imp 32557 31236
imp 32594 89
imp 32595 89
imp 31222 32596
imp 32597 89
imp 32598 89
all 32599
imp 32600 89
spec 32591 5 6746
spec 32599 1 6746
mp 21572 6746 6746
mp 729 32604 31345
intro 32605
mp 21574 31290 32606
intro 32607
mp 21577 32603 32608
intro 32609
mp 32601 32602 32610
intro 32611
intro 32612
mp 32520 6746 31357
intro 32614
dne 32615
mp 15703 32613 32616
intro 32617
intro 32604
intro 32619
mp 32520 6746 32620
intro 32621
dne 32622
mp 21572 32618 32623
intro 32624
mp 32521 6746 6746
intro 32626
intro 32627
mp 32523 6746 32628
intro 32629
dne 32630
mp 32521 32625 32631
intro 32632
mp 32523 6746 31380
intro 32634
dne 32635
mp 15688 32633 32636
intro 32637
mp 32524 32638 6746
mp 32593 6746 32639
intro 32640
gen 32641
mp 32526 6746 32642
intro 32643
dne 32644
mp 32568 6746 32645
intro 32646
gen 32647
mp 32529 32543 32648
intro 32649
dne 32650
intro 32651
mp 2801 32652 31409
mp 21583 6746 32653
intro 32654
imp 29628 31441
imp 32656 89
imp 32657 89
imp 31425 32658
imp 32659 89
imp 32660 89
all 32661
imp 32662 89
imp 32663 89
all 32664
imp 32665 89
imp 31513 697
imp 32667 89
imp 32668 89
imp 31487 32669
imp 32670 89
imp 32671 89
all 32672
imp 32673 89
imp 32674 89
all 32675
imp 32676 89
imp 32677 89
all 32678
imp 32679 89
imp 32680 31543
imp 32681 89
imp 32682 89
imp 2761 32683
imp 32684 89
imp 32685 89
all 32686
imp 32687 89
imp 31637 697
imp 32689 89
imp 32690 89
imp 31611 32691
imp 32692 89
imp 32693 89
all 32694
imp 32695 89
imp 32696 89
all 32697
imp 32698 89
imp 32699 89
all 32700
imp 32701 89
imp 32702 31664
imp 32703 89
imp 32704 89
imp 28332 32705
imp 32706 89
imp 32707 89
all 32708
imp 32709 89
imp 32710 89
spec 32711 291 6746
= 432 69
imp 32713 89
imp 15554 32714
imp 32715 89
imp 32716 89
imp 15506 32717
imp 32718 89
imp 32719 89
all 32720
imp 32721 89
imp 32722 89
all 32723
imp 32724 89
imp 32725 89
all 32726
imp 32727 89
imp 32728 31721
imp 32729 89
imp 32730 89
imp 31689 32731
imp 32732 89
spec 32686 278 6746
mp 32728 6746 6746
mp 31720 32735 6746
intro 32736
mp 32730 31762 32737
intro 32738
mp 32733 32734 32739
intro 32740
mp 32688 32712 32741
intro 32742
subst 32666 539 1 31453 32743
mp 21583 6746 32744
intro 32745
mp 30966 32655 32746
intro 32747
dne 32748
intro 32749
gen 32750
mp 32304 30965 32751
intro 32752
mp 32458 30964 32753
intro 32754
mp 32461 32519 32755
intro 32756
mp 32517 32518 32757
intro 32758
intro 32759
mp 30783 32760 31794
intro 32761
mp 30764 32762 31801
intro 32763
mp 30786 32764 6746
mp 32495 6746 32765
intro 32766
gen 32767
mp 30788 6746 32768
intro 32769
dne 32770
mp 32481 6746 32771
intro 32772
gen 32773
mp 30791 30846 32774
intro 32775
dne 32776
intro 32777
mp 3178 6746 6746
intro 32779
intro 32780
mp 3180 6746 32781
intro 32782
dne 32783
mp 3178 32778 32784
intro 32785
mp 3180 6746 31828
intro 32787
dne 32788
mp 1787 32786 32789
intro 32790
mp 3181 6746 6746
intro 32792
intro 32793
mp 3183 6746 32794
intro 32795
dne 32796
mp 3181 32791 32797
intro 32798
mp 3183 6746 13937
intro 32800
dne 32801
mp 266 32799 32802
intro 32803
mp 3184 32804 6746
mp 32467 6746 32805
intro 32806
gen 32807
mp 3186 6746 32808
intro 32809
dne 32810
mp 32456 6746 32811
intro 32812
gen 32813
mp 3189 6746 32814
intro 32815
dne 32816
intro 32817
intro 32818
gen 32819
gen 32820
gen 32821
gen 32822
gen 32823
mp 3335 32445 32824
intro 32825
imp 4333 89
all 32827
imp 32828 89
imp 32829 89
all 32830
imp 32831 89
imp 3004 32832
all 32833
imp 4259 89
all 32835
imp 32836 89
imp 32837 89
all 32838
imp 32839 89
ind 3004
imp 1834 24592
imp 32842 89
* 23359 142
+ 4184 32844
+ 32845 23362
+ 127 23364
= 32846 32847
imp 32848 89
all 32849
imp 32850 89
imp 32851 89
all 32852
imp 32853 89
+ 2398 25529
+ 32855 23362
= 32856 24628
imp 32857 89
all 32858
imp 32859 89
imp 32860 89
all 32861
imp 32862 89
imp 32863 89
imp 32854 32864
imp 32865 89
imp 32866 89
imp 32843 32867
imp 32868 89
imp 579 32869
imp 564 32870
imp 548 32871
imp 532 32872
imp 2390 32873
all 32874
all 32875
all 32876
all 32877
all 32878
imp 513 4236
imp 32880 89
imp 32881 89
imp 32879 32882
imp 32883 89
imp 32884 89
imp 266 32885
imp 32886 89
imp 32887 89
imp 513 32888
imp 32889 89
imp 32890 89
all 32891
imp 32892 89
imp 32893 89
all 32894
imp 32895 89
imp 32896 89
all 32897
imp 32898 89
imp 32899 89
all 32900
imp 32901 89
imp 32902 89
all 32903
imp 32904 89
spec 32838 51 6746
spec 32903 0 6746
+ 4184 2400
+ 32908 23362
= 32909 32847
imp 32910 89
all 32911
imp 32912 89
imp 32913 89
all 32914
imp 32915 89
+ 2413 25529
+ 32917 23362
= 32918 24628
imp 32919 89
all 32920
imp 32921 89
imp 32922 89
all 32923
imp 32924 89
imp 32925 89
imp 32916 32926
imp 32927 89
imp 32928 89
imp 32843 32929
imp 32930 89
imp 579 32931
imp 564 32932
imp 548 32933
imp 532 32934
imp 2390 32935
all 32936
all 32937
all 32938
all 32939
all 32940
imp 32941 2444
imp 32942 89
imp 32943 89
imp 266 32944
imp 32945 89
imp 32946 89
imp 513 32947
imp 32948 89
imp 32949 89
all 32950
imp 32951 89
imp 32952 89
all 32953
imp 32954 89
imp 32955 89
all 32956
imp 32957 89
imp 32958 89
all 32959
imp 32960 89
+ 2401 4173
= 32962 4176
imp 32963 89
all 32964
imp 32965 89
imp 32966 89
all 32967
imp 32968 89
+ 2415 4173
= 32970 4188
imp 32971 89
all 32972
imp 32973 89
imp 32974 89
all 32975
imp 32976 89
imp 32977 89
imp 32969 32978
imp 32979 89
imp 32980 89
imp 4169 32981
imp 32982 89
imp 579 32983
imp 564 32984
imp 548 32985
imp 532 32986
imp 2390 32987
all 32988
all 32989
all 32990
all 32991
all 32992
imp 32993 2444
imp 32994 89
imp 32995 89
imp 266 32996
imp 32997 89
imp 32998 89
imp 513 32999
imp 33000 89
imp 33001 89
all 33002
imp 33003 89
imp 33004 89
all 33005
imp 33006 89
imp 33007 89
all 33008
imp 33009 89
imp 33010 89
all 33011
imp 33012 89
all 33013
spec 2466 17 6746
spec 33014 5 33015
spec 32961 1 33016
mp 2464 32907 33017
intro 33018
mp 32905 32906 33019
intro 33020
mp 32840 32841 33021
imp 4828 22442
all 33023
all 33024
all 33025
all 33026
all 33027
imp 33028 4905
imp 33029 89
imp 33030 89
imp 266 33031
imp 33032 89
imp 33033 89
imp 513 33034
imp 33035 89
imp 33036 89
all 33037
imp 33038 89
imp 33039 89
all 33040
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
imp 2895 89
all 33055
imp 33056 89
imp 33057 89
all 33058
imp 33059 89
imp 2833 89
imp 2804 33061
imp 33062 89
imp 33063 89
all 33064
imp 33065 89
imp 33066 89
all 33067
* 4554 142
+ 4569 33069
+ 33070 4557
= 33071 4583
imp 33072 89
all 33073
imp 33074 89
imp 33075 89
all 33076
imp 33077 89
* 432 291
* 288 142
+ 33079 33080
+ 33081 4557
= 33082 4591
imp 33083 89
all 33084
imp 33085 89
imp 33086 89
all 33087
imp 33088 89
imp 33089 89
imp 33078 33090
imp 33091 89
imp 33092 89
imp 4552 33093
imp 33094 89
imp 33095 89
all 33096
imp 33097 89
imp 33098 89
all 33099
imp 33100 89
imp 20455 33101
imp 15105 89
imp 765 33103
imp 33104 89
* 640 278
* 22908 142
+ 33106 33107
+ 33108 22911
+ 127 17396
= 33109 33110
imp 33111 89
all 33112
imp 33113 89
imp 33114 89
all 33115
imp 33116 89
* 288 278
* 640 142
+ 33118 33119
+ 33120 22911
= 33121 25676
imp 33122 89
all 33123
imp 33124 89
imp 33125 89
all 33126
imp 33127 89
imp 33128 89
imp 33117 33129
imp 33130 89
imp 33131 89
imp 33105 33132
imp 33133 89
imp 33134 89
all 33135
imp 33136 89
imp 33137 89
all 33138
imp 33139 89
imp 18017 33140
all 33141
imp 15345 89
imp 1446 33143
imp 33144 89
+ 2413 2647
+ 33146 23068
= 33147 25733
imp 33148 89
all 33149
imp 33150 89
imp 33151 89
all 33152
imp 33153 89
* 1442 142
+ 2660 33155
+ 33156 23068
= 33157 25688
imp 33158 89
all 33159
imp 33160 89
imp 33161 89
all 33162
imp 33163 89
imp 33164 89
imp 33154 33165
imp 33166 89
imp 33167 89
imp 33145 33168
imp 33169 89
imp 33170 89
all 33171
imp 33172 89
imp 33173 89
all 33174
imp 33175 89
imp 18021 33176
all 33177
all 33178
= 246 640
imp 33180 89
all 33181
imp 33182 89
+ 2648 2402
= 33184 2405
imp 33185 89
all 33186
imp 33187 89
imp 33188 89
all 33189
imp 33190 89
+ 2662 2402
= 33192 2417
imp 33193 89
all 33194
imp 33195 89
imp 33196 89
all 33197
imp 33198 89
imp 33199 89
imp 33191 33200
imp 33201 89
imp 33202 89
imp 2397 33203
imp 33204 89
imp 33205 89
all 33206
imp 33207 89
imp 33208 89
all 33209
imp 33210 89
imp 33183 33211
all 33212
all 33213
all 33214
spec 2688 278 6746
spec 33215 142 33216
spec 33179 127 33217
spec 33142 5 33218
spec 33102 1 33219
mp 20418 33220 6746
= 639 22958
imp 33222 89
all 33223
imp 33224 89
+ 22963 291
= 142 33226
imp 33227 89
all 33228
imp 33229 89
imp 33230 89
imp 33225 33231
imp 33232 89
imp 33233 2340
imp 33234 89
imp 33235 89
imp 22956 33236
imp 33237 89
imp 33238 89
imp 266 33239
imp 33240 89
imp 33241 89
imp 513 33242
imp 33243 89
imp 33244 89
all 33245
imp 33246 89
imp 33247 89
all 33248
imp 33249 89
imp 33250 89
all 33251
imp 33252 89
imp 33253 89
all 33254
imp 33255 89
imp 33256 89
all 33257
imp 33258 89
imp 33259 89
all 33260
imp 33261 89
imp 23131 89
all 33263
imp 33264 89
imp 33265 89
all 33266
imp 33267 89
= 1503 22958
imp 33269 89
all 33270
imp 33271 89
+ 22963 539
= 142 33273
imp 33274 89
all 33275
imp 33276 89
imp 33277 89
imp 33272 33278
imp 33279 89
imp 33280 2340
imp 33281 89
imp 33282 89
imp 22956 33283
imp 33284 89
imp 33285 89
imp 266 33286
imp 33287 89
imp 33288 89
imp 513 33289
imp 33290 89
imp 33291 89
all 33292
imp 33293 89
imp 33294 89
all 33295
imp 33296 89
imp 33297 89
all 33298
imp 33299 89
imp 33300 89
all 33301
imp 33302 89
imp 33303 89
all 33304
imp 33305 89
spec 33266 5 6746
spec 33304 1 6746
= 290 643
imp 33309 89
all 33310
imp 33311 89
+ 648 288
= 142 33313
imp 33314 89
all 33315
imp 33316 89
imp 33317 89
imp 33312 33318
imp 33319 89
= 2746 658
imp 33321 89
all 33322
imp 33323 89
+ 663 432
= 17 33325
imp 33326 89
all 33327
imp 33328 89
imp 33329 89
imp 33324 33330
imp 33331 89
imp 33332 89
imp 33320 33333
imp 33334 89
imp 33335 89
imp 27130 33336
imp 33337 89
imp 33338 89
imp 266 33339
imp 33340 89
imp 33341 89
imp 513 33342
imp 33343 89
imp 33344 89
all 33345
imp 33346 89
imp 33347 89
all 33348
imp 33349 89
imp 33350 89
all 33351
imp 33352 89
imp 33353 89
all 33354
imp 33355 89
imp 4542 4550
imp 33357 89
* 4554 278
+ 4569 33359
+ 33360 4557
= 33361 4572
imp 33362 89
all 33363
imp 33364 89
imp 33365 89
all 33366
imp 33367 89
+ 33079 33118
+ 33369 4557
= 33370 4591
imp 33371 89
all 33372
imp 33373 89
imp 33374 89
all 33375
imp 33376 89
imp 33377 89
imp 33368 33378
imp 33379 89
imp 33380 33303
imp 33358 33381
imp 33356 33382
= 4982 4027
imp 33384 89
all 33385
imp 33386 89
+ 4032 640
= 142 33388
imp 33389 89
all 33390
imp 33391 89
imp 33392 89
imp 33387 33393
imp 33394 89
= 290 1840
imp 33396 89
all 33397
imp 33398 89
+ 1845 288
= 17 33400
imp 33401 89
all 33402
imp 33403 89
imp 33404 89
imp 33399 33405
imp 33406 89
imp 33407 89
imp 33395 33408
imp 33409 89
imp 33410 89
imp 22875 33411
imp 33412 89
imp 33413 89
imp 266 33414
imp 33415 89
imp 33416 89
imp 513 33417
imp 33418 89
imp 33419 89
all 33420
imp 33421 89
imp 33422 89
all 33423
imp 33424 89
imp 33425 89
all 33426
imp 33427 89
imp 33428 89
all 33429
imp 33430 89
* 22908 291
+ 25869 33432
+ 33433 22911
= 33434 33110
imp 33435 89
all 33436
imp 33437 89
imp 33438 89
all 33439
imp 33440 89
* 640 291
+ 4553 33442
+ 33443 22911
= 33444 25676
imp 33445 89
all 33446
imp 33447 89
imp 33448 89
all 33449
imp 33450 89
imp 33451 89
imp 33441 33452
imp 33453 89
imp 33454 23131
imp 33105 33455
imp 33431 33456
all 33457
= 3336 14757
imp 33459 89
all 33460
imp 33461 89
+ 14762 1442
= 142 33463
imp 33464 89
all 33465
imp 33466 89
imp 33467 89
imp 33462 33468
imp 33469 89
= 1503 406
imp 33471 89
all 33472
imp 33473 89
+ 411 539
= 17 33475
imp 33476 89
all 33477
imp 33478 89
imp 33479 89
imp 33474 33480
imp 33481 89
imp 33482 89
imp 33470 33483
imp 33484 89
imp 33485 89
imp 23032 33486
imp 33487 89
imp 33488 89
imp 266 33489
imp 33490 89
imp 33491 89
imp 513 33492
imp 33493 89
imp 33494 89
all 33495
imp 33496 89
imp 33497 89
all 33498
imp 33499 89
imp 33500 89
all 33501
imp 33502 89
imp 33503 89
all 33504
imp 33505 89
* 1442 432
* 23065 142
+ 33507 33508
+ 33509 23068
= 33510 25733
imp 33511 89
all 33512
imp 33513 89
imp 33514 89
all 33515
imp 33516 89
+ 25711 33155
+ 33518 23068
= 33519 25688
imp 33520 89
all 33521
imp 33522 89
imp 33523 89
all 33524
imp 33525 89
imp 33526 89
imp 33517 33527
imp 33528 89
imp 23842 11855
imp 33530 89
imp 33531 89
imp 266 33532
imp 33533 89
imp 33534 89
imp 513 33535
imp 33536 89
imp 33537 89
all 33538
imp 33539 89
imp 33540 89
all 33541
imp 33542 89
imp 33543 89
all 33544
imp 33545 89
imp 33546 89
all 33547
imp 33548 89
imp 33529 33549
imp 33145 33550
imp 33506 33551
all 33552
all 33553
imp 2427 23958
imp 2397 33555
imp 25138 33556
all 33557
all 33558
all 33559
imp 23326 2777
imp 33561 89
imp 33562 89
imp 266 33563
imp 33564 89
imp 33565 89
imp 513 33566
imp 33567 89
imp 33568 89
all 33569
imp 33570 89
imp 33571 89
all 33572
imp 33573 89
imp 33574 89
all 33575
imp 33576 89
imp 33577 89
all 33578
imp 33579 89
imp 2838 23320
all 33581
all 33582
all 33583
all 33584
all 33585
imp 33586 2875
imp 33587 89
imp 33588 89
imp 266 33589
imp 33590 89
imp 33591 89
imp 513 33592
imp 33593 89
imp 33594 89
all 33595
imp 33596 89
imp 33597 89
all 33598
imp 33599 89
imp 33600 89
all 33601
imp 33602 89
imp 33603 89
all 33604
imp 33605 89
imp 32866 33606
imp 32843 33607
imp 33580 33608
all 33609
all 33610
all 33611
all 33612
imp 23502 2777
imp 33614 89
imp 33615 89
imp 266 33616
imp 33617 89
imp 33618 89
imp 513 33619
imp 33620 89
imp 33621 89
all 33622
imp 33623 89
imp 33624 89
all 33625
imp 33626 89
imp 33627 89
all 33628
imp 33629 89
imp 33630 89
all 33631
imp 33632 89
+ 2933 2807
+ 33634 4173
= 33635 4176
imp 33636 89
all 33637
imp 33638 89
imp 33639 89
all 33640
imp 33641 89
+ 2645 4185
+ 33643 4173
= 33644 4188
imp 33645 89
all 33646
imp 33647 89
imp 33648 89
all 33649
imp 33650 89
imp 33651 89
imp 33642 33652
imp 33653 89
imp 2838 23496
all 33655
all 33656
all 33657
all 33658
all 33659
imp 33660 2875
imp 33661 89
imp 33662 89
imp 266 33663
imp 33664 89
imp 33665 89
imp 513 33666
imp 33667 89
imp 33668 89
all 33669
imp 33670 89
imp 33671 89
all 33672
imp 33673 89
imp 33674 89
all 33675
imp 33676 89
imp 33677 89
all 33678
imp 33679 89
imp 33654 33680
imp 4169 33681
imp 33633 33682
all 33683
all 33684
all 33685
all 33686
all 33687
imp 23669 2777
imp 33689 89
imp 33690 89
imp 266 33691
imp 33692 89
imp 33693 89
imp 513 33694
imp 33695 89
imp 33696 89
all 33697
imp 33698 89
imp 33699 89
all 33700
imp 33701 89
imp 33702 89
all 33703
imp 33704 89
imp 33705 89
all 33706
imp 33707 89
+ 2808 2922
= 33709 2925
imp 33710 89
all 33711
imp 33712 89
imp 33713 89
all 33714
imp 33715 89
+ 2821 2922
= 33717 2937
imp 33718 89
all 33719
imp 33720 89
imp 33721 89
all 33722
imp 33723 89
imp 33724 89
imp 33716 33725
imp 33726 89
imp 2838 23663
all 33728
all 33729
all 33730
all 33731
all 33732
imp 33733 2875
imp 33734 89
imp 33735 89
imp 266 33736
imp 33737 89
imp 33738 89
imp 513 33739
imp 33740 89
imp 33741 89
all 33742
imp 33743 89
imp 33744 89
all 33745
imp 33746 89
imp 33747 89
all 33748
imp 33749 89
imp 33750 89
all 33751
imp 33752 89
imp 33727 33753
imp 2917 33754
imp 33708 33755
all 33756
all 33757
all 33758
all 33759
all 33760
all 33761
spec 2905 539 6746
spec 33762 291 33763
spec 33688 278 33764
spec 33613 142 33765
spec 33560 127 33766
spec 33554 17 33767
spec 33458 5 33768
spec 33383 1 33769
mp 2797 33770 6746
mp 2804 33771 6746
mp 2833 33772 6746
mp 2895 33308 33773
intro 33774
mp 33306 33307 33775
intro 33776
intro 33777
mp 2833 6746 6746
intro 33779
intro 33780
mp 33062 6746 33781
intro 33782
dne 33783
mp 2833 33778 33784
intro 33785
mp 2804 6746 6746
intro 33787
intro 33788
mp 33062 6746 33789
intro 33790
dne 33791
mp 2804 33786 33792
intro 33793
mp 33063 33794 6746
mp 33268 6746 33795
intro 33796
gen 33797
mp 33065 6746 33798
intro 33799
dne 33800
mp 33262 6746 33801
intro 33802
gen 33803
mp 33068 33221 33804
intro 33805
dne 33806
mp 33060 6746 33807
intro 33808
gen 33809
mp 3000 6746 33810
intro 33811
dne 33812
mp 33054 6746 33813
intro 33814
gen 33815
mp 3003 6746 33816
intro 33817
dne 33818
intro 33819
gen 33820
mp 32834 33022 33821
intro 33822
gen 33823
gen 33824
gen 33825
mp 3009 32826 33826
intro 33827
= 639 1947
imp 33829 89
all 33830
imp 33831 89
+ 1952 291
= 17 33833
imp 33834 89
all 33835
imp 33836 89
imp 33837 89
imp 33832 33838
imp 33839 89
imp 33840 89
imp 33280 33841
imp 33842 89
imp 33843 89
imp 22956 33844
imp 33845 89
imp 33846 89
imp 266 33847
imp 33848 89
imp 33849 89
imp 513 33850
imp 33851 89
imp 33852 89
all 33853
imp 33854 89
imp 33855 89
all 33856
imp 33857 89
imp 33858 89
all 33859
imp 33860 89
imp 33861 89
all 33862
imp 33863 89
= 2746 5824
imp 33865 89
all 33866
imp 33867 89
+ 5829 432
= 17 33869
imp 33870 89
all 33871
imp 33872 89
imp 33873 89
imp 33868 33874
imp 33875 89
imp 33876 89
imp 23854 33877
imp 33878 89
imp 33879 89
imp 23842 33880
imp 33881 89
imp 33882 89
imp 266 33883
imp 33884 89
imp 33885 89
imp 513 33886
imp 33887 89
imp 33888 89
all 33889
imp 33890 89
imp 33891 89
all 33892
imp 33893 89
imp 33894 89
all 33895
imp 33896 89
imp 33897 89
all 33898
imp 33899 89
imp 23938 9978
imp 33901 89
imp 33902 89
imp 266 33903
imp 33904 89
imp 33905 89
imp 513 33906
imp 33907 89
imp 33908 89
all 33909
imp 33910 89
imp 33911 89
all 33912
imp 33913 89
imp 33914 89
all 33915
imp 33916 89
imp 33917 89
all 33918
imp 33919 89
imp 2011 1323
all 33921
all 33922
imp 33923 89
imp 13992 33924
imp 33925 89
imp 33926 89
all 33927
imp 33928 89
imp 33929 89
all 33930
imp 1354 339
imp 5818 33932
all 33933
all 33934
imp 33935 89
imp 10494 33936
imp 33937 89
imp 33938 89
all 33939
imp 33940 89
imp 33941 89
all 33942
imp 33943 89
* 183 288
s 33945
= 7 33946
imp 33947 89
all 33948
imp 33949 89
* 1 33946
+ 33951 5
= 640 33952
imp 33953 89
all 33954
imp 33955 89
imp 33956 89
imp 33950 33957
imp 33958 89
imp 33959 339
imp 1307 33960
all 33961
all 33962
imp 33963 89
imp 1303 33964
imp 33965 89
imp 33966 89
all 33967
imp 33968 89
imp 33969 89
all 33970
imp 33971 89
all 33972
= 1442 1315
imp 33974 89
all 33975
imp 33976 89
imp 33977 89
imp 1313 33978
imp 33979 89
imp 33980 339
imp 1307 33981
all 33982
all 33983
imp 33984 89
imp 1303 33985
imp 33986 89
imp 33987 89
all 33988
imp 33989 89
imp 33990 89
all 33991
imp 33992 89
all 33993
all 33994
spec 1338 127 6746
spec 33995 17 33996
spec 33973 769 33997
spec 33944 278 33998
imp 8710 23320
all 34000
all 34001
all 34002
all 34003
all 34004
= 4982 8759
imp 34006 89
all 34007
imp 34008 89
+ 8764 640
= 17 34010
imp 34011 89
all 34012
imp 34013 89
imp 34014 89
imp 34009 34015
imp 34016 89
imp 34017 89
imp 10032 34018
imp 34019 89
imp 34020 89
imp 34005 34021
imp 34022 89
imp 34023 89
imp 266 34024
imp 34025 89
imp 34026 89
imp 513 34027
imp 34028 89
imp 34029 89
all 34030
imp 34031 89
imp 34032 89
all 34033
imp 34034 89
imp 34035 89
all 34036
imp 34037 89
imp 34038 89
all 34039
imp 34040 89
imp 8907 23988
all 34042
all 34043
all 34044
all 34045
all 34046
= 3014 8941
imp 34048 89
all 34049
imp 34050 89
+ 8946 304
= 142 34052
imp 34053 89
all 34054
imp 34055 89
imp 34056 89
imp 34051 34057
imp 34058 89
= 3336 8956
imp 34060 89
all 34061
imp 34062 89
+ 8961 1442
= 17 34064
imp 34065 89
all 34066
imp 34067 89
imp 34068 89
imp 34063 34069
imp 34070 89
imp 34071 89
imp 34059 34072
imp 34073 89
imp 34074 89
imp 34047 34075
imp 34076 89
imp 34077 89
imp 266 34078
imp 34079 89
imp 34080 89
imp 513 34081
imp 34082 89
imp 34083 89
all 34084
imp 34085 89
imp 34086 89
all 34087
imp 34088 89
imp 34089 89
all 34090
imp 34091 89
imp 34092 89
all 34093
imp 34094 89
imp 4640 1323
all 34096
all 34097
imp 34098 89
imp 9974 34099
imp 34100 89
imp 34101 89
all 34102
imp 34103 89
imp 34104 89
all 34105
= 440 8759
imp 34107 89
all 34108
imp 34109 89
+ 8764 127
= 17 34111
imp 34112 89
all 34113
imp 34114 89
imp 34115 89
imp 34110 34116
imp 34117 89
imp 4728 33932
all 34119
all 34120
imp 34121 89
imp 34118 34122
imp 34123 89
imp 34124 89
all 34125
imp 34126 89
imp 34127 89
all 34128
imp 34129 89
spec 33973 641 33997
spec 34130 291 34131
imp 7291 24108
all 34133
all 34134
all 34135
all 34136
all 34137
= 3708 7299
imp 34139 89
all 34140
imp 34141 89
+ 7304 1522
= 142 34143
imp 34144 89
all 34145
imp 34146 89
imp 34147 89
imp 34142 34148
imp 34149 89
= 3014 7314
imp 34151 89
all 34152
imp 34153 89
+ 7319 304
= 17 34155
imp 34156 89
all 34157
imp 34158 89
imp 34159 89
imp 34154 34160
imp 34161 89
imp 34162 89
imp 34150 34163
imp 34164 89
imp 34165 89
imp 34138 34166
imp 34167 89
imp 34168 89
imp 266 34169
imp 34170 89
imp 34171 89
imp 513 34172
imp 34173 89
imp 34174 89
all 34175
imp 34176 89
imp 34177 89
all 34178
imp 34179 89
imp 34180 89
all 34181
imp 34182 89
imp 34183 89
all 34184
imp 34185 89
imp 7737 25418
all 34187
all 34188
all 34189
all 34190
all 34191
= 10064 7745
imp 34193 89
all 34194
imp 34195 89
+ 7750 394
= 142 34197
imp 34198 89
all 34199
imp 34200 89
imp 34201 89
imp 34196 34202
imp 34203 89
= 3708 5984
imp 34205 89
all 34206
imp 34207 89
+ 5989 1522
= 17 34209
imp 34210 89
all 34211
imp 34212 89
imp 34213 89
imp 34208 34214
imp 34215 89
imp 34216 89
imp 34204 34217
imp 34218 89
imp 34219 89
imp 34192 34220
imp 34221 89
imp 34222 89
imp 266 34223
imp 34224 89
imp 34225 89
imp 513 34226
imp 34227 89
imp 34228 89
all 34229
imp 34230 89
imp 34231 89
all 34232
imp 34233 89
imp 34234 89
all 34235
imp 34236 89
imp 34237 89
all 34238
imp 34239 89
= 539 506
imp 34241 89
all 34242
imp 34243 89
imp 34244 89
imp 504 34245
imp 34246 89
= 304 525
imp 34248 89
all 34249
imp 34250 89
imp 34251 89
imp 523 34252
imp 34253 89
= 304 557
imp 34255 89
all 34256
imp 34257 89
imp 34258 89
imp 555 34259
imp 34260 89
imp 34261 24105
imp 548 34262
imp 34254 34263
imp 7291 34264
all 34265
all 34266
all 34267
all 34268
all 34269
= 539 34143
imp 34271 89
all 34272
imp 34273 89
imp 34274 89
imp 34142 34275
imp 34276 89
imp 34277 34163
imp 34278 89
imp 34279 89
imp 34270 34280
imp 34281 89
imp 34282 89
imp 266 34283
imp 34284 89
imp 34285 89
imp 34247 34286
imp 34287 89
imp 34288 89
all 34289
imp 34290 89
imp 34291 89
all 34292
imp 34293 89
imp 34294 89
all 34295
imp 34296 89
spec 34238 127 6746
imp 27735 23985
imp 548 34299
imp 27708 34300
imp 8907 34301
all 34302
all 34303
all 34304
all 34305
all 34306
* 6459 278
s 34308
= 3014 34309
imp 34310 89
all 34311
imp 34312 89
* 1 34309
+ 34314 304
= 291 34315
imp 34316 89
all 34317
imp 34318 89
imp 34319 89
imp 34313 34320
imp 34321 89
imp 34322 34072
imp 34323 89
imp 34324 89
imp 34307 34325
imp 34326 89
imp 34327 89
imp 266 34328
imp 34329 89
imp 34330 89
imp 27693 34331
imp 34332 89
imp 34333 89
all 34334
imp 34335 89
imp 34336 89
all 34337
imp 34338 89
spec 34295 17 6746
= 307 28747
imp 34341 89
all 34342
imp 34343 89
+ 28752 51
= 278 34345
imp 34346 89
all 34347
imp 34348 89
imp 34349 89
imp 34344 34350
imp 34351 89
* 363 288
s 34353
= 403 34354
imp 34355 89
all 34356
imp 34357 89
* 1 34354
+ 34359 142
= 640 34360
imp 34361 89
all 34362
imp 34363 89
imp 34364 89
imp 34358 34365
imp 34366 89
= 432 541
imp 34368 89
all 34369
imp 34370 89
imp 34371 89
imp 538 34372
imp 34373 89
* 549 288
s 34375
= 184 34376
imp 34377 89
all 34378
imp 34379 89
* 1 34376
+ 34381 17
= 640 34382
imp 34383 89
all 34384
imp 34385 89
imp 34386 89
imp 34380 34387
imp 34388 89
= 432 572
imp 34390 89
all 34391
imp 34392 89
imp 34393 89
imp 570 34394
imp 34395 89
imp 34396 23316
imp 34389 34397
imp 34374 34398
imp 34367 34399
imp 8710 34400
all 34401
all 34402
all 34403
all 34404
all 34405
* 6357 142
s 34407
= 3336 34408
imp 34409 89
all 34410
imp 34411 89
* 1 34408
+ 34413 1442
= 278 34414
imp 34415 89
all 34416
imp 34417 89
imp 34418 89
imp 34412 34419
imp 34420 89
= 127 34010
imp 34422 89
all 34423
imp 34424 89
imp 34425 89
imp 34009 34426
imp 34427 89
imp 34428 89
imp 34421 34429
imp 34430 89
imp 34431 89
imp 34406 34432
imp 34433 89
imp 34434 89
imp 30913 34435
imp 34436 89
imp 34437 89
imp 34352 34438
imp 34439 89
imp 34440 89
all 34441
imp 34442 89
spec 34337 5 6746
spec 34441 1 6746
= 246 1523
imp 34446 89
all 34447
imp 34448 89
= 246 2834
imp 34450 89
all 34451
imp 34452 89
* 51 432
s 34454
= 7 34455
imp 34456 89
all 34457
imp 34458 89
* 1 34455
+ 34460 5
= 288 34461
imp 34462 89
all 34463
imp 34464 89
imp 34465 89
imp 34459 34466
imp 34467 89
imp 34468 28772
imp 34453 34469
imp 33959 27283
imp 4640 34471
all 34472
spec 34473 0 6746
spec 34470 51 34474
spec 250 304 6746
mp 34449 34475 34476
mp 27495 34477 6746
mp 513 6746 34478
= 246 27680
imp 34480 89
all 34481
imp 34482 89
+ 27685 0
= 291 34484
imp 34485 89
all 34486
imp 34487 89
imp 34488 89
imp 34483 34489
imp 34490 89
= 7 27569
imp 34492 89
all 34493
imp 34494 89
+ 27574 5
= 539 34496
imp 34497 89
all 34498
imp 34499 89
imp 34500 89
imp 34495 34501
imp 34502 89
imp 34503 13854
imp 34453 34504
spec 34097 0 6746
spec 34505 0 34506
mp 34449 34507 34476
mp 34491 34508 6746
mp 266 6746 34509
= 142 320
imp 34511 89
= 7 27722
imp 34513 89
all 34514
imp 34515 89
+ 27727 5
= 1442 34517
imp 34518 89
all 34519
imp 34520 89
imp 34521 89
imp 34516 34522
imp 34523 89
= 440 27695
imp 34525 89
all 34526
imp 34527 89
+ 27700 127
= 1442 34529
imp 34530 89
all 34531
imp 34532 89
imp 34533 89
imp 34528 34534
imp 34535 89
= 639 580
imp 34537 89
all 34538
imp 34539 89
* 441 1522
s 34541
= 364 34542
imp 34543 89
all 34544
imp 34545 89
* 1 34542
+ 34547 278
= 394 34548
imp 34549 89
all 34550
imp 34551 89
imp 34552 89
imp 34546 34553
imp 34554 89
= 403 27791
imp 34556 89
all 34557
imp 34558 89
+ 27796 142
= 304 34560
imp 34561 89
all 34562
imp 34563 89
imp 34564 89
imp 34559 34565
imp 34566 89
* 5802 1522
s 34568
= 440 34569
imp 34570 89
all 34571
imp 34572 89
* 1 34569
+ 34574 127
= 394 34575
imp 34576 89
all 34577
imp 34578 89
imp 34579 89
imp 34573 34580
imp 34581 89
= 7 27821
imp 34583 89
all 34584
imp 34585 89
+ 27826 5
= 304 34587
imp 34588 89
all 34589
imp 34590 89
imp 34591 89
imp 34586 34592
imp 34593 89
= 440 3081
imp 34595 89
all 34596
imp 34597 89
imp 34598 23282
imp 34599 89
* 3081 291
* 23286 278
+ 34601 34602
+ 34603 23289
+ 142 23291
= 34604 34605
imp 34606 89
all 34607
imp 34608 89
imp 34609 89
all 34610
imp 34611 89
* 3402 291
+ 34613 23285
+ 34614 23289
= 34615 23303
imp 34616 89
all 34617
imp 34618 89
imp 34619 89
all 34620
imp 34621 89
imp 34622 89
imp 34612 34623
imp 34624 89
imp 34625 89
imp 34600 34626
imp 34627 89
imp 34594 34628
imp 34582 34629
imp 34567 34630
imp 34555 34631
imp 34540 34632
= 1503 598
imp 34634 89
all 34635
imp 34636 89
* 804 394
s 34638
= 639 34639
imp 34640 89
all 34641
imp 34642 89
* 1 34639
+ 34644 291
= 365 34645
imp 34646 89
all 34647
imp 34648 89
imp 34649 89
imp 34643 34650
imp 34651 89
= 364 27887
imp 34653 89
all 34654
imp 34655 89
+ 27892 278
= 1522 34657
imp 34658 89
all 34659
imp 34660 89
imp 34661 89
imp 34656 34662
imp 34663 89
* 4279 394
s 34665
= 184 34666
imp 34667 89
all 34668
imp 34669 89
* 1 34666
+ 34671 17
= 365 34672
imp 34673 89
all 34674
imp 34675 89
imp 34676 89
imp 34670 34677
imp 34678 89
= 7 27917
imp 34680 89
all 34681
imp 34682 89
+ 27922 5
= 1522 34684
imp 34685 89
all 34686
imp 34687 89
imp 34688 89
imp 34683 34689
imp 34690 89
* 3094 539
* 23959 291
+ 34692 34693
+ 34694 23465
= 34695 23468
imp 34696 89
all 34697
imp 34698 89
imp 34699 89
all 34700
imp 34701 89
* 3081 539
* 3094 291
+ 34703 34704
+ 34705 23465
= 34706 23479
imp 34707 89
all 34708
imp 34709 89
imp 34710 89
all 34711
imp 34712 89
imp 34713 89
imp 34702 34714
imp 34715 89
imp 34716 89
imp 23462 34717
imp 34718 89
imp 34691 34719
imp 34679 34720
imp 34664 34721
imp 34652 34722
imp 34637 34723
all 34724
= 2746 3402
imp 34726 89
all 34727
imp 34728 89
* 769 365
s 34730
= 1503 34731
imp 34732 89
all 34733
imp 34734 89
* 1 34731
+ 34736 539
= 2702 34737
imp 34738 89
all 34739
imp 34740 89
imp 34741 89
imp 34735 34742
imp 34743 89
= 440 27982
imp 34745 89
all 34746
imp 34747 89
+ 27987 127
= 394 34749
imp 34750 89
all 34751
imp 34752 89
imp 34753 89
imp 34748 34754
imp 34755 89
* 4871 365
s 34757
= 184 34758
imp 34759 89
all 34760
imp 34761 89
* 1 34758
+ 34763 17
= 2702 34764
imp 34765 89
all 34766
imp 34767 89
imp 34768 89
imp 34762 34769
imp 34770 89
= 7 28012
imp 34772 89
all 34773
imp 34774 89
+ 28017 5
= 394 34776
imp 34777 89
all 34778
imp 34779 89
imp 34780 89
imp 34775 34781
imp 34782 89
* 3785 432
+ 34784 24079
+ 34785 23634
= 34786 23637
imp 34787 89
all 34788
imp 34789 89
imp 34790 89
all 34791
imp 34792 89
* 3094 432
+ 34794 24089
+ 34795 23634
= 34796 23646
imp 34797 89
all 34798
imp 34799 89
imp 34800 89
all 34801
imp 34802 89
imp 34803 89
imp 34793 34804
imp 34805 89
imp 34806 89
imp 23633 34807
imp 34808 89
imp 34783 34809
imp 34771 34810
imp 34756 34811
imp 34744 34812
imp 34729 34813
all 34814
all 34815
= 290 3081
imp 34817 89
all 34818
imp 34819 89
* 289 2702
s 34821
= 403 34822
imp 34823 89
all 34824
imp 34825 89
* 1 34822
+ 34827 142
= 320 34828
imp 34829 89
all 34830
imp 34831 89
imp 34832 89
imp 34826 34833
imp 34834 89
= 440 28079
imp 34836 89
all 34837
imp 34838 89
+ 28084 127
= 365 34840
imp 34841 89
all 34842
imp 34843 89
imp 34844 89
imp 34839 34845
imp 34846 89
* 2265 2702
s 34848
= 184 34849
imp 34850 89
all 34851
imp 34852 89
* 1 34849
+ 34854 17
= 320 34855
imp 34856 89
all 34857
imp 34858 89
imp 34859 89
imp 34853 34860
imp 34861 89
= 7 28109
imp 34863 89
all 34864
imp 34865 89
+ 28114 5
= 365 34867
imp 34868 89
all 34869
imp 34870 89
imp 34871 89
imp 34866 34872
imp 34873 89
imp 34874 25414
imp 34862 34875
imp 34847 34876
imp 34835 34877
imp 34820 34878
all 34879
all 34880
all 34881
= 364 3094
imp 34883 89
all 34884
imp 34885 89
* 363 320
s 34887
= 403 34888
imp 34889 89
all 34890
imp 34891 89
* 1 34888
+ 34893 142
= 2706 34894
imp 34895 89
all 34896
imp 34897 89
imp 34898 89
imp 34892 34899
imp 34900 89
= 440 28147
imp 34902 89
all 34903
imp 34904 89
+ 28152 127
= 2702 34906
imp 34907 89
all 34908
imp 34909 89
imp 34910 89
imp 34905 34911
imp 34912 89
* 549 320
s 34914
= 184 34915
imp 34916 89
all 34917
imp 34918 89
* 1 34915
+ 34920 17
= 2706 34921
imp 34922 89
all 34923
imp 34924 89
imp 34925 89
imp 34919 34926
imp 34927 89
= 7 28177
imp 34929 89
all 34930
imp 34931 89
+ 28182 5
= 2702 34933
imp 34934 89
all 34935
imp 34936 89
imp 34937 89
imp 34932 34938
imp 34939 89
* 6645 278
* 594 6534
* 34942 142
+ 34941 34943
+ 34944 24410
= 34945 24413
imp 34946 89
all 34947
imp 34948 89
imp 34949 89
all 34950
imp 34951 89
* 6645 142
+ 24235 34953
+ 34954 24410
= 34955 24422
imp 34956 89
all 34957
imp 34958 89
imp 34959 89
all 34960
imp 34961 89
imp 34962 89
imp 34952 34963
imp 34964 89
imp 34965 89
imp 24409 34966
imp 34967 89
imp 34940 34968
imp 34928 34969
imp 34913 34970
imp 34901 34971
imp 34886 34972
all 34973
all 34974
all 34975
all 34976
spec 34977 142 6746
spec 34882 127 34978
spec 34816 17 34979
spec 34725 5 34980
spec 34633 1 34981
mp 14982 34982 6746
* 183 394
s 34984
= 7 34985
imp 34986 89
all 34987
imp 34988 89
* 1 34985
+ 34990 5
= 365 34991
imp 34992 89
all 34993
imp 34994 89
imp 34995 89
imp 34989 34996
imp 34997 89
* 183 640
s 34999
= 7 35000
imp 35001 89
all 35002
imp 35003 89
* 1 35000
+ 35005 5
= 1442 35006
imp 35007 89
all 35008
imp 35009 89
imp 35010 89
imp 35004 35011
imp 35012 89
imp 34998 35013
imp 5051 35014
all 35015
all 35016
* 183 365
s 35018
= 7 35019
imp 35020 89
all 35021
imp 35022 89
* 1 35019
+ 35024 5
= 2702 35025
imp 35026 89
all 35027
imp 35028 89
imp 35029 89
imp 35023 35030
imp 35031 89
* 183 1442
s 35033
= 7 35034
imp 35035 89
all 35036
imp 35037 89
* 1 35034
+ 35039 5
= 304 35040
imp 35041 89
all 35042
imp 35043 89
imp 35044 89
imp 35038 35045
imp 35046 89
imp 35032 35047
imp 3407 35048
all 35049
all 35050
= 639 581
imp 35052 89
all 35053
imp 35054 89
= 7 27806
imp 35056 89
all 35057
imp 35058 89
+ 27811 5
= 640 35060
imp 35061 89
all 35062
imp 35063 89
imp 35064 89
imp 35059 35065
imp 35066 89
= 7 34542
imp 35068 89
all 35069
imp 35070 89
+ 34547 5
= 394 35072
imp 35073 89
all 35074
imp 35075 89
imp 35076 89
imp 35071 35077
imp 35078 89
imp 35067 35079
imp 35055 35080
imp 35051 35081
* 183 2702
s 35083
= 7 35084
imp 35085 89
all 35086
imp 35087 89
* 1 35084
+ 35089 5
= 320 35090
imp 35091 89
all 35092
imp 35093 89
imp 35094 89
imp 35088 35095
imp 35096 89
* 183 304
s 35098
= 7 35099
imp 35100 89
all 35101
imp 35102 89
* 1 35099
+ 35104 5
= 1522 35105
imp 35106 89
all 35107
imp 35108 89
imp 35109 89
imp 35103 35110
imp 35111 89
imp 35097 35112
imp 3086 35113
all 35114
all 35115
imp 35013 34998
imp 5051 35117
imp 35116 35118
all 35119
* 183 320
s 35121
= 7 35122
imp 35123 89
all 35124
imp 35125 89
* 1 35122
+ 35127 5
= 2706 35128
imp 35129 89
all 35130
imp 35131 89
imp 35132 89
imp 35126 35133
imp 35134 89
* 183 1522
s 35136
= 7 35137
imp 35138 89
all 35139
imp 35140 89
* 1 35137
+ 35142 5
= 394 35143
imp 35144 89
all 35145
imp 35146 89
imp 35147 89
imp 35141 35148
imp 35149 89
imp 35135 35150
imp 1141 35151
all 35152
all 35153
imp 35047 35032
imp 1362 35155
imp 35154 35156
all 35157
all 35158
* 183 2706
s 35160
= 7 35161
imp 35162 89
all 35163
imp 35164 89
* 1 35161
+ 35166 5
= 580 35167
imp 35168 89
all 35169
imp 35170 89
imp 35171 89
imp 35165 35172
imp 35173 89
= 365 1149
imp 35175 89
all 35176
imp 35177 89
imp 35178 89
imp 1147 35179
imp 35180 89
imp 35174 35181
imp 1141 35182
all 35183
all 35184
= 1522 1268
imp 35186 89
all 35187
imp 35188 89
imp 35189 89
imp 1266 35190
imp 35191 89
imp 35192 35097
imp 1362 35193
imp 35185 35194
all 35195
all 35196
all 35197
* 183 580
s 35199
= 7 35200
imp 35201 89
all 35202
imp 35203 89
* 1 35200
+ 35205 5
= 598 35206
imp 35207 89
all 35208
imp 35209 89
imp 35210 89
imp 35204 35211
imp 35212 89
imp 35213 1156
imp 1141 35214
all 35215
all 35216
imp 1369 35135
imp 1362 35218
imp 35217 35219
all 35220
all 35221
all 35222
all 35223
= 3402 1347
imp 35225 89
all 35226
imp 35227 89
imp 35228 89
imp 1345 35229
imp 35230 89
imp 35231 1156
imp 1141 35232
all 35233
all 35234
= 580 1149
imp 35236 89
all 35237
imp 35238 89
imp 35239 89
imp 1147 35240
imp 35241 89
imp 1369 35242
imp 1362 35243
imp 35235 35244
all 35245
all 35246
all 35247
all 35248
all 35249
spec 1378 304 6746
spec 35250 1442 35251
spec 35224 432 35252
spec 35198 539 35253
spec 35159 3213 35254
spec 35120 142 35255
spec 35082 127 35256
mp 35017 35257 6746
+ 2706 1
= 35259 3032
imp 35260 89
all 35261
imp 35262 89
+ 580 1
= 35264 5
imp 35265 89
all 35266
imp 35267 89
imp 35268 12381
imp 34540 35269
spec 28246 320 28247
spec 35270 3213 35271
mp 14982 35272 6746
spec 117 320 6746
mp 35263 35273 35274
mp 8453 35258 35275
mp 532 35276 6746
mp 27510 34983 35277
imp 35112 1354
imp 5051 35279
all 35280
all 35281
imp 35150 33959
imp 3407 35283
all 35284
all 35285
* 441 539
s 35287
= 7 35288
imp 35289 89
all 35290
imp 35291 89
* 1 35288
+ 35293 5
= 432 35294
imp 35295 89
all 35296
imp 35297 89
imp 35298 89
imp 35292 35299
imp 35300 89
= 7 27791
imp 35302 89
all 35303
imp 35304 89
+ 27796 5
= 304 35306
imp 35307 89
all 35308
imp 35309 89
imp 35310 89
imp 35305 35311
imp 35312 89
imp 35301 35313
imp 35055 35314
imp 35286 35315
imp 3086 35014
all 35317
all 35318
imp 1354 35112
imp 5051 35320
imp 35319 35321
all 35322
imp 1141 35048
all 35324
all 35325
imp 33959 35150
imp 1362 35327
imp 35326 35328
all 35329
all 35330
= 1522 1149
imp 35332 89
all 35333
imp 35334 89
imp 35335 89
imp 1147 35336
imp 35337 89
imp 35097 35338
imp 1141 35339
all 35340
all 35341
= 1442 1268
imp 35343 89
all 35344
imp 35345 89
imp 35346 89
imp 1266 35347
imp 35348 89
imp 35349 34998
imp 1362 35350
imp 35342 35351
all 35352
all 35353
all 35354
imp 35135 1156
imp 1141 35356
all 35357
all 35358
imp 1369 35032
imp 1362 35360
imp 35359 35361
all 35362
all 35363
all 35364
all 35365
= 580 1347
imp 35367 89
all 35368
imp 35369 89
imp 35370 89
imp 1345 35371
imp 35372 89
imp 35373 1156
imp 1141 35374
all 35375
all 35376
= 320 1149
imp 35378 89
all 35379
imp 35380 89
imp 35381 89
imp 1147 35382
imp 35383 89
imp 1369 35384
imp 1362 35385
imp 35377 35386
all 35387
all 35388
all 35389
all 35390
all 35391
spec 1378 640 6746
spec 35392 288 35393
spec 35366 291 35394
spec 35355 278 35395
spec 35331 3213 35396
spec 35323 142 35397
spec 35316 17 35398
mp 35282 35399 6746
mp 8453 35400 35275
mp 548 35401 6746
mp 34536 35278 35402
= 2001 3032
imp 35404 89
all 35405
imp 35406 89
= 5803 581
imp 35408 89
all 35409
imp 35410 89
= 7 34569
imp 35412 89
all 35413
imp 35414 89
+ 34574 5
= 394 35416
imp 35417 89
all 35418
imp 35419 89
imp 35420 89
imp 35415 35421
imp 35422 89
imp 27849 35423
imp 35411 35424
imp 35051 35425
spec 35120 402 35255
spec 35426 5 35427
mp 35017 35428 6746
= 5803 6
imp 35430 89
all 35431
imp 35432 89
imp 12381 35433
spec 190 402 6746
spec 35434 320 35435
mp 14982 35436 6746
mp 35407 35429 35437
mp 564 35438 6746
mp 27525 35403 35439
* 5802 539
s 35441
= 7 35442
imp 35443 89
all 35444
imp 35445 89
* 1 35442
+ 35447 5
= 432 35448
imp 35449 89
all 35450
imp 35451 89
imp 35452 89
imp 35446 35453
imp 35454 89
imp 35455 34594
imp 35411 35456
imp 35286 35457
spec 35323 402 35397
spec 35458 1 35459
mp 35282 35460 6746
mp 35407 35461 35437
mp 579 35462 6746
mp 34524 35440 35463
intro 35464
= 5666 2706
imp 35466 89
all 35467
imp 35468 89
imp 15846 89
imp 35470 12381
imp 17202 35471
spec 225 142 6746
spec 35472 320 35473
= 639 6
imp 35475 89
all 35476
imp 35477 89
imp 35478 17202
spec 914 142 6746
spec 35479 320 35480
mp 8453 35481 6746
mp 35469 35474 35482
mp 34512 35483 6746
mp 14982 35465 35484
mp 23170 6746 35485
intro 35486
= 10064 566
imp 35488 89
all 35489
imp 35490 89
+ 571 394
= 539 35492
imp 35493 89
all 35494
imp 35495 89
imp 35496 89
imp 35491 35497
imp 35498 89
= 184 35442
imp 35500 89
all 35501
imp 35502 89
+ 35447 17
= 432 35504
imp 35505 89
all 35506
imp 35507 89
imp 35508 89
imp 35503 35509
imp 35510 89
imp 35455 119
imp 35511 35512
* 4279 432
s 35514
= 184 35515
imp 35516 89
all 35517
imp 35518 89
* 1 35515
+ 35520 17
= 288 35521
imp 35522 89
all 35523
imp 35524 89
imp 35525 89
imp 35519 35526
imp 35527 89
= 7 35515
imp 35529 89
all 35530
imp 35531 89
+ 35520 5
= 288 35533
imp 35534 89
all 35535
imp 35536 89
imp 35537 89
imp 35532 35538
imp 35539 89
imp 35540 119
imp 35528 35541
all 35542
* 271 288
s 35544
= 184 35545
imp 35546 89
all 35547
imp 35548 89
* 1 35545
+ 35550 17
= 640 35551
imp 35552 89
all 35553
imp 35554 89
imp 35555 89
imp 35549 35556
imp 35557 89
= 7 35545
imp 35559 89
all 35560
imp 35561 89
+ 35550 5
= 640 35563
imp 35564 89
all 35565
imp 35566 89
imp 35567 89
imp 35562 35568
imp 35569 89
imp 35570 119
imp 35558 35571
all 35572
all 35573
= 1442 280
imp 35575 89
all 35576
imp 35577 89
imp 35578 89
imp 277 35579
imp 35580 89
= 1442 1242
imp 35582 89
all 35583
imp 35584 89
imp 35585 89
imp 1241 35586
imp 35587 89
imp 35588 119
imp 35581 35589
all 35590
all 35591
all 35592
spec 1255 291 6746
spec 35593 278 35594
spec 35574 402 35595
spec 35543 1 35596
spec 35513 1522 35597
mp 579 35598 6746
* 11221 539
s 35600
= 10215 35601
imp 35602 89
all 35603
imp 35604 89
* 1 35601
+ 35606 365
= 432 35607
imp 35608 89
all 35609
imp 35610 89
imp 35611 89
imp 35605 35612
imp 35613 89
subst 5659 142 320 6746 12746
subst 35614 320 142 35615 6746
mp 35499 35599 35616
subst 5555 1 1522 35617 11420
= 10215 3081
imp 35619 89
all 35620
imp 35621 89
imp 35622 89
imp 23281 35623
imp 35624 89
= 34604 23303
imp 35626 89
all 35627
imp 35628 89
imp 35629 89
all 35630
imp 35631 89
+ 2702 23291
= 34615 35633
imp 35634 89
all 35635
imp 35636 89
imp 35637 89
all 35638
imp 35639 89
imp 35640 89
imp 35632 35641
imp 35642 89
imp 35643 89
imp 35625 35644
imp 35645 89
= 10215 551
imp 35647 89
all 35648
imp 35649 89
+ 556 365
= 288 35651
imp 35652 89
all 35653
imp 35654 89
imp 35655 89
imp 35650 35656
imp 35657 89
= 440 27836
imp 35659 89
all 35660
imp 35661 89
+ 27841 127
= 640 35663
imp 35664 89
all 35665
imp 35666 89
imp 35667 89
imp 35662 35668
imp 35669 89
imp 27849 2596
imp 35670 35671
= 184 27932
imp 35673 89
all 35674
imp 35675 89
+ 27937 17
= 1442 35677
imp 35678 89
all 35679
imp 35680 89
imp 35681 89
imp 35676 35682
imp 35683 89
imp 27945 119
imp 35684 35685
all 35686
* 271 1442
s 35688
= 184 35689
imp 35690 89
all 35691
imp 35692 89
* 1 35689
+ 35694 17
= 304 35695
imp 35696 89
all 35697
imp 35698 89
imp 35699 89
imp 35693 35700
imp 35701 89
= 7 35689
imp 35703 89
all 35704
imp 35705 89
+ 35694 5
= 304 35707
imp 35708 89
all 35709
imp 35710 89
imp 35711 89
imp 35706 35712
imp 35713 89
imp 35714 119
imp 35702 35715
all 35716
all 35717
= 1522 280
imp 35719 89
all 35720
imp 35721 89
imp 35722 89
imp 277 35723
imp 35724 89
= 1522 1242
imp 35726 89
all 35727
imp 35728 89
imp 35729 89
imp 1241 35730
imp 35731 89
imp 35732 119
imp 35725 35733
all 35734
all 35735
all 35736
spec 1255 432 6746
spec 35737 539 35738
spec 35718 402 35739
spec 35687 5 35740
spec 35672 394 35741
mp 564 35742 6746
* 11221 288
s 35744
= 15106 35745
imp 35746 89
all 35747
imp 35748 89
* 1 35745
+ 35750 2702
= 640 35751
imp 35752 89
all 35753
imp 35754 89
imp 35755 89
imp 35749 35756
imp 35757 89
subst 35758 320 142 35615 6746
mp 35658 35743 35759
subst 2501 5 394 35760 18806
= 15106 3081
imp 35762 89
all 35763
imp 35764 89
imp 35765 35623
imp 35766 89
* 23286 17
+ 34601 35768
+ 35769 23289
+ 320 23291
= 35770 35771
imp 35772 89
all 35773
imp 35774 89
imp 35775 89
all 35776
imp 35777 89
* 3081 17
+ 34613 35779
+ 35780 23289
= 35781 35633
imp 35782 89
all 35783
imp 35784 89
imp 35785 89
all 35786
imp 35787 89
imp 35788 89
imp 35778 35789
imp 35790 89
imp 35791 89
imp 35767 35792
imp 35793 89
= 15106 534
imp 35795 89
all 35796
imp 35797 89
+ 540 2702
= 539 35799
imp 35800 89
all 35801
imp 35802 89
imp 35803 89
imp 35798 35804
imp 35805 89
= 403 35288
imp 35807 89
all 35808
imp 35809 89
+ 35293 142
= 432 35811
imp 35812 89
all 35813
imp 35814 89
imp 35815 89
imp 35810 35816
imp 35817 89
imp 35301 13196
imp 35818 35819
* 804 432
s 35821
= 184 35822
imp 35823 89
all 35824
imp 35825 89
* 1 35822
+ 35827 17
= 288 35828
imp 35829 89
all 35830
imp 35831 89
imp 35832 89
imp 35826 35833
imp 35834 89
= 7 35822
imp 35836 89
all 35837
imp 35838 89
+ 35827 5
= 288 35840
imp 35841 89
all 35842
imp 35843 89
imp 35844 89
imp 35839 35845
imp 35846 89
imp 35847 119
imp 35835 35848
all 35849
spec 35574 142 35595
spec 35850 17 35851
spec 35820 365 35852
mp 548 35853 6746
* 6 539
s 35855
= 15346 35856
imp 35857 89
all 35858
imp 35859 89
* 1 35856
+ 35861 320
= 432 35862
imp 35863 89
all 35864
imp 35865 89
imp 35866 89
imp 35860 35867
imp 35868 89
* 3032 640
s 35870
= 15106 35871
imp 35872 89
all 35873
imp 35874 89
* 1 35871
+ 35876 2702
= 1442 35877
imp 35878 89
all 35879
imp 35880 89
imp 35881 89
imp 35875 35882
imp 35883 89
+ 3032 1
= 35885 3032
imp 35886 89
all 35887
imp 35888 89
+ 581 1
= 35890 581
imp 35891 89
all 35892
imp 35893 89
* 581 1442
s 35895
= 7 35896
imp 35897 89
all 35898
imp 35899 89
* 1 35896
+ 35901 5
= 304 35902
imp 35903 89
all 35904
imp 35905 89
imp 35906 89
imp 35900 35907
imp 35908 89
* 581 539
s 35910
= 7 35911
imp 35912 89
all 35913
imp 35914 89
* 1 35911
+ 35916 5
= 432 35917
imp 35918 89
all 35919
imp 35920 89
imp 35921 89
imp 35915 35922
imp 35923 89
imp 35909 35924
imp 35894 35925
spec 35281 320 6746
spec 35926 365 35927
spec 107 3213 6746
mp 35889 35928 35929
mp 35884 35930 6746
subst 35869 320 142 35615 35931
mp 35806 35854 35932
subst 2482 17 365 35933 11046
* 23286 2706
+ 35779 35935
+ 35936 23289
= 35937 35771
imp 35938 89
all 35939
imp 35940 89
imp 35941 89
all 35942
imp 35943 89
* 3402 17
* 3081 2706
+ 35945 35946
+ 35947 23289
= 35948 35633
imp 35949 89
all 35950
imp 35951 89
imp 35952 89
all 35953
imp 35954 89
imp 35955 89
imp 35944 35956
imp 35957 89
imp 35958 89
imp 35767 35959
imp 35960 89
= 15346 519
imp 35962 89
all 35963
imp 35964 89
+ 524 320
= 288 35966
imp 35967 89
all 35968
imp 35969 89
imp 35970 89
imp 35965 35971
imp 35972 89
= 364 27806
imp 35974 89
all 35975
imp 35976 89
+ 27811 278
= 640 35978
imp 35979 89
all 35980
imp 35981 89
imp 35982 89
imp 35977 35983
imp 35984 89
imp 35067 13357
imp 35985 35986
= 184 27902
imp 35988 89
all 35989
imp 35990 89
+ 27907 17
= 1442 35992
imp 35993 89
all 35994
imp 35995 89
imp 35996 89
imp 35991 35997
imp 35998 89
= 7 27902
imp 36000 89
all 36001
imp 36002 89
+ 27907 5
= 1442 36004
imp 36005 89
all 36006
imp 36007 89
imp 36008 89
imp 36003 36009
imp 36010 89
imp 36011 119
imp 35999 36012
all 36013
spec 35718 142 35739
spec 36014 127 36015
spec 35987 2702 36016
mp 532 36017 6746
* 6 288
s 36019
= 35885 36020
imp 36021 89
all 36022
imp 36023 89
* 1 36020
+ 36025 2706
= 640 36026
imp 36027 89
all 36028
imp 36029 89
imp 36030 89
imp 36024 36031
imp 36032 89
* 3032 304
s 36034
= 15346 36035
imp 36036 89
all 36037
imp 36038 89
* 1 36035
+ 36040 320
= 1522 36041
imp 36042 89
all 36043
imp 36044 89
imp 36045 89
imp 36039 36046
imp 36047 89
* 581 1522
s 36049
= 7 36050
imp 36051 89
all 36052
imp 36053 89
* 1 36050
+ 36055 5
= 394 36056
imp 36057 89
all 36058
imp 36059 89
imp 36060 89
imp 36054 36061
imp 36062 89
* 581 288
s 36064
= 7 36065
imp 36066 89
all 36067
imp 36068 89
* 1 36065
+ 36070 5
= 640 36071
imp 36072 89
all 36073
imp 36074 89
imp 36075 89
imp 36069 36076
imp 36077 89
imp 36063 36078
imp 35894 36079
spec 35016 320 6746
spec 36080 2702 36081
mp 35889 36082 35929
mp 36048 36083 6746
subst 36033 320 142 35615 36084
mp 35973 36018 36085
subst 10354 127 2702 36086 10356
* 3402 2706
* 23140 320
+ 36088 36089
+ 36090 23143
+ 2702 23145
= 36091 36092
imp 36093 89
all 36094
imp 36095 89
imp 36096 89
all 36097
imp 36098 89
* 598 2706
* 3402 320
+ 36100 36101
+ 36102 23143
+ 365 23145
= 36103 36104
imp 36105 89
all 36106
imp 36107 89
imp 36108 89
all 36109
imp 36110 89
imp 36111 89
imp 36099 36112
imp 36113 89
= 10215 3402
imp 36115 89
all 36116
imp 36117 89
= 10064 3402
imp 36119 89
all 36120
imp 36121 89
imp 36122 89
imp 36118 36123
imp 36124 89
mp 36125 6746 6746
mp 36114 36126 6746
intro 36127
subst 35961 2702 127 36087 36128
subst 35794 365 17 35934 36129
subst 35646 394 5 35761 36130
subst 34628 1522 1 35618 36131
mp 23170 6746 36132
intro 36133
mp 34512 35487 36134
intro 36135
dne 36136
intro 36137
intro 36138
intro 36139
intro 36140
intro 36141
gen 36142
gen 36143
gen 36144
gen 36145
gen 36146
mp 23938 6746 36147
mp 9962 6746 6746
mp 9974 36149 6746
intro 36150
mp 9977 36148 36151
intro 36152
mp 33902 34510 36153
intro 36154
mp 33905 34479 36155
intro 36156
mp 33908 34445 36157
intro 36158
mp 34443 34444 36159
intro 36160
mp 34339 34340 36161
intro 36162
mp 34297 34298 36163
intro 36164
intro 36165
mp 34098 6746 6746
intro 36167
intro 36168
mp 34100 6746 36169
intro 36170
dne 36171
mp 34098 36166 36172
intro 36173
mp 9974 6746 6746
intro 36175
intro 36176
mp 34100 6746 36177
intro 36178
dne 36179
mp 9974 36174 36180
intro 36181
mp 34101 36182 6746
mp 34240 6746 36183
intro 36184
gen 36185
mp 34103 6746 36186
intro 36187
dne 36188
mp 34186 6746 36189
intro 36190
gen 36191
mp 34106 34132 36192
intro 36193
dne 36194
intro 36195
mp 33923 6746 6746
intro 36197
intro 36198
mp 33925 6746 36199
intro 36200
dne 36201
mp 33923 36196 36202
intro 36203
mp 13992 6746 6746
intro 36205
intro 36206
mp 33925 6746 36207
intro 36208
dne 36209
mp 13992 36204 36210
intro 36211
mp 33926 36212 6746
mp 34095 6746 36213
intro 36214
gen 36215
mp 33928 6746 36216
intro 36217
dne 36218
mp 34041 6746 36219
intro 36220
gen 36221
mp 33931 33999 36222
intro 36223
dne 36224
intro 36225
mp 2773 6746 6746
intro 36227
intro 36228
mp 2775 6746 36229
intro 36230
dne 36231
mp 2773 36226 36232
intro 36233
mp 2761 6746 6746
intro 36235
intro 36236
mp 2775 6746 36237
intro 36238
dne 36239
mp 2761 36234 36240
intro 36241
mp 2776 6746 6746
intro 36243
intro 36244
mp 2778 6746 36245
intro 36246
dne 36247
mp 2776 36242 36248
intro 36249
mp 2745 6746 6746
intro 36251
intro 36252
mp 2778 6746 36253
intro 36254
dne 36255
mp 2745 36250 36256
intro 36257
mp 2779 6746 6746
intro 36259
intro 36260
mp 2781 6746 36261
intro 36262
dne 36263
mp 2779 36258 36264
intro 36265
mp 2781 6746 13937
intro 36267
dne 36268
mp 266 36266 36269
intro 36270
mp 2782 6746 6746
intro 36272
intro 36273
mp 2784 6746 36274
intro 36275
dne 36276
mp 2782 36271 36277
intro 36278
mp 2784 6746 28699
intro 36280
dne 36281
mp 513 36279 36282
intro 36283
mp 2785 36284 6746
mp 33920 6746 36285
intro 36286
gen 36287
mp 2787 6746 36288
intro 36289
dne 36290
mp 33900 6746 36291
intro 36292
gen 36293
mp 2790 6746 36294
intro 36295
dne 36296
mp 23836 6746 36297
intro 36298
gen 36299
mp 2793 6746 36300
intro 36301
dne 36302
mp 33864 6746 36303
intro 36304
gen 36305
mp 2796 6746 36306
intro 36307
dne 36308
intro 36309
intro 36310
intro 36311
gen 36312
gen 36313
gen 36314
gen 36315
gen 36316
gen 36317
gen 36318
gen 36319
mp 2906 33828 36320
intro 36321
* 594 127
* 36323 5
+ 161 36324
= 1 36325
imp 17753 36326
+ 4948 5
* 594 142
* 36329 17
+ 19974 36330
= 36328 36331
imp 36332 89
all 36333
imp 36334 89
imp 36335 89
imp 3013 36336
imp 36337 89
imp 20418 36338
imp 36339 89
imp 36327 36340
imp 36341 89
imp 36342 89
all 36343
= 1 36331
imp 1823 36345
* 291 142
* 594 278
* 36348 127
+ 36347 36349
= 2503 36350
imp 36351 89
all 36352
imp 36353 89
imp 36354 89
imp 1024 36355
imp 36356 89
imp 887 36357
imp 36358 89
imp 36346 36359
imp 36360 89
imp 36361 89
all 36362
imp 36363 89
* 594 17
* 36365 1
+ 163 36366
spec 2518 36367 6746
spec 36364 142 36368
* 2806 278
+ 33079 36370
+ 36371 2809
= 36372 2812
imp 36373 89
all 36374
imp 36375 89
imp 36376 89
all 36377
imp 36378 89
* 539 291
+ 36380 2805
+ 36381 2809
= 36382 2823
imp 36383 89
all 36384
imp 36385 89
imp 36386 89
all 36387
imp 36388 89
imp 36389 89
imp 36379 36390
imp 36391 89
imp 36392 89
imp 2804 36393
imp 36394 89
imp 36395 89
all 36396
imp 36397 89
imp 36398 89
all 36399
imp 36400 89
+ 2580 17290
= 1 36402
imp 17806 36403
+ 17055 5
+ 19988 17462
= 36405 36406
imp 36407 89
all 36408
imp 36409 89
imp 36410 89
imp 2641 36411
imp 36412 89
imp 20455 36413
imp 36414 89
imp 36404 36415
imp 36416 89
imp 36417 89
all 36418
= 1 36406
imp 1823 36420
= 2503 2662
imp 36422 89
all 36423
imp 36424 89
imp 36425 89
imp 1024 36426
imp 36427 89
imp 887 36428
imp 36429 89
imp 36421 36430
imp 36431 89
imp 36432 89
all 36433
imp 36434 89
+ 994 2520
spec 2518 36436 6746
spec 36435 278 36437
imp 4601 89
imp 4552 36439
imp 36440 89
imp 36441 89
all 36442
imp 36443 89
imp 36444 89
all 36445
imp 36446 89
imp 4376 2802
imp 36448 89
= 36372 4396
imp 36450 89
all 36451
imp 36452 89
imp 36453 89
all 36454
imp 36455 89
imp 36456 36390
imp 36457 89
imp 36458 89
imp 36449 36459
imp 36460 89
imp 36461 89
all 36462
imp 36463 89
spec 36445 5 6746
spec 36462 1 6746
= 20456 36350
imp 36467 89
all 36468
imp 36469 89
imp 36470 89
imp 1734 36471
= 5 36331
imp 17806 36473
imp 36472 89
imp 20455 36475
imp 36476 89
imp 36474 36477
mp 36476 6746 6746
intro 36479
intro 36480
mp 36478 6746 36481
intro 36482
dne 36483
mp 20455 36484 6746
mp 1734 6746 6746
intro 36486
intro 36487
mp 36472 36485 36488
intro 36489
dne 36490
mp 1734 6746 36491
mp 36414 6746 6746
intro 36493
intro 36494
mp 36416 6746 36495
intro 36496
dne 36497
mp 20455 36498 6746
mp 2641 6746 6746
intro 36500
intro 36501
mp 36412 36499 36502
intro 36503
dne 36504
mp 2641 36492 36505
intro 36506
mp 2644 6746 36507
+ 2648 2651
= 20937 36509
imp 36510 89
all 36511
imp 36512 89
imp 36513 89
all 36514
imp 36515 89
+ 17 2809
= 36517 4396
imp 36518 89
all 36519
imp 36520 89
imp 36521 89
all 36522
imp 36523 89
imp 21953 36524
+ 127 4557
= 36526 4591
imp 36527 89
all 36528
imp 36529 89
imp 36530 89
all 36531
imp 36532 89
+ 17 4557
= 36534 4583
imp 36535 89
all 36536
imp 36537 89
imp 36538 89
all 36539
imp 36540 89
imp 36533 36541
all 36542
spec 2542 291 6746
spec 36543 5 36544
spec 36525 36331 36545
imp 36478 89
= 1 36350
imp 17852 36548
+ 2651 5
= 36550 2648
imp 36551 89
all 36552
imp 36553 89
imp 36554 89
imp 2801 36555
imp 36556 89
imp 18017 36557
imp 36558 89
imp 36549 36559
imp 36560 89
+ 36371 2811
= 36517 36562
imp 36563 89
all 36564
imp 36565 89
imp 36566 89
all 36567
imp 36568 89
imp 36561 36569
= 1 2648
imp 1823 36571
= 2503 36371
imp 36573 89
all 36574
imp 36575 89
imp 36576 89
imp 1024 36577
imp 36578 89
imp 887 36579
imp 36580 89
imp 36572 36581
imp 36582 89
+ 4556 900
= 2621 36584
imp 36585 89
all 36586
imp 36587 89
imp 36588 89
all 36589
imp 36590 89
imp 36583 36591
all 36592
spec 2632 36331 6746
spec 36593 291 36594
spec 36570 5 36595
mp 36547 36596 6746
mp 36516 36546 36597
mp 2659 6746 36598
+ 2662 2651
= 20970 36600
imp 36601 89
all 36602
imp 36603 89
imp 36604 89
all 36605
imp 36606 89
= 36517 2812
imp 36608 89
all 36609
imp 36610 89
imp 36611 89
all 36612
imp 36613 89
imp 21946 36614
spec 36543 1 36544
spec 36615 36402 36616
imp 17852 36420
= 36550 2662
imp 36619 89
all 36620
imp 36621 89
imp 36622 89
imp 2801 36623
imp 36624 89
imp 18017 36625
imp 36626 89
imp 36618 36627
imp 36628 89
+ 36381 2811
= 36517 36630
imp 36631 89
all 36632
imp 36633 89
imp 36634 89
all 36635
imp 36636 89
imp 36629 36637
= 1 2662
imp 1823 36639
= 2503 36381
imp 36641 89
all 36642
imp 36643 89
imp 36644 89
imp 1024 36645
imp 36646 89
imp 887 36647
imp 36648 89
imp 36640 36649
imp 36650 89
+ 4570 900
= 2621 36652
imp 36653 89
all 36654
imp 36655 89
imp 36656 89
all 36657
imp 36658 89
imp 36651 36659
all 36660
spec 2632 36402 6746
spec 36661 291 36662
spec 36638 1 36663
mp 36417 36664 6746
mp 36607 36617 36665
mp 2671 36599 36666
intro 36667
mp 2674 36508 36668
intro 36669
mp 2677 36466 36670
intro 36671
mp 36464 36465 36672
intro 36673
mp 36447 6746 36674
intro 36675
gen 36676
mp 36419 36438 36677
intro 36678
dne 36679
mp 36401 6746 36680
intro 36681
gen 36682
mp 36344 36369 36683
intro 36684
dne 36685
intro 36686
gen 36687
gen 36688
gen 36689
gen 36690
gen 36691
mp 2689 36322 36692
intro 36693
imp 296 206
= 27060 142
imp 36696 89
imp 2548 36697
imp 36698 89
imp 36699 89
all 36700
imp 36701 89
imp 1123 36702
imp 36703 89
imp 36695 36704
imp 36705 89
imp 36706 89
all 36707
= 2468 278
imp 36709 89
imp 1068 36710
imp 36711 89
imp 36712 89
all 36713
imp 36714 89
imp 887 36715
imp 36716 89
imp 2566 36717
imp 36718 89
imp 36719 89
all 36720
imp 36721 89
spec 2574 17 6746
spec 36722 5 36723
+ 278 2522
= 2521 36725
imp 36726 89
all 36727
imp 36728 89
imp 36729 89
all 36730
imp 36731 89
spec 36730 1 6746
+ 127 21434
= 21436 36734
spec 2624 0 6746
= 2621 1
+ 163 17
= 36738 1
+ 142 26449
= 1 36740
= 36740 1
add0 127
law 36743
= 36740 143
refl 36734
law 36746
subst 36745 21434 0 26475 36747
subst 36742 26281 127 36744 36748
subst 36741 36734 127 36749 36747
= 5 127
imp 296 36751
+ 900 17
= 36753 142
imp 36754 89
all 36755
imp 36756 89
imp 36757 89
imp 1362 36758
imp 36759 89
imp 1123 36760
imp 36761 89
imp 36752 36762
imp 36763 89
imp 5390 1823
= 162 278
imp 36766 89
imp 2589 36767
imp 36768 89
imp 36769 89
all 36770
imp 36771 89
imp 1005 36772
imp 36773 89
imp 36765 36774
imp 36775 89
imp 5390 10354
+ 2522 5
= 36778 278
imp 36779 89
all 36780
imp 36781 89
imp 36782 89
imp 2548 36783
imp 36784 89
imp 1005 36785
imp 36786 89
imp 36777 36787
imp 36788 89
imp 36789 36696
imp 36776 36790
imp 1508 1823
= 26879 291
imp 36793 89
imp 3013 36794
imp 36795 89
imp 36796 89
all 36797
imp 36798 89
imp 2637 36799
imp 36800 89
imp 36792 36801
imp 36802 89
imp 1508 5659
= 20622 291
imp 36805 89
all 36806
imp 36807 89
imp 36808 89
imp 2589 36809
imp 36810 89
imp 2637 36811
imp 36812 89
imp 36804 36813
imp 36814 89
imp 36815 2591
imp 36803 36816
all 36817
= 2549 539
imp 36819 89
imp 2548 36820
imp 36821 89
imp 36822 89
all 36823
imp 36824 89
imp 1123 36825
imp 36826 89
imp 2544 36827
imp 36828 89
imp 296 16943
= 2484 539
imp 36831 89
all 36832
imp 36833 89
imp 36834 89
imp 1068 36835
imp 36836 89
imp 1123 36837
imp 36838 89
imp 36830 36839
imp 36840 89
= 2468 291
imp 36841 36842
imp 36829 36843
all 36844
all 36845
spec 2619 127 6746
spec 36846 17 36847
spec 36818 1 36848
spec 36791 5 36849
mp 36706 36850 6746
mp 36764 36851 6746
subst 36739 127 36734 36750 36852
+ 17601 5
= 1 36738
= 36738 42
refl 2503
law 36857
subst 36856 70 17601 18849 36858
subst 36855 2503 36854 36859 36858
+ 5 17601
spec 18778 17601 18779
= 2621 25
refl 21436
law 36864
subst 36863 70 17601 18849 36865
subst 36737 36861 36854 36862 36866
subst 36737 36854 2503 36860 36867
subst 36737 2503 36734 36853 36868
mp 36735 36736 36869
intro 36870
mp 2626 36733 36871
intro 36872
mp 36732 6746 36873
intro 36874
gen 36875
mp 36708 36724 36876
intro 36877
dne 36878
intro 36879
gen 36880
gen 36881
gen 36882
mp 2633 36694 36883
intro 36884
imp 5390 296
+ 2580 1
= 36887 278
imp 36888 89
imp 2589 36889
imp 36890 89
imp 36891 89
all 36892
imp 36893 89
imp 1005 36894
imp 36895 89
imp 36886 36896
imp 36897 89
imp 36789 2553
imp 36898 36899
imp 1005 36900
imp 36815 2594
imp 36803 36902
imp 2637 36903
all 36904
imp 36842 89
imp 1068 36906
imp 36907 89
imp 36841 36908
imp 36829 36909
imp 1123 36910
all 36911
all 36912
spec 2613 127 6746
spec 36913 17 36914
spec 36905 5 36915
spec 36901 1 36916
mp 1123 36917 20365
mp 2560 36918 6746
mp 2495 36919 6746
mp 2469 6746 6746
intro 36921
intro 36922
mp 2471 36920 36923
intro 36924
dne 36925
mp 2469 6746 36926
intro 36927
= 1088 1
mp 2483 6746 6746
intro 36930
intro 36931
mp 2494 6746 36932
intro 36933
dne 36934
mp 296 36935 6746
spec 3 1 6746
= 1088 13
spec 49 5 6746
subst 21773 17 0 6746 19404
subst 21758 19518 0 36939 36940
refl 2468
law 36942
subst 36938 69 0 36941 36943
subst 36929 2 1 36937 36944
subst 36929 1 127 36936 36945
mp 2469 6746 36946
intro 36947
mp 5446 36928 36948
intro 36949
dne 36950
intro 36951
intro 36952
gen 36953
gen 36954
gen 36955
gen 36956
mp 2620 36885 36957
intro 36958
mp 2557 6746 6746
intro 36960
intro 36961
mp 2559 6746 36962
intro 36963
dne 36964
mp 1123 36965 6746
= 1088 142
imp 36967 89
imp 5396 36968
imp 36969 89
= 5397 278
imp 36971 89
all 36972
imp 36973 89
imp 36974 89
imp 5396 36975
imp 36976 89
imp 2579 36972
imp 36978 89
+ 19988 1
= 36980 291
imp 36981 89
imp 3013 36982
imp 36983 89
imp 5391 89
imp 13196 36985
+ 2580 5
= 36987 278
imp 36988 89
imp 1141 36989
imp 36990 89
= 440 291
imp 36992 89
all 36993
imp 36994 89
+ 19988 17
= 36996 291
imp 36997 89
imp 36995 36998
imp 36999 89
= 26846 291
imp 37001 89
imp 3013 37002
imp 37003 89
imp 37004 14282
imp 37000 37005
= 403 539
imp 37007 89
all 37008
imp 37009 89
+ 2660 127
= 37011 539
imp 37012 89
imp 37010 37013
imp 37014 89
+ 4946 1
= 37016 539
imp 37017 89
imp 2641 37018
imp 37019 89
imp 25275 25222
imp 37021 89
imp 37020 37022
imp 37015 37023
all 37024
+ 36380 17
= 37026 432
imp 37027 89
imp 4376 37028
imp 37029 89
+ 20576 1
= 37031 432
imp 37032 89
imp 2801 37033
imp 37034 89
imp 37035 25380
imp 37030 37036
all 37037
all 37038
+ 4380 17
= 37040 288
imp 37041 89
imp 4542 37042
imp 37043 89
+ 2649 1
= 37045 288
imp 37046 89
imp 4549 37047
imp 37048 89
imp 37049 2599
imp 37044 37050
all 37051
all 37052
all 37053
= 2581 640
imp 37055 89
imp 2579 37056
imp 37057 89
= 2590 640
imp 37059 89
imp 2589 37060
imp 37061 89
imp 37062 2599
imp 37058 37063
all 37064
all 37065
all 37066
all 37067
spec 2606 278 6746
spec 37068 142 37069
spec 37054 127 37070
spec 37039 5 37071
spec 37025 1 37072
spec 37006 17 37073
mp 36991 37074 6746
mp 36979 37075 6746
mp 5391 6746 6746
intro 37077
intro 37078
mp 36986 37076 37079
intro 37080
dne 37081
subst 36984 5 17 37082 6746
intro 37083
mp 2579 6746 6746
mp 36971 37085 6746
intro 37086
mp 36979 37084 37087
mp 2585 6746 37088
intro 37089
gen 37090
mp 36973 6746 37091
intro 37092
dne 37093
intro 37094
mp 36974 6746 6746
intro 37096
intro 37097
mp 36976 6746 37098
intro 37099
dne 37100
mp 36974 37095 37101
intro 37102
mp 5396 6746 6746
intro 37104
intro 37105
mp 36976 6746 37106
intro 37107
dne 37108
mp 5396 37103 37109
intro 37110
imp 5390 13966
imp 1005 36977
imp 37113 89
imp 37112 37114
mp 37113 6746 6746
intro 37116
intro 37117
mp 37115 6746 37118
intro 37119
dne 37120
mp 1005 37121 6746
mp 36977 37111 37122
intro 37123
mp 2550 6746 6746
intro 37125
intro 37126
mp 2552 6746 37127
intro 37128
dne 37129
mp 2550 37124 37130
intro 37131
mp 2548 6746 6746
intro 37133
intro 37134
mp 2552 6746 37135
intro 37136
dne 37137
mp 2548 37132 37138
intro 37139
mp 2553 37140 6746
mp 36970 6746 37141
intro 37142
gen 37143
mp 2555 36966 37144
intro 37145
dne 37146
intro 37147
intro 37148
intro 37149
gen 37150
gen 37151
gen 37152
gen 37153
mp 2614 36959 37154
intro 37155
= 278 208
imp 37157 89
all 37158
spec 983 142 6746
= 246 271
imp 37161 89
all 37162
imp 37163 89
imp 25999 891
imp 12409 37165
spec 18040 183 18041
spec 37166 142 37167
imp 112 250
spec 190 0 6746
spec 37169 17 37170
mp 20358 37171 20360
mp 37164 37168 37172
intro 37085
intro 37174
mp 2584 6746 37175
intro 37176
dne 37177
mp 2579 37173 37178
mp 2637 37160 37179
= 403 6
imp 37181 89
all 37182
imp 37183 89
* 208 142
+ 37185 127
= 37186 291
imp 37187 89
imp 37184 37188
imp 37189 89
* 208 17
+ 37191 5
= 37192 291
imp 37193 89
imp 188 37194
imp 37195 89
= 8 291
imp 37197 89
all 37198
imp 37199 89
imp 37200 15846
imp 17202 37201
spec 229 142 6746
spec 37202 17 37203
= 440 183
imp 37205 89
all 37206
imp 37207 89
* 6 127
+ 37209 17
= 37210 539
+ 58 142
= 37212 539
imp 37213 1009
imp 37211 37214
imp 37208 37215
+ 340 127
= 37217 432
+ 1765 278
= 37219 432
imp 37220 219
imp 37218 37221
imp 2250 37222
all 37223
+ 11348 142
= 37225 288
= 1212 288
imp 37227 219
imp 37226 37228
imp 1930 37229
all 37230
all 37231
= 1194 640
= 1197 640
imp 37234 219
imp 37233 37235
imp 1192 37236
all 37237
all 37238
all 37239
= 1194 1442
= 1197 1442
imp 37242 219
imp 37241 37243
imp 1192 37244
all 37245
all 37246
all 37247
all 37248
spec 1206 291 6746
spec 37249 1 37250
spec 37240 5 37251
spec 37232 127 37252
spec 37224 17 37253
spec 37216 142 37254
mp 188 37255 6746
mp 37193 37256 6746
mp 37187 37257 6746
mp 16934 37204 37258
= 364 183
imp 37260 89
all 37261
imp 37262 89
* 6 278
+ 37264 142
= 37265 539
+ 58 17
= 37267 539
imp 37268 37200
imp 37266 37269
imp 37263 37270
= 639 271
imp 37272 89
all 37273
imp 37274 89
+ 340 278
= 37276 432
+ 1765 127
= 37278 432
imp 37279 219
imp 37277 37280
imp 37275 37281
all 37282
= 1503 402
imp 37284 89
all 37285
imp 37286 89
+ 11348 291
= 37288 288
imp 37289 37228
imp 37287 37290
all 37291
all 37292
spec 37240 127 37251
spec 37293 5 37294
spec 37283 142 37295
spec 37271 17 37296
mp 37184 37297 6746
mp 37187 37298 6746
mp 37193 37299 6746
mp 29056 37259 37300
mp 13962 6746 37301
+ 37185 5
= 37186 37303
= 18713 42
imp 37305 13962
= 18904 13
imp 37307 25275
all 37308
spec 46 127 6746
spec 37309 5 37310
spec 37306 37185 37311
= 37265 1
= 37210 37267
subst 5659 142 17 37301 12746
refl 37192
law 37316
subst 37314 17 142 37315 37317
= 1 37210
subst 37319 37192 291 6746 37317
subst 24640 37192 37303 37318 37320
subst 37313 291 37303 37321 6746
mp 37304 37312 37322
mp 2595 37302 37323
intro 37324
intro 37325
mp 37193 6746 6746
intro 37327
intro 37328
mp 37195 6746 37329
intro 37330
dne 37331
mp 37193 37326 37332
intro 37333
mp 188 6746 6746
intro 37335
intro 37336
mp 37195 6746 37337
intro 37338
dne 37339
mp 188 37334 37340
intro 37341
+ 17579 17
= 37343 539
imp 37344 89
imp 15784 37345
imp 37346 89
subst 37347 278 208 6746 6746
mp 37196 37342 37348
intro 37349
mp 37187 6746 6746
intro 37351
intro 37352
mp 37189 6746 37353
intro 37354
dne 37355
mp 37187 37350 37356
intro 37357
mp 37184 6746 6746
intro 37359
intro 37360
mp 37189 6746 37361
intro 37362
dne 37363
mp 37184 37358 37364
intro 37365
+ 18838 142
= 37367 539
imp 37368 89
imp 12371 37369
imp 37370 89
subst 37371 278 208 6746 6746
mp 37190 37366 37372
mp 23748 6746 37373
intro 37374
gen 37375
mp 37159 37180 37376
intro 37377
dne 37378
intro 37379
intro 37380
gen 37381
gen 37382
gen 37383
gen 37384
gen 37385
gen 37386
mp 2607 37156 37387
intro 37388
= 2468 142
imp 37390 89
imp 1068 37391
imp 37392 89
imp 37393 89
all 37394
imp 37395 89
imp 37396 89
all 37397
imp 37398 89
imp 891 37399
spec 2480 5 6746
spec 37400 1 37401
mp 891 37402 27097
imp 36708 89
imp 5390 206
imp 2594 89
all 37406
imp 37407 89
imp 1005 37408
imp 37409 89
imp 37405 37410
imp 37411 89
imp 37412 89
all 37413
imp 37414 89
spec 37413 5 6746
imp 2553 36898
imp 2594 36803
all 37418
imp 36908 36829
all 37420
all 37421
spec 2564 127 6746
spec 37422 17 37423
spec 37419 5 37424
spec 37417 1 37425
mp 2472 37426 6746
mp 2560 37416 37427
intro 37428
mp 37415 6746 37429
intro 37430
gen 37431
mp 2474 6746 37432
intro 37433
dne 37434
mp 37404 6746 37435
intro 37436
gen 37437
mp 2477 37403 37438
intro 37439
dne 37440
mp 2573 6746 37441
intro 37442
imp 206 758
+ 21442 1
= 37445 17
imp 37446 89
imp 1024 37447
imp 37448 89
imp 37449 89
all 37450
imp 37451 89
imp 891 37452
imp 37453 89
imp 37444 37454
imp 37455 89
spec 2571 0 6746
mp 37444 6746 21420
spec 12741 1 12742
mp 891 37459 6746
mp 12739 37460 19499
intro 37461
dne 37462
intro 37463
mp 37453 37458 37464
intro 37465
mp 37456 37457 37466
intro 37467
mp 2573 6746 37468
intro 37469
mp 207 37443 37470
intro 37471
dne 37472
gen 37473
gen 37474
mp 2575 37389 37475
intro 37476
spec 12741 17 12742
= 246 183
imp 37479 89
all 37480
imp 37481 89
imp 201 891
imp 37482 37483
spec 18040 208 18041
spec 37484 17 37485
spec 37169 1 37170
mp 112 37487 27054
mp 250 37486 37488
mp 2471 6746 20369
intro 37490
dne 37491
mp 1068 37489 37492
mp 1123 37478 37493
mp 20353 37494 26740
intro 37495
dne 37496
intro 37497
mp 2544 6746 37498
spec 2554 1 6746
mp 2472 37500 6746
intro 37501
intro 37502
mp 2557 37499 37503
intro 37504
intro 37505
gen 37506
gen 37507
gen 37508
gen 37509
mp 2565 37477 37510
intro 37511
spec 20571 1 6746
= 2523 2521
spec 20559 5 6746
+ 142 17290
= 1 37516
refl 2521
law 37518
subst 37517 2521 2523 6746 37519
mp 37514 37515 37520
intro 37521
mp 20561 37513 37522
intro 37523
mp 20573 6746 37524
intro 37525
gen 37526
mp 2526 6746 37527
intro 37528
dne 37529
mp 20564 6746 37530
intro 37531
gen 37532
mp 2529 6746 37533
intro 37534
dne 37535
intro 37536
gen 37537
gen 37538
gen 37539
mp 2543 37512 37540
intro 37541
imp 2495 89
all 37543
imp 37544 89
imp 36789 89
all 37546
imp 37547 89
spec 37546 1 6746
imp 2553 36789
imp 2594 36815
all 37551
imp 36908 36841
all 37553
all 37554
spec 2499 127 6746
spec 37555 17 37556
spec 37552 5 37557
spec 37550 1 37558
mp 2472 37559 6746
mp 2495 37549 37560
intro 37561
mp 37548 6746 37562
intro 37563
gen 37564
mp 2474 6746 37565
intro 37566
dne 37567
mp 37545 6746 37568
intro 37569
gen 37570
mp 2477 37403 37571
intro 37572
dne 37573
mp 2517 6746 37574
intro 37575
= 5 5
imp 206 37577
+ 59 17
= 37579 17
imp 37580 89
all 37581
imp 37582 89
imp 37583 89
imp 201 37584
imp 37585 89
imp 891 37586
imp 37587 89
imp 37578 37588
imp 37589 89
spec 2515 5 6746
intro 18806
mp 37578 6746 37592
mp 37587 37593 37464
intro 37594
mp 37590 37591 37595
intro 37596
mp 2517 6746 37597
intro 37598
mp 207 37576 37599
intro 37600
dne 37601
gen 37602
gen 37603
mp 2519 37542 37604
intro 37605
mp 2483 6746 37498
mp 1068 6746 37492
spec 2486 5 6746
mp 2471 6746 36923
intro 37610
dne 37611
mp 2469 37609 37612
intro 37613
mp 2488 37608 37614
intro 37615
intro 37616
mp 2492 37607 37617
intro 37618
intro 37619
gen 37620
gen 37621
gen 37622
gen 37623
mp 2500 37606 37624
intro 37625
spec 983 1 6746
mp 891 37627 6746
imp 36702 89
all 37629
imp 37630 89
imp 36715 89
all 37632
imp 37633 89
subst 2501 5 208 6746 18806
+ 1765 5
= 37636 142
imp 37637 89
all 37638
imp 37639 89
imp 37640 89
imp 5967 37641
imp 37642 89
imp 37643 89
all 37644
spec 961 1 6746
spec 960 17 37646
+ 11348 1
= 37648 278
imp 37649 89
imp 20336 37650
imp 37651 89
imp 37652 89
all 37653
imp 37654 89
imp 37655 89
all 37656
imp 37657 89
+ 1193 1
= 37659 291
imp 37660 89
imp 3681 37661
imp 37662 89
imp 37663 89
all 37664
imp 37665 89
imp 37666 89
all 37667
imp 37668 89
spec 37667 1 6746
imp 1211 37638
imp 37671 89
spec 37653 5 6746
mp 1211 6746 6746
mp 37637 37674 6746
intro 37675
mp 37672 37673 37676
intro 37677
mp 37655 37670 37678
intro 37679
mp 37669 6746 37680
intro 37681
gen 37682
mp 37639 6746 37683
intro 37684
dne 37685
intro 37686
mp 37640 6746 6746
intro 37688
intro 37689
mp 37642 6746 37690
intro 37691
dne 37692
mp 37640 37687 37693
intro 37694
mp 5967 6746 6746
intro 37696
intro 37697
mp 37642 6746 37698
intro 37699
dne 37700
mp 5967 37695 37701
intro 37702
mp 37643 37703 6746
mp 37658 6746 37704
intro 37705
gen 37706
mp 37645 37647 37707
intro 37708
dne 37709
subst 37634 208 5 37635 37710
mp 37631 6746 37711
intro 37712
gen 37713
mp 211 37628 37714
intro 37715
dne 37716
intro 37717
gen 37718
gen 37719
mp 2481 37626 37720
intro 37721
= 51 506
imp 37723 89
all 37724
imp 37725 89
imp 37726 89
imp 504 37727
imp 37728 89
= 51 525
imp 37730 89
all 37731
imp 37732 89
imp 37733 89
imp 523 37734
imp 37735 89
= 51 557
imp 37737 89
all 37738
imp 37739 89
imp 37740 89
imp 555 37741
imp 37742 89
+ 2413 33508
+ 37744 23068
= 37745 25733
imp 37746 89
all 37747
imp 37748 89
imp 37749 89
all 37750
imp 37751 89
+ 33106 33155
+ 37753 23068
= 37754 25688
imp 37755 89
all 37756
imp 37757 89
imp 37758 89
all 37759
imp 37760 89
imp 37761 89
imp 37752 37762
imp 37763 89
imp 37764 89
imp 33145 37765
imp 37766 89
imp 579 37767
imp 37743 37768
imp 548 37769
imp 37736 37770
imp 2390 37771
all 37772
all 37773
all 37774
all 37775
all 37776
imp 37729 2441
imp 37778 89
imp 37779 89
imp 37777 37780
imp 37781 89
imp 37782 89
imp 266 37783
imp 37784 89
imp 37785 89
imp 37729 37786
imp 37787 89
imp 37788 89
all 37789
imp 37790 89
imp 37791 89
all 37792
imp 37793 89
imp 37794 89
all 37795
imp 37796 89
spec 2462 51 6746
s 21760
= 307 37799
imp 37800 89
all 37801
imp 37802 89
* 1 37799
+ 37804 51
= 51 37805
imp 37806 89
all 37807
imp 37808 89
imp 37809 89
imp 37803 37810
imp 37811 89
* 363 51
s 37813
= 403 37814
imp 37815 89
all 37816
imp 37817 89
* 1 37814
+ 37819 142
= 51 37820
imp 37821 89
all 37822
imp 37823 89
imp 37824 89
imp 37818 37825
imp 37826 89
* 549 51
s 37828
= 184 37829
imp 37830 89
all 37831
imp 37832 89
* 1 37829
+ 37834 17
= 51 37835
imp 37836 89
all 37837
imp 37838 89
imp 37839 89
imp 37833 37840
imp 37841 89
imp 579 33134
imp 37842 37843
imp 548 37844
imp 37827 37845
imp 2390 37846
all 37847
all 37848
all 37849
all 37850
all 37851
imp 37812 2441
imp 37853 89
imp 37854 89
imp 37852 37855
imp 37856 89
imp 37857 89
imp 266 37858
imp 37859 89
imp 37860 89
imp 37812 37861
imp 37862 89
imp 37863 89
all 37864
imp 37865 89
imp 37866 89
all 37867
imp 37868 89
spec 37795 51 6746
= 0 541
imp 37871 89
all 37872
imp 37873 89
imp 37874 89
imp 538 37875
imp 37876 89
= 0 572
imp 37878 89
all 37879
imp 37880 89
imp 37881 89
imp 570 37882
imp 37883 89
+ 33118 33069
+ 37885 4557
= 37886 4583
imp 37887 89
all 37888
imp 37889 89
imp 37890 89
all 37891
imp 37892 89
+ 2805 33080
+ 37894 4557
= 37895 4591
imp 37896 89
all 37897
imp 37898 89
imp 37899 89
all 37900
imp 37901 89
imp 37902 89
imp 37893 37903
imp 37904 89
imp 37905 89
imp 4552 37906
imp 37907 89
imp 37884 37908
imp 37842 37909
imp 37877 37910
imp 37827 37911
imp 2390 37912
all 37913
all 37914
all 37915
all 37916
all 37917
imp 31875 89
imp 37812 37919
imp 37920 89
imp 37921 89
imp 37918 37922
imp 37923 89
imp 37924 89
imp 31875 37925
imp 37926 89
imp 37927 89
imp 37812 37928
imp 37929 89
imp 37930 89
all 37931
imp 37932 89
spec 37867 0 6746
= 246 37799
imp 37935 89
all 37936
imp 37937 89
+ 37804 0
= 0 37939
imp 37940 89
all 37941
imp 37942 89
imp 37943 89
imp 37938 37944
imp 37945 89
= 440 37814
imp 37947 89
all 37948
imp 37949 89
+ 37819 127
= 0 37951
imp 37952 89
all 37953
imp 37954 89
imp 37955 89
imp 37950 37956
imp 37957 89
= 7 37829
imp 37959 89
all 37960
imp 37961 89
+ 37834 5
= 0 37963
imp 37964 89
all 37965
imp 37966 89
imp 37967 89
imp 37962 37968
imp 37969 89
imp 37970 33063
imp 37842 37971
imp 37958 37972
imp 37827 37973
imp 2390 37974
all 37975
all 37976
all 37977
all 37978
all 37979
imp 37946 89
imp 37812 37981
imp 37982 89
imp 37983 89
imp 37980 37984
imp 37985 89
imp 37986 89
imp 37946 37987
imp 37988 89
imp 37989 89
imp 37812 37990
imp 37991 89
spec 37931 51 6746
+ 306 0
= 37994 37799
spec 37801 0 6746
= 37994 1
+ 51 51
= 1 37799
= 37799 1
= 1 37998
= 37998 1
s 16459
= 38003 208
refl 38003
law 38005
subst 38004 16459 51 16461 38006
addS 51 0
law 38008
subst 38002 38003 306 38007 38009
refl 37998
law 38011
subst 38001 37998 306 38010 38012
= 37799 208
refl 37799
law 38015
subst 38014 21760 51 21761 38016
subst 38000 306 37998 38013 38017
subst 37999 37799 37998 38018 38016
+ 37998 0
add0 37998
law 38021
= 37994 16744
refl 37994
law 38024
subst 38023 306 37998 38013 38025
subst 37997 38020 37998 38022 38026
subst 37997 37998 37799 38019 38027
mp 37995 37996 38028
intro 38029
mp 37803 6746 38030
* 0 37799
+ 38032 51
= 51 38033
spec 37807 0 6746
= 1 38033
= 38033 1
= 38033 16738
= 38032 1
* 0 37998
spec 49 37998 6746
= 38032 48
refl 38032
law 38043
subst 38042 37799 37998 38018 38044
subst 38039 38040 0 38041 38045
refl 38033
law 38047
subst 38038 38032 0 38046 38048
subst 38037 21626 51 21627 38049
subst 38036 38033 51 38050 38048
mp 38034 38035 38051
intro 38052
mp 37809 38031 38053
intro 38054
mp 37812 6746 38055
= 37998 37799
spec 37936 51 6746
mp 38057 38058 38019
intro 38059
mp 37938 6746 38060
+ 38032 0
= 0 38062
spec 37941 0 6746
= 1 38062
= 38062 1
= 38062 16744
refl 38062
law 38068
subst 38067 38032 0 38046 38069
subst 38066 12172 0 12174 38070
subst 38065 38062 0 38071 38069
mp 38063 38064 38072
intro 38073
mp 37943 38061 38074
intro 38075
mp 37946 6746 38076
= 364 278
imp 38078 89
all 38079
imp 38080 89
spec 196 142 6746
imp 112 12381
imp 13566 38083
spec 28246 0 28247
spec 38084 142 38085
mp 2390 38086 6746
spec 112 142 6746
mp 5162 38087 38088
mp 38081 38082 38089
intro 38090
dne 38091
intro 38092
intro 38093
intro 38094
intro 38095
intro 38096
gen 38097
gen 38098
gen 38099
gen 38100
gen 38101
mp 37980 6746 38102
mp 37946 38056 38076
intro 38104
mp 37983 38103 38105
intro 38106
mp 37986 38077 38107
intro 38108
mp 37989 38056 38109
intro 38110
mp 37992 37993 38111
intro 38112
mp 37933 37934 38113
intro 38114
mp 37869 37870 38115
intro 38116
mp 37797 37798 38117
intro 38118
gen 38119
gen 38120
gen 38121
mp 2467 37722 38122
intro 38123
= 31292 17
imp 38125 89
all 38126
imp 38127 89
imp 38128 206
= 1440 441
imp 2264 2872
imp 38131 89
imp 38132 89
imp 319 38133
imp 38134 89
imp 38135 89
all 38136
imp 38137 89
imp 38138 89
all 38139
imp 38140 89
imp 38141 2092
imp 38142 89
imp 38143 89
imp 38130 38144
imp 38145 89
imp 38146 89
all 38147
imp 38148 89
imp 38149 89
all 38150
imp 38151 89
imp 38152 89
all 38153
imp 38154 89
imp 38155 89
all 38156
imp 38157 89
imp 20256 38158
imp 38159 89
imp 38129 38160
imp 38161 89
imp 38162 89
all 38163
imp 38164 89
all 38165
imp 2385 38166
all 38167
imp 887 206
= 1440 0
imp 871 4236
imp 38171 89
imp 38172 89
imp 319 38173
imp 38174 89
imp 38175 89
all 38176
imp 38177 89
imp 38178 89
all 38179
imp 38180 89
imp 38181 2092
imp 38182 89
imp 38183 89
imp 38170 38184
imp 38185 89
imp 38186 89
all 38187
imp 38188 89
imp 38189 89
all 38190
imp 38191 89
imp 38192 89
all 38193
imp 38194 89
imp 38195 89
all 38196
imp 38197 89
imp 19151 38198
imp 38199 89
imp 38169 38200
imp 38201 89
imp 38202 89
all 38203
imp 38204 89
all 38205
ind 2385
imp 891 758
= 760 0
imp 38181 840
imp 38210 89
imp 38211 89
imp 38209 38212
imp 38213 89
imp 38214 89
all 38215
imp 38216 89
imp 38217 89
all 38218
imp 38219 89
imp 38220 89
all 38221
imp 38222 89
imp 38223 89
all 38224
imp 38225 89
imp 4436 38226
imp 38227 89
imp 38208 38228
imp 38229 89
spec 38203 0 6746
imp 891 38230
spec 863 0 6746
spec 38232 1 38233
mp 891 38234 27097
mp 38230 38231 38235
intro 38236
mp 38205 6746 38237
intro 38238
imp 891 1593
imp 38181 2224
imp 38241 89
imp 38242 89
imp 38209 38243
imp 38244 89
imp 38245 89
all 38246
imp 38247 89
imp 38248 89
all 38249
imp 38250 89
imp 38251 89
all 38252
imp 38253 89
imp 38254 89
all 38255
imp 38256 89
imp 4436 38257
imp 38258 89
imp 38240 38259
imp 38260 89
spec 38203 51 6746
spec 1674 0 6746
subst 38261 0 1 19499 38263
mp 38261 38262 38264
intro 38265
mp 38205 6746 38266
intro 38267
mp 207 38239 38268
intro 38269
dne 38270
gen 38271
mp 38206 38207 38272
spec 213 1 6746
mp 207 38274 6746
= 2317 127
imp 38276 89
all 38277
imp 38278 89
imp 38279 206
= 2128 804
imp 2351 2192
imp 38282 89
imp 38283 89
imp 38281 38284
imp 38285 89
imp 38286 89
all 38287
imp 38288 89
imp 38289 89
all 38290
imp 38291 89
imp 38292 89
all 38293
imp 38294 89
imp 38295 89
all 38296
imp 38297 89
imp 20342 38298
imp 38299 89
imp 38280 38300
imp 38301 89
imp 38302 89
all 38303
imp 38304 89
imp 25995 206
= 1440 539
imp 2140 2092
imp 38308 89
imp 38309 89
imp 38307 38310
imp 38311 89
imp 38312 89
all 38313
imp 38314 89
imp 38315 89
all 38316
imp 38317 89
imp 38318 89
all 38319
imp 38320 89
imp 38321 89
all 38322
imp 38323 89
imp 16893 38324
imp 38325 89
imp 38306 38326
imp 38327 89
imp 38328 89
all 38329
spec 30095 1 6746
= 2001 142
imp 38332 89
all 38333
imp 38334 89
imp 38335 206
= 143 363
imp 38337 89
all 38338
imp 38339 89
= 1829 769
imp 2042 5680
imp 38342 89
imp 38343 89
imp 38341 38344
imp 38345 89
imp 38346 89
all 38347
imp 38348 89
imp 38349 89
all 38350
imp 38351 89
imp 38352 89
all 38353
imp 38354 89
imp 38355 89
all 38356
imp 38357 89
imp 38340 38358
imp 38359 89
imp 38336 38360
imp 38361 89
imp 38362 89
all 38363
imp 38364 89
= 364 271
imp 38366 89
all 38367
imp 38368 89
imp 38369 206
= 2256 432
imp 1865 2295
imp 38372 89
imp 38373 89
imp 38371 38374
imp 38375 89
imp 38376 89
all 38377
imp 38378 89
imp 38379 89
all 38380
imp 38381 89
imp 38382 89
all 38383
imp 38384 89
imp 38385 89
all 38386
imp 38387 89
imp 2579 38388
imp 38389 89
imp 38370 38390
imp 38391 89
imp 38392 89
all 38393
imp 12377 206
= 1440 288
imp 13596 2092
imp 38397 89
imp 38398 89
imp 38396 38399
imp 38400 89
imp 38401 89
all 38402
imp 38403 89
imp 38404 89
all 38405
imp 38406 89
imp 38407 89
all 38408
imp 38409 89
imp 38410 89
all 38411
imp 38412 89
imp 20328 38413
imp 38414 89
imp 38395 38415
imp 38416 89
imp 38417 89
all 38418
imp 38419 89
spec 38420 6 6746
imp 5807 206
imp 5849 16967
imp 38423 89
imp 38424 89
imp 5814 38425
imp 38426 89
imp 38427 89
all 38428
imp 38429 89
imp 38430 89
all 38431
imp 38432 89
imp 38433 89
all 38434
imp 38435 89
imp 38436 89
all 38437
imp 38438 89
imp 5812 38439
imp 38440 89
imp 38422 38441
imp 38442 89
imp 38443 89
all 38444
imp 38445 89
imp 38335 231
imp 1896 2049
imp 38448 89
imp 38449 89
imp 2042 38450
imp 38451 89
imp 38452 89
imp 38341 38453
imp 38454 89
imp 38455 89
all 38456
imp 38457 89
imp 38458 89
all 38459
imp 38460 89
imp 38461 89
all 38462
imp 38463 89
imp 38464 89
all 38465
imp 38466 89
imp 38340 38467
imp 38468 89
imp 38447 38469
imp 38470 89
spec 38444 8 6746
= 5803 5
imp 38473 89
all 38474
imp 38475 89
= 18 0
imp 38476 38477
= 8 441
imp 38479 89
all 38480
imp 38481 89
= 760 289
* 59 17626
= 38484 17
imp 38485 89
imp 468 38486
imp 38487 89
imp 38488 89
imp 831 38489
imp 38490 89
imp 38491 89
imp 5849 38492
imp 38493 89
imp 38494 89
imp 38483 38495
imp 38496 89
imp 38497 89
all 38498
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
imp 38482 38509
imp 38510 89
imp 38478 38511
imp 38512 89
subst 10354 127 183 6746 10356
= 639 142
imp 38515 89
all 38516
imp 38517 89
imp 38518 296
= 143 291
imp 38520 89
all 38521
imp 38522 89
= 1829 288
imp 1896 474
imp 38525 89
imp 38526 89
imp 13596 38527
imp 38528 89
imp 38529 89
imp 38524 38530
imp 38531 89
imp 38532 89
all 38533
imp 38534 89
imp 38535 89
all 38536
imp 38537 89
imp 38538 89
all 38539
imp 38540 89
imp 38541 89
all 38542
imp 38543 89
imp 38523 38544
imp 38545 89
imp 38519 38546
imp 38547 89
= 639 402
imp 38549 89
all 38550
imp 38551 89
imp 38552 206
= 403 291
imp 38554 89
all 38555
imp 38556 89
= 1936 288
imp 13596 1979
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
= 5803 402
imp 38580 89
all 38581
imp 38582 89
imp 38583 19148
= 403 441
imp 38585 89
all 38586
imp 38587 89
= 1936 289
* 59 5595
= 38590 17
imp 38591 89
imp 468 38592
imp 38593 89
imp 38594 89
imp 1972 38595
imp 38596 89
imp 38597 89
imp 5849 38598
imp 38599 89
imp 38600 89
imp 38589 38601
imp 38602 89
imp 38603 89
all 38604
imp 38605 89
imp 38606 89
all 38607
imp 38608 89
imp 38609 89
all 38610
imp 38611 89
imp 38612 89
all 38613
imp 38614 89
imp 38588 38615
imp 38616 89
imp 38584 38617
imp 38618 89
imp 38579 38619
imp 38548 38620
= 1503 278
imp 38622 89
all 38623
imp 38624 89
imp 38625 1823
= 5666 539
imp 38627 89
all 38628
imp 38629 89
= 5813 640
imp 5873 1902
imp 38632 89
imp 38633 89
imp 1550 38634
imp 38635 89
imp 38636 89
imp 38631 38637
imp 38638 89
imp 38639 89
all 38640
imp 38641 89
imp 38642 89
all 38643
imp 38644 89
imp 38645 89
all 38646
imp 38647 89
imp 38648 89
all 38649
imp 38650 89
imp 38630 38651
imp 38652 89
imp 38626 38653
imp 38654 89
= 1503 363
imp 38656 89
all 38657
imp 38658 89
imp 38659 206
+ 769 127
= 38661 640
imp 7090 89
imp 2014 38663
imp 38664 89
imp 38665 89
imp 319 38666
imp 38667 89
imp 38668 89
all 38669
imp 38670 89
imp 38671 89
all 38672
imp 38673 89
imp 38674 1976
imp 38675 89
imp 38676 89
imp 1550 38677
imp 38678 89
imp 38679 89
imp 38662 38680
imp 38681 89
imp 38682 89
all 38683
imp 38684 89
imp 38685 89
all 38686
imp 38687 89
imp 38688 89
all 38689
imp 38690 89
imp 38691 89
all 38692
imp 38693 89
imp 17631 38694
imp 38695 89
imp 38660 38696
imp 38697 89
= 4625 363
imp 38699 89
all 38700
imp 38701 89
imp 38702 231
= 364 804
imp 38704 89
all 38705
imp 38706 89
= 38661 641
imp 38674 2049
imp 38709 89
imp 38710 89
imp 4671 38711
imp 38712 89
imp 38713 89
imp 38708 38714
imp 38715 89
imp 38716 89
all 38717
imp 38718 89
imp 38719 89
all 38720
imp 38721 89
imp 38722 89
all 38723
imp 38724 89
imp 38725 89
all 38726
imp 38727 89
imp 38707 38728
imp 38729 89
imp 38703 38730
imp 38731 89
imp 38698 38732
imp 38655 38733
all 38734
= 2746 271
imp 38736 89
all 38737
imp 38738 89
imp 38739 206
= 2256 1442
imp 3927 2295
imp 38742 89
imp 38743 89
imp 38741 38744
imp 38745 89
imp 38746 89
all 38747
imp 38748 89
imp 38749 89
all 38750
imp 38751 89
imp 38752 89
all 38753
imp 38754 89
imp 38755 89
all 38756
imp 38757 89
imp 4376 38758
imp 38759 89
imp 38740 38760
imp 38761 89
= 11523 271
imp 38763 89
all 38764
imp 38765 89
imp 38766 231
= 440 769
imp 38768 89
all 38769
imp 38770 89
= 2256 1838
imp 11547 2354
imp 38773 89
imp 38774 89
imp 38772 38775
imp 38776 89
imp 38777 89
all 38778
imp 38779 89
imp 38780 89
all 38781
imp 38782 89
imp 38783 89
all 38784
imp 38785 89
imp 38786 89
all 38787
imp 38788 89
imp 38771 38789
imp 38790 89
imp 38767 38791
imp 38792 89
imp 38762 38793
imp 13734 38794
all 38795
all 38796
spec 2380 142 6746
spec 38797 17 38798
spec 38735 5 38799
spec 38621 1 38800
mp 29078 38801 6746
mp 38392 38802 6746
subst 38513 183 127 38514 38803
mp 38471 38472 38804
intro 38805
mp 38446 6746 38806
intro 38807
gen 38808
mp 38394 38421 38809
intro 38810
dne 38811
mp 38365 6746 38812
intro 38813
gen 38814
mp 38330 38331 38815
intro 38816
dne 38817
mp 38305 6746 38818
intro 38819
gen 38820
mp 211 38275 38821
intro 38822
dne 38823
mp 38165 6746 38824
intro 38825
+ 343 1
= 38827 5
imp 38828 89
all 38829
imp 38830 89
imp 38831 1593
= 8 183
imp 38833 89
all 38834
imp 38835 89
= 760 363
imp 30807 359
all 38838
all 38839
imp 38840 4902
imp 38841 89
imp 38842 89
imp 319 38843
imp 38844 89
imp 38845 89
all 38846
imp 38847 89
imp 38848 89
all 38849
imp 38850 89
imp 38851 2224
imp 38852 89
imp 38853 89
imp 38837 38854
imp 38855 89
imp 38856 89
all 38857
imp 38858 89
imp 38859 89
all 38860
imp 38861 89
imp 38862 89
all 38863
imp 38864 89
imp 38865 89
all 38866
imp 38867 89
imp 38836 38868
imp 38869 89
imp 38832 38870
imp 38871 89
spec 38163 51 6746
= 31292 5
imp 38874 89
all 38875
imp 38876 89
imp 38877 1593
= 8 271
imp 38879 89
all 38880
imp 38881 89
= 760 441
imp 38141 2224
imp 38884 89
imp 38885 89
imp 38883 38886
imp 38887 89
imp 38888 89
all 38889
imp 38890 89
imp 38891 89
all 38892
imp 38893 89
imp 38894 89
all 38895
imp 38896 89
imp 38897 89
all 38898
imp 38899 89
imp 38882 38900
imp 38901 89
imp 38878 38902
imp 38903 89
spec 1674 6 6746
subst 38904 0 1 19499 38905
mp 38872 38873 38906
intro 38907
mp 38165 6746 38908
intro 38909
mp 207 38826 38910
intro 38911
dne 38912
gen 38913
intro 38914
gen 38915
mp 38168 38273 38916
mp 2386 38124 38917
intro 38918
imp 2122 89
imp 22276 89
imp 20389 89
imp 25222 25999
imp 1260 38923
spec 225 17 6746
spec 38924 127 38925
imp 12371 89
= 8 278
imp 38928 89
all 38929
imp 38930 89
imp 38927 38931
spec 1678 127 6746
spec 38932 17 38933
mp 38920 38934 6746
mp 2127 38926 38935
subst 2482 17 127 6746 11046
mp 22276 6746 38937
intro 38938
mp 38922 38936 38939
imp 2005 38477
imp 1972 38489
imp 38942 89
imp 38943 89
imp 2042 38944
imp 38945 89
imp 38946 89
imp 2007 38947
imp 38948 89
imp 38949 89
all 38950
imp 38951 89
imp 38952 89
all 38953
imp 38954 89
imp 38955 89
all 38956
imp 38957 89
imp 38958 89
all 38959
imp 38960 89
imp 1192 38961
imp 38962 89
imp 38941 38963
imp 38964 89
imp 1930 1823
imp 1972 1902
imp 38967 89
imp 38968 89
imp 1865 38969
imp 38970 89
imp 38971 89
imp 1937 38972
imp 38973 89
imp 38974 89
all 38975
imp 38976 89
imp 38977 89
all 38978
imp 38979 89
imp 38980 89
all 38981
imp 38982 89
imp 38983 89
all 38984
imp 38985 89
imp 1935 38986
imp 38987 89
imp 38966 38988
imp 38989 89
imp 1822 296
imp 1865 38527
imp 38992 89
imp 38993 89
imp 1830 38994
imp 38995 89
imp 38996 89
all 38997
imp 38998 89
imp 38999 89
all 39000
imp 39001 89
imp 39002 89
all 39003
imp 39004 89
imp 39005 89
all 39006
imp 39007 89
imp 1828 39008
imp 39009 89
imp 38991 39010
imp 39011 89
+ 402 5
= 39013 278
imp 30436 5390
imp 5873 13602
imp 39016 89
imp 39017 89
imp 13596 39018
imp 39019 89
imp 39020 89
imp 30442 39021
imp 39022 89
imp 39023 89
all 39024
imp 39025 89
imp 39026 89
all 39027
imp 39028 89
imp 39029 89
all 39030
imp 39031 89
imp 39032 89
all 39033
imp 39034 89
imp 30441 39035
imp 39036 89
imp 39015 39037
imp 39038 89
= 639 363
imp 39040 89
all 39041
imp 39042 89
imp 39043 206
= 38661 288
imp 13596 38677
imp 39046 89
imp 39047 89
imp 39045 39048
imp 39049 89
imp 39050 89
all 39051
imp 39052 89
imp 39053 89
all 39054
imp 39055 89
imp 39056 89
all 39057
imp 39058 89
imp 39059 89
all 39060
imp 39061 89
imp 16953 39062
imp 39063 89
imp 39044 39064
imp 39065 89
= 5803 363
imp 39067 89
all 39068
imp 39069 89
imp 39070 26744
= 38661 289
+ 539 142
* 59 39073
= 39074 17
imp 39075 89
imp 468 39076
imp 39077 89
imp 39078 89
imp 38674 39079
imp 39080 89
imp 39081 89
imp 5849 39082
imp 39083 89
imp 39084 89
imp 39072 39085
imp 39086 89
imp 39087 89
all 39088
imp 39089 89
imp 39090 89
all 39091
imp 39092 89
imp 39093 89
all 39094
imp 39095 89
imp 39096 89
all 39097
imp 39098 89
imp 12693 39099
imp 39100 89
imp 39071 39101
imp 39102 89
imp 39066 39103
imp 39039 39104
imp 39014 39105
+ 363 17
= 39107 291
imp 1507 1823
imp 431 1902
imp 39110 89
imp 39111 89
imp 1550 39112
imp 39113 89
imp 39114 89
imp 1514 39115
imp 39116 89
imp 39117 89
all 39118
imp 39119 89
imp 39120 89
all 39121
imp 39122 89
imp 39123 89
all 39124
imp 39125 89
imp 39126 89
all 39127
imp 39128 89
imp 1513 39129
imp 39130 89
imp 39109 39131
imp 39132 89
= 1503 441
imp 39134 89
all 39135
imp 39136 89
imp 39137 206
+ 289 127
= 39139 640
imp 7471 89
imp 5821 39141
imp 39142 89
imp 39143 89
imp 319 39144
imp 39145 89
imp 39146 89
all 39147
imp 39148 89
imp 39149 89
all 39150
imp 39151 89
imp 39152 1976
imp 39153 89
imp 39154 89
imp 1550 39155
imp 39156 89
imp 39157 89
imp 39140 39158
imp 39159 89
imp 39160 89
all 39161
imp 39162 89
imp 39163 89
all 39164
imp 39165 89
imp 39166 89
all 39167
imp 39168 89
imp 39169 89
all 39170
imp 39171 89
imp 17017 39172
imp 39173 89
imp 39138 39174
imp 39175 89
= 4625 441
imp 39177 89
all 39178
imp 39179 89
imp 39180 231
= 639 804
imp 39182 89
all 39183
imp 39184 89
= 39139 641
imp 39152 2049
imp 39187 89
imp 39188 89
imp 4671 39189
imp 39190 89
imp 39191 89
imp 39186 39192
imp 39193 89
imp 39194 89
all 39195
imp 39196 89
imp 39197 89
all 39198
imp 39199 89
imp 39200 89
all 39201
imp 39202 89
imp 39203 89
all 39204
imp 39205 89
imp 39185 39206
imp 39207 89
imp 39181 39208
imp 39209 89
imp 39176 39210
imp 39133 39211
imp 39108 39212
all 39213
+ 441 17
= 39215 539
imp 3885 1823
imp 3951 1902
imp 39218 89
imp 39219 89
imp 3927 39220
imp 39221 89
imp 39222 89
imp 3893 39223
imp 39224 89
imp 39225 89
all 39226
imp 39227 89
imp 39228 89
all 39229
imp 39230 89
imp 39231 89
all 39232
imp 39233 89
imp 39234 89
all 39235
imp 39236 89
imp 3891 39237
imp 39238 89
imp 39217 39239
imp 39240 89
= 2746 804
imp 39242 89
all 39243
imp 39244 89
imp 39245 206
= 4635 1442
imp 4695 1976
imp 39248 89
imp 39249 89
imp 3927 39250
imp 39251 89
imp 39252 89
imp 39247 39253
imp 39254 89
imp 39255 89
all 39256
imp 39257 89
imp 39258 89
all 39259
imp 39260 89
imp 39261 89
all 39262
imp 39263 89
imp 39264 89
all 39265
imp 39266 89
imp 17085 39267
imp 39268 89
imp 39246 39269
imp 39270 89
imp 11527 231
imp 4695 2049
imp 39273 89
imp 39274 89
imp 11547 39275
imp 39276 89
imp 39277 89
imp 11533 39278
imp 39279 89
imp 39280 89
all 39281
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
imp 11532 39292
imp 39293 89
imp 39272 39294
imp 39295 89
imp 39271 39296
imp 39241 39297
imp 39216 39298
all 39299
all 39300
= 1817 432
= 290 142
imp 39303 89
all 39304
imp 39305 89
imp 39306 1823
= 143 288
imp 39308 89
all 39309
imp 39310 89
= 1829 304
imp 393 1905
imp 39313 89
imp 39314 89
imp 39312 39315
imp 39316 89
imp 39317 89
all 39318
imp 39319 89
imp 39320 89
all 39321
imp 39322 89
imp 39323 89
all 39324
imp 39325 89
imp 39326 89
all 39327
imp 39328 89
imp 39311 39329
imp 39330 89
imp 39307 39331
imp 39332 89
= 290 402
imp 39334 89
all 39335
imp 39336 89
imp 39337 206
= 1936 304
imp 393 1979
imp 39340 89
imp 39341 89
imp 39339 39342
imp 39343 89
imp 39344 89
all 39345
imp 39346 89
imp 39347 89
all 39348
imp 39349 89
imp 39350 89
all 39351
imp 39352 89
imp 39353 89
all 39354
imp 39355 89
imp 4538 39356
imp 39357 89
imp 39338 39358
imp 39359 89
= 11754 402
imp 39361 89
all 39362
imp 39363 89
imp 39364 231
= 403 289
imp 39366 89
all 39367
imp 39368 89
= 1936 404
imp 11779 2052
imp 39371 89
imp 39372 89
imp 39370 39373
imp 39374 89
imp 39375 89
all 39376
imp 39377 89
imp 39378 89
all 39379
imp 39380 89
imp 39381 89
all 39382
imp 39383 89
imp 39384 89
all 39385
imp 39386 89
imp 39369 39387
imp 39388 89
imp 39365 39389
imp 39390 89
imp 39360 39391
imp 39333 39392
imp 39302 39393
all 39394
all 39395
all 39396
spec 2080 142 6746
spec 39397 127 39398
spec 39301 1 39399
spec 39214 17 39400
spec 39106 5 39401
mp 2252 39402 6746
mp 39012 39403 6746
mp 38990 39404 6746
mp 38965 6746 39405
intro 39406
gen 39407
mp 2254 38940 39408
intro 39409
dne 39410
mp 2375 6746 39411
intro 39412
imp 2005 206
imp 2042 1979
imp 39415 89
imp 39416 89
imp 2007 39417
imp 39418 89
imp 39419 89
all 39420
imp 39421 89
imp 39422 89
all 39423
imp 39424 89
imp 39425 89
all 39426
imp 39427 89
imp 39428 89
all 39429
imp 39430 89
imp 1192 39431
imp 39432 89
imp 39414 39433
imp 39434 89
= 1 18
= 13 51
imp 28948 1593
imp 2164 1650
imp 39439 89
imp 39440 89
imp 1476 39441
imp 39442 89
imp 39443 89
imp 28950 39444
imp 39445 89
imp 39446 89
all 39447
imp 39448 89
imp 39449 89
all 39450
imp 39451 89
imp 39452 89
all 39453
imp 39454 89
imp 39455 89
all 39456
imp 39457 89
imp 20230 39458
imp 39459 89
imp 39438 39460
imp 39461 89
imp 28999 296
imp 2140 38527
imp 39464 89
imp 39465 89
imp 29001 39466
imp 39467 89
imp 39468 89
all 39469
imp 39470 89
imp 39471 89
all 39472
imp 39473 89
imp 39474 89
all 39475
imp 39476 89
imp 39477 89
all 39478
imp 39479 89
imp 26173 39480
imp 39481 89
imp 39463 39482
imp 39483 89
imp 29044 2596
imp 39484 39485
imp 38081 1823
= 5813 432
imp 1865 38634
imp 39489 89
imp 39490 89
imp 39488 39491
imp 39492 89
imp 39493 89
all 39494
imp 39495 89
imp 39496 89
all 39497
imp 39498 89
imp 39499 89
all 39500
imp 39501 89
imp 39502 89
all 39503
imp 39504 89
imp 26183 39505
imp 39506 89
imp 39487 39507
imp 39508 89
imp 38081 206
imp 1865 16967
imp 39511 89
imp 39512 89
imp 39488 39513
imp 39514 89
imp 39515 89
all 39516
imp 39517 89
imp 39518 89
all 39519
imp 39520 89
imp 39521 89
all 39522
imp 39523 89
imp 39524 89
all 39525
imp 39526 89
imp 26183 39527
imp 39528 89
imp 39510 39529
imp 39530 89
imp 39531 119
imp 39509 39532
all 39533
= 639 127
imp 39535 89
all 39536
imp 39537 89
imp 39538 1823
= 128 291
imp 39540 89
all 39541
imp 39542 89
= 2128 288
imp 13596 2167
imp 39545 89
imp 39546 89
imp 39544 39547
imp 39548 89
imp 39549 89
all 39550
imp 39551 89
imp 39552 89
all 39553
imp 39554 89
imp 39555 89
all 39556
imp 39557 89
imp 39558 89
all 39559
imp 39560 89
imp 39543 39561
imp 39562 89
imp 39539 39563
imp 39564 89
imp 39538 206
imp 13596 2192
imp 39567 89
imp 39568 89
imp 39544 39569
imp 39570 89
imp 39571 89
all 39572
imp 39573 89
imp 39574 89
all 39575
imp 39576 89
imp 39577 89
all 39578
imp 39579 89
imp 39580 89
all 39581
imp 39582 89
imp 39543 39583
imp 39584 89
imp 39566 39585
imp 39586 89
imp 39587 119
imp 39565 39588
all 39589
all 39590
spec 2218 17 6746
spec 39591 17 39592
spec 39534 5 39593
spec 39486 51 39594
imp 2548 296
= 1829 142
imp 1620 38527
imp 39598 89
imp 39599 89
imp 39597 39600
imp 39601 89
imp 39602 89
all 39603
imp 39604 89
imp 39605 89
all 39606
imp 39607 89
imp 39608 89
all 39609
imp 39610 89
imp 39611 89
all 39612
imp 39613 89
imp 1260 39614
imp 39615 89
imp 39596 39616
imp 39617 89
subst 39618 127 17 6746 6746
mp 28971 39595 39619
spec 2245 17 6746
mp 39462 39620 39621
subst 2501 5 51 39622 18806
= 246 51
imp 2000 206
imp 1930 39625
imp 38417 206
imp 12377 39627
all 39628
spec 2117 127 6746
spec 39629 183 39630
spec 39626 1 39631
subst 10354 127 17 6746 10356
spec 107 183 6746
subst 20336 17 127 39633 39634
mp 2250 39632 39635
mp 2316 39636 6746
subst 5555 1 0 39637 11420
subst 39624 0 1 39638 16461
subst 39437 51 5 39623 39639
subst 39436 8 51 39640 13304
imp 20336 1593
= 1936 142
imp 1972 1650
imp 39644 89
imp 39645 89
imp 1620 39646
imp 39647 89
imp 39648 89
imp 39643 39649
imp 39650 89
imp 39651 89
all 39652
imp 39653 89
imp 39654 89
all 39655
imp 39656 89
imp 39657 89
all 39658
imp 39659 89
imp 39660 89
all 39661
imp 39662 89
imp 25999 39663
imp 39664 89
imp 39642 39665
imp 39666 89
= 271 208
refl 183
law 39669
subst 39668 17 127 39633 39670
spec 2245 183 6746
subst 39667 183 271 39671 39672
subst 39435 51 8 39641 39673
mp 2375 6746 39674
intro 39675
mp 38921 39413 39676
intro 39677
dne 39678
mp 2375 6746 39679
intro 39680
= 13 0
imp 1822 206
imp 1865 5680
imp 39684 89
imp 39685 89
imp 1830 39686
imp 39687 89
imp 39688 89
all 39689
imp 39690 89
imp 39691 89
all 39692
imp 39693 89
imp 39694 89
all 39695
imp 39696 89
imp 39697 89
all 39698
imp 39699 89
imp 1828 39700
imp 39701 89
imp 39683 39702
imp 39703 89
imp 39704 206
imp 1822 39705
spec 39629 17 39630
spec 39706 5 39707
mp 2122 39708 6746
mp 2188 39709 6746
subst 2501 5 0 39710 18806
= 2 0
imp 1260 12371
imp 1822 39713
spec 12384 17 12385
spec 39714 183 39715
mp 2122 39716 6746
mp 16855 39717 19305
mp 2250 39632 39718
mp 2316 39719 6746
subst 5555 1 0 39720 11420
subst 39712 0 1 39721 12174
subst 39682 0 5 39711 39722
subst 39436 8 0 39723 13304
imp 12367 758
= 8 363
imp 39726 89
all 39727
imp 39728 89
= 760 769
imp 2042 840
imp 39731 89
imp 39732 89
imp 39730 39733
imp 39734 89
imp 39735 89
all 39736
imp 39737 89
imp 39738 89
all 39739
imp 39740 89
imp 39741 89
all 39742
imp 39743 89
imp 39744 89
all 39745
imp 39746 89
imp 39729 39747
imp 39748 89
imp 39725 39749
imp 39750 89
imp 12367 39751
spec 863 271 6746
spec 39752 183 39753
= 2001 6
imp 39755 89
all 39756
imp 39757 89
imp 12371 39758
spec 190 271 6746
spec 39759 17 39760
mp 2122 39761 6746
mp 2321 39754 39762
subst 39435 0 8 39724 39763
mp 2375 6746 39764
intro 39765
mp 38920 39681 39766
intro 39767
dne 39768
intro 39769
intro 39770
gen 39771
gen 39772
gen 39773
gen 39774
mp 2381 38919 39775
intro 39776
spec 1438 1 6746
* 52 51
= 39779 1
= 16746 5
= 18514 17
= 1645 5
imp 39783 39462
imp 1703 39784
imp 1799 39785
imp 1799 39786
imp 39782 39787
= 26281 127
imp 28999 1593
imp 1896 1650
imp 39791 89
imp 39792 89
imp 2140 39793
imp 39794 89
imp 39795 89
imp 29001 39796
imp 39797 89
imp 39798 89
all 39799
imp 39800 89
imp 39801 89
all 39802
imp 39803 89
imp 39804 89
all 39805
imp 39806 89
imp 39807 89
all 39808
imp 39809 89
imp 26173 39810
imp 39811 89
imp 39790 39812
imp 39813 89
imp 1646 39814
imp 1703 39815
imp 5641 39816
imp 18480 39817
imp 39789 39818
all 39819
= 26408 142
imp 38081 1593
imp 5873 1650
imp 39823 89
imp 39824 89
imp 1865 39825
imp 39826 89
imp 39827 89
imp 39488 39828
imp 39829 89
imp 39830 89
all 39831
imp 39832 89
imp 39833 89
all 39834
imp 39835 89
imp 39836 89
all 39837
imp 39838 89
imp 39839 89
all 39840
imp 39841 89
imp 26183 39842
imp 39843 89
imp 39822 39844
imp 39845 89
imp 1646 39846
imp 1703 39847
imp 831 39848
imp 1620 39849
imp 39821 39850
all 39851
all 39852
= 639 291
imp 39854 89
all 39855
imp 39856 89
imp 39857 1593
= 303 288
imp 431 1650
imp 39860 89
imp 39861 89
imp 13596 39862
imp 39863 89
imp 39864 89
imp 39859 39865
imp 39866 89
imp 39867 89
all 39868
imp 39869 89
imp 39870 89
all 39871
imp 39872 89
imp 39873 89
all 39874
imp 39875 89
imp 39876 89
all 39877
imp 39878 89
imp 26917 39879
imp 39880 89
imp 39858 39881
imp 39882 89
imp 1646 39883
imp 468 39884
imp 1500 39885
imp 796 39886
imp 4138 39887
all 39888
all 39889
all 39890
imp 17323 1508
= 3892 640
imp 1550 30327
imp 39894 89
imp 39895 89
imp 39893 39896
imp 39897 89
imp 39898 89
all 39899
imp 39900 89
imp 39901 89
all 39902
imp 39903 89
imp 39904 89
all 39905
imp 39906 89
imp 39907 89
all 39908
imp 39909 89
imp 26927 39910
imp 39911 89
imp 39892 39912
imp 39913 89
imp 1502 39914
imp 468 39915
imp 2164 39916
imp 1476 39917
imp 28950 39918
all 39919
all 39920
all 39921
all 39922
imp 31886 1508
imp 3927 1559
imp 39925 89
imp 39926 89
imp 31892 39927
imp 39928 89
imp 39929 89
all 39930
imp 39931 89
imp 39932 89
all 39933
imp 39934 89
imp 39935 89
all 39936
imp 39937 89
imp 39938 89
all 39939
imp 39940 89
imp 31891 39941
imp 39942 89
imp 39924 39943
imp 39944 89
imp 1502 39945
imp 468 39946
imp 1500 39947
imp 2140 39948
imp 38307 39949
all 39950
all 39951
all 39952
all 39953
all 39954
spec 1591 5 6746
spec 39955 5 39956
spec 39923 51 39957
spec 39891 0 39958
spec 39853 1 39959
spec 39820 1 39960
spec 39788 51 39961
mp 39781 39962 18787
mp 1394 39963 6746
mp 1394 39964 6746
mp 883 39965 6746
* 18955 51
= 39967 1
= 39967 52
refl 39779
law 39970
subst 39969 52 1 18973 39971
subst 39968 52 1 18973 39972
mp 39780 39966 39973
mp 28944 6746 39974
intro 39975
gen 39976
mp 1437 39778 39977
intro 39978
dne 39979
gen 39980
mp 2246 39777 39981
intro 39982
= 69 208
imp 39984 89
all 39985
spec 213 59 6746
= 0 59
spec 12741 59 12742
= 246 163
imp 39990 89
all 39991
imp 39992 89
imp 891 39993
imp 1123 39994
spec 898 5 6746
spec 39995 1 39996
imp 17385 891
spec 2083 291 6746
spec 39998 5 39999
mp 2164 40000 6746
mp 887 39997 40001
imp 18125 891
spec 2083 127 6746
spec 40003 1 40004
mp 468 40005 6746
mp 891 40002 40006
mp 895 39989 40007
= 1 69
refl 59
law 40010
subst 40009 59 0 6746 40011
mp 39988 40008 40012
intro 40013
mp 100 39987 40014
= 291 278
* 291 208
* 278 208
= 40017 40018
* 539 208
= 40020 40017
= 539 291
imp 40021 40022
* 432 208
= 40024 236
= 432 5
imp 40025 40026
all 40027
spec 244 291 6746
spec 40028 278 40029
spec 40023 1 40030
= 17055 4948
= 21204 1
* 69 278
* 994 291
= 40035 1
* 5 5473
* 291 994
= 1 40038
= 40038 1
* 278 17610
* 291 5483
= 40042 1
* 5 17290
* 17 17462
= 40045 70
spec 22130 17 22131
refl 40044
law 40048
subst 40046 17290 5473 40047 40049
* 22182 17
= 21124 21144
spec 20008 278 20009
spec 40052 17 40053
* 4096 17
* 17301 127
= 40056 17579
refl 40055
law 40058
subst 40057 4096 22182 22212 40059
= 1 40056
= 19838 21041
all 21100
spec 86 278 6746
spec 40063 5 40064
spec 40062 17 40065
subst 40061 40055 40041 40066 40059
subst 40043 40055 40051 40060 40067
subst 40043 40051 40044 40054 40068
subst 40043 40044 40037 40050 40069
= 40038 4948
refl 20185
law 40072
subst 40071 69 17610 19397 40073
subst 40040 40041 40037 40070 40074
subst 40039 20185 40037 40075 40073
* 17610 278
spec 21200 278 21201
= 40035 21082
refl 40034
law 40080
subst 40079 69 17610 19397 40081
subst 40036 40077 40037 40078 40082
subst 40036 40037 20185 40076 40083
= 1 40035
= 639 1840
imp 40086 89
all 40087
imp 40088 89
+ 1845 291
= 17 40090
imp 40091 89
all 40092
imp 40093 89
imp 40094 89
imp 40089 40095
imp 40096 89
imp 40097 89
imp 1837 40098
imp 40099 89
imp 40100 89
imp 319 40101
imp 40102 89
imp 40103 89
all 40104
imp 40105 89
imp 40106 89
all 40107
imp 40108 89
= 39073 432
imp 14689 17753
imp 14721 17761
imp 40112 89
imp 40113 89
imp 393 40114
imp 40115 89
imp 40116 89
imp 14697 40117
imp 40118 89
imp 40119 89
all 40120
imp 40121 89
imp 40122 89
all 40123
imp 40124 89
imp 40125 89
all 40126
imp 40127 89
imp 40128 89
all 40129
imp 40130 89
imp 14695 40131
imp 40132 89
imp 40111 40133
imp 40134 89
imp 14922 17806
imp 14954 17814
imp 40137 89
imp 40138 89
imp 5026 40139
imp 40140 89
imp 40141 89
imp 14930 40142
imp 40143 89
imp 40144 89
all 40145
imp 40146 89
imp 40147 89
all 40148
imp 40149 89
imp 40150 89
all 40151
imp 40152 89
imp 40153 89
all 40154
imp 40155 89
imp 14928 40156
imp 40157 89
imp 40136 40158
imp 40159 89
+ 432 278
= 40161 288
imp 401 33483
imp 40163 89
imp 40164 89
imp 319 40165
imp 40166 89
imp 40167 89
all 40168
imp 40169 89
imp 40170 89
all 40171
imp 40172 89
* 900 291
= 40174 142
imp 17268 40175
imp 40109 40176
imp 40173 40177
imp 40162 40178
imp 40160 40179
imp 15210 17852
imp 15242 17864
imp 40182 89
imp 40183 89
imp 3380 40184
imp 40185 89
imp 40186 89
imp 15218 40187
imp 40188 89
imp 40189 89
all 40190
imp 40191 89
imp 40192 89
all 40193
imp 40194 89
imp 40195 89
all 40196
imp 40197 89
imp 40198 89
all 40199
imp 40200 89
imp 15216 40201
imp 40202 89
imp 40181 40203
imp 40204 89
+ 288 291
= 40206 640
= 2746 1525
imp 40208 89
all 40209
imp 40210 89
+ 1530 432
= 17 40212
imp 40213 89
all 40214
imp 40215 89
imp 40216 89
imp 40211 40217
imp 40218 89
imp 40219 89
imp 1521 40220
imp 40221 89
imp 40222 89
imp 319 40223
imp 40224 89
imp 40225 89
all 40226
imp 40227 89
imp 40228 89
all 40229
imp 40230 89
= 13597 278
imp 17745 40232
imp 431 40233
imp 40231 40234
imp 40207 40235
imp 40205 40236
all 40237
= 432 0
imp 15450 40239
* 59 304
= 40241 17
imp 40242 89
imp 468 40243
imp 40244 89
imp 40245 89
imp 15482 40246
imp 40247 89
imp 40248 89
imp 3059 40249
imp 40250 89
imp 40251 89
imp 15458 40252
imp 40253 89
imp 40254 89
all 40255
imp 40256 89
imp 40257 89
all 40258
imp 40259 89
imp 40260 89
all 40261
imp 40262 89
imp 40263 89
all 40264
imp 40265 89
imp 15456 40266
imp 40267 89
imp 40240 40268
imp 40269 89
+ 640 539
= 40271 1442
imp 17385 1552
imp 3951 40273
imp 3927 40274
imp 40272 40275
imp 40270 40276
all 40277
all 40278
= 288 0
imp 31457 40280
* 59 1522
= 40282 17
imp 40283 89
imp 468 40284
imp 40285 89
imp 40286 89
imp 17932 40287
imp 40288 89
imp 40289 89
imp 3752 40290
imp 40291 89
imp 40292 89
imp 31463 40293
imp 40294 89
imp 40295 89
all 40296
imp 40297 89
imp 40298 89
all 40299
imp 40300 89
imp 40301 89
all 40302
imp 40303 89
imp 40304 89
all 40305
imp 40306 89
imp 31462 40307
imp 40308 89
imp 40281 40309
imp 40310 89
imp 468 17757
imp 14721 40312
imp 393 40313
imp 14697 40314
imp 40311 40315
all 40316
all 40317
all 40318
imp 31555 1508
imp 31587 1556
imp 40321 89
imp 40322 89
imp 13079 40323
imp 40324 89
imp 40325 89
imp 31563 40326
imp 40327 89
imp 40328 89
all 40329
imp 40330 89
imp 40331 89
all 40332
imp 40333 89
imp 40334 89
all 40335
imp 40336 89
imp 40337 89
all 40338
imp 40339 89
imp 31561 40340
imp 40341 89
imp 40320 40342
imp 40343 89
imp 14954 1805
imp 5026 40345
imp 14930 40346
imp 40344 40347
all 40348
all 40349
all 40350
all 40351
imp 14822 1508
imp 14861 1559
imp 40354 89
imp 40355 89
imp 14828 40356
imp 40357 89
imp 40358 89
all 40359
imp 40360 89
imp 40361 89
all 40362
imp 40363 89
imp 40364 89
all 40365
imp 40366 89
imp 40367 89
all 40368
imp 40369 89
imp 14827 40370
imp 40371 89
imp 40353 40372
imp 40373 89
= 1440 394
imp 3380 1806
imp 40375 40376
imp 40374 40377
all 40378
all 40379
all 40380
all 40381
all 40382
spec 1815 432 6746
spec 40383 539 40384
spec 40352 278 40385
spec 40319 142 40386
spec 40279 127 40387
spec 40238 17 40388
spec 40180 5 40389
mp 40135 40390 6746
mp 40110 40391 6746
mp 40109 40392 6746
mp 2140 40393 6746
mp 831 40394 6746
subst 40085 40034 127 40395 40081
subst 13357 40034 20185 40084 40396
imp 14689 17806
imp 14721 17814
imp 40399 89
imp 40400 89
imp 393 40401
imp 40402 89
imp 40403 89
imp 14697 40404
imp 40405 89
imp 40406 89
all 40407
imp 40408 89
imp 40409 89
all 40410
imp 40411 89
imp 40412 89
all 40413
imp 40414 89
imp 40415 89
all 40416
imp 40417 89
imp 14695 40418
imp 40419 89
imp 40398 40420
imp 40421 89
imp 14922 17852
imp 14954 17864
imp 40424 89
imp 40425 89
imp 5026 40426
imp 40427 89
imp 40428 89
imp 14930 40429
imp 40430 89
imp 40431 89
all 40432
imp 40433 89
imp 40434 89
all 40435
imp 40436 89
imp 40437 89
all 40438
imp 40439 89
imp 40440 89
all 40441
imp 40442 89
imp 14928 40443
imp 40444 89
imp 40423 40445
imp 40446 89
* 900 539
= 40448 142
imp 17268 40449
imp 40109 40450
imp 40173 40451
imp 40162 40452
imp 40447 40453
imp 15210 40239
imp 15242 40246
imp 40456 89
imp 40457 89
imp 3380 40458
imp 40459 89
imp 40460 89
imp 15218 40461
imp 40462 89
imp 40463 89
all 40464
imp 40465 89
imp 40466 89
all 40467
imp 40468 89
imp 40469 89
all 40470
imp 40471 89
imp 40472 89
all 40473
imp 40474 89
imp 15216 40475
imp 40476 89
imp 40455 40477
imp 40478 89
= 1551 278
imp 17745 40480
imp 431 40481
imp 40231 40482
imp 40207 40483
imp 40479 40484
all 40485
imp 15450 40280
imp 15482 40287
imp 40488 89
imp 40489 89
imp 3059 40490
imp 40491 89
imp 40492 89
imp 15458 40493
imp 40494 89
imp 40495 89
all 40496
imp 40497 89
imp 40498 89
all 40499
imp 40500 89
imp 40501 89
all 40502
imp 40503 89
imp 40504 89
all 40505
imp 40506 89
imp 15456 40507
imp 40508 89
imp 40487 40509
imp 40510 89
imp 17385 17757
imp 3951 40512
imp 3927 40513
imp 40272 40514
imp 40511 40515
all 40516
all 40517
= 640 0
imp 31457 40519
* 59 394
= 40521 17
imp 40522 89
imp 468 40523
imp 40524 89
imp 40525 89
imp 17932 40526
imp 40527 89
imp 40528 89
imp 3752 40529
imp 40530 89
imp 40531 89
imp 31463 40532
imp 40533 89
imp 40534 89
all 40535
imp 40536 89
imp 40537 89
all 40538
imp 40539 89
imp 40540 89
all 40541
imp 40542 89
imp 40543 89
all 40544
imp 40545 89
imp 31462 40546
imp 40547 89
imp 40520 40548
imp 40549 89
imp 468 17810
imp 14721 40551
imp 393 40552
imp 14697 40553
imp 40550 40554
all 40555
all 40556
all 40557
spec 40352 291 40385
spec 40558 142 40559
spec 40518 127 40560
spec 40486 17 40561
spec 40454 5 40562
mp 40422 40563 6746
mp 40110 40564 6746
mp 40109 40565 6746
mp 2140 40566 6746
mp 831 40567 6746
subst 40033 127 20185 40397 40568
subst 40033 21199 21184 21202 21208
subst 21209 21203 21184 40570 21207
subst 21236 21184 21203 40571 21272
subst 21236 21203 20185 40569 40572
subst 40032 69 208 6746 40573
mp 40019 40031 40574
mp 40016 6746 40575
intro 40576
gen 40577
mp 39986 40015 40578
intro 40579
dne 40580
mp 22278 6746 40581
intro 40582
gen 40583
mp 18093 18094 40584
intro 40585
dne 40586
mp 22277 6746 40587
intro 40588
gen 40589
mp 17270 17271 40590
intro 40591
dne 40592
mp 22276 6746 40593
intro 40594
gen 40595
mp 17270 17271 40596
intro 40597
dne 40598
mp 37 6746 40599
intro 40600
gen 40601
mp 2126 38935 40602
intro 40603
dne 40604
mp 119 6746 40605
intro 40606
spec 39706 1 39707
mp 2122 40608 6746
mp 2213 40609 6746
subst 5555 1 0 40610 11420
subst 2596 0 1 40611 39710
mp 119 6746 40612
intro 40613
mp 38920 40607 40614
intro 40615
dne 40616
intro 40617
intro 40618
gen 40619
gen 40620
gen 40621
gen 40622
mp 2219 39983 40623
intro 40624
mp 2089 6746 6746
intro 40626
intro 40627
mp 2112 6746 40628
intro 40629
dne 40630
mp 2088 40631 6746
intro 40632
intro 40633
gen 40634
gen 40635
gen 40636
mp 2118 40625 40637
intro 40638
imp 1730 891
all 40640
imp 2083 40641
all 40642
imp 1703 891
all 40644
ind 2083
subst 5555 1 51 19163 11420
spec 250 0 6746
subst 891 51 1 40647 40648
intro 40649
gen 40650
mp 40645 40646 40651
subst 2501 5 1765 6746 18806
= 246 1193
imp 40654 89
all 40655
imp 40656 89
imp 891 40657
imp 12409 40658
spec 898 183 6746
spec 40659 1 40660
spec 250 17 6746
mp 37164 40661 40662
imp 468 891
spec 40664 1 6746
mp 1764 40665 6746
mp 891 40663 40666
subst 891 1765 5 40653 40667
intro 40668
mp 1766 40669 19330
intro 40670
mp 1764 40671 19338
intro 40672
mp 1769 40673 6746
mp 887 6746 40674
intro 40675
gen 40676
mp 1771 19209 40677
intro 40678
dne 40679
intro 40680
gen 40681
intro 40682
gen 40683
mp 40643 40652 40684
mp 2084 40639 40685
intro 40686
imp 39070 38477
imp 38674 38489
imp 40689 89
imp 40690 89
imp 5849 40691
imp 40692 89
imp 40693 89
imp 39072 40694
imp 40695 89
imp 40696 89
all 40697
imp 40698 89
imp 40699 89
all 40700
imp 40701 89
imp 40702 89
all 40703
imp 40704 89
imp 40705 89
all 40706
imp 40707 89
imp 12693 40708
imp 40709 89
imp 40688 40710
imp 40711 89
= 4492 0
imp 39180 40713
* 59 17696
= 40715 17
imp 40716 89
imp 468 40717
imp 40718 89
imp 40719 89
imp 39152 40720
imp 40721 89
imp 40722 89
imp 4671 40723
imp 40724 89
imp 40725 89
imp 39186 40726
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
imp 39185 40740
imp 40741 89
imp 40714 40742
imp 40743 89
imp 11527 38209
* 59 17786
= 40746 17
imp 40747 89
imp 468 40748
imp 40749 89
imp 40750 89
imp 4695 40751
imp 40752 89
imp 40753 89
imp 11547 40754
imp 40755 89
imp 40756 89
imp 11533 40757
imp 40758 89
imp 40759 89
all 40760
imp 40761 89
imp 40762 89
all 40763
imp 40764 89
imp 40765 89
all 40766
imp 40767 89
imp 40768 89
all 40769
imp 40770 89
imp 11532 40771
imp 40772 89
imp 40745 40773
imp 40774 89
* 442 12146
* 40776 760
* 804 17
= 40777 40778
* 769 127
s 40780
+ 40781 1
= 40782 4888
imp 40783 89
all 40784
imp 40785 89
+ 4893 40780
= 17 40787
imp 40788 89
all 40789
imp 40790 89
imp 40791 89
imp 40786 40792
imp 40793 89
imp 40794 89
imp 38840 40795
imp 40796 89
imp 40797 89
imp 319 40798
imp 40799 89
imp 40800 89
all 40801
imp 40802 89
imp 40803 89
all 40804
imp 40805 89
* 289 142
s 40807
+ 40808 1
= 40809 2267
imp 40810 89
all 40811
imp 40812 89
+ 2272 40807
= 17 40814
imp 40815 89
all 40816
imp 40817 89
imp 40818 89
imp 40813 40819
imp 40820 89
imp 40821 89
imp 2264 40822
imp 40823 89
imp 40824 89
imp 319 40825
imp 40826 89
imp 40827 89
all 40828
imp 40829 89
imp 40830 89
all 40831
imp 40832 89
* 641 278
s 40834
+ 40835 1
= 40836 1947
imp 40837 89
all 40838
imp 40839 89
+ 1952 40834
= 17 40841
imp 40842 89
all 40843
imp 40844 89
imp 40845 89
imp 40840 40846
imp 40847 89
imp 40848 89
imp 1944 40849
imp 40850 89
imp 40851 89
imp 319 40852
imp 40853 89
imp 40854 89
all 40855
imp 40856 89
imp 40857 89
all 40858
imp 40859 89
+ 441 363
= 40861 804
+ 804 441
= 40863 769
* 1838 291
s 40865
+ 40866 1
= 40867 2017
imp 40868 89
all 40869
imp 40870 89
+ 2022 40865
= 17 40872
imp 40873 89
all 40874
imp 40875 89
imp 40876 89
imp 40871 40877
imp 40878 89
imp 40879 89
imp 2014 40880
imp 40881 89
imp 40882 89
imp 319 40883
imp 40884 89
imp 40885 89
all 40886
imp 40887 89
imp 40888 89
all 40889
imp 40890 89
= 440 2267
imp 40892 89
all 40893
imp 40894 89
+ 2272 127
= 17 40896
imp 40897 89
all 40898
imp 40899 89
imp 40900 89
imp 40895 40901
imp 40902 89
imp 40903 89
imp 2264 40904
imp 40905 89
imp 40906 89
imp 319 40907
imp 40908 89
imp 40909 89
all 40910
imp 40911 89
imp 40912 89
all 40913
imp 40914 89
* 40778 1
* 40916 2043
= 40917 40780
= 2043 0
imp 11758 40919
* 59 17839
= 40921 17
imp 40922 89
imp 468 40923
imp 40924 89
imp 40925 89
imp 11803 40926
imp 40927 89
imp 40928 89
imp 11779 40929
imp 40930 89
imp 40931 89
imp 11765 40932
imp 40933 89
imp 40934 89
all 40935
imp 40936 89
imp 40937 89
all 40938
imp 40939 89
imp 40940 89
all 40941
imp 40942 89
imp 40943 89
all 40944
imp 40945 89
imp 11763 40946
imp 40947 89
imp 40920 40948
imp 40949 89
imp 40918 40950
imp 40915 40951
imp 40860 40952
imp 40891 40953
imp 40864 40954
+ 769 804
= 40956 289
* 404 539
s 40958
+ 40959 1
= 40960 5824
imp 40961 89
all 40962
imp 40963 89
+ 5829 40958
= 17 40965
imp 40966 89
all 40967
imp 40968 89
imp 40969 89
imp 40964 40970
imp 40971 89
imp 40972 89
imp 5821 40973
imp 40974 89
imp 40975 89
imp 319 40976
imp 40977 89
imp 40978 89
all 40979
imp 40980 89
imp 40981 89
all 40982
imp 40983 89
= 440 1947
imp 40985 89
all 40986
imp 40987 89
+ 1952 127
= 17 40989
imp 40990 89
all 40991
imp 40992 89
imp 40993 89
imp 40988 40994
imp 40995 89
imp 40996 89
imp 1944 40997
imp 40998 89
imp 40999 89
imp 319 41000
imp 41001 89
imp 41002 89
all 41003
imp 41004 89
imp 41005 89
all 41006
imp 41007 89
= 38484 40807
= 11266 289
imp 41010 89
all 41011
imp 41012 89
= 17626 0
imp 41013 41014
= 290 641
imp 41016 89
all 41017
imp 41018 89
+ 404 127
= 41020 1523
= 403 8956
imp 41022 89
all 41023
imp 41024 89
+ 8961 142
= 17 41026
imp 41027 89
all 41028
imp 41029 89
imp 41030 89
imp 41025 41031
imp 41032 89
imp 41033 89
imp 11768 41034
imp 41035 89
imp 41036 89
imp 319 41037
imp 41038 89
imp 41039 89
all 41040
imp 41041 89
imp 41042 89
all 41043
imp 41044 89
+ 640 288
* 59 41046
= 41047 17
imp 41048 89
imp 468 41049
imp 41050 89
imp 41051 89
imp 41045 41052
imp 41053 89
imp 41054 89
imp 11290 41055
imp 41056 89
imp 41057 89
imp 41021 41058
imp 41059 89
imp 41060 89
all 41061
imp 41062 89
imp 41063 89
all 41064
imp 41065 89
imp 41066 89
all 41067
imp 41068 89
imp 41069 89
all 41070
imp 41071 89
imp 41019 41072
imp 41073 89
imp 41015 41074
imp 41075 89
imp 41009 41076
imp 41008 41077
imp 38674 41078
imp 40984 41079
imp 40957 41080
all 41081
+ 289 769
= 41083 641
= 440 2017
imp 41085 89
all 41086
imp 41087 89
+ 2022 127
= 17 41089
imp 41090 89
all 41091
imp 41092 89
imp 41093 89
imp 41088 41094
imp 41095 89
imp 41096 89
imp 2014 41097
imp 41098 89
imp 41099 89
imp 319 41100
imp 41101 89
imp 41102 89
all 41103
imp 41104 89
imp 41105 89
all 41106
imp 41107 89
= 5968 641
imp 41109 89
all 41110
imp 41111 89
= 17696 0
imp 41112 41113
= 4982 1838
imp 41115 89
all 41116
imp 41117 89
+ 1523 127
= 41119 2834
= 403 7314
imp 41121 89
all 41122
imp 41123 89
+ 7319 142
= 17 41125
imp 41126 89
all 41127
imp 41128 89
imp 41129 89
imp 41124 41130
imp 41131 89
imp 41132 89
imp 11279 41133
imp 41134 89
imp 41135 89
imp 319 41136
imp 41137 89
imp 41138 89
all 41139
imp 41140 89
imp 41141 89
all 41142
imp 41143 89
+ 1442 640
* 59 41145
= 41146 17
imp 41147 89
imp 468 41148
imp 41149 89
imp 41150 89
imp 41144 41151
imp 41152 89
imp 41153 89
imp 6009 41154
imp 41155 89
imp 41156 89
imp 41120 41157
imp 41158 89
imp 41159 89
all 41160
imp 41161 89
imp 41162 89
all 41163
imp 41164 89
imp 41165 89
all 41166
imp 41167 89
imp 41168 89
all 41169
imp 41170 89
imp 41118 41171
imp 41172 89
imp 41114 41173
imp 41174 89
imp 40716 41175
imp 41108 41176
imp 39152 41177
imp 4671 41178
imp 41084 41179
all 41180
all 41181
= 7197 1838
imp 41183 89
all 41184
imp 41185 89
= 17786 0
imp 41186 41187
= 3336 404
imp 41189 89
all 41190
imp 41191 89
+ 2834 127
= 41193 366
= 403 5984
imp 41195 89
all 41196
imp 41197 89
+ 5989 142
= 17 41199
imp 41200 89
all 41201
imp 41202 89
imp 41203 89
imp 41198 41204
imp 41205 89
imp 41206 89
imp 5981 41207
imp 41208 89
imp 41209 89
imp 319 41210
imp 41211 89
imp 41212 89
all 41213
imp 41214 89
imp 41215 89
all 41216
imp 41217 89
+ 304 1442
* 59 41219
= 41220 17
imp 41221 89
imp 468 41222
imp 41223 89
imp 41224 89
imp 41218 41225
imp 41226 89
imp 41227 89
imp 7239 41228
imp 41229 89
imp 41230 89
imp 41194 41231
imp 41232 89
imp 41233 89
all 41234
imp 41235 89
imp 41236 89
all 41237
imp 41238 89
imp 41239 89
all 41240
imp 41241 89
imp 41242 89
all 41243
imp 41244 89
imp 41192 41245
imp 41246 89
imp 41188 41247
imp 41248 89
imp 40747 41249
imp 468 41250
imp 4695 41251
imp 11547 41252
imp 11533 41253
all 41254
all 41255
all 41256
= 7643 404
imp 41258 89
all 41259
imp 41260 89
imp 41261 1508
= 3014 1523
imp 41263 89
all 41264
imp 41265 89
= 7207 4720
imp 7263 1556
imp 41268 89
imp 41269 89
imp 7685 41270
imp 41271 89
imp 41272 89
imp 41267 41273
imp 41274 89
imp 41275 89
all 41276
imp 41277 89
imp 41278 89
all 41279
imp 41280 89
imp 41281 89
all 41282
imp 41283 89
imp 41284 89
all 41285
imp 41286 89
imp 41266 41287
imp 41288 89
imp 41262 41289
imp 41290 89
imp 1502 41291
imp 468 41292
imp 11803 41293
imp 11779 41294
imp 11765 41295
all 41296
all 41297
all 41298
all 41299
= 1440 1523
imp 6362 1508
imp 6399 1559
imp 41303 89
imp 41304 89
imp 6368 41305
imp 41306 89
imp 41307 89
all 41308
imp 41309 89
imp 41310 89
all 41311
imp 41312 89
imp 41313 89
all 41314
imp 41315 89
imp 41316 89
all 41317
imp 41318 89
imp 6367 41319
imp 41320 89
imp 41302 41321
imp 41322 89
imp 1502 41323
imp 468 41324
imp 1500 41325
imp 11290 41326
imp 41301 41327
all 41328
all 41329
all 41330
all 41331
all 41332
spec 1591 804 6746
spec 41333 441 41334
spec 41300 760 41335
spec 41257 363 41336
spec 41182 40778 41337
spec 41082 442 41338
spec 40955 12146 41339
= 40863 1
+ 441 278
s 41342
+ 804 291
s 41344
= 41345 208
refl 41343
law 41347
subst 41346 41342 539 6746 41348
+ 51 26154
+ 51 41350
= 1 41345
= 41345 1
+ 41350 51
+ 291 539
+ 51 41355
+ 41356 51
= 41357 1
+ 26154 51
+ 51 41359
+ 41355 51
+ 51 41361
= 41362 246
= 41361 1
+ 278 8281
+ 291 246
+ 51 298
= 41366 41367
+ 539 8
+ 5 3887
= 41369 41370
all 41371
spec 34 278 6746
spec 41372 51 41373
spec 41368 291 41374
+ 291 51
+ 278 41376
+ 539 51
+ 291 41378
= 41379 298
spec 29446 51 29447
refl 41377
law 41382
subst 41380 41376 8281 41381 41383
+ 41355 1
+ 291 3887
= 41385 41386
+ 539 5
+ 41388 1
= 41389 41369
all 41390
spec 23 278 6746
spec 41391 291 41392
spec 41387 51 41393
subst 41364 41377 41365 41384 41394
subst 41364 41365 41350 41375 41395
refl 41360
law 41397
subst 41363 41359 41350 41396 41398
+ 41356 1
+ 51 41385
= 41400 41401
+ 51 8
= 16711 41403
all 41404
spec 23 51 6746
spec 41405 26154 41406
spec 41402 51 41407
subst 41358 41360 41351 41399 41408
s 41350
= 1 41357
+ 41350 0
s 41412
+ 41356 0
s 41414
= 41415 208
add0 41350
law 41417
refl 41413
law 41419
subst 41416 41412 41350 41418 41420
addS 41350 0
law 41422
subst 41358 41413 41410 41421 41423
refl 41354
law 41425
subst 41411 41354 41410 41424 41426
= 41344 1
+ 8281 278
+ 8292 291
= 41430 1
+ 51 17626
+ 51 17696
= 41433 246
spec 29446 278 29447
refl 41432
law 41436
subst 41434 17626 26154 41435 41437
+ 8292 1
+ 51 3887
= 41439 41440
spec 41405 291 41406
spec 41441 278 41442
subst 41431 41432 41350 41438 41443
= 41344 29315
= 804 1
= 1 41378
= 41378 1
+ 291 0
s 41449
s 18414
= 41451 208
add0 291
law 41453
refl 41450
law 41455
subst 41452 41449 291 41454 41456
addS 291 0
law 41458
subst 41448 41450 441 41457 41459
refl 41376
law 41461
subst 41447 41376 441 41460 41462
subst 41446 41376 8281 41381 41463
refl 41342
law 41465
subst 41445 441 8281 41464 41466
subst 41428 41429 41350 41444 41467
subst 41346 41342 41350 41468 41348
subst 41353 41410 41354 41427 41469
subst 41353 41354 41351 41409 41470
subst 41352 41343 41351 41471 41348
+ 8281 7056
+ 8292 8281
= 41474 1
+ 291 7056
+ 51 41476
+ 539 8281
+ 51 41478
= 41479 246
= 41478 1
+ 539 246
= 41482 41440
spec 29501 51 29502
spec 41483 278 41484
subst 41481 41432 41350 41438 41485
refl 41477
law 41487
subst 41480 41476 41350 41486 41488
spec 41441 7056 41442
subst 41475 41477 41351 41489 41490
+ 8281 363
+ 8292 441
= 41493 41439
= 441 1
spec 29316 51 29317
= 1 41376
= 41376 1
= 41450 208
add0 278
law 41500
refl 18423
law 41502
subst 41499 18422 278 41501 41503
addS 278 0
law 41505
subst 41498 18423 363 41504 41506
refl 18901
law 41508
subst 41497 18901 363 41507 41509
subst 41495 18901 7056 41496 41510
refl 41492
law 41512
subst 41494 363 7056 41511 41513
+ 1 441
= 40863 41515
refl 40861
law 41517
subst 41516 441 8281 41464 41518
subst 41341 41492 41473 41514 41519
subst 41341 41473 41351 41491 41520
subst 41341 41351 41343 41472 41521
subst 41341 41343 804 41349 41522
mp 40862 41340 41523
+ 4027 1
= 41525 2017
imp 41526 89
all 41527
imp 41528 89
+ 2022 4026
= 17 41530
imp 41531 89
all 41532
imp 41533 89
imp 41534 89
imp 41529 41535
imp 41536 89
imp 41537 89
imp 2014 41538
imp 41539 89
imp 41540 89
imp 319 41541
imp 41542 89
imp 41543 89
all 41544
imp 41545 89
imp 41546 89
all 41547
imp 41548 89
imp 17543 41549
spec 1434 539 6746
spec 41550 17 41551
mp 2140 41552 6746
mp 40860 41524 41553
+ 643 1
= 41555 1947
imp 41556 89
all 41557
imp 41558 89
+ 1952 642
= 17 41560
imp 41561 89
all 41562
imp 41563 89
imp 41564 89
imp 41559 41565
imp 41566 89
imp 41567 89
imp 1944 41568
imp 41569 89
imp 41570 89
imp 319 41571
imp 41572 89
imp 41573 89
all 41574
imp 41575 89
imp 41576 89
all 41577
imp 41578 89
imp 17385 41579
spec 1434 291 6746
spec 41580 5 41581
mp 2164 41582 6746
mp 40833 41554 41583
+ 2748 1
= 41585 2267
imp 41586 89
all 41587
imp 41588 89
+ 2272 2747
= 17 41590
imp 41591 89
all 41592
imp 41593 89
imp 41594 89
imp 41589 41595
imp 41596 89
imp 41597 89
imp 2264 41598
imp 41599 89
imp 41600 89
imp 319 41601
imp 41602 89
imp 41603 89
all 41604
imp 41605 89
imp 41606 89
all 41607
imp 41608 89
imp 17745 41609
spec 1434 278 6746
spec 41610 1 41611
mp 17268 41612 6746
mp 40806 41584 41613
* 40778 442
* 41615 2043
= 41616 1
* 5 12146
* 41618 142
* 441 41619
* 442 1
* 41621 127
* 363 41622
+ 41620 41623
* 17 442
* 41625 278
* 804 41626
* 40778 5
* 41628 142
* 441 41629
+ 41627 41630
= 41631 1
* 441 17
+ 41633 19259
+ 2961 15054
* 208 127
= 41635 41636
= 1 41344
subst 41638 41342 539 6746 41466
refl 539
law 41640
subst 17075 539 41342 41639 41641
= 41635 1
+ 5473 21058
+ 17 41644
+ 17 41645
* 41343 17
* 41345 127
= 1 41648
= 41648 1
* 41351 17
+ 51 41356
* 41652 127
= 41653 1
* 41350 17
+ 13828 41655
* 41356 127
+ 499 41657
= 41658 1
+ 17 41655
+ 127 41657
= 41661 128
= 41657 1
* 26154 17
+ 13828 41664
* 41355 127
+ 499 41666
= 41667 1
+ 17 41664
+ 127 41666
= 41670 128
= 41666 1
+ 17290 17301
+ 17462 4392
= 41674 1
+ 5473 17301
+ 19679 4392
+ 19679 1
= 41677 41678
refl 41676
law 41680
subst 41679 17301 21058 21078 41681
+ 1 4392
= 41674 41683
refl 41673
law 41685
subst 41684 17290 5473 40047 41686
subst 41675 41676 41644 41682 41687
* 41355 1
+ 4948 17055
= 41689 41690
* 41388 1
+ 17055 59
= 41692 41693
all 41694
spec 80 278 6746
spec 41695 291 41696
spec 41691 17 41697
subst 41672 41673 41644 41688 41698
refl 41669
law 41700
subst 41671 41664 41644 41699 41701
+ 1 41666
= 41667 41703
spec 56 17 6746
refl 41665
law 41706
subst 41704 13828 17 41705 41707
subst 41668 41669 41645 41702 41708
* 41356 1
+ 55 41689
= 41710 41711
spec 18881 26154 18882
spec 41712 17 41713
subst 41663 41665 41645 41709 41714
refl 41660
law 41716
subst 41662 41655 41645 41715 41717
+ 1 41657
= 41658 41719
refl 41656
law 41721
subst 41720 13828 17 41705 41722
subst 41659 41660 41646 41718 41723
* 41652 1
+ 55 41710
= 41725 41726
spec 18881 41350 18882
spec 41727 17 41728
subst 41654 41656 41646 41724 41729
= 41648 17579
refl 41647
law 41732
subst 41731 41343 41351 41471 41733
subst 41650 41651 41646 41730 41734
subst 41649 41647 41646 41735 41733
+ 17 21058
+ 17 5473
+ 41737 41738
+ 127 21125
+ 127 19679
+ 41740 41741
= 41742 1
+ 21058 41738
+ 17 41744
+ 21125 41741
+ 127 41746
= 41747 128
= 41746 1
+ 21058 5473
+ 17 41750
+ 21125 19679
+ 127 41752
= 41753 128
+ 21125 1
+ 1 21125
= 41755 41756
spec 15 21058 6746
spec 41757 5473 41758
refl 41751
law 41760
subst 41754 41750 41644 41759 41761
+ 21125 128
+ 127 41755
= 41763 41764
+ 29421 8
+ 5 29428
= 41766 41767
all 41768
spec 34 21058 6746
spec 41769 17 41770
spec 41765 5473 41771
subst 41749 41751 41645 41762 41772
refl 41745
law 41774
subst 41748 41744 41645 41773 41775
+ 41740 1
= 41777 41764
spec 18916 21058 18917
spec 41778 41738 41779
subst 41743 41745 41646 41776 41780
+ 41737 19259
+ 41740 15054
= 41783 41777
= 15054 1
* 7056 17
* 8281 127
= 41787 1
+ 13828 17290
+ 499 17462
= 41790 1
+ 17 17290
+ 127 17462
= 41793 128
refl 41792
law 41795
subst 41794 17290 5473 40047 41796
+ 1 17462
= 41790 41798
refl 41789
law 41800
subst 41799 13828 17 41705 41801
subst 41791 41792 41738 41797 41802
* 8281 1
+ 55 4948
= 41804 41805
spec 18881 278 18882
spec 41806 17 41807
subst 41788 41789 41738 41803 41808
= 15054 17579
refl 19259
law 41811
subst 41810 363 7056 41511 41812
subst 41785 41786 41738 41809 41813
refl 41782
law 41815
subst 41784 19259 41738 41814 41816
+ 1 15054
= 41635 41818
= 2961 1
* 8281 17
* 8292 127
= 41822 1
+ 13828 17301
+ 499 4392
= 41825 1
+ 17 17301
+ 127 4392
= 41828 128
refl 41827
law 41830
subst 41829 17301 21058 21078 41831
= 41825 41683
refl 41824
law 41834
subst 41833 13828 17 41705 41835
subst 41826 41827 41737 41832 41836
* 8292 1
+ 55 17055
= 41838 41839
spec 18881 291 18882
spec 41840 17 41841
subst 41823 41824 41737 41837 41842
= 2961 17579
refl 41633
law 41845
subst 41844 441 8281 41464 41846
subst 41820 41821 41737 41843 41847
refl 41634
law 41849
subst 41819 41633 41737 41848 41850
subst 41643 41782 41739 41817 41851
subst 41643 41739 41646 41781 41852
subst 41643 41646 41647 41736 41853
subst 41637 41342 539 41642 41854
+ 6752 41630
= 41856 41635
= 1 41626
+ 291 363
= 41859 539
+ 539 441
= 41861 432
* 70 278
= 41863 127
imp 40915 41864
imp 2140 41865
imp 40109 41866
imp 41862 41867
imp 40135 41868
+ 432 804
= 41870 288
= 469 142
imp 41008 41872
imp 5873 41873
imp 40173 41874
imp 41871 41875
imp 40160 41876
all 41877
+ 288 769
= 41879 640
imp 41108 13598
imp 431 41881
imp 1550 41882
imp 41880 41883
imp 40205 41884
all 41885
all 41886
imp 468 1552
imp 3951 41888
imp 3927 41889
imp 3893 41890
imp 40270 41891
all 41892
all 41893
all 41894
imp 31457 1508
imp 3752 17935
imp 41897 89
imp 41898 89
imp 31463 41899
imp 41900 89
imp 41901 89
all 41902
imp 41903 89
imp 41904 89
all 41905
imp 41906 89
imp 41907 89
all 41908
imp 41909 89
imp 41910 89
all 41911
imp 41912 89
imp 31462 41913
imp 41914 89
imp 41896 41915
imp 41916 89
imp 393 17957
imp 14697 41918
imp 41917 41919
all 41920
all 41921
all 41922
all 41923
imp 13040 1508
imp 13079 1559
imp 41926 89
imp 41927 89
imp 13046 41928
imp 41929 89
imp 41930 89
all 41931
imp 41932 89
imp 41933 89
all 41934
imp 41935 89
imp 41936 89
all 41937
imp 41938 89
imp 41939 89
all 41940
imp 41941 89
imp 13045 41942
imp 41943 89
imp 41925 41944
imp 41945 89
= 1440 1522
imp 5026 1806
imp 41947 41948
imp 41946 41949
all 41950
all 41951
all 41952
all 41953
all 41954
spec 1815 539 6746
spec 41955 291 41956
spec 41924 142 41957
spec 41895 363 41958
spec 41887 17 41959
spec 41878 5 41960
spec 41869 12146 41961
mp 30348 41962 6746
= 41861 1
subst 41638 41342 41350 41468 41466
= 41861 3887
refl 41859
law 41967
subst 41966 363 7056 41511 41968
subst 41964 41476 41350 41486 41969
subst 41964 41350 41342 41965 41970
subst 41964 41342 539 6746 41971
mp 41860 41963 41972
mp 2140 41973 6746
mp 2164 41974 6746
mp 40806 41975 41613
refl 41619
law 41977
subst 41858 41619 17 41976 41978
+ 2961 12156
= 41980 41635
= 1 41629
= 41342 539
imp 39245 5390
imp 4695 13602
imp 41985 89
imp 41986 89
imp 3927 41987
imp 41988 89
imp 41989 89
imp 39247 41990
imp 41991 89
imp 41992 89
all 41993
imp 41994 89
imp 41995 89
all 41996
imp 41997 89
imp 41998 89
all 41999
imp 42000 89
imp 42001 89
all 42002
imp 42003 89
imp 17085 42004
imp 42005 89
imp 41984 42006
imp 42007 89
= 290 769
imp 42009 89
all 42010
imp 42011 89
imp 42012 1508
= 11764 304
imp 11803 1556
imp 42015 89
imp 42016 89
imp 393 42017
imp 42018 89
imp 42019 89
imp 42014 42020
imp 42021 89
imp 42022 89
all 42023
imp 42024 89
imp 42025 89
all 42026
imp 42027 89
imp 42028 89
all 42029
imp 42030 89
imp 42031 89
all 42032
imp 42033 89
imp 17498 42034
imp 42035 89
imp 42013 42036
imp 42037 89
= 41344 432
* 40916 142
= 42040 127
imp 17745 42041
imp 40860 42042
imp 40109 42043
imp 42039 42044
imp 42038 42045
= 4982 289
imp 42047 89
all 42048
imp 42049 89
imp 42050 17753
= 41020 1522
imp 41045 17761
imp 42053 89
imp 42054 89
imp 5026 42055
imp 42056 89
imp 42057 89
imp 42052 42058
imp 42059 89
imp 42060 89
all 42061
imp 42062 89
imp 42063 89
all 42064
imp 42065 89
imp 42066 89
all 42067
imp 42068 89
imp 42069 89
all 42070
imp 42071 89
imp 17502 42072
imp 42073 89
imp 42051 42074
imp 42075 89
+ 769 539
= 42077 288
imp 38674 17800
imp 40173 42079
imp 42078 42080
imp 42076 42081
all 42082
= 3336 641
imp 42084 89
all 42085
imp 42086 89
imp 42087 17806
= 4982 1442
imp 42089 89
all 42090
imp 42091 89
= 41119 394
imp 41144 17814
imp 42094 89
imp 42095 89
imp 3380 42096
imp 42097 89
imp 42098 89
imp 42093 42099
imp 42100 89
imp 42101 89
all 42102
imp 42103 89
imp 42104 89
all 42105
imp 42106 89
imp 42107 89
all 42108
imp 42109 89
imp 42110 89
all 42111
imp 42112 89
imp 42092 42113
imp 42114 89
imp 42088 42115
imp 42116 89
+ 289 432
= 42118 640
imp 39152 17841
imp 1550 42120
imp 42119 42121
imp 42117 42122
all 42123
all 42124
= 3014 1838
imp 42126 89
all 42127
imp 42128 89
imp 42129 17852
= 3336 304
imp 42131 89
all 42132
imp 42133 89
= 41193 365
imp 41218 17864
imp 42136 89
imp 42137 89
imp 3059 42138
imp 42139 89
imp 42140 89
imp 42135 42141
imp 42142 89
imp 42143 89
all 42144
imp 42145 89
imp 42146 89
all 42147
imp 42148 89
imp 42149 89
all 42150
imp 42151 89
imp 42152 89
all 42153
imp 42154 89
imp 42134 42155
imp 42156 89
imp 42130 42157
imp 42158 89
imp 4695 17889
imp 3927 42160
imp 39247 42161
imp 42159 42162
all 42163
all 42164
all 42165
= 3708 404
imp 42167 89
all 42168
imp 42169 89
imp 42170 1508
= 3014 1522
imp 42172 89
all 42173
imp 42174 89
= 7207 2702
imp 3752 41270
imp 42177 89
imp 42178 89
imp 42176 42179
imp 42180 89
imp 42181 89
all 42182
imp 42183 89
imp 42184 89
all 42185
imp 42186 89
imp 42187 89
all 42188
imp 42189 89
imp 42190 89
all 42191
imp 42192 89
imp 42175 42193
imp 42194 89
imp 42171 42195
imp 42196 89
imp 11803 1805
imp 393 42198
imp 42014 42199
imp 42197 42200
all 42201
all 42202
all 42203
all 42204
spec 41955 441 41956
spec 42205 127 42206
spec 42166 278 42207
spec 42125 17 42208
spec 42083 442 42209
spec 42046 1 42210
mp 42008 42211 6746
mp 41983 42212 6746
mp 2140 42213 6746
mp 40833 42214 41583
mp 17268 42215 6746
refl 41622
law 42217
subst 41982 41622 17 42216 42218
subst 41981 17 41622 42219 41850
subst 41857 17 41619 41979 42220
subst 41632 41634 40778 41855 42221
* 5 19684
* 1 42223
* 127 19827
* 5 42225
* 1 42226
* 5 19679
* 1 42228
* 1 17581
* 5 19767
* 1 42231
* 142 19827
* 5 42233
* 1 42234
* 5 19694
* 1 42236
+ 42235 42237
+ 42232 42238
+ 42230 42239
+ 42229 42240
+ 42227 42241
+ 42224 42242
+ 17576 42243
= 1 41631
+ 42227 42229
+ 42224 42246
+ 17576 42247
+ 42240 42248
* 17 19827
* 5 42250
* 291 539
* 278 42252
* 17 42253
* 5 42254
* 17 19790
* 5 42256
+ 42255 42257
+ 42251 42258
+ 40037 42259
* 5 5478
* 17 19694
* 5 42262
* 142 42252
* 17 42264
* 5 42265
* 17 19689
* 5 42267
+ 42266 42268
+ 42263 42269
+ 42261 42270
+ 42260 42271
= 42272 1
+ 42229 42239
+ 42227 42274
+ 42224 42275
+ 17576 42276
+ 42230 42277
+ 42268 42259
+ 42266 42279
+ 42263 42280
+ 42261 42281
+ 40037 42282
= 42283 1
+ 42230 42276
+ 17576 42285
+ 40037 42281
+ 42261 42287
+ 42261 1
= 42288 42289
= 42287 1
+ 42230 42275
+ 42224 42292
+ 40037 42280
+ 42263 42294
+ 42263 1
= 42295 42296
= 42294 1
+ 42230 42274
+ 42227 42299
+ 40037 42279
+ 42266 42301
+ 42266 1
= 42302 42303
+ 42268 1
+ 40037 42305
+ 40037 1
+ 42268 42307
= 42306 42308
* 17 19679
+ 42310 8
+ 42310 1
+ 5 42312
= 42311 42313
all 42314
spec 34 42230 6746
spec 42315 42229 42316
spec 42309 42239 42317
refl 42300
law 42319
subst 42304 42299 42241 42318 42320
+ 40037 42303
+ 42266 42307
= 42322 42323
spec 42315 42227 42316
spec 42324 42274 42325
subst 42298 42300 42242 42321 42326
refl 42293
law 42328
subst 42297 42292 42242 42327 42329
+ 40037 42296
+ 42263 42307
= 42331 42332
spec 42315 42224 42316
spec 42333 42275 42334
subst 42291 42293 42243 42330 42335
refl 42286
law 42337
subst 42290 42285 42243 42336 42338
+ 40037 42289
+ 42261 42307
= 42340 42341
spec 42315 17576 42316
spec 42342 42276 42343
subst 42284 42286 42244 42339 42344
+ 42239 42248
+ 42230 42346
+ 42259 42271
+ 40037 42348
= 42349 42307
= 42348 1
+ 42229 42238
+ 42227 42352
+ 42224 42353
+ 17576 42354
+ 42232 42355
+ 42268 42258
+ 42266 42357
+ 42263 42358
+ 42261 42359
+ 42251 42360
= 42361 1
+ 42232 42354
+ 17576 42363
+ 42251 42359
+ 42261 42365
= 42366 42289
= 42365 1
+ 42232 42353
+ 42224 42369
+ 42251 42358
+ 42263 42371
= 42372 42296
= 42371 1
+ 42232 42352
+ 42227 42375
+ 42251 42357
+ 42266 42377
= 42378 42303
+ 42251 42305
+ 42251 1
+ 42268 42381
= 42380 42382
* 127 42252
* 17 42384
+ 42385 8
+ 42385 1
+ 5 42387
= 42386 42388
all 42389
spec 34 42232 6746
spec 42390 42229 42391
spec 42383 42238 42392
refl 42376
law 42394
subst 42379 42375 42274 42393 42395
+ 42251 42303
+ 42266 42381
= 42397 42398
spec 42390 42227 42391
spec 42399 42352 42400
subst 42374 42376 42275 42396 42401
refl 42370
law 42403
subst 42373 42369 42275 42402 42404
+ 42251 42296
+ 42263 42381
= 42406 42407
spec 42390 42224 42391
spec 42408 42353 42409
subst 42368 42370 42276 42405 42410
refl 42364
law 42412
subst 42367 42363 42276 42411 42413
+ 42251 42289
+ 42261 42381
= 42415 42416
spec 42390 17576 42391
spec 42417 42354 42418
subst 42362 42364 42277 42414 42419
+ 42238 42248
+ 42232 42421
+ 42258 42271
+ 42251 42423
= 42424 42381
= 42423 1
+ 42229 42237
+ 42227 42427
+ 42224 42428
+ 17576 42429
+ 42235 42430
+ 42268 42257
+ 42266 42432
+ 42263 42433
+ 42261 42434
+ 42255 42435
= 42436 1
+ 42235 42429
+ 17576 42438
+ 42255 42434
+ 42261 42440
= 42441 42289
= 42440 1
+ 42235 42428
+ 42224 42444
+ 42255 42433
+ 42263 42446
= 42447 42296
= 42446 1
+ 42235 42427
+ 42227 42450
+ 42255 42432
+ 42266 42452
= 42453 42303
+ 42255 42305
+ 42255 1
+ 42268 42456
= 42455 42457
* 539 432
* 291 42459
* 127 42460
* 17 42461
+ 42462 8
+ 42462 1
+ 5 42464
= 42463 42465
all 42466
spec 34 42235 6746
spec 42467 42229 42468
spec 42458 42237 42469
refl 42451
law 42471
subst 42454 42450 42352 42470 42472
+ 42255 42303
+ 42266 42456
= 42474 42475
spec 42467 42227 42468
spec 42476 42427 42477
subst 42449 42451 42353 42473 42478
refl 42445
law 42480
subst 42448 42444 42353 42479 42481
+ 42255 42296
+ 42263 42456
= 42483 42484
spec 42467 42224 42468
spec 42485 42428 42486
subst 42443 42445 42354 42482 42487
refl 42439
law 42489
subst 42442 42438 42354 42488 42490
+ 42255 42289
+ 42261 42456
= 42492 42493
spec 42467 17576 42468
spec 42494 42429 42495
subst 42437 42439 42355 42491 42496
+ 42237 42248
+ 42235 42498
+ 42257 42271
+ 42255 42500
= 42501 42456
= 42500 1
+ 42237 42247
+ 17576 42504
+ 42257 42270
+ 42261 42506
= 42507 42289
= 42506 1
+ 42237 42246
+ 42224 42510
+ 42257 42269
+ 42263 42512
= 42513 42296
= 42512 1
+ 42237 42229
+ 42227 42516
+ 42257 42268
+ 42266 42518
= 42519 42303
+ 42257 1
+ 1 42257
= 42521 42522
spec 15 42237 6746
spec 42523 42229 42524
refl 42517
law 42526
subst 42520 42516 42427 42525 42527
+ 42257 42303
+ 42266 42521
= 42529 42530
* 291 432
* 127 42532
* 17 42533
+ 42534 8
+ 42534 1
+ 5 42536
= 42535 42537
all 42538
spec 34 42237 6746
spec 42539 42227 42540
spec 42531 42229 42541
subst 42515 42517 42428 42528 42542
refl 42511
law 42544
subst 42514 42510 42428 42543 42545
+ 42257 42296
+ 42263 42521
= 42547 42548
spec 42539 42224 42540
spec 42549 42246 42550
subst 42509 42511 42429 42546 42551
refl 42505
law 42553
subst 42508 42504 42429 42552 42554
+ 42257 42289
+ 42261 42521
= 42556 42557
spec 42539 17576 42540
spec 42558 42247 42559
subst 42503 42505 42430 42555 42560
refl 42499
law 42562
subst 42502 42498 42430 42561 42563
+ 42258 1
+ 42255 42521
= 42565 42566
+ 42462 5
+ 42568 1
= 42569 42463
all 42570
spec 23 42235 6746
spec 42571 42237 42572
spec 42567 42248 42573
subst 42426 42499 42431 42564 42574
subst 42426 42431 42355 42497 42575
refl 42422
law 42577
subst 42425 42421 42355 42576 42578
+ 42259 1
+ 42251 42565
= 42580 42581
+ 42385 5
+ 42583 1
= 42584 42386
all 42585
spec 23 42232 6746
spec 42586 42238 42587
spec 42582 42248 42588
subst 42351 42422 42356 42579 42589
subst 42351 42356 42277 42420 42590
refl 42347
law 42592
subst 42350 42346 42277 42591 42593
+ 42260 1
+ 40037 42580
= 42595 42596
+ 42310 5
+ 42598 1
= 42599 42311
all 42600
spec 23 42230 6746
spec 42601 42239 42602
spec 42597 42248 42603
subst 42273 42347 42278 42594 42604
subst 42273 42278 42244 42345 42605
+ 42240 41623
+ 42260 41630
= 42608 42595
= 41630 1
+ 17576 42229
* 7056 42611
+ 42261 42268
* 8281 42613
= 42614 1
+ 42224 42227
+ 42611 42616
+ 42263 42266
+ 42613 42618
= 42619 1
+ 42229 42616
+ 17576 42621
+ 42268 42618
+ 42261 42623
= 42624 42289
= 42623 1
+ 42229 42227
+ 42224 42627
+ 42268 42266
+ 42263 42629
= 42630 42296
+ 1 42268
= 42305 42632
spec 15 42229 6746
spec 42633 42227 42634
refl 42628
law 42636
subst 42631 42627 42246 42635 42637
+ 42268 42296
+ 42263 42305
= 42639 42640
* 127 19710
* 17 42642
+ 42643 8
+ 42643 1
+ 5 42645
= 42644 42646
all 42647
spec 34 42229 6746
spec 42648 42224 42649
spec 42641 42227 42650
subst 42626 42628 42247 42638 42651
refl 42622
law 42653
subst 42625 42621 42247 42652 42654
+ 42613 1
+ 42261 42305
= 42656 42657
* 17 19684
+ 42659 5
+ 42660 1
+ 42659 8
= 42661 42662
all 42663
spec 23 17576 6746
spec 42664 42229 42665
spec 42658 42616 42666
subst 42620 42622 42248 42655 42667
* 51 42611
* 278 42611
+ 42669 42670
* 51 42613
* 291 42613
+ 42672 42673
= 42674 1
+ 42611 42670
+ 42613 42673
= 42677 42656
= 42673 1
* 278 17576
* 278 42229
+ 42680 42681
* 291 42261
* 291 42268
+ 42683 42684
= 42685 1
+ 42224 42681
+ 42263 42684
= 42688 42296
= 42684 1
* 278 42228
* 1 42691
* 291 42267
* 5 42693
= 42694 59
= 42693 1
* 278 19679
* 5 42697
* 291 19689
* 17 42699
= 42700 70
= 42699 1
* 19684 291
* 19694 1
* 142 4948
= 42704 42705
spec 20023 278 20024
spec 42706 291 42707
* 19974 291
* 36347 539
= 42710 21075
spec 22130 127 22131
refl 42709
law 42713
subst 42711 19974 19684 42712 42714
= 1 42710
* 36347 1
* 291 2522
= 42717 42718
spec 40063 127 40064
spec 42719 291 42720
subst 42716 42709 42697 42721 42714
subst 42702 42709 42703 42715 42722
subst 42702 42703 42225 42708 42723
refl 42698
law 42725
subst 42701 42697 42225 42724 42726
* 22182 19679
spec 40052 19679 40053
* 4096 19679
* 17301 19689
* 1 19689
= 42731 42732
refl 42730
law 42734
subst 42733 4096 22182 22212 42735
= 1 42731
spec 40062 19679 40065
subst 42737 42730 42691 42738 42735
subst 42696 42730 42728 42736 42739
subst 42696 42728 42698 42729 42740
subst 42696 42698 42226 42727 42741
refl 42692
law 42743
subst 42695 42691 42226 42742 42744
* 18838 42228
* 21194 1
* 5 4948
= 42747 42748
spec 85 278 17597
spec 42749 42228 42750
* 4098 42228
* 4946 42267
* 1 42267
= 42753 42754
refl 42752
law 42756
subst 42755 4098 18838 22132 42757
= 1 42753
spec 40063 1 40064
spec 20199 42228 42760
subst 42759 42752 42681 42761 42757
subst 42690 42752 42746 42758 42762
subst 42690 42746 42692 42751 42763
subst 42690 42692 42227 42745 42764
refl 42687
law 42766
subst 42689 42681 42227 42765 42767
+ 1 42684
= 42685 42769
= 42683 1
* 278 17575
* 1 42772
* 291 5478
* 5 42774
= 42775 59
= 42774 1
* 5 19974
* 17 36347
= 42779 70
refl 42778
law 42781
subst 42780 19974 19684 42712 42782
* 22182 127
spec 40052 127 40053
* 4096 127
* 17301 142
= 42787 17587
refl 42786
law 42789
subst 42788 4096 22182 22212 42790
= 1 42787
spec 40062 127 40065
subst 42792 42786 42772 42793 42790
subst 42777 42786 42784 42791 42794
subst 42777 42784 42778 42785 42795
subst 42777 42778 42223 42783 42796
refl 42773
law 42798
subst 42776 42772 42223 42797 42799
* 18838 17575
spec 42749 17575 42750
* 4098 17575
* 4946 5478
* 1 5478
= 42804 42805
refl 42803
law 42807
subst 42806 4098 18838 22132 42808
= 1 42804
spec 20199 17575 42760
subst 42810 42803 42680 42811 42808
subst 42771 42803 42801 42809 42812
subst 42771 42801 42773 42802 42813
subst 42771 42773 42224 42800 42814
refl 42682
law 42816
subst 42770 42680 42224 42815 42817
subst 42686 42687 42616 42768 42818
* 291 42289
+ 42683 4948
= 42820 42821
spec 27004 17576 27005
spec 42822 42229 42823
subst 42679 42682 42616 42819 42824
refl 42676
law 42826
subst 42678 42670 42616 42825 42827
+ 1 42673
= 42674 42829
= 42672 1
* 51 17576
* 51 42229
+ 42832 42833
* 51 42261
* 51 42268
+ 42835 42836
= 42837 1
+ 17576 42833
+ 42261 42836
= 42840 42289
spec 56 42229 6746
refl 42839
law 42843
subst 42841 42833 42229 42842 42844
+ 1 42836
= 42837 42846
spec 56 17576 6746
refl 42834
law 42849
subst 42847 42832 17576 42848 42850
subst 42838 42839 42611 42845 42851
* 51 42289
+ 42835 55
= 42853 42854
* 51 8
+ 252 55
= 42856 42857
all 42858
spec 74 51 6746
spec 42859 17576 42860
spec 42855 42229 42861
subst 42831 42834 42611 42852 42862
refl 42671
law 42864
subst 42830 42669 42611 42863 42865
subst 42675 42676 42617 42828 42866
spec 41806 42611 41807
subst 42615 42671 42617 42867 42868
subst 42615 42617 42248 42668 42869
* 7056 41622
* 8281 41629
= 42872 41804
= 41629 1
* 1 21194
+ 64 42875
* 42876 127
* 5 21196
+ 17610 42878
* 42879 142
= 42880 1
* 42875 127
+ 17609 42882
* 17610 142
* 42878 142
+ 42884 42885
= 42886 1
+ 17576 42882
+ 42261 42885
= 42889 42289
= 42885 1
* 21194 127
* 1 42892
* 21196 142
* 5 42894
= 42895 59
= 42894 1
* 5 17462
* 17 2661
= 42899 70
spec 21076 127 21077
refl 42898
law 42902
subst 42900 17462 19679 42901 42903
spec 21249 127 21250
subst 42897 42898 42228 42904 42905
refl 42893
law 42907
subst 42896 42892 42228 42906 42908
* 42878 1
* 5 21247
= 42910 42911
spec 85 21194 17597
spec 42912 127 42913
subst 42891 42893 42229 42909 42914
refl 42888
law 42916
subst 42890 42882 42229 42915 42917
+ 1 42885
= 42886 42919
refl 42883
law 42921
subst 42920 17609 17576 17615 42922
subst 42887 42888 42611 42918 42923
* 42879 1
+ 17611 42910
= 42925 42926
+ 5483 5
* 42928 1
+ 20123 59
= 42929 42930
all 42931
spec 80 64 6746
spec 42932 42875 42933
spec 42927 127 42934
subst 42881 42883 42611 42924 42935
= 41629 17587
= 41628 1
+ 5 21194
* 42939 1
+ 17 21196
* 42941 5
= 42942 1
+ 59 42747
* 21196 5
+ 69 42945
= 42946 1
+ 64 42747
+ 17610 42945
+ 17610 1
= 42949 42950
= 42945 1
* 5 21082
* 17 21084
= 42954 1
* 64 291
spec 17613 291 17614
* 69 539
= 42958 21075
refl 469
law 42960
subst 42959 59 64 17619 42961
= 1 42958
spec 20008 1 20009
spec 84 291 42964
subst 42963 469 42953 42965 42961
subst 42955 469 42956 42962 42966
subst 42955 42956 42875 42957 42967
* 17 20576
= 42969 70
refl 42748
law 42971
subst 42970 4948 21082 21093 42972
spec 21249 1 21250
subst 42952 42748 42953 42973 42974
subst 42952 42953 42875 42968 42975
refl 42948
law 42977
subst 42951 42747 42875 42976 42978
+ 1 42945
= 42946 42980
refl 42944
law 42982
subst 42981 59 64 17619 42983
subst 42947 42948 42876 42979 42984
* 42941 1
+ 70 21247
= 42986 42987
* 150 1
+ 900 59
= 42989 42990
all 42991
spec 80 5 6746
spec 42992 21194 42993
spec 42988 1 42994
subst 42943 42944 42876 42985 42995
= 41628 64
= 40778 1
* 8281 5
* 8292 17
= 43000 1
+ 252 4946
+ 13828 21217
= 43003 1
+ 5 4946
+ 17 21217
= 43006 25
refl 43005
law 43008
subst 43007 4946 21194 21220 43009
= 43003 26977
spec 56 5 6746
refl 43002
law 43013
subst 43011 252 5 43012 43014
subst 43004 43005 42939 43010 43015
spec 41840 5 41841
subst 43001 43002 42939 43016 43017
= 40778 17601
refl 442
law 43020
subst 43019 441 8281 41464 43021
subst 42998 42999 42939 43018 43022
refl 41621
law 43024
subst 42997 442 42939 43023 43025
subst 42938 42940 42876 42996 43026
subst 42937 41621 42876 43027 42218
subst 42874 42877 42611 42936 43028
refl 42871
law 43030
subst 42873 41622 42611 43029 43031
* 1 41629
= 41630 43033
refl 41623
law 43035
subst 43034 363 7056 41511 43036
subst 42610 42871 42612 43032 43037
subst 42610 42612 42248 42870 43038
refl 42607
law 43040
subst 42609 41623 42248 43039 43041
+ 1 41630
= 41631 43043
= 41627 1
+ 42230 42232
* 8281 43046
+ 40037 42251
* 8292 43048
= 43049 1
+ 43046 42238
+ 43048 1
+ 40037 42381
= 43052 43053
spec 42601 42232 42602
spec 43054 42238 43055
* 51 43046
* 291 43046
+ 43057 43058
* 51 43048
* 539 43048
+ 43060 43061
= 43062 1
+ 43046 43058
+ 43048 43061
= 43065 43052
= 43061 1
+ 42237 42235
spec 42523 42235 42524
* 291 42230
* 291 42232
+ 43070 43071
* 539 40037
* 539 42251
+ 43073 43074
= 43075 1
+ 42237 43071
+ 42257 43074
= 43078 42521
= 43074 1
* 291 42231
* 1 43081
* 539 42250
* 5 43083
= 43084 59
= 43083 1
* 291 19767
* 5 43087
* 539 19827
* 17 43089
= 43090 70
= 43089 1
* 142 2660
* 278 36380
= 43094 4098
spec 21076 278 21077
refl 43093
law 43097
subst 43095 2660 19827 43096 43098
* 19694 278
* 19790 1
* 278 17055
= 43101 43102
spec 20200 291 20201
spec 43103 278 43104
* 36347 278
* 2645 291
= 43107 21082
spec 21076 142 21077
refl 43106
law 43110
subst 43108 36347 19694 43109 43111
= 1 43107
* 2645 1
* 539 4098
= 43114 43115
spec 21104 142 21105
spec 43116 278 43117
subst 43113 43106 43087 43118 43111
subst 43092 43106 43100 43112 43119
subst 43092 43100 43093 43105 43120
subst 43092 43093 42233 43099 43121
refl 43088
law 43123
subst 43091 43087 42233 43122 43124
* 21194 19767
spec 21249 19767 21250
* 4946 19767
* 21217 19827
* 1 19827
= 43129 43130
refl 43128
law 43132
subst 43131 4946 21194 21220 43133
= 1 43129
spec 21261 19767 21262
subst 43135 43128 43081 43136 43133
subst 43086 43128 43126 43134 43137
subst 43086 43126 43088 43127 43138
subst 43086 43088 42234 43125 43139
refl 43082
law 43141
subst 43085 43081 42234 43140 43142
* 21082 42231
spec 21087 42231 21088
* 4948 42231
* 20576 42250
* 1 42250
= 43147 43148
refl 43146
law 43150
subst 43149 4948 21082 21093 43151
= 1 43147
spec 21100 42231 21106
subst 43153 43146 43071 43154 43151
subst 43080 43146 43144 43152 43155
subst 43080 43144 43082 43145 43156
subst 43080 43082 42235 43143 43157
refl 43077
law 43159
subst 43079 43071 42235 43158 43160
+ 1 43074
= 43075 43162
= 43073 1
* 291 17581
* 1 43165
* 539 5473
* 5 43167
= 43168 59
= 43167 1
* 5 36347
* 17 2645
= 43172 70
refl 43171
law 43174
subst 43173 36347 19694 43109 43175
* 21194 142
spec 21249 142 21250
* 4946 142
* 21217 278
= 43180 18838
refl 43179
law 43182
subst 43181 4946 21194 21220 43183
= 1 43180
spec 21261 142 21262
subst 43185 43179 43165 43186 43183
subst 43170 43179 43177 43184 43187
subst 43170 43177 43171 43178 43188
subst 43170 43171 42236 43176 43189
refl 43166
law 43191
subst 43169 43165 42236 43190 43192
* 21082 17581
spec 21087 17581 21088
* 4948 17581
* 20576 5473
* 1 5473
= 43197 43198
refl 43196
law 43200
subst 43199 4948 21082 21093 43201
= 1 43197
spec 21100 17581 21106
subst 43203 43196 43070 43204 43201
subst 43164 43196 43194 43202 43205
subst 43164 43194 43166 43195 43206
subst 43164 43166 42237 43193 43207
refl 43072
law 43209
subst 43163 43070 42237 43208 43210
subst 43076 43077 43068 43161 43211
* 539 42307
+ 43073 17055
= 43213 43214
all 29238
spec 74 291 6746
spec 43216 42230 43217
spec 43215 42232 43218
subst 43067 43072 43068 43212 43219
subst 43067 43068 42238 43069 43220
refl 43064
law 43222
subst 43066 43058 42238 43221 43223
+ 1 43061
= 43062 43225
= 43060 1
* 51 42230
* 51 42232
+ 43228 43229
* 51 40037
* 51 42251
+ 43231 43232
= 43233 1
+ 42230 43229
+ 40037 43232
= 43236 42307
spec 56 42232 6746
refl 43235
law 43239
subst 43237 43229 42232 43238 43240
+ 1 43232
= 43233 43242
spec 56 42230 6746
refl 43230
law 43245
subst 43243 43228 42230 43244 43246
subst 43234 43235 43046 43241 43247
* 51 42307
+ 43231 55
= 43249 43250
spec 42859 42230 42860
spec 43251 42232 43252
subst 43227 43230 43046 43248 43253
refl 43059
law 43255
subst 43226 43057 43046 43254 43256
subst 43063 43064 43051 43224 43257
spec 41840 43046 41841
subst 43050 43059 43051 43258 43259
subst 43050 43051 42240 43056 43260
* 8281 41619
* 8292 41626
= 43263 41838
= 41626 1
* 1 22182
+ 64 43266
* 43267 142
+ 17610 21184
* 43269 278
= 43270 1
* 64 142
* 43266 142
+ 43272 43273
* 21184 278
+ 40077 43275
= 43276 1
+ 42230 43273
+ 40037 43275
= 43279 42307
= 43275 1
* 22182 142
* 1 43282
* 21058 278
* 5 43284
= 43285 59
= 43284 1
* 5 19988
* 17 2660
= 43289 70
spec 22130 142 22131
refl 43288
law 43292
subst 43290 19988 19767 43291 43293
spec 40052 142 40053
subst 43287 43288 42231 43294 43295
refl 43283
law 43297
subst 43286 43282 42231 43296 43298
* 21184 1
* 5 21124
= 43300 43301
spec 85 22182 17597
spec 43302 142 43303
subst 43281 43283 42232 43299 43304
refl 43278
law 43306
subst 43280 43273 42232 43305 43307
+ 1 43275
= 43276 43309
spec 17613 142 17614
refl 43274
law 43312
subst 43310 43272 42230 43311 43313
subst 43277 43278 43046 43308 43314
* 43269 1
+ 17611 43300
= 43316 43317
spec 42932 43266 42933
spec 43318 142 43319
subst 43271 43274 43046 43315 43320
= 41626 18838
= 41625 1
+ 1 18838
* 5 43324
* 17 42939
= 43326 1
* 5 18838
+ 59 43328
+ 69 21195
= 43330 1
+ 64 43328
+ 17610 21195
= 43333 42950
= 21195 1
* 64 278
spec 17613 278 17614
= 21203 21082
refl 1897
law 43339
subst 43338 59 64 17619 43340
= 1 21203
spec 84 278 42964
subst 43342 1897 43328 43343 43340
subst 43335 1897 43336 43341 43344
subst 43335 43336 43266 43337 43345
refl 43332
law 43347
subst 43334 43328 43266 43346 43348
+ 1 21195
= 43330 43350
refl 43329
law 43352
subst 43351 59 64 17619 43353
subst 43331 43332 43267 43349 43354
* 127 8
+ 163 900
= 43356 43357
all 43358
spec 74 5 6746
spec 43359 1 43360
spec 72 18838 43361
subst 43327 43329 43267 43355 43362
= 41625 70
= 442 1
* 7056 1
= 42999 1
+ 55 4098
= 43002 1
+ 1 4098
= 43005 8
refl 43370
law 43372
subst 43371 4098 18838 22132 43373
= 43002 22136
refl 43368
law 43376
subst 43375 55 1 18870 43377
subst 43369 43370 43324 43374 43378
spec 41806 1 41807
subst 43367 43368 43324 43379 43380
= 442 64
refl 12146
law 43383
subst 43382 363 7056 41511 43384
subst 43365 43366 43324 43381 43385
refl 41618
law 43387
subst 43364 12146 43324 43386 43388
subst 43323 43325 43267 43363 43389
subst 43322 41618 43267 43390 41978
subst 43265 43268 43046 43321 43391
refl 43262
law 43393
subst 43264 41619 43046 43392 43394
* 1 41626
= 41627 43396
refl 41620
law 43398
subst 43397 441 8281 41464 43399
subst 43045 43262 43047 43395 43400
subst 43045 43047 42240 43261 43401
refl 41624
law 43403
subst 43044 41620 42240 43402 43404
subst 41632 42607 42249 43042 43405
subst 41632 42249 42244 42606 43406
subst 42245 41624 42244 43407 43404
* 5 19827
* 1 43409
+ 43410 42875
+ 43266 43411
+ 64 43412
* 43413 22101
* 17 42252
* 5 43415
+ 43416 42878
+ 21184 43417
+ 17610 43418
* 43419 26138
= 43420 1
+ 17576 42230
+ 43422 42276
+ 42261 40037
+ 43424 42281
= 43425 1
+ 43424 1
= 43427 42341
spec 42664 42230 42665
spec 43428 42276 43429
subst 43426 42286 42244 42339 43430
* 64 22101
* 43412 22101
+ 43432 43433
* 17610 26138
* 43418 26138
+ 43435 43436
= 43437 1
+ 43422 43433
+ 43424 43436
= 43440 43427
= 43436 1
+ 42224 42232
+ 43443 42353
+ 42263 42251
+ 43445 42358
= 43446 1
+ 43445 1
= 43448 42407
* 127 19790
* 17 43450
+ 43451 5
+ 43452 1
+ 43451 8
= 43453 43454
all 43455
spec 23 42224 6746
spec 43456 42232 43457
spec 43449 42353 43458
subst 43447 42370 42276 42405 43459
* 43266 22101
* 43411 22101
+ 43461 43462
* 21184 26138
* 43417 26138
+ 43464 43465
= 43466 1
+ 43443 43462
+ 43445 43465
= 43469 43448
= 43465 1
+ 42227 42235
+ 43472 42427
+ 42266 42255
+ 43474 42432
= 43475 1
+ 43474 1
= 43477 42475
* 278 42459
* 127 43479
* 17 43480
+ 43481 5
+ 43482 1
+ 43481 8
= 43483 43484
all 43485
spec 23 42227 6746
spec 43486 42235 43487
spec 43478 42427 43488
subst 43476 42451 42353 42473 43489
* 43410 22101
* 42875 22101
+ 43491 43492
* 43416 26138
* 42878 26138
+ 43494 43495
= 43496 1
+ 43472 43492
+ 43474 43495
= 43499 43477
= 43495 1
* 42875 142
+ 42882 43502
* 42878 278
+ 42885 43504
= 43505 1
+ 42229 43502
+ 42268 43504
= 43508 42305
= 43504 1
* 1 43177
* 21196 278
* 5 43512
= 43513 59
= 43512 1
subst 43515 43171 42236 43176 43178
refl 43511
law 43517
subst 43514 43177 42236 43516 43518
spec 42912 142 42913
subst 43510 43511 42237 43519 43520
refl 43507
law 43522
subst 43509 43502 42237 43521 43523
+ 1 43504
= 43505 43525
refl 43503
law 43527
subst 43526 42882 42229 42915 43528
subst 43506 43507 42427 43524 43529
* 42878 143
+ 42885 42910
= 43531 43532
* 17 29186
* 43534 8
* 43534 5
* 43534 1
+ 43536 43537
= 43535 43538
all 43539
spec 74 42875 6746
spec 43540 127 43541
spec 43533 142 43542
subst 43501 43503 42427 43530 43543
refl 43498
law 43545
subst 43500 43492 42427 43544 43546
+ 1 43495
= 43496 43548
= 43494 1
* 43410 127
* 43410 142
+ 43551 43552
* 43416 142
* 43416 278
+ 43554 43555
= 43556 1
+ 42227 43552
+ 42266 43555
= 43559 42303
= 43555 1
* 43409 142
* 1 43562
* 43415 278
* 5 43564
= 43565 59
= 43564 1
* 19827 142
* 5 43568
* 42252 278
* 17 43570
= 43571 70
= 43570 1
* 278 19694
* 291 19790
= 43575 1
* 19767 291
* 19827 1
* 278 4948
= 43578 43579
spec 20200 278 20201
spec 43580 291 43581
* 19988 291
* 2660 539
= 43584 21075
refl 43583
law 43586
subst 43585 19988 19767 43291 43587
= 1 43584
* 2660 1
* 291 4098
= 43590 43591
spec 40063 142 40064
spec 43592 291 43593
subst 43589 43583 43574 43594 43587
subst 43576 43583 43577 43588 43595
subst 43576 43577 42233 43582 43596
* 278 36347
* 291 2645
= 43599 4948
refl 43598
law 43601
subst 43600 36347 19694 43109 43602
* 42252 1
* 291 17055
= 43604 43605
spec 40063 291 40064
spec 43606 142 43607
subst 43573 43598 43574 43603 43608
subst 43573 43574 42233 43597 43609
refl 43569
law 43611
subst 43572 43568 42233 43610 43612
* 43415 1
* 17 43604
= 43614 43615
spec 20008 19827 20009
spec 43616 142 43617
subst 43567 43569 42234 43613 43618
refl 43563
law 43620
subst 43566 43562 42234 43619 43621
* 43416 1
* 5 43614
= 43623 43624
spec 85 43409 17597
spec 43625 142 43626
subst 43561 43563 42235 43622 43627
refl 43558
law 43629
subst 43560 43552 42235 43628 43630
+ 1 43555
= 43556 43632
= 43554 1
* 43409 127
* 1 43635
* 43415 142
* 5 43637
= 43638 59
= 43637 1
* 19827 127
* 5 43641
* 42252 142
* 17 43643
= 43644 70
= 43643 1
* 278 17462
* 291 2661
= 43648 4948
refl 43647
law 43650
subst 43649 17462 19679 42901 43651
spec 43606 127 43607
subst 43646 43647 42697 43652 43653
subst 43646 42697 42225 42724 43654
refl 43642
law 43656
subst 43645 43641 42225 43655 43657
spec 43616 127 43617
subst 43640 43642 42226 43658 43659
refl 43636
law 43661
subst 43639 43635 42226 43660 43662
spec 43625 127 43626
subst 43634 43636 42227 43663 43664
refl 43553
law 43666
subst 43633 43551 42227 43665 43667
subst 43557 43558 43472 43631 43668
* 43416 143
+ 43554 43623
= 43670 43671
* 127 42459
* 17 43673
* 43674 8
* 43674 5
* 43674 1
+ 43676 43677
= 43675 43678
all 43679
spec 74 43410 6746
spec 43680 127 43681
spec 43672 142 43682
subst 43550 43553 43472 43669 43683
refl 43493
law 43685
subst 43549 43491 43472 43684 43686
subst 43497 43498 43473 43547 43687
* 43417 1
+ 43623 42910
= 43689 43690
+ 43674 5
* 43692 1
+ 43677 59
= 43693 43694
all 43695
spec 80 43410 6746
spec 43696 42875 43697
spec 43691 22101 43698
subst 43471 43493 43473 43688 43699
subst 43471 43473 42353 43490 43700
refl 43468
law 43702
subst 43470 43462 42353 43701 43703
+ 1 43465
= 43466 43705
= 43464 1
* 43266 127
+ 43708 43273
* 21184 142
+ 43710 43275
= 43711 1
+ 42224 43273
+ 42263 43275
= 43714 42296
refl 43713
law 43716
subst 43715 43273 42232 43305 43717
= 43711 43309
= 43710 1
* 1 42784
* 21058 142
* 5 43722
= 43723 59
= 43722 1
subst 43725 42778 42223 42783 42785
refl 43721
law 43727
subst 43724 42784 42223 43726 43728
spec 43302 127 43303
subst 43720 43721 42224 43729 43730
refl 43709
law 43732
subst 43719 43708 42224 43731 43733
subst 43712 43713 43443 43718 43734
* 21184 143
+ 43710 43300
= 43736 43737
* 17 21125
* 43739 8
* 43739 5
* 43739 1
+ 43741 43742
= 43740 43743
all 43744
spec 74 43266 6746
spec 43745 127 43746
spec 43738 142 43747
subst 43707 43709 43443 43735 43748
refl 43463
law 43750
subst 43706 43461 43443 43749 43751
subst 43467 43468 43444 43704 43752
* 43418 1
+ 43300 43689
= 43754 43755
+ 43739 5
* 43757 1
+ 43742 59
= 43758 43759
all 43760
spec 80 43266 6746
spec 43761 43411 43762
spec 43756 22101 43763
subst 43442 43463 43444 43753 43764
subst 43442 43444 42276 43460 43765
refl 43439
law 43767
subst 43441 43433 42276 43766 43768
+ 1 43436
= 43437 43770
= 43435 1
+ 17609 43272
+ 42884 40077
= 43774 1
+ 17576 43272
+ 42261 40077
= 43777 42289
refl 43776
law 43779
subst 43778 43272 42230 43311 43780
+ 1 40077
= 43774 43782
refl 43773
law 43784
subst 43783 17609 17576 17615 43785
subst 43775 43776 43422 43781 43786
* 17610 143
+ 42884 17611
= 43788 43789
* 5483 8
* 5483 5
+ 43792 20123
= 43791 43793
all 43794
spec 74 64 6746
spec 43795 127 43796
spec 43790 142 43797
subst 43772 43773 43422 43787 43798
refl 43434
law 43800
subst 43771 43432 43422 43799 43801
subst 43438 43439 43423 43769 43802
* 43419 1
+ 17611 43754
= 43804 43805
spec 42932 43412 42933
spec 43806 22101 43807
subst 43421 43434 43423 43803 43808
subst 43421 43423 42244 43431 43809
* 43413 760
* 43419 2043
= 43812 43804
spec 18905 127 18906
refl 43811
law 43815
subst 43813 760 22101 43814 43816
* 1 2043
= 41616 43818
= 41615 1
* 42939 43324
* 42941 42939
= 43822 1
+ 43267 43411
+ 43269 1
+ 21184 1
+ 17610 43826
= 43825 43827
+ 42928 1
+ 5483 8
= 43829 43830
all 43831
spec 23 64 6746
spec 43832 43266 43833
spec 43828 43411 43834
* 21194 43324
+ 43325 43836
* 21196 42939
+ 43326 43838
= 43839 1
+ 43267 43836
+ 43269 43838
= 43842 43825
= 43838 1
+ 42875 43410
+ 42878 1
+ 1 42878
= 43846 43847
spec 15 42875 6746
spec 43848 43410 43849
* 21194 18838
+ 42747 43851
* 21196 21194
+ 42945 43853
= 43854 1
+ 42875 43851
+ 42878 43853
= 43857 43846
= 43853 1
* 5 43130
* 5 42252
* 17 43861
= 43862 1
* 64 19827
spec 17613 19827 17614
* 59 19827
* 69 42252
* 1 42252
= 43867 43868
refl 43866
law 43870
subst 43869 59 64 17619 43871
= 1 43867
spec 84 19827 42964
subst 43873 43866 43860 43874 43871
subst 43863 43866 43864 43872 43875
subst 43863 43864 43410 43865 43876
* 291 18838
* 5 43878
* 539 21194
* 17 43880
= 43881 70
= 43880 1
* 1 2660
* 5 36380
= 43885 59
refl 43884
law 43887
subst 43886 2660 19827 43096 43888
* 21082 278
spec 21087 278 21088
* 4948 278
* 20576 291
= 43893 21082
refl 43892
law 43895
subst 43894 4948 21082 21093 43896
= 1 43893
spec 21100 278 21106
subst 43898 43892 43878 43899 43896
subst 43883 43892 43890 43897 43900
subst 43883 43890 43884 43891 43901
subst 43883 43884 43130 43889 43902
refl 43879
law 43904
subst 43882 43878 43130 43903 43905
spec 21249 18838 21250
subst 43859 43879 43860 43906 43907
subst 43859 43860 43410 43877 43908
refl 43856
law 43910
subst 43858 43851 43410 43909 43911
+ 1 43853
= 43854 43913
refl 43852
law 43915
subst 43914 42747 42875 42976 43916
subst 43855 43856 43845 43912 43917
* 21196 8
+ 42945 21247
= 43919 43920
* 29186 8
* 29186 5
* 29186 1
+ 43923 43924
= 43922 43925
all 43926
spec 74 21194 6746
spec 43927 1 43928
spec 43921 18838 43929
subst 43844 43852 43845 43918 43930
subst 43844 43845 43411 43850 43931
refl 43841
law 43933
subst 43843 43836 43411 43932 43934
+ 1 43838
= 43839 43936
refl 43837
law 43938
subst 43937 43325 43267 43363 43939
subst 43840 43841 43824 43935 43940
spec 42988 43324 42994
subst 43823 43837 43824 43941 43942
subst 43823 43824 43413 43835 43943
* 42939 12146
* 42941 442
= 43946 42986
refl 43945
law 43948
subst 43947 12146 43324 43386 43949
* 1 442
= 41615 43951
refl 40776
law 43953
subst 43952 442 42939 43023 43954
subst 43820 43945 43821 43950 43955
subst 43820 43821 43413 43944 43956
refl 40777
law 43958
subst 43819 40776 43413 43957 43959
subst 41617 43811 43414 43817 43960
subst 41617 43414 42244 43810 43961
subst 41617 42244 41624 43408 43962
subst 41617 41624 40778 42222 43963
mp 40779 41614 43964
mp 40775 6746 43965
intro 43966
gen 43967
mp 17270 17271 43968
intro 43969
dne 43970
mp 40744 6746 43971
intro 43972
gen 43973
mp 17270 17271 43974
intro 43975
dne 43976
mp 40712 6746 43977
intro 43978
gen 43979
mp 17270 17271 43980
intro 43981
dne 43982
intro 43983
intro 43984
intro 43985
gen 43986
gen 43987
gen 43988
gen 43989
gen 43990
mp 2081 40687 43991
intro 43992
mp 1577 6746 6746
intro 43994
intro 43995
mp 1579 6746 43996
intro 43997
dne 43998
spec 1511 127 6746
mp 1441 44000 6746
intro 44001
mp 1513 43999 44002
= 40034 127
= 40035 142
* 2580 539
= 44006 278
* 19988 432
= 44008 291
* 2660 288
= 44010 1
= 290 1525
imp 44012 89
all 44013
imp 44014 89
+ 1530 288
= 17 44016
imp 44017 89
all 44018
imp 44019 89
imp 44020 89
imp 44015 44021
imp 44022 89
imp 44023 89
imp 1521 44024
imp 44025 89
imp 44026 89
imp 319 44027
imp 44028 89
imp 44029 89
all 44030
imp 44031 89
imp 44032 89
all 44033
imp 44034 89
= 4982 3902
imp 44036 89
all 44037
imp 44038 89
+ 3907 640
= 17 44040
imp 44041 89
all 44042
imp 44043 89
imp 44044 89
imp 44039 44045
imp 44046 89
imp 44047 89
imp 3900 44048
imp 44049 89
imp 44050 89
imp 319 44051
imp 44052 89
imp 44053 89
all 44054
imp 44055 89
imp 44056 89
all 44057
imp 44058 89
= 440 3902
imp 44060 89
all 44061
imp 44062 89
+ 3907 127
= 17 44064
imp 44065 89
all 44066
imp 44067 89
imp 44068 89
imp 44063 44069
imp 44070 89
imp 44071 89
imp 3900 44072
imp 44073 89
imp 44074 89
imp 319 44075
imp 44076 89
imp 44077 89
all 44078
imp 44079 89
imp 44080 89
all 44081
imp 44082 89
imp 44083 24640
imp 44059 44084
= 440 368
imp 44086 89
all 44087
imp 44088 89
+ 373 127
= 17 44090
imp 44091 89
all 44092
imp 44093 89
imp 44094 89
imp 44089 44095
imp 44096 89
imp 44097 89
imp 362 44098
imp 44099 89
imp 44100 89
imp 319 44101
imp 44102 89
imp 44103 89
all 44104
imp 44105 89
imp 44106 89
all 44107
imp 44108 89
imp 44109 119
imp 14954 44110
all 44111
spec 1803 640 6746
spec 44112 291 44113
spec 44085 17 44114
mp 44035 44115 6746
mp 1550 44116 6746
refl 291
law 44118
subst 17007 291 17 44117 44119
* 18838 288
= 44121 127
= 2746 406
imp 44123 89
all 44124
imp 44125 89
+ 411 432
= 17 44127
imp 44128 89
all 44129
imp 44130 89
imp 44131 89
imp 44126 44132
imp 44133 89
imp 44134 89
imp 401 44135
imp 44136 89
imp 44137 89
imp 319 44138
imp 44139 89
imp 44140 89
all 44141
imp 44142 89
imp 44143 89
all 44144
imp 44145 89
= 440 1525
imp 44147 89
all 44148
imp 44149 89
+ 1530 127
= 17 44151
imp 44152 89
all 44153
imp 44154 89
imp 44155 89
imp 44150 44156
imp 44157 89
imp 44158 89
imp 1521 44159
imp 44160 89
imp 44161 89
imp 319 44162
imp 44163 89
imp 44164 89
all 44165
imp 44166 89
imp 44167 89
all 44168
imp 44169 89
imp 44170 13964
imp 44035 44171
imp 44083 119
imp 14721 44173
all 44174
spec 1803 288 6746
spec 44175 278 44176
spec 44172 5 44177
mp 44146 44178 6746
mp 431 44179 6746
refl 278
law 44181
subst 16943 278 5 44180 44182
* 70 288
= 44184 127
= 1503 658
imp 44186 89
all 44187
imp 44188 89
+ 663 539
= 17 44190
imp 44191 89
all 44192
imp 44193 89
imp 44194 89
imp 44189 44195
imp 44196 89
imp 44197 89
imp 1872 44198
imp 44199 89
imp 44200 89
imp 319 44201
imp 44202 89
imp 44203 89
all 44204
imp 44205 89
imp 44206 89
all 44207
imp 44208 89
= 2746 1840
imp 44210 89
all 44211
imp 44212 89
+ 1845 432
= 17 44214
imp 44215 89
all 44216
imp 44217 89
imp 44218 89
imp 44213 44219
imp 44220 89
imp 44221 89
imp 1837 44222
imp 44223 89
imp 44224 89
imp 319 44225
imp 44226 89
imp 44227 89
all 44228
imp 44229 89
imp 44230 89
all 44231
imp 44232 89
imp 17543 15846
imp 44233 44234
= 440 406
imp 44236 89
all 44237
imp 44238 89
+ 411 127
= 17 44240
imp 44241 89
all 44242
imp 44243 89
imp 44244 89
imp 44239 44245
imp 44246 89
imp 44247 89
imp 401 44248
imp 44249 89
imp 44250 89
imp 319 44251
imp 44252 89
imp 44253 89
all 44254
imp 44255 89
imp 44256 89
all 44257
imp 44258 89
imp 44259 119
imp 431 44260
all 44261
spec 1803 539 6746
spec 44262 142 44263
spec 44235 1 44264
mp 44209 44265 6746
= 303 18523
+ 1 432
= 18713 44268
= 142 432
imp 44269 44270
spec 37309 539 37310
spec 44271 288 44272
= 18285 1
= 1 18640
refl 18523
law 44276
subst 44275 18523 640 6746 44277
subst 44274 640 18523 44278 6746
mp 44267 44273 44279
subst 18513 127 539 44280 6746
mp 17385 44266 44281
subst 5659 142 1 44282 12746
subst 44185 1 142 44283 6746
subst 44122 5 278 44183 44284
subst 44011 17 291 44120 44285
intro 44286
mp 1552 6746 6746
intro 44288
intro 44289
mp 1554 6746 44290
intro 44291
dne 44292
mp 1552 44287 44293
intro 44294
mp 468 6746 6746
intro 44296
intro 44297
mp 1554 6746 44298
intro 44299
dne 44300
mp 468 44295 44301
intro 44302
mp 1555 6746 6746
intro 44304
intro 44305
mp 1557 6746 44306
intro 44307
dne 44308
mp 1555 44303 44309
intro 44310
mp 431 6746 6746
intro 44312
intro 44313
mp 1557 6746 44314
intro 44315
dne 44316
mp 431 44311 44317
intro 44318
mp 1558 6746 6746
intro 44320
intro 44321
mp 1560 6746 44322
intro 44323
dne 44324
mp 1558 44319 44325
intro 44326
mp 1550 6746 6746
intro 44328
intro 44329
mp 1560 6746 44330
intro 44331
dne 44332
mp 1550 44327 44333
intro 44334
mp 1561 6746 6746
intro 44336
intro 44337
mp 1563 6746 44338
intro 44339
dne 44340
mp 1561 44335 44341
intro 44342
mp 1514 6746 6746
intro 44344
intro 44345
mp 1563 6746 44346
intro 44347
dne 44348
mp 1514 44343 44349
intro 44350
mp 1564 44351 6746
mp 44009 6746 44352
intro 44353
gen 44354
mp 1566 6746 44355
intro 44356
dne 44357
mp 44007 6746 44358
intro 44359
gen 44360
mp 1569 6746 44361
intro 44362
dne 44363
mp 44005 6746 44364
intro 44365
gen 44366
mp 1572 6746 44367
intro 44368
dne 44369
mp 44004 6746 44370
intro 44371
gen 44372
mp 1575 44003 44373
intro 44374
dne 44375
intro 44376
intro 44377
intro 44378
intro 44379
intro 44380
gen 44381
gen 44382
gen 44383
gen 44384
gen 44385
gen 44386
gen 44387
mp 1816 43993 44388
intro 44389
= 403 3297
imp 44391 89
all 44392
imp 44393 89
+ 3302 142
= 17 44395
imp 44396 89
all 44397
imp 44398 89
imp 44399 89
imp 44394 44400
imp 44401 89
imp 44402 89
imp 19174 44403
imp 44404 89
imp 44405 89
imp 319 44406
imp 44407 89
imp 44408 89
all 44409
imp 44410 89
imp 44411 89
all 44412
imp 44413 89
imp 19198 119
imp 44414 44415
all 44416
all 44417
imp 1803 44418
all 44419
imp 1703 119
imp 1644 44421
all 44422
all 44423
ind 1803
spec 1705 5 6746
mp 1644 44426 6746
subst 2596 51 1 40647 44427
intro 44428
intro 44429
gen 44430
gen 44431
mp 44424 44425 44432
= 17 949
imp 44434 89
imp 468 44435
imp 44436 89
imp 44437 89
all 44438
= 184 769
imp 44440 89
all 44441
imp 44442 89
imp 44443 359
all 44444
all 44445
imp 30515 89
imp 44446 44447
imp 44448 89
imp 44449 89
imp 319 44450
imp 44451 89
imp 44452 89
all 44453
imp 44454 89
imp 44455 89
all 44456
imp 44457 89
= 5 1196
imp 44459 89
imp 18125 44460
imp 44461 89
imp 44462 89
all 44463
imp 44464 89
imp 44458 44465
spec 1774 17 6746
spec 44466 5 44467
mp 44414 44468 6746
= 17 1196
imp 44470 89
imp 18125 44471
imp 44472 89
imp 44473 89
all 44474
imp 11451 89
imp 44446 44476
imp 44477 89
imp 44478 89
imp 319 44479
imp 44480 89
imp 44481 89
all 44482
imp 44483 89
imp 44484 89
all 44485
imp 44486 89
imp 30779 359
all 44488
all 44489
imp 12332 89
imp 44490 44491
imp 44492 89
imp 44493 89
imp 319 44494
imp 44495 89
imp 44496 89
all 44497
imp 44498 89
imp 44499 89
all 44500
imp 44501 89
= 5 12146
imp 44503 89
imp 17268 44504
imp 44505 89
imp 44506 89
all 44507
imp 44508 89
imp 44502 44509
spec 1774 127 6746
spec 44510 5 44511
mp 44487 44512 6746
= 19259 1
mp 44470 6746 6746
intro 44515
intro 44516
mp 44472 6746 44517
intro 44518
dne 44519
subst 2482 17 1196 44520 11046
= 19259 12146
imp 17268 2596
imp 796 44523
imp 17745 119
imp 2164 44525
all 44526
spec 44527 5 6746
spec 44524 1 44528
= 127 1193
imp 44530 89
imp 831 44531
mp 831 6746 6746
intro 44533
intro 44534
mp 44532 6746 44535
intro 44536
dne 44537
mp 831 44529 44538
mp 18125 6746 6746
intro 44540
intro 44541
mp 44472 6746 44542
intro 44543
dne 44544
mp 18125 44539 44545
refl 1193
law 44547
subst 44522 5 1 44546 44548
subst 44514 1196 17 44521 44549
mp 44530 6746 6746
intro 44551
intro 44552
mp 44532 6746 44553
intro 44554
dne 44555
subst 13357 1193 17 44550 44556
mp 22276 6746 44557
intro 44558
gen 44559
mp 44475 44513 44560
intro 44561
dne 44562
mp 37 6746 44563
intro 44564
gen 44565
mp 44439 44469 44566
intro 44567
dne 44568
intro 44569
intro 44570
gen 44571
gen 44572
intro 44573
gen 44574
mp 44420 44433 44575
mp 1804 44390 44576
intro 44577
imp 44439 89
= 127 1196
imp 44580 89
imp 18125 44581
imp 44582 89
imp 44583 89
all 44584
imp 44585 89
s 19259
= 7 44587
imp 44588 89
all 44589
imp 44590 89
* 1 44587
+ 44592 5
= 127 44593
imp 44594 89
all 44595
imp 44596 89
imp 44597 89
imp 44591 44598
imp 44599 89
imp 44600 89
all 44601
= 278 332
imp 44603 89
all 44604
imp 44605 89
imp 44606 89
imp 330 44607
imp 44608 89
imp 44609 89
all 44610
imp 44611 89
all 44612
spec 981 5 6746
spec 44613 1 44614
spec 979 127 44615
= 142 12146
imp 44617 89
imp 17268 44618
imp 44619 89
imp 44620 89
all 44621
imp 44622 89
spec 44621 1 6746
= 142 312
imp 44625 89
all 44626
imp 44627 89
imp 44628 89
imp 311 44629
imp 44630 89
= 291 351
imp 44632 89
all 44633
imp 44634 89
imp 44635 89
imp 349 44636
imp 44637 89
imp 27353 44638
imp 436 44639
all 44640
all 44641
= 184 443
imp 44643 89
all 44644
imp 44645 89
+ 448 17
= 142 44647
imp 44648 89
all 44649
imp 44650 89
imp 44651 89
imp 44646 44652
imp 44653 89
imp 44654 89
imp 44642 44655
imp 44656 89
imp 44657 89
imp 44631 44658
imp 44659 89
imp 44660 89
all 44661
imp 44662 89
spec 18123 17 6746
= 307 13829
imp 44665 89
all 44666
imp 44667 89
+ 13834 51
= 127 44669
imp 44670 89
all 44671
imp 44672 89
imp 44673 89
imp 44668 44674
imp 44675 89
* 343 142
s 44677
= 342 44678
imp 44679 89
all 44680
imp 44681 89
* 1 44678
+ 44683 340
= 278 44684
imp 44685 89
all 44686
imp 44687 89
imp 44688 89
imp 44682 44689
imp 44690 89
imp 1369 44691
imp 1734 44692
all 44693
all 44694
imp 44695 44601
imp 44696 89
imp 44697 89
imp 44676 44698
imp 44699 89
spec 44661 5 6746
mp 44676 6746 6746
= 7 1029
imp 44703 89
all 44704
imp 44705 89
+ 31417 5
= 291 44707
imp 44708 89
all 44709
imp 44710 89
imp 44711 89
imp 44706 44712
imp 44713 89
+ 18326 1
= 44715 31427
imp 44716 89
all 44717
imp 44718 89
+ 31432 11348
= 291 44720
imp 44721 89
all 44722
imp 44723 89
imp 44724 89
imp 44719 44725
imp 44726 89
imp 44714 44727
imp 38771 44728
* 343 291
s 44730
= 342 44731
imp 44732 89
all 44733
imp 44734 89
* 1 44731
+ 44736 340
= 539 44737
imp 44738 89
all 44739
imp 44740 89
imp 44741 89
imp 44735 44742
imp 44743 89
imp 1156 44744
imp 30779 44745
all 44746
spec 44747 5 6746
spec 44729 1 44748
imp 15778 15784
imp 4376 44750
spec 26002 291 26003
spec 44751 441 44752
mp 1734 44753 6746
mp 15774 44754 15792
mp 12470 44749 44755
mp 1369 44756 6746
intro 44757
intro 44758
gen 44759
gen 44760
mp 44695 6746 44761
mp 44600 44762 6746
intro 44763
mp 44697 44702 44764
intro 44765
mp 44700 44701 44766
intro 44767
mp 44663 44664 44768
intro 44769
mp 18125 6746 44770
+ 1739 1
* 549 17
s 44773
= 44772 44774
imp 44775 89
all 44776
imp 44777 89
* 1 44774
+ 44779 1738
= 127 44780
imp 44781 89
all 44782
imp 44783 89
imp 44784 89
imp 44778 44785
imp 44786 89
= 403 44774
imp 44788 89
all 44789
imp 44790 89
+ 44779 142
= 127 44792
imp 44793 89
all 44794
imp 44795 89
imp 44796 89
imp 44791 44797
imp 44798 89
= 7 15070
imp 44800 89
all 44801
imp 44802 89
+ 15075 5
= 142 44804
imp 44805 89
all 44806
imp 44807 89
imp 44808 89
imp 44803 44809
imp 44810 89
imp 44811 13357
imp 15818 44812
= 184 15820
imp 44814 89
all 44815
imp 44816 89
+ 15825 17
= 278 44818
imp 44819 89
all 44820
imp 44821 89
imp 44822 89
imp 44817 44823
imp 44824 89
imp 15845 119
imp 44825 44826
all 44827
imp 44714 119
imp 31425 44829
all 44830
all 44831
= 539 280
imp 44833 89
all 44834
imp 44835 89
imp 44836 89
imp 277 44837
imp 44838 89
= 539 1242
imp 44840 89
all 44841
imp 44842 89
imp 44843 89
imp 1241 44844
imp 44845 89
imp 44846 119
imp 44839 44847
all 44848
all 44849
all 44850
spec 1255 17 6746
spec 44851 5 44852
spec 44832 402 44853
spec 44828 127 44854
spec 44813 1196 44855
mp 44799 44856 6746
= 364 363
imp 44858 89
all 44859
imp 44860 89
= 639 441
imp 44862 89
all 44863
imp 44864 89
= 7 15055
imp 44866 89
all 44867
imp 44868 89
+ 15060 5
= 142 44870
imp 44871 89
all 44872
imp 44873 89
imp 44874 89
imp 44869 44875
imp 44876 89
+ 443 1
= 44878 15070
imp 44879 89
all 44880
imp 44881 89
+ 15075 442
= 142 44883
imp 44884 89
all 44885
imp 44886 89
imp 44887 89
imp 44882 44888
imp 44889 89
imp 44877 44890
imp 44865 44891
imp 12470 44692
all 44893
spec 44894 142 6746
spec 44892 1 44895
spec 107 402 6746
mp 44861 44896 44897
mp 44600 44898 6746
mp 44787 44857 44899
mp 44580 44771 44900
intro 44901
mp 44583 44624 44902
intro 44903
mp 44623 6746 44904
intro 44905
gen 44906
mp 44602 44616 44907
intro 44908
dne 44909
intro 44910
mp 1720 6746 15977
intro 44912
dne 44913
mp 1718 44911 44914
intro 44915
mp 1401 6746 6746
intro 44917
intro 44918
mp 1720 6746 44919
intro 44920
dne 44921
mp 1401 44916 44922
intro 44923
mp 1721 6746 6746
intro 44925
intro 44926
mp 1723 6746 44927
intro 44928
dne 44929
mp 1721 44924 44930
intro 44931
mp 319 6746 6746
intro 44933
intro 44934
mp 1723 6746 44935
intro 44936
dne 44937
mp 319 44932 44938
intro 44939
mp 1724 44940 6746
mp 44586 6746 44941
intro 44942
gen 44943
mp 1726 6746 44944
intro 44945
dne 44946
mp 44579 6746 44947
intro 44948
gen 44949
mp 1729 6746 44950
intro 44951
dne 44952
intro 44953
gen 44954
gen 44955
mp 1775 44578 44956
intro 44957
spec 13856 51 13906
mp 1691 44959 6746
mp 319 44960 6746
intro 44961
mp 1693 6746 13921
intro 44963
dne 44964
mp 1691 44962 44965
intro 44966
mp 871 6746 6746
intro 44968
intro 44969
mp 1693 6746 44970
intro 44971
dne 44972
mp 871 44967 44973
intro 44974
mp 1694 6746 6746
intro 44976
intro 44977
mp 1696 6746 44978
intro 44979
dne 44980
mp 1694 44975 44981
intro 44982
mp 1696 6746 44935
intro 44984
dne 44985
mp 319 44983 44986
intro 44987
mp 1697 44988 6746
mp 13405 6746 44989
intro 44990
gen 44991
mp 1699 6746 44992
intro 44993
dne 44994
mp 4260 6746 44995
intro 44996
gen 44997
mp 1702 6746 44998
intro 44999
dne 45000
intro 45001
gen 45002
mp 1706 44958 45003
intro 45004
imp 219 89
spec 1187 1 6746
spec 1186 5 45007
mp 45006 45008 6746
mp 201 6746 45009
intro 45010
dne 45011
intro 45012
gen 45013
gen 45014
mp 1679 45005 45015
intro 45016
imp 868 1593
= 1595 278
imp 796 1653
imp 45020 89
imp 45021 89
imp 45019 45022
imp 45023 89
imp 45024 89
all 45025
imp 45026 89
imp 45027 89
all 45028
imp 45029 89
imp 45030 89
all 45031
imp 45032 89
imp 45033 89
all 45034
imp 45035 89
imp 16822 45036
imp 45037 89
imp 45018 45038
imp 45039 89
* 55 51
= 45041 1
= 10973 5
= 11064 17
= 45041 5
= 440 0
imp 45046 89
all 45047
imp 45048 89
imp 45049 1593
= 1595 291
imp 1476 1653
imp 45052 89
imp 45053 89
imp 45051 45054
imp 45055 89
imp 45056 89
all 45057
imp 45058 89
imp 45059 89
all 45060
imp 45061 89
imp 45062 89
all 45063
imp 45064 89
imp 45065 89
all 45066
imp 45067 89
imp 20358 45068
imp 45069 89
imp 45050 45070
imp 45071 89
imp 45045 45072
imp 1764 45073
imp 883 45074
imp 1799 45075
imp 45044 45076
= 1595 127
= 403 0
imp 45079 89
all 45080
imp 45081 89
imp 45082 1593
= 2 142
imp 45084 89
all 45085
imp 45086 89
= 1595 539
imp 2140 1653
imp 45089 89
imp 45090 89
imp 45088 45091
imp 45092 89
imp 45093 89
all 45094
imp 45095 89
imp 45096 89
all 45097
imp 45098 89
imp 45099 89
all 45100
imp 45101 89
imp 45102 89
all 45103
imp 45104 89
imp 45087 45105
imp 45106 89
imp 45083 45107
imp 45108 89
imp 1646 45109
imp 468 45110
imp 1644 45111
imp 18480 45112
imp 45078 45113
all 45114
= 7067 142
imp 1646 13562
imp 18125 45117
imp 1644 45118
imp 1620 45119
imp 45116 45120
all 45121
all 45122
imp 13566 1593
imp 13596 1653
imp 45125 89
imp 45126 89
imp 13572 45127
imp 45128 89
imp 45129 89
all 45130
imp 45131 89
imp 45132 89
all 45133
imp 45134 89
imp 45135 89
all 45136
imp 45137 89
imp 45138 89
all 45139
imp 45140 89
imp 13571 45141
imp 45142 89
imp 45124 45143
imp 45144 89
imp 1646 45145
imp 468 45146
imp 1644 45147
imp 796 45148
imp 45019 45149
all 45150
all 45151
all 45152
imp 12834 1508
imp 1644 1556
imp 45155 89
imp 45156 89
imp 1550 45157
imp 45158 89
imp 45159 89
imp 12840 45160
imp 45161 89
imp 45162 89
all 45163
imp 45164 89
imp 45165 89
all 45166
imp 45167 89
imp 45168 89
all 45169
imp 45170 89
imp 45171 89
all 45172
imp 45173 89
imp 12839 45174
imp 45175 89
imp 45154 45176
imp 45177 89
imp 1502 45178
imp 468 45179
imp 1644 45180
imp 1476 45181
imp 45051 45182
all 45183
all 45184
all 45185
all 45186
spec 39955 0 39956
spec 45187 51 45188
spec 45153 5 45189
spec 45123 1 45190
spec 45115 51 45191
spec 45077 1 45192
spec 3 5 6746
mp 45043 45193 45194
mp 1394 45195 6746
mp 883 45196 6746
mp 1394 45197 6746
* 252 51
= 45199 1
= 45199 52
refl 45041
law 45202
subst 45201 55 1 18870 45203
subst 45200 52 1 18973 45204
mp 45042 45198 45205
mp 45040 6746 45206
intro 45207
gen 45208
mp 1437 39778 45209
intro 45210
dne 45211
gen 45212
mp 1675 45017 45213
intro 45214
= 3887 5
imp 45216 89
all 45217
imp 45218 89
imp 45219 17344
imp 3885 45220
spec 17357 278 17358
spec 45221 291 45222
mp 1507 45223 6746
mp 1513 45224 44002
mp 17323 17324 45225
intro 45226
dne 45227
intro 45228
mp 1509 6746 45229
= 5587 288
imp 17745 13599
imp 45232 89
imp 45233 89
imp 5873 45234
imp 45235 89
imp 45236 89
imp 13596 45237
imp 45238 89
imp 45239 89
imp 45231 45240
imp 45241 89
imp 45242 89
all 45243
imp 45244 89
imp 45245 89
all 45246
imp 45247 89
imp 45248 89
all 45249
imp 45250 89
spec 1574 127 6746
= 18531 432
= 1503 1840
imp 45254 89
all 45255
imp 45256 89
+ 1845 539
= 17 45258
imp 45259 89
all 45260
imp 45261 89
imp 45262 89
imp 45257 45263
imp 45264 89
imp 45265 89
imp 1837 45266
imp 45267 89
imp 45268 89
imp 319 45269
imp 45270 89
imp 45271 89
all 45272
imp 45273 89
imp 45274 89
all 45275
imp 45276 89
imp 41872 89
imp 17268 45278
imp 45279 89
imp 45280 89
imp 1896 45281
imp 45282 89
imp 45283 89
imp 45277 45284
imp 45285 89
imp 45286 89
imp 45253 45287
imp 45288 89
imp 45289 89
all 45290
imp 45291 89
imp 45292 89
all 45293
imp 45294 89
spec 45249 17 6746
= 5595 539
= 639 658
imp 45298 89
all 45299
imp 45300 89
+ 663 291
= 17 45302
imp 45303 89
all 45304
imp 45305 89
imp 45306 89
imp 45301 45307
imp 45308 89
imp 45309 89
imp 1872 45310
imp 45311 89
imp 45312 89
imp 319 45313
imp 45314 89
imp 45315 89
all 45316
imp 45317 89
imp 45318 89
all 45319
imp 45320 89
imp 41864 89
imp 18125 45322
imp 45323 89
imp 45324 89
imp 1476 45325
imp 45326 89
imp 45327 89
imp 45321 45328
imp 45329 89
imp 45330 89
imp 45297 45331
imp 45332 89
imp 45333 89
all 45334
imp 45335 89
spec 45293 5 6746
spec 45334 1 6746
mp 1441 6746 6746
mp 1476 6746 6746
mp 1500 6746 6746
mp 1502 44296 6746
intro 45342
mp 1975 45341 45343
intro 45344
mp 2091 45340 45345
intro 45346
mp 2094 45339 45347
intro 45348
mp 2097 45338 45349
intro 45350
mp 45336 45337 45351
intro 45352
mp 45295 45296 45353
intro 45354
mp 45251 45252 45355
intro 45356
intro 45357
mp 1577 45230 45358
intro 45359
intro 45360
intro 45361
intro 45362
intro 45363
intro 45364
gen 45365
gen 45366
gen 45367
gen 45368
gen 45369
gen 45370
gen 45371
mp 1592 45215 45372
intro 45373
imp 1730 89
all 45375
imp 45376 89
imp 1438 45377
all 45378
imp 1703 89
all 45380
imp 45381 89
ind 1438
spec 45380 51 6746
mp 883 45384 6746
intro 45385
mp 45382 45383 45386
imp 19198 89
all 45388
imp 45389 89
spec 45388 58 6746
* 363 127
s 45392
+ 45393 1
= 45394 3297
imp 45395 89
all 45396
imp 45397 89
+ 3302 45392
= 17 45399
imp 45400 89
all 45401
imp 45402 89
imp 45403 89
imp 45398 45404
imp 45405 89
imp 45406 89
imp 19174 45407
imp 45408 89
imp 45409 89
imp 319 45410
imp 45411 89
imp 45412 89
all 45413
imp 45414 89
imp 45415 89
all 45416
imp 45417 89
imp 1764 45418
spec 1434 5 6746
spec 45419 1 45420
mp 1394 45421 6746
mp 1432 45391 45422
intro 45423
mp 45390 6746 45424
intro 45425
gen 45426
mp 1437 6746 45427
intro 45428
dne 45429
intro 45430
gen 45431
mp 45379 45387 45432
mp 1439 45374 45433
intro 45434
* 363 142
s 45436
+ 45437 1
= 45438 3297
imp 45439 89
all 45440
imp 45441 89
+ 3302 45436
= 17 45443
imp 45444 89
all 45445
imp 45446 89
imp 45447 89
imp 45442 45448
imp 45449 89
imp 45450 89
imp 19174 45451
imp 45452 89
imp 45453 89
imp 319 45454
imp 45455 89
imp 45456 89
all 45457
imp 45458 89
imp 45459 89
all 45460
imp 45461 89
* 441 278
s 45463
+ 45464 1
= 45465 11438
imp 45466 89
all 45467
imp 45468 89
+ 11443 45463
= 17 45470
imp 45471 89
all 45472
imp 45473 89
imp 45474 89
imp 45469 45475
imp 45476 89
imp 45477 89
imp 44446 45478
imp 45479 89
imp 45480 89
imp 319 45481
imp 45482 89
imp 45483 89
all 45484
imp 45485 89
imp 45486 89
all 45487
imp 45488 89
imp 44443 30780
all 45490
all 45491
imp 45492 89
imp 45477 45493
imp 45494 89
imp 45495 89
all 45496
imp 45497 89
imp 45498 89
all 45499
imp 30779 30808
all 45501
all 45502
imp 45503 89
imp 12332 45504
imp 45505 89
imp 45506 89
all 45507
imp 45508 89
imp 45509 89
all 45510
imp 45511 89
* 271 17
spec 1336 271 30844
spec 45512 45513 45514
* 804 291
s 45516
+ 45517 1
= 45518 4296
imp 45519 89
all 45520
imp 45521 89
+ 4301 45516
= 17 45523
imp 45524 89
all 45525
imp 45526 89
imp 45527 89
imp 45522 45528
imp 45529 89
imp 45530 89
imp 44490 45531
imp 45532 89
imp 45533 89
imp 319 45534
imp 45535 89
imp 45536 89
all 45537
imp 45538 89
imp 45539 89
all 45540
imp 45541 89
* 769 539
s 45543
+ 45544 1
= 45545 4888
imp 45546 89
all 45547
imp 45548 89
+ 4893 45543
= 17 45550
imp 45551 89
all 45552
imp 45553 89
imp 45554 89
imp 45549 45555
imp 45556 89
imp 45557 89
imp 38840 45558
imp 45559 89
imp 45560 89
imp 319 45561
imp 45562 89
imp 45563 89
all 45564
imp 45565 89
imp 45566 89
all 45567
imp 45568 89
= 127 312
imp 45570 89
all 45571
imp 45572 89
imp 45573 89
imp 311 45574
imp 45575 89
= 278 351
imp 45577 89
all 45578
imp 45579 89
imp 45580 89
imp 349 45581
imp 45582 89
imp 44609 45583
imp 30779 45584
all 45585
all 45586
= 127 45523
imp 45588 89
all 45589
imp 45590 89
imp 45591 89
imp 45522 45592
imp 45593 89
imp 45594 89
imp 45587 45595
imp 45596 89
imp 45597 89
imp 45576 45598
imp 45599 89
imp 45600 89
all 45601
imp 45602 89
spec 45567 5 6746
spec 45601 1 6746
imp 30233 30957
spec 45491 0 6746
spec 45606 51 45607
spec 250 278 6746
mp 30167 45608 45609
mp 513 45610 6746
mp 319 6746 45611
= 5 539
imp 45613 89
* 343 278
s 45615
= 342 45616
imp 45617 89
all 45618
imp 45619 89
* 1 45616
+ 45621 340
= 291 45622
imp 45623 89
all 45624
imp 45625 89
imp 45626 89
imp 45620 45627
imp 45628 89
= 38827 769
imp 45630 89
all 45631
imp 45632 89
= 31292 289
imp 45634 89
all 45635
imp 45636 89
= 7 15690
imp 45638 89
all 45639
imp 45640 89
+ 15695 5
= 539 45642
imp 45643 89
all 45644
imp 45645 89
imp 45646 89
imp 45641 45647
imp 45648 89
= 7 716
imp 45650 89
all 45651
imp 45652 89
+ 721 5
= 278 45654
imp 45655 89
all 45656
imp 45657 89
imp 45658 89
imp 45653 45659
imp 45660 89
imp 45649 45661
imp 45637 45662
imp 1322 27283
imp 30807 45664
all 45665
spec 45666 6 6746
spec 45663 58 45667
= 31292 6
imp 45669 89
all 45670
imp 45671 89
imp 15784 45672
spec 190 6 6746
spec 45673 539 45674
mp 436 45675 6746
mp 45633 45668 45676
= 44715 15690
imp 45678 89
all 45679
imp 45680 89
+ 15695 11348
= 539 45682
imp 45683 89
all 45684
imp 45685 89
imp 45686 89
imp 45681 45687
imp 45688 89
imp 15890 45689
imp 4542 45690
* 343 539
s 45692
= 342 45693
imp 45694 89
all 45695
imp 45696 89
* 1 45693
+ 45698 340
= 432 45699
imp 45700 89
all 45701
imp 45702 89
imp 45703 89
imp 45697 45704
imp 45705 89
imp 1322 45706
imp 765 45707
all 45708
spec 45709 5 6746
spec 45691 1 45710
mp 436 45711 6746
all 45666
imp 2261 1355
all 45714
all 45715
= 440 289
imp 45717 89
all 45718
imp 45719 89
imp 1249 15890
imp 45720 45721
imp 45716 45722
imp 33959 1322
imp 1941 45724
all 45725
all 45726
imp 27283 1322
imp 30807 45728
imp 45727 45729
all 45730
imp 35013 1354
imp 1141 45732
all 45733
all 45734
imp 1156 1354
imp 1362 45736
imp 45735 45737
all 45738
all 45739
= 640 1149
imp 45741 89
all 45742
imp 45743 89
imp 45744 89
imp 1147 45745
imp 45746 89
imp 35047 45747
imp 1141 45748
all 45749
all 45750
= 432 1268
imp 45752 89
all 45753
imp 45754 89
imp 45755 89
imp 1266 45756
imp 45757 89
imp 45758 33959
imp 1362 45759
imp 45751 45760
all 45761
all 45762
all 45763
imp 35112 1156
imp 1141 45765
all 45766
all 45767
imp 1369 35013
imp 1362 45769
imp 45768 45770
all 45771
all 45772
all 45773
all 45774
= 394 1347
imp 45776 89
all 45777
imp 45778 89
imp 45779 89
imp 1345 45780
imp 45781 89
imp 45782 1156
imp 1141 45783
all 45784
all 45785
= 304 1149
imp 45787 89
all 45788
imp 45789 89
imp 45790 89
imp 1147 45791
imp 45792 89
imp 1369 45793
imp 1362 45794
imp 45786 45795
all 45796
all 45797
all 45798
all 45799
all 45800
spec 1378 278 6746
spec 45801 142 45802
spec 45775 127 45803
spec 45764 17 45804
spec 45740 804 45805
spec 45731 5 45806
spec 45723 1 45807
mp 45713 45808 6746
mp 44443 45809 6746
mp 339 45810 6746
mp 27283 45712 45811
mp 45629 45677 45812
intro 45813
= 25 432
imp 45815 89
all 45816
imp 45817 89
imp 2597 15784
imp 136 45819
spec 225 5 6746
spec 45820 539 45821
= 440 6
imp 45823 89
all 45824
imp 45825 89
imp 45826 136
spec 914 5 6746
spec 45827 539 45828
mp 44443 45829 6746
mp 45818 45822 45830
mp 45614 45831 6746
mp 436 45814 45832
mp 358 6746 45833
intro 45834
* 6 17
s 45836
+ 45837 1
* 11221 142
s 45839
= 45838 45840
imp 45841 89
all 45842
imp 45843 89
* 1 45840
+ 45845 45836
= 278 45846
imp 45847 89
all 45848
imp 45849 89
imp 45850 89
imp 45844 45851
imp 45852 89
subst 2501 5 539 6746 18806
+ 1451 1
* 2265 142
s 45856
= 45855 45857
imp 45858 89
all 45859
imp 45860 89
* 1 45857
+ 45862 1450
= 278 45863
imp 45864 89
all 45865
imp 45866 89
imp 45867 89
imp 45861 45868
imp 45869 89
= 7 40781
imp 45871 89
all 45872
imp 45873 89
* 1 40781
+ 45875 5
= 142 45876
imp 45877 89
all 45878
imp 45879 89
imp 45880 89
imp 45874 45881
imp 45882 89
= 1503 40781
imp 45884 89
all 45885
imp 45886 89
+ 45875 539
= 142 45888
imp 45889 89
all 45890
imp 45891 89
imp 45892 89
imp 45887 45893
imp 45894 89
= 2746 40808
imp 45896 89
all 45897
imp 45898 89
* 1 40808
+ 45900 432
= 278 45901
imp 45902 89
all 45903
imp 45904 89
imp 45905 89
imp 45899 45906
imp 45907 89
= 7 40808
imp 45909 89
all 45910
imp 45911 89
+ 45900 5
= 278 45913
imp 45914 89
all 45915
imp 45916 89
imp 45917 89
imp 45912 45918
imp 45919 89
imp 45920 24640
imp 45908 45921
= 184 40835
imp 45923 89
all 45924
imp 45925 89
* 1 40835
+ 45927 17
= 291 45928
imp 45929 89
all 45930
imp 45931 89
imp 45932 89
imp 45926 45933
imp 45934 89
= 7 40835
imp 45936 89
all 45937
imp 45938 89
+ 45927 5
= 291 45940
imp 45941 89
all 45942
imp 45943 89
imp 45944 89
imp 45939 45945
imp 45946 89
imp 45947 119
imp 45935 45948
all 45949
spec 15894 539 15908
spec 45950 291 45951
spec 45922 1 45952
* 769 278
s 45954
= 1503 45955
imp 45956 89
all 45957
imp 45958 89
* 1 45955
+ 45960 539
= 291 45961
imp 45962 89
all 45963
imp 45964 89
imp 45965 89
imp 45959 45966
imp 45967 89
* 289 291
s 45969
= 7 45970
imp 45971 89
all 45972
imp 45973 89
* 1 45970
+ 45975 5
= 539 45976
imp 45977 89
all 45978
imp 45979 89
imp 45980 89
imp 45974 45981
imp 45982 89
imp 45983 45920
imp 10517 45984
spec 45666 539 6746
spec 45985 291 45986
mp 14579 45987 31759
mp 45968 45988 6746
mp 45895 45953 45989
= 184 1070
imp 45991 89
all 45992
imp 45993 89
* 1 1070
+ 45995 17
= 278 45996
imp 45997 89
all 45998
imp 45999 89
imp 46000 89
imp 45994 46001
imp 46002 89
subst 46003 5 539 6746 6746
mp 45883 45990 46004
subst 45870 291 1 46005 6746
subst 45853 539 5 45854 46006
mp 358 6746 46007
intro 46008
mp 45614 45835 46009
intro 46010
dne 46011
intro 46012
intro 46013
gen 46014
gen 46015
mp 44446 6746 46016
mp 45477 46017 6746
intro 46018
mp 45480 45612 46019
intro 46020
mp 45483 45605 46021
intro 46022
mp 45603 45604 46023
intro 46024
intro 46025
mp 45492 6746 6746
intro 46027
intro 46028
mp 45494 6746 46029
intro 46030
dne 46031
mp 45492 46026 46032
intro 46033
mp 45477 6746 6746
intro 46035
intro 46036
mp 45494 6746 46037
intro 46038
dne 46039
mp 45477 46034 46040
intro 46041
mp 45495 46042 6746
mp 45569 6746 46043
intro 46044
gen 46045
mp 45497 6746 46046
intro 46047
dne 46048
mp 45542 6746 46049
intro 46050
gen 46051
mp 45500 45515 46052
intro 46053
dne 46054
intro 46055
mp 1303 6746 6746
intro 46057
intro 46058
mp 1384 6746 46059
intro 46060
dne 46061
mp 1303 46056 46062
intro 46063
mp 1382 6746 6746
intro 46065
intro 46066
mp 1384 6746 46067
intro 46068
dne 46069
mp 1382 46064 46070
intro 46071
mp 1385 6746 6746
intro 46073
intro 46074
mp 1387 6746 46075
intro 46076
dne 46077
mp 1385 46072 46078
intro 46079
mp 1387 6746 44935
intro 46081
dne 46082
mp 319 46080 46083
intro 46084
mp 1388 46085 6746
mp 45489 6746 46086
intro 46087
gen 46088
mp 1390 6746 46089
intro 46090
dne 46091
mp 45462 6746 46092
intro 46093
gen 46094
mp 1393 6746 46095
intro 46096
dne 46097
intro 46098
gen 46099
gen 46100
mp 1435 45435 46101
intro 46102
= 7 15728
imp 46104 89
all 46105
imp 46106 89
+ 15733 5
= 432 46108
imp 46109 89
all 46110
imp 46111 89
imp 46112 89
imp 46107 46113
imp 46114 89
imp 46115 89
all 46116
imp 1354 89
all 46118
imp 46119 89
= 640 332
imp 46121 89
all 46122
imp 46123 89
imp 46124 89
imp 330 46125
imp 46126 89
imp 46127 89
all 46128
imp 46129 89
all 46130
spec 981 291 6746
spec 46131 278 46132
spec 46120 5 46133
* 402 432
s 46135
= 7 46136
imp 46137 89
all 46138
imp 46139 89
* 1 46136
+ 46141 5
= 288 46142
imp 46143 89
all 46144
imp 46145 89
imp 46146 89
imp 46140 46147
imp 46148 89
* 402 291
s 46150
= 184 46151
imp 46152 89
all 46153
imp 46154 89
* 1 46151
+ 46156 17
= 539 46157
imp 46158 89
all 46159
imp 46160 89
imp 46161 89
imp 46155 46162
imp 46163 89
= 7 46151
imp 46165 89
all 46166
imp 46167 89
+ 46156 5
= 539 46169
imp 46170 89
all 46171
imp 46172 89
imp 46173 89
imp 46168 46174
imp 46175 89
imp 46176 119
imp 46164 46177
* 363 539
s 46179
= 184 46180
imp 46181 89
all 46182
imp 46183 89
* 1 46180
+ 46185 17
= 432 46186
imp 46187 89
all 46188
imp 46189 89
imp 46190 89
imp 46184 46191
imp 46192 89
= 7 46180
imp 46194 89
all 46195
imp 46196 89
+ 46185 5
= 432 46198
imp 46199 89
all 46200
imp 46201 89
imp 46202 89
imp 46197 46203
imp 46204 89
imp 46205 119
imp 46193 46206
all 46207
* 271 432
s 46209
= 184 46210
imp 46211 89
all 46212
imp 46213 89
* 1 46210
+ 46215 17
= 288 46216
imp 46217 89
all 46218
imp 46219 89
imp 46220 89
imp 46214 46221
imp 46222 89
= 7 46210
imp 46224 89
all 46225
imp 46226 89
+ 46215 5
= 288 46228
imp 46229 89
all 46230
imp 46231 89
imp 46232 89
imp 46227 46233
imp 46234 89
imp 46235 119
imp 46223 46236
all 46237
all 46238
= 640 280
imp 46240 89
all 46241
imp 46242 89
imp 46243 89
imp 277 46244
imp 46245 89
= 640 1242
imp 46247 89
all 46248
imp 46249 89
imp 46250 89
imp 1241 46251
imp 46252 89
imp 46253 119
imp 46246 46254
all 46255
all 46256
all 46257
spec 1255 278 6746
spec 46258 142 46259
spec 46239 17 46260
spec 46208 1 46261
spec 46178 5 46262
imp 46149 46176
imp 1935 46264
imp 1307 45724
all 46266
spec 46267 17 6746
spec 46265 1 46268
mp 2255 46269 6746
mp 46115 46270 6746
mp 44714 46263 46271
mp 31425 46272 6746
subst 46149 1 5 46273 6746
mp 15741 6746 46274
intro 46275
gen 46276
mp 46117 46134 46277
intro 46278
dne 46279
intro 46280
intro 46281
intro 46282
gen 46283
gen 46284
gen 46285
gen 46286
gen 46287
gen 46288
gen 46289
mp 1379 46103 46290
intro 46291
imp 1009 930
imp 891 46293
all 46294
= 26184 5
imp 46296 89
all 46297
imp 46298 89
imp 46299 89
imp 46295 46300
imp 46301 89
imp 46302 89
imp 891 46303
imp 46304 89
imp 46305 89
all 46306
+ 2128 1
= 46308 5
imp 46309 89
all 46310
imp 46311 89
imp 46312 89
imp 933 46313
imp 46314 89
imp 46315 89
imp 891 46316
imp 46317 89
imp 46318 89
all 46319
imp 46320 89
spec 943 128 6746
spec 46321 5 46322
imp 1734 33932
all 46324
all 46325
imp 46326 89
imp 1787 46327
imp 46328 89
imp 46329 89
all 46330
imp 46331 89
imp 46332 89
all 46333
imp 46334 89
imp 1322 1275
imp 1307 46336
all 46337
all 46338
imp 46339 89
all 46340
imp 38931 930
imp 891 46342
all 46343
imp 1354 1275
imp 1734 46345
all 46346
all 46347
imp 46348 89
all 46349
imp 46350 89
imp 17202 46351
imp 46344 46352
imp 891 46353
imp 33959 1275
imp 1141 46355
all 46356
all 46357
imp 46358 89
all 46359
imp 46360 89
imp 45219 46361
imp 933 46362
imp 891 46363
all 46364
= 1442 1149
imp 46366 89
all 46367
imp 46368 89
imp 46369 89
imp 1147 46370
imp 46371 89
imp 46372 1275
imp 1141 46373
all 46374
all 46375
imp 46376 89
all 46377
imp 46378 89
imp 15778 46379
imp 933 46380
imp 891 46381
all 46382
all 46383
spec 1288 142 6746
spec 46384 127 46385
spec 46365 17 46386
spec 46354 1 46387
mp 891 46388 6746
mp 46295 46389 6746
= 5666 17026
imp 46391 89
all 46392
imp 46393 89
= 298 2128
imp 46395 89
all 46396
imp 46397 89
imp 46312 17202
imp 46398 46399
imp 123 45219
imp 17025 46401
all 46402
spec 140 142 6746
spec 46403 16803 46404
spec 46400 1 46405
= 16803 16803
spec 46392 5 6746
refl 16803
law 46409
mp 46407 46408 46410
intro 46411
mp 46394 46406 46412
mp 46299 46413 6746
mp 17196 46390 46414
imp 436 33960
all 46416
all 46417
imp 46418 89
imp 18468 46419
imp 46420 89
imp 46421 89
all 46422
imp 46423 89
imp 46424 89
all 46425
imp 46426 89
= 403 45393
imp 46428 89
all 46429
imp 46430 89
* 1 45393
+ 46432 142
= 5 46433
imp 46434 89
all 46435
imp 46436 89
imp 46437 89
imp 46431 46438
imp 46439 89
= 142 27276
imp 46441 89
all 46442
imp 46443 89
imp 46444 89
imp 27274 46445
imp 46446 89
= 127 27276
imp 46448 89
all 46449
imp 46450 89
imp 46451 89
imp 27274 46452
imp 46453 89
imp 46447 46454
imp 1734 46455
all 46456
all 46457
imp 46458 89
imp 46440 46459
imp 46460 89
imp 46461 89
all 46462
imp 38931 1061
imp 891 46464
all 46465
imp 37200 1127
imp 891 46467
all 46468
* 441 142
s 46470
= 184 46471
imp 46472 89
all 46473
imp 46474 89
* 1 46471
+ 46476 17
= 5 46477
imp 46478 89
all 46479
imp 46480 89
imp 46481 89
imp 46475 46482
imp 46483 89
= 278 1149
imp 46485 89
all 46486
imp 46487 89
imp 46488 89
imp 1147 46489
imp 46490 89
imp 46491 1163
imp 436 46492
all 46493
all 46494
imp 46495 89
imp 46484 46496
imp 46497 89
imp 46498 89
all 46499
imp 46500 89
imp 926 46501
imp 46469 46502
imp 1123 46503
imp 926 1013
imp 891 46505
all 46506
= 5 31418
imp 46508 89
all 46509
imp 46510 89
imp 46511 89
imp 31416 46512
imp 46513 89
= 291 1315
imp 46515 89
all 46516
imp 46517 89
imp 46518 89
imp 1313 46519
imp 46520 89
= 127 1315
imp 46522 89
all 46523
imp 46524 89
imp 46525 89
imp 1313 46526
imp 46527 89
imp 46521 46528
imp 1141 46529
all 46530
all 46531
imp 46532 89
imp 46514 46533
imp 46534 89
imp 46535 89
all 46536
imp 46537 89
imp 1009 46538
imp 46507 46539
imp 1005 46540
all 46541
spec 1179 1 6746
spec 1178 5 46543
spec 46542 127 46544
spec 46504 17 46545
mp 887 46546 6746
mp 46466 46547 6746
= 46308 17
imp 46549 89
all 46550
imp 46551 89
= 128 2128
imp 46553 89
all 46554
imp 46555 89
= 143 39073
imp 46557 89
all 46558
imp 46559 89
+ 39073 1
= 46561 5
imp 46562 89
all 46563
imp 46564 89
imp 46565 1260
imp 46560 46566
spec 27081 17026 27082
spec 46567 5 46568
= 22044 17026
spec 46554 278 6746
spec 26008 278 26009
mp 46570 46571 46572
intro 46573
mp 46556 46569 46574
mp 46552 46575 6746
mp 132 46548 46576
= 639 806
imp 46578 89
all 46579
imp 46580 89
+ 811 291
= 17 46582
imp 46583 89
all 46584
imp 46585 89
imp 46586 89
imp 46581 46587
imp 46588 89
imp 35013 339
imp 800 46590
all 46591
all 46592
imp 46593 89
imp 46589 46594
imp 46595 89
imp 46596 89
all 46597
imp 46598 89
imp 46599 89
all 46600
imp 46601 89
spec 46600 1 6746
imp 1354 46454
imp 1734 46604
all 46605
all 46606
imp 46607 89
imp 46440 46608
imp 46609 89
spec 46422 17 6746
mp 46440 6746 6746
= 278 15883
imp 46613 89
all 46614
imp 46615 89
imp 46616 89
imp 15882 46617
imp 46618 89
= 142 15883
imp 46620 89
all 46621
imp 46622 89
imp 46623 89
imp 15882 46624
imp 46625 89
imp 46619 46626
imp 4376 46627
= 278 1315
imp 46629 89
all 46630
imp 46631 89
imp 46632 89
imp 1313 46633
imp 46634 89
imp 46521 46635
imp 800 46636
all 46637
spec 46638 5 6746
spec 46628 1 46639
mp 1734 46640 6746
imp 35570 46619
imp 4376 46642
imp 35013 46521
imp 800 46644
all 46645
spec 46646 5 6746
spec 46643 1 46647
mp 1734 46648 6746
mp 1354 46649 6746
mp 46447 46641 46650
intro 46651
intro 46652
gen 46653
gen 46654
mp 46607 46612 46655
intro 46656
mp 46610 46611 46657
intro 46658
mp 46424 46603 46659
intro 46660
intro 46661
mp 46458 6746 6746
intro 46663
intro 46664
mp 46460 6746 46665
intro 46666
dne 46667
mp 46458 46662 46668
intro 46669
intro 46612
intro 46671
mp 46460 6746 46672
intro 46673
dne 46674
mp 46440 46670 46675
intro 46676
mp 46461 46677 6746
mp 46602 6746 46678
intro 46679
gen 46680
mp 46463 46577 46681
intro 46682
dne 46683
mp 46427 6746 46684
intro 46685
gen 46686
mp 46341 46415 46687
intro 46688
dne 46689
intro 46690
mp 46299 6746 6746
intro 46692
intro 46693
mp 46301 6746 46694
intro 46695
dne 46696
mp 46299 46691 46697
intro 46698
mp 46295 6746 6746
intro 46700
intro 46701
mp 46301 6746 46702
intro 46703
dne 46704
mp 46295 46699 46705
intro 46706
mp 46302 6746 6746
intro 46708
intro 46709
mp 46304 6746 46710
intro 46711
dne 46712
mp 46302 46707 46713
intro 46714
mp 891 6746 6746
intro 46716
intro 46717
mp 46304 6746 46718
intro 46719
dne 46720
mp 891 46715 46721
intro 46722
mp 46305 46723 6746
mp 46335 6746 46724
intro 46725
gen 46726
mp 46307 46323 46727
intro 46728
dne 46729
gen 46730
gen 46731
gen 46732
gen 46733
mp 1339 46292 46734
intro 46735
imp 1322 46454
imp 5396 46737
all 46738
all 46739
imp 46740 89
all 46741
imp 46742 89
imp 926 46743
all 46744
spec 46744 5 6746
mp 4137 46746 16874
intro 46747
= 184 402
imp 46749 89
all 46750
imp 46751 89
imp 46752 46737
all 46753
all 46754
imp 46755 89
all 46756
imp 46757 89
imp 1068 46758
imp 46744 46759
all 46760
imp 868 1276
all 46762
all 46763
imp 46764 89
all 46765
imp 46766 89
imp 16822 46767
ind 46744
= 0 332
imp 46770 89
all 46771
imp 46772 89
imp 46773 89
imp 330 46774
imp 46775 89
imp 27283 46776
imp 868 46777
all 46778
all 46779
spec 46765 0 6746
imp 112 15784
imp 45049 46782
spec 26002 0 26003
spec 46783 5 46784
mp 868 46785 6746
mp 16822 46786 16827
mp 4132 26074 46787
intro 46788
dne 46789
intro 46790
intro 46791
gen 46792
gen 46793
mp 46780 46781 46794
intro 46795
intro 46796
mp 46768 46769 46797
mp 926 6746 6746
imp 1354 1163
imp 19058 46800
all 46801
all 46802
imp 46803 89
all 46804
imp 46805 89
imp 15890 89
all 46807
imp 1322 89
all 46809
imp 46810 89
= 288 332
imp 46812 89
all 46813
imp 46814 89
imp 46815 89
imp 330 46816
imp 46817 89
imp 46818 89
all 46819
imp 46820 89
all 46821
spec 981 278 6746
spec 46822 142 46823
spec 46811 5 46824
imp 33959 46528
imp 1398 46826
all 46827
all 46828
imp 46829 89
all 46830
imp 46831 89
= 5 30998
imp 46833 89
all 46834
imp 46835 89
imp 46836 89
imp 30996 46837
imp 46838 89
imp 46635 46528
imp 1307 46840
all 46841
all 46842
imp 46843 89
imp 46839 46844
imp 46845 89
imp 46846 89
all 46847
imp 38931 5463
imp 891 46849
all 46850
= 5 31108
imp 46852 89
all 46853
imp 46854 89
imp 46855 89
imp 31107 46856
imp 46857 89
= 291 1347
imp 46859 89
all 46860
imp 46861 89
imp 46862 89
imp 1345 46863
imp 46864 89
= 127 1347
imp 46866 89
all 46867
imp 46868 89
imp 46869 89
imp 1345 46870
imp 46871 89
imp 46865 46872
imp 1734 46873
all 46874
all 46875
imp 46876 89
imp 46858 46877
imp 46878 89
imp 46879 89
all 46880
imp 46881 89
imp 38931 46882
imp 46851 46883
imp 2637 46884
imp 926 16942
imp 891 46886
all 46887
= 5 15734
imp 46889 89
all 46890
imp 46891 89
imp 46892 89
imp 15732 46893
imp 46894 89
= 539 33952
imp 46896 89
all 46897
imp 46898 89
imp 46899 89
imp 33950 46900
imp 46901 89
= 127 33952
imp 46903 89
all 46904
imp 46905 89
imp 46906 89
imp 33950 46907
imp 46908 89
imp 46902 46909
imp 1141 46910
all 46911
all 46912
imp 46913 89
imp 46895 46914
imp 46915 89
imp 46916 89
all 46917
imp 46918 89
imp 37200 46919
imp 46888 46920
imp 20418 46921
all 46922
= 432 1149
imp 46924 89
all 46925
imp 46926 89
imp 46927 89
imp 1147 46928
imp 46929 89
imp 46930 1163
imp 1141 46931
all 46932
all 46933
imp 46934 89
imp 1137 46935
imp 46936 89
imp 46937 89
all 46938
imp 46939 89
imp 926 46940
imp 1130 46941
imp 1123 46942
all 46943
all 46944
spec 1179 5 6746
spec 46945 127 46946
spec 46923 17 46947
spec 46885 1 46948
mp 1005 46949 6746
= 8 539
imp 46951 89
all 46952
imp 46953 89
imp 46954 5463
imp 891 46955
spec 46956 1 6746
mp 891 46957 6746
imp 17196 123
imp 20323 46959
spec 140 1 6746
spec 139 127 46961
spec 46960 278 46962
mp 1009 46963 6746
mp 38523 46964 6746
mp 37200 46958 46965
intro 46966
intro 46967
gen 46968
mp 1016 46950 46969
= 3887 142
imp 46971 89
all 46972
imp 46973 89
imp 15778 123
imp 45818 46975
spec 139 291 46961
spec 46976 127 46977
imp 31269 31403
= 8 288
imp 46980 89
all 46981
imp 46982 89
imp 1354 46983
all 46984
= 8 640
imp 46986 89
all 46987
imp 46988 89
imp 46127 46989
all 46990
all 46991
spec 1184 291 6746
spec 46992 278 46993
spec 46985 17 46994
spec 46979 1 46995
mp 15890 46996 6746
mp 46954 46978 46997
mp 46974 46998 6746
mp 1009 46970 46999
imp 35013 46872
imp 12470 47001
all 47002
all 47003
imp 47004 89
all 47005
imp 47006 89
spec 47005 1 6746
= 5 278
imp 47009 89
= 291 46228
imp 47011 89
all 47012
imp 47013 89
imp 47014 89
imp 46227 47015
imp 47016 89
= 142 46228
imp 47018 89
all 47019
imp 47020 89
imp 47021 89
imp 46227 47022
imp 47023 89
imp 47017 47024
imp 17021 47025
= 278 33952
imp 47027 89
all 47028
imp 47029 89
imp 47030 89
imp 33950 47031
imp 47032 89
imp 46902 47033
imp 436 47034
all 47035
spec 47036 5 6746
spec 47026 1 47037
mp 1307 47038 6746
* 271 640
s 47040
= 7 47041
imp 47042 89
all 47043
imp 47044 89
* 1 47041
+ 47046 5
= 1442 47047
imp 47048 89
all 47049
imp 47050 89
imp 47051 89
imp 47045 47052
imp 47053 89
imp 47054 47017
imp 17021 47055
imp 35047 46902
imp 436 47057
all 47058
spec 47059 5 6746
spec 47056 1 47060
mp 1307 47061 6746
mp 33959 47062 6746
mp 46635 47039 47063
intro 47064
spec 45820 278 45821
spec 45827 278 45828
mp 1398 47067 6746
mp 20328 47066 47068
mp 47010 47069 6746
mp 1307 47065 47070
mp 46528 6746 47071
intro 47072
* 6 432
s 47074
= 184 47075
imp 47076 89
all 47077
imp 47078 89
* 1 47075
+ 47080 17
= 142 47081
imp 47082 89
all 47083
imp 47084 89
imp 47085 89
imp 47079 47086
imp 47087 89
subst 2501 5 278 6746 18806
= 142 35840
imp 47090 89
all 47091
imp 47092 89
imp 47093 89
imp 35839 47094
imp 47095 89
imp 36011 13357
imp 27915 47097
= 184 27997
imp 47099 89
all 47100
imp 47101 89
+ 28002 17
= 304 47103
imp 47104 89
all 47105
imp 47106 89
imp 47107 89
imp 47102 47108
imp 47109 89
= 7 27997
imp 47111 89
all 47112
imp 47113 89
+ 28002 5
= 304 47115
imp 47116 89
all 47117
imp 47118 89
imp 47119 89
imp 47114 47120
imp 47121 89
imp 47122 119
imp 47110 47123
all 47124
* 271 304
s 47126
= 184 47127
imp 47128 89
all 47129
imp 47130 89
* 1 47127
+ 47132 17
= 1522 47133
imp 47134 89
all 47135
imp 47136 89
imp 47137 89
imp 47131 47138
imp 47139 89
= 7 47127
imp 47141 89
all 47142
imp 47143 89
+ 47132 5
= 1522 47145
imp 47146 89
all 47147
imp 47148 89
imp 47149 89
imp 47144 47150
imp 47151 89
imp 47152 119
imp 47140 47153
all 47154
all 47155
= 394 280
imp 47157 89
all 47158
imp 47159 89
imp 47160 89
imp 277 47161
imp 47162 89
= 394 1242
imp 47164 89
all 47165
imp 47166 89
imp 47167 89
imp 1241 47168
imp 47169 89
imp 47170 119
imp 47163 47171
all 47172
all 47173
all 47174
spec 1255 288 6746
spec 47175 432 47176
spec 47156 278 47177
spec 47125 127 47178
spec 47098 1 47179
mp 27819 47180 6746
mp 35067 47181 6746
subst 47096 127 1 47182 6746
intro 47183
* 6 640
s 47185
= 184 47186
imp 47187 89
all 47188
imp 47189 89
* 1 47186
+ 47191 17
= 1442 47192
imp 47193 89
all 47194
imp 47195 89
imp 47196 89
imp 47190 47197
imp 47198 89
subst 16943 278 5 47089 44182
subst 47199 5 278 47200 6746
mp 35067 47184 47201
subst 47088 278 5 47089 47202
mp 46528 6746 47203
intro 47204
mp 47010 47073 47205
intro 47206
dne 47207
intro 47208
intro 47209
gen 47210
gen 47211
mp 46829 47008 47212
intro 47213
intro 47214
mp 46843 6746 6746
intro 47216
intro 47217
mp 46845 6746 47218
intro 47219
dne 47220
mp 46843 47215 47221
intro 47222
mp 46839 6746 6746
intro 47224
intro 47225
mp 46845 6746 47226
intro 47227
dne 47228
mp 46839 47223 47229
intro 47230
mp 46846 47231 6746
mp 47007 6746 47232
intro 47233
gen 47234
mp 46848 47000 47235
intro 47236
dne 47237
mp 46832 6746 47238
intro 47239
gen 47240
mp 46808 46825 47241
intro 47242
dne 47243
mp 46806 6746 47244
intro 47245
gen 47246
mp 46742 46799 47247
intro 47248
dne 47249
intro 47250
imp 201 123
imp 16851 47252
spec 139 208 46961
spec 47253 17 47254
spec 117 1 6746
mp 117 47255 47256
mp 1068 47257 6746
mp 926 47251 47258
intro 47259
intro 47260
gen 47261
mp 46761 46798 47262
mp 46745 46748 47263
intro 47264
intro 47265
intro 47266
gen 47267
gen 47268
gen 47269
gen 47270
mp 1289 46736 47271
intro 47272
+ 1100 5
= 47274 278
imp 47275 89
all 47276
imp 47277 89
imp 47278 89
imp 1241 47279
imp 47280 89
+ 1100 17
= 47282 278
imp 47283 89
all 47284
imp 47285 89
imp 47286 89
imp 277 47287
imp 47288 89
* 30992 1
+ 47290 127
= 47291 291
imp 47292 89
all 47293
imp 47294 89
imp 47295 89
imp 31214 47296
imp 47297 89
+ 47290 5
= 47299 291
imp 47300 89
all 47301
imp 47302 89
imp 47303 89
imp 31273 47304
imp 47305 89
imp 47306 2596
imp 47298 47307
* 534 1
+ 47309 17
= 47310 539
imp 47311 89
all 47312
imp 47313 89
imp 47314 89
imp 31107 47315
imp 47316 89
= 7 534
imp 47318 89
all 47319
imp 47320 89
+ 47309 5
= 47322 539
imp 47323 89
all 47324
imp 47325 89
imp 47326 89
imp 47321 47327
imp 47328 89
imp 47329 119
imp 47317 47330
all 47331
= 1212 432
imp 47333 89
all 47334
imp 47335 89
imp 47336 89
imp 1211 47337
imp 47338 89
= 950 432
imp 47340 89
all 47341
imp 47342 89
imp 47343 89
imp 948 47344
imp 47345 89
imp 47346 119
imp 47339 47347
all 47348
all 47349
spec 1231 142 6746
spec 47350 325 47351
spec 47332 5 47352
spec 47308 1 47353
imp 31281 47306
* 1143 1
+ 47356 5
= 47357 539
imp 47358 89
all 47359
imp 47360 89
imp 47361 89
imp 1147 47362
imp 47363 89
imp 1156 47364
all 47365
= 432 332
imp 47367 89
all 47368
imp 47369 89
imp 47370 89
imp 330 47371
imp 47372 89
= 964 432
imp 47374 89
all 47375
imp 47376 89
imp 47377 89
imp 330 47378
imp 47379 89
imp 47373 47380
all 47381
all 47382
spec 1236 142 6746
spec 47383 127 47384
spec 47366 17 47385
spec 47355 5 47386
mp 287 47387 6746
mp 47289 47354 47388
spec 47355 1 47386
mp 1249 47390 6746
mp 47281 47389 47391
intro 47392
intro 47393
gen 47394
gen 47395
gen 47396
gen 47397
gen 47398
mp 1256 47273 47399
intro 47400
mp 330 6746 6746
intro 47402
intro 47403
mp 338 6746 47404
intro 47405
dne 47406
mp 330 6746 47407
mp 336 6746 6746
intro 47409
intro 47410
mp 338 6746 47411
intro 47412
dne 47413
spec 47284 1 6746
* 273 5
+ 47416 17
= 47417 1
subst 5659 142 332 6746 12746
= 47417 42
= 1100 279
spec 66 326 6746
spec 47421 1 47422
refl 964
law 47424
subst 47420 963 331 47423 47425
subst 47418 332 142 47419 47426
mp 965 47415 47427
intro 47428
mp 47286 6746 47429
intro 47430
gen 47431
mp 335 47414 47432
intro 47433
dne 47434
mp 968 47408 47435
intro 47436
intro 47437
gen 47438
gen 47439
gen 47440
gen 47441
mp 1237 47401 47442
intro 47443
imp 1198 89
all 47445
+ 1193 17
= 1194 47447
= 18713 22167
imp 47449 22277
spec 37309 17 37310
spec 47450 1193 47451
+ 19259 142
= 47453 1
+ 12146 127
+ 19259 127
= 47455 47456
= 440 363
imp 47458 89
all 47459
imp 47460 89
+ 1738 127
= 47462 291
+ 12146 142
= 47464 291
imp 47465 219
imp 47463 47466
imp 38588 47467
+ 442 142
= 47469 539
+ 12156 278
= 47471 539
imp 47472 219
imp 47470 47473
imp 38707 47474
all 47475
= 639 769
imp 47477 89
all 47478
imp 47479 89
+ 805 278
= 47481 432
+ 6752 17
= 47483 432
imp 47484 219
imp 47482 47485
imp 47480 47486
all 47487
all 47488
+ 770 127
= 47490 288
+ 7057 17
= 47492 288
imp 47493 219
imp 47491 47494
imp 39369 47495
all 47496
all 47497
all 47498
all 37240
spec 1206 278 6746
spec 47500 142 47501
spec 47499 17 47502
spec 47489 127 47503
spec 47476 1 47504
spec 47468 5 47505
mp 47461 47506 6746
mp 1198 47507 6746
mp 1195 47508 6746
mp 123 19465 47509
= 47453 291
= 47455 291
imp 47512 926
imp 47511 47513
imp 12693 47514
+ 442 278
= 47516 539
+ 12156 142
= 47518 539
imp 47519 219
imp 47517 47520
imp 39185 47521
all 47522
+ 805 291
= 47524 432
imp 47525 47485
imp 11532 47526
all 47527
all 47528
spec 47499 127 47502
spec 47529 17 47530
spec 47523 5 47531
spec 47515 1 47532
mp 1192 47533 6746
mp 1195 47534 6746
mp 1198 47535 6746
mp 219 47510 47536
subst 2501 5 1 47537 18806
subst 5555 1 5 47538 11420
refl 47447
law 47540
subst 47457 5 1 47539 47541
= 1 47462
refl 1197
law 47544
subst 47543 1197 278 6746 47545
subst 13964 1197 47447 47542 47546
subst 47454 278 47447 47547 6746
mp 47448 47452 47548
mp 22276 6746 47549
intro 47550
gen 47551
mp 47446 6746 47552
intro 47553
dne 47554
mp 37 6746 47555
intro 47556
gen 47557
mp 1215 6746 47558
intro 47559
dne 47560
intro 47561
mp 1223 6746 6746
intro 47563
intro 47564
mp 1225 6746 47565
intro 47566
dne 47567
mp 1223 47562 47568
intro 47569
mp 948 6746 6746
intro 47571
intro 47572
mp 1225 6746 47573
intro 47574
dne 47575
mp 948 47570 47576
intro 47577
mp 1226 47578 6746
intro 47579
mp 1216 6746 6746
intro 47581
intro 47582
mp 1218 6746 47583
intro 47584
dne 47585
mp 1216 47580 47586
intro 47587
intro 37674
intro 47589
mp 1218 6746 47590
intro 47591
dne 47592
mp 1211 47588 47593
intro 47594
mp 1219 47595 6746
intro 47596
intro 47597
gen 47598
gen 47599
gen 47600
gen 47601
mp 1232 47444 47602
intro 47603
s 47453
+ 47605 1
= 47606 47453
imp 47607 89
all 47608
imp 47609 89
spec 196 1194 6746
+ 47462 1
= 47612 47453
imp 47613 89
all 47614
imp 47615 89
= 47606 47462
imp 47617 89
all 47618
imp 47619 89
+ 15054 278
s 47621
+ 47622 1
+ 41633 142
= 47623 47624
imp 47625 89
all 47626
imp 47627 89
+ 47624 1
= 47629 5
imp 47630 89
all 47631
imp 47632 89
= 47623 5
imp 47634 89
all 47635
imp 47636 89
imp 47633 47637
imp 47628 47638
* 804 142
+ 47640 291
s 47641
+ 47642 1
= 47643 17
imp 47644 89
all 47645
imp 47646 89
= 47643 5
imp 47648 89
all 47649
imp 47650 89
imp 123 47651
imp 47647 47652
all 47653
s 1194
spec 140 47655 6746
spec 47654 1197 47656
spec 47639 1194 47657
+ 19259 363
+ 47659 1
= 47660 47462
imp 47661 89
all 47662
imp 47663 89
= 47606 47659
imp 47665 89
all 47666
imp 47667 89
+ 15054 441
= 47623 47669
imp 47670 89
all 47671
imp 47672 89
+ 47669 1
= 47674 5
imp 47675 89
all 47676
imp 47677 89
imp 47678 47637
imp 47673 47679
+ 1193 402
spec 47654 47681 47656
spec 47680 1197 47682
+ 19259 402
+ 47684 1
= 47685 47659
imp 47686 89
all 47687
imp 47688 89
= 47606 47684
imp 47690 89
all 47691
imp 47692 89
+ 15054 363
= 47623 47694
imp 47695 89
all 47696
imp 47697 89
+ 47694 1
= 47699 5
imp 47700 89
all 47701
imp 47702 89
imp 47703 47637
imp 47698 47704
+ 1193 271
spec 47654 47706 47656
spec 47705 47681 47707
= 47655 47706
= 47605 1
imp 47710 47637
spec 125 47655 6746
spec 47711 47706 47712
= 1 47684
addS 1193 127
law 47715
refl 47706
law 47717
subst 47714 47706 47655 47716 47718
mp 47709 47713 47719
mp 47693 47708 47720
+ 19259 1
= 47722 19259
imp 47723 89
all 47724
imp 47725 89
+ 15054 1
= 47727 15054
imp 47728 89
all 47729
imp 47730 89
+ 15054 5
= 47699 47732
imp 47733 89
all 47734
imp 47735 89
imp 12371 47736
imp 47731 47737
+ 47640 1
= 47739 47640
imp 47740 89
all 47741
imp 47742 89
+ 47640 17
+ 47744 1
+ 47640 5
= 47745 47746
imp 47747 89
all 47748
imp 47749 89
imp 123 47750
imp 47743 47751
all 47752
+ 45954 1
= 47754 127
imp 47755 89
all 47756
imp 47757 89
+ 45954 17
+ 47759 1
= 47760 150
imp 47761 89
all 47762
imp 47763 89
imp 123 47764
imp 47758 47765
all 47766
all 47767
spec 159 1193 6746
spec 47768 1193 47769
spec 47753 271 47770
spec 47738 402 47771
spec 107 1193 6746
mp 47726 47772 47773
mp 1192 47774 6746
mp 47689 47721 47775
mp 47668 47683 47776
+ 1738 1
= 47778 47462
imp 47779 89
all 47780
imp 47781 89
= 47660 1738
imp 47783 89
all 47784
imp 47785 89
= 47674 41633
imp 47787 89
all 47788
imp 47789 89
+ 41633 1
= 47791 5
imp 47792 89
all 47793
imp 47794 89
imp 47795 47678
imp 47790 47796
+ 47640 804
+ 47798 1
= 47799 17
imp 47800 89
all 47801
imp 47802 89
= 47799 5
imp 47804 89
all 47805
imp 47806 89
imp 123 47807
imp 47803 47808
all 47809
spec 140 47681 6746
spec 47810 1196 47811
spec 47797 1197 47812
* 363 183
+ 47814 1
= 47815 1738
imp 47816 89
all 47817
imp 47818 89
= 47660 47814
imp 47820 89
all 47821
imp 47822 89
* 441 271
= 47674 47824
imp 47825 89
all 47826
imp 47827 89
+ 47824 1
= 47829 5
imp 47830 89
all 47831
imp 47832 89
imp 47833 47678
imp 47828 47834
* 402 6
spec 47810 47836 47811
spec 47835 1196 47837
= 47681 47836
= 47659 1
imp 47840 47678
spec 125 47681 6746
spec 47841 47836 47842
= 1 47814
mulS 402 5
law 47845
refl 47836
law 47847
subst 47844 47836 47681 47846 47848
mp 47839 47843 47849
mp 47823 47838 47850
= 47829 442
imp 47852 89
all 47853
imp 47854 89
imp 15784 47855
imp 44865 47856
+ 40778 1
= 47858 805
imp 47859 89
all 47860
imp 47861 89
imp 123 47862
imp 4634 47863
all 47864
+ 31675 1
= 47866 163
imp 47867 89
all 47868
imp 47869 89
imp 123 47870
imp 13707 47871
all 47872
all 47873
spec 172 402 6746
spec 47874 402 47875
spec 47865 6 47876
spec 47857 1 47877
mp 44861 47878 44897
mp 201 47879 6746
mp 47819 47851 47880
mp 47786 47813 47881
= 1197 1197
spec 47780 17 6746
mp 47883 47884 47545
intro 47885
mp 47782 47882 47886
mp 47664 47777 47887
mp 47620 47658 47888
= 1197 1194
= 47462 1
imp 47891 47633
spec 125 1197 6746
spec 47892 1194 47893
= 1 47453
refl 1194
law 47896
subst 47895 1194 278 6746 47897
subst 47891 278 1194 47898 6746
mp 47890 47894 47899
mp 47616 47889 47900
mp 47610 47611 47901
intro 47902
mp 201 47903 45009
intro 47904
dne 47905
intro 47906
intro 47907
intro 47908
gen 47909
gen 47910
gen 47911
gen 47912
gen 47913
gen 47914
mp 1207 47604 47915
intro 47916
imp 5555 89
spec 224 5 31404
mp 219 47919 21378
imp 2596 136
spec 125 5 6746
spec 47921 1 47922
subst 5555 1 5 6746 11420
mp 119 47923 47924
mp 123 6746 47925
intro 47926
mp 47918 47920 47927
intro 47928
gen 47929
gen 47930
mp 1188 47917 47931
intro 47932
+ 5 331
= 47934 142
spec 20321 331 6746
* 5 273
+ 17 47937
= 47938 1
spec 18778 331 18779
subst 47939 332 142 47419 47940
mp 47935 47936 47941
intro 47942
mp 20323 6746 47943
intro 47944
gen 47945
mp 335 47414 47946
intro 47947
dne 47948
intro 47949
gen 47950
gen 47951
gen 47952
gen 47953
mp 1185 47933 47954
intro 47955
s 37264
* 47957 1
* 30992 17
s 47959
= 47958 47960
imp 47961 89
all 47962
imp 47963 89
imp 2548 47964
all 47965
imp 47966 89
all 47967
imp 219 1013
imp 891 47969
all 47970
* 6 291
s 47972
* 47973 1
* 15675 17
s 47975
= 47974 47976
imp 47977 89
all 47978
imp 47979 89
imp 1068 47980
all 47981
imp 47982 89
all 47983
imp 47984 89
imp 47971 47985
imp 1005 47986
spec 1085 17 6746
spec 47987 5 47988
mp 1123 47989 6746
mp 1130 47990 6746
= 5 31215
imp 47992 89
all 47993
imp 47994 89
imp 47995 89
imp 31214 47996
imp 47997 89
imp 1322 46528
imp 1307 47999
all 48000
all 48001
imp 48002 89
imp 47998 48003
imp 48004 89
imp 48005 89
all 48006
imp 48007 89
s 47416
* 272 278
+ 48010 17
* 48009 48011
+ 278 48012
= 48013 280
imp 48014 89
all 48015
imp 48016 89
imp 48017 89
imp 277 48018
imp 48019 89
* 534 127
s 48021
* 533 539
+ 48023 142
* 48022 48024
+ 539 48025
= 48026 1149
imp 48027 89
all 48028
imp 48029 89
imp 48030 89
imp 1147 48031
imp 48032 89
imp 1156 48033
imp 1141 48034
all 48035
all 48036
imp 48037 89
imp 48020 48038
imp 48039 89
s 963
* 325 142
+ 48042 5
* 48041 48043
+ 142 48044
spec 48006 48045 6746
= 25 272
imp 48047 89
all 48048
imp 48049 89
imp 136 45826
spec 190 5 6746
spec 48051 325 48052
= 143 272
imp 48054 89
all 48055
imp 48056 89
imp 17196 136
imp 29056 48058
spec 16860 127 16861
spec 48059 325 48060
mp 16893 48061 6746
+ 8463 1
= 48063 272
imp 48064 89
all 48065
imp 48066 89
= 143 8463
imp 48068 89
all 48069
imp 48070 89
= 5666 611
imp 48072 89
all 48073
imp 48074 89
+ 611 1
= 48076 5
imp 48077 89
all 48078
imp 48079 89
imp 48080 17196
imp 48075 48081
spec 17205 499 17206
spec 48082 325 48083
= 127 499
spec 26831 499 26832
= 1 8463
refl 499
law 48088
subst 48087 499 127 13965 48089
mp 48085 48086 48090
mp 48071 48084 48091
= 48076 1193
imp 48093 89
all 48094
imp 48095 89
imp 17196 48096
imp 12409 48097
+ 13828 1
= 48099 1738
imp 48100 89
all 48101
imp 48102 89
imp 123 48103
imp 12443 48104
all 48105
= 48099 163
imp 48107 89
all 48108
imp 48109 89
imp 123 48110
imp 1123 48111
all 48112
all 48113
spec 172 51 6746
spec 48114 183 48115
spec 48106 127 48116
spec 48098 127 48117
mp 37164 48118 40662
spec 107 127 6746
mp 26173 48119 48120
mp 48067 48092 48121
mp 48057 48062 48122
mp 48050 48053 48123
mp 277 6746 48124
* 1 48043
+ 48126 142
* 48127 326
+ 48128 5
= 48045 48129
spec 48015 48127 6746
s 1100
* 48132 48011
+ 278 48133
* 1 48011
+ 48135 278
* 48136 273
+ 48137 17
= 48134 48138
s 47290
* 30991 291
+ 48141 5
* 48140 48142
+ 291 48143
* 1 48142
+ 48145 291
* 48146 30992
+ 48147 5
= 48144 48148
all 48149
s 47309
* 533 17
+ 48152 5
* 48151 48153
+ 17 48154
* 1 48153
+ 48156 17
* 48157 534
+ 48158 5
= 48155 48159
all 48160
all 48161
spec 1098 325 6746
spec 48162 142 48163
spec 48150 5 48164
spec 48139 1 48165
mp 48130 48131 48166
intro 48167
mp 48017 48125 48168
intro 48169
mp 48020 6746 48170
= 47356 48025
imp 48172 89
all 48173
imp 48174 89
* 15728 1
= 48176 5
imp 48177 89
all 48178
imp 48179 89
= 31528 15734
imp 48181 89
all 48182
imp 48183 89
imp 48184 89
imp 15732 48185
imp 48186 89
imp 48180 48187
imp 15741 48188
+ 48141 127
* 47960 48190
= 184 46136
imp 48192 89
all 48193
imp 48194 89
+ 46141 17
= 288 48196
imp 48197 89
all 48198
imp 48199 89
imp 48200 89
imp 48195 48201
imp 48202 89
* 46136 1
= 48204 5
imp 48205 89
all 48206
imp 48207 89
+ 288 5
= 48209 48196
imp 48210 89
all 48211
imp 48212 89
imp 48213 89
imp 48195 48214
imp 48215 89
imp 48208 48216
imp 48203 48217
all 48218
* 35545 1
= 48220 5
imp 48221 89
all 48222
imp 48223 89
+ 640 5
= 48225 35551
imp 48226 89
all 48227
imp 48228 89
imp 48229 89
imp 35549 48230
imp 48231 89
imp 48224 48232
imp 35558 48233
all 48234
all 48235
+ 1442 5
= 48237 280
imp 48238 89
all 48239
imp 48240 89
imp 48241 89
imp 277 48242
imp 48243 89
imp 1104 48244
imp 35581 48245
all 48246
all 48247
all 48248
spec 1118 291 6746
spec 48249 278 48250
spec 48236 5 48251
spec 48219 1 48252
spec 48189 48191 48253
mp 1156 48254 6746
= 47356 48022
imp 48256 89
all 48257
imp 48258 89
* 35288 142
s 48260
= 48176 48261
imp 48262 89
all 48263
imp 48264 89
* 48261 5
= 48176 48266
imp 48267 89
all 48268
imp 48269 89
imp 48265 48270
= 48204 17
imp 48272 89
all 48273
imp 48274 89
= 48204 69
imp 48276 89
all 48277
imp 48278 89
imp 48275 48279
all 48280
spec 911 47957 6746
spec 48281 47960 48282
spec 48271 48190 48283
* 35856 1
= 48285 48261
imp 48286 89
all 48287
imp 48288 89
imp 3013 48289
spec 48290 5 6746
mp 1141 48291 6746
mp 48259 48284 48292
mp 48175 48255 48293
intro 48294
intro 48295
gen 48296
gen 48297
mp 48037 48171 48298
intro 48299
mp 48040 48046 48300
intro 48301
mp 48008 6746 48302
intro 48303
gen 48304
mp 47968 47991 48305
intro 48306
dne 48307
intro 48308
intro 48309
intro 48310
gen 48311
gen 48312
gen 48313
gen 48314
mp 1180 47956 48315
intro 48316
mp 277 6746 6746
intro 48318
intro 48319
mp 286 6746 48320
intro 48321
dne 48322
mp 277 6746 48323
mp 284 6746 6746
intro 48325
intro 48326
mp 286 6746 48327
intro 48328
dne 48329
= 17090 31215
imp 48331 89
all 48332
imp 48333 89
= 47290 17
imp 48335 89
all 48336
+ 540 142
= 1829 48338
imp 48339 89
all 48340
imp 48341 89
* 8 30992
+ 48343 127
= 17090 48344
spec 48340 8 6746
* 18 534
+ 48347 142
= 22167 48348
* 5 30992
+ 48350 127
subst 17007 291 48351 6746 44119
* 17 534
+ 48353 142
+ 48354 1
= 48355 48348
* 534 5
= 1 48357
refl 47290
law 48359
subst 48358 47290 17 6746 48360
subst 2482 17 47290 48361 11046
+ 48354 48357
= 48363 1
* 1 19767
+ 22182 127
+ 42231 48366
+ 5 48367
+ 18838 48368
+ 48365 48369
+ 1 48370
= 1 48348
= 48348 1
+ 42231 22182
+ 5 48374
+ 18838 48375
+ 48365 48376
+ 1 48377
+ 48378 127
+ 42250 21058
+ 17 48380
+ 21194 48381
+ 43409 48382
+ 5 48383
+ 48384 142
= 48385 1
+ 48377 127
+ 1 48387
+ 48383 142
+ 5 48389
= 48390 8
= 48389 1
+ 48376 127
+ 48365 48393
+ 48382 142
+ 43409 48395
+ 43409 1
= 48396 48397
= 48395 1
+ 48375 127
+ 18838 48400
+ 48381 142
+ 21194 48402
= 48403 22106
= 48402 1
+ 48374 127
+ 5 48406
+ 48380 142
+ 17 48408
= 48409 25
+ 48380 1
+ 42250 22192
= 48411 48412
+ 42384 5
+ 48414 1
+ 42384 8
= 48415 48416
all 48417
spec 23 42231 6746
spec 48418 22182 48419
spec 48413 127 48420
refl 48407
law 48422
subst 48410 48406 48367 48421 48423
+ 48381 1
+ 17 48411
= 48425 48426
spec 18724 48374 18725
spec 48427 127 48428
subst 48405 48407 48368 48424 48429
refl 48401
law 48431
subst 48404 48400 48368 48430 48432
+ 48382 1
+ 21194 48425
= 48434 48435
spec 22162 48375 22163
spec 48436 127 48437
subst 48399 48401 48369 48433 48438
refl 48394
law 48440
subst 48398 48393 48369 48439 48441
+ 48383 1
+ 43409 48434
= 48443 48444
+ 43415 5
+ 48446 1
+ 43415 8
= 48447 48448
all 48449
spec 23 48365 6746
spec 48450 48376 48451
spec 48445 127 48452
subst 48392 48394 48370 48442 48453
refl 48388
law 48455
subst 48391 48387 48370 48454 48456
+ 48384 1
+ 5 48443
= 48458 48459
spec 23 1 6746
spec 22 48377 48461
spec 48460 127 48462
subst 48386 48388 48371 48457 48463
= 48348 18713
= 48347 1
+ 19767 278
+ 51 48467
* 13 48468
+ 19827 291
+ 51 48470
* 26055 48471
= 48472 1
+ 48365 18838
+ 1 48474
+ 48475 48375
+ 43409 21194
+ 5 48477
+ 48478 48381
= 48479 1
+ 48474 48375
+ 1 48481
+ 48477 48381
+ 5 48483
= 48484 8
+ 48477 1
+ 43409 22106
= 48486 48487
spec 48450 18838 48451
spec 48488 48375 48489
refl 48482
law 48491
subst 48485 48481 48377 48490 48492
+ 48478 1
+ 5 48486
= 48494 48495
spec 22 48474 48461
spec 48496 48375 48497
subst 48480 48482 48378 48493 48498
* 1 48468
* 5 48468
+ 48500 48501
* 5 48471
* 17 48471
+ 48503 48504
= 48505 1
+ 48475 48501
+ 48478 48504
= 48508 48494
= 48504 1
* 5 48467
+ 18955 48511
* 17 48470
+ 19534 48513
= 48514 1
+ 5 48511
+ 17 48513
= 48517 25
+ 19827 1
* 17 48519
+ 42250 70
= 48520 48521
spec 43359 19767 43360
spec 48522 278 48523
refl 48516
law 48525
subst 48518 48511 48374 48524 48526
+ 1 48513
= 48514 48528
spec 53 5 6746
refl 48512
law 48531
subst 48529 18955 5 48530 48532
subst 48515 48516 48375 48527 48533
* 17 246
+ 19534 70
= 48535 48536
spec 43359 51 43360
spec 48537 48467 48538
subst 48510 48512 48375 48534 48539
refl 48507
law 48541
subst 48509 48501 48375 48540 48542
+ 1 48504
= 48505 48544
= 48503 1
* 1 48467
+ 52 48547
* 5 48470
+ 18955 48549
= 48550 1
+ 1 48547
+ 5 48549
= 48553 8
* 5 48519
+ 43409 59
= 48555 48556
spec 73 19767 18965
spec 48557 278 48558
refl 48552
law 48560
subst 48554 48547 48474 48559 48561
+ 1 48549
= 48550 48563
refl 48548
law 48565
subst 48564 52 1 18973 48566
subst 48551 48552 48475 48562 48567
spec 18980 48467 18981
subst 48546 48548 48475 48568 48569
refl 48502
law 48571
subst 48545 48500 48475 48570 48572
subst 48506 48507 48476 48543 48573
* 26055 1
+ 59 70
= 48575 48576
spec 80 1 6746
spec 79 5 48578
spec 48577 48468 48579
subst 48473 48502 48476 48574 48580
subst 48473 48476 48378 48499 48581
* 13 30992
* 26055 534
= 48584 48575
= 534 1
+ 48467 51
+ 48470 51
= 48588 1
+ 19767 7056
+ 19827 246
+ 51 48519
= 48591 48592
+ 42252 8
+ 42252 1
+ 5 48595
= 48594 48596
all 48597
spec 34 19767 6746
spec 48598 51 48599
spec 48593 278 48600
+ 19767 18901
+ 19827 41376
= 48603 48519
refl 48602
law 48605
subst 48604 18901 7056 41496 48606
+ 48470 1
+ 19827 298
= 48608 48609
+ 42252 5
+ 48611 1
= 48612 48594
all 48613
spec 23 19767 6746
spec 48614 278 48615
spec 48610 51 48616
subst 48589 48602 48590 48607 48617
subst 48589 48590 48468 48601 48618
s 48467
= 1 48588
+ 48467 0
s 48622
+ 48470 0
s 48624
= 48625 208
add0 48467
law 48627
refl 48623
law 48629
subst 48626 48622 48467 48628 48630
addS 48467 0
law 48632
subst 48589 48623 48620 48631 48633
refl 48587
law 48635
subst 48621 48587 48620 48634 48636
= 534 208
= 533 1
* 6751 278
* 7056 291
= 48641 1
+ 278 19767
spec 29316 19767 29317
+ 611 19767
+ 27568 19827
+ 1 19827
= 48646 48647
spec 56 278 6746
refl 48645
law 48650
subst 48648 611 278 48649 48651
= 43366 43368
spec 18881 142 18882
spec 48653 278 48654
subst 48642 48645 48643 48652 48655
subst 48642 48643 48467 48644 48656
= 533 21082
= 363 1
= 1 18901
= 18901 1
s 26408
= 18423 208
add0 142
law 48664
refl 48662
law 48666
subst 48663 26408 142 48665 48667
addS 142 0
law 48669
subst 48661 48662 402 48668 48670
refl 18710
law 48672
subst 48660 18710 402 48671 48673
subst 48659 18710 6751 18907 48674
refl 30991
law 48676
subst 48658 402 6751 48675 48677
subst 48639 48640 48467 48657 48678
refl 30992
law 48680
subst 48638 30991 48467 48679 48681
subst 48586 48620 48587 48637 48682
subst 48586 48587 48468 48619 48683
refl 48583
law 48685
subst 48585 30992 48468 48684 48686
= 48347 540
refl 48343
law 48689
subst 48688 8 13 26722 48690
subst 48466 48583 48469 48687 48691
subst 48466 48469 48378 48582 48692
refl 48344
law 48694
subst 48465 48343 48378 48693 48695
subst 48373 48379 48371 48464 48696
subst 48372 48344 48371 48697 48695
+ 48368 48475
+ 21058 142
+ 42250 48700
+ 17 48701
+ 48702 48478
= 48703 1
+ 18838 48367
+ 48365 48705
+ 1 48706
+ 5 48707
+ 21194 48701
+ 43409 48709
+ 5 48710
+ 17 48711
= 48712 1
+ 5 48706
+ 1 48714
+ 17 48710
+ 5 48716
= 48717 8
= 48716 1
+ 5 48705
+ 48365 48720
+ 17 48709
+ 43409 48722
= 48723 48397
+ 17 22106
+ 21194 25
= 48725 48726
spec 18704 18838 18705
spec 48727 48367 48728
refl 48721
law 48730
subst 48724 48720 48369 48729 48731
+ 17 48397
+ 43409 25
= 48733 48734
spec 18704 48365 18705
spec 48735 48705 48736
subst 48719 48721 48370 48732 48737
refl 48715
law 48739
subst 48718 48714 48370 48738 48740
spec 18704 1 18705
spec 32 48706 48742
subst 48713 48715 48371 48741 48743
+ 48367 48475
+ 5 48745
+ 48701 48478
+ 17 48747
= 48748 25
= 48747 1
+ 18838 48366
+ 48365 48751
+ 1 48752
+ 42231 48753
+ 21194 48700
+ 43409 48755
+ 5 48756
+ 42250 48757
= 48758 1
+ 42231 48752
+ 1 48760
+ 42250 48756
+ 5 48762
= 48763 8
= 48762 1
+ 42231 48751
+ 48365 48766
+ 42250 48755
+ 43409 48768
= 48769 48397
+ 42250 22106
+ 42250 1
+ 21194 48772
= 48771 48773
+ 42384 1
+ 5 48775
= 48416 48776
all 48777
spec 34 42231 6746
spec 48778 18838 48779
spec 48774 48366 48780
refl 48767
law 48782
subst 48770 48766 48705 48781 48783
+ 42250 48397
+ 43409 48772
= 48785 48786
spec 48778 48365 48779
spec 48787 48751 48788
subst 48765 48767 48706 48784 48789
refl 48761
law 48791
subst 48764 48760 48706 48790 48792
+ 42250 8
+ 5 48772
= 48794 48795
spec 48778 1 48779
spec 48796 48752 48797
subst 48759 48761 48707 48793 48798
+ 48366 48475
+ 42231 48800
+ 48700 48478
+ 42250 48802
= 48803 48772
= 48802 1
+ 48365 22104
+ 1 48806
+ 22182 48807
+ 43409 22146
+ 5 48809
+ 21058 48810
= 48811 1
+ 22182 48806
+ 1 48813
+ 21058 48809
+ 5 48815
= 48816 8
= 48815 1
+ 22182 22104
+ 48365 48819
+ 21058 22146
+ 43409 48821
= 48822 48397
+ 21058 22106
+ 21194 22192
= 48824 48825
+ 5 41755
= 22202 48827
all 48828
spec 34 22182 6746
spec 48829 18838 48830
spec 48826 127 48831
refl 48820
law 48833
subst 48823 48819 48751 48832 48834
+ 21058 48397
+ 43409 22192
= 48836 48837
spec 48829 48365 48830
spec 48838 22104 48839
subst 48818 48820 48752 48835 48840
refl 48814
law 48842
subst 48817 48813 48752 48841 48843
+ 21058 8
+ 5 22192
= 48845 48846
spec 48829 1 48830
spec 48847 48806 48848
subst 48812 48814 48753 48844 48849
+ 127 48475
+ 22182 48851
+ 142 48478
+ 21058 48853
= 48854 22192
= 48853 1
+ 127 48474
+ 1 48857
+ 142 48477
+ 5 48859
= 48860 8
= 48859 1
+ 48365 22112
+ 43409 22114
= 48864 48397
refl 48863
law 48866
subst 48865 22112 22104 22117 48867
+ 142 48397
+ 43409 143
= 48869 48870
spec 18771 48365 18772
spec 48871 18838 48872
subst 48862 48863 48806 48868 48873
refl 48858
law 48875
subst 48861 48857 48806 48874 48876
spec 18771 1 18772
spec 18896 48474 48878
subst 48856 48858 48807 48877 48879
refl 48852
law 48881
subst 48855 48851 48807 48880 48882
+ 48700 1
+ 21058 143
= 48884 48885
spec 22204 127 22205
spec 48886 48475 48887
subst 48805 48852 48808 48883 48888
subst 48805 48808 48753 48850 48889
refl 48801
law 48891
subst 48804 48800 48753 48890 48892
+ 48701 1
+ 42250 48884
= 48894 48895
spec 48418 48366 48419
spec 48896 48475 48897
subst 48750 48801 48754 48893 48898
subst 48750 48754 48707 48799 48899
refl 48746
law 48901
subst 48749 48745 48707 48900 48902
+ 48702 1
+ 17 48894
= 48904 48905
spec 18724 48367 18725
spec 48906 48475 48907
subst 48704 48746 48708 48903 48908
subst 48704 48708 48371 48744 48909
+ 48368 47290
+ 48702 48357
= 48912 48904
= 48357 1
* 48468 1
* 48471 5
= 48916 1
* 48467 1
+ 55 48918
* 48470 5
+ 252 48920
= 48921 1
+ 1 48918
+ 5 48920
= 48924 8
= 48920 1
+ 20037 4098
* 19827 5
+ 48928 4946
= 48929 1
+ 48365 4098
+ 43409 4946
= 48932 48397
refl 48931
law 48934
subst 48933 4098 18838 22132 48935
= 48929 22136
= 48928 1
* 142 18838
* 278 21194
= 48940 1
* 17587 278
* 22182 1
* 5 4098
= 48943 48944
spec 85 142 17597
spec 48945 278 48946
* 2522 278
* 4096 291
= 48949 21082
refl 48948
law 48951
subst 48950 2522 17587 18841 48952
= 1 48949
spec 20200 1 20201
spec 20022 278 48955
subst 48954 48948 48939 48956 48952
subst 48941 48948 48942 48953 48957
subst 48941 48942 48365 48947 48958
* 278 4946
= 48960 4098
refl 20038
law 48962
subst 48961 4098 18838 22132 48963
spec 43580 1 43581
subst 48938 20038 48939 48964 48965
subst 48938 48939 48365 48959 48966
refl 48927
law 48968
subst 48937 20037 48365 48967 48969
subst 48930 48931 48474 48936 48970
* 48470 1
+ 43578 4948
= 48972 48973
* 48611 1
+ 43604 59
= 48975 48976
all 48977
spec 80 19767 6746
spec 48978 278 48979
spec 48974 1 48980
subst 48926 48927 48474 48971 48981
refl 48923
law 48983
subst 48925 48918 48474 48982 48984
+ 1 48920
= 48921 48986
refl 48919
law 48988
subst 48987 55 1 18870 48989
subst 48922 48923 48475 48985 48990
* 48471 1
+ 55 48972
= 48992 48993
spec 18881 48467 18882
spec 48994 1 48995
subst 48917 48919 48475 48991 48996
= 48357 64
subst 48998 30992 48468 48684 48360
subst 48914 48915 48475 48997 48999
refl 48911
law 49001
subst 48913 47290 48475 49000 49002
+ 1 48357
= 48363 49004
= 48354 1
= 48354 18713
= 48353 1
= 48353 70
refl 48350
law 49010
subst 49009 30992 48468 48684 49011
subst 49008 48501 48375 48540 49012
refl 48351
law 49014
subst 49007 48350 48375 49013 49015
subst 49006 48400 48368 48430 49016
+ 48351 47290
refl 49018
law 49019
subst 49005 48351 48368 49017 49020
subst 48364 48911 48699 49003 49021
subst 48364 48699 48371 48910 49022
subst 48364 48371 48344 48698 49023
subst 48356 47290 17 48362 49024
subst 48349 48351 291 48352 49025
mp 48345 48346 49026
intro 49027
mp 48342 6746 49028
intro 49029
gen 49030
mp 48337 6746 49031
intro 49032
dne 49033
mp 48334 6746 49034
intro 49035
gen 49036
mp 283 48330 49037
intro 49038
dne 49039
mp 1109 48324 49040
intro 49041
intro 49042
intro 49043
gen 49044
gen 49045
gen 49046
gen 49047
gen 49048
mp 1119 48317 49049
intro 49050
* 1290 2581
+ 127 49052
= 49053 1
* 127 127
* 17 49055
* 1 49056
+ 17 5483
+ 5 49058
+ 49057 49059
+ 20090 49060
+ 17576 49061
+ 64 49062
* 5 2581
+ 49064 127
* 49065 402
+ 49066 17
= 1 49067
= 49067 1
+ 49057 49058
+ 20090 49070
+ 17576 49071
+ 64 49072
+ 49073 5
* 142 142
* 127 49075
* 5 49076
+ 127 19365
+ 49077 49078
+ 19993 49079
+ 42261 49080
+ 17610 49081
+ 49082 17
= 49083 1
+ 49072 5
+ 64 49085
+ 49081 17
+ 17610 49087
= 49088 42950
= 49087 1
+ 49071 5
+ 17576 49091
+ 49080 17
+ 42261 49093
= 49094 42289
= 49093 1
+ 49070 5
+ 20090 49097
+ 49079 17
+ 19993 49099
+ 19993 1
= 49100 49101
= 49099 1
+ 49058 5
+ 49057 49104
+ 49078 17
+ 49077 49106
+ 49077 1
= 49107 49108
= 49106 1
+ 5 5483
+ 17 49111
+ 127 25
+ 17 128
= 49113 49114
spec 18897 5 18898
spec 49115 5483 49116
+ 17 42928
+ 19365 17
+ 127 49119
= 49120 128
+ 19365 1
+ 1 19365
= 49122 49123
spec 15 5483 6746
spec 49124 5 49125
refl 49118
law 49127
subst 49121 42928 49111 49126 49128
+ 49078 1
+ 127 49122
= 49130 49131
spec 18916 5483 18917
spec 49132 5 49133
subst 49110 49118 49112 49129 49134
subst 49110 49112 49059 49117 49135
refl 49105
law 49137
subst 49109 49104 49059 49136 49138
+ 49079 1
+ 49077 49130
= 49140 49141
* 278 278
* 142 49143
* 17 49144
+ 49145 5
+ 49146 1
+ 49145 8
= 49147 49148
all 49149
spec 23 49057 6746
spec 49150 49058 49151
spec 49142 5 49152
subst 49103 49105 49060 49139 49153
refl 49098
law 49155
subst 49102 49097 49060 49154 49156
+ 49080 1
+ 19993 49140
= 49158 49159
* 17 19767
+ 49161 5
+ 49162 1
+ 49161 8
= 49163 49164
all 49165
spec 23 20090 6746
spec 49166 49070 49167
spec 49160 5 49168
subst 49096 49098 49061 49157 49169
refl 49092
law 49171
subst 49095 49091 49061 49170 49172
+ 49081 1
+ 42261 49158
= 49174 49175
spec 42664 49071 42665
spec 49176 5 49177
subst 49090 49092 49062 49173 49178
refl 49086
law 49180
subst 49089 49085 49062 49179 49181
+ 49082 1
+ 17610 49174
= 49183 49184
spec 43832 49072 43833
spec 49185 5 49186
subst 49084 49086 49063 49182 49187
= 49067 42
= 49066 1
+ 20090 17
+ 64 49191
* 49192 10345
+ 19993 127
+ 17610 49194
* 49195 6751
= 49196 1
+ 64 17576
+ 49198 49071
+ 17610 42261
+ 49200 1
+ 17610 42289
= 49201 49202
spec 43832 17576 43833
spec 49203 49071 49204
* 64 10345
* 49191 10345
+ 49206 49207
* 17610 6751
* 49194 6751
+ 49209 49210
= 49211 1
+ 49198 49207
+ 49200 49210
= 49214 49201
= 49210 1
+ 20090 49057
+ 49217 49058
+ 19993 49077
+ 49219 1
+ 19993 49108
= 49220 49221
spec 49166 49057 49167
spec 49222 49058 49223
* 20090 10345
* 17 10345
+ 49225 49226
* 19993 6751
* 127 6751
+ 49228 49229
= 49230 1
+ 49217 49226
+ 49219 49229
= 49233 49220
= 49229 1
+ 19534 5483
* 127 51
+ 49237 19365
= 49238 49123
refl 49236
law 49240
subst 49239 19534 17 19535 49241
* 127 246
+ 49237 900
= 49243 49244
* 142 8
+ 2520 2522
= 49246 49247
all 49248
spec 74 17 6746
spec 49249 51 49250
spec 49245 127 49251
subst 49235 49236 49058 49242 49252
refl 49232
law 49254
subst 49234 49226 49058 49253 49255
+ 1 49229
= 49230 49257
= 49228 1
* 20090 51
* 20090 127
+ 49260 49261
* 19993 51
* 19993 142
+ 49263 49264
= 49265 1
+ 20090 49261
+ 19993 49264
= 49268 49101
= 49264 1
* 5483 127
* 1 49271
* 19365 142
* 5 49273
= 49274 59
spec 20153 127 20154
refl 49272
law 49277
subst 49275 49271 49056 49276 49278
* 19993 1
* 5 20151
= 49280 49281
spec 85 5483 17597
spec 49282 127 49283
subst 49270 49272 49057 49279 49284
refl 49267
law 49286
subst 49269 49261 49057 49285 49287
+ 1 49264
= 49265 49289
spec 53 20090 6746
refl 49262
law 49292
subst 49290 49260 20090 49291 49293
subst 49266 49267 49217 49288 49294
* 19993 246
+ 49263 49280
= 49296 49297
* 49161 8
* 49161 5
* 49161 1
+ 49300 49301
= 49299 49302
all 49303
spec 74 20090 6746
spec 49304 51 49305
spec 49298 127 49306
subst 49259 49262 49217 49295 49307
refl 49227
law 49309
subst 49258 49225 49217 49308 49310
subst 49231 49232 49218 49256 49311
* 49194 1
+ 49280 900
= 49313 49314
* 49162 1
+ 49301 59
= 49316 49317
all 49318
spec 80 20090 6746
spec 49319 17 49320
spec 49315 10345 49321
subst 49216 49227 49218 49312 49322
subst 49216 49218 49071 49224 49323
refl 49213
law 49325
subst 49215 49207 49071 49324 49326
+ 1 49210
= 49211 49328
= 49209 1
* 64 51
+ 49331 17609
* 17610 51
+ 49333 42884
= 49334 1
+ 64 17609
+ 17610 42884
= 49337 42950
refl 49336
law 49339
subst 49338 17609 17576 17615 49340
+ 1 42884
= 49334 49342
spec 53 64 6746
refl 49332
law 49345
subst 49343 49331 64 49344 49346
subst 49335 49336 49198 49341 49347
* 17610 246
+ 49333 17611
= 49349 49350
spec 43795 51 43796
spec 49351 127 49352
subst 49330 49332 49198 49348 49353
refl 49208
law 49355
subst 49329 49206 49198 49354 49356
subst 49212 49213 49199 49327 49357
* 49195 1
+ 17611 49313
= 49359 49360
spec 42932 49191 42933
spec 49361 10345 49362
subst 49197 49208 49199 49358 49363
subst 49197 49199 49073 49205 49364
* 49192 271
* 49195 402
= 49367 49359
= 402 1
= 1 18710
= 18710 1
s 26281
= 48662 208
refl 49372
law 49374
subst 49373 26281 127 36744 49375
addS 127 0
law 49377
subst 49371 49372 271 49376 49378
refl 18708
law 49380
subst 49370 18708 271 49379 49381
subst 49369 18708 10345 18716 49382
refl 49366
law 49384
subst 49368 271 10345 49383 49385
* 1 402
= 49066 49387
= 49065 1
+ 64 20090
+ 49390 17
+ 17610 19993
+ 49392 1
+ 17610 49101
= 49393 49394
spec 43832 20090 43833
spec 49395 17 49396
= 49065 22167
= 49064 1
* 1 49111
* 5 25
+ 17610 59
= 49401 49402
spec 73 5 18965
spec 49403 5483 49404
= 49064 59
= 2581 1
= 2581 42
refl 1088
law 49409
subst 49408 994 5483 20099 49410
subst 49407 42928 49111 49126 49411
refl 1091
law 49413
subst 49406 1088 49111 49412 49414
subst 49399 49400 49390 49405 49415
refl 1092
law 49417
subst 49398 1091 49390 49416 49418
subst 49389 49391 49192 49397 49419
refl 1093
law 49421
subst 49388 1092 49192 49420 49422
subst 49190 49366 49193 49386 49423
subst 49190 49193 49073 49365 49424
refl 1094
law 49426
subst 49189 1093 49073 49425 49427
subst 49069 49074 49063 49188 49428
subst 49068 1094 49063 49429 49427
+ 49057 49111
+ 20090 49431
+ 17576 49432
+ 64 49433
+ 17 49434
+ 17 19365
+ 49077 49436
+ 19993 49437
+ 42261 49438
+ 17610 49439
+ 127 49440
= 49441 1
+ 17 49433
+ 64 49443
+ 127 49439
+ 17610 49445
= 49446 42950
= 49445 1
+ 17 49432
+ 17576 49449
+ 127 49438
+ 42261 49451
= 49452 42289
= 49451 1
+ 17 49431
+ 20090 49455
+ 127 49437
+ 19993 49457
= 49458 49101
= 49457 1
+ 49057 49112
+ 127 49436
+ 49077 49462
= 49463 49108
refl 49461
law 49465
subst 49464 49112 49059 49117 49466
+ 127 49108
+ 49077 128
= 49468 49469
spec 18897 49057 18898
spec 49470 49111 49471
subst 49460 49461 49060 49467 49472
refl 49456
law 49474
subst 49459 49455 49060 49473 49475
+ 127 49101
+ 19993 128
= 49477 49478
spec 18897 20090 18898
spec 49479 49431 49480
subst 49454 49456 49061 49476 49481
refl 49450
law 49483
subst 49453 49449 49061 49482 49484
+ 127 42289
+ 42261 128
= 49486 49487
spec 18897 17576 18898
spec 49488 49432 49489
subst 49448 49450 49062 49485 49490
refl 49444
law 49492
subst 49447 49443 49062 49491 49493
+ 127 42950
+ 17610 128
= 49495 49496
spec 18897 64 18898
spec 49497 49433 49498
subst 49442 49444 49063 49494 49499
= 49053 128
= 49052 1
+ 1 17579
+ 51 49503
* 49504 49111
+ 5 17581
+ 51 49506
* 49507 49436
= 49508 1
+ 17576 49217
+ 64 49510
+ 49111 49511
+ 42261 49219
+ 17610 49513
+ 49436 49514
= 49515 1
+ 49057 5483
+ 20090 49517
+ 17576 49518
+ 64 49519
+ 5 49520
+ 49077 19365
+ 19993 49522
+ 42261 49523
+ 17610 49524
+ 17 49525
= 49526 1
+ 5 49519
+ 64 49528
+ 17 49524
+ 17610 49530
= 49531 42950
= 49530 1
+ 5 49518
+ 17576 49534
+ 17 49523
+ 42261 49536
= 49537 42289
= 49536 1
+ 5 49517
+ 20090 49540
+ 17 49522
+ 19993 49542
= 49543 49101
+ 17 49108
+ 49077 25
= 49545 49546
spec 18704 49057 18705
spec 49547 5483 49548
refl 49541
law 49550
subst 49544 49540 49431 49549 49551
+ 17 49101
+ 19993 25
= 49553 49554
spec 18704 20090 18705
spec 49555 49517 49556
subst 49539 49541 49432 49552 49557
refl 49535
law 49559
subst 49538 49534 49432 49558 49560
+ 17 42289
+ 42261 25
= 49562 49563
spec 18704 17576 18705
spec 49564 49518 49565
subst 49533 49535 49433 49561 49566
refl 49529
law 49568
subst 49532 49528 49433 49567 49569
+ 17 42950
+ 17610 25
= 49571 49572
spec 18704 64 18705
spec 49573 49519 49574
subst 49527 49529 49434 49570 49575
+ 5483 49511
+ 5 49577
+ 19365 49514
+ 17 49579
= 49580 25
= 49579 1
+ 5483 49510
+ 64 49583
+ 19365 49513
+ 17610 49585
= 49586 42950
= 49585 1
+ 5483 49217
+ 17576 49589
+ 19365 49219
+ 42261 49591
= 49592 42289
= 49591 1
+ 5483 49057
+ 20090 49595
+ 19365 49077
+ 19993 49597
= 49598 49101
spec 49124 49057 49125
refl 49596
law 49601
subst 49599 49595 49517 49600 49602
+ 19365 49101
+ 19993 49122
= 49604 49605
+ 19767 8
+ 19767 1
+ 5 49608
= 49607 49609
all 49610
spec 34 5483 6746
spec 49611 20090 49612
spec 49606 49057 49613
subst 49594 49596 49518 49603 49614
refl 49590
law 49616
subst 49593 49589 49518 49615 49617
+ 19365 42289
+ 42261 49122
= 49619 49620
spec 49611 17576 49612
spec 49621 49217 49622
subst 49588 49590 49519 49618 49623
refl 49584
law 49625
subst 49587 49583 49519 49624 49626
+ 19365 42950
+ 17610 49122
= 49628 49629
spec 49611 64 49612
spec 49630 49510 49631
subst 49582 49584 49520 49627 49632
refl 49578
law 49634
subst 49581 49577 49520 49633 49635
+ 49436 1
+ 17 49122
= 49637 49638
spec 18724 5483 18725
spec 49639 49511 49640
subst 49516 49578 49521 49636 49641
subst 49516 49521 49434 49576 49642
* 51 49111
* 49503 49111
+ 49644 49645
* 51 49436
* 49506 49436
+ 49647 49648
= 49649 1
+ 49111 49645
+ 49436 49648
= 49652 49637
= 49648 1
+ 17576 49057
+ 49390 49655
+ 42261 49077
+ 49392 49657
= 49658 1
+ 20090 49655
+ 64 49660
+ 19993 49657
+ 17610 49662
= 49663 42950
+ 19993 42289
+ 42261 49101
= 49665 49666
+ 49161 1
+ 5 49668
= 49164 49669
all 49670
spec 34 20090 6746
spec 49671 17576 49672
spec 49667 49057 49673
refl 49661
law 49675
subst 49664 49660 49510 49674 49676
spec 49395 49655 49396
subst 49659 49661 49511 49677 49678
* 17579 49111
+ 49400 49680
* 5 49436
* 17581 49436
+ 49682 49683
= 49684 1
+ 49390 49680
+ 49392 49683
= 49687 49393
= 49683 1
* 17579 5483
+ 17580 49690
* 17581 19365
+ 17582 49692
= 49693 1
+ 17576 49690
+ 42261 49692
= 49696 42289
= 49692 1
* 127 5483
* 1 49699
* 142 19365
* 5 49701
= 49702 59
= 49701 1
* 994 127
* 2580 142
= 49706 17587
refl 49705
law 49708
subst 49707 994 5483 20099 49709
= 1 49706
* 142 900
= 20077 49712
spec 20023 17 20024
spec 49713 127 49714
subst 49711 49705 49699 49715 49709
subst 49704 49705 49271 49710 49716
subst 49704 49271 49056 49276 49717
refl 49700
law 49719
subst 49703 49699 49056 49718 49720
spec 17596 5483 17598
subst 49698 49700 49057 49721 49722
refl 49695
law 49724
subst 49697 49690 49057 49723 49725
+ 1 49692
= 49693 49727
refl 49691
law 49729
subst 49728 17580 17576 17600 49730
subst 49694 49695 49655 49726 49731
* 17581 25
+ 17582 17594
= 49733 49734
* 5473 8
* 5473 5
* 5473 1
+ 49737 49738
= 49736 49739
all 49740
spec 74 17579 6746
spec 49741 5 49742
spec 49735 5483 49743
subst 49689 49691 49655 49732 49744
refl 49686
law 49746
subst 49688 49680 49655 49745 49747
+ 1 49683
= 49684 49749
refl 49681
law 49751
subst 49750 49400 49390 49405 49752
subst 49685 49686 49656 49748 49753
* 49506 1
+ 59 17594
= 49755 49756
spec 79 17579 48578
spec 49757 49111 49758
subst 49654 49681 49656 49754 49759
subst 49654 49656 49511 49679 49760
refl 49651
law 49762
subst 49653 49645 49511 49761 49763
+ 1 49648
= 49649 49765
= 49647 1
* 51 5483
+ 252 49768
* 51 19365
+ 13828 49770
= 49771 1
+ 5 49768
+ 17 49770
= 49774 25
spec 56 5483 6746
refl 49773
law 49777
subst 49775 49768 5483 49776 49778
+ 1 49770
= 49771 49780
refl 49769
law 49782
subst 49781 252 5 43012 49783
subst 49772 49773 49111 49779 49784
* 51 25
+ 13828 55
= 49786 49787
spec 42859 5 42860
spec 49788 5483 49789
subst 49767 49769 49111 49785 49790
refl 49646
law 49792
subst 49766 49644 49111 49791 49793
subst 49650 49651 49512 49764 49794
* 49507 1
+ 55 49755
= 49796 49797
spec 18881 49503 18882
spec 49798 49111 49799
subst 49509 49646 49512 49795 49800
subst 49509 49512 49434 49643 49801
* 49504 1088
* 49507 2581
= 49804 49796
refl 49803
law 49806
subst 49805 1088 49111 49412 49807
* 1 2581
= 49052 49809
= 1290 1
+ 49503 51
+ 49506 51
= 49813 1
+ 51 17579
+ 1 49815
+ 5 246
= 49817 41403
spec 34 1 6746
spec 33 51 49819
spec 49818 17579 49820
+ 17579 51
+ 1 49822
+ 17581 51
+ 5 49824
= 49825 8
+ 17581 1
+ 1 17581
= 49827 49828
spec 15 17579 6746
spec 49829 51 49830
refl 49823
law 49832
subst 49826 49822 49815 49831 49833
+ 49506 1
+ 5 49827
= 49835 49836
spec 22 17579 48461
spec 49837 51 49838
subst 49814 49823 49816 49834 49839
subst 49814 49816 49504 49821 49840
s 49503
= 1 49813
+ 49503 0
s 49844
+ 49506 0
s 49846
= 49847 208
add0 49503
law 49849
refl 49845
law 49851
subst 49848 49844 49503 49850 49852
addS 49503 0
law 49854
subst 49814 49845 49842 49853 49855
refl 49812
law 49857
subst 49843 49812 49842 49856 49858
= 1290 208
= 1193 1
* 10345 1
* 6751 5
= 49863 1
+ 55 900
+ 252 2520
= 49866 1
+ 1 900
+ 5 2520
= 49869 8
refl 49868
law 49871
subst 49870 900 17579 17603 49872
+ 1 2520
= 49866 49874
refl 49865
law 49876
subst 49875 55 1 18870 49877
subst 49867 49868 49503 49873 49878
* 6751 1
+ 55 2522
= 49880 49881
spec 18881 127 18882
spec 49882 1 49883
subst 49864 49865 49503 49879 49884
= 1193 64
refl 949
law 49887
subst 49886 271 10345 49383 49888
subst 49861 49862 49503 49885 49889
refl 1087
law 49891
subst 49860 949 49503 49890 49892
subst 49811 49842 49812 49859 49893
subst 49811 49812 49504 49841 49894
refl 1089
law 49896
subst 49810 1087 49504 49895 49897
subst 49502 49803 49505 49808 49898
subst 49502 49505 49434 49802 49899
refl 1090
law 49901
subst 49501 1089 49434 49900 49902
subst 49054 49435 49063 49500 49903
subst 49054 49063 1094 49430 49904
gen 49905
gen 49906
gen 49907
gen 49908
mp 1099 49051 49909
intro 49910
imp 1068 47964
all 49912
imp 49913 89
all 49914
imp 49915 89
imp 219 49916
all 49917
spec 49917 1 6746
mp 107 49919 16836
intro 49920
imp 948 47964
all 49922
imp 49923 89
all 49924
imp 49925 89
imp 1024 49926
imp 49917 49927
all 49928
imp 270 1077
all 49930
imp 49931 89
all 49932
imp 49933 89
imp 112 49934
ind 49917
s 37209
* 49937 1
* 326 0
s 49939
= 49938 49940
imp 49941 89
all 49942
imp 49943 89
imp 270 49944
all 49945
spec 49932 0 6746
mp 49946 49947 32092
intro 49948
intro 49949
mp 49935 49936 49950
spec 47253 5 47254
mp 117 49952 47256
mp 1024 49953 6746
mp 219 6746 49954
* 534 17
s 49956
= 47974 49957
imp 49958 89
all 49959
imp 49960 89
imp 20336 49961
all 49962
imp 49963 89
all 49964
imp 49965 89
* 1029 5
= 49967 48140
imp 49968 89
all 49969
imp 49970 89
imp 49971 89
all 49972
* 1143 5
= 49974 48151
imp 49975 89
all 49976
imp 49977 89
imp 49978 89
all 49979
imp 49980 89
imp 2548 49981
imp 26173 49982
imp 46851 49983
imp 2637 49984
imp 37200 16942
imp 891 49986
all 49987
* 1309 5
s 48176
= 49989 49990
imp 49991 89
all 49992
imp 49993 89
imp 49994 89
all 49995
imp 49996 89
imp 1024 49997
imp 20323 49998
imp 49988 49999
imp 20418 50000
all 50001
imp 1009 17006
imp 891 50003
all 50004
* 1341 5
* 46210 1
s 50007
= 50006 50008
imp 50009 89
all 50010
imp 50011 89
imp 50012 89
all 50013
imp 50014 89
imp 1024 50015
imp 1020 50016
imp 50005 50017
imp 20455 50018
all 50019
all 50020
spec 1045 127 6746
spec 50021 17 50022
spec 50002 17 50023
spec 49985 5 50024
mp 1005 50025 6746
mp 1016 50026 6746
mp 20230 50027 26209
mp 1362 50028 6746
* 35288 17
s 50030
= 48285 50031
imp 50032 89
all 50033
imp 50034 89
imp 3681 50035
all 50036
imp 50037 89
all 50038
imp 50039 89
* 47075 1
* 35822 17
s 50042
= 50041 50043
imp 50044 89
all 50045
imp 50046 89
imp 3314 50047
all 50048
imp 50049 89
all 50050
imp 50051 89
* 142 50031
+ 50053 17
* 35288 50054
s 50055
= 48285 50056
imp 50057 89
all 50058
imp 50059 89
imp 3681 50060
all 50061
* 17 48140
+ 50063 1
spec 50050 50064 6746
* 1341 1
= 50066 5
imp 50067 89
all 50068
imp 50069 89
s 48357
* 48022 50071
* 127 50071
+ 50073 5
* 534 50074
s 50075
= 1 50056
* 35288 1
s 50078
* 142 50079
+ 50080 1
* 35288 50081
s 50082
* 48261 50079
= 50083 50084
* 35822 1
s 50086
* 5 50087
+ 50088 1
* 35822 50089
s 50090
* 35822 5
s 50092
* 50093 50087
= 50091 50094
all 50095
spec 1056 534 6746
spec 50096 127 50097
spec 50085 5 50098
refl 50076
law 50100
subst 50077 50076 50072 50099 50101
imp 10354 89
* 48261 50031
= 48285 50104
imp 50105 89
all 50106
imp 50107 89
* 35822 278
s 50109
= 50066 50110
imp 50111 89
all 50112
imp 50113 89
* 50110 5
= 50066 50115
imp 50116 89
all 50117
imp 50118 89
imp 50114 50119
= 48220 17
imp 50121 89
all 50122
imp 50123 89
= 48220 69
imp 50125 89
all 50126
imp 50127 89
imp 50124 50128
all 50129
* 208 291
s 50131
spec 911 50132 6746
spec 50130 48022 50133
spec 50120 50071 50134
= 50041 50110
imp 50136 89
all 50137
imp 50138 89
imp 3013 50139
spec 50140 1 6746
spec 224 142 31404
spec 913 142 20337
mp 3681 50143 6746
mp 38931 50142 50144
mp 50103 50145 6746
mp 2589 50141 50146
mp 48289 50135 50147
mp 50108 6746 50148
intro 50149
* 35822 127
s 50151
* 50110 50152
= 50041 50153
imp 50154 89
all 50155
imp 50156 89
subst 5555 1 142 6746 11420
* 441 432
s 50159
* 50160 1
= 50161 5
imp 50162 89
all 50163
imp 50164 89
* 50071 48022
= 1 50104
* 48261 1
* 1 48261
= 50168 50169
spec 66 48022 6746
spec 50170 50071 50171
refl 50072
law 50173
subst 50167 50072 50166 50172 50174
* 46180 1
= 50176 50031
imp 50177 89
all 50178
imp 50179 89
= 50161 50152
imp 50181 89
all 50182
imp 50183 89
* 50152 5
= 50161 50185
imp 50186 89
all 50187
imp 50188 89
imp 50184 50189
* 804 288
s 50191
* 50192 1
= 50193 17
imp 50194 89
all 50195
imp 50196 89
= 50193 69
imp 50198 89
all 50199
imp 50200 89
imp 50197 50201
all 50202
spec 911 46151 6746
spec 50203 50071 50204
spec 50190 48022 50205
* 46151 17
= 50207 50071
spec 50178 17 6746
mp 50208 50209 6746
intro 50210
mp 50180 50206 50211
subst 50165 50166 50072 50175 50212
subst 50157 142 1 50158 50213
mp 50108 6746 50214
intro 50215
mp 50103 50150 50216
intro 50217
dne 50218
subst 50070 50072 50076 50102 50219
intro 50220
gen 50221
mp 50062 50065 50222
intro 50223
mp 50052 6746 50224
intro 50225
gen 50226
mp 49970 6746 50227
intro 50228
dne 50229
mp 50040 6746 50230
intro 50231
gen 50232
mp 49973 50029 50233
intro 50234
dne 50235
mp 49966 6746 50236
intro 50237
gen 50238
mp 49915 49955 50239
intro 50240
dne 50241
intro 50242
intro 50243
gen 50244
mp 49929 49951 50245
mp 49918 49921 50246
intro 50247
intro 50248
gen 50249
gen 50250
mp 1086 49911 50251
intro 50252
s 163
* 17 50254
+ 50255 5
* 127 50256
s 50257
= 50258 1
* 17 17
* 5 50260
* 1 50261
+ 17601 17610
+ 50262 50263
+ 51 50264
s 994
* 50266 50254
= 1 50267
= 50267 1
+ 51 17610
+ 51 17601
* 50270 50271
+ 51 5483
+ 51 17575
* 50273 50274
= 50275 1
+ 50262 17610
+ 50271 50277
* 5 49056
+ 50279 5483
+ 50274 50280
= 50281 1
+ 17601 50277
+ 51 50283
+ 17575 50280
+ 51 50285
= 50286 246
+ 50279 1
+ 17575 50288
+ 50279 18836
= 50289 50290
+ 5478 8
+ 5478 1
+ 5 50293
= 50292 50294
all 50295
spec 34 17601 6746
spec 50296 50262 50297
spec 50291 17610 50298
refl 50284
law 50300
subst 50287 50283 50264 50299 50301
+ 50274 1
+ 51 18836
= 50303 50304
spec 41405 17601 41406
spec 50305 50277 50306
subst 50282 50284 50265 50302 50307
* 51 50271
* 17610 50271
+ 50309 50310
* 51 50274
* 5483 50274
+ 50312 50313
= 50314 1
+ 50271 50310
+ 50274 50313
= 50317 50303
= 50313 1
+ 17610 50262
+ 5483 1
+ 1 5483
= 50321 50322
spec 15 17610 6746
spec 50323 50262 50324
* 17610 17601
+ 49333 50326
* 5483 51
* 5483 17575
+ 50328 50329
= 50330 1
+ 17610 50326
+ 5483 50329
= 50333 50321
= 50329 1
* 1 50260
* 5 50336
* 5 49055
* 17 50338
= 50339 1
* 64 50260
spec 17613 50260 17614
* 59 50260
* 69 49055
* 1 49055
= 50344 50345
refl 50343
law 50347
subst 50346 59 64 17619 50348
= 1 50344
spec 84 50260 42964
subst 50350 50343 50337 50351 50348
subst 50340 50343 50341 50349 50352
subst 50340 50341 50262 50342 50353
* 17 17601
* 5 50355
* 127 17575
* 17 50357
= 50358 70
= 50357 1
* 17601 17
spec 20130 17 20131
* 70 17
* 163 127
= 50364 17579
refl 50363
law 50366
subst 50365 70 17601 18849 50367
= 1 50364
spec 20007 17 20141
subst 50369 50363 50355 50370 50367
subst 50360 50363 50361 50368 50371
subst 50360 50361 50336 50362 50372
refl 50356
law 50374
subst 50359 50355 50336 50373 50375
spec 21200 17601 21201
subst 50335 50356 50337 50376 50377
subst 50335 50337 50262 50354 50378
refl 50332
law 50380
subst 50334 50326 50262 50379 50381
+ 1 50329
= 50330 50383
spec 53 17610 6746
refl 50327
law 50386
subst 50384 49333 17610 50385 50387
subst 50331 50332 50320 50382 50388
* 5483 246
+ 50328 20123
= 50390 50391
* 19365 8
+ 19995 20151
= 50393 50394
all 50395
spec 74 17610 6746
spec 50396 51 50397
spec 50392 17601 50398
subst 50319 50327 50320 50389 50399
subst 50319 50320 50277 50325 50400
refl 50316
law 50402
subst 50318 50310 50277 50401 50403
+ 1 50313
= 50314 50405
= 50312 1
* 51 17601
+ 21760 50408
* 51 17575
+ 21760 50410
= 50411 1
+ 51 50408
+ 51 50410
= 50414 246
spec 56 17601 6746
refl 50413
law 50417
subst 50415 50408 17601 50416 50418
+ 1 50410
= 50411 50420
refl 50409
law 50422
subst 50421 21760 51 21761 50423
subst 50412 50413 50271 50419 50424
* 51 246
+ 21760 55
= 50426 50427
spec 42859 51 42860
spec 50428 17601 50429
subst 50407 50409 50271 50425 50430
refl 50311
law 50432
subst 50406 50309 50271 50431 50433
subst 50315 50316 50278 50404 50434
* 50273 1
+ 55 20123
= 50436 50437
spec 18881 17610 18882
spec 50438 50271 50439
subst 50276 50311 50278 50435 50440
subst 50276 50278 50265 50308 50441
* 50270 1047
* 50273 50254
= 50444 50436
= 50254 1
+ 17601 51
+ 1 17575
= 18836 50448
spec 15 17601 6746
spec 50449 51 50450
s 17601
+ 17575 51
= 1 50453
= 50453 1
+ 17601 0
s 50456
+ 17575 0
s 50458
= 50459 208
add0 17601
law 50461
refl 50457
law 50463
subst 50460 50456 17601 50462 50464
addS 17601 0
law 50466
subst 50455 50457 50452 50465 50467
refl 50447
law 50469
subst 50454 50447 50452 50468 50470
= 50254 208
refl 1047
law 50473
subst 50472 70 17601 18849 50474
subst 50446 50452 50447 50471 50475
subst 50446 50447 50271 50451 50476
refl 50443
law 50478
subst 50445 1047 50271 50477 50479
* 1 50254
= 50267 50481
= 50266 1
+ 17610 51
spec 50323 51 50324
s 17610
+ 5483 51
= 1 50487
= 50487 1
+ 17610 0
s 50490
+ 5483 0
s 50492
= 50493 208
add0 17610
law 50495
refl 50491
law 50497
subst 50494 50490 17610 50496 50498
addS 17610 0
law 50500
subst 50489 50491 50486 50499 50501
refl 50484
law 50503
subst 50488 50484 50486 50502 50504
= 50266 208
refl 1052
law 50507
subst 50506 69 17610 19397 50508
subst 50483 50486 50484 50505 50509
subst 50483 50484 50270 50485 50510
refl 1053
law 50512
subst 50482 1052 50270 50511 50513
subst 50269 50443 50272 50480 50514
subst 50269 50272 50265 50442 50515
subst 50268 1053 50265 50516 50513
+ 50264 51
+ 17575 5483
+ 50279 50519
+ 50520 51
= 50521 1
+ 51 50263
+ 50262 50523
+ 50279 246
+ 51 50288
= 50525 50526
* 17 49076
+ 50528 8
+ 50528 1
+ 5 50530
= 50529 50531
all 50532
spec 34 50262 6746
spec 50533 51 50534
spec 50527 50263 50535
+ 50263 51
+ 50262 50537
+ 50519 51
+ 50279 50539
= 50540 50288
= 50539 1
+ 17601 50270
+ 17575 246
= 50544 50304
spec 50296 51 50297
spec 50545 17610 50546
+ 17601 50484
+ 17575 50487
= 50549 18836
refl 50548
law 50551
subst 50550 50484 50270 50485 50552
+ 50519 1
+ 17575 50321
= 50554 50555
+ 5478 5
+ 50557 1
= 50558 50292
all 50559
spec 23 17601 6746
spec 50560 17610 50561
spec 50556 51 50562
subst 50542 50548 50543 50553 50563
subst 50542 50543 50523 50547 50564
refl 50538
law 50566
subst 50541 50537 50523 50565 50567
+ 50520 1
+ 50279 50554
= 50569 50570
+ 50528 5
+ 50572 1
= 50573 50529
all 50574
spec 23 50262 6746
spec 50575 50263 50576
spec 50571 51 50577
subst 50522 50538 50524 50568 50578
subst 50522 50524 50265 50536 50579
s 50264
= 1 50521
+ 50264 0
s 50583
+ 50520 0
s 50585
= 50586 208
add0 50264
law 50588
refl 50584
law 50590
subst 50587 50583 50264 50589 50591
addS 50264 0
law 50593
subst 50522 50584 50581 50592 50594
refl 50518
law 50596
subst 50582 50518 50581 50595 50597
= 50258 208
= 50257 1
* 1 17610
+ 50601 5
+ 1 50602
* 17 50603
* 5 5483
+ 50605 17
+ 5 50606
* 127 50607
= 50608 1
* 17 50602
+ 70 50610
* 127 50606
+ 163 50612
= 50613 1
+ 17601 50610
+ 17575 50612
= 50616 18836
= 50612 1
* 17 50601
+ 50619 69
* 127 50605
+ 50621 994
= 50622 1
+ 50262 69
+ 50279 994
= 50625 50288
refl 50624
law 50627
subst 50626 69 17610 19397 50628
+ 1 994
= 50622 50630
= 50621 1
* 17 17610
* 1 50633
* 5 49699
= 50635 59
= 49699 1
* 17610 17
spec 21200 17 21201
* 69 17
= 49705 17579
refl 50640
law 50642
subst 50641 69 17610 19397 50643
= 1 49705
spec 21210 17 21211
subst 50645 50640 50633 50646 50643
subst 50637 50640 50638 50644 50647
subst 50637 50638 50261 50639 50648
refl 50634
law 50650
subst 50636 50633 50261 50649 50651
* 17601 17610
spec 20130 17610 20131
* 70 17610
* 163 5483
= 50656 20090
refl 50655
law 50658
subst 50657 70 17601 18849 50659
= 1 50656
spec 20007 17610 20141
subst 50661 50655 50619 50662 50659
subst 50632 50655 50653 50660 50663
subst 50632 50653 50634 50654 50664
subst 50632 50634 50262 50652 50665
refl 50620
law 50667
subst 50631 50619 50262 50666 50668
subst 50623 50624 50277 50629 50669
+ 50605 1
* 127 50671
+ 50621 900
= 50672 50673
spec 49249 50601 49250
spec 50674 5 50675
subst 50618 50620 50277 50670 50676
refl 50615
law 50678
subst 50617 50610 50277 50677 50679
+ 1 50612
= 50613 50681
refl 50611
law 50683
subst 50682 70 17601 18849 50684
subst 50614 50615 50283 50680 50685
spec 49249 1 49250
spec 43358 50602 50687
subst 50609 50611 50283 50686 50688
subst 50609 50283 50264 50299 50689
= 50257 900
= 50256 1
+ 50602 1
+ 50606 5
= 50694 1
+ 50601 13
+ 50605 8
+ 5 50671
= 50697 50698
* 17 19365
+ 50700 8
+ 50700 1
+ 5 50702
= 50701 50703
all 50704
spec 34 50601 6746
spec 50705 1 50706
spec 50699 5 50707
+ 50601 8
+ 50605 18
= 50710 50671
refl 50709
law 50712
subst 50711 8 13 26722 50713
+ 50606 1
+ 50605 25
= 50715 50716
+ 50700 5
+ 50718 1
= 50719 50701
all 50720
spec 23 50601 6746
spec 50721 5 50722
spec 50717 1 50723
subst 50695 50709 50696 50714 50724
subst 50695 50696 50603 50708 50725
= 50256 13
= 50255 1
* 5 50271
* 17 50274
= 50730 1
+ 5 50601
spec 18778 50601 18779
* 5 17601
+ 18955 50734
* 17 17575
+ 19534 50736
= 50737 1
+ 5 50734
+ 17 50736
= 50740 25
= 50736 1
* 64 17
spec 17613 17 17614
* 59 17
* 69 127
= 50746 17579
refl 50745
law 50748
subst 50747 59 64 17619 50749
= 1 50746
spec 84 17 42964
subst 50751 50745 50734 50752 50749
subst 50742 50745 50743 50750 50753
subst 50742 50743 50601 50744 50754
refl 50739
law 50756
subst 50741 50734 50601 50755 50757
+ 1 50736
= 50737 50759
refl 50735
law 50761
subst 50760 18955 5 48530 50762
subst 50738 50739 50732 50758 50763
spec 48537 17601 48538
subst 50731 50735 50732 50764 50765
subst 50731 50732 50602 50733 50766
= 50255 70
refl 1048
law 50769
subst 50768 1047 50271 50477 50770
subst 50728 50729 50602 50767 50771
refl 1049
law 50773
subst 50727 1048 50602 50772 50774
subst 50692 50693 50603 50726 50775
refl 1050
law 50777
subst 50691 1049 50603 50776 50778
subst 50600 50604 50264 50690 50779
refl 1051
law 50781
subst 50599 1050 50264 50780 50782
subst 50259 50581 50518 50598 50783
subst 50259 50518 50265 50580 50784
subst 50259 50265 1053 50517 50785
gen 50786
gen 50787
gen 50788
mp 1057 50253 50789
intro 50790
* 15675 5
* 46151 1
s 50793
= 50792 50794
imp 50795 89
all 50796
imp 50797 89
imp 50798 89
all 50799
imp 50800 89
= 58 278
imp 50802 89
all 50803
spec 46850 208 6746
spec 250 1 6746
mp 250 50805 50806
spec 20344 127 20345
+ 208 5
= 50809 17
spec 1066 5 6746
+ 6 17
= 50812 1
+ 51 13
+ 183 5
= 1 50815
= 50815 1
+ 10394 5
= 50818 1
+ 51 18
= 50820 246
refl 41403
law 50822
subst 50821 8 13 26722 50823
= 16724 18699
spec 41405 5 41406
spec 50825 1 50826
subst 50819 41403 50814 50824 50827
= 50815 13
refl 7
law 50830
subst 50829 6 9943 18797 50831
subst 50817 16711 50814 50828 50832
subst 50816 7 50814 50833 50831
+ 246 5
spec 41405 1 41406
spec 41404 5 50836
= 50812 42
refl 50809
law 50839
subst 50838 208 246 16760 50840
subst 50813 50835 50814 50837 50841
subst 50813 50814 7 50834 50842
subst 50813 7 17 6746 50843
mp 50810 50811 50844
intro 50845
mp 1068 50808 50846
mp 2127 50847 6746
mp 2548 50807 50848
* 31256 5
s 50176
= 50850 50851
imp 50852 89
all 50853
imp 50854 89
imp 50855 89
all 50856
imp 50857 89
* 15675 1
* 15674 15674
* 15674 50860
s 50861
= 50859 50862
imp 50863 89
all 50864
= 246 15674
imp 50866 89
all 50867
imp 50868 89
spec 992 1025 6746
spec 40659 278 40660
mp 37164 50871 40662
mp 20418 50872 6746
mp 50869 50870 50873
* 519 5
s 50161
= 50875 50876
imp 50877 89
all 50878
imp 50879 89
imp 50880 89
all 50881
imp 50882 89
* 402 31255
* 19245 50884
+ 50885 5
* 31256 50886
= 50887 50851
imp 50888 89
all 50889
imp 50890 89
* 271 15674
* 11348 50892
+ 50893 1
spec 50881 50894 6746
* 15675 50894
* 46151 50893
s 50897
= 50896 50898
spec 50889 50893 6746
= 50887 1
* 15675 50893
+ 50902 50859
* 31256 50885
+ 50904 50850
= 50905 1
+ 50902 50862
* 31255 31255
* 31255 50908
s 50909
+ 50904 50910
= 50911 1
* 1142 50893
s 50913
+ 50902 50914
* 15727 50885
s 50916
+ 50904 50917
= 50918 1
+ 15675 1142
* 50920 50893
s 50921
+ 31256 15727
* 50923 50885
s 50924
* 1 50885
s 50926
= 50925 50927
= 1 46180
= 46180 1
+ 271 183
* 50931 291
s 50932
+ 402 271
* 50934 539
s 50935
= 50936 1
+ 15674 1142
s 50938
= 1 50923
+ 31256 1
+ 31255 1
s 50942
= 50941 50943
spec 11 15674 6746
spec 50944 1142 50945
refl 50920
law 50947
subst 50940 50920 50939 50946 50948
= 50936 208
* 50934 1
+ 1196 949
= 50951 50952
+ 363 5
* 50954 1
+ 12146 59
= 50955 50956
all 50957
spec 80 271 6746
spec 50958 183 50959
spec 50953 291 50960
refl 50933
law 50962
subst 50950 50932 50938 50961 50963
subst 50937 50939 50920 50949 50964
s 21075
= 46180 50966
s 1817
= 1 50934
addS 271 17
law 50970
refl 50931
law 50972
subst 50969 50931 50968 50971 50973
= 363 208
+ 402 127
= 1 50976
refl 1817
law 50978
subst 50977 1817 142 6746 50979
refl 402
law 50981
subst 50975 142 1817 50980 50982
subst 48659 50968 50931 50974 50983
refl 46151
law 50985
subst 50967 402 50931 50984 50986
subst 50930 50933 50920 50965 50987
subst 50929 46151 50920 50988 50986
refl 50922
law 50990
subst 50928 50920 46151 50989 50991
+ 50902 50913
s 50993
+ 50904 50916
s 50995
= 50996 208
= 1 50924
* 50923 1
* 31256 1
* 15727 1
+ 51000 51001
= 50999 51002
+ 519 5
* 51004 1
* 519 1
+ 51006 59
= 51005 51007
all 51008
spec 80 15675 6746
spec 51009 1142 51010
spec 51003 50893 51011
refl 50921
law 51013
subst 50998 50921 50993 51012 51014
refl 50994
law 51016
subst 50997 50993 50921 51015 51017
addS 50902 50913
law 51019
subst 50919 50994 50922 51018 51020
subst 50919 50922 50898 50992 51021
+ 50904 208
= 50911 51023
= 1 50916
= 50916 1
* 183 11348
* 291 50892
* 51027 51028
* 539 50884
* 1 51030
= 51031 50909
* 271 19245
= 1 51033
= 51033 1
* 271 340
* 402 45513
= 51037 1196
refl 51036
law 51039
subst 51038 340 291 6746 51040
+ 50605 17575
+ 17610 51042
+ 5 51043
= 1 51037
= 51037 1
+ 5 17610
* 10345 51047
* 6751 49058
= 51049 1
+ 51047 51042
+ 49058 1
+ 17 50321
= 51052 51053
spec 18724 17610 18725
spec 51054 51042 51055
* 51 51047
* 127 51047
+ 51057 51058
* 51 49058
* 142 49058
+ 51060 51061
= 51062 1
+ 51047 51058
+ 49058 51061
= 51065 51052
= 51061 1
+ 17575 50605
+ 1 5478
= 50293 51069
spec 15 17575 6746
spec 51070 50605 51071
* 127 17610
+ 163 51073
* 142 5483
+ 161 51075
= 51076 1
+ 17575 51073
+ 5478 51075
= 51079 50293
= 51075 1
* 5 994
* 17 2580
= 51083 70
refl 51082
law 51085
subst 51084 994 5483 20099 51086
* 17575 17
spec 20004 17 20010
* 163 17
* 161 127
= 51091 17579
refl 51090
law 51093
subst 51092 163 17575 17590 51094
= 1 51091
spec 20019 17 20025
subst 51096 51090 51073 51097 51094
subst 51081 51090 51088 51095 51098
subst 51081 51088 51082 51089 51099
subst 51081 51082 50605 51087 51100
refl 51078
law 51102
subst 51080 51073 50605 51101 51103
+ 1 51075
= 51076 51105
refl 51074
law 51107
subst 51106 163 17575 17590 51108
subst 51077 51078 51068 51104 51109
* 142 25
+ 161 2522
= 51111 51112
* 278 8
+ 4096 4098
= 51114 51115
all 51116
spec 74 127 6746
spec 51117 5 51118
spec 51113 17610 51119
subst 51067 51074 51068 51110 51120
subst 51067 51068 51042 51072 51121
refl 51064
law 51123
subst 51066 51058 51042 51122 51124
+ 1 51061
= 51062 51126
= 51060 1
* 51 17610
+ 252 51129
+ 13828 49768
= 51131 1
+ 5 51129
+ 17 49768
= 51134 25
spec 56 17610 6746
refl 51133
law 51137
subst 51135 51129 17610 51136 51138
+ 1 49768
= 51131 51140
refl 51130
law 51142
subst 51141 252 5 43012 51143
subst 51132 51133 51047 51139 51144
spec 49788 17610 49789
subst 51128 51130 51047 51145 51146
refl 51059
law 51148
subst 51127 51057 51047 51147 51149
subst 51063 51064 51051 51125 51150
spec 49882 51047 49883
subst 51050 51059 51051 51151 51152
subst 51050 51051 51044 51056 51153
* 10345 340
* 6751 45513
= 51156 49880
= 45513 1
* 10394 5
* 10345 17
= 51160 1
+ 252 69
+ 13828 994
= 51163 1
+ 5 69
+ 17 994
= 51166 25
refl 51165
law 51168
subst 51167 69 17610 19397 51169
= 51163 50630
refl 51162
law 51172
subst 51171 252 5 43012 51173
subst 51164 51165 51047 51170 51174
= 49862 49865
spec 18881 17 18882
spec 51176 5 51177
subst 51161 51162 51047 51175 51178
= 45513 17601
= 271 1
spec 26008 51 26009
= 1 18708
= 18708 1
= 49372 208
refl 18784
law 51186
subst 51185 18514 17 18516 51187
addS 17 0
law 51189
subst 51184 18784 183 51188 51190
refl 18781
law 51192
subst 51183 18781 183 51191 51193
subst 51181 18781 10394 51182 51194
refl 340
law 51196
subst 51180 183 10394 51195 51197
subst 51158 51159 51047 51179 51198
refl 51155
law 51200
subst 51157 340 51047 51199 51201
* 1 45513
= 51037 51203
subst 51204 271 10345 49383 51040
subst 51046 51155 51048 51202 51205
subst 51046 51048 51044 51154 51206
subst 51045 51036 51044 51207 51040
+ 5 17575
* 10394 51209
+ 17 5478
* 10345 51211
= 51212 1
+ 17610 50605
+ 51209 51214
+ 5483 50700
+ 51211 51216
= 51217 1
+ 17575 51214
+ 5 51219
+ 5478 51216
+ 17 51221
= 51222 25
= 51221 1
+ 17610 51068
+ 5478 50700
+ 5483 51226
= 51227 50321
refl 51225
law 51229
subst 51228 51068 51042 51072 51230
+ 5478 50321
+ 5483 50293
= 51232 51233
+ 19684 8
+ 19684 1
+ 5 51236
= 51235 51237
all 51238
spec 34 17575 6746
spec 51239 17610 51240
spec 51234 50605 51241
subst 51224 51225 51043 51231 51242
refl 51220
law 51244
subst 51223 51219 51043 51243 51245
+ 51211 1
+ 17 50293
= 51247 51248
spec 18724 17575 18725
spec 51249 51214 51250
subst 51218 51220 51044 51246 51251
* 51 51209
* 17 51209
+ 51253 51254
* 51 51211
* 127 51211
+ 51256 51257
= 51258 1
+ 51209 51254
+ 51211 51257
= 51261 51247
= 51257 1
+ 69 50736
* 127 5478
+ 994 51265
= 51266 1
+ 17610 50736
+ 5483 51265
= 51269 50321
= 51265 1
* 17610 127
spec 21200 127 21201
* 994 142
= 51274 17587
refl 50746
law 51276
subst 51275 69 17610 19397 51277
= 1 51274
spec 21210 127 21211
subst 51279 50746 50736 51280 51277
subst 51271 50746 51272 51278 51281
subst 51271 51272 50605 51273 51282
refl 51268
law 51284
subst 51270 50736 50605 51283 51285
+ 1 51265
= 51266 51287
refl 51264
law 51289
subst 51288 69 17610 19397 51290
subst 51267 51268 51214 51286 51291
* 127 25
+ 994 900
= 51293 51294
spec 49249 5 49250
spec 51295 17575 51296
subst 51263 51264 51214 51292 51297
refl 51260
law 51299
subst 51262 51254 51214 51298 51300
+ 1 51257
= 51258 51302
= 51256 1
+ 252 50410
* 51 5478
+ 13828 51306
= 51307 1
+ 5 50410
+ 17 51306
= 51310 25
spec 56 17575 6746
refl 51309
law 51313
subst 51311 50410 17575 51312 51314
+ 1 51306
= 51307 51316
refl 51305
law 51318
subst 51317 252 5 43012 51319
subst 51308 51309 51209 51315 51320
spec 49788 17575 49789
subst 51304 51305 51209 51321 51322
refl 51255
law 51324
subst 51303 51253 51209 51323 51325
subst 51259 51260 51215 51301 51326
spec 51176 51209 51177
subst 51213 51255 51215 51327 51328
subst 51213 51215 51044 51252 51329
* 10394 11348
* 10345 19245
= 51332 49862
= 19245 1
* 10345 5
* 6751 17
= 51336 1
+ 252 163
+ 13828 161
= 51339 1
+ 5 163
+ 17 161
= 51342 25
refl 51341
law 51344
subst 51343 163 17575 17590 51345
+ 1 161
= 51339 51347
refl 51338
law 51349
subst 51348 252 5 43012 51350
subst 51340 51341 51209 51346 51351
spec 49882 5 49883
subst 51337 51338 51209 51352 51353
= 19245 17601
refl 11348
law 51356
subst 51355 271 10345 49383 51357
subst 51334 51335 51209 51354 51358
refl 51331
law 51360
subst 51333 11348 51209 51359 51361
* 1 19245
= 51033 51363
refl 51027
law 51365
subst 51364 183 10394 51195 51366
subst 51035 51331 51210 51362 51367
subst 51035 51210 51044 51330 51368
subst 51035 51044 51036 51208 51369
subst 51035 51036 15674 51041 51370
subst 51034 51027 15674 51371 51366
* 31255 1
= 51373 50909
= 1 51030
= 51030 1
* 291 271
* 51377 15674
* 539 402
* 51379 31255
* 1 31255
= 51380 51381
spec 21076 271 21077
refl 51378
law 51384
subst 51382 51377 15674 51383 51385
= 1 51380
* 51379 1
* 539 1196
= 51388 51389
spec 21104 271 21105
spec 51390 15674 51391
subst 51387 51378 51028 51392 51385
subst 51376 51378 50860 51386 51393
refl 51028
law 51395
subst 51375 51028 50860 51394 51396
refl 50861
law 51398
subst 51374 50860 51028 51397 51399
subst 51032 15674 51027 51372 51400
* 19245 1
* 15727 51402
* 51033 17055
= 51403 51404
* 46135 59
* 1193 2651
= 51406 51407
all 51408
* 19259 59
* 1738 70
= 51410 51411
all 51412
all 51413
spec 1000 183 6746
spec 51414 291 51415
spec 51409 11348 51416
spec 51405 50892 51417
subst 51026 51029 50861 51401 51418
refl 50913
law 51420
subst 51025 50913 50861 51419 51421
refl 50907
law 51423
subst 51024 50861 50913 51422 51424
subst 50912 50915 50898 51022 51425
+ 50904 1
= 50905 51427
refl 50903
law 51429
subst 51428 50859 50862 6746 51430
subst 50906 50907 50898 51426 51431
+ 50885 1
* 31256 51433
+ 50904 51000
= 51434 51435
* 519 8
+ 50875 51006
= 51437 51438
all 51439
spec 74 15675 6746
spec 51440 50893 51441
spec 51436 1 51442
subst 50901 50903 50898 51432 51443
mp 50899 50900 51444
intro 51445
mp 50891 50895 51446
intro 51447
mp 50883 6746 51448
intro 51449
gen 51450
mp 50865 50874 51451
intro 51452
dne 51453
mp 50858 6746 51454
intro 51455
gen 51456
mp 50804 50849 51457
intro 51458
dne 51459
mp 50801 6746 51460
intro 51461
gen 51462
mp 1023 6746 51463
intro 51464
dne 51465
intro 51466
intro 51467
intro 51468
intro 51469
gen 51470
gen 51471
gen 51472
gen 51473
mp 1046 50791 51474
intro 51475
* 2580 69
= 51477 1
* 127 83
* 127 69
* 142 51480
= 51481 1
* 127 17612
* 161 163
= 1 51484
spec 20019 70 20025
refl 996
law 51487
subst 51485 996 51483 51486 51488
= 51481 2522
= 51480 1
* 17 163
= 1 51492
= 51492 1
= 51492 70
refl 17612
law 51496
subst 51495 70 17601 18849 51497
subst 51494 50734 50601 50755 51498
subst 51493 17612 50601 51499 51497
* 17 64
= 51073 1
* 1 69
= 51082 59
refl 51503
law 51505
subst 51504 69 17610 19397 51506
* 17601 5
spec 20130 5 20131
* 70 5
= 51090 17601
refl 51510
law 51512
subst 51511 70 17601 18849 51513
= 1 51090
spec 20007 5 20141
subst 51515 51510 51501 51516 51513
subst 51502 51510 51508 51514 51517
subst 51502 51508 51503 51509 51518
subst 51502 51503 50601 51507 51519
= 51480 900
refl 83
law 51522
subst 51521 59 64 17619 51523
subst 51491 51501 50601 51520 51524
subst 51491 50601 17612 51500 51525
refl 51479
law 51527
subst 51490 83 17612 51526 51528
subst 51482 51483 996 51489 51529
spec 49713 59 49714
subst 51478 51479 996 51530 51531
gen 51532
gen 51533
gen 51534
gen 51535
mp 1001 51476 51536
intro 51537
* 17 50260
s 51539
= 1765 51540
imp 51541 89
all 51542
imp 51543 89
s 59
* 6 51545
= 51546 987
spec 51542 51545 6746
s 64
* 208 51549
* 1 1
* 1 51551
s 51552
= 51550 51553
* 6 5
s 51555
* 11221 51556
= 51557 1
+ 51551 51552
+ 51551 51559
+ 51551 51560
+ 1 51561
+ 1 51562
+ 1 51563
+ 51 51564
+ 51 51565
* 208 208
* 208 51567
s 51568
* 6 6
* 6 51570
s 51571
= 1 51572
= 51572 1
+ 51565 51
+ 985 986
+ 985 51576
+ 985 51577
+ 5 51578
+ 5 51579
+ 5 51580
+ 51 51581
+ 51582 51
= 51583 1
+ 51564 51
+ 51 51585
+ 51581 51
+ 51 51587
= 51588 246
= 51587 1
+ 51 51563
+ 1 51591
spec 49818 51563 49820
+ 51563 51
+ 1 51594
+ 51580 51
+ 5 51596
= 51597 8
= 51596 1
+ 51 51562
+ 1 51600
spec 49818 51562 49820
+ 51562 51
+ 1 51603
+ 51579 51
+ 5 51605
= 51606 8
= 51605 1
+ 51 51561
+ 1 51609
spec 49818 51561 49820
+ 51561 51
+ 1 51612
+ 51578 51
+ 5 51614
= 51615 8
= 51614 1
+ 51 51560
+ 51551 51618
+ 985 246
+ 985 1
+ 51 51621
= 51620 51622
+ 50260 8
+ 50260 1
+ 5 51625
= 51624 51626
all 51627
spec 34 51551 6746
spec 51628 51 51629
spec 51623 51560 51630
+ 51560 51
+ 51551 51632
+ 51577 51
+ 985 51634
= 51635 51621
= 51634 1
+ 51 51559
+ 51551 51638
spec 51623 51559 51630
+ 51559 51
+ 51551 51641
+ 51576 51
+ 985 51643
= 51644 51621
= 51643 1
+ 51 51552
+ 51551 51647
spec 51623 51552 51630
+ 51552 51
+ 51551 51650
+ 986 51
+ 985 51652
= 51653 51621
+ 986 1
+ 1 986
= 51655 51656
spec 15 51552 6746
spec 51657 51 51658
refl 51651
law 51660
subst 51654 51650 51647 51659 51661
+ 51576 1
+ 985 51655
= 51663 51664
+ 50260 5
+ 51666 1
= 51667 51624
all 51668
spec 23 51551 6746
spec 51669 51552 51670
spec 51665 51 51671
subst 51646 51651 51648 51662 51672
subst 51646 51648 51638 51649 51673
refl 51642
law 51675
subst 51645 51641 51638 51674 51676
+ 51577 1
+ 985 51663
= 51678 51679
spec 51669 51559 51670
spec 51680 51 51681
subst 51637 51642 51639 51677 51682
subst 51637 51639 51618 51640 51683
refl 51633
law 51685
subst 51636 51632 51618 51684 51686
+ 51578 1
+ 985 51678
= 51688 51689
spec 51669 51560 51670
spec 51690 51 51691
subst 51617 51633 51619 51687 51692
subst 51617 51619 51609 51631 51693
refl 51613
law 51695
subst 51616 51612 51609 51694 51696
+ 51579 1
+ 5 51688
= 51698 51699
spec 22 51561 48461
spec 51700 51 51701
subst 51608 51613 51610 51697 51702
subst 51608 51610 51600 51611 51703
refl 51604
law 51705
subst 51607 51603 51600 51704 51706
+ 51580 1
+ 5 51698
= 51708 51709
spec 22 51562 48461
spec 51710 51 51711
subst 51599 51604 51601 51707 51712
subst 51599 51601 51591 51602 51713
refl 51595
law 51715
subst 51598 51594 51591 51714 51716
+ 51581 1
+ 5 51708
= 51718 51719
spec 22 51563 48461
spec 51720 51 51721
subst 51590 51595 51592 51717 51722
subst 51590 51592 51565 51593 51723
refl 51586
law 51725
subst 51589 51585 51565 51724 51726
+ 51582 1
+ 51 51718
= 51728 51729
spec 41405 51564 41406
spec 51730 51 51731
subst 51584 51586 51566 51727 51732
s 51565
= 1 51583
+ 51565 0
s 51736
+ 51582 0
s 51738
= 51739 208
add0 51565
law 51741
refl 51737
law 51743
subst 51740 51736 51565 51742 51744
addS 51565 0
law 51746
subst 51584 51737 51734 51745 51747
refl 51575
law 51749
subst 51735 51575 51734 51748 51750
= 51572 208
= 51571 1
+ 1 51551
+ 1 51754
+ 51 51755
* 246 51756
+ 5 985
+ 5 51758
+ 51 51759
* 9943 51760
= 51761 1
+ 1 51560
+ 51756 51763
+ 5 51577
+ 51760 51765
= 51766 1
+ 51755 51763
+ 51 51768
+ 51759 51765
+ 51 51770
= 51771 246
= 51770 1
+ 51754 51763
+ 1 51774
+ 51758 51765
+ 5 51776
= 51777 8
= 51776 1
+ 51551 51763
+ 1 51780
+ 985 51765
+ 5 51782
= 51783 8
+ 985 8
+ 5 51621
= 51785 51786
spec 51628 1 51629
spec 51787 51560 51788
refl 51781
law 51790
subst 51784 51780 51562 51789 51791
+ 51758 1
= 51793 51786
spec 22 51551 48461
spec 51794 51763 51795
subst 51779 51781 51563 51792 51796
refl 51775
law 51798
subst 51778 51774 51563 51797 51799
+ 51759 1
+ 5 51793
= 51801 51802
spec 22 51754 48461
spec 51803 51763 51804
subst 51773 51775 51564 51800 51805
refl 51769
law 51807
subst 51772 51768 51564 51806 51808
+ 51760 1
+ 51 51801
= 51810 51811
spec 41405 51755 41406
spec 51812 51763 51813
subst 51767 51769 51565 51809 51814
* 51 51756
* 1 51756
+ 51816 51817
* 51 51760
* 5 51760
+ 51819 51820
= 51821 1
+ 51756 51817
+ 51760 51820
= 51824 51810
= 51820 1
* 1 51755
+ 52 51827
* 5 51759
+ 18955 51829
= 51830 1
+ 1 51827
+ 5 51829
= 51833 8
= 51829 1
* 1 51754
+ 51551 51836
* 5 51758
+ 985 51838
= 51839 51621
* 5 8
+ 985 59
= 51841 51842
spec 73 1 18965
spec 51843 51551 51844
refl 51837
law 51846
subst 51840 51836 51559 51845 51847
spec 51843 51754 51844
subst 51835 51837 51560 51848 51849
refl 51832
law 51851
subst 51834 51827 51560 51850 51852
+ 1 51829
= 51830 51854
refl 51828
law 51856
subst 51855 52 1 18973 51857
subst 51831 51832 51763 51853 51858
spec 18980 51755 18981
subst 51826 51828 51763 51859 51860
refl 51823
law 51862
subst 51825 51817 51763 51861 51863
+ 1 51820
= 51821 51865
= 51819 1
* 51 51755
+ 21760 51868
* 51 51759
+ 21760 51870
= 51871 1
+ 51 51868
+ 51 51870
= 51874 246
= 51870 1
* 51 51754
+ 55 51877
* 51 51758
+ 252 51879
= 51880 1
+ 1 51877
+ 5 51879
= 51883 8
= 51879 1
* 51 51551
+ 55 51886
* 51 985
+ 252 51888
= 51889 1
+ 1 51886
+ 5 51888
= 51892 8
spec 56 51551 6746
refl 51891
law 51895
subst 51893 51886 51551 51894 51896
+ 1 51888
= 51889 51898
refl 51887
law 51900
subst 51899 55 1 18870 51901
subst 51890 51891 51754 51897 51902
spec 42859 1 42860
spec 42858 51551 51904
subst 51885 51887 51754 51903 51905
refl 51882
law 51907
subst 51884 51877 51754 51906 51908
+ 1 51879
= 51880 51910
refl 51878
law 51912
subst 51911 55 1 18870 51913
subst 51881 51882 51755 51909 51914
spec 42858 51754 51904
subst 51876 51878 51755 51915 51916
refl 51873
law 51918
subst 51875 51868 51755 51917 51919
+ 1 51870
= 51871 51921
refl 51869
law 51923
subst 51922 21760 51 21761 51924
subst 51872 51873 51756 51920 51925
spec 50428 51755 50429
subst 51867 51869 51756 51926 51927
refl 51818
law 51929
subst 51866 51816 51756 51928 51930
subst 51822 51823 51764 51864 51931
spec 18881 1 18882
spec 18880 51756 51933
subst 51762 51818 51764 51932 51934
subst 51762 51764 51565 51815 51935
* 246 51567
* 9943 51570
= 51938 18878
= 51570 1
* 246 246
* 9943 9943
= 51942 1
+ 246 51754
spec 41404 51754 50836
* 1 246
+ 50426 51946
* 51 9943
* 5 9943
+ 51948 51949
= 51950 1
+ 246 51946
+ 9943 51949
= 51953 16711
= 51949 1
+ 52 51551
+ 18955 985
+ 1 985
= 51957 51958
refl 51956
law 51960
subst 51959 52 1 18973 51961
spec 18980 1 18981
subst 51955 51956 51754 51962 51963
refl 51952
law 51965
subst 51954 51946 51754 51964 51966
+ 1 51949
= 51950 51968
= 51948 1
+ 21760 252
= 51971 1
+ 51 55
+ 51 252
= 51974 246
refl 51973
law 51976
subst 51975 55 1 18870 51977
+ 1 252
= 51971 51979
refl 50427
law 51981
subst 51980 21760 51 21761 51982
subst 51972 51973 246 51978 51983
spec 50428 1 50429
subst 51970 50427 246 51984 51985
refl 51947
law 51987
subst 51969 50426 246 51986 51988
subst 51951 51952 51944 51967 51989
spec 18880 246 51933
subst 51943 51947 51944 51990 51991
subst 51943 51944 51756 51945 51992
* 246 208
* 9943 6
= 51995 18878
refl 51994
law 51997
subst 51996 208 246 16760 51998
* 1 6
= 51570 52000
refl 51567
law 52002
subst 52001 208 246 16760 52003
subst 51940 51994 51941 51999 52004
subst 51940 51941 51756 51993 52005
refl 51937
law 52007
subst 51939 51567 51756 52006 52008
* 1 51570
= 51571 52010
refl 51568
law 52012
subst 52011 208 246 16760 52013
subst 51753 51937 51757 52009 52014
subst 51753 51757 51565 51936 52015
refl 51569
law 52017
subst 51752 51568 51565 52016 52018
subst 51574 51734 51575 51751 52019
subst 51574 51575 51566 51733 52020
subst 51573 51569 51566 52021 52018
+ 51 246
+ 51 51754
* 52023 52024
+ 51 9943
+ 51 51758
* 52026 52027
= 52028 1
+ 1 51763
+ 51 52030
+ 52024 52031
+ 5 51765
+ 51 52033
+ 52027 52034
= 52035 1
+ 51754 52031
+ 51 52037
+ 51758 52034
+ 51 52039
= 52040 246
= 52039 1
+ 51551 52031
+ 1 52043
+ 985 52034
+ 5 52045
= 52046 8
= 52045 1
+ 51551 52030
+ 51 52049
+ 985 52033
+ 51 52051
= 52052 246
= 52051 1
spec 51787 51763 51788
subst 52054 51781 51563 51792 52055
refl 52050
law 52057
subst 52053 52049 51563 52056 52058
spec 51623 52030 51630
subst 52048 52050 51591 52059 52060
refl 52044
law 52062
subst 52047 52043 51591 52061 52063
spec 51794 52031 51795
subst 52042 52044 51592 52064 52065
subst 52042 51592 51565 51593 52066
refl 52038
law 52068
subst 52041 52037 51565 52067 52069
+ 52027 1
+ 51 51793
= 52071 52072
spec 41405 51754 41406
spec 52073 52031 52074
subst 52036 52038 51566 52070 52075
* 51 52024
* 246 52024
+ 52077 52078
* 51 52027
* 9943 52027
+ 52080 52081
= 52082 1
+ 52024 52078
+ 52027 52081
= 52085 52071
= 52081 1
+ 1 51559
+ 52024 52088
+ 5 51576
+ 52027 52090
= 52091 1
+ 51754 52088
+ 51 52093
+ 51758 52090
+ 51 52095
= 52096 246
= 52095 1
+ 51551 52088
+ 1 52099
+ 985 52090
+ 5 52101
= 52102 8
spec 51787 51559 51788
refl 52100
law 52105
subst 52103 52099 51763 52104 52106
spec 51794 52088 51795
subst 52098 52100 52030 52107 52108
refl 52094
law 52110
subst 52097 52093 52030 52109 52111
spec 52073 52088 52074
subst 52092 52094 52031 52112 52113
* 1 52024
+ 52077 52115
* 5 52027
+ 52080 52117
= 52118 1
+ 52024 52115
+ 52027 52117
= 52121 52071
= 52117 1
+ 52 51836
+ 18955 51838
= 52125 1
+ 1 51836
+ 5 51838
= 52128 8
refl 52127
law 52130
subst 52129 51836 51559 51845 52131
+ 1 51838
= 52125 52133
refl 52124
law 52135
subst 52134 52 1 18973 52136
subst 52126 52127 52088 52132 52137
spec 18980 51754 18981
subst 52123 52124 52088 52138 52139
refl 52120
law 52141
subst 52122 52115 52088 52140 52142
+ 1 52117
= 52118 52144
= 52080 1
+ 21760 51877
+ 21760 51879
= 52148 1
+ 51 51877
+ 51 51879
= 52151 246
refl 52150
law 52153
subst 52152 51877 51754 51906 52154
= 52148 51910
refl 52147
law 52157
subst 52156 21760 51 21761 52158
subst 52149 52150 52024 52155 52159
spec 50428 51754 50429
subst 52146 52147 52024 52160 52161
refl 52116
law 52163
subst 52145 52077 52024 52162 52164
subst 52119 52120 52089 52143 52165
spec 18880 52024 51933
subst 52087 52116 52089 52166 52167
subst 52087 52089 52031 52114 52168
refl 52084
law 52170
subst 52086 52078 52031 52169 52171
+ 1 52081
= 52082 52173
refl 52079
law 52175
subst 52174 52077 52024 52162 52176
subst 52083 52084 52032 52172 52177
* 52026 1
+ 55 18878
= 52179 52180
spec 18881 246 18882
spec 52181 52024 52182
subst 52029 52079 52032 52178 52183
subst 52029 52032 51566 52076 52184
* 208 1
s 52186
* 52023 52187
* 52026 51556
= 52189 52179
= 51556 1
+ 51754 51
+ 51758 51
= 52193 1
+ 51 51551
+ 1 52195
spec 49818 51551 49820
+ 51551 51
+ 1 52198
+ 985 51
+ 5 52200
= 52201 8
= 51621 51958
spec 15 51551 6746
spec 52203 51 52204
refl 52199
law 52206
subst 52202 52198 52195 52205 52207
spec 51794 51 51795
subst 52194 52199 52196 52208 52209
subst 52194 52196 52024 52197 52210
s 51754
= 1 52193
+ 51754 0
s 52214
+ 51758 0
s 52216
= 52217 208
add0 51754
law 52219
refl 52215
law 52221
subst 52218 52214 51754 52220 52222
addS 51754 0
law 52224
subst 52194 52215 52212 52223 52225
refl 52192
law 52227
subst 52213 52192 52212 52226 52228
= 51556 208
= 51555 1
* 246 1
* 9943 5
= 52233 1
+ 55 51551
+ 252 985
= 52236 51958
refl 52235
law 52238
subst 52237 55 1 18870 52239
spec 18880 1 51933
subst 52234 52235 51754 52240 52241
= 51555 64
refl 52186
law 52244
subst 52243 208 246 16760 52245
subst 52231 52232 51754 52242 52246
refl 52187
law 52248
subst 52230 52186 51754 52247 52249
subst 52191 52212 52192 52229 52250
subst 52191 52192 52024 52211 52251
refl 52188
law 52253
subst 52190 52187 52024 52252 52254
* 1 51556
= 51557 52256
s 208
= 11221 1
+ 246 51
+ 9943 51
= 52261 1
+ 51 16738
+ 51 16741
= 52264 246
refl 52263
law 52266
subst 52265 16738 246 16740 52267
spec 41404 51 50836
subst 52262 52263 52023 52268 52269
s 246
= 1 52261
+ 246 0
s 52273
+ 9943 0
s 52275
= 52276 208
add0 246
law 52278
refl 52274
law 52280
subst 52277 52273 246 52279 52281
addS 246 0
law 52283
subst 52262 52274 52271 52282 52284
refl 52260
law 52286
subst 52272 52260 52271 52285 52287
= 11221 208
refl 52258
law 52290
subst 52289 208 246 16760 52291
subst 52259 52271 52260 52288 52292
subst 52259 52260 52023 52270 52293
* 52258 52187
refl 52295
law 52296
subst 52257 52258 52023 52294 52297
subst 51558 52188 52025 52255 52298
subst 51558 52025 51566 52185 52299
subst 51558 51566 51569 52022 52300
subst 51554 208 5 37635 52301
mp 51547 51548 52302
intro 52303
mp 51544 6746 52304
intro 52305
gen 52306
mp 211 37628 52307
intro 52308
dne 52309
intro 52310
gen 52311
mp 993 51538 52312
intro 52313
mp 207 38274 37462
intro 52315
gen 52316
mp 984 52314 52317
intro 52318
imp 971 89
all 52320
= 47274 17
imp 52322 89
all 52323
imp 52324 89
imp 52325 89
imp 1241 52326
imp 52327 89
imp 52328 89
all 52329
imp 52330 89
* 208 5
spec 961 52332 6746
spec 52331 17 52333
imp 1249 89
all 52335
imp 52336 89
spec 52335 1 6746
imp 47281 1249
* 1026 1
+ 52340 5
= 52341 291
imp 52342 89
all 52343
imp 52344 89
imp 52345 89
imp 27274 52346
imp 52347 89
imp 52348 27283
all 52349
= 964 539
imp 52351 89
all 52352
imp 52353 89
imp 52354 89
imp 330 52355
imp 52356 89
imp 52357 27293
all 52358
all 52359
spec 975 127 6746
spec 52360 17 52361
spec 52350 5 52362
spec 52339 1 52363
mp 971 52364 6746
mp 339 52338 52365
intro 52366
mp 52337 6746 52367
intro 52368
gen 52369
mp 52321 52334 52370
intro 52371
dne 52372
gen 52373
gen 52374
gen 52375
mp 982 52319 52376
intro 52377
mp 970 6746 47404
intro 52379
dne 52380
mp 330 6746 52381
mp 968 6746 6746
intro 52383
intro 52384
mp 970 6746 52385
intro 52386
dne 52387
spec 282 1 6746
= 1 47417
subst 52390 964 142 6746 47425
subst 15846 964 332 47426 52391
mp 333 52389 52392
intro 52393
mp 284 6746 52394
intro 52395
gen 52396
mp 967 52388 52397
intro 52398
dne 52399
mp 336 52382 52400
intro 52401
intro 52402
gen 52403
gen 52404
gen 52405
gen 52406
mp 976 52378 52407
intro 52408
= 950 183
imp 52410 89
all 52411
imp 52412 89
imp 52413 89
imp 948 52414
imp 52415 89
imp 52416 89
all 52417
imp 52418 89
imp 960 52419
all 52420
= 37636 0
imp 52422 89
all 52423
imp 52424 89
imp 52425 89
imp 5967 52426
imp 52427 89
imp 52428 89
all 52429
imp 52430 89
ind 960
+ 58 0
= 52433 0
imp 52434 89
all 52435
imp 52436 89
imp 52437 89
imp 250 52438
imp 52439 89
spec 52429 0 6746
mp 250 6746 50806
* 208 0
+ 52443 0
= 52444 0
spec 52435 0 6746
* 6 0
+ 52447 0
= 52448 1
mul0 208
law 52450
add0 52443
law 52452
subst 52449 52443 0 52451 52453
mp 52445 52446 52454
intro 52455
mp 52437 52442 52456
intro 52457
mp 52440 52441 52458
intro 52459
mp 52431 52432 52460
+ 1196 5
= 52462 271
imp 52463 89
all 52464
imp 52465 89
imp 52466 89
imp 20336 52467
imp 52468 89
imp 52469 89
all 52470
imp 52471 89
mp 954 6746 6746
intro 52473
intro 52474
mp 956 6746 52475
intro 52476
dne 52477
+ 12146 5
= 52479 402
imp 52480 89
all 52481
imp 52482 89
imp 52483 89
imp 3681 52484
imp 52485 89
imp 52486 89
all 52487
imp 52488 89
= 6 271
imp 52490 89
= 38827 402
imp 52492 89
all 52493
imp 52494 89
+ 1196 183
= 52496 271
imp 52497 89
all 52498
imp 52499 89
imp 52500 89
imp 52495 52501
imp 52502 89
spec 52487 6 6746
imp 18777 89
imp 52505 38877
imp 15784 52506
spec 225 6 6746
spec 52507 271 52508
mp 46752 52509 6746
mp 52491 52510 6746
mp 52495 6746 52511
+ 949 6
= 52513 183
spec 52498 1 6746
+ 1193 183
= 52516 1
s 950
s 47447
= 52519 208
refl 52518
law 52521
subst 52520 950 17 6746 52522
addS 949 5
law 52524
subst 52517 52518 183 52523 52525
mp 52514 52515 52526
intro 52527
mp 52500 52512 52528
intro 52529
mp 52503 52504 52530
intro 52531
mp 52489 6746 52532
intro 52533
+ 1196 0
= 52535 271
imp 52536 89
all 52537
imp 52538 89
imp 52539 89
imp 12409 52540
imp 52541 89
spec 52487 0 6746
mp 12409 6746 12555
* 271 208
+ 52545 0
= 52546 183
spec 52537 208 6746
+ 47836 0
= 52549 1
+ 949 271
= 47681 1
+ 64 1
+ 64 183
= 52553 52554
= 1 402
= 1 183
refl 6
law 52558
subst 52557 6 271 6746 52559
refl 271
law 52561
subst 52556 271 6 52560 52562
+ 58 6
refl 52564
law 52565
subst 52555 6 271 52563 52566
subst 52552 52513 183 52526 52567
mulS 271 1
law 52569
add0 52545
law 52571
subst 52550 52545 52551 52570 52572
subst 52550 52551 183 52568 52573
mp 52547 52548 52574
intro 52575
mp 52539 52544 52576
intro 52577
mp 52542 52543 52578
intro 52579
mp 52489 6746 52580
intro 52581
mp 52491 52534 52582
intro 52583
dne 52584
mp 52489 6746 52585
intro 52586
gen 52587
mp 953 52478 52588
intro 52589
dne 52590
intro 52591
mp 956 6746 47573
intro 52593
dne 52594
mp 948 52592 52595
mp 52472 6746 52596
intro 52597
gen 52598
mp 959 6746 52599
intro 52600
dne 52601
intro 52602
gen 52603
mp 52421 52461 52604
gen 52605
mp 962 52409 52606
intro 52607
imp 38882 930
imp 891 52609
all 52610
imp 52611 934
imp 52612 89
imp 52613 89
imp 891 52614
imp 52615 89
imp 52616 89
all 52617
imp 52618 89
imp 942 52619
all 52620
imp 4436 930
imp 891 52622
all 52623
imp 52624 215
imp 52625 89
imp 52626 89
imp 891 52627
imp 52628 89
imp 52629 89
all 52630
imp 52631 89
ind 942
imp 4436 5956
imp 891 52634
all 52635
imp 117 89
imp 52636 52637
imp 52638 89
imp 52639 89
imp 250 52640
imp 52641 89
spec 52630 208 6746
= 246 0
imp 52644 89
all 52645
imp 52646 89
spec 196 0 6746
spec 18040 1 18041
spec 18039 0 52649
mp 891 52650 6746
mp 4436 52651 6746
mp 52647 52648 52652
intro 52653
dne 52654
intro 52655
intro 52656
gen 52657
mp 52636 6746 52658
mp 117 52659 47256
intro 52660
mp 52639 52442 52661
intro 52662
mp 52642 52643 52663
intro 52664
mp 52632 52633 52665
= 8 402
imp 52667 89
all 52668
imp 52669 89
imp 52670 930
imp 891 52671
all 52672
imp 1260 89
imp 52673 52674
imp 52675 89
imp 52676 89
imp 891 52677
imp 52678 89
imp 52679 89
all 52680
imp 52681 89
* 5 183
= 246 52683
imp 52684 89
all 52685
imp 52686 89
* 17 271
= 59 52688
imp 52689 89
all 52690
imp 52691 89
imp 38882 52692
imp 891 52693
all 52694
= 128 52683
imp 52696 89
all 52697
imp 52698 89
imp 52699 89
imp 52695 52700
imp 52701 89
imp 52702 89
imp 52687 52703
imp 52704 89
spec 52680 52000 6746
spec 898 1 6746
spec 897 6 52707
mp 891 52708 6746
spec 250 5 6746
mp 37482 52709 52710
mp 52687 6746 52711
imp 52557 89
spec 19414 183 19416
imp 1009 1061
imp 891 52715
spec 52716 1 6746
mp 891 52717 6746
spec 913 17 20337
spec 224 183 31404
mp 38882 52720 6746
mp 52713 52721 6746
mp 948 52719 52722
mp 926 52718 52723
mp 930 52714 52724
mp 52692 6746 52725
intro 52726
= 64 52683
spec 52690 5 6746
= 17601 52688
subst 5555 1 183 6746 11420
* 1 271
= 949 52732
spec 66 183 6746
spec 52733 5 52734
subst 52730 183 1 52731 52735
mp 52728 52729 52736
intro 52737
mp 52692 6746 52738
intro 52739
mp 52713 52727 52740
intro 52741
dne 52742
intro 52743
intro 52744
gen 52745
mp 52695 6746 52746
= 8 52683
imp 52748 89
all 52749
imp 52750 89
spec 27081 1 27082
spec 16859 52000 52752
mp 136 52753 6746
spec 921 1 6746
spec 920 6 52755
mp 37482 52756 52710
mp 52751 52754 52757
mp 52699 52747 52758
intro 52759
mp 52702 52712 52760
intro 52761
mp 52705 52706 52762
intro 52763
intro 52764
mp 136 6746 6746
intro 52766
intro 52767
mp 935 6746 52768
intro 52769
dne 52770
mp 136 52765 52771
intro 52772
mp 933 6746 6746
intro 52774
intro 52775
mp 935 6746 52776
intro 52777
dne 52778
mp 933 52773 52779
intro 52780
mp 936 6746 6746
intro 52782
intro 52783
mp 938 6746 52784
intro 52785
dne 52786
mp 936 52781 52787
intro 52788
mp 938 6746 46718
intro 52790
dne 52791
mp 891 52789 52792
intro 52793
mp 939 52794 6746
mp 52682 6746 52795
intro 52796
gen 52797
mp 941 6746 52798
intro 52799
dne 52800
intro 52801
gen 52802
mp 52621 52666 52803
gen 52804
mp 944 52608 52805
intro 52806
+ 19534 1
= 52808 69
imp 52809 89
all 52810
imp 52811 89
= 25 19534
imp 52813 89
all 52814
imp 52815 89
= 128 49237
imp 52817 89
all 52818
imp 52819 89
+ 49237 1
= 52821 5
imp 52822 89
all 52823
imp 52824 89
imp 52825 136
imp 52820 52826
spec 16860 18955 16861
spec 52827 59 52828
= 5 18955
spec 47921 18955 47922
= 1 19534
refl 18955
law 52833
subst 52832 18955 5 48530 52834
mp 52830 52831 52835
mp 52816 52829 52836
= 52821 163
imp 52838 89
all 52839
imp 52840 89
imp 891 52841
imp 20230 52842
= 162 2520
imp 52844 89
all 52845
imp 52846 89
imp 123 52847
imp 26173 52848
all 52849
= 26879 163
imp 52851 89
all 52852
imp 52853 89
imp 123 52854
imp 16934 52855
all 52856
all 52857
spec 172 5 6746
spec 52858 5 52859
spec 52850 51 52860
spec 52843 1 52861
mp 4137 52862 16874
mp 891 52863 6746
mp 52812 52837 52864
intro 52865
gen 52866
gen 52867
mp 922 52807 52868
intro 52869
+ 18781 1
= 52871 16741
imp 52872 89
all 52873
imp 52874 89
= 18914 18
imp 52876 89
all 52877
imp 52878 89
imp 52879 5676
all 52880
spec 181 5 6746
spec 52881 1 52882
spec 179 51 52883
= 184 16741
imp 52885 89
all 52886
imp 52887 89
= 52871 183
imp 52889 89
all 52890
imp 52891 89
+ 18708 1
= 52893 271
imp 52894 89
all 52895
imp 52896 89
= 52893 5
imp 52898 89
all 52899
imp 52900 89
imp 15784 52901
imp 52897 52902
+ 18710 1
= 52904 17
imp 52905 89
all 52906
imp 52907 89
= 52904 5
imp 52909 89
all 52910
imp 52911 89
imp 123 52912
imp 52908 52913
all 52914
spec 140 16741 6746
spec 52915 6 52916
spec 52903 16738 52917
= 16741 6
imp 18783 52901
spec 125 16741 6746
spec 52920 6 52921
subst 52557 6 9943 18797 52559
subst 18783 9943 6 52923 18780
mp 52919 52922 52924
mp 52892 52918 52925
= 7 16741
imp 52927 89
all 52928
imp 52929 89
imp 201 15784
imp 37208 52931
spec 26002 208 26003
spec 52932 16738 52933
mp 188 52934 6746
= 208 16738
spec 16735 16738 16736
subst 16742 16738 246 16740 16758
subst 16734 246 16738 52938 16760
mp 52936 52937 52939
mp 52930 52935 52940
mp 52888 52926 52941
mp 52875 52884 52942
intro 52943
gen 52944
gen 52945
mp 915 52870 52946
intro 52947
= 2522 994
imp 52949 89
all 52950
imp 52951 89
* 127 64
= 52953 69
spec 52950 64 6746
* 142 17610
= 52956 1
subst 17602 900 17 6746 17605
spec 20113 5 20114
subst 17577 17572 52953 52959 17605
subst 52957 17572 69 52958 52960
mp 52954 52955 52961
intro 52962
mp 52952 6746 52963
intro 52964
gen 52965
mp 903 6746 52966
intro 52967
dne 52968
intro 52969
gen 52970
gen 52971
gen 52972
mp 912 52948 52973
intro 52974
+ 21760 1
= 52976 69
imp 52977 89
all 52978
imp 52979 89
= 246 21760
imp 52981 89
all 52982
imp 52983 89
= 52976 5
imp 52985 89
all 52986
imp 52987 89
imp 52988 891
imp 52984 52989
spec 18040 21760 18041
spec 52990 59 52991
= 51 21760
imp 19429 891
spec 125 51 6746
spec 52994 21760 52995
= 1 21760
refl 21760
law 52998
subst 52997 21760 51 21761 52999
mp 52993 52996 53000
mp 52984 52992 53001
= 52976 163
imp 53003 89
all 53004
imp 53005 89
imp 891 53006
imp 1123 53007
= 48099 2520
imp 53009 89
all 53010
imp 53011 89
imp 123 53012
imp 1005 53013
all 53014
spec 48114 5 48115
spec 53015 51 53016
spec 53008 1 53017
mp 887 53018 6746
mp 891 53019 6746
mp 52980 53002 53020
intro 53021
intro 53022
gen 53023
gen 53024
mp 899 52975 53025
intro 53026
= 51 312
imp 53028 89
all 53029
imp 53030 89
imp 53031 89
imp 311 53032
imp 53033 89
= 51 332
imp 53035 89
all 53036
imp 53037 89
imp 53038 89
imp 330 53039
imp 53040 89
= 51 351
imp 53042 89
all 53043
imp 53044 89
imp 53045 89
imp 349 53046
imp 53047 89
imp 53041 53048
imp 868 53049
all 53050
all 53051
imp 53034 89
imp 53052 53053
imp 53054 89
imp 53055 89
imp 53034 53056
imp 53057 89
imp 53058 89
all 53059
imp 53060 89
spec 881 51 6746
* 183 51
s 53063
= 7 53064
imp 53065 89
all 53066
imp 53067 89
* 1 53064
+ 53069 5
= 51 53070
imp 53071 89
all 53072
imp 53073 89
imp 53074 89
imp 53068 53075
imp 53076 89
* 343 51
s 53078
= 342 53079
imp 53080 89
all 53081
imp 53082 89
* 1 53079
+ 53084 340
= 51 53085
imp 53086 89
all 53087
imp 53088 89
imp 53089 89
imp 53083 53090
imp 53091 89
imp 53077 53092
imp 868 53093
all 53094
all 53095
imp 37812 89
imp 53096 53097
imp 53098 89
imp 53099 89
imp 37812 53100
imp 53101 89
spec 53059 51 6746
mp 53096 6746 46794
mp 37812 53104 38055
intro 53105
mp 53099 38056 53106
intro 53107
mp 53102 53103 53108
intro 53109
mp 53061 53062 53110
intro 53111
mp 883 53027 53112
intro 53113
mp 759 6746 21420
spec 26002 1 26003
spec 15786 5 53116
mp 201 53117 6746
mp 219 53118 6746
mp 4132 26074 53119
intro 53120
dne 53121
intro 53122
mp 858 53115 53123
intro 53124
intro 53125
gen 53126
gen 53127
mp 864 53114 53128
intro 53129
imp 31939 697
imp 53131 89
imp 53132 89
imp 31913 53133
imp 53134 89
imp 53135 89
all 53136
imp 53137 89
imp 53138 89
all 53139
imp 53140 89
imp 53141 89
all 53142
imp 53143 89
imp 53144 31961
imp 53145 89
imp 53146 89
imp 31882 53147
imp 53148 89
imp 53149 89
all 53150
imp 53151 89
imp 53152 89
all 53153
imp 53154 89
imp 270 53155
all 53156
imp 53157 89
imp 31875 53158
imp 53159 89
imp 53160 89
imp 31875 53161
imp 53162 89
imp 53163 89
all 53164
imp 53165 89
spec 753 0 6746
imp 3293 32029
imp 53168 89
imp 53169 89
imp 32013 53170
imp 53171 89
imp 53172 89
all 53173
imp 53174 89
imp 53175 89
all 53176
imp 53177 89
imp 270 53178
all 53179
imp 53180 89
imp 31998 53181
imp 53182 89
imp 53183 89
imp 31998 53184
imp 53185 89
spec 53164 0 6746
mp 53180 32080 32092
intro 53188
mp 53183 32080 53189
intro 53190
mp 53186 53187 53191
intro 53192
mp 53166 53167 53193
intro 53194
gen 53195
gen 53196
mp 757 53130 53197
intro 53198
gen 37488
mp 251 53199 53200
intro 53201
imp 132 89
= 236 235
= 235 19970
imp 53205 20389
imp 2127 53206
= 19970 236
imp 53208 2595
imp 5676 53209
all 53210
spec 241 5 6746
spec 53211 17 53212
spec 53207 1 53213
imp 52674 1009
spec 221 17 6746
spec 53215 5 53216
mp 53203 53217 6746
mp 1020 53214 53218
* 127 6
= 1 53220
refl 235
law 53222
subst 53221 235 236 6746 53223
mp 53204 53219 53224
subst 2501 5 17 53225 18806
mp 37 6746 53226
intro 53227
= 19970 235
imp 53229 22276
imp 147 53230
* 142 208
= 53232 236
imp 53233 14280
imp 5670 53234
all 53235
spec 241 17 6746
spec 53236 5 53237
spec 53231 1 53238
mp 132 53239 6746
mp 237 53240 6746
mp 37 6746 53241
intro 53242
mp 53203 53228 53243
intro 53244
dne 53245
intro 53246
gen 53247
gen 53248
gen 53249
mp 245 53202 53250
intro 53251
= 52000 0
= 142 143
= 1 26408
refl 26281
law 53256
subst 53255 26281 127 36744 53257
subst 53254 0 1 19499 53258
subst 13357 128 17 6746 53259
intro 53260
= 52553 0
= 42950 0
imp 53263 206
spec 233 64 6746
spec 53264 1 53265
+ 17610 5
= 53267 1
= 1 52683
mulS 1 5
law 53270
refl 52000
law 53272
subst 53269 52000 52553 53271 53273
subst 53268 52000 0 6746 53274
mp 53262 53266 53275
mp 206 53261 53276
intro 53277
+ 53220 52000
+ 53220 0
= 53279 53280
+ 1 52683
= 53282 16744
= 52683 0
imp 53283 53284
+ 1 52688
= 53286 13
= 52688 5
imp 53287 53288
all 53289
spec 46 52000 6746
spec 53290 0 53291
spec 53285 53220 53292
* 142 183
+ 53294 52683
= 53295 1
* 128 6
* 16803 183
= 53298 1
* 17 6
* 127 183
= 53301 1
+ 53294 0
= 1 53303
add0 53220
law 53305
refl 53280
law 53307
subst 53304 53280 53220 53306 53308
= 1 53294
refl 53220
law 53311
subst 53310 53220 53300 6746 53312
subst 53302 53220 53280 53309 53313
* 1 183
= 53298 53315
refl 53297
law 53317
subst 53316 128 17 6746 53318
subst 53299 53300 53280 53314 53319
+ 17575 127
+ 64 53321
+ 1 53322
= 1 53298
* 22167 9943
* 25967 10394
= 53326 1
+ 1 64
+ 53328 53321
+ 51047 1
+ 5 42950
= 53330 53331
spec 22 64 48461
spec 53332 53321 53333
* 1 9943
* 127 9943
+ 53335 53336
* 5 10394
* 142 10394
+ 53338 53339
= 53340 1
+ 53328 53336
+ 51047 53339
= 53343 53330
= 53339 1
+ 127 17575
spec 18714 17575 18715
+ 49237 163
+ 19566 161
= 53349 1
+ 127 163
+ 142 161
= 53352 143
refl 53351
law 53354
subst 53353 163 17575 17590 53355
= 53349 51347
spec 53 127 6746
refl 53348
law 53359
subst 53357 49237 127 53358 53360
subst 53350 53351 53346 53356 53361
* 142 246
+ 19566 2522
= 53363 53364
spec 51117 51 51118
spec 53365 5 53366
subst 53345 53348 53346 53362 53367
subst 53345 53346 53321 53347 53368
refl 53342
law 53370
subst 53344 53336 53321 53369 53371
+ 1 53339
= 53340 53373
= 53338 1
+ 52 64
+ 18955 17610
+ 1 17610
= 53377 53378
refl 53376
law 53380
subst 53379 52 1 18973 53381
spec 18980 5 18981
subst 53375 53376 53328 53382 53383
refl 53337
law 53385
subst 53374 53335 53328 53384 53386
subst 53341 53342 53329 53372 53387
* 25967 1
+ 59 2522
= 53389 53390
spec 79 127 48578
spec 53391 9943 53392
subst 53327 53337 53329 53388 53393
subst 53327 53329 53323 53334 53394
* 22167 6
* 25967 183
= 53397 53389
refl 53396
law 53399
subst 53398 6 9943 18797 53400
spec 18714 1 18715
subst 53316 128 22167 53402 53318
subst 53299 53396 53325 53401 53403
subst 53299 53325 53323 53395 53404
subst 53324 53297 53323 53405 53318
+ 53321 53328
+ 5478 142
+ 53408 51047
= 53409 1
+ 64 127
+ 1 53411
+ 17575 53412
+ 17610 142
+ 5 53414
+ 5478 53415
= 53416 1
+ 17575 53411
+ 1 53418
+ 5478 53414
+ 5 53420
= 53421 8
+ 5478 42950
+ 17610 50293
= 53423 53424
spec 51239 64 51240
spec 53425 127 53426
refl 53419
law 53428
subst 53422 53418 53322 53427 53429
spec 51239 1 51240
spec 50295 53411 53431
subst 53417 53419 53323 53430 53432
+ 127 53328
+ 17575 53434
+ 142 51047
+ 5478 53436
= 53437 50293
= 53436 1
+ 127 64
+ 1 53440
+ 142 17610
+ 5 53442
= 53443 8
spec 18714 64 18715
refl 53441
law 53446
subst 53444 53440 53411 53445 53447
spec 18896 64 48878
subst 53439 53441 53412 53448 53449
refl 53435
law 53451
subst 53438 53434 53412 53450 53452
+ 53408 1
+ 5478 143
= 53454 53455
+ 19684 5
+ 53457 1
= 53458 51235
all 53459
spec 23 17575 6746
spec 53460 127 53461
spec 53456 53328 53462
subst 53410 53435 53413 53453 53463
subst 53410 53413 53323 53433 53464
+ 53321 52000
+ 53408 52683
= 53467 53454
= 52683 1
= 52683 59
subst 53470 6 9943 18797 53273
subst 53469 53335 53328 53384 53471
refl 53466
law 53473
subst 53468 52000 53328 53472 53474
= 53295 53282
= 53294 1
= 53294 2522
subst 53478 6 9943 18797 53312
subst 53477 53336 53321 53369 53479
refl 53279
law 53481
subst 53476 53220 53321 53480 53482
subst 53296 53466 53407 53475 53483
subst 53296 53407 53323 53465 53484
subst 53296 53323 53297 53406 53485
subst 53296 53297 53280 53320 53486
mp 53281 53293 53487
mp 53253 53278 53488
mp 22276 6746 53489
intro 53490
gen 53491
mp 131 6746 53492
intro 53493
dne 53494
intro 53495
intro 53496
gen 53497
gen 53498
gen 53499
mp 242 53252 53500
intro 53501
+ 5 208
= 53503 0
= 208 0
imp 53504 53505
imp 232 53506
all 53507
= 16744 0
imp 53509 758
ind 232
mp 53510 53511 21420
= 9 0
nz 8
law 53514
= 712 1
+ 17 6
= 1 53517
addS 5 1
law 53519
refl 53503
law 53521
subst 53518 53503 9 53520 53522
subst 53516 53503 0 6746 53523
mp 53513 53515 53524
intro 53525
dne 53526
intro 53527
intro 53528
gen 53529
mp 53508 53512 53530
gen 53531
mp 234 53502 53532
intro 53533
spec 45820 1 45821
mp 123 53535 6746
mp 202 53536 6746
mp 201 53117 53537
mp 219 53538 6746
mp 4132 26074 53539
intro 53540
dne 53541
intro 53542
intro 53543
gen 53544
gen 53545
mp 230 53534 53546
intro 53547
spec 2120 1 6746
= 39013 1
= 1 148
refl 150
law 53552
subst 53551 150 17 6746 53553
subst 2482 17 150 53554 11046
= 39013 143
+ 51 22167
+ 127 208
+ 142 6
= 1 53559
= 53559 1
+ 142 9943
= 53562 1
+ 51 16803
= 53564 246
refl 18892
law 53566
subst 53565 128 22167 53402 53567
spec 18767 1 18773
subst 53563 18892 53557 53568 53569
= 53559 143
refl 53558
law 53572
subst 53571 208 246 16760 53573
subst 53561 18891 53557 53570 53574
subst 53560 53558 53557 53575 53573
+ 6751 5
= 53577 1
+ 6751 1
= 53579 18766
spec 41405 127 41406
spec 53580 1 53581
subst 53578 18892 53557 53568 53582
= 39013 13
refl 440
law 53585
subst 53584 271 10345 49383 53586
subst 53550 16782 53557 53583 53587
subst 53550 53557 53558 53576 53588
subst 53556 208 5 37635 53589
subst 53550 150 17 53555 53590
mp 2085 53549 53591
intro 53592
mp 2122 6746 53593
intro 53594
gen 53595
mp 211 38275 53596
intro 53597
dne 53598
mp 2088 6746 53599
intro 53600
= 127 128
subst 53602 0 1 19499 26289
subst 13196 25 5 6746 53603
mp 37 6746 53604
intro 53605
dne 53606
mp 2088 6746 53607
intro 53608
mp 207 53601 53609
intro 53610
dne 53611
mp 2088 6746 53612
intro 53613
gen 53614
mp 122 6746 53615
intro 53616
dne 53617
intro 53618
intro 53619
gen 53620
gen 53621
mp 226 53548 53622
intro 53623
imp 1676 38836
all 53625
imp 221 53626
all 53627
imp 112 89
imp 53629 4436
all 53630
ind 221
mp 112 6746 27054
intro 53633
dne 53634
intro 53635
gen 53636
mp 53631 53632 53637
spec 190 1 6746
spec 189 17 53639
spec 53215 1 6746
imp 1260 37184
spec 190 17 6746
spec 53642 1 53643
mp 136 53644 6746
subst 25999 208 5 37635 53645
mp 2088 6746 53646
intro 53647
mp 934 53641 53648
mp 926 53640 53649
subst 52670 208 5 37635 53650
mp 20256 6746 53651
intro 53652
gen 53653
mp 211 38275 53654
intro 53655
dne 53656
mp 38836 6746 53657
intro 53658
spec 112 6 6746
subst 38882 0 1 19499 53660
mp 38836 6746 53661
intro 53662
mp 207 53659 53663
intro 53664
dne 53665
intro 53666
gen 53667
intro 53668
gen 53669
mp 53628 53638 53670
mp 222 53624 53671
intro 53672
imp 53505 89
= 6 208
imp 53675 89
all 53676
imp 53677 89
imp 53674 53678
imp 213 53679
all 53680
imp 758 89
= 0 208
imp 53683 89
all 53684
imp 53685 89
imp 53682 53686
ind 213
mp 758 6746 16830
intro 53689
dne 53690
intro 53691
mp 53687 53688 53692
= 208 208
spec 53676 1 6746
refl 208
law 53696
mp 53694 53695 53697
intro 53698
intro 53699
intro 53700
gen 53701
mp 53681 53693 53702
mp 214 53673 53703
intro 53704
spec 125 1 6746
spec 124 5 53706
subst 2501 5 1 6746 18806
mp 5555 53707 53708
mp 219 53118 53709
mp 4132 26074 53710
intro 53711
intro 53712
gen 53713
gen 53714
mp 205 53705 53715
intro 53716
nz 1
law 53718
= 53503 16746
+ 1 6
= 53721 16744
= 6 0
imp 53722 53723
+ 1 183
= 53725 13
= 183 5
imp 53726 53727
all 53728
spec 46 208 6746
spec 53729 0 53730
spec 53724 5 53731
= 53517 1
subst 50817 5 16746 26381 6746
+ 17 9943
= 53735 1
spec 18700 1 18706
subst 53736 41403 50814 50824 53737
= 53517 25
subst 53739 208 246 16760 53522
subst 53733 49817 50814 53738 53740
subst 53733 50814 7 50834 53741
subst 53733 7 16746 53734 53742
mp 53720 53732 53743
mp 53505 53719 53744
mp 89 6746 53745
intro 53746
gen 53747
mp 194 6746 53748
intro 53749
dne 53750
intro 53751
gen 53752
mp 197 53717 53753
intro 53754
spec 37206 1 6746
+ 271 5
= 53757 208
subst 2501 5 25 26263 18806
= 53757 1
+ 51 42
s 25
= 1 18688
= 18688 1
+ 42 51
= 18694 1
+ 1 10394
spec 49818 17 49820
+ 1 18781
= 18709 8
refl 53769
law 53771
subst 53770 18781 10394 51182 53772
= 26075 18702
spec 22 17 48461
spec 53774 51 53775
subst 53766 53769 53767 53773 53776
subst 53766 53767 53761 53768 53777
s 42
= 1 18694
+ 42 0
s 53781
= 18733 208
add0 42
law 53784
refl 53782
law 53786
subst 53783 53781 42 53785 53787
addS 42 0
law 53789
subst 53766 53782 53779 53788 53790
refl 53765
law 53792
subst 53780 53765 53779 53791 53793
= 18688 208
refl 53762
law 53796
subst 53795 25 42 26010 53797
subst 53764 53779 53765 53794 53798
subst 53764 53765 53761 53778 53799
subst 53763 53762 53761 53800 53797
+ 10345 5
= 53802 1
= 18759 246
refl 18699
law 53805
subst 53804 25 42 26010 53806
= 16782 18892
spec 41405 17 41406
spec 53808 1 53809
subst 53803 18699 53761 53807 53810
= 53757 13
refl 184
law 53813
subst 53812 183 10394 51195 53814
subst 53760 16724 53761 53811 53815
subst 53760 53761 53762 53801 53816
subst 53758 25 5 53759 53817
mp 185 53756 53818
intro 53819
mp 37208 6746 53820
intro 53821
gen 53822
mp 122 6746 53823
intro 53824
dne 53825
intro 53826
gen 53827
gen 53828
mp 191 53755 53829
intro 53830
spec 145 1 6746
+ 128 5
= 53833 18
= 18914 128
imp 53835 16958
= 26184 8
imp 53837 17027
all 53838
spec 40 128 6746
spec 53839 17 53840
spec 53836 5 53841
+ 16803 17
= 53843 1
+ 1 4519
+ 148 5
= 1 53846
= 53846 1
+ 4468 5
= 53849 1
+ 5 22167
spec 32 127 48742
+ 17 16803
= 53853 25
refl 18702
law 53855
subst 53854 128 22167 53402 53856
spec 18722 1 18726
subst 53850 18702 53851 53857 53858
subst 53850 53851 53845 53852 53859
= 53846 13
refl 174
law 53862
subst 53861 150 4519 18749 53863
subst 53848 26075 53845 53860 53864
subst 53847 174 53845 53865 53863
+ 22167 5
+ 25967 17
= 53868 1
+ 1 150
+ 5 148
= 53871 8
refl 53870
law 53873
subst 53872 150 4519 18749 53874
+ 25967 1
= 53876 18895
spec 22 127 48461
spec 53877 5 53878
subst 53869 53870 53845 53875 53879
= 53843 42
refl 53833
law 53882
subst 53881 128 22167 53402 53883
subst 53844 53867 53845 53880 53884
subst 53844 53845 174 53866 53885
subst 53844 174 18 6746 53886
mp 53834 53842 53887
mp 129 53832 53888
intro 53889
mp 147 6746 53890
intro 53891
gen 53892
mp 177 6746 53893
intro 53894
dne 53895
intro 53896
gen 53897
gen 53898
gen 53899
mp 182 53831 53900
intro 53901
+ 19974 1
= 53903 161
imp 53904 89
all 53905
imp 53906 89
+ 36347 1
= 53908 19974
imp 53909 89
all 53910
imp 53911 89
+ 17575 2522
+ 19974 53913
= 53914 161
spec 53910 53913 6746
+ 5478 64
+ 36347 53917
= 53918 17579
= 1 17090
refl 1105
law 53921
subst 53920 1105 142 6746 53922
subst 5659 142 1105 53923 12746
* 17090 5
+ 5478 53925
+ 36347 53926
* 17090 1
= 53927 53928
= 1 16803
refl 128
law 53931
subst 53930 128 17 6746 53932
subst 2482 17 128 53933 11046
= 53927 1
+ 17575 19684
+ 18838 53936
+ 64 53937
* 1105 128
* 17090 16803
= 1 53940
= 53940 1
* 25974 22167
+ 17 291
* 53944 25967
= 53945 1
+ 64 17575
+ 18838 19684
+ 53947 53948
+ 17610 5478
+ 21194 19694
+ 53950 53951
= 53952 1
+ 17575 53948
+ 64 53954
+ 5478 53951
+ 17610 53956
= 53957 42950
+ 5478 22106
+ 21194 50293
= 53959 53960
spec 51239 18838 51240
spec 53961 19684 53962
refl 53955
law 53964
subst 53958 53954 53937 53963 53965
+ 53950 1
= 53967 53424
spec 43832 17575 43833
spec 53968 53948 53969
subst 53953 53955 53938 53966 53970
* 5 22167
* 278 22167
+ 53972 53973
* 17 25967
* 291 25967
+ 53975 53976
= 53977 1
+ 53947 53973
+ 53950 53976
= 53980 53967
= 53976 1
+ 4098 19974
+ 4946 36347
= 53984 1
+ 18838 19974
+ 21194 36347
= 53987 22106
refl 53986
law 53989
subst 53988 19974 19684 42712 53990
+ 1 36347
= 53984 53992
refl 53983
law 53994
subst 53993 4098 18838 22132 53995
subst 53985 53986 53948 53991 53996
* 291 8
+ 4946 4948
= 53998 53999
spec 27004 1 27005
spec 54000 127 54001
subst 53982 53983 53948 53997 54002
refl 53979
law 54004
subst 53981 53973 53948 54003 54005
+ 1 53976
= 53977 54007
= 53975 1
+ 59 17575
+ 69 5478
= 54011 51069
refl 54010
law 54013
subst 54012 59 64 17619 54014
spec 72 127 43361
subst 54009 54010 53947 54015 54016
refl 53974
law 54018
subst 54008 53972 53947 54017 54019
subst 53978 53979 53949 54006 54020
* 53944 1
+ 70 4948
= 54022 54023
spec 42992 278 42993
spec 54024 22167 54025
subst 53946 53974 53949 54021 54026
subst 53946 53949 53938 53971 54027
* 25974 128
* 53944 16803
= 54030 54022
refl 54029
law 54032
subst 54031 128 22167 53402 54033
* 1 16803
= 53940 54035
spec 29316 5 29317
refl 53939
law 54038
subst 54036 1105 25974 54037 54039
subst 53942 54029 53943 54034 54040
subst 53942 53943 53938 54028 54041
subst 53941 53939 53938 54042 54039
+ 18838 17575
+ 64 54044
+ 19684 54045
+ 21194 5478
+ 17610 54047
+ 19694 54048
= 54049 1
+ 19684 54044
+ 64 54051
+ 19694 54047
+ 17610 54053
= 54054 42950
= 54053 1
+ 19684 17575
+ 18838 54057
+ 19694 5478
+ 21194 54059
= 54060 22106
+ 19694 1
+ 1 19694
= 54062 54063
spec 15 19684 6746
spec 54064 17575 54065
refl 54058
law 54067
subst 54061 54057 53936 54066 54068
+ 19694 22106
+ 21194 54062
= 54070 54071
+ 19790 8
+ 19790 1
+ 5 54074
= 54073 54075
all 54076
spec 34 19684 6746
spec 54077 18838 54078
spec 54072 17575 54079
subst 54056 54058 53937 54069 54080
refl 54052
law 54082
subst 54055 54051 53937 54081 54083
+ 19694 42950
+ 17610 54062
= 54085 54086
spec 54077 64 54078
spec 54087 54044 54088
subst 54050 54052 53938 54084 54089
* 1105 1
+ 17575 54091
+ 19684 54092
+ 19694 53926
= 54094 54062
= 53926 1
+ 64 18838
+ 17575 54097
+ 17610 21194
+ 5478 54099
= 54100 1
+ 17575 18838
+ 64 54102
+ 5478 21194
+ 17610 54104
= 54105 42950
spec 51070 18838 51071
refl 54103
law 54108
subst 54106 54102 54044 54107 54109
spec 53425 18838 53426
subst 54101 54103 54045 54110 54111
= 53926 50293
= 53925 1
* 25974 1
* 53944 5
= 54116 1
+ 59 4098
+ 69 4946
= 54119 1
+ 64 4098
+ 17610 4946
= 54122 42950
refl 54121
law 54124
subst 54123 4098 18838 22132 54125
= 54119 22136
refl 54118
law 54128
subst 54127 59 64 17619 54129
subst 54120 54121 54097 54126 54130
spec 54024 1 54025
subst 54117 54118 54097 54131 54132
= 53925 64
refl 54091
law 54135
subst 54134 1105 25974 54037 54136
subst 54114 54115 54097 54133 54137
refl 54092
law 54139
subst 54113 54091 54097 54138 54140
subst 54096 54098 54045 54112 54141
refl 54093
law 54143
subst 54095 54092 54045 54142 54144
+ 1 53926
= 53927 54146
+ 19974 54092
refl 54148
law 54149
subst 54147 19974 19684 42712 54150
subst 53935 54093 54046 54145 54151
subst 53935 54046 53938 54090 54152
subst 53935 53938 53939 54043 54153
subst 53929 128 17 53934 54154
subst 53919 1105 142 53924 54155
mp 53915 53916 54156
intro 54157
mp 53912 6746 54158
intro 54159
gen 54160
mp 131 6746 54161
intro 54162
dne 54163
mp 53907 6746 54164
intro 54165
gen 54166
mp 146 6746 54167
intro 54168
dne 54169
intro 54170
intro 54171
gen 54172
gen 54173
gen 54174
gen 54175
mp 173 53902 54176
intro 54177
+ 1440 1
= 54179 148
imp 54180 89
all 54181
imp 54182 89
+ 5595 1
= 54184 1440
imp 54185 89
all 54186
imp 54187 89
+ 1440 8
= 54189 148
spec 54186 8 6746
+ 5595 18
= 54192 22167
= 54192 26196
= 54192 1
+ 5 18818
+ 1 54196
+ 1105 128
+ 17090 16803
= 1 54199
= 54199 1
+ 25974 22167
+ 53944 25967
= 54203 1
+ 1 18818
+ 5 54205
spec 32 18818 48742
+ 278 22167
+ 5 54208
+ 291 25967
+ 17 54210
= 54211 25
= 54210 1
+ 1 1440
+ 5 5595
= 54215 8
spec 29316 127 29317
refl 54214
law 54218
subst 54216 1440 18818 54217 54219
spec 41372 1 41373
spec 29205 127 54221
subst 54213 54214 54205 54220 54222
refl 54209
law 54224
subst 54212 54208 54205 54223 54225
+ 53944 1
+ 17 298
= 54227 54228
spec 18724 278 18725
spec 54229 22167 54230
subst 54204 54209 54206 54226 54231
subst 54204 54206 54197 54207 54232
+ 25974 128
+ 53944 16803
= 54235 54227
refl 54234
law 54237
subst 54236 128 22167 53402 54238
+ 1 16803
= 54199 54240
refl 54198
law 54242
subst 54241 1105 25974 54037 54243
subst 54201 54234 54202 54239 54244
subst 54201 54202 54197 54233 54245
subst 54200 54198 54197 54246 54243
+ 18818 13
+ 26505 26055
= 54249 1
+ 1 25974
+ 127 54251
+ 5 53944
+ 142 54253
= 54254 1
+ 127 25974
+ 1 54256
+ 142 53944
+ 5 54258
= 54259 8
+ 142 25
= 54261 18721
spec 18771 5 18772
spec 54262 278 54263
refl 54257
law 54265
subst 54260 54256 54196 54264 54266
spec 18896 25974 48878
subst 54255 54257 54197 54267 54268
+ 278 13
+ 127 54270
+ 291 26055
+ 142 54272
= 54273 143
= 54272 1
+ 1 1105
+ 5 17090
= 54277 8
refl 54276
law 54279
subst 54278 1105 25974 54037 54280
spec 29205 5 54221
subst 54275 54276 54251 54281 54282
refl 54271
law 54284
subst 54274 54270 54251 54283 54285
+ 26505 1
+ 142 298
= 54287 54288
= 26762 18768
all 54290
spec 23 127 6746
spec 54291 278 54292
spec 54289 13 54293
subst 54250 54271 54252 54286 54294
subst 54250 54252 54197 54269 54295
+ 18818 8
+ 26505 18
= 54298 54287
refl 54297
law 54300
subst 54299 8 13 26722 54301
+ 1 18
= 54192 54303
refl 54189
law 54305
subst 54304 1440 18818 54217 54306
subst 54195 54297 54248 54302 54307
subst 54195 54248 54197 54296 54308
subst 54195 54197 54198 54247 54309
subst 54194 128 17 53934 54310
subst 54193 1105 142 53924 54311
mp 54190 54191 54312
intro 54313
mp 54188 6746 54314
intro 54315
gen 54316
mp 131 6746 54317
intro 54318
dne 54319
mp 54183 6746 54320
intro 54321
gen 54322
mp 146 6746 54323
intro 54324
dne 54325
intro 54326
intro 54327
gen 54328
gen 54329
gen 54330
gen 54331
mp 160 54178 54332
intro 54333
= 18894 17
spec 16932 8 6746
+ 278 18
= 54337 1
= 54337 13
= 1 17026
subst 54340 16803 127 6746 46410
subst 10354 127 16803 54341 10356
+ 1 25967
+ 17026 5
= 1 54344
= 54344 1
+ 22044 5
= 54347 1
+ 5 18713
spec 32 142 48742
+ 17 1105
= 54351 25
spec 18905 1 18906
refl 18895
law 54354
subst 54352 143 18713 54353 54355
+ 17 5666
= 26095 54357
spec 18724 142 18725
spec 54358 1 54359
subst 54348 18895 54349 54356 54360
subst 54348 54349 54343 54350 54361
= 54344 13
spec 18905 5 18906
refl 18914
law 54365
subst 54363 16803 25967 54364 54366
subst 54346 53876 54343 54362 54367
subst 54345 18914 54343 54368 54366
+ 142 13
+ 278 26055
= 54371 1
+ 5 17026
= 54373 8
refl 54240
law 54375
subst 54374 16803 25967 54364 54376
spec 29206 1 29207
spec 18770 5 54378
subst 54372 54240 54343 54377 54379
= 54337 5666
refl 18894
law 54382
subst 54381 8 13 26722 54383
subst 54338 54370 54343 54380 54384
subst 54338 54343 18914 54369 54385
subst 54339 16803 127 54342 54386
subst 54338 128 17 53934 54387
mp 54335 54336 54388
intro 54389
mp 16934 6746 54390
intro 54391
gen 54392
mp 131 6746 54393
intro 54394
dne 54395
mp 5676 6746 54396
intro 54397
gen 54398
mp 131 6746 54399
intro 54400
dne 54401
intro 54402
intro 54403
gen 54404
gen 54405
gen 54406
mp 141 54334 54407
intro 54408
spec 121 0 6746
= 18514 1
subst 54411 5 1 6746 18787
mp 21412 54410 54412
intro 54413
intro 54414
gen 54415
gen 54416
mp 126 54409 54417
intro 54418
= 16738 208
spec 115 51 6746
subst 5957 208 246 16760 53697
subst 16743 246 208 54422 16740
mp 54420 54421 54423
intro 54424
gen 54425
mp 118 54419 54426
intro 54427
spec 110 1 6746
mp 3 54429 36937
intro 54430
gen 54431
mp 113 54428 54432
intro 54433
= 16744 1
spec 105 0 6746
mp 54435 54436 16750
intro 54437
gen 54438
mp 108 54434 54439
intro 54440
* 1 0
= 54442 0
spec 100 0 6746
mul0 1
law 54445
mp 54443 54444 54446
intro 54447
gen 54448
mp 103 54441 54449
intro 54450
spec 95 1 6746
mp 56 54452 18870
intro 54453
gen 54454
mp 98 54451 54455
intro 54456
spec 90 51 6746
mp 53 54458 18973
intro 54459
gen 54460
mp 93 54457 54461
intro 54462
* 69 208
* 17 236
= 54464 54465
imp 84 54466
all 54467
* 5 54442
= 832 54469
ind 84
* 69 0
= 54472 1
= 21434 70
= 1 21442
refl 54442
law 54476
subst 54475 54442 0 54446 54477
refl 21442
law 54479
subst 54474 0 54442 54478 54480
= 1 21434
mul0 5
law 54483
subst 54482 21442 0 54484 54480
subst 12739 21442 54469 54481 54485
mul0 59
law 54487
subst 54473 0 54469 54486 54488
mp 54470 54471 54489
* 994 6
= 54491 1
+ 82 69
* 994 5
+ 54494 994
= 54495 1
+ 83 69
+ 51480 994
= 54498 1
+ 59 5
* 17 54500
+ 69 17
* 127 54502
= 54503 900
= 1 53300
mulS 5 1
law 54506
refl 236
law 54508
subst 54505 236 54500 54507 54509
refl 54501
law 54511
subst 54504 54500 236 54510 54512
= 1 54503
* 127 2468
+ 51480 900
= 54515 54516
spec 49249 59 49250
spec 54517 5 54518
subst 54514 54501 54497 54519 54512
subst 54499 54501 54465 54513 54520
= 54495 50630
refl 54493
law 54523
subst 54522 82 83 6746 54524
subst 54496 54497 54465 54521 54525
mulS 69 1
law 54527
subst 54492 54493 54465 54526 54528
intro 54529
gen 54530
mp 54468 54490 54531
gen 54532
gen 54533
mp 87 54463 54534
intro 54535
* 4492 5
= 54537 1
* 1 18
* 5 4492
= 54540 1
+ 17601 64
+ 17575 17610
= 54543 1
+ 70 64
+ 163 17610
= 54546 27060
spec 66 1 6746
spec 65 5 54548
refl 54545
law 54550
subst 54547 64 59 54549 54551
= 54543 53378
spec 65 17 54548
refl 54542
law 54555
subst 54553 17601 70 54554 54556
subst 54544 54545 77 54552 54557
spec 18964 5 18966
subst 54541 54542 77 54558 54559
* 4492 1
* 1 4492
= 54561 54562
spec 66 18 6746
spec 54563 1 54564
subst 54538 54539 77 54560 54565
gen 54566
gen 54567
gen 54568
mp 81 54536 54569
intro 54570
* 17 53503
+ 69 235
= 54572 54573
imp 72 54574
all 54575
* 5 16744
+ 59 21442
= 54577 54578
ind 72
* 17 16746
= 54581 1
= 69 1
+ 59 0
+ 69 0
= 54585 2468
refl 54584
law 54587
subst 54586 0 21442 54485 54588
= 1 54585
add0 59
law 54591
subst 54590 54584 59 54592 54588
subst 54583 54584 54578 54589 54593
= 54581 70
refl 54577
law 54596
subst 54595 16744 1 16750 54597
subst 54582 59 54578 54594 54598
mp 54579 54580 54599
* 127 53517
= 54601 1
* 17 9
* 127 712
= 54604 1
+ 68 17
* 127 18
+ 54607 127
= 54608 1
+ 71 17
+ 994 163
+ 54611 127
= 54612 1
+ 70 17
+ 69 54614
+ 163 127
+ 994 54616
= 54617 2549
mulS 17 1
law 54619
subst 53221 235 54614 54620 53223
refl 54615
law 54622
subst 54618 54614 235 54621 54623
+ 54611 1
+ 994 27060
= 54625 54626
+ 36987 1
+ 2580 8
= 54628 54629
all 54630
spec 23 69 6746
spec 54631 70 54632
spec 54627 17 54633
subst 54613 54615 54573 54624 54634
= 54608 22167
refl 54606
law 54637
subst 54636 68 71 6746 54638
subst 54609 54610 54573 54635 54639
mulS 17 8
law 54641
subst 54605 54606 54573 54640 54642
= 54601 900
refl 54572
law 54645
subst 54644 53503 9 53520 54646
subst 54602 54603 54573 54643 54647
intro 54648
gen 54649
mp 54576 54600 54650
gen 54651
gen 54652
mp 75 54571 54653
intro 54654
= 236 52332
imp 65 54656
all 54657
= 54442 48
ind 65
= 21442 1
subst 19519 48 0 19517 19521
subst 54661 0 48 54662 54446
mp 54659 54660 54663
= 53300 1
= 54502 1
+ 64 5
= 1 45836
spec 62 1 6746
spec 61 5 54669
refl 52332
law 54671
subst 54668 52332 54667 54670 54672
= 54502 42
refl 54500
law 54675
subst 54674 59 64 6746 54676
subst 54666 54667 52332 54673 54677
subst 54665 54500 52332 54678 54507
intro 54679
gen 54680
mp 54658 54664 54681
gen 54682
mp 67 54655 54683
intro 54684
* 6 208
+ 236 208
= 54686 54687
imp 61 54688
all 54689
+ 54442 0
= 52443 54691
ind 61
= 52447 1
+ 21442 0
= 1 54695
add0 54442
law 54697
refl 54691
law 54699
subst 54696 54691 54442 54698 54700
subst 12739 54442 54691 54701 54478
subst 54694 0 54691 54702 52451
mp 54692 54693 54703
* 183 6
= 54705 1
+ 340 183
= 54707 1
+ 60 6
+ 69 5
+ 54710 183
= 54711 1
+ 60 5
s 54713
+ 54710 17
s 54715
= 54716 1
+ 54500 1
s 54718
+ 54502 5
s 54720
= 54721 1
+ 54500 208
+ 54502 6
= 54724 53721
refl 54723
law 54726
subst 54725 54500 236 54510 54727
= 1 54724
addS 54500 1
law 54730
subst 54729 54723 54719 54731 54727
subst 54722 54723 54687 54728 54732
= 54716 208
+ 54710 1
+ 2468 5
= 54735 54736
+ 1088 1
+ 2549 5
= 54738 54739
all 54740
spec 29 59 6746
spec 54741 1 54742
spec 54737 5 54743
refl 54714
law 54745
subst 54734 54713 54718 54744 54746
subst 54717 54719 54687 54733 54747
addS 60 5
law 54749
subst 54712 54714 54687 54748 54750
= 54707 53725
subst 54752 58 60 6746 52566
subst 54708 54709 54687 54751 54753
mulS 6 1
law 54755
subst 54706 52564 54687 54754 54756
intro 54757
gen 54758
mp 54690 54704 54759
gen 54760
mp 63 54685 54761
intro 54762
* 51 208
= 54764 208
imp 56 54765
all 54766
= 13360 0
ind 56
mp 54768 54769 13362
* 51 6
= 54771 1
+ 55 51
+ 252 51
= 54774 1
+ 55 0
s 54776
+ 252 0
s 54778
= 54779 1
s 55
= 253 208
refl 54781
law 54783
subst 54782 55 1 6746 54784
= 54779 208
add0 55
law 54787
refl 54777
law 54789
subst 54786 54776 55 54788 54790
subst 54780 54781 208 54785 54791
addS 55 0
law 54793
subst 54775 54777 208 54792 54794
mulS 51 1
law 54796
subst 54772 54773 208 54795 54797
intro 54798
gen 54799
mp 54767 54770 54800
mp 57 54763 54801
intro 54802
= 18955 1
+ 54442 1
+ 21442 5
= 54806 1
= 54806 13
refl 54805
law 54809
subst 54808 54442 0 54446 54810
subst 54807 2 1 36937 54811
mulS 1 0
law 54813
subst 54804 54805 1 54812 54814
gen 54815
mp 54 54803 54816
intro 54817
* 0 208
= 54819 0
imp 49 54820
all 54821
* 0 0
= 54823 0
ind 49
mul0 0
law 54826
mp 54824 54825 54827
* 0 6
= 54829 1
+ 48 0
+ 19518 0
= 54832 1
add0 48
law 54834
subst 54833 48 0 6746 54835
mulS 0 1
law 54837
subst 54830 54831 0 54836 54838
intro 54839
gen 54840
mp 54822 54828 54841
mp 50 54818 54842
intro 54843
= 128 25
imp 54845 22276
= 143 8
imp 54847 14280
all 54848
spec 40 17 6746
spec 54849 5 54850
spec 54846 1 54851
= 4519 1
spec 14 5 16739
subst 54853 13 8 54854 6746
subst 26270 42 8 54855 26010
mp 36 54852 54856
intro 54857
gen 54858
gen 54859
gen 54860
mp 47 54844 54861
intro 54862
+ 17 208
= 54864 53503
imp 54865 37
imp 38 54866
all 54867
= 16746 16744
imp 54869 119
ind 38
subst 54411 16744 1 16750 6746
subst 2596 16746 1 54872 26381
intro 54873
mp 54870 54871 54874
= 53762 9
inj 25 8
law 54877
= 18687 1
subst 54879 53503 9 53520 6746
= 1 18687
addS 17 1
law 54882
refl 54864
law 54884
subst 54881 54864 53762 54883 54885
subst 53764 54864 9 54880 54886
mp 54876 54878 54887
mp 36 6746 54888
intro 54889
intro 54890
gen 54891
mp 54868 54875 54892
gen 54893
gen 54894
mp 41 54863 54895
intro 54896
+ 127 18
= 54898 1
+ 4492 5
= 54900 1
+ 26055 1
= 4509 49114
spec 18724 17 18725
spec 54903 1 54904
= 54900 13
refl 19
law 54907
subst 54906 18 26055 26060 54908
subst 54901 54902 31 54905 54909
= 1 54900
= 16775 49113
spec 18916 5 18917
spec 54912 1 54913
subst 54911 19 20 54914 54908
subst 54899 19 31 54910 54915
gen 54916
gen 54917
gen 54918
mp 35 54897 54919
intro 54920
+ 17 13
+ 150 17
= 1 54923
spec 18916 1 18917
spec 18723 5 54925
refl 26
law 54927
subst 54924 26 54922 54926 54928
= 54898 128
refl 20
law 54931
subst 54930 8 13 26722 54932
subst 54899 54922 26 54929 54933
subst 54901 20 26 54934 54914
gen 54935
gen 54936
gen 54937
mp 30 54921 54938
intro 54939
+ 18 208
+ 17 53503
= 54941 54942
imp 21 54943
all 54944
+ 8 0
+ 5 16744
= 54946 54947
ind 21
+ 18 0
= 54950 1
= 18 25
= 1 16746
refl 16744
law 54954
subst 54953 16744 1 16750 54955
subst 54952 1 16744 54956 13304
add0 8
law 54958
subst 54951 8 54947 54957 54959
mp 54948 54949 54960
+ 4492 6
= 54962 1
s 19
s 54900
= 54965 1
s 20
s 54898
= 54968 1
+ 17 9
+ 127 712
= 54971 128
refl 54970
law 54973
subst 54972 9 53503 53523 54974
= 1 54971
addS 17 8
law 54977
subst 54976 54970 54967 54978 54974
subst 54969 54970 54942 54975 54979
= 54965 208
refl 54964
law 54982
subst 54981 19 20 6746 54983
subst 54966 54967 54942 54980 54984
addS 18 1
law 54986
subst 54963 54964 54942 54985 54987
intro 54988
gen 54989
mp 54945 54961 54990
gen 54991
gen 54992
mp 24 54940 54993
intro 54994
= 53503 50809
imp 14 54996
all 54997
= 16744 2
ind 14
= 1 10973
subst 55001 2 1 36937 11035
subst 21412 1 2 55002 16750
mp 54999 55000 55003
s 13
= 1 50812
spec 11 1 6746
spec 10 5 55007
subst 55006 50809 55005 55008 50840
= 712 208
refl 9
law 55011
subst 55010 8 13 6746 55012
subst 53516 55005 50809 55009 55013
subst 53733 9 50809 55014 53520
intro 55015
gen 55016
mp 54998 55004 55017
gen 55018
mp 16 54995 55019
intro 55020
+ 6 208
s 53503
= 55022 55023
imp 10 55024
all 55025
+ 208 0
= 55027 16745
ind 10
+ 6 0
= 55030 1
subst 53675 1 16744 54956 53697
add0 208
law 55033
subst 55031 208 16745 55032 55034
mp 55028 55029 55035
+ 183 6
= 55037 1
s 7
s 50815
= 55040 1
s 9
s 712
= 55043 208
refl 55042
law 55045
subst 55044 9 53503 53523 55046
= 55040 208
refl 55039
law 55049
subst 55048 7 9 6746 55050
subst 55041 55042 55023 55047 55051
addS 6 1
law 55053
subst 55038 55039 55023 55052 55054
intro 55055
gen 55056
mp 55026 55036 55057
gen 55058
mp 12 55021 55059
intro 55060
+ 0 208
= 55062 208
imp 3 55063
all 55064
= 12172 0
ind 3
mp 55066 55067 12174
+ 0 6
= 55069 1
s 2
s 10973
= 55072 208
refl 55071
law 55074
subst 55073 2 1 6746 55075
addS 0 1
law 55077
subst 55070 55071 208 55076 55078
intro 55079
gen 55080
mp 55065 55068 55081
mp 4 55061 55082"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 8
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 1
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 6
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 7
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 5
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 2
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 4
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 5
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 8
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 7
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 10
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 8
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take Peanis.Theory.pa part21.rest 11
theorem result22 : part22.passed := by decide +kernel
noncomputable def part23 := take Peanis.Theory.pa part22.rest 6
theorem result23 : part23.passed := by decide +kernel
noncomputable def part24 := take Peanis.Theory.pa part23.rest 6
theorem result24 : part24.passed := by decide +kernel
noncomputable def part25 := take Peanis.Theory.pa part24.rest 3
theorem result25 : part25.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part25.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 8 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 1 result11
    (link Peanis.Theory.pa target part11.rest 6 result12
    (link Peanis.Theory.pa target part12.rest 7 result13
    (link Peanis.Theory.pa target part13.rest 5 result14
    (link Peanis.Theory.pa target part14.rest 2 result15
    (link Peanis.Theory.pa target part15.rest 4 result16
    (link Peanis.Theory.pa target part16.rest 5 result17
    (link Peanis.Theory.pa target part17.rest 8 result18
    (link Peanis.Theory.pa target part18.rest 7 result19
    (link Peanis.Theory.pa target part19.rest 10 result20
    (link Peanis.Theory.pa target part20.rest 8 result21
    (link Peanis.Theory.pa target part21.rest 11 result22
    (link Peanis.Theory.pa target part22.rest 6 result23
    (link Peanis.Theory.pa target part23.rest 6 result24
    (link Peanis.Theory.pa target part24.rest 3 result25 bodyOk))))))))))))))))))))))))))
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n7))) + n2)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ n1)) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, ((((((((∀ n14 : Nat, ((((Nat.succ n1) + n14) = n8) → False)) → False) → (n11 = 0)) → ((((∀ n14 : Nat, (((n8 + n14) = n1) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((n8 + n14) = n1) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n1) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n1) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n1) * n19))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n8) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n8) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n8) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n14) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n16 * n17) * n11) = n15) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n18) + n23) = n8) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n18) * n15))) → False)) → False) → (((∀ n23 : Nat, ((n14 = ((n23 * (Nat.succ ((Nat.succ n18) * n15))) + n19)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n23 : Nat, ((n16 = ((n23 * (Nat.succ ((Nat.succ n18) * n17))) + n20)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n15))) → False)) → False) → (((∀ n23 : Nat, ((n14 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n15))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n23 : Nat, ((n16 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n22)) → False)) → False) → False)) → False) → ((((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ n0)) → False)) → False) → (((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ n0)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((0 * n19) + (((Nat.succ (Nat.succ (Nat.succ 0))) * (Nat.succ 0)) * n20)) + ((Nat.succ n0) * n23)) = (n21 + ((Nat.succ n0) * n24))) → False)) → False) → False)) → False) → (((∀ n23 : Nat, (((∀ n24 : Nat, ((((((Nat.succ 0) * n19) + (0 * n20)) + ((Nat.succ n0) * n23)) = (n22 + ((Nat.succ n0) * n24))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n18 : Nat, ((((Nat.succ n12) + n18) = (Nat.succ ((Nat.succ n8) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n8) * n15))) + n12)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n8) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n8) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n10 = (n11 * n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n7))) + n3)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ n1)) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, ((((((((∀ n14 : Nat, ((((Nat.succ n1) + n14) = n8) → False)) → False) → (n11 = 0)) → ((((∀ n14 : Nat, (((n8 + n14) = n1) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((n8 + n14) = n1) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n1) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n1) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n1) * n19))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n8) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n8) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n8) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n14) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n16 * n17) * n11) = n15) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n18) + n23) = n8) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n18) * n15))) → False)) → False) → (((∀ n23 : Nat, ((n14 = ((n23 * (Nat.succ ((Nat.succ n18) * n15))) + n19)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n23 : Nat, ((n16 = ((n23 * (Nat.succ ((Nat.succ n18) * n17))) + n20)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n15))) → False)) → False) → (((∀ n23 : Nat, ((n14 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n15))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n23 : Nat, ((n16 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n22)) → False)) → False) → False)) → False) → ((((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ n0)) → False)) → False) → (((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ n0)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((0 * n19) + (((Nat.succ (Nat.succ (Nat.succ 0))) * (Nat.succ 0)) * n20)) + ((Nat.succ n0) * n23)) = (n21 + ((Nat.succ n0) * n24))) → False)) → False) → False)) → False) → (((∀ n23 : Nat, (((∀ n24 : Nat, ((((((Nat.succ 0) * n19) + (0 * n20)) + ((Nat.succ n0) * n23)) = (n22 + ((Nat.succ n0) * n24))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n18 : Nat, ((((Nat.succ n12) + n18) = (Nat.succ ((Nat.succ n8) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n8) * n15))) + n12)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n8) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n8) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n10 = (n11 * n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n10) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ n10) * n7))) + n11)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ n10) * n9))) + n12)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n14)) → False)) → False) → False)) → False) → ((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ n0)) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ n0)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, ((((((Nat.succ 0) * n11) + (((Nat.succ (Nat.succ (Nat.succ 0))) * (Nat.succ 0)) * n12)) + ((Nat.succ n0) * n15)) = (n13 + ((Nat.succ n0) * n16))) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, ((((((Nat.succ 0) * n11) + ((Nat.succ 0) * n12)) + ((Nat.succ n0) * n15)) = (n14 + ((Nat.succ n0) * n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n10 : Nat, ((((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + ((Nat.succ n0) * n6)) = (n4 + ((Nat.succ n0) * n7))) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n3 + ((Nat.succ n0) * n6)) = (n5 + ((Nat.succ n0) * n7))) → False)) → False) → False)) → False) → False)) → False)))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ n0)) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = (Nat.succ n0)) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = (Nat.succ n0))))) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ n0)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n0)) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ n0)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, ((((((Nat.succ 0) * n10) + (((Nat.succ (Nat.succ (Nat.succ 0))) * (Nat.succ 0)) * n11)) + ((Nat.succ n0) * n14)) = (n12 + ((Nat.succ n0) * n15))) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, ((((((Nat.succ 0) * n10) + ((Nat.succ 0) * n11)) + ((Nat.succ n0) * n14)) = (n13 + ((Nat.succ n0) * n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n9 : Nat, ((((Nat.succ n1) + n9) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n6))) + n1)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n2) + n9) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n8))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ n0)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n0)) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ n0)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((0 * n10) + (((Nat.succ (Nat.succ (Nat.succ 0))) * (Nat.succ 0)) * n11)) + ((Nat.succ n0) * n14)) = (n12 + ((Nat.succ n0) * n15))) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, ((((((Nat.succ 0) * n10) + (0 * n11)) + ((Nat.succ n0) * n14)) = (n13 + ((Nat.succ n0) * n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n6))) + n3)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n1 + ((Nat.succ n0) * n5)) = (((Nat.succ 0) + n3) + ((Nat.succ n0) * n6))) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n2 + ((Nat.succ n0) * n5)) = ((0 + n4) + ((Nat.succ n0) * n6))) → False)) → False) → False)) → False) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n7))) + n2)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ n1))) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, ((((∃ n14 : Nat, (((Nat.succ n1) + n14) = n8)) → (n11 = 0)) ∧ ((∃ n14 : Nat, ((n8 + n14) = n1)) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((n8 + n14) = n1) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n1)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n1) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n1) * n19))) + n15)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n8)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n8) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n8) * n19))) + n16)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n14)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)))))))) ∧ (((n16 * n17) * n11) = n15))))))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ (((∃ n18 : Nat, (((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n18) + n23) = n8)) → (((∃ n23 : Nat, (((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n18) * n15)))) ∧ (∃ n23 : Nat, (n14 = ((n23 * (Nat.succ ((Nat.succ n18) * n15))) + n19)))) → (((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n23 : Nat, (n16 = ((n23 * (Nat.succ ((Nat.succ n18) * n17))) + n20)))) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n15)))) ∧ (∃ n23 : Nat, (n14 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n15))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n23 : Nat, (n16 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n22)))) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ n0))) ∧ (∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ n0)))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, ((((0 * n19) + (((Nat.succ (Nat.succ (Nat.succ 0))) * (Nat.succ 0)) * n20)) + ((Nat.succ n0) * n23)) = (n21 + ((Nat.succ n0) * n24))))) ∧ (∃ n23 : Nat, (∃ n24 : Nat, (((((Nat.succ 0) * n19) + (0 * n20)) + ((Nat.succ n0) * n23)) = (n22 + ((Nat.succ n0) * n24))))))))))))))))) ∧ (((∃ n18 : Nat, (((Nat.succ n12) + n18) = (Nat.succ ((Nat.succ n8) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n8) * n15))) + n12)))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n8) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n8) * n17))) + n13)))))))))))) ∧ (n10 = (n11 * n12))))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n7))) + n3)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ n1))) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, ((((∃ n14 : Nat, (((Nat.succ n1) + n14) = n8)) → (n11 = 0)) ∧ ((∃ n14 : Nat, ((n8 + n14) = n1)) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((n8 + n14) = n1) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n1)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n1) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n1) * n19))) + n15)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n8)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n8) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n8) * n19))) + n16)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n14)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)))))))) ∧ (((n16 * n17) * n11) = n15))))))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ (((∃ n18 : Nat, (((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n18) + n23) = n8)) → (((∃ n23 : Nat, (((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n18) * n15)))) ∧ (∃ n23 : Nat, (n14 = ((n23 * (Nat.succ ((Nat.succ n18) * n15))) + n19)))) → (((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n23 : Nat, (n16 = ((n23 * (Nat.succ ((Nat.succ n18) * n17))) + n20)))) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n15)))) ∧ (∃ n23 : Nat, (n14 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n15))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n23 : Nat, (n16 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n22)))) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ n0))) ∧ (∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ n0)))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, ((((0 * n19) + (((Nat.succ (Nat.succ (Nat.succ 0))) * (Nat.succ 0)) * n20)) + ((Nat.succ n0) * n23)) = (n21 + ((Nat.succ n0) * n24))))) ∧ (∃ n23 : Nat, (∃ n24 : Nat, (((((Nat.succ 0) * n19) + (0 * n20)) + ((Nat.succ n0) * n23)) = (n22 + ((Nat.succ n0) * n24))))))))))))))))) ∧ (((∃ n18 : Nat, (((Nat.succ n12) + n18) = (Nat.succ ((Nat.succ n8) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n8) * n15))) + n12)))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n8) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n8) * n17))) + n13)))))))))))) ∧ (n10 = (n11 * n13))))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n10) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ n10) * n7))) + n11)))) → (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ n10) * n9))) + n12)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n14)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ n0))) ∧ (∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ n0)))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((((Nat.succ 0) * n11) + (((Nat.succ (Nat.succ (Nat.succ 0))) * (Nat.succ 0)) * n12)) + ((Nat.succ n0) * n15)) = (n13 + ((Nat.succ n0) * n16))))) ∧ (∃ n15 : Nat, (∃ n16 : Nat, (((((Nat.succ 0) * n11) + ((Nat.succ 0) * n12)) + ((Nat.succ n0) * n15)) = (n14 + ((Nat.succ n0) * n16))))))))))))))))) ∧ (((∃ n10 : Nat, (((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n5)))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, ((n2 + ((Nat.succ n0) * n6)) = (n4 + ((Nat.succ n0) * n7))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n3 + ((Nat.succ n0) * n6)) = (n5 + ((Nat.succ n0) * n7))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ n0))) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = (Nat.succ n0))) → (((n5 = (Nat.succ 0)) → False) → (n5 = (Nat.succ n0)))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ n0))) → (((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n13)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n0))) ∧ (∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ n0)))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((((Nat.succ 0) * n10) + (((Nat.succ (Nat.succ (Nat.succ 0))) * (Nat.succ 0)) * n11)) + ((Nat.succ n0) * n14)) = (n12 + ((Nat.succ n0) * n15))))) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (((((Nat.succ 0) * n10) + ((Nat.succ 0) * n11)) + ((Nat.succ n0) * n14)) = (n13 + ((Nat.succ n0) * n15))))))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n1) + n9) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n6))) + n1)))) ∧ ((∃ n9 : Nat, (((Nat.succ n2) + n9) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n8))) + n2)))))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ n0))) → (((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n13)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n0))) ∧ (∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ n0)))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, ((((0 * n10) + (((Nat.succ (Nat.succ (Nat.succ 0))) * (Nat.succ 0)) * n11)) + ((Nat.succ n0) * n14)) = (n12 + ((Nat.succ n0) * n15))))) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (((((Nat.succ 0) * n10) + (0 * n11)) + ((Nat.succ n0) * n14)) = (n13 + ((Nat.succ n0) * n15))))))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n6))) + n3)))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n8))) + n4)))))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, ((n1 + ((Nat.succ n0) * n5)) = (((Nat.succ 0) + n3) + ((Nat.succ n0) * n6))))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, ((n2 + ((Nat.succ n0) * n5)) = ((0 + n4) + ((Nat.succ n0) * n6))))))))))))))) :=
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
