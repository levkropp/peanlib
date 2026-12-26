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
s 1
v n0
+ 2 3
v n4
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n3
* 1 11
s 12
= 4 13
imp 14 7
all 15
imp 16 7
* 3 13
+ 18 1
= 5 19
imp 20 7
all 21
imp 22 7
imp 23 7
imp 17 24
imp 25 7
+ 1 3
v n1
* 1 28
s 29
= 27 30
imp 31 7
all 32
imp 33 7
v n2
* 3 30
+ 36 0
= 35 37
imp 38 7
all 39
imp 40 7
imp 41 7
imp 34 42
imp 43 7
v n5
s 45
+ 46 3
v n12
= 47 48
imp 49 7
all 50
imp 51 7
s 5
+ 53 3
v n8
* 46 55
s 56
= 54 57
imp 58 7
all 59
imp 60 7
v n9
* 3 57
+ 63 5
= 62 64
imp 65 7
all 66
imp 67 7
imp 68 7
imp 61 69
imp 70 7
s 11
+ 72 3
v n6
* 46 74
s 75
= 73 76
imp 77 7
all 78
imp 79 7
v n7
* 3 76
+ 82 11
= 81 83
imp 84 7
all 85
imp 86 7
imp 87 7
imp 80 88
imp 89 7
s 35
+ 91 3
s 46
* 93 55
s 94
= 92 95
imp 96 7
all 97
imp 98 7
* 3 95
+ 100 35
= 62 101
imp 102 7
all 103
imp 104 7
imp 105 7
imp 99 106
imp 107 7
s 28
+ 109 3
* 93 74
s 111
= 110 112
imp 113 7
all 114
imp 115 7
* 3 112
+ 117 28
= 81 118
imp 119 7
all 120
imp 121 7
imp 122 7
imp 116 123
imp 124 7
v n13
= 92 126
imp 127 7
all 128
imp 129 7
= 110 126
imp 131 7
all 132
imp 133 7
imp 134 7
imp 130 135
imp 136 7
* 2 45
s 2
* 139 5
+ 138 140
v n14
* 142 28
+ 141 143
* 142 3
+ 11 145
= 144 146
imp 147 7
all 148
imp 149 7
imp 150 7
all 151
imp 152 7
* 2 5
+ 45 154
+ 155 143
+ 35 145
= 156 157
imp 158 7
all 159
imp 160 7
imp 161 7
all 162
imp 163 7
imp 164 7
imp 153 165
imp 166 7
imp 167 7
imp 137 168
imp 169 7
imp 125 170
imp 108 171
imp 90 172
imp 71 173
imp 52 174
all 175
all 176
all 177
all 178
all 179
s 74
+ 181 3
s 81
* 183 11
s 184
= 182 185
imp 186 7
all 187
imp 188 7
* 3 185
+ 190 74
= 5 191
imp 192 7
all 193
imp 194 7
imp 195 7
imp 189 196
imp 197 7
* 183 28
s 199
= 47 200
imp 201 7
all 202
imp 203 7
* 3 200
+ 205 45
= 35 206
imp 207 7
all 208
imp 209 7
imp 210 7
imp 204 211
imp 212 7
imp 213 7
imp 198 214
imp 215 7
imp 216 7
imp 180 217
imp 218 7
imp 219 7
imp 44 220
imp 221 7
imp 222 7
imp 26 223
imp 224 7
imp 225 7
all 226
imp 227 7
imp 228 7
all 229
imp 230 7
imp 231 7
all 232
imp 233 7
imp 234 7
all 235
imp 236 7
= 92 5
imp 238 7
all 239
imp 240 7
= 110 5
imp 242 7
all 243
imp 244 7
imp 245 7
imp 241 246
imp 247 7
imp 237 248
imp 10 249
all 250
all 251
all 252
all 253
= 47 142
imp 255 7
all 256
imp 257 7
v n18
= 92 259
imp 260 7
all 261
imp 262 7
= 110 259
imp 264 7
all 265
imp 266 7
imp 267 7
imp 263 268
imp 269 7
v n19
* 271 28
+ 141 272
* 271 3
+ 11 274
= 273 275
imp 276 7
all 277
imp 278 7
imp 279 7
all 280
imp 281 7
+ 155 272
+ 35 274
= 283 284
imp 285 7
all 286
imp 287 7
imp 288 7
all 289
imp 290 7
imp 291 7
imp 282 292
imp 293 7
imp 294 7
imp 270 295
imp 296 7
imp 125 297
imp 108 298
imp 90 299
imp 71 300
imp 258 301
all 302
all 303
all 304
all 305
all 306
s 55
+ 308 3
s 62
* 310 11
s 311
= 309 312
imp 313 7
all 314
imp 315 7
* 3 312
+ 317 55
= 5 318
imp 319 7
all 320
imp 321 7
imp 322 7
imp 316 323
imp 324 7
+ 183 3
* 310 28
s 327
= 326 328
imp 329 7
all 330
imp 331 7
* 3 328
+ 333 81
= 35 334
imp 335 7
all 336
imp 337 7
imp 338 7
imp 332 339
imp 340 7
imp 341 7
imp 325 342
imp 343 7
imp 344 7
imp 307 345
imp 346 7
imp 347 7
imp 44 348
imp 349 7
imp 350 7
imp 26 351
imp 352 7
imp 353 7
all 354
imp 355 7
imp 356 7
all 357
imp 358 7
imp 359 7
all 360
imp 361 7
imp 362 7
all 363
imp 364 7
v n17
+ 366 142
= 47 367
imp 368 7
all 369
imp 370 7
imp 371 301
all 372
all 373
all 374
all 375
all 376
+ 48 62
s 378
* 379 11
s 380
= 182 381
imp 382 7
all 383
imp 384 7
* 3 381
+ 386 74
= 5 387
imp 388 7
all 389
imp 390 7
imp 391 7
imp 385 392
imp 393 7
* 379 28
s 395
= 47 396
imp 397 7
all 398
imp 399 7
* 3 396
+ 401 45
= 35 402
imp 403 7
all 404
imp 405 7
imp 406 7
imp 400 407
imp 408 7
imp 409 7
imp 394 410
imp 411 7
imp 412 7
imp 377 413
imp 414 7
imp 415 7
imp 44 416
imp 417 7
imp 418 7
imp 26 419
imp 420 7
imp 421 7
all 422
imp 423 7
imp 424 7
all 425
imp 426 7
imp 427 7
all 428
imp 429 7
imp 430 7
all 431
imp 432 7
* 55 45
* 81 5
* 139 435
+ 434 436
v n10
* 438 28
+ 437 439
* 438 3
+ 11 441
= 440 442
imp 443 7
all 444
imp 445 7
imp 446 7
all 447
imp 448 7
* 55 5
* 81 45
+ 450 451
+ 452 439
+ 35 441
= 453 454
imp 455 7
all 456
imp 457 7
imp 458 7
all 459
imp 460 7
imp 461 7
imp 449 462
imp 463 7
imp 433 464
imp 365 465
all 466
all 467
all 468
all 469
all 470
imp 237 471
all 472
all 473
all 474
all 475
* 11 11
* 45 28
+ 477 478
* 35 35
* 139 480
+ 1 481
* 45 3
+ 482 483
= 479 484
imp 485 7
all 486
imp 487 7
imp 488 7
all 489
imp 490 7
imp 237 491
all 492
all 493
all 494
all 495
= 4 35
imp 497 7
all 498
imp 499 7
v n16
= 92 501
imp 502 7
all 503
imp 504 7
= 110 501
imp 506 7
all 507
imp 508 7
imp 509 7
imp 505 510
imp 511 7
* 366 28
+ 141 513
* 366 3
+ 11 515
= 514 516
imp 517 7
all 518
imp 519 7
imp 520 7
all 521
imp 522 7
+ 155 513
+ 35 515
= 524 525
imp 526 7
all 527
imp 528 7
imp 529 7
all 530
imp 531 7
imp 532 7
imp 523 533
imp 534 7
imp 535 7
imp 512 536
imp 537 7
imp 125 538
imp 108 539
imp 90 540
imp 71 541
imp 258 542
all 543
all 544
all 545
all 546
all 547
imp 548 345
imp 549 7
imp 550 7
imp 44 551
imp 552 7
imp 553 7
imp 26 554
imp 555 7
imp 556 7
all 557
imp 558 7
imp 559 7
all 560
imp 561 7
imp 562 7
all 563
imp 564 7
imp 565 7
all 566
imp 567 7
v n15
+ 142 569
= 47 570
imp 571 7
all 572
imp 573 7
imp 574 542
all 575
all 576
all 577
all 578
all 579
+ 62 438
s 581
* 582 11
s 583
= 309 584
imp 585 7
all 586
imp 587 7
* 3 584
+ 589 55
= 5 590
imp 591 7
all 592
imp 593 7
imp 594 7
imp 588 595
imp 596 7
* 582 28
s 598
= 326 599
imp 600 7
all 601
imp 602 7
* 3 599
+ 604 81
= 35 605
imp 606 7
all 607
imp 608 7
imp 609 7
imp 603 610
imp 611 7
imp 612 7
imp 597 613
imp 614 7
imp 615 7
imp 580 616
imp 617 7
imp 618 7
imp 44 619
imp 620 7
imp 621 7
imp 26 622
imp 623 7
imp 624 7
all 625
imp 626 7
imp 627 7
all 628
imp 629 7
imp 630 7
all 631
imp 632 7
imp 633 7
all 634
imp 635 7
= 47 569
imp 637 7
all 638
imp 639 7
imp 640 542
all 641
all 642
all 643
all 644
all 645
s 438
* 647 11
s 648
= 182 649
imp 650 7
all 651
imp 652 7
* 3 649
+ 654 74
= 5 655
imp 656 7
all 657
imp 658 7
imp 659 7
imp 653 660
imp 661 7
* 647 28
s 663
= 47 664
imp 665 7
all 666
imp 667 7
* 3 664
+ 669 45
= 35 670
imp 671 7
all 672
imp 673 7
imp 674 7
imp 668 675
imp 676 7
imp 677 7
imp 662 678
imp 679 7
imp 680 7
imp 646 681
imp 682 7
imp 683 7
imp 44 684
imp 685 7
imp 686 7
imp 26 687
imp 688 7
imp 689 7
all 690
imp 691 7
imp 692 7
all 693
imp 694 7
imp 695 7
all 696
imp 697 7
imp 698 7
all 699
imp 700 7
= 28 1
= 3 0
imp 703 7
imp 702 704
imp 705 7
imp 701 706
imp 636 707
imp 568 708
all 709
all 710
all 711
all 712
all 713
imp 500 714
all 715
all 716
= 4 81
imp 718 7
all 719
imp 720 7
= 4 649
imp 722 7
all 723
imp 724 7
+ 654 1
= 5 726
imp 727 7
all 728
imp 729 7
imp 730 7
imp 725 731
imp 732 7
= 27 664
imp 734 7
all 735
imp 736 7
+ 669 0
= 35 738
imp 739 7
all 740
imp 741 7
imp 742 7
imp 737 743
imp 744 7
imp 745 7
imp 733 746
imp 747 7
imp 748 7
imp 646 749
imp 750 7
imp 751 7
imp 44 752
imp 753 7
imp 754 7
imp 26 755
imp 756 7
imp 757 7
all 758
imp 759 7
imp 760 7
all 761
imp 762 7
imp 763 7
all 764
imp 765 7
imp 766 7
all 767
imp 768 7
= 182 584
imp 770 7
all 771
imp 772 7
+ 589 74
= 5 774
imp 775 7
all 776
imp 777 7
imp 778 7
imp 773 779
imp 780 7
= 47 599
imp 782 7
all 783
imp 784 7
+ 604 45
= 35 786
imp 787 7
all 788
imp 789 7
imp 790 7
imp 785 791
imp 792 7
imp 793 7
imp 781 794
imp 795 7
imp 796 7
imp 580 797
imp 798 7
imp 799 7
imp 44 800
imp 801 7
imp 802 7
imp 26 803
imp 804 7
imp 805 7
all 806
imp 807 7
imp 808 7
all 809
imp 810 7
imp 811 7
all 812
imp 813 7
imp 814 7
all 815
imp 816 7
= 11 28
= 35 3
imp 819 7
imp 818 820
imp 821 7
imp 817 822
imp 568 823
imp 769 824
imp 721 825
all 826
all 827
all 828
all 829
all 830
all 831
all 832
imp 833 7
imp 717 834
imp 835 7
imp 836 7
imp 496 837
imp 838 7
imp 839 7
imp 476 840
imp 841 7
imp 842 7
imp 254 843
imp 844 7"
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
+ 51 1
= 221 5
imp 222 89
all 223
imp 224 89
imp 225 202
all 226
= 221 6
imp 228 89
all 229
imp 230 89
all 231
s 117
= 7 233
imp 234 89
all 235
imp 236 89
* 233 1
+ 238 5
= 239 17
imp 240 89
all 241
imp 242 89
imp 243 89
imp 237 244
imp 245 89
imp 246 89
all 247
imp 248 89
all 249
all 250
* 173 117
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 253 1
+ 258 5
= 259 132
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
* 1 253
+ 267 5
= 132 268
imp 269 89
all 270
imp 271 89
imp 272 89
imp 257 273
imp 274 89
imp 266 275
all 276
all 277
all 278
all 279
imp 275 89
all 281
imp 282 89
all 283
all 284
all 285
s 51
+ 287 1
* 51 117
s 289
= 288 290
imp 291 89
all 292
imp 293 89
* 1 290
+ 295 51
= 132 296
imp 297 89
all 298
imp 299 89
imp 300 89
imp 294 301
imp 302 89
* 51 5
s 304
= 221 305
imp 306 89
all 307
imp 308 89
* 1 305
+ 310 0
= 17 311
imp 312 89
all 313
imp 314 89
imp 315 89
imp 309 316
imp 317 89
v n5
s 319
+ 320 1
v n12
s 322
= 321 323
imp 324 89
all 325
imp 326 89
s 132
+ 328 1
v n8
* 320 330
s 331
= 329 332
imp 333 89
all 334
imp 335 89
v n9
* 1 332
+ 338 132
= 337 339
imp 340 89
all 341
imp 342 89
imp 343 89
imp 336 344
imp 345 89
+ 233 1
v n6
* 320 348
s 349
= 347 350
imp 351 89
all 352
imp 353 89
v n7
* 1 350
+ 356 117
= 355 357
imp 358 89
all 359
imp 360 89
imp 361 89
imp 354 362
imp 363 89
s 320
* 365 330
s 366
= 174 367
imp 368 89
all 369
imp 370 89
* 1 367
+ 372 17
= 337 373
imp 374 89
all 375
imp 376 89
imp 377 89
imp 371 378
imp 379 89
* 365 348
s 381
= 7 382
imp 383 89
all 384
imp 385 89
* 1 382
+ 387 5
= 355 388
imp 389 89
all 390
imp 391 89
imp 392 89
imp 386 393
imp 394 89
v n13
= 174 396
imp 397 89
all 398
imp 399 89
= 7 396
imp 401 89
all 402
imp 403 89
imp 404 89
imp 400 405
imp 406 89
* 287 319
s 287
* 409 132
+ 408 410
v n14
* 412 5
+ 411 413
* 412 1
+ 117 415
= 414 416
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
* 287 132
+ 319 424
+ 425 413
+ 17 415
= 426 427
imp 428 89
all 429
imp 430 89
imp 431 89
all 432
imp 433 89
imp 434 89
imp 423 435
imp 436 89
imp 437 89
imp 407 438
imp 439 89
imp 395 440
imp 380 441
imp 364 442
imp 346 443
imp 327 444
all 445
all 446
all 447
all 448
all 449
s 348
+ 451 1
s 355
s 453
* 454 117
s 455
= 452 456
imp 457 89
all 458
imp 459 89
* 1 456
+ 461 348
= 132 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 454 5
s 470
= 321 471
imp 472 89
all 473
imp 474 89
* 1 471
+ 476 319
= 17 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
imp 484 89
imp 469 485
imp 486 89
imp 487 89
imp 450 488
imp 489 89
imp 490 89
imp 318 491
imp 492 89
imp 493 89
imp 303 494
imp 495 89
imp 496 89
all 497
imp 498 89
imp 499 89
all 500
imp 501 89
imp 502 89
all 503
imp 504 89
imp 505 89
all 506
imp 507 89
= 321 412
imp 509 89
all 510
imp 511 89
v n15
= 174 513
imp 514 89
all 515
imp 516 89
= 7 513
imp 518 89
all 519
imp 520 89
imp 521 89
imp 517 522
imp 523 89
v n16
* 525 5
+ 411 526
* 525 1
+ 117 528
= 527 529
imp 530 89
all 531
imp 532 89
imp 533 89
all 534
imp 535 89
+ 425 526
+ 17 528
= 537 538
imp 539 89
all 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 545 89
imp 536 546
imp 547 89
imp 548 89
imp 524 549
imp 550 89
imp 395 551
imp 380 552
imp 364 553
imp 346 554
imp 512 555
all 556
all 557
all 558
all 559
all 560
s 337
* 562 117
s 563
= 452 564
imp 565 89
all 566
imp 567 89
* 1 564
+ 569 348
= 132 570
imp 571 89
all 572
imp 573 89
imp 574 89
imp 568 575
imp 576 89
* 562 5
s 578
= 321 579
imp 580 89
all 581
imp 582 89
* 1 579
+ 584 319
= 17 585
imp 586 89
all 587
imp 588 89
imp 589 89
imp 583 590
imp 591 89
imp 592 89
imp 577 593
imp 594 89
imp 595 89
imp 561 596
imp 597 89
imp 598 89
imp 318 599
imp 600 89
imp 601 89
imp 303 602
imp 603 89
imp 604 89
all 605
imp 606 89
imp 607 89
all 608
imp 609 89
imp 610 89
all 611
imp 612 89
imp 613 89
all 614
imp 615 89
= 329 348
imp 617 89
all 618
imp 619 89
= 347 348
imp 621 89
all 622
imp 623 89
imp 624 89
imp 620 625
imp 626 89
* 287 117
* 409 17
+ 628 629
* 355 5
+ 630 631
* 355 1
+ 319 633
= 632 634
imp 635 89
all 636
imp 637 89
imp 638 89
all 639
imp 640 89
* 287 17
+ 117 642
+ 643 631
+ 132 633
= 644 645
imp 646 89
all 647
imp 648 89
imp 649 89
all 650
imp 651 89
imp 652 89
imp 641 653
imp 654 89
imp 655 89
imp 627 656
imp 657 89
imp 658 89
imp 616 659
imp 660 89
imp 661 89
all 662
imp 663 89
imp 664 89
all 665
imp 666 89
imp 508 667
all 668
all 669
all 670
all 671
= 7 17
imp 673 89
all 674
imp 675 89
imp 205 676
all 677
all 678
= 329 320
imp 680 89
all 681
imp 682 89
* 328 5
+ 684 117
= 685 319
* 328 1
+ 687 17
= 688 319
imp 689 209
imp 686 690
imp 683 691
all 692
all 693
all 694
all 695
all 696
all 697
= 174 233
imp 699 89
all 700
imp 701 89
+ 238 17
= 703 132
imp 704 89
all 705
imp 706 89
imp 707 89
imp 702 708
imp 709 89
= 239 132
imp 711 89
all 712
imp 713 89
imp 714 89
imp 237 715
imp 716 89
imp 717 109
imp 710 718
all 719
all 720
all 721
all 722
imp 275 266
all 724
all 725
all 726
all 727
* 233 132
s 729
= 174 730
imp 731 89
all 732
imp 733 89
* 1 730
+ 735 17
= 319 736
imp 737 89
all 738
imp 739 89
imp 740 89
imp 734 741
imp 742 89
= 7 730
imp 744 89
all 745
imp 746 89
+ 735 5
= 319 748
imp 749 89
all 750
imp 751 89
imp 752 89
imp 747 753
imp 754 89
imp 755 109
imp 743 756
all 757
all 758
all 759
all 760
all 761
= 321 0
imp 763 89
all 764
imp 765 89
= 174 322
imp 767 89
all 768
imp 769 89
= 7 322
imp 771 89
all 772
imp 773 89
imp 774 89
imp 770 775
imp 776 89
* 396 5
+ 411 778
* 396 1
+ 117 780
= 779 781
imp 782 89
all 783
imp 784 89
imp 785 89
all 786
imp 787 89
+ 425 778
+ 17 780
= 789 790
imp 791 89
all 792
imp 793 89
imp 794 89
all 795
imp 796 89
imp 797 89
imp 788 798
imp 799 89
imp 800 89
imp 777 801
imp 802 89
imp 395 803
imp 380 804
imp 364 805
imp 346 806
imp 766 807
all 808
all 809
all 810
all 811
all 812
= 452 290
imp 814 89
all 815
imp 816 89
+ 295 348
= 132 818
imp 819 89
all 820
imp 821 89
imp 822 89
imp 817 823
imp 824 89
= 321 305
imp 826 89
all 827
imp 828 89
+ 310 319
= 17 830
imp 831 89
all 832
imp 833 89
imp 834 89
imp 829 835
imp 836 89
imp 837 89
imp 825 838
imp 839 89
imp 840 89
imp 813 841
imp 842 89
imp 843 89
imp 318 844
imp 845 89
imp 846 89
imp 303 847
imp 848 89
imp 849 89
all 850
imp 851 89
imp 852 89
all 853
imp 854 89
imp 855 89
all 856
imp 857 89
imp 858 89
all 859
imp 860 89
= 5 51
imp 862 197
imp 863 89
imp 861 864
all 865
all 866
all 867
= 288 132
imp 869 89
all 870
imp 871 89
= 321 322
imp 873 89
all 874
imp 875 89
imp 876 444
all 877
all 878
all 879
all 880
all 881
* 453 117
s 883
= 452 884
imp 885 89
all 886
imp 887 89
* 1 884
+ 889 348
= 132 890
imp 891 89
all 892
imp 893 89
imp 894 89
imp 888 895
imp 896 89
* 453 5
s 898
= 321 899
imp 900 89
all 901
imp 902 89
* 1 899
+ 904 319
= 17 905
imp 906 89
all 907
imp 908 89
imp 909 89
imp 903 910
imp 911 89
imp 912 89
imp 897 913
imp 914 89
imp 915 89
imp 882 916
imp 917 89
imp 918 89
imp 318 919
imp 920 89
imp 921 89
imp 303 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 927 89
all 928
imp 929 89
imp 930 89
all 931
imp 932 89
imp 933 89
all 934
imp 935 89
= 174 132
imp 937 89
all 938
imp 939 89
= 7 132
imp 941 89
all 942
imp 943 89
imp 944 89
imp 940 945
imp 946 89
imp 936 947
imp 872 948
all 949
all 950
all 951
all 952
= 25 69
imp 954 89
all 955
imp 956 89
imp 225 957
all 958
all 959
= 70 5
imp 961 89
all 962
imp 963 89
imp 197 113
imp 964 965
all 966
all 967
= 8 0
imp 969 89
all 970
imp 971 89
imp 972 196
all 973
* 117 1
= 975 17
imp 976 89
all 977
imp 978 89
= 975 18
imp 980 89
all 981
imp 982 89
= 975 5
imp 984 89
all 985
imp 986 89
imp 983 987
imp 979 988
all 989
all 990
all 991
imp 983 979
imp 987 993
all 994
all 995
all 996
+ 17 153
+ 0 975
= 998 999
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
all 1004
imp 1005 89
imp 1006 964
all 1007
all 1008
+ 17 132
* 319 5
+ 1010 1011
+ 17 117
* 319 1
+ 1013 1014
= 1012 1015
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
+ 132 1011
+ 117 1014
= 1023 1024
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
imp 1022 1031
all 1032
all 1033
all 1034
all 1035
* 132 5
+ 117 1037
* 132 1
+ 17 1039
= 1038 1040
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
+ 17 1037
+ 117 1039
= 1048 1049
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
imp 1047 1056
all 1057
all 1058
all 1059
imp 1031 1022
all 1061
all 1062
all 1063
all 1064
imp 964 1006
all 1066
all 1067
+ 117 17
+ 1069 1039
= 1038 1070
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1077 987
imp 987 1077
imp 1079 89
imp 1078 1080
imp 1081 89
all 1082
all 1083
all 1084
+ 1013 1
= 1086 5
imp 1087 89
all 1088
imp 1089 89
imp 191 1090
imp 1047 1091
all 1092
all 1093
all 1094
+ 5 117
= 174 1096
imp 1097 89
all 1098
imp 1099 89
imp 1100 113
imp 1047 1101
all 1102
all 1103
all 1104
= 174 117
imp 1106 89
all 1107
imp 1108 89
= 7 117
imp 1110 89
all 1111
imp 1112 89
imp 1113 109
imp 1109 1114
imp 1047 1115
all 1116
all 1117
all 1118
+ 117 1011
+ 17 1014
= 1120 1121
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
all 1126
imp 1127 89
= 1023 1121
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 1128 1135
imp 1031 1136
all 1137
all 1138
all 1139
all 1140
= 329 355
imp 1142 89
all 1143
imp 1144 89
= 347 355
imp 1146 89
all 1147
imp 1148 89
imp 1149 89
imp 1145 1150
imp 1151 89
= 174 355
imp 1153 89
all 1154
imp 1155 89
= 7 355
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
imp 1156 1161
imp 1162 89
* 287 355
* 409 348
+ 1164 1165
* 330 5
+ 1166 1167
* 330 1
+ 319 1169
= 1168 1170
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
* 287 348
+ 355 1178
+ 1179 1167
+ 132 1169
= 1180 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
all 1186
imp 1187 89
imp 1188 89
imp 1177 1189
imp 1190 89
+ 117 1169
= 1168 1192
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
all 1197
imp 1198 89
+ 17 1169
= 1180 1200
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
imp 1199 1208
imp 1209 89
= 117 5
= 17 1
imp 1212 89
imp 1211 1213
imp 1214 89
imp 1210 1215
imp 1191 1216
imp 1163 1217
imp 1152 1218
all 1219
all 1220
all 1221
all 1222
all 1223
all 1224
all 1225
s 330
+ 1227 1
= 1228 564
imp 1229 89
all 1230
imp 1231 89
+ 569 330
= 132 1233
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
imp 1232 1238
imp 1239 89
+ 453 1
= 1241 579
imp 1242 89
all 1243
imp 1244 89
+ 584 355
= 17 1246
imp 1247 89
all 1248
imp 1249 89
imp 1250 89
imp 1245 1251
imp 1252 89
imp 1253 89
imp 1240 1254
imp 1255 89
imp 1256 89
imp 561 1257
imp 1258 89
imp 1259 89
imp 318 1260
imp 1261 89
imp 1262 89
imp 303 1263
imp 1264 89
imp 1265 89
all 1266
imp 1267 89
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
all 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
imp 616 1215
imp 1277 1278
all 1279
all 1280
all 1281
all 1282
all 1283
all 1284
+ 17 975
= 998 1286
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
all 1293
all 1294
* 117 51
* 17 0
* 409 1297
+ 1296 1298
+ 1299 1037
= 1300 1049
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
* 117 0
* 17 51
+ 1308 1309
+ 1310 1037
= 1311 1040
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
imp 1307 1319
imp 1320 89
all 1321
all 1322
all 1323
+ 138 1011
+ 1069 1014
= 1325 1326
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
imp 1031 1333
all 1334
all 1335
all 1336
all 1337
* 348 5
+ 319 1339
* 348 1
+ 132 1341
= 1340 1342
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
+ 117 1339
+ 17 1341
= 1350 1351
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
+ 319 117
+ 1359 1339
+ 138 1341
= 1360 1361
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
imp 1358 1368
imp 1349 1369
all 1370
all 1371
all 1372
all 1373
all 1374
+ 151 1011
* 117 17
+ 1377 1014
= 1376 1378
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
imp 1031 1385
all 1386
all 1387
all 1388
all 1389
* 17 132
+ 1391 1011
* 17 117
+ 1393 1014
= 1392 1394
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
imp 1031 1401
all 1402
all 1403
all 1404
all 1405
* 319 117
+ 1407 1339
+ 151 1341
= 1408 1409
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
imp 1358 1416
imp 1349 1417
all 1418
all 1419
all 1420
all 1421
all 1422
v n11
* 1424 337
v n10
* 1426 330
* 409 1427
+ 1425 1428
* 322 5
+ 1429 1430
* 322 1
+ 319 1432
= 1431 1433
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
all 1438
imp 1439 89
* 1424 330
* 1426 337
+ 1441 1442
+ 1443 1430
+ 132 1432
= 1444 1445
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
imp 1452 89
imp 1440 1453
imp 1454 89
* 287 337
* 409 330
+ 1456 1457
+ 1458 1430
+ 355 1432
= 1459 1460
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
* 287 330
+ 337 1468
+ 1469 1430
+ 348 1432
= 1470 1471
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
imp 1467 1479
imp 1480 89
+ 411 1430
+ 117 1432
= 1482 1483
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
all 1488
imp 1489 89
+ 425 1430
+ 17 1432
= 1491 1492
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
imp 1490 1500
imp 1501 89
* 1424 355
* 1426 348
* 409 1504
+ 1503 1505
+ 1506 1430
= 1507 1483
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
* 1424 348
* 1426 355
+ 1515 1516
+ 1517 1430
= 1518 1492
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
imp 1514 1526
imp 1527 89
imp 1502 1528
imp 1481 1529
imp 1455 1530
all 1531
all 1532
all 1533
all 1534
all 1535
all 1536
all 1537
all 1538
all 1539
all 1540
all 1541
v n18
= 174 1543
imp 1544 89
all 1545
imp 1546 89
= 7 1543
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
imp 1547 1552
imp 1553 89
v n19
* 1555 5
+ 411 1556
* 1555 1
+ 117 1558
= 1557 1559
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
+ 425 1556
+ 17 1558
= 1567 1568
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
imp 1566 1576
imp 1577 89
imp 1578 89
imp 1554 1579
imp 1580 89
imp 395 1581
imp 380 1582
imp 364 1583
imp 346 1584
imp 512 1585
all 1586
all 1587
all 1588
all 1589
all 1590
imp 1591 1257
imp 1592 89
imp 1593 89
imp 318 1594
imp 1595 89
imp 1596 89
imp 303 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
v n17
+ 1612 412
= 321 1613
imp 1614 89
all 1615
imp 1616 89
imp 1617 1585
all 1618
all 1619
all 1620
all 1621
all 1622
+ 322 337
s 1624
* 1625 117
s 1626
= 452 1627
imp 1628 89
all 1629
imp 1630 89
* 1 1627
+ 1632 348
= 132 1633
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
imp 1631 1638
imp 1639 89
* 1625 5
s 1641
= 321 1642
imp 1643 89
all 1644
imp 1645 89
* 1 1642
+ 1647 319
= 17 1648
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
imp 1646 1653
imp 1654 89
imp 1655 89
imp 1640 1656
imp 1657 89
imp 1658 89
imp 1623 1659
imp 1660 89
imp 1661 89
imp 318 1662
imp 1663 89
imp 1664 89
imp 303 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
* 330 319
* 355 132
* 409 1681
+ 1680 1682
* 1426 5
+ 1683 1684
* 1426 1
+ 117 1686
= 1685 1687
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
* 330 132
* 355 319
+ 1695 1696
+ 1697 1684
+ 17 1686
= 1698 1699
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
imp 1694 1707
imp 1708 89
imp 1679 1709
imp 1611 1710
all 1711
all 1712
all 1713
all 1714
all 1715
imp 936 1716
all 1717
all 1718
all 1719
all 1720
* 319 319
+ 1722 1339
* 132 132
* 409 1724
+ 51 1725
+ 1726 1341
= 1723 1727
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
+ 411 1339
+ 117 1341
= 1735 1736
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
+ 425 1339
= 1744 1351
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
imp 1743 1752
imp 1753 89
* 117 117
+ 1755 1339
* 17 17
* 409 1757
+ 51 1758
+ 1759 1341
= 1756 1760
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 1754 1767
imp 1734 1768
all 1769
all 1770
all 1771
all 1772
all 1773
+ 1755 1011
+ 1759 1014
= 1775 1776
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 936 1783
all 1784
all 1785
all 1786
all 1787
= 452 355
imp 1789 89
all 1790
imp 1791 89
= 321 355
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
imp 1792 1797
imp 1798 89
+ 411 1167
= 1800 1192
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
+ 425 1167
= 1808 1200
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
imp 1807 1816
imp 1817 89
= 319 117
= 132 17
imp 1820 89
imp 1819 1821
imp 1822 89
imp 1818 1823
imp 1210 1824
imp 1152 1825
imp 1799 1826
all 1827
all 1828
all 1829
all 1830
all 1831
all 1832
all 1833
= 288 17
imp 1835 89
all 1836
imp 1837 89
= 174 525
imp 1839 89
all 1840
imp 1841 89
= 7 525
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
imp 1842 1847
imp 1848 89
* 1612 5
+ 411 1850
* 1612 1
+ 117 1852
= 1851 1853
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
+ 425 1850
+ 17 1852
= 1861 1862
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
imp 1860 1870
imp 1871 89
imp 1872 89
imp 1849 1873
imp 1874 89
imp 395 1875
imp 380 1876
imp 364 1877
imp 346 1878
imp 512 1879
all 1880
all 1881
all 1882
all 1883
all 1884
imp 1885 1257
imp 1886 89
imp 1887 89
imp 318 1888
imp 1889 89
imp 1890 89
imp 303 1891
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
+ 412 513
= 321 1906
imp 1907 89
all 1908
imp 1909 89
imp 1910 1879
all 1911
all 1912
all 1913
all 1914
all 1915
+ 337 1426
s 1917
* 1918 117
s 1919
= 1228 1920
imp 1921 89
all 1922
imp 1923 89
* 1 1920
+ 1925 330
= 132 1926
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
imp 1924 1931
imp 1932 89
* 1918 5
s 1934
= 1241 1935
imp 1936 89
all 1937
imp 1938 89
* 1 1935
+ 1940 355
= 17 1941
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
imp 1939 1946
imp 1947 89
imp 1948 89
imp 1933 1949
imp 1950 89
imp 1951 89
imp 1916 1952
imp 1953 89
imp 1954 89
imp 318 1955
imp 1956 89
imp 1957 89
imp 303 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
= 321 513
imp 1973 89
all 1974
imp 1975 89
imp 1976 1879
all 1977
all 1978
all 1979
all 1980
all 1981
s 1426
* 1983 117
s 1984
= 452 1985
imp 1986 89
all 1987
imp 1988 89
* 1 1985
+ 1990 348
= 132 1991
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
imp 1989 1996
imp 1997 89
* 1983 5
s 1999
= 321 2000
imp 2001 89
all 2002
imp 2003 89
* 1 2000
+ 2005 319
= 17 2006
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
imp 2004 2011
imp 2012 89
imp 2013 89
imp 1998 2014
imp 2015 89
imp 2016 89
imp 1982 2017
imp 2018 89
imp 2019 89
imp 318 2020
imp 2021 89
imp 2022 89
imp 303 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 2037 864
imp 1972 2038
imp 1905 2039
all 2040
all 2041
all 2042
all 2043
all 2044
imp 1838 2045
all 2046
all 2047
= 288 355
imp 2049 89
all 2050
imp 2051 89
= 288 1985
imp 2053 89
all 2054
imp 2055 89
+ 1990 51
= 132 2057
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
imp 2056 2062
imp 2063 89
= 221 2000
imp 2065 89
all 2066
imp 2067 89
+ 2005 0
= 17 2069
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
imp 2068 2074
imp 2075 89
imp 2076 89
imp 2064 2077
imp 2078 89
imp 2079 89
imp 1982 2080
imp 2081 89
imp 2082 89
imp 318 2083
imp 2084 89
imp 2085 89
imp 303 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
= 452 1920
imp 2101 89
all 2102
imp 2103 89
+ 1925 348
= 132 2105
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
imp 2104 2110
imp 2111 89
= 321 1935
imp 2113 89
all 2114
imp 2115 89
+ 1940 319
= 17 2117
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
imp 2116 2122
imp 2123 89
imp 2124 89
imp 2112 2125
imp 2126 89
imp 2127 89
imp 1916 2128
imp 2129 89
imp 2130 89
imp 318 2131
imp 2132 89
imp 2133 89
imp 303 2134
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
imp 2145 89
all 2146
imp 2147 89
imp 2148 1215
imp 1905 2149
imp 2100 2150
imp 2052 2151
all 2152
all 2153
all 2154
all 2155
all 2156
all 2157
all 2158
imp 2159 89
imp 2048 2160
imp 2161 89
imp 2162 89
imp 1788 2163
imp 2164 89
imp 2165 89
imp 1721 2166
imp 2167 89
hyp
mp 953 2169 2169
mp 1721 2169 2169
mp 1788 2169 2169
mp 2048 2169 2169
mp 2159 2173 2169
intro 2174
mp 2162 2172 2175
intro 2176
mp 2165 2171 2177
intro 2178
mp 2168 2170 2179
intro 2180
intro 2181
+ 319 1167
= 2183 1192
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
* 337 5
+ 348 2191
* 337 1
+ 17 2193
= 2192 2194
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
= 321 330
imp 2202 89
all 2203
imp 2204 89
= 7 330
imp 2206 89
all 2207
imp 2208 89
= 132 1
imp 2209 2210
imp 2205 2211
imp 2201 2212
+ 117 1684
= 2214 1699
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
= 174 337
imp 2222 89
all 2223
imp 2224 89
= 7 337
imp 2226 89
all 2227
imp 2228 89
imp 2229 109
imp 2225 2230
imp 2221 2231
all 2232
spec 1118 348 2169
spec 2233 117 2234
spec 2213 5 2235
refl 5
law 2237
+ 17 2191
+ 132 2193
= 2239 2240
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
* 132 51
* 409 1308
+ 2248 2249
= 2250 1
+ 117 0
add0 117
law 2253
+ 117 1298
+ 132 2249
= 2256 133
= 2249 1
+ 51 51
+ 51 2259
* 2260 0
mul0 2260
law 2262
* 2260 1297
* 2260 1308
* 2260 1
= 2265 2266
mul0 17
law 2268
refl 2264
law 2270
subst 2267 1297 0 2269 2271
* 1 1308
= 2249 2273
= 409 1
+ 2259 51
+ 2259 1
+ 51 221
= 2277 2278
+ 51 5
+ 2280 1
+ 51 8
= 2281 2282
all 2283
spec 23 51 2169
spec 2284 51 2285
spec 2279 51 2286
s 2259
= 1 2276
= 2276 1
+ 2259 0
s 2291
= 2292 198
add0 2259
law 2294
refl 2292
law 2296
subst 2293 2291 2259 2295 2297
addS 2259 0
law 2299
subst 2290 2292 2288 2298 2300
refl 2276
law 2302
subst 2289 2276 2288 2301 2303
= 409 198
= 1 2259
= 2259 1
+ 51 0
s 2308
= 2309 198
add0 51
law 2311
refl 2309
law 2313
subst 2310 2308 51 2312 2314
addS 51 0
law 2316
subst 2307 2309 287 2315 2317
refl 2259
law 2319
subst 2306 2259 287 2318 2320
refl 409
law 2322
subst 2305 287 2259 2321 2323
subst 2275 2288 2276 2304 2324
subst 2275 2276 2260 2287 2325
refl 1298
law 2327
subst 2274 409 2260 2326 2328
subst 2258 2264 2261 2272 2329
subst 2258 2261 0 2263 2330
refl 2255
law 2332
subst 2257 1298 0 2331 2333
+ 1 2249
= 2250 2335
spec 53 117 2169
refl 1299
law 2338
subst 2336 1296 117 2337 2339
subst 2251 2255 2252 2334 2340
subst 2251 2252 117 2254 2341
* 319 51
* 132 0
* 409 2344
+ 2343 2345
+ 2346 1167
= 2347 1192
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
* 319 0
+ 2355 2248
+ 2356 1167
= 2357 1200
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
imp 2354 2365
= 321 525
imp 2367 89
all 2368
imp 2369 89
= 174 1612
imp 2371 89
all 2372
imp 2373 89
= 7 1612
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
imp 2374 2379
imp 2380 89
* 1543 5
+ 411 2382
* 1543 1
+ 117 2384
= 2383 2385
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
+ 425 2382
+ 17 2384
= 2393 2394
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
imp 2392 2402
imp 2403 89
imp 2404 89
imp 2381 2405
imp 2406 89
imp 395 2407
imp 380 2408
imp 364 2409
imp 346 2410
imp 2370 2411
all 2412
all 2413
all 2414
all 2415
all 2416
s 1424
* 2418 117
s 2419
= 288 2420
imp 2421 89
all 2422
imp 2423 89
* 1 2420
+ 2425 51
= 132 2426
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
imp 2424 2431
imp 2432 89
* 2418 5
s 2434
= 221 2435
imp 2436 89
all 2437
imp 2438 89
* 1 2435
+ 2440 0
= 17 2441
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
imp 2439 2446
imp 2447 89
imp 2448 89
imp 2433 2449
imp 2450 89
imp 2451 89
imp 2417 2452
imp 2453 89
imp 2454 89
imp 318 2455
imp 2456 89
imp 2457 89
imp 303 2458
imp 2459 89
imp 2460 89
all 2461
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
+ 513 525
= 321 2473
imp 2474 89
all 2475
imp 2476 89
imp 2477 2411
all 2478
all 2479
all 2480
all 2481
all 2482
+ 1426 1424
s 2484
* 2485 117
s 2486
= 1241 2487
imp 2488 89
all 2489
imp 2490 89
* 1 2487
+ 2492 355
= 132 2493
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
imp 2491 2498
imp 2499 89
* 2485 5
s 2501
= 321 2502
imp 2503 89
all 2504
imp 2505 89
* 1 2502
+ 2507 319
= 17 2508
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
imp 2506 2513
imp 2514 89
imp 2515 89
imp 2500 2516
imp 2517 89
imp 2518 89
imp 2483 2519
imp 2520 89
imp 2521 89
imp 318 2522
imp 2523 89
imp 2524 89
imp 303 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
* 348 51
* 409 2355
+ 2540 2541
+ 2542 2191
= 2543 2240
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
* 348 0
+ 2551 2343
+ 2552 2191
= 2553 2194
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
imp 2550 2561
imp 2562 89
imp 2539 2563
imp 2472 2564
= 321 1612
imp 2566 89
all 2567
imp 2568 89
imp 2569 1585
all 2570
all 2571
all 2572
all 2573
all 2574
* 323 117
s 2576
= 288 2577
imp 2578 89
all 2579
imp 2580 89
* 1 2577
+ 2582 51
= 132 2583
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
imp 2581 2588
imp 2589 89
* 323 5
s 2591
= 221 2592
imp 2593 89
all 2594
imp 2595 89
* 1 2592
+ 2597 0
= 17 2598
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 2596 2603
imp 2604 89
imp 2605 89
imp 2590 2606
imp 2607 89
imp 2608 89
imp 2575 2609
imp 2610 89
imp 2611 89
imp 318 2612
imp 2613 89
imp 2614 89
imp 303 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
+ 525 1612
= 321 2630
imp 2631 89
all 2632
imp 2633 89
imp 2634 1585
all 2635
all 2636
all 2637
all 2638
all 2639
+ 1424 322
s 2641
* 2642 117
s 2643
= 452 2644
imp 2645 89
all 2646
imp 2647 89
* 1 2644
+ 2649 348
= 132 2650
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
imp 2648 2655
imp 2656 89
* 2642 5
s 2658
= 321 2659
imp 2660 89
all 2661
imp 2662 89
* 1 2659
+ 2664 319
= 17 2665
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
imp 2663 2670
imp 2671 89
imp 2672 89
imp 2657 2673
imp 2674 89
imp 2675 89
imp 2640 2676
imp 2677 89
imp 2678 89
imp 318 2679
imp 2680 89
imp 2681 89
imp 303 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
* 355 51
* 409 2551
+ 2697 2698
+ 2699 1684
= 2700 1687
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
* 355 0
+ 2708 2540
+ 2709 1684
= 2710 1699
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
imp 2707 2718
imp 2719 89
imp 2696 2720
imp 2629 2721
all 2722
= 321 1543
imp 2724 89
all 2725
imp 2726 89
= 174 1555
imp 2728 89
all 2729
imp 2730 89
= 7 1555
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
imp 2731 2736
imp 2737 89
v n20
* 2739 5
+ 411 2740
* 2739 1
+ 117 2742
= 2741 2743
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
+ 425 2740
+ 17 2742
= 2751 2752
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
imp 2750 2760
imp 2761 89
imp 2762 89
imp 2738 2763
imp 2764 89
imp 395 2765
imp 380 2766
imp 364 2767
imp 346 2768
imp 2727 2769
all 2770
all 2771
all 2772
all 2773
all 2774
s 396
* 2776 117
s 2777
= 288 2778
imp 2779 89
all 2780
imp 2781 89
* 1 2778
+ 2783 51
= 132 2784
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
imp 2782 2789
imp 2790 89
* 2776 5
s 2792
= 1241 2793
imp 2794 89
all 2795
imp 2796 89
* 1 2793
+ 2798 355
= 17 2799
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
imp 2797 2804
imp 2805 89
imp 2806 89
imp 2791 2807
imp 2808 89
imp 2809 89
imp 2775 2810
imp 2811 89
imp 2812 89
imp 318 2813
imp 2814 89
imp 2815 89
imp 303 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
+ 1612 1543
= 321 2831
imp 2832 89
all 2833
imp 2834 89
imp 2835 2769
all 2836
all 2837
all 2838
all 2839
all 2840
+ 322 396
s 2842
* 2843 117
s 2844
= 452 2845
imp 2846 89
all 2847
imp 2848 89
* 1 2845
+ 2850 348
= 132 2851
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 2849 2856
imp 2857 89
* 2843 5
s 2859
= 321 2860
imp 2861 89
all 2862
imp 2863 89
* 1 2860
+ 2865 319
= 17 2866
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
imp 2864 2871
imp 2872 89
imp 2873 89
imp 2858 2874
imp 2875 89
imp 2876 89
imp 2841 2877
imp 2878 89
imp 2879 89
imp 318 2880
imp 2881 89
imp 2882 89
imp 303 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
all 2889
imp 2890 89
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
* 330 51
+ 2898 1682
* 1424 5
+ 2899 2900
* 1424 1
+ 117 2902
= 2901 2903
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
+ 1695 2697
+ 2911 2900
+ 17 2902
= 2912 2913
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
imp 2910 2921
imp 2922 89
imp 2897 2923
imp 2830 2924
all 2925
all 2926
= 321 1555
imp 2928 89
all 2929
imp 2930 89
= 174 2739
imp 2932 89
all 2933
imp 2934 89
= 7 2739
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
imp 2935 2940
imp 2941 89
v n21
* 2943 5
+ 411 2944
* 2943 1
+ 117 2946
= 2945 2947
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
+ 425 2944
+ 17 2946
= 2955 2956
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
imp 2954 2964
imp 2965 89
imp 2966 89
imp 2942 2967
imp 2968 89
imp 395 2969
imp 380 2970
imp 364 2971
imp 346 2972
imp 2931 2973
all 2974
all 2975
all 2976
all 2977
all 2978
s 412
* 2980 117
s 2981
= 1228 2982
imp 2983 89
all 2984
imp 2985 89
* 1 2982
+ 2987 330
= 132 2988
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
imp 2986 2993
imp 2994 89
* 2980 5
s 2996
= 1241 2997
imp 2998 89
all 2999
imp 3000 89
* 1 2997
+ 3002 355
= 17 3003
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
imp 3001 3008
imp 3009 89
imp 3010 89
imp 2995 3011
imp 3012 89
imp 3013 89
imp 2979 3014
imp 3015 89
imp 3016 89
imp 318 3017
imp 3018 89
imp 3019 89
imp 303 3020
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
imp 3031 89
all 3032
imp 3033 89
+ 1543 1555
= 321 3035
imp 3036 89
all 3037
imp 3038 89
imp 3039 2973
all 3040
all 3041
all 3042
all 3043
all 3044
+ 396 412
s 3046
* 3047 117
s 3048
= 452 3049
imp 3050 89
all 3051
imp 3052 89
* 1 3049
+ 3054 348
= 132 3055
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
imp 3053 3060
imp 3061 89
* 3047 5
s 3063
= 321 3064
imp 3065 89
all 3066
imp 3067 89
* 1 3064
+ 3069 319
= 17 3070
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
imp 3068 3075
imp 3076 89
imp 3077 89
imp 3062 3078
imp 3079 89
imp 3080 89
imp 3045 3081
imp 3082 89
imp 3083 89
imp 318 3084
imp 3085 89
imp 3086 89
imp 303 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
* 337 319
* 409 1695
+ 3102 3103
+ 3104 1430
= 3105 1483
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
* 337 132
+ 3113 1680
+ 3114 1430
= 3115 1492
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
imp 3112 3123
imp 3124 89
imp 3101 3125
imp 3034 3126
all 3127
all 3128
all 3129
= 174 2943
imp 3131 89
all 3132
imp 3133 89
= 7 2943
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
imp 3134 3139
imp 3140 89
v n22
* 3142 5
+ 411 3143
* 3142 1
+ 117 3145
= 3144 3146
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
+ 425 3143
+ 17 3145
= 3154 3155
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
imp 3153 3163
imp 3164 89
imp 3165 89
imp 3141 3166
imp 3167 89
imp 395 3168
imp 380 3169
imp 364 3170
imp 346 3171
imp 512 3172
all 3173
all 3174
all 3175
all 3176
all 3177
imp 3178 1257
imp 3179 89
imp 3180 89
imp 318 3181
imp 3182 89
imp 3183 89
imp 303 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
+ 1555 412
= 321 3199
imp 3200 89
all 3201
imp 3202 89
imp 3203 3172
all 3204
all 3205
all 3206
all 3207
all 3208
+ 412 337
s 3210
* 3211 117
s 3212
= 452 3213
imp 3214 89
all 3215
imp 3216 89
* 1 3213
+ 3218 348
= 132 3219
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
imp 3217 3224
imp 3225 89
* 3211 5
s 3227
= 321 3228
imp 3229 89
all 3230
imp 3231 89
* 1 3228
+ 3233 319
= 17 3234
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
imp 3232 3239
imp 3240 89
imp 3241 89
imp 3226 3242
imp 3243 89
imp 3244 89
imp 3209 3245
imp 3246 89
imp 3247 89
imp 318 3248
imp 3249 89
imp 3250 89
imp 303 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
* 1426 319
* 409 3113
+ 3266 3267
+ 3268 778
= 3269 781
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
* 1426 132
+ 3277 3102
+ 3278 778
= 3279 790
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
imp 3276 3287
imp 3288 89
imp 3265 3289
imp 3198 3290
all 3291
all 3292
all 3293
all 3294
imp 1976 2411
all 3296
all 3297
all 3298
all 3299
all 3300
+ 562 1
= 3302 1985
imp 3303 89
all 3304
imp 3305 89
+ 1990 337
= 132 3307
imp 3308 89
all 3309
imp 3310 89
imp 3311 89
imp 3306 3312
imp 3313 89
imp 3314 2014
imp 3315 89
imp 3316 89
imp 3301 3317
imp 3318 89
imp 3319 89
imp 318 3320
imp 3321 89
imp 3322 89
imp 303 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
= 174 3142
imp 3338 89
all 3339
imp 3340 89
= 7 3142
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
imp 3341 3346
imp 3347 89
v n23
* 3349 5
+ 411 3350
* 3349 1
+ 117 3352
= 3351 3353
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
+ 425 3350
+ 17 3352
= 3361 3362
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
imp 3360 3370
imp 3371 89
imp 3372 89
imp 3348 3373
imp 3374 89
imp 395 3375
imp 380 3376
imp 364 3377
imp 346 3378
imp 512 3379
all 3380
all 3381
all 3382
all 3383
all 3384
imp 3385 1257
imp 3386 89
imp 3387 89
imp 318 3388
imp 3389 89
imp 3390 89
imp 303 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
+ 2739 412
= 321 3406
imp 3407 89
all 3408
imp 3409 89
imp 3410 3379
all 3411
all 3412
all 3413
all 3414
all 3415
+ 513 337
s 3417
* 3418 117
s 3419
= 452 3420
imp 3421 89
all 3422
imp 3423 89
* 1 3420
+ 3425 348
= 132 3426
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
imp 3424 3431
imp 3432 89
* 3418 5
s 3434
= 321 3435
imp 3436 89
all 3437
imp 3438 89
* 1 3435
+ 3440 319
= 17 3441
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
imp 3439 3446
imp 3447 89
imp 3448 89
imp 3433 3449
imp 3450 89
imp 3451 89
imp 3416 3452
imp 3453 89
imp 3454 89
imp 318 3455
imp 3456 89
imp 3457 89
imp 303 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
* 1424 319
+ 3473 1682
+ 3474 413
= 3475 416
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
* 1424 132
+ 3483 1696
+ 3484 413
= 3485 427
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
imp 3482 3493
imp 3494 89
imp 3472 3495
imp 3405 3496
all 3497
all 3498
all 3499
all 3500
all 3501
imp 3337 3502
imp 2370 1585
all 3504
all 3505
all 3506
all 3507
all 3508
= 452 2420
imp 3510 89
all 3511
imp 3512 89
+ 2425 348
= 132 3514
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
imp 3513 3519
imp 3520 89
= 321 2435
imp 3522 89
all 3523
imp 3524 89
+ 2440 319
= 17 3526
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
imp 3525 3531
imp 3532 89
imp 3533 89
imp 3521 3534
imp 3535 89
imp 3536 89
imp 3509 3537
imp 3538 89
imp 3539 89
imp 318 3540
imp 3541 89
imp 3542 89
imp 303 3543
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
imp 3554 89
all 3555
imp 3556 89
= 174 3349
imp 3558 89
all 3559
imp 3560 89
= 7 3349
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
imp 3561 3566
imp 3567 89
v n24
* 3569 5
+ 411 3570
* 3569 1
+ 117 3572
= 3571 3573
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
+ 425 3570
+ 17 3572
= 3581 3582
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
imp 3580 3590
imp 3591 89
imp 3592 89
imp 3568 3593
imp 3594 89
imp 395 3595
imp 380 3596
imp 364 3597
imp 346 3598
imp 512 3599
all 3600
all 3601
all 3602
all 3603
all 3604
imp 3605 1257
imp 3606 89
imp 3607 89
imp 318 3608
imp 3609 89
imp 3610 89
imp 303 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
+ 2943 412
= 321 3626
imp 3627 89
all 3628
imp 3629 89
imp 3630 3599
all 3631
all 3632
all 3633
all 3634
all 3635
+ 525 337
s 3637
* 3638 117
s 3639
= 452 3640
imp 3641 89
all 3642
imp 3643 89
* 1 3640
+ 3645 348
= 132 3646
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
imp 3644 3651
imp 3652 89
* 3638 5
s 3654
= 321 3655
imp 3656 89
all 3657
imp 3658 89
* 1 3655
+ 3660 319
= 17 3661
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
imp 3659 3666
imp 3667 89
imp 3668 89
imp 3653 3669
imp 3670 89
imp 3671 89
imp 3636 3672
imp 3673 89
imp 3674 89
imp 318 3675
imp 3676 89
imp 3677 89
imp 303 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
* 513 5
+ 1683 3693
* 513 1
+ 117 3695
= 3694 3696
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
+ 1697 3693
+ 17 3695
= 3704 3705
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
imp 3703 3713
imp 3714 89
imp 3692 3715
imp 3625 3716
all 3717
all 3718
all 3719
all 3720
all 3721
imp 3557 3722
all 3723
imp 876 2769
all 3725
all 3726
all 3727
all 3728
all 3729
imp 3730 916
imp 3731 89
imp 3732 89
imp 318 3733
imp 3734 89
imp 3735 89
imp 303 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
= 174 3569
imp 3751 89
all 3752
imp 3753 89
= 7 3569
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 3754 3759
imp 3760 89
v n25
* 3762 5
+ 411 3763
* 3762 1
+ 117 3765
= 3764 3766
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
+ 425 3763
+ 17 3765
= 3774 3775
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
imp 3773 3783
imp 3784 89
imp 3785 89
imp 3761 3786
imp 3787 89
imp 395 3788
imp 380 3789
imp 364 3790
imp 346 3791
imp 512 3792
all 3793
all 3794
all 3795
all 3796
all 3797
imp 3798 1257
imp 3799 89
imp 3800 89
imp 318 3801
imp 3802 89
imp 3803 89
imp 303 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 1617 3792
all 3819
all 3820
all 3821
all 3822
all 3823
imp 3824 1659
imp 3825 89
imp 3826 89
imp 318 3827
imp 3828 89
imp 3829 89
imp 303 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
+ 1683 526
= 3845 529
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
+ 1697 526
= 3853 538
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
imp 3852 3861
imp 3862 89
imp 3844 3863
imp 3818 3864
all 3865
all 3866
all 3867
all 3868
all 3869
imp 3750 3870
all 3871
all 3872
spec 1720 348 2169
spec 3873 132 3874
spec 3724 117 3875
spec 3503 17 3876
mp 1905 3877 2169
spec 3295 319 3878
spec 3130 51 3879
spec 2927 0 3880
spec 2723 5 3881
spec 2565 1 3882
mp 2100 3883 2169
mp 2148 3884 2169
mp 2354 2169 2169
intro 3886
intro 3887
mp 2366 3885 3888
intro 3889
dne 3890
subst 2247 1299 117 2342 3891
subst 2201 5 5 2238 3892
mp 2190 2236 3893
= 288 330
imp 3895 89
all 3896
imp 3897 89
imp 2209 89
imp 2205 3899
imp 3900 89
imp 3337 3901
imp 3898 3902
= 288 337
imp 3904 89
all 3905
imp 3906 89
imp 2229 89
imp 2225 3908
imp 3909 89
imp 3557 3910
imp 3907 3911
all 3912
= 288 1426
imp 3914 89
all 3915
imp 3916 89
= 174 1426
imp 3918 89
all 3919
imp 3920 89
= 7 1426
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
imp 3921 3926
imp 3927 89
imp 3750 3928
imp 3917 3929
all 3930
all 3931
spec 952 348 2169
spec 3932 132 3933
spec 3913 117 3934
spec 3903 17 3935
mp 2052 3936 2169
mp 1905 3937 2169
mp 1145 2169 2169
intro 3939
intro 3940
mp 1151 3938 3941
intro 3942
dne 3943
mp 1145 3894 3944
= 347 330
imp 3946 89
all 3947
imp 3948 89
imp 3949 3899
imp 3950 89
imp 2539 3951
imp 3898 3952
imp 2696 3910
imp 3907 3954
all 3955
+ 132 319
spec 3932 3957 3933
spec 3956 5 3958
spec 3953 1 3959
mp 2052 3960 2169
mp 2148 3961 2169
mp 1156 2169 2169
intro 3963
intro 3964
mp 1162 3962 3965
intro 3966
dne 3967
mp 1156 3945 3968
mp 1211 2169 3969
+ 132 1167
= 3971 1200
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
+ 319 2191
= 3979 2194
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
= 329 330
imp 3987 89
all 3988
imp 3989 89
= 117 1
imp 2209 3991
imp 3990 3992
imp 3986 3993
spec 2233 17 2234
spec 3994 1 3995
refl 1
law 3997
+ 117 2193
= 2239 3999
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
+ 2344 1296
= 4007 1
+ 0 17
spec 3 17 2169
+ 0 1309
+ 0 1296
= 4012 2
spec 53 17 2169
refl 4011
law 4015
subst 4013 1309 17 4014 4016
+ 1 1296
= 4007 4018
mul0 117
law 4020
refl 1310
law 4022
subst 4019 1308 0 4021 4023
subst 4008 4011 4009 4017 4024
subst 4008 4009 17 4010 4025
mp 2364 2169 2169
intro 4027
intro 4028
mp 2366 3885 4029
intro 4030
dne 4031
subst 4006 1310 17 4026 4032
subst 3986 1 1 3998 4033
mp 3978 3996 4034
mp 1149 2169 2169
intro 4036
intro 4037
mp 1151 3938 4038
intro 4039
dne 4040
mp 1149 4035 4041
mp 1160 2169 2169
intro 4043
intro 4044
mp 1162 3962 4045
intro 4046
dne 4047
mp 1160 4042 4048
mp 1212 3970 4049
intro 4050
intro 4051
intro 4052
intro 4053
intro 4054
gen 4055
gen 4056
gen 4057
gen 4058
gen 4059
gen 4060
gen 4061
mp 2159 2182 4062
intro 4063
= 321 2980
imp 4065 89
all 4066
imp 4067 89
imp 4068 1879
all 4069
all 4070
all 4071
all 4072
all 4073
s 562
* 4075 117
s 4076
= 1228 4077
imp 4078 89
all 4079
imp 4080 89
* 1 4077
+ 4082 330
= 132 4083
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
imp 4081 4088
imp 4089 89
* 4075 5
s 4091
= 1241 4092
imp 4093 89
all 4094
imp 4095 89
* 1 4092
+ 4097 355
= 17 4098
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
imp 4096 4103
imp 4104 89
imp 4105 89
imp 4090 4106
imp 4107 89
imp 4108 89
imp 4074 4109
imp 4110 89
imp 4111 89
imp 318 4112
imp 4113 89
imp 4114 89
imp 303 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
+ 2980 513
= 321 4130
imp 4131 89
all 4132
imp 4133 89
imp 4134 1879
all 4135
all 4136
all 4137
all 4138
all 4139
+ 562 1426
s 4141
* 4142 117
s 4143
= 1228 4144
imp 4145 89
all 4146
imp 4147 89
* 1 4144
+ 4149 330
= 132 4150
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
imp 4148 4155
imp 4156 89
* 4142 5
s 4158
= 1241 4159
imp 4160 89
all 4161
imp 4162 89
* 1 4159
+ 4164 355
= 17 4165
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
imp 4163 4170
imp 4171 89
imp 4172 89
imp 4157 4173
imp 4174 89
imp 4175 89
imp 4140 4176
imp 4177 89
imp 4178 89
imp 318 4179
imp 4180 89
imp 4181 89
imp 303 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
imp 4196 2038
imp 4129 4197
all 4198
all 4199
all 4200
all 4201
imp 2044 4202
all 4203
imp 766 555
all 4205
all 4206
all 4207
all 4208
all 4209
= 1228 290
imp 4211 89
all 4212
imp 4213 89
+ 295 330
= 132 4215
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
imp 4214 4220
imp 4221 89
= 1241 305
imp 4223 89
all 4224
imp 4225 89
+ 310 355
= 17 4227
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
imp 4226 4232
imp 4233 89
imp 4234 89
imp 4222 4235
imp 4236 89
imp 4237 89
imp 4210 4238
imp 4239 89
imp 4240 89
imp 318 4241
imp 4242 89
imp 4243 89
imp 303 4244
imp 4245 89
imp 4246 89
all 4247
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
+ 0 412
= 321 4259
imp 4260 89
all 4261
imp 4262 89
imp 4263 555
all 4264
all 4265
all 4266
all 4267
all 4268
+ 0 337
s 4270
* 4271 117
s 4272
= 1228 4273
imp 4274 89
all 4275
imp 4276 89
* 1 4273
+ 4278 330
= 132 4279
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
imp 4277 4284
imp 4285 89
* 4271 5
s 4287
= 1241 4288
imp 4289 89
all 4290
imp 4291 89
* 1 4288
+ 4293 355
= 17 4294
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
imp 4292 4299
imp 4300 89
imp 4301 89
imp 4286 4302
imp 4303 89
imp 4304 89
imp 4269 4305
imp 4306 89
imp 4307 89
imp 318 4308
imp 4309 89
imp 4310 89
imp 303 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
imp 616 864
imp 4325 4326
imp 4258 4327
all 4328
all 4329
all 4330
all 4331
ind 2044
= 117 51
= 17 0
imp 4335 89
imp 4334 4336
imp 766 1879
all 4338
all 4339
all 4340
all 4341
all 4342
= 3302 290
imp 4344 89
all 4345
imp 4346 89
+ 295 337
= 132 4348
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
imp 4347 4353
imp 4354 89
imp 4355 838
imp 4356 89
imp 4357 89
imp 4343 4358
imp 4359 89
imp 4360 89
imp 318 4361
imp 4362 89
imp 4363 89
imp 303 4364
imp 4365 89
imp 4366 89
all 4367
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
= 132 51
imp 4379 197
imp 4380 89
imp 4378 4381
imp 766 2411
all 4383
all 4384
all 4385
all 4386
all 4387
imp 4388 841
imp 4389 89
imp 4390 89
imp 318 4391
imp 4392 89
imp 4393 89
imp 303 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
all 4406
imp 4407 89
imp 4408 864
all 4409
spec 867 319 2169
spec 4410 117 4411
spec 4382 17 4412
mp 4258 4413 2169
mp 4334 2169 2169
intro 4415
intro 4416
mp 4337 4414 4417
intro 4418
dne 4419
= 5 117
= 1 17
imp 4422 89
imp 4421 4423
= 1241 1985
imp 4425 89
all 4426
imp 4427 89
+ 1990 355
= 132 4429
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
imp 4428 4434
imp 4435 89
= 452 2000
imp 4437 89
all 4438
imp 4439 89
+ 2005 348
= 17 4441
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
imp 4440 4446
imp 4447 89
imp 4448 89
imp 4436 4449
imp 4450 89
imp 4451 89
imp 1982 4452
imp 4453 89
imp 4454 89
imp 318 4455
imp 4456 89
imp 4457 89
imp 303 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 1982 3317
imp 4473 89
imp 4474 89
imp 318 4475
imp 4476 89
imp 4477 89
imp 303 4478
imp 4479 89
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
= 17 132
imp 4493 192
imp 4494 89
imp 4492 4495
imp 4472 4496
= 1228 2420
imp 4498 89
all 4499
imp 4500 89
+ 2425 330
= 132 4502
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
imp 4501 4507
imp 4508 89
= 1241 2435
imp 4510 89
all 4511
imp 4512 89
+ 2440 355
= 17 4514
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
imp 4513 4519
imp 4520 89
imp 4521 89
imp 4509 4522
imp 4523 89
imp 4524 89
imp 2417 4525
imp 4526 89
imp 4527 89
imp 318 4528
imp 4529 89
imp 4530 89
imp 303 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 2417 3537
imp 4546 89
imp 4547 89
imp 318 4548
imp 4549 89
imp 4550 89
imp 303 4551
imp 4552 89
imp 4553 89
all 4554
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
imp 4565 1215
imp 4545 4566
all 4567
= 3302 2577
imp 4569 89
all 4570
imp 4571 89
+ 2582 337
= 132 4573
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
imp 4572 4578
imp 4579 89
= 1241 2592
imp 4581 89
all 4582
imp 4583 89
+ 2597 355
= 17 4585
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
imp 4584 4590
imp 4591 89
imp 4592 89
imp 4580 4593
imp 4594 89
imp 4595 89
imp 2575 4596
imp 4597 89
imp 4598 89
imp 318 4599
imp 4600 89
imp 4601 89
imp 303 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
= 452 2577
imp 4617 89
all 4618
imp 4619 89
+ 2582 348
= 132 4621
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
imp 4620 4626
imp 4627 89
= 321 2592
imp 4629 89
all 4630
imp 4631 89
+ 2597 319
= 17 4633
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
imp 4632 4638
imp 4639 89
imp 4640 89
imp 4628 4641
imp 4642 89
imp 4643 89
imp 2575 4644
imp 4645 89
imp 4646 89
imp 318 4647
imp 4648 89
imp 4649 89
imp 303 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
all 4662
imp 4663 89
= 132 5
imp 4665 1213
imp 4666 89
imp 4664 4667
imp 4616 4668
all 4669
all 4670
= 1228 2778
imp 4672 89
all 4673
imp 4674 89
+ 2783 330
= 132 4676
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
imp 4675 4681
imp 4682 89
imp 4683 2807
imp 4684 89
imp 4685 89
imp 2775 4686
imp 4687 89
imp 4688 89
imp 318 4689
imp 4690 89
imp 4691 89
imp 303 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
= 452 2778
imp 4707 89
all 4708
imp 4709 89
+ 2783 348
= 132 4711
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
imp 4710 4716
imp 4717 89
= 321 2793
imp 4719 89
all 4720
imp 4721 89
+ 2798 319
= 17 4723
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
imp 4722 4728
imp 4729 89
imp 4730 89
imp 4718 4731
imp 4732 89
imp 4733 89
imp 2775 4734
imp 4735 89
imp 4736 89
imp 318 4737
imp 4738 89
imp 4739 89
imp 303 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 4754 1215
imp 4706 4755
all 4756
all 4757
all 4758
imp 512 2973
all 4760
all 4761
all 4762
all 4763
all 4764
imp 4765 1257
imp 4766 89
imp 4767 89
imp 318 4768
imp 4769 89
imp 4770 89
imp 303 4771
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
imp 4765 596
imp 4786 89
imp 4787 89
imp 318 4788
imp 4789 89
imp 4790 89
imp 303 4791
imp 4792 89
imp 4793 89
all 4794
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
imp 4805 1215
imp 4785 4806
all 4807
all 4808
all 4809
all 4810
spec 1284 319 2169
spec 4811 132 4812
spec 4759 5 4813
spec 4671 1 4814
spec 4568 117 4815
spec 4497 17 4816
mp 616 4817 2169
= 321 1426
imp 4819 89
all 4820
imp 4821 89
imp 4822 1879
all 4823
all 4824
all 4825
all 4826
all 4827
* 320 117
s 4829
= 3302 4830
imp 4831 89
all 4832
imp 4833 89
* 1 4830
+ 4835 337
= 132 4836
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
imp 4834 4841
imp 4842 89
* 320 5
s 4844
= 1228 4845
imp 4846 89
all 4847
imp 4848 89
* 1 4845
+ 4850 330
= 17 4851
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
imp 4849 4856
imp 4857 89
imp 4858 89
imp 4843 4859
imp 4860 89
imp 4861 89
imp 4828 4862
imp 4863 89
imp 4864 89
imp 318 4865
imp 4866 89
imp 4867 89
imp 303 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
+ 0 132
spec 3 132 2169
subst 4882 4883 132 4884 2169
mp 1277 4818 4885
mp 4421 2169 2169
intro 4887
intro 4888
mp 4424 4886 4889
intro 4890
dne 4891
subst 1212 117 51 4420 4892
mp 862 2169 4893
mp 4335 2169 2169
intro 4895
intro 4896
mp 4337 4414 4897
intro 4898
dne 4899
mp 4422 2169 2169
intro 4901
intro 4902
mp 4424 4886 4903
intro 4904
dne 4905
subst 109 17 0 4900 4906
mp 196 4894 4907
intro 4908
intro 4909
intro 4910
intro 4911
gen 4912
gen 4913
gen 4914
gen 4915
mp 4332 4333 4916
= 452 337
imp 4918 89
all 4919
imp 4920 89
= 321 337
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
imp 4921 4926
imp 4927 89
+ 630 1684
+ 355 1686
= 4929 4930
imp 4931 89
all 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
+ 643 1684
+ 348 1686
= 4938 4939
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
imp 4937 4947
imp 4948 89
imp 4949 89
imp 4928 4950
imp 4951 89
imp 4952 89
imp 3557 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
all 4959
s 513
= 321 4961
imp 4962 89
all 4963
imp 4964 89
imp 4965 2411
all 4966
all 4967
all 4968
all 4969
all 4970
s 1983
* 4972 117
s 4973
= 3302 4974
imp 4975 89
all 4976
imp 4977 89
* 1 4974
+ 4979 337
= 132 4980
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
imp 4978 4985
imp 4986 89
* 4972 5
s 4988
= 321 4989
imp 4990 89
all 4991
imp 4992 89
* 1 4989
+ 4994 319
= 17 4995
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
imp 4993 5000
imp 5001 89
imp 5002 89
imp 4987 5003
imp 5004 89
imp 5005 89
imp 4971 5006
imp 5007 89
imp 5008 89
imp 318 5009
imp 5010 89
imp 5011 89
imp 303 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
imp 2569 2769
all 5027
all 5028
all 5029
all 5030
all 5031
imp 5032 4644
imp 5033 89
imp 5034 89
imp 318 5035
imp 5036 89
imp 5037 89
imp 303 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
= 1241 1426
imp 5053 89
all 5054
imp 5055 89
= 347 1426
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
imp 5056 5061
imp 5062 89
+ 630 2900
+ 330 2902
= 5064 5065
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
+ 643 2900
+ 132 2902
= 5073 5074
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
imp 5081 89
imp 5072 5082
imp 5083 89
imp 5084 89
imp 5063 5085
imp 5086 89
imp 5087 89
imp 5052 5088
imp 5089 89
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
all 5094
imp 5095 89
imp 5026 5096
s 525
= 321 5098
imp 5099 89
all 5100
imp 5101 89
imp 5102 1585
all 5103
all 5104
all 5105
all 5106
all 5107
s 2418
* 5109 117
s 5110
= 452 5111
imp 5112 89
all 5113
imp 5114 89
* 1 5111
+ 5116 348
= 132 5117
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
imp 5115 5122
imp 5123 89
* 5109 5
s 5125
= 321 5126
imp 5127 89
all 5128
imp 5129 89
* 1 5126
+ 5131 319
= 17 5132
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
imp 5130 5137
imp 5138 89
imp 5139 89
imp 5124 5140
imp 5141 89
imp 5142 89
imp 5108 5143
imp 5144 89
imp 5145 89
imp 318 5146
imp 5147 89
imp 5148 89
imp 303 5149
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
imp 2727 2973
all 5164
all 5165
all 5166
all 5167
all 5168
imp 5169 4734
imp 5170 89
imp 5171 89
imp 318 5172
imp 5173 89
imp 5174 89
imp 303 5175
imp 5176 89
imp 5177 89
all 5178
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
= 329 1424
imp 5190 89
all 5191
imp 5192 89
= 347 1424
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
imp 5193 5198
imp 5199 89
+ 630 1430
= 5201 1433
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
+ 643 1430
= 5209 1445
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
imp 5216 89
imp 5208 5217
imp 5218 89
imp 5219 89
imp 5200 5220
imp 5221 89
imp 5222 89
imp 5189 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 5163 5231
all 5232
imp 327 2769
all 5234
all 5235
all 5236
all 5237
all 5238
imp 5239 488
imp 5240 89
imp 5241 89
imp 318 5242
imp 5243 89
imp 5244 89
imp 303 5245
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
all 5257
imp 5258 89
imp 3178 596
imp 5260 89
imp 5261 89
imp 318 5262
imp 5263 89
imp 5264 89
imp 303 5265
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
= 329 322
imp 5280 89
all 5281
imp 5282 89
= 347 322
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
imp 5283 5288
imp 5289 89
+ 630 778
+ 319 780
= 5291 5292
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
+ 643 778
+ 132 780
= 5300 5301
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
imp 5299 5309
imp 5310 89
imp 5311 89
imp 5290 5312
imp 5313 89
imp 5314 89
imp 5279 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
imp 5259 5323
all 5324
all 5325
spec 671 348 2169
spec 5326 132 5327
spec 5233 117 5328
spec 5097 17 5329
mp 4129 5330 2169
= 17 51
= 5 0
imp 5333 89
imp 5332 5334
imp 5335 89
imp 4337 89
= 1228 1424
imp 5338 89
all 5339
imp 5340 89
= 1241 1424
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
imp 5341 5346
imp 5347 89
+ 337 1432
= 5201 5349
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
+ 330 1432
= 5209 5357
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
imp 5356 5365
imp 5366 89
imp 5367 89
imp 5348 5368
imp 5369 89
imp 5370 89
imp 3101 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
s 2630
= 321 5379
imp 5380 89
all 5381
imp 5382 89
imp 5383 1585
all 5384
all 5385
all 5386
all 5387
all 5388
+ 1983 1
s 2642
* 5391 117
s 5392
= 5390 5393
imp 5394 89
all 5395
imp 5396 89
* 1 5393
+ 5398 1426
= 132 5399
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
imp 5397 5404
imp 5405 89
* 5391 5
s 5407
= 3302 5408
imp 5409 89
all 5410
imp 5411 89
* 1 5408
+ 5413 337
= 17 5414
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
imp 5412 5419
imp 5420 89
imp 5421 89
imp 5406 5422
imp 5423 89
imp 5424 89
imp 5389 5425
imp 5426 89
imp 5427 89
imp 318 5428
imp 5429 89
imp 5430 89
imp 303 5431
imp 5432 89
imp 5433 89
all 5434
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
s 2831
= 321 5446
imp 5447 89
all 5448
imp 5449 89
imp 5450 2769
all 5451
all 5452
all 5453
all 5454
all 5455
+ 2418 1
s 2843
* 5458 117
s 5459
= 5457 5460
imp 5461 89
all 5462
imp 5463 89
* 1 5460
+ 5465 1424
= 132 5466
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
imp 5464 5471
imp 5472 89
* 5458 5
s 5474
= 321 5475
imp 5476 89
all 5477
imp 5478 89
* 1 5475
+ 5480 319
= 17 5481
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
imp 5479 5486
imp 5487 89
imp 5488 89
imp 5473 5489
imp 5490 89
imp 5491 89
imp 5456 5492
imp 5493 89
imp 5494 89
imp 318 5495
imp 5496 89
imp 5497 89
imp 303 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
all 5510
imp 5511 89
+ 1555 2739
= 321 5513
imp 5514 89
all 5515
imp 5516 89
imp 5517 3172
all 5518
all 5519
all 5520
all 5521
all 5522
s 1906
* 5524 117
s 5525
= 452 5526
imp 5527 89
all 5528
imp 5529 89
* 1 5526
+ 5531 348
= 132 5532
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
imp 5530 5537
imp 5538 89
* 5524 5
s 5540
= 321 5541
imp 5542 89
all 5543
imp 5544 89
* 1 5541
+ 5546 319
= 17 5547
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
imp 5545 5552
imp 5553 89
imp 5554 89
imp 5539 5555
imp 5556 89
imp 5557 89
imp 5523 5558
imp 5559 89
imp 5560 89
imp 318 5561
imp 5562 89
imp 5563 89
imp 303 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
all 5576
imp 5577 89
= 3302 322
imp 5579 89
all 5580
imp 5581 89
imp 5582 5288
imp 5583 89
+ 1426 780
= 5291 5585
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
imp 5592 5309
imp 5593 89
imp 5594 89
imp 5584 5595
imp 5596 89
imp 5597 89
imp 5578 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
all 5604
imp 5605 89
imp 5512 5606
s 3035
= 321 5608
imp 5609 89
all 5610
imp 5611 89
imp 5612 2973
all 5613
all 5614
all 5615
all 5616
all 5617
s 3047
* 5619 117
s 5620
= 452 5621
imp 5622 89
all 5623
imp 5624 89
* 1 5621
+ 5626 348
= 132 5627
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
imp 5625 5632
imp 5633 89
* 5619 5
s 5635
= 321 5636
imp 5637 89
all 5638
imp 5639 89
* 1 5636
+ 5641 319
= 17 5642
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
imp 5640 5647
imp 5648 89
imp 5649 89
imp 5634 5650
imp 5651 89
imp 5652 89
imp 5618 5653
imp 5654 89
imp 5655 89
imp 318 5656
imp 5657 89
imp 5658 89
imp 303 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
imp 5670 89
all 5671
imp 5672 89
+ 2739 2943
= 321 5674
imp 5675 89
all 5676
imp 5677 89
imp 5678 3379
all 5679
all 5680
all 5681
all 5682
all 5683
s 2473
* 5685 117
s 5686
= 452 5687
imp 5688 89
all 5689
imp 5690 89
* 1 5687
+ 5692 348
= 132 5693
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
imp 5691 5698
imp 5699 89
* 5685 5
s 5701
= 321 5702
imp 5703 89
all 5704
imp 5705 89
* 1 5702
+ 5707 319
= 17 5708
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
imp 5706 5713
imp 5714 89
imp 5715 89
imp 5700 5716
imp 5717 89
imp 5718 89
imp 5684 5719
imp 5720 89
imp 5721 89
imp 318 5722
imp 5723 89
imp 5724 89
imp 303 5725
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
imp 5736 89
all 5737
imp 5738 89
= 329 396
imp 5740 89
all 5741
imp 5742 89
= 347 396
imp 5744 89
all 5745
imp 5746 89
imp 5747 89
imp 5743 5748
imp 5749 89
+ 630 413
+ 319 415
= 5751 5752
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
+ 643 413
+ 132 415
= 5760 5761
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
imp 5759 5769
imp 5770 89
imp 5771 89
imp 5750 5772
imp 5773 89
imp 5774 89
imp 5739 5775
imp 5776 89
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
imp 5673 5783
all 5784
imp 327 3172
all 5786
all 5787
all 5788
all 5789
all 5790
imp 5791 488
imp 5792 89
imp 5793 89
imp 318 5794
imp 5795 89
imp 5796 89
imp 303 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
imp 5808 89
all 5809
imp 5810 89
imp 3605 596
imp 5812 89
imp 5813 89
imp 318 5814
imp 5815 89
imp 5816 89
imp 303 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
= 329 412
imp 5832 89
all 5833
imp 5834 89
= 347 412
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
imp 5835 5840
imp 5841 89
+ 630 3693
+ 319 3695
= 5843 5844
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
all 5849
imp 5850 89
+ 643 3693
+ 132 3695
= 5852 5853
imp 5854 89
all 5855
imp 5856 89
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
imp 5851 5861
imp 5862 89
imp 5863 89
imp 5842 5864
imp 5865 89
imp 5866 89
imp 5831 5867
imp 5868 89
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
all 5873
imp 5874 89
imp 5811 5875
all 5876
all 5877
+ 348 355
spec 671 330 2169
spec 5878 5879 5880
spec 5785 319 5881
spec 5607 132 5882
imp 4822 2769
all 5884
all 5885
all 5886
all 5887
all 5888
= 5457 4830
imp 5890 89
all 5891
imp 5892 89
+ 4835 1424
= 132 5894
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
imp 5893 5899
imp 5900 89
= 5390 4845
imp 5902 89
all 5903
imp 5904 89
+ 4850 1426
= 17 5906
imp 5907 89
all 5908
imp 5909 89
imp 5910 89
imp 5905 5911
imp 5912 89
imp 5913 89
imp 5901 5914
imp 5915 89
imp 5916 89
imp 5889 5917
imp 5918 89
imp 5919 89
imp 318 5920
imp 5921 89
imp 5922 89
imp 303 5923
imp 5924 89
imp 5925 89
all 5926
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
+ 451 355
s 5879
+ 453 330
= 5940 1
+ 51 5879
+ 355 330
s 5943
= 1 5944
= 5944 1
+ 5879 51
+ 5943 51
= 5948 1
+ 51 355
+ 348 5950
+ 355 221
+ 355 1
+ 51 5953
= 5952 5954
+ 330 8
+ 330 1
+ 5 5957
= 5956 5958
all 5959
spec 34 348 2169
spec 5960 51 5961
spec 5955 355 5962
+ 355 51
+ 348 5964
+ 330 51
+ 355 5966
= 5967 5953
+ 1 330
= 5957 5969
spec 15 355 2169
spec 5970 51 5971
refl 5965
law 5973
subst 5968 5964 5950 5972 5974
+ 5943 1
+ 355 5957
= 5976 5977
+ 330 5
+ 5979 1
= 5980 5956
all 5981
spec 23 348 2169
spec 5982 355 5983
spec 5978 51 5984
subst 5949 5965 5951 5975 5985
subst 5949 5951 5942 5963 5986
= 1 5948
+ 5879 0
s 5989
+ 5943 0
s 5991
= 5992 198
add0 5879
law 5994
refl 5990
law 5996
subst 5993 5989 5879 5995 5997
addS 5879 0
law 5999
subst 5949 5990 5939 5998 6000
refl 5947
law 6002
subst 5988 5947 5939 6001 6003
subst 5946 5947 5942 5987 6004
refl 5939
law 6006
subst 5945 5939 5942 6005 6007
+ 51 348
+ 6009 355
+ 5950 1
= 6011 5954
spec 2284 348 2285
spec 6012 355 6013
= 5940 5969
= 453 1
+ 348 51
+ 1 355
= 5953 6018
spec 15 348 2169
spec 6019 51 6020
= 1 5964
= 5964 1
+ 348 0
s 6024
+ 355 0
s 6026
= 6027 198
add0 348
law 6029
refl 6025
law 6031
subst 6028 6024 348 6030 6032
addS 348 0
law 6034
subst 6023 6025 451 6033 6035
refl 6017
law 6037
subst 6022 6017 451 6036 6038
subst 6016 6017 6009 6021 6039
refl 5938
law 6041
subst 6015 451 6009 6040 6042
subst 5941 6010 5942 6014 6043
subst 5941 5942 5939 6008 6044
subst 5937 5938 5939 6045 2169
mp 5445 5883 6046
= 117 0
imp 6048 89
imp 4379 6049
imp 6050 89
= 319 51
= 132 0
imp 6053 89
imp 6052 6054
imp 6055 89
= 5390 2982
imp 6057 89
all 6058
imp 6059 89
+ 2987 1426
= 132 6061
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
imp 6060 6066
imp 6067 89
= 3302 2997
imp 6069 89
all 6070
imp 6071 89
+ 3002 337
= 17 6073
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
imp 6072 6078
imp 6079 89
imp 6080 89
imp 6068 6081
imp 6082 89
imp 6083 89
imp 2979 6084
imp 6085 89
imp 6086 89
imp 318 6087
imp 6088 89
imp 6089 89
imp 303 6090
imp 6091 89
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
= 1228 3049
imp 6105 89
all 6106
imp 6107 89
+ 3054 330
= 132 6109
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
imp 6108 6114
imp 6115 89
= 1241 3064
imp 6117 89
all 6118
imp 6119 89
+ 3069 355
= 17 6121
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
imp 6120 6126
imp 6127 89
imp 6128 89
imp 6116 6129
imp 6130 89
imp 6131 89
imp 3045 6132
imp 6133 89
imp 6134 89
imp 318 6135
imp 6136 89
imp 6137 89
imp 303 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
imp 5169 4686
imp 6153 89
imp 6154 89
imp 318 6155
imp 6156 89
imp 6157 89
imp 303 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
imp 2931 3172
all 6173
all 6174
all 6175
all 6176
all 6177
= 3302 2982
imp 6179 89
all 6180
imp 6181 89
+ 2987 337
= 132 6183
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
imp 6182 6188
imp 6189 89
= 1228 2997
imp 6191 89
all 6192
imp 6193 89
+ 3002 330
= 17 6195
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
imp 6194 6200
imp 6201 89
imp 6202 89
imp 6190 6203
imp 6204 89
imp 6205 89
imp 6178 6206
imp 6207 89
imp 6208 89
imp 318 6209
imp 6210 89
imp 6211 89
imp 303 6212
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
imp 6223 89
all 6224
imp 6225 89
= 3302 5526
imp 6227 89
all 6228
imp 6229 89
+ 5531 337
= 132 6231
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
imp 6230 6236
imp 6237 89
= 1228 5541
imp 6239 89
all 6240
imp 6241 89
+ 5546 330
= 17 6243
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
imp 6242 6248
imp 6249 89
imp 6250 89
imp 6238 6251
imp 6252 89
imp 6253 89
imp 5523 6254
imp 6255 89
imp 6256 89
imp 318 6257
imp 6258 89
imp 6259 89
imp 303 6260
imp 6261 89
imp 6262 89
all 6263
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
= 321 2739
imp 6275 89
all 6276
imp 6277 89
imp 6278 3172
all 6279
all 6280
all 6281
all 6282
all 6283
* 4961 117
s 6285
= 5457 6286
imp 6287 89
all 6288
imp 6289 89
* 1 6286
+ 6291 1424
= 132 6292
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
imp 6290 6297
imp 6298 89
* 4961 5
s 6300
= 321 6301
imp 6302 89
all 6303
imp 6304 89
* 1 6301
+ 6306 319
= 17 6307
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
imp 6305 6312
imp 6313 89
imp 6314 89
imp 6299 6315
imp 6316 89
imp 6317 89
imp 6284 6318
imp 6319 89
imp 6320 89
imp 318 6321
imp 6322 89
imp 6323 89
imp 303 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
all 6336
imp 6337 89
= 348 51
imp 6339 197
imp 6340 89
imp 6338 6341
imp 6274 6342
imp 6226 6343
imp 6278 3379
all 6345
all 6346
all 6347
all 6348
all 6349
= 5390 6286
imp 6351 89
all 6352
imp 6353 89
+ 6291 1426
= 132 6355
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
imp 6354 6360
imp 6361 89
= 3302 6301
imp 6363 89
all 6364
imp 6365 89
+ 6306 337
= 17 6367
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
imp 6366 6372
imp 6373 89
imp 6374 89
imp 6362 6375
imp 6376 89
imp 6377 89
imp 6350 6378
imp 6379 89
imp 6380 89
imp 318 6381
imp 6382 89
imp 6383 89
imp 303 6384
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
imp 6395 89
all 6396
imp 6397 89
= 5390 5687
imp 6399 89
all 6400
imp 6401 89
+ 5692 1426
= 132 6403
imp 6404 89
all 6405
imp 6406 89
imp 6407 89
imp 6402 6408
imp 6409 89
= 3302 5702
imp 6411 89
all 6412
imp 6413 89
+ 5707 337
= 17 6415
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
imp 6414 6420
imp 6421 89
imp 6422 89
imp 6410 6423
imp 6424 89
imp 6425 89
imp 5684 6426
imp 6427 89
imp 6428 89
imp 318 6429
imp 6430 89
imp 6431 89
imp 303 6432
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
= 321 2943
imp 6447 89
all 6448
imp 6449 89
imp 6450 3379
all 6451
all 6452
all 6453
all 6454
all 6455
* 5098 117
s 6457
= 452 6458
imp 6459 89
all 6460
imp 6461 89
* 1 6458
+ 6463 348
= 132 6464
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
imp 6462 6469
imp 6470 89
* 5098 5
s 6472
= 321 6473
imp 6474 89
all 6475
imp 6476 89
* 1 6473
+ 6478 319
= 17 6479
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
imp 6477 6484
imp 6485 89
imp 6486 89
imp 6471 6487
imp 6488 89
imp 6489 89
imp 6456 6490
imp 6491 89
imp 6492 89
imp 318 6493
imp 6494 89
imp 6495 89
imp 303 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
imp 6510 864
imp 6446 6511
imp 6398 6512
all 6513
imp 6450 3599
all 6515
all 6516
all 6517
all 6518
all 6519
= 5457 6458
imp 6521 89
all 6522
imp 6523 89
+ 6463 1424
= 132 6525
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
imp 6524 6530
imp 6531 89
= 1241 6473
imp 6533 89
all 6534
imp 6535 89
+ 6478 355
= 17 6537
imp 6538 89
all 6539
imp 6540 89
imp 6541 89
imp 6536 6542
imp 6543 89
imp 6544 89
imp 6532 6545
imp 6546 89
imp 6547 89
imp 6520 6548
imp 6549 89
imp 6550 89
imp 318 6551
imp 6552 89
imp 6553 89
imp 303 6554
imp 6555 89
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
all 6560
imp 6561 89
imp 6562 89
all 6563
imp 6564 89
imp 6565 89
all 6566
imp 6567 89
+ 2943 3142
= 321 6569
imp 6570 89
all 6571
imp 6572 89
imp 6573 3599
all 6574
all 6575
all 6576
all 6577
all 6578
* 5379 117
s 6580
= 5457 6581
imp 6582 89
all 6583
imp 6584 89
* 1 6581
+ 6586 1424
= 132 6587
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
imp 6585 6592
imp 6593 89
* 5379 5
s 6595
= 1241 6596
imp 6597 89
all 6598
imp 6599 89
* 1 6596
+ 6601 355
= 17 6602
imp 6603 89
all 6604
imp 6605 89
imp 6606 89
imp 6600 6607
imp 6608 89
imp 6609 89
imp 6594 6610
imp 6611 89
imp 6612 89
imp 6579 6613
imp 6614 89
imp 6615 89
imp 318 6616
imp 6617 89
imp 6618 89
imp 303 6619
imp 6620 89
imp 6621 89
all 6622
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
= 321 3142
imp 6634 89
all 6635
imp 6636 89
imp 6637 3599
all 6638
all 6639
all 6640
all 6641
all 6642
s 1612
* 6644 117
s 6645
= 452 6646
imp 6647 89
all 6648
imp 6649 89
* 1 6646
+ 6651 348
= 132 6652
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
imp 6650 6657
imp 6658 89
* 6644 5
s 6660
= 321 6661
imp 6662 89
all 6663
imp 6664 89
* 1 6661
+ 6666 319
= 17 6667
imp 6668 89
all 6669
imp 6670 89
imp 6671 89
imp 6665 6672
imp 6673 89
imp 6674 89
imp 6659 6675
imp 6676 89
imp 6677 89
imp 6643 6678
imp 6679 89
imp 6680 89
imp 318 6681
imp 6682 89
imp 6683 89
imp 303 6684
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
all 6693
imp 6694 89
imp 6695 89
all 6696
imp 6697 89
imp 6698 864
imp 6633 6699
imp 6568 6700
all 6701
all 6702
imp 6637 3792
all 6704
all 6705
all 6706
all 6707
all 6708
= 1228 6646
imp 6710 89
all 6711
imp 6712 89
+ 6651 330
= 132 6714
imp 6715 89
all 6716
imp 6717 89
imp 6718 89
imp 6713 6719
imp 6720 89
= 1241 6661
imp 6722 89
all 6723
imp 6724 89
+ 6666 355
= 17 6726
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
imp 6725 6731
imp 6732 89
imp 6733 89
imp 6721 6734
imp 6735 89
imp 6736 89
imp 6709 6737
imp 6738 89
imp 6739 89
imp 318 6740
imp 6741 89
imp 6742 89
imp 303 6743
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
imp 6754 89
all 6755
imp 6756 89
+ 3142 3349
= 321 6758
imp 6759 89
all 6760
imp 6761 89
imp 6762 3792
all 6763
all 6764
all 6765
all 6766
all 6767
* 5446 117
s 6769
= 1228 6770
imp 6771 89
all 6772
imp 6773 89
* 1 6770
+ 6775 330
= 132 6776
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
imp 6774 6781
imp 6782 89
* 5446 5
s 6784
= 1241 6785
imp 6786 89
all 6787
imp 6788 89
* 1 6785
+ 6790 355
= 17 6791
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
imp 6789 6796
imp 6797 89
imp 6798 89
imp 6783 6799
imp 6800 89
imp 6801 89
imp 6768 6802
imp 6803 89
imp 6804 89
imp 318 6805
imp 6806 89
imp 6807 89
imp 303 6808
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
imp 6819 89
all 6820
imp 6821 89
= 321 3349
imp 6823 89
all 6824
imp 6825 89
imp 6826 3792
all 6827
all 6828
all 6829
all 6830
all 6831
s 1543
* 6833 117
s 6834
= 452 6835
imp 6836 89
all 6837
imp 6838 89
* 1 6835
+ 6840 348
= 132 6841
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
imp 6839 6846
imp 6847 89
* 6833 5
s 6849
= 321 6850
imp 6851 89
all 6852
imp 6853 89
* 1 6850
+ 6855 319
= 17 6856
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
imp 6854 6861
imp 6862 89
imp 6863 89
imp 6848 6864
imp 6865 89
imp 6866 89
imp 6832 6867
imp 6868 89
imp 6869 89
imp 318 6870
imp 6871 89
imp 6872 89
imp 303 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
imp 6887 864
imp 6822 6888
imp 6757 6889
all 6890
all 6891
all 6892
spec 6893 117 2169
spec 6703 17 6894
spec 6514 319 6895
spec 6344 132 6896
mp 6172 6897 2169
imp 6238 5555
imp 6899 89
imp 6900 89
imp 5523 6901
imp 6902 89
imp 6903 89
imp 318 6904
imp 6905 89
imp 6906 89
imp 303 6907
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
= 1 117
= 1482 5349
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
all 6927
imp 6928 89
= 1491 5357
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
imp 6929 6937
imp 6938 89
= 174 1424
imp 6940 89
all 6941
imp 6942 89
= 7 1424
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
imp 6943 6948
imp 6949 89
imp 5283 89
imp 876 6951
imp 6952 89
imp 770 89
imp 5287 6954
imp 6955 89
* 409 319
+ 1178 6957
+ 6958 778
= 6959 5585
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
all 6964
imp 6965 89
+ 348 408
+ 6967 778
= 6968 790
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
imp 6966 6976
imp 6977 89
* 409 117
+ 424 6979
+ 6980 778
= 6981 5585
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
all 6986
imp 6987 89
+ 132 628
+ 6989 778
= 6990 790
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
all 6995
imp 6996 89
imp 6997 89
imp 6988 6998
imp 6999 89
imp 1211 89
imp 1820 7001
imp 7002 89
imp 7000 7003
imp 6978 7004
imp 6956 7005
imp 6953 7006
= 452 396
imp 7008 89
all 7009
imp 7010 89
= 321 396
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
imp 7011 7016
imp 7017 89
+ 1166 413
= 7019 416
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
all 7024
imp 7025 89
+ 1179 413
= 7027 427
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
all 7032
imp 7033 89
imp 7034 89
imp 7026 7035
imp 7036 89
imp 437 1823
imp 7037 7038
imp 5750 7039
imp 7018 7040
all 7041
= 1241 412
imp 7043 89
all 7044
imp 7045 89
= 452 412
imp 7047 89
all 7048
imp 7049 89
imp 7050 89
imp 7046 7051
imp 7052 89
imp 512 5840
imp 7054 89
* 409 355
+ 1468 7056
+ 7057 3693
= 7058 3696
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
+ 330 1164
+ 7066 3693
= 7067 3705
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
imp 7065 7075
imp 7076 89
+ 1178 410
+ 7078 3693
= 7079 3696
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
+ 348 424
+ 7087 3693
= 7088 3705
imp 7089 89
all 7090
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
imp 7086 7096
imp 7097 89
= 348 132
= 319 17
imp 7100 89
imp 7099 7101
imp 7102 89
imp 7098 7103
imp 7077 7104
imp 7055 7105
imp 7053 7106
all 7107
all 7108
= 1228 513
imp 7110 89
all 7111
imp 7112 89
= 1241 513
imp 7114 89
all 7115
imp 7116 89
imp 7117 89
imp 7113 7118
imp 7119 89
= 329 513
imp 7121 89
all 7122
imp 7123 89
= 347 513
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
imp 7124 7129
imp 7130 89
+ 1458 526
= 7132 529
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
all 7137
imp 7138 89
+ 1469 526
= 7140 538
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
imp 7139 7148
imp 7149 89
= 355 117
= 348 17
imp 7152 89
imp 7151 7153
imp 7154 89
imp 548 7155
imp 7150 7156
imp 7131 7157
imp 7120 7158
all 7159
all 7160
all 7161
= 3302 525
imp 7163 89
all 7164
imp 7165 89
imp 2370 89
imp 7166 7167
imp 7168 89
= 329 525
imp 7170 89
all 7171
imp 7172 89
= 347 525
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
imp 7173 7178
imp 7179 89
* 287 1426
+ 7181 1165
+ 7182 1850
= 7183 1853
imp 7184 89
all 7185
imp 7186 89
imp 7187 89
all 7188
imp 7189 89
+ 1426 1178
+ 7191 1850
= 7192 1862
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
all 7197
imp 7198 89
imp 7199 89
imp 7190 7200
imp 7201 89
= 330 117
imp 7203 1821
imp 7204 89
imp 1872 7205
imp 7202 7206
imp 7180 7207
imp 7169 7208
all 7209
all 7210
all 7211
all 7212
= 452 1612
imp 7214 89
all 7215
imp 7216 89
imp 2569 89
imp 7217 7218
imp 7219 89
= 329 1612
imp 7221 89
all 7222
imp 7223 89
= 347 1612
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
imp 7224 7229
imp 7230 89
+ 1166 2382
= 7232 2385
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
+ 1179 2382
= 7240 2394
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
imp 7239 7248
imp 7249 89
imp 2404 1823
imp 7250 7251
imp 7231 7252
imp 7220 7253
all 7254
all 7255
all 7256
all 7257
all 7258
spec 1833 1426 2169
spec 7259 117 7260
spec 7213 17 7261
spec 7162 5 7262
spec 7109 1 7263
spec 7042 355 7264
spec 7007 348 7265
= 288 1424
imp 7267 89
all 7268
imp 7269 89
= 288 322
imp 7271 89
all 7272
imp 7273 89
= 321 2997
imp 7275 89
all 7276
imp 7277 89
+ 3002 319
= 17 7279
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
imp 7278 7284
imp 7285 89
imp 7286 89
imp 6190 7287
imp 7288 89
imp 7289 89
imp 6178 7290
imp 7291 89
imp 7292 89
imp 318 7293
imp 7294 89
imp 7295 89
imp 303 7296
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
imp 7307 89
all 7308
imp 7309 89
imp 876 775
imp 7311 89
imp 7310 7312
imp 7274 7313
= 288 396
imp 7315 89
all 7316
imp 7317 89
= 452 6286
imp 7319 89
all 7320
imp 7321 89
+ 6291 348
= 132 7323
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
imp 7322 7328
imp 7329 89
imp 7330 6315
imp 7331 89
imp 7332 89
imp 6350 7333
imp 7334 89
imp 7335 89
imp 318 7336
imp 7337 89
imp 7338 89
imp 303 7339
imp 7340 89
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
imp 7353 407
imp 7318 7354
all 7355
= 288 412
imp 7357 89
all 7358
imp 7359 89
imp 876 3599
all 7361
all 7362
all 7363
all 7364
all 7365
imp 7366 916
imp 7367 89
imp 7368 89
imp 318 7369
imp 7370 89
imp 7371 89
imp 303 7372
imp 7373 89
imp 7374 89
all 7375
imp 7376 89
imp 7377 89
all 7378
imp 7379 89
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
all 7384
imp 7385 89
= 174 412
imp 7387 89
all 7388
imp 7389 89
= 7 412
imp 7391 89
all 7392
imp 7393 89
imp 7394 89
imp 7390 7395
imp 7396 89
imp 7386 7397
imp 7360 7398
all 7399
all 7400
spec 952 1426 2169
spec 7401 330 7402
spec 7356 117 7403
spec 7314 17 7404
mp 7270 7405 2169
mp 6172 7406 2169
mp 5200 7266 7407
= 1241 5526
imp 7409 89
all 7410
imp 7411 89
+ 5531 355
= 132 7413
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
imp 7412 7418
imp 7419 89
imp 7420 5555
imp 7421 89
imp 7422 89
imp 5523 7423
imp 7424 89
imp 7425 89
imp 318 7426
imp 7427 89
imp 7428 89
imp 303 7429
imp 7430 89
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
all 7435
imp 7436 89
imp 7437 89
all 7438
imp 7439 89
imp 7440 89
all 7441
imp 7442 89
imp 5287 775
imp 7444 89
imp 7443 7445
imp 7274 7446
imp 5739 407
imp 7318 7448
all 7449
+ 330 337
spec 7401 7451 7402
spec 7450 5 7452
spec 7447 1 7453
mp 7270 7454 2169
mp 3101 7455 2169
mp 6950 7408 7456
mp 6939 7457 2169
mp 5367 7458 2169
mp 1212 2169 2169
intro 7460
intro 7461
mp 1214 7459 7462
intro 7463
dne 7464
refl 17
law 7466
subst 6922 17 1 7465 7467
= 321 5526
imp 7469 89
all 7470
imp 7471 89
+ 5531 319
= 132 7473
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
imp 7472 7478
imp 7479 89
= 452 5541
imp 7481 89
all 7482
imp 7483 89
+ 5546 348
= 17 7485
imp 7486 89
all 7487
imp 7488 89
imp 7489 89
imp 7484 7490
imp 7491 89
imp 7492 89
imp 7480 7493
imp 7494 89
imp 7495 89
imp 5523 7496
imp 7497 89
imp 7498 89
imp 318 7499
imp 7500 89
imp 7501 89
imp 303 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
all 7511
imp 7512 89
imp 7513 89
all 7514
imp 7515 89
= 1 132
mp 1211 2169 2169
intro 7518
intro 7519
mp 1214 7459 7520
intro 7521
dne 7522
refl 117
law 7524
subst 7517 117 5 7523 7525
subst 7516 5 117 7526 2169
subst 6921 1 17 7468 7527
mp 6152 6898 7528
mp 6104 7529 2169
intro 7530
mp 5367 2169 2169
intro 7532
intro 7533
mp 5369 2169 7534
intro 7535
dne 7536
mp 5367 7531 7537
intro 7538
mp 5348 2169 2169
intro 7540
intro 7541
mp 5369 2169 7542
intro 7543
dne 7544
mp 5348 7539 7545
intro 7546
mp 5370 2169 2169
intro 7548
intro 7549
mp 5372 2169 7550
intro 7551
dne 7552
mp 5370 7547 7553
intro 7554
mp 3101 2169 2169
intro 7556
intro 7557
mp 5372 2169 7558
intro 7559
dne 7560
mp 3101 7555 7561
intro 7562
mp 5373 7563 2169
mp 6056 2169 7564
intro 7565
gen 7566
mp 5375 2169 7567
intro 7568
dne 7569
mp 6051 2169 7570
intro 7571
gen 7572
mp 5378 6047 7573
intro 7574
dne 7575
intro 7576
mp 4949 2169 2169
intro 7578
intro 7579
mp 4951 2169 7580
intro 7581
dne 7582
mp 4949 7577 7583
intro 7584
mp 4928 2169 2169
intro 7586
intro 7587
mp 4951 2169 7588
intro 7589
dne 7590
mp 4928 7585 7591
intro 7592
mp 4952 2169 2169
intro 7594
intro 7595
mp 4954 2169 7596
intro 7597
dne 7598
mp 4952 7593 7599
intro 7600
mp 3557 2169 2169
intro 7602
intro 7603
mp 4954 2169 7604
intro 7605
dne 7606
mp 3557 7601 7607
intro 7608
mp 4955 7609 2169
mp 5337 2169 7610
intro 7611
gen 7612
mp 4957 2169 7613
intro 7614
dne 7615
mp 5336 2169 7616
intro 7617
gen 7618
mp 4960 5331 7619
intro 7620
dne 7621
intro 7622
intro 7623
intro 7624
gen 7625
gen 7626
gen 7627
gen 7628
intro 7629
gen 7630
mp 4204 4917 7631
intro 7632
gen 7633
gen 7634
mp 2048 4064 7635
intro 7636
+ 355 1167
= 7638 1170
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
all 7643
imp 7644 89
+ 330 2191
= 7646 2194
imp 7647 89
all 7648
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
= 1241 330
imp 7654 89
all 7655
imp 7656 89
= 348 1
imp 2209 7658
imp 7657 7659
imp 7653 7660
spec 2233 319 2234
spec 7661 117 7662
+ 7056 6957
s 409
s 7665
s 7666
* 7667 348
* 7667 132
+ 7668 7669
+ 7664 7670
+ 7671 355
+ 7672 1167
+ 7671 319
+ 7674 1169
= 7673 7675
imp 7676 89
all 7677
imp 7678 89
imp 7679 89
all 7680
imp 7681 89
+ 17 330
+ 7683 2191
+ 17 348
+ 7685 2193
= 7684 7686
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
+ 348 2193
= 7646 7694
imp 7695 89
all 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
imp 7693 7701
+ 6957 6979
* 7667 17
+ 7669 7704
+ 7703 7705
+ 17 337
+ 7707 1684
+ 1013 1686
= 7708 7709
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
+ 337 1684
= 7717 1687
imp 7718 89
all 7719
imp 7720 89
imp 7721 89
all 7722
imp 7723 89
imp 7716 7724
all 7725
+ 1010 2900
+ 1013 2902
= 7727 7728
imp 7729 89
all 7730
imp 7731 89
imp 7732 89
all 7733
imp 7734 89
+ 132 2900
= 7736 2903
imp 7737 89
all 7738
imp 7739 89
imp 7740 89
all 7741
imp 7742 89
imp 7735 7743
all 7744
all 7745
spec 1035 348 2169
spec 7746 319 7747
spec 7726 117 7748
spec 7702 7706 7749
+ 1457 1165
* 7667 355
* 7667 319
+ 7752 7753
+ 7751 7754
+ 7755 330
+ 7756 2191
= 7757 2194
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
all 7762
imp 7763 89
* 287 630
* 409 425
+ 7765 7766
+ 7706 117
* 287 6980
* 409 6967
+ 7769 7770
= 7771 1
+ 319 319
+ 319 7773
+ 132 7774
+ 132 7775
+ 132 7776
+ 132 7777
+ 132 7778
+ 132 7779
+ 117 7780
+ 117 7781
+ 117 7782
+ 117 7783
+ 17 7784
+ 17 7785
+ 17 7786
+ 17 7787
+ 17 7788
+ 17 7789
+ 1165 410
* 7667 117
+ 7753 7792
+ 7791 7793
+ 7794 132
= 1 7795
= 7795 1
+ 17 7783
+ 17 7798
+ 17 7799
+ 17 7800
+ 17 7801
+ 17 7802
+ 7803 117
+ 348 348
+ 348 7805
+ 319 7806
+ 319 7807
+ 319 7808
+ 319 7809
+ 319 7810
+ 319 7811
+ 132 7812
+ 132 7813
+ 132 7814
+ 117 7815
+ 117 7816
+ 117 7817
+ 117 7818
+ 117 7819
+ 117 7820
+ 7821 132
= 7822 1
+ 7802 117
+ 17 7824
+ 7820 132
+ 117 7826
= 7827 118
= 7826 1
+ 7801 117
+ 17 7830
+ 7819 132
+ 117 7832
= 7833 118
= 7832 1
+ 7800 117
+ 17 7836
+ 7818 132
+ 117 7838
= 7839 118
= 7838 1
+ 7799 117
+ 17 7842
+ 7817 132
+ 117 7844
= 7845 118
= 7844 1
+ 7798 117
+ 17 7848
+ 7816 132
+ 117 7850
= 7851 118
= 7850 1
+ 7783 117
+ 17 7854
+ 7815 132
+ 117 7856
= 7857 118
= 7856 1
+ 7782 117
+ 117 7860
+ 7814 132
+ 132 7862
= 7863 133
= 7862 1
+ 7781 117
+ 117 7866
+ 7813 132
+ 132 7868
= 7869 133
= 7868 1
+ 7780 117
+ 117 7872
+ 7812 132
+ 132 7874
= 7875 133
= 7874 1
+ 117 7779
+ 132 7878
+ 319 133
+ 319 1
+ 132 7881
= 7880 7882
+ 348 8
+ 348 1
+ 5 7885
= 7884 7886
all 7887
spec 34 132 2169
spec 7888 117 7889
spec 7883 7779 7890
+ 7779 117
+ 132 7892
+ 7811 132
+ 319 7894
= 7895 7881
= 7894 1
+ 117 7778
+ 132 7898
spec 7883 7778 7890
+ 7778 117
+ 132 7901
+ 7810 132
+ 319 7903
= 7904 7881
= 7903 1
+ 117 7777
+ 132 7907
spec 7883 7777 7890
+ 7777 117
+ 132 7910
+ 7809 132
+ 319 7912
= 7913 7881
= 7912 1
+ 117 7776
+ 132 7916
spec 7883 7776 7890
+ 7776 117
+ 132 7919
+ 7808 132
+ 319 7921
= 7922 7881
= 7921 1
+ 117 7775
+ 132 7925
spec 7883 7775 7890
+ 7775 117
+ 132 7928
+ 7807 132
+ 319 7930
= 7931 7881
= 7930 1
+ 117 7774
+ 132 7934
spec 7883 7774 7890
+ 7774 117
+ 132 7937
+ 7806 132
+ 319 7939
= 7940 7881
= 7939 1
+ 117 7773
+ 319 7943
+ 348 133
+ 132 7885
= 7945 7946
+ 355 8
+ 5 5953
= 7948 7949
all 7950
spec 34 319 2169
spec 7951 117 7952
spec 7947 7773 7953
+ 7773 117
+ 319 7955
+ 7805 132
+ 348 7957
= 7958 7885
= 7957 1
+ 117 319
+ 319 7961
spec 7947 319 7953
+ 319 1359
+ 348 132
+ 348 7965
= 7966 7885
+ 1 348
= 7885 7968
spec 15 319 2169
spec 7969 117 7970
refl 7964
law 7972
subst 7967 1359 7961 7971 7973
+ 7805 1
+ 348 7885
= 7975 7976
+ 355 5
+ 7978 1
= 7979 7948
all 7980
spec 23 319 2169
spec 7981 319 7982
spec 7977 117 7983
subst 7960 7964 7962 7974 7984
subst 7960 7962 7943 7963 7985
refl 7956
law 7987
subst 7959 7955 7943 7986 7988
+ 7806 1
+ 348 7975
= 7990 7991
spec 7981 7773 7982
spec 7992 117 7993
subst 7942 7956 7944 7989 7994
subst 7942 7944 7934 7954 7995
refl 7938
law 7997
subst 7941 7937 7934 7996 7998
+ 7807 1
+ 319 7990
= 8000 8001
+ 348 5
+ 8003 1
= 8004 7884
all 8005
spec 23 132 2169
spec 8006 7774 8007
spec 8002 117 8008
subst 7933 7938 7935 7999 8009
subst 7933 7935 7925 7936 8010
refl 7929
law 8012
subst 7932 7928 7925 8011 8013
+ 7808 1
+ 319 8000
= 8015 8016
spec 8006 7775 8007
spec 8017 117 8018
subst 7924 7929 7926 8014 8019
subst 7924 7926 7916 7927 8020
refl 7920
law 8022
subst 7923 7919 7916 8021 8023
+ 7809 1
+ 319 8015
= 8025 8026
spec 8006 7776 8007
spec 8027 117 8028
subst 7915 7920 7917 8024 8029
subst 7915 7917 7907 7918 8030
refl 7911
law 8032
subst 7914 7910 7907 8031 8033
+ 7810 1
+ 319 8025
= 8035 8036
spec 8006 7777 8007
spec 8037 117 8038
subst 7906 7911 7908 8034 8039
subst 7906 7908 7898 7909 8040
refl 7902
law 8042
subst 7905 7901 7898 8041 8043
+ 7811 1
+ 319 8035
= 8045 8046
spec 8006 7778 8007
spec 8047 117 8048
subst 7897 7902 7899 8044 8049
subst 7897 7899 7878 7900 8050
refl 7893
law 8052
subst 7896 7892 7878 8051 8053
+ 7812 1
+ 319 8045
= 8055 8056
spec 8006 7779 8007
spec 8057 117 8058
subst 7877 7893 7879 8054 8059
subst 7877 7879 7781 7891 8060
refl 7873
law 8062
subst 7876 7872 7781 8061 8063
+ 7813 1
+ 132 8055
= 8065 8066
+ 319 5
+ 8068 1
+ 319 8
= 8069 8070
all 8071
spec 23 117 2169
spec 8072 7780 8073
spec 8067 117 8074
subst 7871 7873 7782 8064 8075
refl 7867
law 8077
subst 7870 7866 7782 8076 8078
+ 7814 1
+ 132 8065
= 8080 8081
spec 8072 7781 8073
spec 8082 117 8083
subst 7865 7867 7783 8079 8084
refl 7861
law 8086
subst 7864 7860 7783 8085 8087
+ 7815 1
+ 132 8080
= 8089 8090
spec 8072 7782 8073
spec 8091 117 8092
subst 7859 7861 7784 8088 8093
refl 7855
law 8095
subst 7858 7854 7784 8094 8096
+ 7816 1
+ 117 8089
= 8098 8099
+ 132 5
+ 8101 1
+ 132 8
= 8102 8103
all 8104
spec 23 17 2169
spec 8105 7783 8106
spec 8100 117 8107
subst 7853 7855 7785 8097 8108
refl 7849
law 8110
subst 7852 7848 7785 8109 8111
+ 7817 1
+ 117 8098
= 8113 8114
spec 8105 7798 8106
spec 8115 117 8116
subst 7847 7849 7786 8112 8117
refl 7843
law 8119
subst 7846 7842 7786 8118 8120
+ 7818 1
+ 117 8113
= 8122 8123
spec 8105 7799 8106
spec 8124 117 8125
subst 7841 7843 7787 8121 8126
refl 7837
law 8128
subst 7840 7836 7787 8127 8129
+ 7819 1
+ 117 8122
= 8131 8132
spec 8105 7800 8106
spec 8133 117 8134
subst 7835 7837 7788 8130 8135
refl 7831
law 8137
subst 7834 7830 7788 8136 8138
+ 7820 1
+ 117 8131
= 8140 8141
spec 8105 7801 8106
spec 8142 117 8143
subst 7829 7831 7789 8139 8144
refl 7825
law 8146
subst 7828 7824 7789 8145 8147
+ 7821 1
+ 117 8140
= 8149 8150
spec 8105 7802 8106
spec 8151 117 8152
subst 7823 7825 7790 8148 8153
+ 1 132
= 7795 8155
= 7794 1
+ 117 7934
+ 117 8158
+ 132 132
+ 132 8160
+ 132 8161
+ 132 8162
+ 132 8163
+ 17 8164
+ 17 8165
+ 17 8166
+ 17 8167
+ 17 8168
+ 17 8169
+ 8159 8170
+ 132 7806
+ 132 8172
+ 132 8173
+ 319 7774
+ 319 8175
+ 319 8176
+ 117 8177
+ 117 8178
+ 117 8179
+ 117 8180
+ 117 8181
+ 117 8182
+ 8174 8183
= 8184 1
+ 17 7782
+ 17 8186
+ 17 8187
+ 17 8188
+ 17 8189
+ 17 8190
+ 117 8191
+ 117 7814
+ 117 8193
+ 117 8194
+ 117 8195
+ 117 8196
+ 117 8197
+ 132 8198
= 8199 1
+ 117 8190
+ 17 8201
+ 132 8197
+ 117 8203
= 8204 118
= 8203 1
+ 117 8189
+ 17 8207
+ 132 8196
+ 117 8209
= 8210 118
= 8209 1
+ 117 8188
+ 17 8213
+ 132 8195
+ 117 8215
= 8216 118
= 8215 1
+ 117 8187
+ 17 8219
+ 132 8194
+ 117 8221
= 8222 118
= 8221 1
+ 117 8186
+ 17 8225
+ 132 8193
+ 117 8227
= 8228 118
+ 132 118
+ 117 133
= 8230 8231
+ 5 7881
= 8070 8233
all 8234
spec 34 117 2169
spec 8235 17 8236
spec 8232 7782 8237
refl 8226
law 8239
subst 8229 8225 7798 8238 8240
spec 8232 8186 8237
subst 8224 8226 7799 8241 8242
refl 8220
law 8244
subst 8223 8219 7799 8243 8245
spec 8232 8187 8237
subst 8218 8220 7800 8246 8247
refl 8214
law 8249
subst 8217 8213 7800 8248 8250
spec 8232 8188 8237
subst 8212 8214 7801 8251 8252
refl 8208
law 8254
subst 8211 8207 7801 8253 8255
spec 8232 8189 8237
subst 8206 8208 7802 8256 8257
refl 8202
law 8259
subst 8205 8201 7802 8258 8260
spec 8232 8190 8237
subst 8200 8202 7803 8261 8262
+ 8158 8170
+ 117 8264
+ 8173 8183
+ 132 8266
= 8267 133
= 8266 1
+ 17 7781
+ 17 8270
+ 17 8271
+ 17 8272
+ 17 8273
+ 17 8274
+ 117 8275
+ 117 7813
+ 117 8277
+ 117 8278
+ 117 8279
+ 117 8280
+ 117 8281
+ 132 8282
= 8283 1
+ 117 8274
+ 17 8285
+ 132 8281
+ 117 8287
= 8288 118
= 8287 1
+ 117 8273
+ 17 8291
+ 132 8280
+ 117 8293
= 8294 118
= 8293 1
+ 117 8272
+ 17 8297
+ 132 8279
+ 117 8299
= 8300 118
= 8299 1
+ 117 8271
+ 17 8303
+ 132 8278
+ 117 8305
= 8306 118
= 8305 1
+ 117 8270
+ 17 8309
+ 132 8277
+ 117 8311
= 8312 118
spec 8232 7781 8237
refl 8310
law 8315
subst 8313 8309 8186 8314 8316
spec 8232 8270 8237
subst 8308 8310 8187 8317 8318
refl 8304
law 8320
subst 8307 8303 8187 8319 8321
spec 8232 8271 8237
subst 8302 8304 8188 8322 8323
refl 8298
law 8325
subst 8301 8297 8188 8324 8326
spec 8232 8272 8237
subst 8296 8298 8189 8327 8328
refl 8292
law 8330
subst 8295 8291 8189 8329 8331
spec 8232 8273 8237
subst 8290 8292 8190 8332 8333
refl 8286
law 8335
subst 8289 8285 8190 8334 8336
spec 8232 8274 8237
subst 8284 8286 8191 8337 8338
+ 7934 8170
+ 117 8340
+ 8172 8183
+ 132 8342
= 8343 133
= 8342 1
+ 17 7780
+ 17 8346
+ 17 8347
+ 17 8348
+ 17 8349
+ 17 8350
+ 117 8351
+ 117 7812
+ 117 8353
+ 117 8354
+ 117 8355
+ 117 8356
+ 117 8357
+ 132 8358
= 8359 1
+ 117 8350
+ 17 8361
+ 132 8357
+ 117 8363
= 8364 118
= 8363 1
+ 117 8349
+ 17 8367
+ 132 8356
+ 117 8369
= 8370 118
= 8369 1
+ 117 8348
+ 17 8373
+ 132 8355
+ 117 8375
= 8376 118
= 8375 1
+ 117 8347
+ 17 8379
+ 132 8354
+ 117 8381
= 8382 118
= 8381 1
+ 117 8346
+ 17 8385
+ 132 8353
+ 117 8387
= 8388 118
spec 8232 7780 8237
refl 8386
law 8391
subst 8389 8385 8270 8390 8392
spec 8232 8346 8237
subst 8384 8386 8271 8393 8394
refl 8380
law 8396
subst 8383 8379 8271 8395 8397
spec 8232 8347 8237
subst 8378 8380 8272 8398 8399
refl 8374
law 8401
subst 8377 8373 8272 8400 8402
spec 8232 8348 8237
subst 8372 8374 8273 8403 8404
refl 8368
law 8406
subst 8371 8367 8273 8405 8407
spec 8232 8349 8237
subst 8366 8368 8274 8408 8409
refl 8362
law 8411
subst 8365 8361 8274 8410 8412
spec 8232 8350 8237
subst 8360 8362 8275 8413 8414
+ 7774 8170
+ 117 8416
+ 7806 8183
+ 132 8418
= 8419 133
= 8418 1
+ 132 7773
+ 132 8422
+ 132 8423
+ 132 8424
+ 132 8425
+ 132 8426
+ 17 8427
+ 17 8428
+ 17 8429
+ 17 8430
+ 17 8431
+ 17 8432
+ 319 8433
+ 319 7805
+ 319 8435
+ 319 8436
+ 319 8437
+ 319 8438
+ 319 8439
+ 117 8440
+ 117 8441
+ 117 8442
+ 117 8443
+ 117 8444
+ 117 8445
+ 348 8446
= 8447 1
+ 319 8432
+ 17 8449
+ 348 8445
+ 117 8451
= 8452 118
= 8451 1
+ 319 8431
+ 17 8455
+ 348 8444
+ 117 8457
= 8458 118
= 8457 1
+ 319 8430
+ 17 8461
+ 348 8443
+ 117 8463
= 8464 118
= 8463 1
+ 319 8429
+ 17 8467
+ 348 8442
+ 117 8469
= 8470 118
= 8469 1
+ 319 8428
+ 17 8473
+ 348 8441
+ 117 8475
= 8476 118
= 8475 1
+ 319 8427
+ 17 8479
+ 348 8440
+ 117 8481
= 8482 118
= 8481 1
+ 319 8426
+ 132 8485
+ 348 8439
+ 319 8487
= 8488 7881
= 8487 1
+ 319 8425
+ 132 8491
+ 348 8438
+ 319 8493
= 8494 7881
= 8493 1
+ 319 8424
+ 132 8497
+ 348 8437
+ 319 8499
= 8500 7881
= 8499 1
+ 319 8423
+ 132 8503
+ 348 8436
+ 319 8505
= 8506 7881
= 8505 1
+ 319 8422
+ 132 8509
+ 348 8435
+ 319 8511
= 8512 7881
+ 348 7881
+ 319 7885
= 8514 8515
spec 7951 132 7952
spec 8516 7773 8517
refl 8510
law 8519
subst 8513 8509 7775 8518 8520
spec 8516 8422 8517
subst 8508 8510 7776 8521 8522
refl 8504
law 8524
subst 8507 8503 7776 8523 8525
spec 8516 8423 8517
subst 8502 8504 7777 8526 8527
refl 8498
law 8529
subst 8501 8497 7777 8528 8530
spec 8516 8424 8517
subst 8496 8498 7778 8531 8532
refl 8492
law 8534
subst 8495 8491 7778 8533 8535
spec 8516 8425 8517
subst 8490 8492 7779 8536 8537
refl 8486
law 8539
subst 8489 8485 7779 8538 8540
spec 8516 8426 8517
subst 8484 8486 7780 8541 8542
refl 8480
law 8544
subst 8483 8479 7780 8543 8545
+ 348 118
+ 117 7885
= 8547 8548
spec 7951 17 7952
spec 8549 8427 8550
subst 8478 8480 8346 8546 8551
refl 8474
law 8553
subst 8477 8473 8346 8552 8554
spec 8549 8428 8550
subst 8472 8474 8347 8555 8556
refl 8468
law 8558
subst 8471 8467 8347 8557 8559
spec 8549 8429 8550
subst 8466 8468 8348 8560 8561
refl 8462
law 8563
subst 8465 8461 8348 8562 8564
spec 8549 8430 8550
subst 8460 8462 8349 8565 8566
refl 8456
law 8568
subst 8459 8455 8349 8567 8569
spec 8549 8431 8550
subst 8454 8456 8350 8570 8571
refl 8450
law 8573
subst 8453 8449 8350 8572 8574
spec 8549 8432 8550
subst 8448 8450 8351 8575 8576
+ 7773 8170
+ 319 8578
+ 7805 8183
+ 348 8580
= 8581 7885
= 8580 1
+ 132 3957
+ 132 8584
+ 132 8585
+ 132 8586
+ 132 8587
+ 17 8588
+ 17 8589
+ 17 8590
+ 17 8591
+ 17 8592
+ 17 8593
+ 319 8594
+ 319 348
+ 319 8596
+ 319 8597
+ 319 8598
+ 319 8599
+ 319 8600
+ 117 8601
+ 117 8602
+ 117 8603
+ 117 8604
+ 117 8605
+ 117 8606
+ 348 8607
= 8608 1
+ 319 8593
+ 17 8610
+ 348 8606
+ 117 8612
= 8613 118
= 8612 1
+ 319 8592
+ 17 8616
+ 348 8605
+ 117 8618
= 8619 118
= 8618 1
+ 319 8591
+ 17 8622
+ 348 8604
+ 117 8624
= 8625 118
= 8624 1
+ 319 8590
+ 17 8628
+ 348 8603
+ 117 8630
= 8631 118
= 8630 1
+ 319 8589
+ 17 8634
+ 348 8602
+ 117 8636
= 8637 118
= 8636 1
+ 319 8588
+ 17 8640
+ 348 8601
+ 117 8642
= 8643 118
= 8642 1
+ 319 8587
+ 132 8646
+ 348 8600
+ 319 8648
= 8649 7881
= 8648 1
+ 319 8586
+ 132 8652
+ 348 8599
+ 319 8654
= 8655 7881
= 8654 1
+ 319 8585
+ 132 8658
+ 348 8598
+ 319 8660
= 8661 7881
= 8660 1
+ 319 8584
+ 132 8664
+ 348 8597
+ 319 8666
= 8667 7881
= 8666 1
+ 319 3957
+ 132 8670
+ 348 8596
+ 319 8672
= 8673 7881
spec 8516 319 8517
refl 8671
law 8676
subst 8674 8670 8422 8675 8677
spec 8516 3957 8517
subst 8669 8671 8423 8678 8679
refl 8665
law 8681
subst 8668 8664 8423 8680 8682
spec 8516 8584 8517
subst 8663 8665 8424 8683 8684
refl 8659
law 8686
subst 8662 8658 8424 8685 8687
spec 8516 8585 8517
subst 8657 8659 8425 8688 8689
refl 8653
law 8691
subst 8656 8652 8425 8690 8692
spec 8516 8586 8517
subst 8651 8653 8426 8693 8694
refl 8647
law 8696
subst 8650 8646 8426 8695 8697
spec 8516 8587 8517
subst 8645 8647 8427 8698 8699
refl 8641
law 8701
subst 8644 8640 8427 8700 8702
spec 8549 8588 8550
subst 8639 8641 8428 8703 8704
refl 8635
law 8706
subst 8638 8634 8428 8705 8707
spec 8549 8589 8550
subst 8633 8635 8429 8708 8709
refl 8629
law 8711
subst 8632 8628 8429 8710 8712
spec 8549 8590 8550
subst 8627 8629 8430 8713 8714
refl 8623
law 8716
subst 8626 8622 8430 8715 8717
spec 8549 8591 8550
subst 8621 8623 8431 8718 8719
refl 8617
law 8721
subst 8620 8616 8431 8720 8722
spec 8549 8592 8550
subst 8615 8617 8432 8723 8724
refl 8611
law 8726
subst 8614 8610 8432 8725 8727
spec 8549 8593 8550
subst 8609 8611 8433 8728 8729
+ 319 8170
+ 319 8731
+ 348 8183
+ 348 8733
= 8734 7885
= 8733 1
+ 319 8169
+ 17 8737
+ 348 8182
+ 117 8739
= 8740 118
= 8739 1
+ 319 8168
+ 17 8743
+ 348 8181
+ 117 8745
= 8746 118
= 8745 1
+ 319 8167
+ 17 8749
+ 348 8180
+ 117 8751
= 8752 118
= 8751 1
+ 319 8166
+ 17 8755
+ 348 8179
+ 117 8757
= 8758 118
= 8757 1
+ 319 8165
+ 17 8761
+ 348 8178
+ 117 8763
= 8764 118
= 8763 1
+ 319 8164
+ 17 8767
+ 348 8177
+ 117 8769
= 8770 118
= 8769 1
+ 319 8163
+ 132 8773
+ 348 8176
+ 319 8775
= 8776 7881
= 8775 1
+ 319 8162
+ 132 8779
+ 348 8175
+ 319 8781
= 8782 7881
= 8781 1
+ 319 8161
+ 132 8785
+ 348 7774
+ 319 8787
= 8788 7881
= 8787 1
+ 319 8160
+ 132 8791
+ 348 7773
+ 319 8793
= 8794 7881
= 8793 1
+ 319 132
+ 132 8797
+ 348 319
+ 319 8799
= 8800 7881
spec 7969 132 7970
refl 8798
law 8803
subst 8801 8797 3957 8802 8804
spec 8516 132 8517
subst 8796 8798 8584 8805 8806
refl 8792
law 8808
subst 8795 8791 8584 8807 8809
spec 8516 8160 8517
subst 8790 8792 8585 8810 8811
refl 8786
law 8813
subst 8789 8785 8585 8812 8814
spec 8516 8161 8517
subst 8784 8786 8586 8815 8816
refl 8780
law 8818
subst 8783 8779 8586 8817 8819
spec 8516 8162 8517
subst 8778 8780 8587 8820 8821
refl 8774
law 8823
subst 8777 8773 8587 8822 8824
spec 8516 8163 8517
subst 8772 8774 8588 8825 8826
refl 8768
law 8828
subst 8771 8767 8588 8827 8829
spec 8549 8164 8550
subst 8766 8768 8589 8830 8831
refl 8762
law 8833
subst 8765 8761 8589 8832 8834
spec 8549 8165 8550
subst 8760 8762 8590 8835 8836
refl 8756
law 8838
subst 8759 8755 8590 8837 8839
spec 8549 8166 8550
subst 8754 8756 8591 8840 8841
refl 8750
law 8843
subst 8753 8749 8591 8842 8844
spec 8549 8167 8550
subst 8748 8750 8592 8845 8846
refl 8744
law 8848
subst 8747 8743 8592 8847 8849
spec 8549 8168 8550
subst 8742 8744 8593 8850 8851
refl 8738
law 8853
subst 8741 8737 8593 8852 8854
spec 8549 8169 8550
subst 8736 8738 8594 8855 8856
refl 8732
law 8858
subst 8735 8731 8594 8857 8859
spec 7977 8170 7983
subst 8583 8732 8595 8860 8861
subst 8583 8595 8433 8730 8862
refl 8579
law 8864
subst 8582 8578 8433 8863 8865
spec 7992 8170 7993
subst 8421 8579 8434 8866 8867
subst 8421 8434 8351 8577 8868
refl 8417
law 8870
subst 8420 8416 8351 8869 8871
+ 8172 1
+ 132 7990
= 8873 8874
spec 8072 7774 8073
spec 8875 8170 8876
subst 8345 8417 8352 8872 8877
subst 8345 8352 8275 8415 8878
refl 8341
law 8880
subst 8344 8340 8275 8879 8881
+ 8173 1
+ 132 8873
= 8883 8884
spec 8072 7934 8073
spec 8885 8170 8886
subst 8269 8341 8276 8882 8887
subst 8269 8276 8191 8339 8888
refl 8265
law 8890
subst 8268 8264 8191 8889 8891
+ 8174 1
+ 132 8883
= 8893 8894
spec 8072 8158 8073
spec 8895 8170 8896
subst 8185 8265 8192 8892 8897
subst 8185 8192 7803 8263 8898
+ 8159 7705
+ 8174 7793
= 8901 8893
= 7793 1
+ 17 17
+ 17 8904
+ 17 8905
+ 17 8906
+ 17 8907
+ 8164 8908
+ 117 117
+ 117 8910
+ 117 8911
+ 117 8912
+ 117 8913
+ 8177 8914
= 8915 1
+ 17 8163
+ 17 8917
+ 17 8918
+ 17 8919
+ 17 8920
+ 17 8921
+ 132 8922
+ 117 8176
+ 117 8924
+ 117 8925
+ 117 8926
+ 117 8927
+ 117 8928
+ 319 8929
= 8930 1
+ 132 8921
+ 17 8932
+ 319 8928
+ 117 8934
= 8935 118
= 8934 1
+ 132 8920
+ 17 8938
+ 319 8927
+ 117 8940
= 8941 118
= 8940 1
+ 132 8919
+ 17 8944
+ 319 8926
+ 117 8946
= 8947 118
= 8946 1
+ 132 8918
+ 17 8950
+ 319 8925
+ 117 8952
= 8953 118
= 8952 1
+ 132 8917
+ 17 8956
+ 319 8924
+ 117 8958
= 8959 118
+ 319 118
+ 117 7881
= 8961 8962
spec 7888 17 7889
spec 8963 8163 8964
refl 8957
law 8966
subst 8960 8956 8165 8965 8967
spec 8963 8917 8964
subst 8955 8957 8166 8968 8969
refl 8951
law 8971
subst 8954 8950 8166 8970 8972
spec 8963 8918 8964
subst 8949 8951 8167 8973 8974
refl 8945
law 8976
subst 8948 8944 8167 8975 8977
spec 8963 8919 8964
subst 8943 8945 8168 8978 8979
refl 8939
law 8981
subst 8942 8938 8168 8980 8982
spec 8963 8920 8964
subst 8937 8939 8169 8983 8984
refl 8933
law 8986
subst 8936 8932 8169 8985 8987
spec 8963 8921 8964
subst 8931 8933 8170 8988 8989
+ 8163 8908
+ 132 8991
+ 8176 8914
+ 319 8993
= 8994 7881
= 8993 1
+ 17 8162
+ 17 8997
+ 17 8998
+ 17 8999
+ 17 9000
+ 17 9001
+ 132 9002
+ 117 8175
+ 117 9004
+ 117 9005
+ 117 9006
+ 117 9007
+ 117 9008
+ 319 9009
= 9010 1
+ 132 9001
+ 17 9012
+ 319 9008
+ 117 9014
= 9015 118
= 9014 1
+ 132 9000
+ 17 9018
+ 319 9007
+ 117 9020
= 9021 118
= 9020 1
+ 132 8999
+ 17 9024
+ 319 9006
+ 117 9026
= 9027 118
= 9026 1
+ 132 8998
+ 17 9030
+ 319 9005
+ 117 9032
= 9033 118
= 9032 1
+ 132 8997
+ 17 9036
+ 319 9004
+ 117 9038
= 9039 118
spec 8963 8162 8964
refl 9037
law 9042
subst 9040 9036 8917 9041 9043
spec 8963 8997 8964
subst 9035 9037 8918 9044 9045
refl 9031
law 9047
subst 9034 9030 8918 9046 9048
spec 8963 8998 8964
subst 9029 9031 8919 9049 9050
refl 9025
law 9052
subst 9028 9024 8919 9051 9053
spec 8963 8999 8964
subst 9023 9025 8920 9054 9055
refl 9019
law 9057
subst 9022 9018 8920 9056 9058
spec 8963 9000 8964
subst 9017 9019 8921 9059 9060
refl 9013
law 9062
subst 9016 9012 8921 9061 9063
spec 8963 9001 8964
subst 9011 9013 8922 9064 9065
+ 8162 8908
+ 132 9067
+ 8175 8914
+ 319 9069
= 9070 7881
= 9069 1
+ 17 8161
+ 17 9073
+ 17 9074
+ 17 9075
+ 17 9076
+ 17 9077
+ 132 9078
+ 117 8159
+ 117 9080
+ 117 9081
+ 319 9082
= 9083 1
+ 132 9077
+ 17 9085
+ 319 9081
+ 117 9087
= 9088 118
= 9087 1
+ 132 9076
+ 17 9091
+ 319 9080
+ 117 9093
= 9094 118
= 9093 1
+ 132 9075
+ 17 9097
+ 319 8159
+ 117 9099
= 9100 118
= 9099 1
+ 132 9074
+ 17 9103
+ 319 8158
+ 117 9105
= 9106 118
= 9105 1
+ 132 9073
+ 17 9109
+ 319 7934
+ 117 9111
= 9112 118
spec 8963 8161 8964
refl 9110
law 9115
subst 9113 9109 8997 9114 9116
spec 8963 9073 8964
subst 9108 9110 8998 9117 9118
refl 9104
law 9120
subst 9107 9103 8998 9119 9121
spec 8963 9074 8964
subst 9102 9104 8999 9122 9123
refl 9098
law 9125
subst 9101 9097 8999 9124 9126
spec 8963 9075 8964
subst 9096 9098 9000 9127 9128
refl 9092
law 9130
subst 9095 9091 9000 9129 9131
spec 8963 9076 8964
subst 9090 9092 9001 9132 9133
refl 9086
law 9135
subst 9089 9085 9001 9134 9136
spec 8963 9077 8964
subst 9084 9086 9002 9137 9138
+ 8161 8908
+ 132 9140
+ 7774 8914
+ 319 9142
= 9143 7881
= 9142 1
+ 17 8160
+ 17 9146
+ 17 9147
+ 17 9148
+ 17 9149
+ 17 9150
+ 132 9151
+ 117 7943
+ 117 9153
+ 117 9154
+ 117 9155
+ 117 9156
+ 319 9157
= 9158 1
+ 132 9150
+ 17 9160
+ 319 9156
+ 117 9162
= 9163 118
= 9162 1
+ 132 9149
+ 17 9166
+ 319 9155
+ 117 9168
= 9169 118
= 9168 1
+ 132 9148
+ 17 9172
+ 319 9154
+ 117 9174
= 9175 118
= 9174 1
+ 132 9147
+ 17 9178
+ 319 9153
+ 117 9180
= 9181 118
= 9180 1
+ 132 9146
+ 17 9184
+ 117 7944
= 9186 118
spec 8963 8160 8964
refl 9185
law 9189
subst 9187 9184 9073 9188 9190
spec 8963 9146 8964
subst 9183 9185 9074 9191 9192
refl 9179
law 9194
subst 9182 9178 9074 9193 9195
spec 8963 9147 8964
subst 9177 9179 9075 9196 9197
refl 9173
law 9199
subst 9176 9172 9075 9198 9200
spec 8963 9148 8964
subst 9171 9173 9076 9201 9202
refl 9167
law 9204
subst 9170 9166 9076 9203 9205
spec 8963 9149 8964
subst 9165 9167 9077 9206 9207
refl 9161
law 9209
subst 9164 9160 9077 9208 9210
spec 8963 9150 8964
subst 9159 9161 9078 9211 9212
+ 8160 8908
+ 132 9214
+ 7773 8914
+ 319 9216
= 9217 7881
= 9216 1
+ 17 1010
+ 17 9220
+ 17 9221
+ 17 9222
+ 17 9223
+ 132 9224
+ 117 7961
+ 117 9226
+ 117 9227
+ 117 9228
+ 117 9229
+ 319 9230
= 9231 1
+ 132 9223
+ 17 9233
+ 319 9229
+ 117 9235
= 9236 118
= 9235 1
+ 132 9222
+ 17 9239
+ 319 9228
+ 117 9241
= 9242 118
= 9241 1
+ 132 9221
+ 17 9245
+ 319 9227
+ 117 9247
= 9248 118
= 9247 1
+ 132 9220
+ 17 9251
+ 319 9226
+ 117 9253
= 9254 118
= 9253 1
+ 132 1010
+ 17 9257
+ 117 7962
= 9259 118
spec 8963 132 8964
refl 9258
law 9262
subst 9260 9257 9146 9261 9263
spec 8963 1010 8964
subst 9256 9258 9147 9264 9265
refl 9252
law 9267
subst 9255 9251 9147 9266 9268
spec 8963 9220 8964
subst 9250 9252 9148 9269 9270
refl 9246
law 9272
subst 9249 9245 9148 9271 9273
spec 8963 9221 8964
subst 9244 9246 9149 9274 9275
refl 9240
law 9277
subst 9243 9239 9149 9276 9278
spec 8963 9222 8964
subst 9238 9240 9150 9279 9280
refl 9234
law 9282
subst 9237 9233 9150 9281 9283
spec 8963 9223 8964
subst 9232 9234 9151 9284 9285
+ 132 8908
+ 132 9287
+ 319 8914
+ 319 9289
= 9290 7881
= 9289 1
+ 132 8907
+ 17 9293
+ 319 8913
+ 117 9295
= 9296 118
= 9295 1
+ 132 8906
+ 17 9299
+ 319 8912
+ 117 9301
= 9302 118
= 9301 1
+ 132 8905
+ 17 9305
+ 319 8911
+ 117 9307
= 9308 118
= 9307 1
+ 132 8904
+ 17 9311
+ 319 8910
+ 117 9313
= 9314 118
= 9313 1
+ 17 138
+ 117 1359
= 9318 118
+ 1 319
= 7881 9320
spec 15 132 2169
spec 9321 17 9322
refl 9317
law 9324
subst 9319 138 1010 9323 9325
spec 8963 17 8964
subst 9316 9317 9220 9326 9327
refl 9312
law 9329
subst 9315 9311 9220 9328 9330
spec 8963 8904 8964
subst 9310 9312 9221 9331 9332
refl 9306
law 9334
subst 9309 9305 9221 9333 9335
spec 8963 8905 8964
subst 9304 9306 9222 9336 9337
refl 9300
law 9339
subst 9303 9299 9222 9338 9340
spec 8963 8906 8964
subst 9298 9300 9223 9341 9342
refl 9294
law 9344
subst 9297 9293 9223 9343 9345
spec 8963 8907 8964
subst 9292 9294 9224 9346 9347
refl 9288
law 9349
subst 9291 9287 9224 9348 9350
+ 7773 1
+ 319 7881
= 9352 9353
spec 8006 132 8007
spec 9354 8908 9355
subst 9219 9288 9225 9351 9356
subst 9219 9225 9151 9286 9357
refl 9215
law 9359
subst 9218 9214 9151 9358 9360
+ 7774 1
+ 319 9352
= 9362 9363
spec 8006 8160 8007
spec 9364 8908 9365
subst 9145 9215 9152 9361 9366
subst 9145 9152 9078 9213 9367
refl 9141
law 9369
subst 9144 9140 9078 9368 9370
+ 8175 1
+ 319 9362
= 9372 9373
spec 8006 8161 8007
spec 9374 8908 9375
subst 9072 9141 9079 9371 9376
subst 9072 9079 9002 9139 9377
refl 9068
law 9379
subst 9071 9067 9002 9378 9380
+ 8176 1
+ 319 9372
= 9382 9383
spec 8006 8162 8007
spec 9384 8908 9385
subst 8996 9068 9003 9381 9386
subst 8996 9003 8922 9066 9387
refl 8992
law 9389
subst 8995 8991 8922 9388 9390
+ 8177 1
+ 319 9382
= 9392 9393
spec 8006 8163 8007
spec 9394 8908 9395
subst 8916 8992 8923 9391 9396
subst 8916 8923 8170 8990 9397
+ 8164 7704
+ 8177 7792
= 9400 9392
= 7792 1
+ 51 2260
+ 51 9403
+ 51 9404
* 9405 17
* 9405 117
= 9407 1
* 51 17
* 9404 17
+ 9409 9410
* 9404 117
+ 289 9412
= 9413 1
+ 17 9410
+ 117 9412
= 9416 118
= 9412 1
* 9403 17
+ 9409 9419
* 9403 117
+ 289 9421
= 9422 1
+ 17 9419
+ 117 9421
= 9425 118
= 9421 1
* 2260 17
+ 9409 9428
* 2260 117
+ 289 9430
= 9431 1
+ 17 9428
+ 117 9430
= 9434 118
= 9430 1
* 2259 17
+ 9409 9437
* 2259 117
+ 289 9439
= 9440 1
+ 17 9437
+ 117 9439
= 9443 118
= 9439 1
+ 9409 9409
+ 289 289
= 9447 1
+ 17 9409
+ 117 289
= 9450 118
spec 56 17 2169
refl 9449
law 9453
subst 9451 9409 17 9452 9454
+ 1 289
= 9447 9456
refl 9446
law 9458
subst 9457 9409 17 9452 9459
subst 9448 9449 8904 9455 9460
* 2259 1
+ 55 55
= 9462 9463
* 2280 1
+ 55 59
= 9465 9466
all 9467
spec 80 51 2169
spec 9468 51 9469
spec 9464 17 9470
subst 9445 9446 8904 9461 9471
refl 9442
law 9473
subst 9444 9437 8904 9472 9474
+ 1 9439
= 9440 9476
refl 9438
law 9478
subst 9477 9409 17 9452 9479
subst 9441 9442 8905 9475 9480
+ 55 9462
= 2266 9482
spec 9468 2259 9469
spec 9483 17 9484
subst 9436 9438 8905 9481 9485
refl 9433
law 9487
subst 9435 9428 8905 9486 9488
+ 1 9430
= 9431 9490
refl 9429
law 9492
subst 9491 9409 17 9452 9493
subst 9432 9433 8906 9489 9494
* 9403 1
+ 55 2266
= 9496 9497
spec 9468 2260 9469
spec 9498 17 9499
subst 9427 9429 8906 9495 9500
refl 9424
law 9502
subst 9426 9419 8906 9501 9503
+ 1 9421
= 9422 9505
refl 9420
law 9507
subst 9506 9409 17 9452 9508
subst 9423 9424 8907 9504 9509
* 9404 1
+ 55 9496
= 9511 9512
spec 9468 9403 9469
spec 9513 17 9514
subst 9418 9420 8907 9510 9515
refl 9415
law 9517
subst 9417 9410 8907 9516 9518
+ 1 9412
= 9413 9520
refl 9411
law 9522
subst 9521 9409 17 9452 9523
subst 9414 9415 8908 9519 9524
* 9405 1
+ 55 9511
= 9526 9527
spec 9468 9404 9469
spec 9528 17 9529
subst 9408 9411 8908 9525 9530
* 1 117
= 7792 9532
= 7667 1
+ 9404 51
= 9535 1
+ 9403 51
+ 51 9537
= 9538 221
= 9537 1
+ 2260 51
+ 51 9541
= 9542 221
= 9541 1
+ 51 2276
= 9545 221
refl 9545
law 9547
subst 9546 2276 2260 2287 9548
+ 2260 1
+ 51 2277
= 9550 9551
spec 2284 2259 2285
spec 9552 51 9553
subst 9544 9545 9403 9549 9554
refl 9542
law 9556
subst 9543 9541 9403 9555 9557
+ 9403 1
+ 51 9550
= 9559 9560
spec 2284 2260 2285
spec 9561 51 9562
subst 9540 9542 9404 9558 9563
refl 9538
law 9565
subst 9539 9537 9404 9564 9566
+ 9404 1
+ 51 9559
= 9568 9569
spec 2284 9403 2285
spec 9570 51 9571
subst 9536 9538 9405 9567 9572
s 9404
= 1 9535
+ 9404 0
s 9576
= 9577 198
add0 9404
law 9579
refl 9577
law 9581
subst 9578 9576 9404 9580 9582
addS 9404 0
law 9584
subst 9536 9577 9574 9583 9585
refl 9535
law 9587
subst 9575 9535 9574 9586 9588
= 7667 198
= 7666 1
s 9403
= 1 9537
+ 9403 0
s 9594
= 9595 198
add0 9403
law 9597
refl 9595
law 9599
subst 9596 9594 9403 9598 9600
addS 9403 0
law 9602
subst 9540 9595 9592 9601 9603
refl 9537
law 9605
subst 9593 9537 9592 9604 9606
= 7666 198
= 7665 1
s 2260
= 1 9541
+ 2260 0
s 9612
= 9613 198
add0 2260
law 9615
refl 9613
law 9617
subst 9614 9612 2260 9616 9618
addS 2260 0
law 9620
subst 9544 9613 9610 9619 9621
refl 9541
law 9623
subst 9611 9541 9610 9622 9624
= 7665 198
refl 7665
law 9627
subst 9626 409 2260 2326 9628
subst 9609 9610 9541 9625 9629
subst 9609 9541 9403 9555 9630
refl 7666
law 9632
subst 9608 7665 9403 9631 9633
subst 9591 9592 9537 9607 9634
subst 9591 9537 9404 9564 9635
refl 7667
law 9637
subst 9590 7666 9404 9636 9638
subst 9534 9574 9535 9589 9639
subst 9534 9535 9405 9573 9640
refl 7704
law 9642
subst 9533 7667 9405 9641 9643
subst 9402 9406 8908 9531 9644
refl 9399
law 9646
subst 9401 7704 8908 9645 9647
+ 1 7792
= 7793 9649
= 7753 1
* 9405 132
* 9405 319
= 9653 1
* 51 132
* 9404 132
+ 9655 9656
* 51 319
* 9404 319
+ 9658 9659
= 9660 1
+ 132 9656
+ 319 9659
= 9663 7881
= 9659 1
* 9403 132
+ 9655 9666
* 9403 319
+ 9658 9668
= 9669 1
+ 132 9666
+ 319 9668
= 9672 7881
= 9668 1
* 2260 132
+ 9655 9675
* 2260 319
+ 9658 9677
= 9678 1
+ 132 9675
+ 319 9677
= 9681 7881
= 9677 1
* 2259 132
+ 9655 9684
* 2259 319
+ 9658 9686
= 9687 1
+ 132 9684
+ 319 9686
= 9690 7881
= 9686 1
+ 9655 9655
+ 9658 9658
= 9694 1
+ 132 9655
+ 319 9658
= 9697 7881
spec 56 132 2169
refl 9696
law 9700
subst 9698 9655 132 9699 9701
+ 1 9658
= 9694 9703
refl 9693
law 9705
subst 9704 9655 132 9699 9706
subst 9695 9696 8160 9702 9707
spec 9464 132 9470
subst 9692 9693 8160 9708 9709
refl 9689
law 9711
subst 9691 9684 8160 9710 9712
+ 1 9686
= 9687 9714
refl 9685
law 9716
subst 9715 9655 132 9699 9717
subst 9688 9689 8161 9713 9718
spec 9483 132 9484
subst 9683 9685 8161 9719 9720
refl 9680
law 9722
subst 9682 9675 8161 9721 9723
+ 1 9677
= 9678 9725
refl 9676
law 9727
subst 9726 9655 132 9699 9728
subst 9679 9680 8162 9724 9729
spec 9498 132 9499
subst 9674 9676 8162 9730 9731
refl 9671
law 9733
subst 9673 9666 8162 9732 9734
+ 1 9668
= 9669 9736
refl 9667
law 9738
subst 9737 9655 132 9699 9739
subst 9670 9671 8163 9735 9740
spec 9513 132 9514
subst 9665 9667 8163 9741 9742
refl 9662
law 9744
subst 9664 9656 8163 9743 9745
+ 1 9659
= 9660 9747
refl 9657
law 9749
subst 9748 9655 132 9699 9750
subst 9661 9662 8164 9746 9751
spec 9528 132 9529
subst 9654 9657 8164 9752 9753
* 1 319
= 7753 9755
refl 7669
law 9757
subst 9756 7667 9405 9641 9758
subst 9651 9652 8164 9754 9759
refl 7705
law 9761
subst 9650 7669 8164 9760 9762
subst 8903 9399 8909 9648 9763
subst 8903 8909 8170 9398 9764
refl 8900
law 9766
subst 8902 7705 8170 9765 9767
+ 1 7793
= 7794 9769
= 7791 1
+ 7774 8911
+ 7806 8161
= 9773 1
+ 132 7805
+ 132 9775
+ 132 9776
+ 348 9777
= 9778 1
+ 348 9776
+ 132 9780
= 9781 133
= 9780 1
+ 348 9775
+ 132 9784
= 9785 133
refl 9186
law 9787
subst 9786 7944 7934 7954 9788
spec 7947 7943 7953
subst 9783 9186 8158 9789 9790
refl 9181
law 9792
subst 9782 9180 8158 9791 9793
spec 7947 9153 7953
subst 9779 9181 8159 9794 9795
+ 7773 8911
+ 319 9797
+ 7805 8161
+ 348 9799
= 9800 7885
= 9799 1
+ 132 348
+ 132 9803
+ 132 9804
+ 348 9805
= 9806 1
+ 348 9804
+ 132 9808
= 9809 133
= 9808 1
+ 348 9803
+ 132 9812
= 9813 133
refl 9259
law 9815
subst 9814 7962 7943 7963 9816
spec 7947 7961 7953
subst 9811 9259 9153 9817 9818
refl 9254
law 9820
subst 9810 9253 9153 9819 9821
spec 7947 9226 7953
subst 9807 9254 9154 9822 9823
+ 319 9307
+ 348 8161
+ 348 9826
= 9827 7885
= 9826 1
+ 348 8160
+ 132 9830
= 9831 133
= 9830 1
+ 132 7965
= 9834 133
refl 9318
law 9836
subst 9835 1359 7961 7971 9837
spec 7947 117 7953
subst 9833 9318 9226 9838 9839
refl 9314
law 9841
subst 9832 9313 9226 9840 9842
spec 7947 8910 7953
subst 9829 9314 9227 9843 9844
refl 9825
law 9846
subst 9828 9307 9227 9845 9847
spec 7977 8911 7983
subst 9802 9825 9247 9848 9849
subst 9802 9247 9154 9824 9850
refl 9798
law 9852
subst 9801 9797 9154 9851 9853
spec 7992 8911 7993
subst 9774 9798 9174 9854 9855
subst 9774 9174 8159 9796 9856
+ 7774 6979
+ 7806 410
= 9859 7990
= 410 1
= 9675 1
= 9685 1
= 9689 133
= 9684 1
= 9693 1
= 9696 133
spec 56 117 2169
refl 9450
law 9869
subst 9867 289 117 9868 9870
+ 1 9655
= 9693 9872
refl 9447
law 9874
subst 9873 289 117 9868 9875
subst 9866 9450 8910 9871 9876
spec 9464 117 9470
subst 9865 9447 8910 9877 9878
refl 9443
law 9880
subst 9864 9439 8910 9879 9881
+ 1 9684
= 9685 9883
refl 9440
law 9885
subst 9884 289 117 9868 9886
subst 9863 9443 8911 9882 9887
spec 9483 117 9484
subst 9862 9440 8911 9888 9889
* 1 132
= 410 9891
refl 6979
law 9893
subst 9892 409 2260 2326 9894
subst 9861 9430 8911 9890 9895
refl 9858
law 9897
subst 9860 6979 8911 9896 9898
+ 1 410
= 7791 9900
= 1165 1
* 2260 348
= 9903 1
* 51 348
* 2259 348
+ 9905 9906
= 9907 1
+ 348 9906
= 9909 7885
= 9906 1
+ 9905 9905
= 9912 1
+ 348 9905
= 9914 7885
spec 56 319 2169
refl 9697
law 9917
subst 9915 9658 319 9916 9918
+ 1 9905
= 9912 9920
refl 9694
law 9922
subst 9921 9658 319 9916 9923
subst 9913 9697 7773 9919 9924
spec 9464 319 9470
subst 9911 9694 7773 9925 9926
refl 9690
law 9928
subst 9910 9686 7773 9927 9929
+ 1 9906
= 9907 9931
refl 9687
law 9933
subst 9932 9658 319 9916 9934
subst 9908 9690 7774 9930 9935
spec 9483 319 9484
subst 9904 9687 7774 9936 9937
* 1 348
= 1165 9939
refl 6957
law 9941
subst 9940 409 2260 2326 9942
subst 9902 9677 7774 9938 9943
refl 7703
law 9945
subst 9901 6957 7774 9944 9946
subst 9771 9858 9772 9899 9947
subst 9771 9772 8159 9857 9948
refl 7706
law 9950
subst 9770 7703 8159 9949 9951
subst 8157 8900 8171 9768 9952
subst 8157 8171 7803 8899 9953
refl 7768
law 9955
subst 8156 7706 7803 9954 9956
subst 7797 7804 7790 8154 9957
subst 7796 7768 7790 9958 9956
+ 17 8912
+ 17 9960
+ 17 9961
+ 17 9962
+ 17 9963
+ 17 9964
+ 9965 7780
+ 117 8162
+ 117 9967
+ 117 9968
+ 117 9969
+ 117 9970
+ 117 9971
+ 9972 7812
= 9973 1
+ 9964 7780
+ 17 9975
+ 9971 7812
+ 117 9977
= 9978 118
= 9977 1
+ 9963 7780
+ 17 9981
+ 9970 7812
+ 117 9983
= 9984 118
= 9983 1
+ 9962 7780
+ 17 9987
+ 9969 7812
+ 117 9989
= 9990 118
= 9989 1
+ 9961 7780
+ 17 9993
+ 9968 7812
+ 117 9995
= 9996 118
= 9995 1
+ 9960 7780
+ 17 9999
+ 9967 7812
+ 117 10001
= 10002 118
= 10001 1
+ 8912 7780
+ 17 10005
+ 8162 7812
+ 117 10007
= 10008 118
= 10007 1
+ 8911 7780
+ 117 10011
+ 8161 7812
+ 132 10013
= 10014 133
= 10013 1
+ 8910 7780
+ 117 10017
+ 8160 7812
+ 132 10019
= 10020 133
+ 8160 1
+ 132 133
= 10022 10023
spec 8072 117 8073
spec 10024 7780 10025
refl 10018
law 10027
subst 10021 10017 7782 10026 10028
+ 8161 1
+ 132 10022
= 10030 10031
spec 8072 8910 8073
spec 10032 7780 10033
subst 10016 10018 7783 10029 10034
refl 10012
law 10036
subst 10015 10011 7783 10035 10037
+ 8162 1
+ 132 10030
= 10039 10040
spec 8072 8911 8073
spec 10041 7780 10042
subst 10010 10012 7784 10038 10043
refl 10006
law 10045
subst 10009 10005 7784 10044 10046
+ 9967 1
+ 117 10039
= 10048 10049
spec 8105 8912 8106
spec 10050 7780 10051
subst 10004 10006 7785 10047 10052
refl 10000
law 10054
subst 10003 9999 7785 10053 10055
+ 9968 1
+ 117 10048
= 10057 10058
spec 8105 9960 8106
spec 10059 7780 10060
subst 9998 10000 7786 10056 10061
refl 9994
law 10063
subst 9997 9993 7786 10062 10064
+ 9969 1
+ 117 10057
= 10066 10067
spec 8105 9961 8106
spec 10068 7780 10069
subst 9992 9994 7787 10065 10070
refl 9988
law 10072
subst 9991 9987 7787 10071 10073
+ 9970 1
+ 117 10066
= 10075 10076
spec 8105 9962 8106
spec 10077 7780 10078
subst 9986 9988 7788 10074 10079
refl 9982
law 10081
subst 9985 9981 7788 10080 10082
+ 9971 1
+ 117 10075
= 10084 10085
spec 8105 9963 8106
spec 10086 7780 10087
subst 9980 9982 7789 10083 10088
refl 9976
law 10090
subst 9979 9975 7789 10089 10091
+ 9972 1
+ 117 10084
= 10093 10094
spec 8105 9964 8106
spec 10095 7780 10096
subst 9974 9976 7790 10092 10097
+ 9965 7766
+ 9972 7770
= 10100 10093
= 7770 1
* 2260 8584
* 2260 8597
= 10104 1
+ 8584 8425
+ 8597 8438
= 10107 1
+ 3957 8425
+ 132 10109
+ 8596 8438
+ 319 10111
= 10112 7881
= 10111 1
+ 8596 1
= 10115 8515
spec 8006 319 8007
spec 10116 8425 10117
subst 10114 8492 7779 8536 10118
refl 10110
law 10120
subst 10113 10109 7779 10119 10121
+ 8597 1
+ 319 10115
= 10123 10124
spec 8006 3957 8007
spec 10125 8425 10126
subst 10108 10110 7780 10122 10127
* 51 8584
* 2259 8584
+ 10129 10130
* 51 8597
* 2259 8597
+ 10132 10133
= 10134 1
+ 8584 10130
+ 8597 10133
= 10137 10123
= 10133 1
+ 8584 8584
+ 8597 8597
= 10141 1
+ 3957 8584
+ 132 10143
+ 8596 8597
+ 319 10145
= 10146 7881
= 10145 1
spec 10116 8584 10117
subst 10148 8665 8424 8683 10149
refl 10144
law 10151
subst 10147 10143 8424 10150 10152
spec 10125 8584 10126
subst 10142 10144 8425 10153 10154
+ 10129 10129
+ 10132 10132
= 10157 1
+ 8584 10129
+ 8597 10132
= 10160 10123
= 10132 1
* 51 3957
+ 9655 10163
* 51 8596
+ 9658 10165
= 10166 1
+ 132 10163
+ 319 10165
= 10169 7881
= 10165 1
+ 9655 9658
+ 9658 9905
= 10173 1
+ 132 9658
+ 319 9905
= 10176 7881
refl 10175
law 10178
subst 10177 9658 319 9916 10179
= 10173 9920
refl 10172
law 10182
subst 10181 9655 132 9699 10183
subst 10174 10175 3957 10180 10184
* 51 7881
+ 9658 55
= 10186 10187
* 51 8
+ 304 55
= 10189 10190
all 10191
spec 74 51 2169
spec 10192 132 10193
spec 10188 319 10194
subst 10171 10172 3957 10185 10195
refl 10168
law 10197
subst 10170 10163 3957 10196 10198
+ 1 10165
= 10166 10200
refl 10164
law 10202
subst 10201 9655 132 9699 10203
subst 10167 10168 8584 10199 10204
spec 10188 3957 10194
subst 10162 10164 8584 10205 10206
refl 10159
law 10208
subst 10161 10129 8584 10207 10209
+ 1 10132
= 10157 10211
refl 10156
law 10213
subst 10212 10129 8584 10207 10214
subst 10158 10159 10140 10210 10215
spec 9464 8584 9470
subst 10139 10156 10140 10216 10217
subst 10139 10140 8425 10155 10218
refl 10136
law 10220
subst 10138 10130 8425 10219 10221
+ 1 10133
= 10134 10223
refl 10131
law 10225
subst 10224 10129 8584 10207 10226
subst 10135 10136 10106 10222 10227
spec 9483 8584 9484
subst 10105 10131 10106 10228 10229
subst 10105 10106 7780 10128 10230
* 2260 425
* 2260 6967
= 10233 2266
= 6967 1
= 6967 7885
= 408 1
= 408 9755
refl 424
law 10239
subst 10238 287 2259 2321 10240
subst 10237 9684 8160 9710 10241
refl 425
law 10243
subst 10236 424 8160 10242 10244
subst 10235 8791 8584 8807 10245
refl 10232
law 10247
subst 10234 425 8584 10246 10248
* 1 6967
= 7770 10250
refl 7766
law 10252
subst 10251 409 2260 2326 10253
subst 10102 10232 10103 10249 10254
subst 10102 10103 7780 10231 10255
refl 10099
law 10257
subst 10101 7766 7780 10256 10258
+ 1 7770
= 7771 10260
= 7769 1
+ 17 8910
+ 17 10263
+ 17 10264
* 2259 10265
+ 117 8160
+ 117 10267
+ 117 10268
* 2259 10269
= 10270 1
+ 10265 10265
+ 10269 10269
= 10273 1
+ 10264 10265
+ 17 10275
+ 10268 10269
+ 117 10277
= 10278 118
= 10277 1
+ 10263 10265
+ 17 10281
+ 10267 10269
+ 117 10283
= 10284 118
= 10283 1
+ 8910 10265
+ 17 10287
+ 8160 10269
+ 117 10289
= 10290 118
= 10289 1
+ 17 8911
+ 17 10293
+ 17 10294
+ 117 10295
+ 117 8161
+ 117 10297
+ 117 10298
+ 132 10299
= 10300 1
+ 117 10294
+ 17 10302
+ 132 10298
+ 117 10304
= 10305 118
= 10304 1
+ 117 10293
+ 17 10308
+ 132 10297
+ 117 10310
= 10311 118
spec 8232 8911 8237
refl 10309
law 10314
subst 10312 10308 9960 10313 10315
spec 8232 10293 8237
subst 10307 10309 9961 10316 10317
refl 10303
law 10319
subst 10306 10302 9961 10318 10320
spec 8232 10294 8237
subst 10301 10303 9962 10321 10322
+ 117 10265
+ 117 10324
+ 132 10269
+ 132 10326
= 10327 133
= 10326 1
+ 117 10264
+ 17 10330
+ 132 10268
+ 117 10332
= 10333 118
= 10332 1
+ 117 10263
+ 17 10336
+ 132 10267
+ 117 10338
= 10339 118
spec 8232 8910 8237
refl 10337
law 10342
subst 10340 10336 10293 10341 10343
spec 8232 10263 8237
subst 10335 10337 10294 10344 10345
refl 10331
law 10347
subst 10334 10330 10294 10346 10348
spec 8232 10264 8237
subst 10329 10331 10295 10349 10350
refl 10325
law 10352
subst 10328 10324 10295 10351 10353
spec 10024 10265 10025
subst 10292 10325 10296 10354 10355
subst 10292 10296 9962 10323 10356
refl 10288
law 10358
subst 10291 10287 9962 10357 10359
+ 10267 1
+ 117 10022
= 10361 10362
spec 8105 8910 8106
spec 10363 10265 10364
subst 10286 10288 9963 10360 10365
refl 10282
law 10367
subst 10285 10281 9963 10366 10368
+ 10268 1
+ 117 10361
= 10370 10371
spec 8105 10263 8106
spec 10372 10265 10373
subst 10280 10282 9964 10369 10374
refl 10276
law 10376
subst 10279 10275 9964 10375 10377
+ 10269 1
+ 117 10370
= 10379 10380
spec 8105 10264 8106
spec 10381 10265 10382
subst 10274 10276 9965 10378 10383
* 51 10265
+ 10385 10385
* 51 10269
+ 10387 10387
= 10388 1
+ 10265 10385
+ 10269 10387
= 10391 10379
= 10387 1
* 51 10264
+ 9409 10394
* 51 10268
+ 289 10396
= 10397 1
+ 17 10394
+ 117 10396
= 10400 118
= 10396 1
* 51 10263
+ 9409 10403
* 51 10267
+ 289 10405
= 10406 1
+ 17 10403
+ 117 10405
= 10409 118
= 10405 1
* 51 8910
+ 9409 10412
* 51 8160
+ 289 10414
= 10415 1
+ 17 10412
+ 117 10414
= 10418 118
= 10414 1
* 51 133
+ 9655 55
= 10421 10422
spec 10192 117 10193
spec 10423 117 10424
subst 10420 9447 8910 9877 10425
refl 10417
law 10427
subst 10419 10412 8910 10426 10428
+ 1 10414
= 10415 10430
refl 10413
law 10432
subst 10431 9409 17 9452 10433
subst 10416 10417 10263 10429 10434
* 51 118
+ 289 55
= 10436 10437
spec 10192 17 10193
spec 10438 8910 10439
subst 10411 10413 10263 10435 10440
refl 10408
law 10442
subst 10410 10403 10263 10441 10443
+ 1 10405
= 10406 10445
refl 10404
law 10447
subst 10446 9409 17 9452 10448
subst 10407 10408 10264 10444 10449
spec 10438 10263 10439
subst 10402 10404 10264 10450 10451
refl 10399
law 10453
subst 10401 10394 10264 10452 10454
+ 1 10396
= 10397 10456
refl 10395
law 10458
subst 10457 9409 17 9452 10459
subst 10398 10399 10265 10455 10460
spec 10438 10264 10439
subst 10393 10395 10265 10461 10462
refl 10390
law 10464
subst 10392 10385 10265 10463 10465
+ 1 10387
= 10388 10467
refl 10386
law 10469
subst 10468 10385 10265 10463 10470
subst 10389 10390 10272 10466 10471
spec 9464 10265 9470
subst 10271 10386 10272 10472 10473
subst 10271 10272 9965 10384 10474
* 2259 630
* 2259 6980
= 10477 9462
= 6980 1
+ 8910 8905
+ 8160 8911
= 10481 1
+ 17 1013
+ 17 10483
+ 117 10484
+ 117 132
+ 117 10486
+ 117 10487
+ 132 10488
= 10489 1
+ 117 10483
+ 17 10491
+ 132 10487
+ 117 10493
= 10494 118
= 10493 1
+ 117 1013
+ 17 10497
+ 132 10486
+ 117 10499
= 10500 118
spec 8232 117 8237
refl 10498
law 10503
subst 10501 10497 10263 10502 10504
spec 8232 1013 8237
subst 10496 10498 10264 10505 10506
refl 10492
law 10508
subst 10495 10491 10264 10507 10509
spec 8232 10483 8237
subst 10490 10492 10265 10510 10511
+ 117 8905
+ 117 10513
+ 132 8911
+ 132 10515
= 10516 133
= 10515 1
+ 117 8904
+ 17 10519
+ 132 8910
+ 117 10521
= 10522 118
= 10521 1
+ 17 1069
+ 132 117
+ 117 10526
= 10527 118
= 133 8155
spec 15 117 2169
spec 10529 17 10530
refl 10525
law 10532
subst 10528 1069 1013 10531 10533
spec 8232 17 8237
subst 10524 10525 10483 10534 10535
refl 10520
law 10537
subst 10523 10519 10483 10536 10538
spec 8232 8904 8237
subst 10518 10520 10484 10539 10540
refl 10514
law 10542
subst 10517 10513 10484 10541 10543
spec 10024 8905 10025
subst 10482 10514 10485 10544 10545
subst 10482 10485 10265 10512 10546
+ 8910 629
+ 8160 6979
= 10549 10022
= 6979 1
= 6979 9532
refl 629
law 10553
subst 10552 409 2260 2326 10554
subst 10551 9428 8905 9486 10555
refl 10548
law 10557
subst 10550 629 8905 10556 10558
+ 1 6979
= 6980 10560
= 424 1
= 424 9891
refl 628
law 10564
subst 10563 287 2259 2321 10565
subst 10562 9439 8910 9879 10566
refl 630
law 10568
subst 10561 628 8910 10567 10569
subst 10479 10548 10480 10559 10570
subst 10479 10480 10265 10547 10571
refl 10476
law 10573
subst 10478 630 10265 10572 10574
* 1 6980
= 7769 10576
refl 7765
law 10578
subst 10577 287 2259 2321 10579
subst 10262 10476 10266 10575 10580
subst 10262 10266 9965 10475 10581
refl 7767
law 10583
subst 10261 7765 9965 10582 10584
subst 7772 10099 9966 10259 10585
subst 7772 9966 7790 10098 10586
subst 7772 7790 7768 9959 10587
* 287 6958
* 409 7066
+ 10589 10590
+ 10591 2193
= 2239 10592
imp 10593 89
all 10594
imp 10595 89
imp 10596 89
all 10597
imp 10598 89
* 287 411
* 409 643
+ 10600 10601
+ 7706 319
* 409 6989
+ 10589 10604
= 10605 1
+ 132 8175
+ 132 10607
+ 132 10608
+ 132 10609
+ 132 10610
+ 132 10611
+ 117 10612
+ 117 10613
+ 117 10614
+ 17 10615
+ 17 10616
+ 17 10617
+ 17 10618
+ 17 10619
+ 17 10620
+ 7794 348
= 1 10622
= 10622 1
+ 7803 319
+ 7821 348
= 10626 1
+ 7802 319
+ 17 10628
+ 7820 348
+ 117 10630
= 10631 118
= 10630 1
+ 7801 319
+ 17 10634
+ 7819 348
+ 117 10636
= 10637 118
= 10636 1
+ 7800 319
+ 17 10640
+ 7818 348
+ 117 10642
= 10643 118
= 10642 1
+ 7799 319
+ 17 10646
+ 7817 348
+ 117 10648
= 10649 118
= 10648 1
+ 7798 319
+ 17 10652
+ 7816 348
+ 117 10654
= 10655 118
= 10654 1
+ 7783 319
+ 17 10658
+ 7815 348
+ 117 10660
= 10661 118
= 10660 1
+ 7782 319
+ 117 10664
+ 7814 348
+ 132 10666
= 10667 133
= 10666 1
+ 7781 319
+ 117 10670
+ 7813 348
+ 132 10672
= 10673 133
= 10672 1
+ 7780 319
+ 117 10676
+ 7812 348
+ 132 10678
= 10679 133
= 10678 1
+ 7779 319
+ 132 10682
+ 7811 348
+ 319 10684
= 10685 7881
= 10684 1
+ 7778 319
+ 132 10688
+ 7810 348
+ 319 10690
= 10691 7881
= 10690 1
+ 7777 319
+ 132 10694
+ 7809 348
+ 319 10696
= 10697 7881
= 10696 1
+ 7776 319
+ 132 10700
+ 7808 348
+ 319 10702
= 10703 7881
= 10702 1
+ 7775 319
+ 132 10706
+ 7807 348
+ 319 10708
= 10709 7881
= 10708 1
+ 7774 319
+ 132 10712
+ 7806 348
+ 319 10714
= 10715 7881
= 10714 1
+ 7773 319
+ 319 10718
+ 7805 348
+ 348 10720
= 10721 7885
spec 7977 319 7983
refl 10719
law 10724
subst 10722 10718 7774 10723 10725
spec 7992 319 7993
subst 10717 10719 8175 10726 10727
refl 10713
law 10729
subst 10716 10712 8175 10728 10730
spec 8002 319 8008
subst 10711 10713 10607 10731 10732
refl 10707
law 10734
subst 10710 10706 10607 10733 10735
spec 8017 319 8018
subst 10705 10707 10608 10736 10737
refl 10701
law 10739
subst 10704 10700 10608 10738 10740
spec 8027 319 8028
subst 10699 10701 10609 10741 10742
refl 10695
law 10744
subst 10698 10694 10609 10743 10745
spec 8037 319 8038
subst 10693 10695 10610 10746 10747
refl 10689
law 10749
subst 10692 10688 10610 10748 10750
spec 8047 319 8048
subst 10687 10689 10611 10751 10752
refl 10683
law 10754
subst 10686 10682 10611 10753 10755
spec 8057 319 8058
subst 10681 10683 10612 10756 10757
refl 10677
law 10759
subst 10680 10676 10612 10758 10760
spec 8067 319 8074
subst 10675 10677 10613 10761 10762
refl 10671
law 10764
subst 10674 10670 10613 10763 10765
spec 8082 319 8083
subst 10669 10671 10614 10766 10767
refl 10665
law 10769
subst 10668 10664 10614 10768 10770
spec 8091 319 8092
subst 10663 10665 10615 10771 10772
refl 10659
law 10774
subst 10662 10658 10615 10773 10775
spec 8100 319 8107
subst 10657 10659 10616 10776 10777
refl 10653
law 10779
subst 10656 10652 10616 10778 10780
spec 8115 319 8116
subst 10651 10653 10617 10781 10782
refl 10647
law 10784
subst 10650 10646 10617 10783 10785
spec 8124 319 8125
subst 10645 10647 10618 10786 10787
refl 10641
law 10789
subst 10644 10640 10618 10788 10790
spec 8133 319 8134
subst 10639 10641 10619 10791 10792
refl 10635
law 10794
subst 10638 10634 10619 10793 10795
spec 8142 319 8143
subst 10633 10635 10620 10796 10797
refl 10629
law 10799
subst 10632 10628 10620 10798 10800
spec 8151 319 8152
subst 10627 10629 10621 10801 10802
= 10622 7968
refl 10603
law 10805
subst 10804 7706 7803 9954 10806
subst 10624 10625 10621 10803 10807
subst 10623 10603 10621 10808 10806
+ 17 10295
+ 17 10810
+ 17 10811
+ 10612 10812
+ 348 7806
+ 319 10814
+ 319 10815
+ 319 10816
+ 319 10817
+ 319 10818
+ 319 10819
+ 117 10299
+ 117 10821
+ 117 10822
+ 10820 10823
= 10824 1
+ 117 10611
+ 117 10826
+ 117 10827
+ 17 10828
+ 17 10829
+ 17 10830
+ 17 10831
+ 17 10832
+ 17 10833
+ 132 10834
+ 132 10819
+ 132 10836
+ 132 10837
+ 117 10838
+ 117 10839
+ 117 10840
+ 117 10841
+ 117 10842
+ 117 10843
+ 319 10844
= 10845 1
+ 132 10833
+ 17 10847
+ 319 10843
+ 117 10849
= 10850 118
= 10849 1
+ 132 10832
+ 17 10853
+ 319 10842
+ 117 10855
= 10856 118
= 10855 1
+ 132 10831
+ 17 10859
+ 319 10841
+ 117 10861
= 10862 118
= 10861 1
+ 132 10830
+ 17 10865
+ 319 10840
+ 117 10867
= 10868 118
= 10867 1
+ 132 10829
+ 17 10871
+ 319 10839
+ 117 10873
= 10874 118
= 10873 1
+ 132 10828
+ 17 10877
+ 319 10838
+ 117 10879
= 10880 118
= 10879 1
+ 132 10827
+ 117 10883
+ 319 10837
+ 132 10885
= 10886 133
= 10885 1
+ 132 10826
+ 117 10889
+ 319 10836
+ 132 10891
= 10892 133
spec 7883 10611 7890
refl 10890
law 10895
subst 10893 10889 10613 10894 10896
spec 7883 10826 7890
subst 10888 10890 10614 10897 10898
refl 10884
law 10900
subst 10887 10883 10614 10899 10901
spec 7883 10827 7890
subst 10882 10884 10615 10902 10903
refl 10878
law 10905
subst 10881 10877 10615 10904 10906
spec 8963 10828 8964
subst 10876 10878 10616 10907 10908
refl 10872
law 10910
subst 10875 10871 10616 10909 10911
spec 8963 10829 8964
subst 10870 10872 10617 10912 10913
refl 10866
law 10915
subst 10869 10865 10617 10914 10916
spec 8963 10830 8964
subst 10864 10866 10618 10917 10918
refl 10860
law 10920
subst 10863 10859 10618 10919 10921
spec 8963 10831 8964
subst 10858 10860 10619 10922 10923
refl 10854
law 10925
subst 10857 10853 10619 10924 10926
spec 8963 10832 8964
subst 10852 10854 10620 10927 10928
refl 10848
law 10930
subst 10851 10847 10620 10929 10931
spec 8963 10833 8964
subst 10846 10848 10621 10932 10933
+ 10611 10812
+ 132 10935
+ 10819 10823
+ 319 10937
= 10938 7881
= 10937 1
+ 117 10610
+ 117 10941
+ 117 10942
+ 17 10943
+ 17 10944
+ 17 10945
+ 17 10946
+ 17 10947
+ 17 10948
+ 132 10949
+ 132 10818
+ 132 10951
+ 132 10952
+ 117 10953
+ 117 10954
+ 117 10955
+ 117 10956
+ 117 10957
+ 117 10958
+ 319 10959
= 10960 1
+ 132 10948
+ 17 10962
+ 319 10958
+ 117 10964
= 10965 118
= 10964 1
+ 132 10947
+ 17 10968
+ 319 10957
+ 117 10970
= 10971 118
= 10970 1
+ 132 10946
+ 17 10974
+ 319 10956
+ 117 10976
= 10977 118
= 10976 1
+ 132 10945
+ 17 10980
+ 319 10955
+ 117 10982
= 10983 118
= 10982 1
+ 132 10944
+ 17 10986
+ 319 10954
+ 117 10988
= 10989 118
= 10988 1
+ 132 10943
+ 17 10992
+ 319 10953
+ 117 10994
= 10995 118
= 10994 1
+ 132 10942
+ 117 10998
+ 319 10952
+ 132 11000
= 11001 133
= 11000 1
+ 132 10941
+ 117 11004
+ 319 10951
+ 132 11006
= 11007 133
spec 7883 10610 7890
refl 11005
law 11010
subst 11008 11004 10826 11009 11011
spec 7883 10941 7890
subst 11003 11005 10827 11012 11013
refl 10999
law 11015
subst 11002 10998 10827 11014 11016
spec 7883 10942 7890
subst 10997 10999 10828 11017 11018
refl 10993
law 11020
subst 10996 10992 10828 11019 11021
spec 8963 10943 8964
subst 10991 10993 10829 11022 11023
refl 10987
law 11025
subst 10990 10986 10829 11024 11026
spec 8963 10944 8964
subst 10985 10987 10830 11027 11028
refl 10981
law 11030
subst 10984 10980 10830 11029 11031
spec 8963 10945 8964
subst 10979 10981 10831 11032 11033
refl 10975
law 11035
subst 10978 10974 10831 11034 11036
spec 8963 10946 8964
subst 10973 10975 10832 11037 11038
refl 10969
law 11040
subst 10972 10968 10832 11039 11041
spec 8963 10947 8964
subst 10967 10969 10833 11042 11043
refl 10963
law 11045
subst 10966 10962 10833 11044 11046
spec 8963 10948 8964
subst 10961 10963 10834 11047 11048
+ 10610 10812
+ 132 11050
+ 10818 10823
+ 319 11052
= 11053 7881
= 11052 1
+ 117 10609
+ 117 11056
+ 117 11057
+ 17 11058
+ 17 11059
+ 17 11060
+ 17 11061
+ 17 11062
+ 17 11063
+ 132 11064
+ 132 10817
+ 132 11066
+ 132 11067
+ 117 11068
+ 117 11069
+ 117 11070
+ 117 11071
+ 117 11072
+ 117 11073
+ 319 11074
= 11075 1
+ 132 11063
+ 17 11077
+ 319 11073
+ 117 11079
= 11080 118
= 11079 1
+ 132 11062
+ 17 11083
+ 319 11072
+ 117 11085
= 11086 118
= 11085 1
+ 132 11061
+ 17 11089
+ 319 11071
+ 117 11091
= 11092 118
= 11091 1
+ 132 11060
+ 17 11095
+ 319 11070
+ 117 11097
= 11098 118
= 11097 1
+ 132 11059
+ 17 11101
+ 319 11069
+ 117 11103
= 11104 118
= 11103 1
+ 132 11058
+ 17 11107
+ 319 11068
+ 117 11109
= 11110 118
= 11109 1
+ 132 11057
+ 117 11113
+ 319 11067
+ 132 11115
= 11116 133
= 11115 1
+ 132 11056
+ 117 11119
+ 319 11066
+ 132 11121
= 11122 133
spec 7883 10609 7890
refl 11120
law 11125
subst 11123 11119 10941 11124 11126
spec 7883 11056 7890
subst 11118 11120 10942 11127 11128
refl 11114
law 11130
subst 11117 11113 10942 11129 11131
spec 7883 11057 7890
subst 11112 11114 10943 11132 11133
refl 11108
law 11135
subst 11111 11107 10943 11134 11136
spec 8963 11058 8964
subst 11106 11108 10944 11137 11138
refl 11102
law 11140
subst 11105 11101 10944 11139 11141
spec 8963 11059 8964
subst 11100 11102 10945 11142 11143
refl 11096
law 11145
subst 11099 11095 10945 11144 11146
spec 8963 11060 8964
subst 11094 11096 10946 11147 11148
refl 11090
law 11150
subst 11093 11089 10946 11149 11151
spec 8963 11061 8964
subst 11088 11090 10947 11152 11153
refl 11084
law 11155
subst 11087 11083 10947 11154 11156
spec 8963 11062 8964
subst 11082 11084 10948 11157 11158
refl 11078
law 11160
subst 11081 11077 10948 11159 11161
spec 8963 11063 8964
subst 11076 11078 10949 11162 11163
+ 10609 10812
+ 132 11165
+ 10817 10823
+ 319 11167
= 11168 7881
= 11167 1
+ 117 10608
+ 117 11171
+ 117 11172
+ 17 11173
+ 17 11174
+ 17 11175
+ 17 11176
+ 17 11177
+ 17 11178
+ 132 11179
+ 132 10816
+ 132 11181
+ 132 11182
+ 117 11183
+ 117 11184
+ 117 11185
+ 117 11186
+ 117 11187
+ 117 11188
+ 319 11189
= 11190 1
+ 132 11178
+ 17 11192
+ 319 11188
+ 117 11194
= 11195 118
= 11194 1
+ 132 11177
+ 17 11198
+ 319 11187
+ 117 11200
= 11201 118
= 11200 1
+ 132 11176
+ 17 11204
+ 319 11186
+ 117 11206
= 11207 118
= 11206 1
+ 132 11175
+ 17 11210
+ 319 11185
+ 117 11212
= 11213 118
= 11212 1
+ 132 11174
+ 17 11216
+ 319 11184
+ 117 11218
= 11219 118
= 11218 1
+ 132 11173
+ 17 11222
+ 319 11183
+ 117 11224
= 11225 118
= 11224 1
+ 132 11172
+ 117 11228
+ 319 11182
+ 132 11230
= 11231 133
= 11230 1
+ 132 11171
+ 117 11234
+ 319 11181
+ 132 11236
= 11237 133
spec 7883 10608 7890
refl 11235
law 11240
subst 11238 11234 11056 11239 11241
spec 7883 11171 7890
subst 11233 11235 11057 11242 11243
refl 11229
law 11245
subst 11232 11228 11057 11244 11246
spec 7883 11172 7890
subst 11227 11229 11058 11247 11248
refl 11223
law 11250
subst 11226 11222 11058 11249 11251
spec 8963 11173 8964
subst 11221 11223 11059 11252 11253
refl 11217
law 11255
subst 11220 11216 11059 11254 11256
spec 8963 11174 8964
subst 11215 11217 11060 11257 11258
refl 11211
law 11260
subst 11214 11210 11060 11259 11261
spec 8963 11175 8964
subst 11209 11211 11061 11262 11263
refl 11205
law 11265
subst 11208 11204 11061 11264 11266
spec 8963 11176 8964
subst 11203 11205 11062 11267 11268
refl 11199
law 11270
subst 11202 11198 11062 11269 11271
spec 8963 11177 8964
subst 11197 11199 11063 11272 11273
refl 11193
law 11275
subst 11196 11192 11063 11274 11276
spec 8963 11178 8964
subst 11191 11193 11064 11277 11278
+ 10608 10812
+ 132 11280
+ 10816 10823
+ 319 11282
= 11283 7881
= 11282 1
+ 117 10607
+ 117 11286
+ 117 11287
+ 17 11288
+ 17 11289
+ 17 11290
+ 17 11291
+ 17 11292
+ 17 11293
+ 132 11294
+ 132 10815
+ 132 11296
+ 132 11297
+ 117 11298
+ 117 11299
+ 117 11300
+ 117 11301
+ 117 11302
+ 117 11303
+ 319 11304
= 11305 1
+ 132 11293
+ 17 11307
+ 319 11303
+ 117 11309
= 11310 118
= 11309 1
+ 132 11292
+ 17 11313
+ 319 11302
+ 117 11315
= 11316 118
= 11315 1
+ 132 11291
+ 17 11319
+ 319 11301
+ 117 11321
= 11322 118
= 11321 1
+ 132 11290
+ 17 11325
+ 319 11300
+ 117 11327
= 11328 118
= 11327 1
+ 132 11289
+ 17 11331
+ 319 11299
+ 117 11333
= 11334 118
= 11333 1
+ 132 11288
+ 17 11337
+ 319 11298
+ 117 11339
= 11340 118
= 11339 1
+ 132 11287
+ 117 11343
+ 319 11297
+ 132 11345
= 11346 133
= 11345 1
+ 132 11286
+ 117 11349
+ 319 11296
+ 132 11351
= 11352 133
spec 7883 10607 7890
refl 11350
law 11355
subst 11353 11349 11171 11354 11356
spec 7883 11286 7890
subst 11348 11350 11172 11357 11358
refl 11344
law 11360
subst 11347 11343 11172 11359 11361
spec 7883 11287 7890
subst 11342 11344 11173 11362 11363
refl 11338
law 11365
subst 11341 11337 11173 11364 11366
spec 8963 11288 8964
subst 11336 11338 11174 11367 11368
refl 11332
law 11370
subst 11335 11331 11174 11369 11371
spec 8963 11289 8964
subst 11330 11332 11175 11372 11373
refl 11326
law 11375
subst 11329 11325 11175 11374 11376
spec 8963 11290 8964
subst 11324 11326 11176 11377 11378
refl 11320
law 11380
subst 11323 11319 11176 11379 11381
spec 8963 11291 8964
subst 11318 11320 11177 11382 11383
refl 11314
law 11385
subst 11317 11313 11177 11384 11386
spec 8963 11292 8964
subst 11312 11314 11178 11387 11388
refl 11308
law 11390
subst 11311 11307 11178 11389 11391
spec 8963 11293 8964
subst 11306 11308 11179 11392 11393
+ 10607 10812
+ 132 11395
+ 10815 10823
+ 319 11397
= 11398 7881
= 11397 1
+ 17 9006
+ 17 11401
+ 17 11402
+ 17 11403
+ 17 11404
+ 17 11405
+ 132 11406
+ 132 10814
+ 132 11408
+ 132 11409
+ 117 11410
+ 117 11411
+ 117 11412
+ 117 11413
+ 117 11414
+ 117 11415
+ 319 11416
= 11417 1
+ 132 11405
+ 17 11419
+ 319 11415
+ 117 11421
= 11422 118
= 11421 1
+ 132 11404
+ 17 11425
+ 319 11414
+ 117 11427
= 11428 118
= 11427 1
+ 132 11403
+ 17 11431
+ 319 11413
+ 117 11433
= 11434 118
= 11433 1
+ 132 11402
+ 17 11437
+ 319 11412
+ 117 11439
= 11440 118
= 11439 1
+ 132 11401
+ 17 11443
+ 319 11411
+ 117 11445
= 11446 118
= 11445 1
+ 132 9006
+ 17 11449
+ 319 11410
+ 117 11451
= 11452 118
= 11451 1
+ 132 9005
+ 117 11455
+ 319 11409
+ 132 11457
= 11458 133
= 11457 1
+ 132 9004
+ 117 11461
+ 319 11408
+ 132 11463
= 11464 133
spec 7883 8175 7890
refl 11462
law 11467
subst 11465 11461 11286 11466 11468
spec 7883 9004 7890
subst 11460 11462 11287 11469 11470
refl 11456
law 11472
subst 11459 11455 11287 11471 11473
spec 7883 9005 7890
subst 11454 11456 11288 11474 11475
refl 11450
law 11477
subst 11453 11449 11288 11476 11478
spec 8963 9006 8964
subst 11448 11450 11289 11479 11480
refl 11444
law 11482
subst 11447 11443 11289 11481 11483
spec 8963 11401 8964
subst 11442 11444 11290 11484 11485
refl 11438
law 11487
subst 11441 11437 11290 11486 11488
spec 8963 11402 8964
subst 11436 11438 11291 11489 11490
refl 11432
law 11492
subst 11435 11431 11291 11491 11493
spec 8963 11403 8964
subst 11430 11432 11292 11494 11495
refl 11426
law 11497
subst 11429 11425 11292 11496 11498
spec 8963 11404 8964
subst 11424 11426 11293 11499 11500
refl 11420
law 11502
subst 11423 11419 11293 11501 11503
spec 8963 11405 8964
subst 11418 11420 11294 11504 11505
+ 8175 10812
+ 132 11507
+ 10814 10823
+ 319 11509
= 11510 7881
= 11509 1
+ 17 8159
+ 17 11513
+ 17 11514
+ 17 11515
+ 17 11516
+ 17 11517
+ 319 11518
+ 117 8174
+ 117 11520
+ 117 11521
+ 117 11522
+ 117 11523
+ 117 11524
+ 348 11525
= 11526 1
+ 319 11517
+ 17 11528
+ 348 11524
+ 117 11530
= 11531 118
= 11530 1
+ 319 11516
+ 17 11534
+ 348 11523
+ 117 11536
= 11537 118
= 11536 1
+ 319 11515
+ 17 11540
+ 348 11522
+ 117 11542
= 11543 118
= 11542 1
+ 319 11514
+ 17 11546
+ 348 11521
+ 117 11548
= 11549 118
= 11548 1
+ 319 11513
+ 17 11552
+ 348 11520
+ 117 11554
= 11555 118
= 11554 1
+ 17 9099
+ 348 8174
+ 117 11559
= 11560 118
= 11559 1
+ 348 8173
+ 132 11563
= 11564 133
= 11563 1
+ 348 8172
+ 132 11567
= 11568 133
spec 7947 7774 7953
refl 9112
law 11571
subst 11569 9111 9004 11570 11572
spec 7947 7934 7953
subst 11566 9112 9005 11573 11574
refl 9106
law 11576
subst 11565 9105 9005 11575 11577
spec 7947 8158 7953
subst 11562 9106 9006 11578 11579
refl 11558
law 11581
subst 11561 9099 9006 11580 11582
spec 8549 8159 8550
subst 11557 11558 11401 11583 11584
refl 11553
law 11586
subst 11556 11552 11401 11585 11587
spec 8549 11513 8550
subst 11551 11553 11402 11588 11589
refl 11547
law 11591
subst 11550 11546 11402 11590 11592
spec 8549 11514 8550
subst 11545 11547 11403 11593 11594
refl 11541
law 11596
subst 11544 11540 11403 11595 11597
spec 8549 11515 8550
subst 11539 11541 11404 11598 11599
refl 11535
law 11601
subst 11538 11534 11404 11600 11602
spec 8549 11516 8550
subst 11533 11535 11405 11603 11604
refl 11529
law 11606
subst 11532 11528 11405 11605 11607
spec 8549 11517 8550
subst 11527 11529 11406 11608 11609
+ 7774 10812
+ 319 11611
+ 7806 10823
+ 348 11613
= 11614 7885
= 11613 1
+ 17 9154
+ 17 11617
+ 17 11618
+ 17 11619
+ 17 11620
+ 17 11621
+ 319 11622
+ 117 9777
+ 117 11624
+ 117 11625
+ 117 11626
+ 117 11627
+ 117 11628
+ 348 11629
= 11630 1
+ 319 11621
+ 17 11632
+ 348 11628
+ 117 11634
= 11635 118
= 11634 1
+ 319 11620
+ 17 11638
+ 348 11627
+ 117 11640
= 11641 118
= 11640 1
+ 319 11619
+ 17 11644
+ 348 11626
+ 117 11646
= 11647 118
= 11646 1
+ 319 11618
+ 17 11650
+ 348 11625
+ 117 11652
= 11653 118
= 11652 1
+ 319 11617
+ 17 11656
+ 348 11624
+ 117 11658
= 11659 118
= 11658 1
+ 17 9174
+ 117 9778
= 11663 118
refl 11662
law 11665
subst 11664 9174 8159 9796 11666
spec 8549 9154 8550
subst 11661 11662 11513 11667 11668
refl 11657
law 11670
subst 11660 11656 11513 11669 11671
spec 8549 11617 8550
subst 11655 11657 11514 11672 11673
refl 11651
law 11675
subst 11654 11650 11514 11674 11676
spec 8549 11618 8550
subst 11649 11651 11515 11677 11678
refl 11645
law 11680
subst 11648 11644 11515 11679 11681
spec 8549 11619 8550
subst 11643 11645 11516 11682 11683
refl 11639
law 11685
subst 11642 11638 11516 11684 11686
spec 8549 11620 8550
subst 11637 11639 11517 11687 11688
refl 11633
law 11690
subst 11636 11632 11517 11689 11691
spec 8549 11621 8550
subst 11631 11633 11518 11692 11693
+ 7773 10812
+ 319 11695
+ 7805 10823
+ 348 11697
= 11698 7885
= 11697 1
+ 17 9227
+ 17 11701
+ 17 11702
+ 17 11703
+ 17 11704
+ 17 11705
+ 319 11706
+ 117 9805
+ 117 11708
+ 117 11709
+ 117 11710
+ 117 11711
+ 117 11712
+ 348 11713
= 11714 1
+ 319 11705
+ 17 11716
+ 348 11712
+ 117 11718
= 11719 118
= 11718 1
+ 319 11704
+ 17 11722
+ 348 11711
+ 117 11724
= 11725 118
= 11724 1
+ 319 11703
+ 17 11728
+ 348 11710
+ 117 11730
= 11731 118
= 11730 1
+ 319 11702
+ 17 11734
+ 348 11709
+ 117 11736
= 11737 118
= 11736 1
+ 319 11701
+ 17 11740
+ 348 11708
+ 117 11742
= 11743 118
= 11742 1
+ 17 9247
+ 117 9806
= 11747 118
refl 11746
law 11749
subst 11748 9247 9154 9824 11750
spec 8549 9227 8550
subst 11745 11746 11617 11751 11752
refl 11741
law 11754
subst 11744 11740 11617 11753 11755
spec 8549 11701 8550
subst 11739 11741 11618 11756 11757
refl 11735
law 11759
subst 11738 11734 11618 11758 11760
spec 8549 11702 8550
subst 11733 11735 11619 11761 11762
refl 11729
law 11764
subst 11732 11728 11619 11763 11765
spec 8549 11703 8550
subst 11727 11729 11620 11766 11767
refl 11723
law 11769
subst 11726 11722 11620 11768 11770
spec 8549 11704 8550
subst 11721 11723 11621 11771 11772
refl 11717
law 11774
subst 11720 11716 11621 11773 11775
spec 8549 11705 8550
subst 11715 11717 11622 11776 11777
+ 319 10812
+ 319 11779
+ 348 10823
+ 348 11781
= 11782 7885
= 11781 1
+ 319 10811
+ 17 11785
+ 348 10822
+ 117 11787
= 11788 118
= 11787 1
+ 319 10810
+ 17 11791
+ 348 10821
+ 117 11793
= 11794 118
= 11793 1
+ 319 10295
+ 17 11797
+ 348 10299
+ 117 11799
= 11800 118
= 11799 1
+ 319 10294
+ 17 11803
+ 348 10298
+ 117 11805
= 11806 118
= 11805 1
+ 319 10293
+ 17 11809
+ 348 10297
+ 117 11811
= 11812 118
= 11811 1
+ 17 9307
+ 117 9826
= 11816 118
refl 11815
law 11818
subst 11817 9307 9227 9845 11819
spec 8549 8911 8550
subst 11814 11815 11701 11820 11821
refl 11810
law 11823
subst 11813 11809 11701 11822 11824
spec 8549 10293 8550
subst 11808 11810 11702 11825 11826
refl 11804
law 11828
subst 11807 11803 11702 11827 11829
spec 8549 10294 8550
subst 11802 11804 11703 11830 11831
refl 11798
law 11833
subst 11801 11797 11703 11832 11834
spec 8549 10295 8550
subst 11796 11798 11704 11835 11836
refl 11792
law 11838
subst 11795 11791 11704 11837 11839
spec 8549 10810 8550
subst 11790 11792 11705 11840 11841
refl 11786
law 11843
subst 11789 11785 11705 11842 11844
spec 8549 10811 8550
subst 11784 11786 11706 11845 11846
refl 11780
law 11848
subst 11783 11779 11706 11847 11849
spec 7977 10812 7983
subst 11700 11780 11707 11850 11851
subst 11700 11707 11622 11778 11852
refl 11696
law 11854
subst 11699 11695 11622 11853 11855
spec 7992 10812 7993
subst 11616 11696 11623 11856 11857
subst 11616 11623 11518 11694 11858
refl 11612
law 11860
subst 11615 11611 11518 11859 11861
+ 10814 1
+ 348 7990
= 11863 11864
spec 7981 7774 7982
spec 11865 10812 11866
subst 11512 11612 11519 11862 11867
subst 11512 11519 11406 11610 11868
refl 11508
law 11870
subst 11511 11507 11406 11869 11871
+ 10815 1
+ 319 11863
= 11873 11874
spec 8006 8175 8007
spec 11875 10812 11876
subst 11400 11508 11407 11872 11877
subst 11400 11407 11294 11506 11878
refl 11396
law 11880
subst 11399 11395 11294 11879 11881
+ 10816 1
+ 319 11873
= 11883 11884
spec 8006 10607 8007
spec 11885 10812 11886
subst 11285 11396 11295 11882 11887
subst 11285 11295 11179 11394 11888
refl 11281
law 11890
subst 11284 11280 11179 11889 11891
+ 10817 1
+ 319 11883
= 11893 11894
spec 8006 10608 8007
spec 11895 10812 11896
subst 11170 11281 11180 11892 11897
subst 11170 11180 11064 11279 11898
refl 11166
law 11900
subst 11169 11165 11064 11899 11901
+ 10818 1
+ 319 11893
= 11903 11904
spec 8006 10609 8007
spec 11905 10812 11906
subst 11055 11166 11065 11902 11907
subst 11055 11065 10949 11164 11908
refl 11051
law 11910
subst 11054 11050 10949 11909 11911
+ 10819 1
+ 319 11903
= 11913 11914
spec 8006 10610 8007
spec 11915 10812 11916
subst 10940 11051 10950 11912 11917
subst 10940 10950 10834 11049 11918
refl 10936
law 11920
subst 10939 10935 10834 11919 11921
+ 10820 1
+ 319 11913
= 11923 11924
spec 8006 10611 8007
spec 11925 10812 11926
subst 10825 10936 10835 11922 11927
subst 10825 10835 10621 10934 11928
+ 10612 10601
+ 10820 10604
= 11931 11923
= 10604 1
* 2260 10483
* 2260 10487
= 11935 1
+ 17 10265
+ 10483 11937
+ 117 10269
+ 10487 11939
= 11940 1
+ 1013 11937
+ 17 11942
+ 10486 11939
+ 117 11944
= 11945 118
= 11944 1
+ 117 11937
+ 17 11948
+ 132 11939
+ 117 11950
= 11951 118
= 11950 1
+ 17 10324
+ 117 10326
= 11955 118
refl 11954
law 11957
subst 11956 10324 10295 10351 11958
spec 8232 10265 8237
subst 11953 11954 10810 11959 11960
refl 11949
law 11962
subst 11952 11948 10810 11961 11963
+ 10486 1
= 11965 8231
spec 8105 117 8106
spec 11966 11937 11967
subst 11947 11949 10811 11964 11968
refl 11943
law 11970
subst 11946 11942 10811 11969 11971
+ 10487 1
+ 117 11965
= 11973 11974
spec 8105 1013 8106
spec 11975 11937 11976
subst 11941 11943 10812 11972 11977
* 51 10483
* 2259 10483
+ 11979 11980
* 51 10487
* 2259 10487
+ 11982 11983
= 11984 1
+ 10483 11980
+ 10487 11983
= 11987 11973
= 11983 1
+ 10483 10483
+ 10487 10487
= 11991 1
+ 1013 10483
+ 17 11993
+ 10486 10487
+ 117 11995
= 11996 118
= 11995 1
spec 11966 10483 11967
subst 11998 10492 10265 10510 11999
refl 11994
law 12001
subst 11997 11993 10265 12000 12002
spec 11975 10483 11976
subst 11992 11994 11937 12003 12004
+ 11979 11979
+ 11982 11982
= 12007 1
+ 10483 11979
+ 10487 11982
= 12010 11973
= 11982 1
* 51 1013
+ 9409 12013
* 51 10486
+ 289 12015
= 12016 1
+ 17 12013
+ 117 12015
= 12019 118
= 12015 1
+ 9409 289
+ 289 9655
= 12023 1
+ 17 289
+ 117 9655
= 12026 118
refl 12025
law 12028
subst 12027 289 117 9868 12029
= 12023 9872
refl 12022
law 12032
subst 12031 9409 17 9452 12033
subst 12024 12025 1013 12030 12034
spec 10438 117 10439
subst 12021 12022 1013 12035 12036
refl 12018
law 12038
subst 12020 12013 1013 12037 12039
+ 1 12015
= 12016 12041
refl 12014
law 12043
subst 12042 9409 17 9452 12044
subst 12017 12018 10483 12040 12045
spec 10438 1013 10439
subst 12012 12014 10483 12046 12047
refl 12009
law 12049
subst 12011 11979 10483 12048 12050
+ 1 11982
= 12007 12052
refl 12006
law 12054
subst 12053 11979 10483 12048 12055
subst 12008 12009 11990 12051 12056
spec 9464 10483 9470
subst 11989 12006 11990 12057 12058
subst 11989 11990 11937 12005 12059
refl 11986
law 12061
subst 11988 11980 11937 12060 12062
+ 1 11983
= 11984 12064
refl 11981
law 12066
subst 12065 11979 10483 12048 12067
subst 11985 11986 11938 12063 12068
spec 9483 10483 9484
subst 11936 11981 11938 12069 12070
subst 11936 11938 10812 11978 12071
* 2260 643
* 2260 6989
= 12074 2266
= 6989 1
= 6989 133
= 628 1
= 628 9532
refl 642
law 12080
subst 12079 287 2259 2321 12081
subst 12078 9437 8904 9472 12082
refl 643
law 12084
subst 12077 642 8904 12083 12085
subst 12076 10519 10483 10536 12086
refl 12073
law 12088
subst 12075 643 10483 12087 12089
* 1 6989
= 10604 12091
refl 10601
law 12093
subst 12092 409 2260 2326 12094
subst 11933 12073 11934 12090 12095
subst 11933 11934 10812 12072 12096
refl 11930
law 12098
subst 11932 10601 10812 12097 12099
+ 1 10604
= 10605 12101
= 10589 1
* 2259 8424
* 2259 8437
= 12105 1
+ 8424 8424
+ 8437 8437
= 12108 1
+ 8423 8424
+ 132 12110
+ 8436 8437
+ 319 12112
= 12113 7881
= 12112 1
+ 8422 8424
+ 132 12116
+ 8435 8437
+ 319 12118
= 12119 7881
= 12118 1
+ 7773 8424
+ 132 12122
+ 7805 8437
+ 319 12124
= 12125 7881
= 12124 1
+ 319 7777
+ 348 7809
= 12129 1
+ 319 7776
+ 132 12131
+ 348 7808
+ 319 12133
= 12134 7881
= 12133 1
+ 319 7775
+ 132 12137
+ 348 7807
+ 319 12139
= 12140 7881
spec 8516 7774 8517
refl 12138
law 12143
subst 12141 12137 10607 12142 12144
spec 8516 7775 8517
subst 12136 12138 10608 12145 12146
refl 12132
law 12148
subst 12135 12131 10608 12147 12149
spec 8516 7776 8517
subst 12130 12132 10609 12150 12151
+ 319 8497
+ 348 8499
= 12154 7885
refl 12153
law 12156
subst 12155 8497 7777 8528 12157
spec 7977 8424 7983
subst 12127 12153 12128 12158 12159
subst 12127 12128 10609 12152 12160
refl 12123
law 12162
subst 12126 12122 10609 12161 12163
+ 8435 1
+ 319 7975
= 12165 12166
spec 8006 7773 8007
spec 12167 8424 12168
subst 12121 12123 10610 12164 12169
refl 12117
law 12171
subst 12120 12116 10610 12170 12172
+ 8436 1
+ 319 12165
= 12174 12175
spec 8006 8422 8007
spec 12176 8424 12177
subst 12115 12117 10611 12173 12178
refl 12111
law 12180
subst 12114 12110 10611 12179 12181
+ 8437 1
+ 319 12174
= 12183 12184
spec 8006 8423 8007
spec 12185 8424 12186
subst 12109 12111 10612 12182 12187
* 51 8424
+ 12189 12189
* 51 8437
+ 12191 12191
= 12192 1
+ 8424 12189
+ 8437 12191
= 12195 12183
= 12191 1
* 51 8423
+ 9655 12198
* 51 8436
+ 9658 12200
= 12201 1
+ 132 12198
+ 319 12200
= 12204 7881
= 12200 1
* 51 8422
+ 9655 12207
* 51 8435
+ 9658 12209
= 12210 1
+ 132 12207
+ 319 12209
= 12213 7881
= 12209 1
* 51 7773
+ 9655 12216
* 51 7805
+ 9658 12218
= 12219 1
+ 132 12216
+ 319 12218
= 12222 7881
= 12218 1
* 51 7885
+ 9905 55
= 12225 12226
spec 10192 319 10193
spec 12227 319 12228
subst 12224 9694 7773 9925 12229
refl 12221
law 12231
subst 12223 12216 7773 12230 12232
+ 1 12218
= 12219 12234
refl 12217
law 12236
subst 12235 9655 132 9699 12237
subst 12220 12221 8422 12233 12238
spec 10188 7773 10194
subst 12215 12217 8422 12239 12240
refl 12212
law 12242
subst 12214 12207 8422 12241 12243
+ 1 12209
= 12210 12245
refl 12208
law 12247
subst 12246 9655 132 9699 12248
subst 12211 12212 8423 12244 12249
spec 10188 8422 10194
subst 12206 12208 8423 12250 12251
refl 12203
law 12253
subst 12205 12198 8423 12252 12254
+ 1 12200
= 12201 12256
refl 12199
law 12258
subst 12257 9655 132 9699 12259
subst 12202 12203 8424 12255 12260
spec 10188 8423 10194
subst 12197 12199 8424 12261 12262
refl 12194
law 12264
subst 12196 12189 8424 12263 12265
+ 1 12191
= 12192 12267
refl 12190
law 12269
subst 12268 12189 8424 12263 12270
subst 12193 12194 12107 12266 12271
spec 9464 8424 9470
subst 12106 12190 12107 12272 12273
subst 12106 12107 10612 12188 12274
* 2259 411
* 2259 6958
= 12277 9462
= 6958 1
+ 7773 8161
+ 7805 7774
= 12281 1
+ 319 8785
+ 348 8787
= 12284 7885
refl 12283
law 12286
subst 12285 8785 8585 8812 12287
spec 7977 8161 7983
subst 12282 12283 8658 12288 12289
subst 12282 8658 8424 8685 12290
+ 7773 410
+ 7805 6957
= 12293 7975
= 6957 1
= 6957 9755
refl 410
law 12297
subst 12296 409 2260 2326 12298
subst 12295 9675 8161 9721 12299
refl 12292
law 12301
subst 12294 410 8161 12300 12302
+ 1 6957
= 6958 12304
= 1178 1
= 1178 9939
refl 408
law 12308
subst 12307 287 2259 2321 12309
subst 12306 9686 7773 9927 12310
refl 411
law 12312
subst 12305 408 7773 12311 12313
subst 12279 12292 12280 12303 12314
subst 12279 12280 8424 12291 12315
refl 12276
law 12317
subst 12278 411 8424 12316 12318
* 1 6958
= 10589 12320
refl 10600
law 12322
subst 12321 287 2259 2321 12323
subst 12103 12276 12104 12319 12324
subst 12103 12104 10612 12275 12325
refl 10602
law 12327
subst 12102 10600 10612 12326 12328
subst 10606 11930 10813 12100 12329
subst 10606 10813 10621 11929 12330
subst 10606 10621 10603 10809 12331
+ 7766 1167
* 409 1179
+ 12334 1169
= 12333 12335
imp 12336 89
all 12337
imp 12338 89
imp 12339 89
all 12340
imp 12341 89
* 287 1166
+ 12343 1167
+ 10600 1169
= 12344 12345
imp 12346 89
all 12347
imp 12348 89
imp 12349 89
all 12350
imp 12351 89
* 287 7057
+ 12353 2191
+ 10589 2193
= 12354 12355
imp 12356 89
all 12357
imp 12358 89
imp 12359 89
all 12360
imp 12361 89
+ 7770 2191
= 12363 2194
imp 12364 89
all 12365
imp 12366 89
imp 12367 89
all 12368
imp 12369 89
+ 12353 7770
+ 12371 2191
+ 10589 17
+ 12373 2193
= 12372 12374
imp 12375 89
all 12376
imp 12377 89
imp 12378 89
all 12379
imp 12380 89
imp 12370 12381
imp 12362 12382
* 287 1458
+ 12384 1684
+ 12343 1686
= 12385 12386
imp 12387 89
all 12388
imp 12389 89
imp 12390 89
all 12391
imp 12392 89
+ 12384 117
+ 12394 1684
+ 12343 17
+ 12396 1686
= 12395 12397
imp 12398 89
all 12399
imp 12400 89
imp 12401 89
all 12402
imp 12403 89
imp 2221 12404
imp 12393 12405
all 12406
* 409 337
+ 7181 12408
* 287 12409
+ 12410 2900
= 12411 5074
imp 12412 89
all 12413
imp 12414 89
imp 12415 89
all 12416
imp 12417 89
+ 117 2900
= 12419 2913
imp 12420 89
all 12421
imp 12422 89
imp 12423 89
all 12424
imp 12425 89
+ 12410 117
+ 12427 2900
+ 138 2902
= 12428 12429
imp 12430 89
all 12431
imp 12432 89
imp 12433 89
all 12434
imp 12435 89
imp 12426 12436
imp 12418 12437
all 12438
all 12439
+ 319 1430
= 12441 1445
imp 12442 89
all 12443
imp 12444 89
imp 12445 89
all 12446
imp 12447 89
+ 117 1430
= 12449 1492
imp 12450 89
all 12451
imp 12452 89
imp 12453 89
all 12454
imp 12455 89
+ 1359 1430
+ 138 1432
= 12457 12458
imp 12459 89
all 12460
imp 12461 89
imp 12462 89
all 12463
imp 12464 89
imp 12456 12465
imp 12448 12466
all 12467
all 12468
all 12469
spec 1374 348 2169
spec 12470 10600 12471
spec 12440 7765 12472
spec 12407 10601 12473
spec 12383 7766 12474
+ 411 1169
= 1168 12476
imp 12477 89
all 12478
imp 12479 89
imp 12480 89
all 12481
imp 12482 89
+ 287 1167
+ 287 1169
= 12484 12485
imp 12486 89
all 12487
imp 12488 89
imp 12489 89
all 12490
imp 12491 89
+ 287 2191
+ 287 2193
= 12493 12494
imp 12495 89
all 12496
imp 12497 89
imp 12498 89
all 12499
imp 12500 89
+ 7057 2191
= 12502 2194
imp 12503 89
all 12504
imp 12505 89
imp 12506 89
all 12507
imp 12508 89
+ 642 2193
= 12354 12510
imp 12511 89
all 12512
imp 12513 89
imp 12514 89
all 12515
imp 12516 89
imp 12509 12517
imp 12501 12518
+ 287 1684
+ 287 1686
= 12520 12521
imp 12522 89
all 12523
imp 12524 89
imp 12525 89
all 12526
imp 12527 89
+ 628 1684
+ 642 1686
= 12529 12530
imp 12531 89
all 12532
imp 12533 89
imp 12534 89
all 12535
imp 12536 89
imp 2221 12537
imp 12528 12538
all 12539
+ 287 2900
= 12541 5074
imp 12542 89
all 12543
imp 12544 89
imp 12545 89
all 12546
imp 12547 89
+ 628 2900
+ 151 2902
= 12549 12550
imp 12551 89
all 12552
imp 12553 89
imp 12554 89
all 12555
imp 12556 89
imp 12426 12557
imp 12548 12558
all 12559
all 12560
+ 1407 1430
+ 151 1432
= 12562 12563
imp 12564 89
all 12565
imp 12566 89
imp 12567 89
all 12568
imp 12569 89
imp 12456 12570
imp 12448 12571
all 12572
all 12573
all 12574
spec 1422 348 2169
spec 12575 287 12576
spec 12561 287 12577
spec 12540 411 12578
spec 12519 630 12579
= 2239 2194
imp 12581 89
all 12582
imp 12583 89
imp 12584 89
all 12585
imp 12586 89
spec 1294 348 2169
spec 12587 287 12588
mp 12492 12580 12589
+ 117 1167
= 12591 12476
imp 12592 89
all 12593
imp 12594 89
imp 12595 89
all 12596
imp 12597 89
= 12502 2240
imp 12599 89
all 12600
imp 12601 89
imp 12602 89
all 12603
imp 12604 89
+ 132 2191
= 12606 2194
imp 12607 89
all 12608
imp 12609 89
imp 12610 89
all 12611
imp 12612 89
imp 12613 12509
imp 12605 12614
+ 1458 1684
= 12616 1687
imp 12617 89
all 12618
imp 12619 89
imp 12620 89
all 12621
imp 12622 89
= 12616 1699
imp 12624 89
all 12625
imp 12626 89
imp 12627 89
all 12628
imp 12629 89
imp 2221 12630
imp 12623 12631
all 12632
= 7736 2913
imp 12634 89
all 12635
imp 12636 89
imp 12637 89
all 12638
imp 12639 89
imp 12426 12640
imp 7743 12641
all 12642
all 12643
spec 1140 348 2169
spec 12644 411 12645
spec 12633 5 12646
spec 12615 630 12647
mp 1199 2169 2169
intro 12649
intro 12650
mp 1209 2169 12651
intro 12652
dne 12653
mp 1199 12648 12654
+ 6958 2191
= 12656 2194
imp 12657 89
all 12658
imp 12659 89
imp 12660 89
all 12661
imp 12662 89
+ 6958 2193
= 2239 12664
imp 12665 89
all 12666
imp 12667 89
imp 12668 89
all 12669
imp 12670 89
imp 12663 12671
+ 17 1684
= 12673 1687
imp 12674 89
all 12675
imp 12676 89
imp 12677 89
all 12678
imp 12679 89
imp 2221 12680
all 12681
spec 1059 348 2169
spec 12682 630 12683
spec 12672 5 12684
mp 1807 2169 2169
intro 12686
intro 12687
mp 1817 2169 12688
intro 12689
dne 12690
mp 1807 12685 12691
mp 12598 12655 12692
mp 12483 12590 12693
mp 12352 12475 12694
+ 1179 1169
= 1808 12696
imp 12697 89
all 12698
imp 12699 89
imp 12700 89
all 12701
imp 12702 89
+ 409 1167
+ 409 1169
= 12704 12705
imp 12706 89
all 12707
imp 12708 89
imp 12709 89
all 12710
imp 12711 89
+ 409 2191
+ 409 2193
= 12713 12714
imp 12715 89
all 12716
imp 12717 89
imp 12718 89
all 12719
imp 12720 89
+ 6967 2191
= 12722 2194
imp 12723 89
all 12724
imp 12725 89
imp 12726 89
all 12727
imp 12728 89
+ 629 2193
= 12363 12730
imp 12731 89
all 12732
imp 12733 89
imp 12734 89
all 12735
imp 12736 89
imp 12729 12737
imp 12721 12738
+ 409 1684
+ 409 1686
= 12740 12741
imp 12742 89
all 12743
imp 12744 89
imp 12745 89
all 12746
imp 12747 89
+ 6979 1684
+ 629 1686
= 12749 12750
imp 12751 89
all 12752
imp 12753 89
imp 12754 89
all 12755
imp 12756 89
imp 2221 12757
imp 12748 12758
all 12759
+ 409 2900
= 12761 5074
imp 12762 89
all 12763
imp 12764 89
imp 12765 89
all 12766
imp 12767 89
+ 6979 2900
= 12769 12550
imp 12770 89
all 12771
imp 12772 89
imp 12773 89
all 12774
imp 12775 89
imp 12426 12776
imp 12768 12777
all 12778
all 12779
spec 12575 409 12576
spec 12780 409 12781
spec 12760 643 12782
spec 12739 425 12783
spec 12587 409 12588
mp 12712 12784 12785
+ 425 1169
= 1180 12787
imp 12788 89
all 12789
imp 12790 89
imp 12791 89
all 12792
imp 12793 89
+ 7066 2191
= 12795 2194
imp 12796 89
all 12797
imp 12798 89
imp 12799 89
all 12800
imp 12801 89
+ 7066 2193
= 2239 12803
imp 12804 89
all 12805
imp 12806 89
imp 12807 89
all 12808
imp 12809 89
imp 12802 12810
spec 12682 425 12683
spec 12811 643 12812
+ 17 1167
= 12814 12787
imp 12815 89
all 12816
imp 12817 89
imp 12818 89
all 12819
imp 12820 89
= 12795 3999
imp 12822 89
all 12823
imp 12824 89
imp 12825 89
all 12826
imp 12827 89
+ 117 2191
= 12829 2194
imp 12830 89
all 12831
imp 12832 89
imp 12833 89
all 12834
imp 12835 89
imp 12836 12802
imp 12828 12837
+ 1469 1684
= 12839 1687
imp 12840 89
all 12841
imp 12842 89
imp 12843 89
all 12844
imp 12845 89
= 12839 1699
imp 12847 89
all 12848
imp 12849 89
imp 12850 89
all 12851
imp 12852 89
imp 2221 12853
imp 12846 12854
all 12855
spec 12644 425 12645
spec 12856 1 12857
spec 12838 643 12858
mp 1207 2169 2169
intro 12860
intro 12861
mp 1209 2169 12862
intro 12863
dne 12864
mp 1207 12859 12865
+ 6967 2193
= 2239 12867
imp 12868 89
all 12869
imp 12870 89
imp 12871 89
all 12872
imp 12873 89
imp 12729 12874
spec 12682 643 12683
spec 12875 1 12876
mp 1815 2169 2169
intro 12878
intro 12879
mp 1817 2169 12880
intro 12881
dne 12882
mp 1815 12877 12883
mp 12821 12866 12884
mp 12794 12813 12885
mp 12703 12786 12886
mp 12342 12695 12887
subst 10599 10602 10603 12332 12888
subst 7764 7767 7768 10588 12889
mp 7682 7750 12890
mp 7645 7663 12891
mp 1792 2169 2169
intro 12893
intro 12894
mp 1798 2169 12895
intro 12896
dne 12897
mp 1792 12892 12898
mp 1151 2169 3941
intro 12900
dne 12901
mp 1145 12899 12902
mp 1819 2169 12903
+ 348 1167
= 12905 1181
imp 12906 89
all 12907
imp 12908 89
imp 12909 89
all 12910
imp 12911 89
+ 355 2191
= 12913 2194
imp 12914 89
all 12915
imp 12916 89
imp 12917 89
all 12918
imp 12919 89
= 452 330
imp 12921 89
all 12922
imp 12923 89
= 319 1
imp 2209 12925
imp 12924 12926
imp 12920 12927
spec 2233 132 2234
spec 12928 17 12929
+ 1164 408
+ 12931 7791
+ 12932 348
+ 12933 1167
+ 12932 132
+ 12935 1169
= 12934 12936
imp 12937 89
all 12938
imp 12939 89
imp 12940 89
all 12941
imp 12942 89
+ 17 355
+ 12944 2191
+ 17 319
+ 12946 2193
= 12945 12947
imp 12948 89
all 12949
imp 12950 89
imp 12951 89
all 12952
imp 12953 89
+ 319 2193
= 12913 12955
imp 12956 89
all 12957
imp 12958 89
imp 12959 89
all 12960
imp 12961 89
imp 12954 12962
+ 408 628
+ 410 629
+ 12964 12965
+ 7683 1684
= 12967 7709
imp 12968 89
all 12969
imp 12970 89
imp 12971 89
all 12972
imp 12973 89
+ 330 1684
= 12975 1687
imp 12976 89
all 12977
imp 12978 89
imp 12979 89
all 12980
imp 12981 89
imp 12974 12982
all 12983
spec 7746 132 7747
spec 12984 17 12985
spec 12963 12966 12986
+ 1468 1178
+ 12988 7664
+ 12989 355
+ 12990 2191
= 12991 2194
imp 12992 89
all 12993
imp 12994 89
imp 12995 89
all 12996
imp 12997 89
* 287 643
+ 12999 411
+ 12966 17
* 287 6989
+ 13002 6958
= 13003 1
+ 117 8424
+ 117 13005
+ 17 13006
+ 17 13007
+ 17 13008
+ 17 13009
+ 1178 424
+ 13011 7703
+ 13012 117
= 1 13013
= 13013 1
+ 13009 17
+ 132 8437
+ 132 13017
+ 117 13018
+ 117 13019
+ 117 13020
+ 13021 117
= 13022 1
+ 13008 17
+ 17 13024
+ 13020 117
+ 117 13026
= 13027 118
= 13026 1
+ 13007 17
+ 17 13030
+ 13019 117
+ 117 13032
= 13033 118
= 13032 1
+ 13006 17
+ 17 13036
+ 13018 117
+ 117 13038
= 13039 118
= 13038 1
+ 17 13005
+ 117 13042
spec 8232 13005 8237
+ 13005 17
+ 117 13045
+ 13017 117
+ 132 13047
= 13048 133
= 13047 1
+ 17 8424
+ 117 13051
spec 8232 8424 8237
+ 8424 17
+ 117 13054
+ 8437 117
+ 132 13056
= 13057 133
= 13056 1
+ 17 8423
+ 132 13060
spec 8963 8423 8964
+ 8423 17
+ 132 13063
+ 8436 117
+ 319 13065
= 13066 7881
= 13065 1
+ 17 8422
+ 132 13069
spec 8963 8422 8964
+ 8422 17
+ 132 13072
+ 8435 117
+ 319 13074
= 13075 7881
= 13074 1
+ 17 7773
+ 132 13078
spec 8963 7773 8964
+ 7773 17
+ 132 13081
+ 7805 117
+ 319 13083
= 13084 7881
= 13083 1
+ 319 12946
spec 8549 319 8550
+ 319 17
+ 319 13089
+ 348 117
+ 348 13091
= 13092 7885
spec 7969 17 7970
refl 13090
law 13095
subst 13093 13089 12946 13094 13096
spec 7977 17 7983
subst 13086 13090 13087 13097 13098
subst 13086 13087 13078 13088 13099
refl 13082
law 13101
subst 13085 13081 13078 13100 13102
spec 12167 17 12168
subst 13077 13082 13079 13103 13104
subst 13077 13079 13069 13080 13105
refl 13073
law 13107
subst 13076 13072 13069 13106 13108
spec 12176 17 12177
subst 13068 13073 13070 13109 13110
subst 13068 13070 13060 13071 13111
refl 13064
law 13113
subst 13067 13063 13060 13112 13114
spec 12185 17 12186
subst 13059 13064 13061 13115 13116
subst 13059 13061 13051 13062 13117
refl 13055
law 13119
subst 13058 13054 13051 13118 13120
+ 13017 1
+ 132 12183
= 13122 13123
spec 8072 8424 8073
spec 13124 17 13125
subst 13050 13055 13052 13121 13126
subst 13050 13052 13042 13053 13127
refl 13046
law 13129
subst 13049 13045 13042 13128 13130
+ 13018 1
+ 132 13122
= 13132 13133
spec 8072 13005 8073
spec 13134 17 13135
subst 13041 13046 13043 13131 13136
subst 13041 13043 13007 13044 13137
refl 13037
law 13139
subst 13040 13036 13007 13138 13140
+ 13019 1
+ 117 13132
= 13142 13143
spec 8105 13006 8106
spec 13144 17 13145
subst 13035 13037 13008 13141 13146
refl 13031
law 13148
subst 13034 13030 13008 13147 13149
+ 13020 1
+ 117 13142
= 13151 13152
spec 8105 13007 8106
spec 13153 17 13154
subst 13029 13031 13009 13150 13155
refl 13025
law 13157
subst 13028 13024 13009 13156 13158
+ 13021 1
+ 117 13151
= 13160 13161
spec 8105 13008 8106
spec 13162 17 13163
subst 13023 13025 13010 13159 13164
+ 1 117
= 13013 13166
= 13012 1
+ 9153 9075
+ 9776 8159
= 13170 1
+ 17 13042
+ 17 13172
+ 117 13173
+ 117 13017
+ 117 13175
+ 117 13176
+ 132 13177
= 13178 1
+ 117 13172
+ 17 13180
+ 132 13176
+ 117 13182
= 13183 118
= 13182 1
+ 17 13043
+ 132 13175
+ 117 13187
= 13188 118
refl 13186
law 13190
subst 13189 13043 13007 13044 13191
spec 8232 13042 8237
subst 13185 13186 13008 13192 13193
refl 13181
law 13195
subst 13184 13180 13008 13194 13196
spec 8232 13172 8237
subst 13179 13181 13009 13197 13198
+ 7943 9075
+ 117 13200
+ 9775 8159
+ 132 13202
= 13203 133
= 13202 1
+ 17 13051
+ 17 13206
+ 117 13207
+ 117 8437
+ 117 13209
+ 117 13210
+ 132 13211
= 13212 1
+ 117 13206
+ 17 13214
+ 132 13210
+ 117 13216
= 13217 118
= 13216 1
+ 17 13052
+ 132 13209
+ 117 13221
= 13222 118
refl 13220
law 13224
subst 13223 13052 13042 13053 13225
spec 8232 13051 8237
subst 13219 13220 13172 13226 13227
refl 13215
law 13229
subst 13218 13214 13172 13228 13230
spec 8232 13206 8237
subst 13213 13215 13173 13231 13232
+ 7773 9075
+ 117 13234
+ 7805 8159
+ 132 13236
= 13237 133
= 13236 1
+ 17 8585
+ 17 13240
+ 17 13241
+ 319 13242
+ 117 8598
+ 117 13244
+ 117 13245
+ 348 13246
= 13247 1
+ 319 13241
+ 17 13249
+ 348 13245
+ 117 13251
= 13252 118
= 13251 1
+ 319 13240
+ 17 13255
+ 348 13244
+ 117 13257
= 13258 118
= 13257 1
+ 17 8658
+ 117 8660
= 13262 118
refl 13261
law 13264
subst 13263 8658 8424 8685 13265
spec 8549 8585 8550
subst 13260 13261 13051 13266 13267
refl 13256
law 13269
subst 13259 13255 13051 13268 13270
spec 8549 13240 8550
subst 13254 13256 13206 13271 13272
refl 13250
law 13274
subst 13253 13249 13206 13273 13275
spec 8549 13241 8550
subst 13248 13250 13207 13276 13277
+ 319 9075
+ 319 13279
+ 348 8159
+ 348 13281
= 13282 7885
= 13281 1
+ 319 9074
+ 17 13285
+ 348 8158
+ 117 13287
= 13288 118
= 13287 1
+ 319 9073
+ 17 13291
+ 348 7934
+ 117 13293
= 13294 118
= 13293 1
+ 17 8785
+ 117 8787
= 13298 118
refl 13297
law 13300
subst 13299 8785 8585 8812 13301
spec 8549 8161 8550
subst 13296 13297 13240 13302 13303
refl 13292
law 13305
subst 13295 13291 13240 13304 13306
spec 8549 9073 8550
subst 13290 13292 13241 13307 13308
refl 13286
law 13310
subst 13289 13285 13241 13309 13311
spec 8549 9074 8550
subst 13284 13286 13242 13312 13313
refl 13280
law 13315
subst 13283 13279 13242 13314 13316
spec 7977 9075 7983
subst 13239 13280 13243 13317 13318
subst 13239 13243 13207 13278 13319
refl 13235
law 13321
subst 13238 13234 13207 13320 13322
+ 9775 1
+ 132 7975
= 13324 13325
spec 8072 7773 8073
spec 13326 9075 13327
subst 13205 13235 13208 13323 13328
subst 13205 13208 13173 13233 13329
refl 13201
law 13331
subst 13204 13200 13173 13330 13332
+ 9776 1
+ 132 13324
= 13334 13335
spec 8072 7943 8073
spec 13336 9075 13337
subst 13171 13201 13174 13333 13338
subst 13171 13174 13009 13199 13339
+ 9153 12965
+ 9776 7703
= 13342 13334
= 7703 1
+ 8161 8905
= 9772 1
+ 8160 8905
+ 132 13347
= 9798 7881
= 9797 1
+ 132 9305
= 9825 7881
refl 13351
law 13353
subst 13352 9305 9221 9333 13354
spec 9354 8905 9355
subst 13350 13351 9245 13355 13356
subst 13350 9245 9148 9271 13357
refl 13348
law 13359
subst 13349 13347 9148 13358 13360
spec 9364 8905 9365
subst 13346 13348 9172 13361 13362
subst 13346 9172 9075 9198 13363
+ 8161 629
= 9858 9362
refl 13365
law 13367
subst 13366 629 8905 10556 13368
= 7703 10560
refl 12965
law 13371
subst 13370 410 8161 12300 13372
subst 13344 13365 13345 13369 13373
subst 13344 13345 9075 13364 13374
refl 13341
law 13376
subst 13343 12965 9075 13375 13377
+ 1 7703
= 13012 13379
= 13011 1
+ 7773 8910
+ 7805 8160
= 13383 1
+ 319 9313
+ 348 9830
= 13386 7885
refl 13385
law 13388
subst 13387 9313 9226 9840 13389
spec 7977 8910 7983
subst 13384 13385 9253 13390 13391
subst 13384 9253 9153 9819 13392
+ 7773 628
+ 7805 424
= 13395 7975
refl 13394
law 13397
subst 13396 628 8910 10567 13398
+ 1 424
= 13011 13400
refl 12964
law 13402
subst 13401 408 7773 12311 13403
subst 13381 13394 13382 13399 13404
subst 13381 13382 9153 13393 13405
refl 12966
law 13407
subst 13380 12964 9153 13406 13408
subst 13168 13341 13169 13378 13409
subst 13168 13169 13009 13340 13410
refl 13001
law 13412
subst 13167 12966 13009 13411 13413
subst 13015 13016 13010 13165 13414
subst 13014 13001 13010 13415 13413
+ 11937 8424
+ 11939 8437
= 13418 1
+ 10265 8424
+ 17 13420
+ 10269 8437
+ 117 13422
= 13423 118
= 13422 1
+ 10264 8424
+ 17 13426
+ 10268 8437
+ 117 13428
= 13429 118
= 13428 1
+ 10263 8424
+ 17 13432
+ 10267 8437
+ 117 13434
= 13435 118
= 13434 1
+ 8910 8424
+ 17 13438
+ 8160 8437
+ 117 13440
= 13441 118
spec 10024 8424 10025
refl 13439
law 13444
subst 13442 13438 13006 13443 13445
spec 10363 8424 10364
subst 13437 13439 13007 13446 13447
refl 13433
law 13449
subst 13436 13432 13007 13448 13450
spec 10372 8424 10373
subst 13431 13433 13008 13451 13452
refl 13427
law 13454
subst 13430 13426 13008 13453 13455
spec 10381 8424 10382
subst 13425 13427 13009 13456 13457
refl 13421
law 13459
subst 13424 13420 13009 13458 13460
+ 11939 1
+ 117 10379
= 13462 13463
spec 8105 10265 8106
spec 13464 8424 13465
subst 13419 13421 13010 13461 13466
+ 11937 411
+ 11939 6958
= 13469 13462
refl 13468
law 13471
subst 13470 411 8424 12316 13472
+ 1 6958
= 13003 13474
= 13002 1
* 2259 643
* 2259 6989
= 13478 9462
refl 13477
law 13480
subst 13479 643 10483 12087 13481
= 13002 12091
refl 12999
law 13484
subst 13483 287 2259 2321 13485
subst 13476 13477 11980 13482 13486
subst 13476 11980 11937 12060 13487
refl 13000
law 13489
subst 13475 12999 11937 13488 13490
subst 13004 13468 13417 13473 13491
subst 13004 13417 13010 13467 13492
subst 13004 13010 13001 13416 13493
* 287 6967
+ 13495 7057
+ 13496 2193
= 2239 13497
imp 13498 89
all 13499
imp 13500 89
imp 13501 89
all 13502
imp 13503 89
* 287 425
+ 13505 630
+ 12966 132
+ 13495 6980
= 13508 1
+ 117 8425
+ 117 13510
+ 17 13511
+ 17 13512
+ 17 13513
+ 13012 319
= 1 13515
= 13515 1
+ 13009 132
+ 13021 319
= 13519 1
+ 13008 132
+ 17 13521
+ 13020 319
+ 117 13523
= 13524 118
= 13523 1
+ 13007 132
+ 17 13527
+ 13019 319
+ 117 13529
= 13530 118
= 13529 1
+ 13006 132
+ 17 13533
+ 13018 319
+ 117 13535
= 13536 118
= 13535 1
+ 13005 132
+ 117 13539
+ 13017 319
+ 132 13541
= 13542 133
= 13541 1
+ 8424 132
+ 117 13545
+ 8437 319
+ 132 13547
= 13548 133
= 13547 1
+ 8423 132
+ 132 13551
+ 8436 319
+ 319 13553
= 13554 7881
= 13553 1
+ 8422 132
+ 132 13557
+ 8435 319
+ 319 13559
= 13560 7881
= 13559 1
+ 7773 132
+ 132 13563
+ 7805 319
+ 319 13565
= 13566 7881
= 13565 1
+ 319 8797
+ 348 8799
= 13570 7885
refl 13569
law 13572
subst 13571 8797 3957 8802 13573
spec 7977 132 7983
subst 13568 13569 8670 13574 13575
subst 13568 8670 8422 8675 13576
refl 13564
law 13578
subst 13567 13563 8422 13577 13579
spec 12167 132 12168
subst 13562 13564 8423 13580 13581
refl 13558
law 13583
subst 13561 13557 8423 13582 13584
spec 12176 132 12177
subst 13556 13558 8424 13585 13586
refl 13552
law 13588
subst 13555 13551 8424 13587 13589
spec 12185 132 12186
subst 13550 13552 8425 13590 13591
refl 13546
law 13593
subst 13549 13545 8425 13592 13594
spec 13124 132 13125
subst 13544 13546 13510 13595 13596
refl 13540
law 13598
subst 13543 13539 13510 13597 13599
spec 13134 132 13135
subst 13538 13540 13511 13600 13601
refl 13534
law 13603
subst 13537 13533 13511 13602 13604
spec 13144 132 13145
subst 13532 13534 13512 13605 13606
refl 13528
law 13608
subst 13531 13527 13512 13607 13609
spec 13153 132 13154
subst 13526 13528 13513 13610 13611
refl 13522
law 13613
subst 13525 13521 13513 13612 13614
spec 13162 132 13163
subst 13520 13522 13514 13615 13616
= 13515 9320
refl 13507
law 13619
subst 13618 12966 13009 13411 13620
subst 13517 13518 13514 13617 13621
subst 13516 13507 13514 13622 13620
+ 8425 10265
+ 8438 10269
= 13625 1
+ 132 13009
+ 319 13021
= 13628 1
+ 132 13008
+ 17 13630
+ 319 13020
+ 117 13632
= 13633 118
= 13632 1
+ 132 13007
+ 17 13636
+ 319 13019
+ 117 13638
= 13639 118
= 13638 1
+ 132 13006
+ 17 13642
+ 319 13018
+ 117 13644
= 13645 118
= 13644 1
+ 132 13005
+ 117 13648
+ 319 13017
+ 132 13650
= 13651 133
spec 7883 8424 7890
refl 13649
law 13654
subst 13652 13648 13510 13653 13655
spec 7883 13005 7890
subst 13647 13649 13511 13656 13657
refl 13643
law 13659
subst 13646 13642 13511 13658 13660
spec 8963 13006 8964
subst 13641 13643 13512 13661 13662
refl 13637
law 13664
subst 13640 13636 13512 13663 13665
spec 8963 13007 8964
subst 13635 13637 13513 13666 13667
refl 13631
law 13669
subst 13634 13630 13513 13668 13670
spec 8963 13008 8964
subst 13629 13631 13514 13671 13672
+ 8424 10265
+ 132 13674
+ 8437 10269
+ 319 13676
= 13677 7881
= 13676 1
+ 117 8423
+ 117 13680
+ 17 13681
+ 17 13682
+ 17 13683
+ 132 13684
+ 132 8436
+ 132 13686
+ 117 13687
+ 117 13688
+ 117 13689
+ 319 13690
= 13691 1
+ 132 13683
+ 17 13693
+ 319 13689
+ 117 13695
= 13696 118
= 13695 1
+ 132 13682
+ 17 13699
+ 319 13688
+ 117 13701
= 13702 118
= 13701 1
+ 132 13681
+ 17 13705
+ 319 13687
+ 117 13707
= 13708 118
= 13707 1
+ 132 13680
+ 117 13711
+ 319 13686
+ 132 13713
= 13714 133
spec 7883 8423 7890
refl 13712
law 13717
subst 13715 13711 13005 13716 13718
spec 7883 13680 7890
subst 13710 13712 13006 13719 13720
refl 13706
law 13722
subst 13709 13705 13006 13721 13723
spec 8963 13681 8964
subst 13704 13706 13007 13724 13725
refl 13700
law 13727
subst 13703 13699 13007 13726 13728
spec 8963 13682 8964
subst 13698 13700 13008 13729 13730
refl 13694
law 13732
subst 13697 13693 13008 13731 13733
spec 8963 13683 8964
subst 13692 13694 13009 13734 13735
+ 8423 10265
+ 132 13737
+ 8436 10269
+ 319 13739
= 13740 7881
= 13739 1
+ 117 8422
+ 117 13743
+ 17 13744
+ 17 13745
+ 17 13746
+ 132 13747
+ 132 8435
+ 132 13749
+ 117 13750
+ 117 13751
+ 117 13752
+ 319 13753
= 13754 1
+ 132 13746
+ 17 13756
+ 319 13752
+ 117 13758
= 13759 118
= 13758 1
+ 132 13745
+ 17 13762
+ 319 13751
+ 117 13764
= 13765 118
= 13764 1
+ 132 13744
+ 17 13768
+ 319 13750
+ 117 13770
= 13771 118
= 13770 1
+ 132 13743
+ 117 13774
+ 319 13749
+ 132 13776
= 13777 133
spec 7883 8422 7890
refl 13775
law 13780
subst 13778 13774 13680 13779 13781
spec 7883 13743 7890
subst 13773 13775 13681 13782 13783
refl 13769
law 13785
subst 13772 13768 13681 13784 13786
spec 8963 13744 8964
subst 13767 13769 13682 13787 13788
refl 13763
law 13790
subst 13766 13762 13682 13789 13791
spec 8963 13745 8964
subst 13761 13763 13683 13792 13793
refl 13757
law 13795
subst 13760 13756 13683 13794 13796
spec 8963 13746 8964
subst 13755 13757 13684 13797 13798
+ 8422 10265
+ 132 13800
+ 8435 10269
+ 319 13802
= 13803 7881
= 13802 1
+ 17 9153
+ 17 13806
+ 17 13807
+ 132 13808
+ 117 9776
+ 117 13810
+ 117 13811
+ 319 13812
= 13813 1
+ 132 13807
+ 17 13815
+ 319 13811
+ 117 13817
= 13818 118
= 13817 1
+ 132 13806
+ 17 13821
+ 319 13810
+ 117 13823
= 13824 118
= 13823 1
+ 132 9153
+ 17 13827
+ 319 9776
+ 117 13829
= 13830 118
= 13829 1
+ 132 7943
+ 117 13833
+ 319 9775
+ 132 13835
= 13836 133
spec 7883 7773 7890
refl 13834
law 13839
subst 13837 13833 13743 13838 13840
spec 7883 7943 7890
subst 13832 13834 13744 13841 13842
refl 13828
law 13844
subst 13831 13827 13744 13843 13845
spec 8963 9153 8964
subst 13826 13828 13745 13846 13847
refl 13822
law 13849
subst 13825 13821 13745 13848 13850
spec 8963 13806 8964
subst 13820 13822 13746 13851 13852
refl 13816
law 13854
subst 13819 13815 13746 13853 13855
spec 8963 13807 8964
subst 13814 13816 13747 13856 13857
+ 7773 10265
+ 132 13859
+ 7805 10269
+ 319 13861
= 13862 7881
= 13861 1
+ 17 9226
+ 17 13865
+ 17 13866
+ 319 13867
+ 117 9804
+ 117 13869
+ 117 13870
+ 348 13871
= 13872 1
+ 319 13866
+ 17 13874
+ 348 13870
+ 117 13876
= 13877 118
= 13876 1
+ 319 13865
+ 17 13880
+ 348 13869
+ 117 13882
= 13883 118
= 13882 1
+ 17 9253
+ 117 9808
= 13887 118
refl 13886
law 13889
subst 13888 9253 9153 9819 13890
spec 8549 9226 8550
subst 13885 13886 13806 13891 13892
refl 13881
law 13894
subst 13884 13880 13806 13893 13895
spec 8549 13865 8550
subst 13879 13881 13807 13896 13897
refl 13875
law 13899
subst 13878 13874 13807 13898 13900
spec 8549 13866 8550
subst 13873 13875 13808 13901 13902
+ 319 10265
+ 319 13904
+ 348 10269
+ 348 13906
= 13907 7885
= 13906 1
+ 319 10264
+ 17 13910
+ 348 10268
+ 117 13912
= 13913 118
= 13912 1
+ 319 10263
+ 17 13916
+ 348 10267
+ 117 13918
= 13919 118
= 13918 1
+ 17 9313
+ 117 9830
= 13923 118
refl 13922
law 13925
subst 13924 9313 9226 9840 13926
spec 8549 8910 8550
subst 13921 13922 13865 13927 13928
refl 13917
law 13930
subst 13920 13916 13865 13929 13931
spec 8549 10263 8550
subst 13915 13917 13866 13932 13933
refl 13911
law 13935
subst 13914 13910 13866 13934 13936
spec 8549 10264 8550
subst 13909 13911 13867 13937 13938
refl 13905
law 13940
subst 13908 13904 13867 13939 13941
spec 7977 10265 7983
subst 13864 13905 13868 13942 13943
subst 13864 13868 13808 13903 13944
refl 13860
law 13946
subst 13863 13859 13808 13945 13947
spec 12167 10265 12168
subst 13805 13860 13809 13948 13949
subst 13805 13809 13747 13858 13950
refl 13801
law 13952
subst 13804 13800 13747 13951 13953
spec 12176 10265 12177
subst 13742 13801 13748 13954 13955
subst 13742 13748 13684 13799 13956
refl 13738
law 13958
subst 13741 13737 13684 13957 13959
spec 12185 10265 12186
subst 13679 13738 13685 13960 13961
subst 13679 13685 13009 13736 13962
refl 13675
law 13964
subst 13678 13674 13009 13963 13965
+ 8438 1
+ 319 12183
= 13967 13968
spec 8006 8424 8007
spec 13969 10265 13970
subst 13626 13675 13627 13966 13971
subst 13626 13627 13514 13673 13972
+ 8425 630
+ 8438 6980
= 13975 13967
refl 13974
law 13977
subst 13976 630 10265 10572 13978
+ 1 6980
= 13508 13980
= 13495 1
* 2259 425
* 2259 6967
= 13984 9462
refl 13983
law 13986
subst 13985 425 8584 10246 13987
= 13495 10250
refl 13505
law 13990
subst 13989 287 2259 2321 13991
subst 13982 13983 10130 13988 13992
subst 13982 10130 8425 10219 13993
refl 13506
law 13995
subst 13981 13505 8425 13994 13996
subst 13509 13974 13624 13979 13997
subst 13509 13624 13514 13973 13998
subst 13509 13514 13507 13623 13999
+ 1166 1169
= 1800 14001
imp 14002 89
all 14003
imp 14004 89
imp 14005 89
all 14006
imp 14007 89
* 287 1179
+ 14009 1167
+ 13505 1169
= 14010 14011
imp 14012 89
all 14013
imp 14014 89
imp 14015 89
all 14016
imp 14017 89
* 287 7066
+ 14019 2191
+ 13495 2193
= 14020 14021
imp 14022 89
all 14023
imp 14024 89
imp 14025 89
all 14026
imp 14027 89
+ 14019 6958
+ 14029 2191
+ 13495 17
+ 14031 2193
= 14030 14032
imp 14033 89
all 14034
imp 14035 89
imp 14036 89
all 14037
imp 14038 89
imp 12663 14039
imp 14028 14040
* 287 1469
+ 14042 1684
+ 14009 1686
= 14043 14044
imp 14045 89
all 14046
imp 14047 89
imp 14048 89
all 14049
imp 14050 89
+ 14042 117
+ 14052 1684
+ 14009 17
+ 14054 1686
= 14053 14055
imp 14056 89
all 14057
imp 14058 89
imp 14059 89
all 14060
imp 14061 89
imp 2221 14062
imp 14051 14063
all 14064
+ 1426 1456
* 287 14066
+ 14067 2900
= 14068 5074
imp 14069 89
all 14070
imp 14071 89
imp 14072 89
all 14073
imp 14074 89
+ 14067 117
+ 14076 2900
= 14077 12429
imp 14078 89
all 14079
imp 14080 89
imp 14081 89
all 14082
imp 14083 89
imp 12426 14084
imp 14075 14085
all 14086
all 14087
spec 12470 13505 12471
spec 14088 12999 14089
spec 14065 630 14090
spec 14041 411 14091
= 14020 12510
imp 14093 89
all 14094
imp 14095 89
imp 14096 89
all 14097
imp 14098 89
imp 12802 14099
imp 12501 14100
spec 12540 425 12578
spec 14101 643 14102
mp 12492 14103 12589
mp 12794 14104 12885
mp 14018 14092 14105
+ 7057 2193
= 2239 14107
imp 14108 89
all 14109
imp 14110 89
imp 14111 89
all 14112
imp 14113 89
imp 12509 14114
spec 12682 411 12683
spec 14115 630 14116
mp 12483 14117 12693
mp 14008 14106 14118
subst 13504 13506 13507 14000 14119
subst 12998 13000 13001 13494 14120
mp 12943 12987 14121
mp 12912 12930 14122
mp 1796 2169 2169
intro 14124
intro 14125
mp 1798 2169 14126
intro 14127
dne 14128
mp 1796 14123 14129
mp 1151 2169 4038
intro 14131
dne 14132
mp 1149 14130 14133
mp 1820 12904 14134
intro 14135
intro 14136
intro 14137
intro 14138
intro 14139
gen 14140
gen 14141
gen 14142
gen 14143
gen 14144
gen 14145
gen 14146
mp 1834 7637 14147
intro 14148
imp 508 1783
all 14150
all 14151
imp 1786 14152
all 14153
+ 1755 1037
+ 1759 1039
= 14155 14156
imp 14157 89
all 14158
imp 14159 89
imp 14160 89
all 14161
imp 14162 89
imp 861 14163
all 14164
all 14165
ind 1786
+ 1724 1011
= 14168 1776
imp 14169 89
all 14170
imp 14171 89
imp 14172 89
all 14173
imp 14174 89
= 1 5
mp 196 2169 2169
intro 14177
intro 14178
mp 863 2169 14179
intro 14180
dne 14181
subst 14176 1 0 14182 3998
+ 1757 1011
* 0 0
* 409 14185
+ 51 14186
+ 14187 1014
= 14184 14188
imp 14189 89
all 14190
imp 14191 89
imp 14192 89
all 14193
imp 14194 89
mp 862 2169 2169
intro 14196
intro 14197
mp 863 2169 14198
intro 14199
dne 14200
subst 4422 5 51 14201 2238
* 51 51
+ 14203 1011
= 14204 1121
imp 14205 89
all 14206
imp 14207 89
imp 14208 89
all 14209
imp 14210 89
= 14203 1
= 1 14187
= 14187 1
= 14187 221
= 14186 1
* 2260 14185
= 14217 2266
mul0 0
law 14219
refl 14217
law 14221
subst 14218 14185 0 14220 14222
* 1 14185
= 14186 14224
refl 14186
law 14226
subst 14225 409 2260 2326 14227
subst 14216 14217 2261 14223 14228
subst 14216 2261 0 2263 14229
refl 14187
law 14231
subst 14215 14186 0 14230 14232
subst 14214 2308 51 2312 14233
subst 14213 14187 51 14234 14232
spec 56 51 2169
subst 14212 51 14187 14235 14236
+ 17 1011
+ 14203 1014
= 14238 14239
imp 14240 89
all 14241
imp 14242 89
imp 14243 89
all 14244
imp 14245 89
refl 14203
law 14247
= 14238 1121
imp 14249 89
all 14250
imp 14251 89
imp 14252 89
all 14253
imp 14254 89
spec 1294 17 2169
spec 14255 14203 14256
subst 14246 14203 14203 14248 14257
subst 14211 14203 14187 14237 14258
subst 14195 51 5 14202 14259
subst 14175 0 1 14183 14260
intro 14261
imp 766 444
all 14263
all 14264
all 14265
all 14266
all 14267
= 1241 290
imp 14269 89
all 14270
imp 14271 89
+ 295 355
= 132 14273
imp 14274 89
all 14275
imp 14276 89
imp 14277 89
imp 14272 14278
imp 14279 89
imp 14280 838
imp 14281 89
imp 14282 89
imp 14268 14283
imp 14284 89
imp 14285 89
imp 318 14286
imp 14287 89
imp 14288 89
imp 303 14289
imp 14290 89
imp 14291 89
all 14292
imp 14293 89
imp 14294 89
all 14295
imp 14296 89
imp 14297 89
all 14298
imp 14299 89
imp 14300 89
all 14301
imp 14302 89
imp 5332 197
imp 14304 89
imp 14303 14305
+ 411 3693
= 14307 3696
imp 14308 89
all 14309
imp 14310 89
imp 14311 89
all 14312
imp 14313 89
+ 425 3693
= 14315 3705
imp 14316 89
all 14317
imp 14318 89
imp 14319 89
all 14320
imp 14321 89
imp 14322 89
imp 14314 14323
imp 14324 89
imp 14325 89
imp 7397 14326
imp 14327 89
imp 395 14328
imp 380 14329
imp 364 14330
imp 346 14331
imp 766 14332
all 14333
all 14334
all 14335
all 14336
all 14337
imp 14338 841
imp 14339 89
imp 14340 89
imp 318 14341
imp 14342 89
imp 14343 89
imp 303 14344
imp 14345 89
imp 14346 89
all 14347
imp 14348 89
imp 14349 89
all 14350
imp 14351 89
imp 14352 89
all 14353
imp 14354 89
imp 14355 89
all 14356
imp 14357 89
imp 14358 864
all 14359
spec 867 17 2169
spec 14360 5 14361
spec 14306 1 14362
mp 861 14363 2169
mp 864 14262 14364
intro 14365
gen 14366
gen 14367
mp 14166 14167 14368
= 321 2776
imp 14370 89
all 14371
imp 14372 89
imp 14373 14332
all 14374
all 14375
all 14376
all 14377
all 14378
s 1227
* 14380 117
s 14381
= 1241 14382
imp 14383 89
all 14384
imp 14385 89
* 1 14382
+ 14387 355
= 132 14388
imp 14389 89
all 14390
imp 14391 89
imp 14392 89
imp 14386 14393
imp 14394 89
* 14380 5
s 14396
= 321 14397
imp 14398 89
all 14399
imp 14400 89
* 1 14397
+ 14402 319
= 17 14403
imp 14404 89
all 14405
imp 14406 89
imp 14407 89
imp 14401 14408
imp 14409 89
imp 14410 89
imp 14395 14411
imp 14412 89
imp 14413 89
imp 14379 14414
imp 14415 89
imp 14416 89
imp 318 14417
imp 14418 89
imp 14419 89
imp 303 14420
imp 14421 89
imp 14422 89
all 14423
imp 14424 89
imp 14425 89
all 14426
imp 14427 89
imp 14428 89
all 14429
imp 14430 89
imp 14431 89
all 14432
imp 14433 89
imp 1796 1150
imp 14435 89
+ 630 1167
+ 348 1169
= 14437 14438
imp 14439 89
all 14440
imp 14441 89
imp 14442 89
all 14443
imp 14444 89
+ 643 1167
= 14446 1181
imp 14447 89
all 14448
imp 14449 89
imp 14450 89
all 14451
imp 14452 89
imp 14453 89
imp 14445 14454
imp 14455 89
imp 14456 89
imp 14436 14457
imp 14458 89
imp 14459 89
imp 2037 14460
imp 14461 89
imp 14462 89
all 14463
imp 14464 89
imp 14465 89
all 14466
imp 14467 89
imp 14434 14468
imp 4068 555
all 14470
all 14471
all 14472
all 14473
all 14474
= 452 4077
imp 14476 89
all 14477
imp 14478 89
+ 4082 348
= 132 14480
imp 14481 89
all 14482
imp 14483 89
imp 14484 89
imp 14479 14485
imp 14486 89
= 321 4092
imp 14488 89
all 14489
imp 14490 89
+ 4097 319
= 17 14492
imp 14493 89
all 14494
imp 14495 89
imp 14496 89
imp 14491 14497
imp 14498 89
imp 14499 89
imp 14487 14500
imp 14501 89
imp 14502 89
imp 14475 14503
imp 14504 89
imp 14505 89
imp 318 14506
imp 14507 89
imp 14508 89
imp 303 14509
imp 14510 89
imp 14511 89
all 14512
imp 14513 89
imp 14514 89
all 14515
imp 14516 89
imp 14517 89
all 14518
imp 14519 89
imp 14520 89
all 14521
imp 14522 89
imp 3949 89
imp 3990 14524
imp 14525 89
+ 630 2191
= 14527 12955
imp 14528 89
all 14529
imp 14530 89
imp 14531 89
all 14532
imp 14533 89
+ 643 2191
= 14535 2240
imp 14536 89
all 14537
imp 14538 89
imp 14539 89
all 14540
imp 14541 89
imp 14542 89
imp 14534 14543
imp 14544 89
imp 14545 89
imp 14526 14546
imp 14547 89
imp 14548 89
imp 4565 14549
imp 14550 89
imp 14551 89
all 14552
imp 14553 89
imp 14554 89
all 14555
imp 14556 89
imp 14523 14557
all 14558
imp 327 1879
all 14560
all 14561
all 14562
all 14563
all 14564
imp 14565 488
imp 14566 89
imp 14567 89
imp 318 14568
imp 14569 89
imp 14570 89
imp 303 14571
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
imp 1591 596
imp 14586 89
imp 14587 89
imp 318 14588
imp 14589 89
imp 14590 89
imp 303 14591
imp 14592 89
imp 14593 89
all 14594
imp 14595 89
imp 14596 89
all 14597
imp 14598 89
imp 14599 89
all 14600
imp 14601 89
imp 14602 89
all 14603
imp 14604 89
= 329 337
imp 14606 89
all 14607
imp 14608 89
= 347 337
imp 14610 89
all 14611
imp 14612 89
imp 14613 89
imp 14609 14614
imp 14615 89
+ 319 1686
= 4929 14617
imp 14618 89
all 14619
imp 14620 89
imp 14621 89
all 14622
imp 14623 89
+ 132 1686
= 4938 14625
imp 14626 89
all 14627
imp 14628 89
imp 14629 89
all 14630
imp 14631 89
imp 14632 89
imp 14624 14633
imp 14634 89
imp 14635 89
imp 14616 14636
imp 14637 89
imp 14638 89
imp 14605 14639
imp 14640 89
imp 14641 89
all 14642
imp 14643 89
imp 14644 89
all 14645
imp 14646 89
imp 14585 14647
all 14648
all 14649
spec 671 117 2169
spec 14650 17 14651
spec 14559 5 14652
spec 14469 1 14653
mp 508 14654 2169
+ 1724 1339
* 409 1755
+ 51 14657
+ 14658 1341
= 14656 14659
imp 14660 89
all 14661
imp 14662 89
imp 14663 89
all 14664
imp 14665 89
+ 1722 631
+ 1726 633
= 14667 14668
imp 14669 89
all 14670
imp 14671 89
imp 14672 89
all 14673
imp 14674 89
+ 1755 631
+ 1759 633
= 14676 14677
imp 14678 89
all 14679
imp 14680 89
imp 14681 89
all 14682
imp 14683 89
+ 1724 1167
+ 14658 1169
= 14685 14686
imp 14687 89
all 14688
imp 14689 89
imp 14690 89
all 14691
imp 14692 89
+ 6980 1167
= 14694 14438
imp 14695 89
all 14696
imp 14697 89
imp 14698 89
all 14699
imp 14700 89
+ 6989 1167
= 14702 1200
imp 14703 89
all 14704
imp 14705 89
imp 14706 89
all 14707
imp 14708 89
imp 14709 89
imp 14701 14710
imp 14711 89
* 348 348
+ 14713 1167
+ 1759 1169
= 14714 14715
imp 14716 89
all 14717
imp 14718 89
imp 14719 89
all 14720
imp 14721 89
imp 14712 14722
imp 14693 14723
+ 1722 2191
+ 1726 2193
= 14725 14726
imp 14727 89
all 14728
imp 14729 89
imp 14730 89
all 14731
imp 14732 89
+ 411 2191
= 14734 3999
imp 14735 89
all 14736
imp 14737 89
imp 14738 89
all 14739
imp 14740 89
+ 425 2191
= 14742 2194
imp 14743 89
all 14744
imp 14745 89
imp 14746 89
all 14747
imp 14748 89
imp 14749 89
imp 14741 14750
imp 14751 89
+ 1755 2191
+ 1759 2193
= 14753 14754
imp 14755 89
all 14756
imp 14757 89
imp 14758 89
all 14759
imp 14760 89
imp 14752 14761
imp 14733 14762
all 14763
+ 14713 1684
+ 1726 1686
= 14765 14766
imp 14767 89
all 14768
imp 14769 89
imp 14770 89
all 14771
imp 14772 89
+ 7078 1684
= 14774 1687
imp 14775 89
all 14776
imp 14777 89
imp 14778 89
all 14779
imp 14780 89
+ 7087 1684
= 14782 1699
imp 14783 89
all 14784
imp 14785 89
imp 14786 89
all 14787
imp 14788 89
imp 14789 89
imp 14781 14790
imp 14791 89
+ 1755 1684
+ 1759 1686
= 14793 14794
imp 14795 89
all 14796
imp 14797 89
imp 14798 89
all 14799
imp 14800 89
imp 14792 14801
imp 14773 14802
all 14803
all 14804
+ 1722 2900
+ 1726 2902
= 14806 14807
imp 14808 89
all 14809
imp 14810 89
imp 14811 89
all 14812
imp 14813 89
+ 411 2900
= 14815 2903
imp 14816 89
all 14817
imp 14818 89
imp 14819 89
all 14820
imp 14821 89
+ 425 2900
= 14823 2913
imp 14824 89
all 14825
imp 14826 89
imp 14827 89
all 14828
imp 14829 89
imp 14830 89
imp 14822 14831
imp 14832 89
+ 1755 2900
+ 1759 2902
= 14834 14835
imp 14836 89
all 14837
imp 14838 89
imp 14839 89
all 14840
imp 14841 89
imp 14833 14842
imp 14814 14843
all 14844
all 14845
all 14846
spec 1773 319 2169
spec 14847 5 14848
spec 14805 1 14849
spec 14764 117 14850
spec 14724 17 14851
imp 4436 2014
imp 14853 89
imp 14854 89
imp 1982 14855
imp 14856 89
imp 14857 89
imp 318 14858
imp 14859 89
imp 14860 89
imp 303 14861
imp 14862 89
imp 14863 89
all 14864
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
= 14685 14715
imp 14876 89
all 14877
imp 14878 89
imp 14879 89
all 14880
imp 14881 89
imp 14875 14882
imp 4565 14761
all 14884
spec 14885 5 2169
spec 14883 1 14886
mp 616 14887 2169
mp 14684 14852 14888
mp 655 14889 2169
intro 14890
mp 655 2169 2169
intro 14892
intro 14893
mp 657 2169 14894
intro 14895
dne 14896
mp 655 14891 14897
intro 14898
mp 627 2169 2169
intro 14900
intro 14901
mp 657 2169 14902
intro 14903
dne 14904
mp 627 14899 14905
intro 14906
mp 658 2169 2169
intro 14908
intro 14909
mp 660 2169 14910
intro 14911
dne 14912
mp 658 14907 14913
intro 14914
mp 616 2169 2169
intro 14916
intro 14917
mp 660 2169 14918
intro 14919
dne 14920
mp 616 14915 14921
intro 14922
mp 661 14923 2169
mp 14675 2169 14924
intro 14925
gen 14926
mp 663 2169 14927
intro 14928
dne 14929
mp 14666 2169 14930
intro 14931
gen 14932
mp 666 14655 14933
intro 14934
dne 14935
intro 14936
gen 14937
gen 14938
intro 14939
gen 14940
mp 14154 14369 14941
gen 14942
mp 1788 14149 14943
intro 14944
* 411 411
+ 14946 1339
= 14947 1760
imp 14948 89
all 14949
imp 14950 89
imp 14951 89
all 14952
imp 14953 89
+ 14946 1341
= 1756 14955
imp 14956 89
all 14957
imp 14958 89
imp 14959 89
all 14960
imp 14961 89
+ 1724 631
* 6958 6958
+ 14964 633
= 14963 14965
imp 14966 89
all 14967
imp 14968 89
imp 14969 89
all 14970
imp 14971 89
+ 14964 631
+ 17 633
= 14973 14974
imp 14975 89
all 14976
imp 14977 89
imp 14978 89
all 14979
imp 14980 89
= 14963 14974
imp 14982 89
all 14983
imp 14984 89
imp 14985 89
all 14986
imp 14987 89
imp 14981 14988
imp 14972 14989
* 1 1
* 409 14991
+ 51 14992
+ 1722 1167
= 14994 1192
imp 14995 89
all 14996
imp 14997 89
imp 14998 89
all 14999
imp 15000 89
= 12591 1200
imp 15002 89
all 15003
imp 15004 89
imp 15005 89
all 15006
imp 15007 89
= 14994 1200
imp 15009 89
all 15010
imp 15011 89
imp 15012 89
all 15013
imp 15014 89
imp 15008 15015
imp 15001 15016
all 15017
* 630 630
= 12606 3999
imp 15020 89
all 15021
imp 15022 89
imp 15023 89
all 15024
imp 15025 89
imp 12836 12613
imp 15026 15027
all 15028
all 15029
* 5 5
spec 1140 132 2169
spec 15030 15031 15032
spec 15018 15019 15033
spec 14990 14993 15034
+ 411 1341
= 1350 15036
imp 15037 89
all 15038
imp 15039 89
imp 15040 89
all 15041
imp 15042 89
+ 132 631
+ 6958 633
= 15044 15045
imp 15046 89
all 15047
imp 15048 89
imp 15049 89
all 15050
imp 15051 89
= 15044 14974
imp 15053 89
all 15054
imp 15055 89
imp 15056 89
all 15057
imp 15058 89
* 6958 17
+ 15060 633
= 14963 15061
imp 15062 89
all 15063
imp 15064 89
imp 15065 89
all 15066
imp 15067 89
imp 15059 15068
imp 15052 15069
= 2183 14001
imp 15071 89
all 15072
imp 15073 89
imp 15074 89
all 15075
imp 15076 89
+ 1407 1167
* 1166 17
+ 15079 1169
= 15078 15080
imp 15081 89
all 15082
imp 15083 89
imp 15084 89
all 15085
imp 15086 89
imp 15008 15087
imp 15077 15088
all 15089
= 2192 2240
imp 15091 89
all 15092
imp 15093 89
imp 15094 89
all 15095
imp 15096 89
* 348 117
+ 15098 2191
+ 151 2193
= 15099 15100
imp 15101 89
all 15102
imp 15103 89
imp 15104 89
all 15105
imp 15106 89
imp 12836 15107
imp 15097 15108
all 15109
all 15110
+ 319 1684
= 15112 14625
imp 15113 89
all 15114
imp 15115 89
imp 15116 89
all 15117
imp 15118 89
+ 1407 1684
+ 151 1686
= 15120 15121
imp 15122 89
all 15123
imp 15124 89
imp 15125 89
all 15126
imp 15127 89
imp 2221 15128
imp 15119 15129
all 15130
all 15131
all 15132
spec 1422 132 2169
spec 15133 5 15134
spec 15111 630 15135
spec 15090 5 15136
spec 15070 630 15137
+ 6958 631
= 15139 14974
imp 15140 89
all 15141
imp 15142 89
imp 15143 89
all 15144
imp 15145 89
+ 17 631
= 15147 15045
imp 15148 89
all 15149
imp 15150 89
imp 15151 89
all 15152
imp 15153 89
imp 15146 15154
= 12814 1192
imp 15156 89
all 15157
imp 15158 89
imp 15159 89
all 15160
imp 15161 89
imp 15008 15162
all 15163
spec 1059 132 2169
spec 15164 630 15165
spec 15155 5 15166
mp 1743 2169 2169
intro 15168
intro 15169
mp 1753 2169 15170
intro 15171
dne 15172
mp 1743 15167 15173
mp 15043 15138 15174
mp 15043 15175 15174
mp 14962 15035 15176
* 425 425
* 409 15178
+ 51 15179
+ 15180 1339
= 15181 1760
imp 15182 89
all 15183
imp 15184 89
imp 15185 89
all 15186
imp 15187 89
+ 15180 1341
= 14947 15189
imp 15190 89
all 15191
imp 15192 89
imp 15193 89
all 15194
imp 15195 89
* 6967 6967
* 409 15197
+ 51 15198
+ 15199 633
= 14973 15200
imp 15201 89
all 15202
imp 15203 89
imp 15204 89
all 15205
imp 15206 89
+ 15199 631
= 15208 14974
imp 15209 89
all 15210
imp 15211 89
imp 15212 89
all 15213
imp 15214 89
imp 15215 14981
imp 15207 15216
* 1166 1166
+ 15218 1167
= 15219 1192
imp 15220 89
all 15221
imp 15222 89
imp 15223 89
all 15224
imp 15225 89
= 15219 1200
imp 15227 89
all 15228
imp 15229 89
imp 15230 89
all 15231
imp 15232 89
imp 15008 15233
imp 15226 15234
all 15235
* 643 643
* 409 15237
+ 51 15238
spec 15030 15019 15032
spec 15236 15239 15240
spec 15217 14993 15241
+ 1725 14946
+ 15243 1339
+ 1725 15180
+ 15245 1341
= 15244 15246
imp 15247 89
all 15248
imp 15249 89
imp 15250 89
all 15251
imp 15252 89
+ 17 14964
+ 15254 631
+ 17 15199
+ 15256 633
= 15255 15257
imp 15258 89
all 15259
imp 15260 89
imp 15261 89
all 15262
imp 15263 89
imp 15264 15207
+ 17 15218
+ 15266 1167
+ 1013 1169
= 15267 15268
imp 15269 89
all 15270
imp 15271 89
imp 15272 89
all 15273
imp 15274 89
imp 15275 15226
all 15276
+ 1010 2191
+ 1013 2193
= 15278 15279
imp 15280 89
all 15281
imp 15282 89
imp 15283 89
all 15284
imp 15285 89
imp 15286 15026
all 15287
all 15288
spec 1035 132 2169
spec 15289 15019 15290
spec 15277 15239 15291
spec 15265 1758 15292
* 409 1722
+ 15294 14964
+ 15295 631
= 15296 14974
imp 15297 89
all 15298
imp 15299 89
imp 15300 89
all 15301
imp 15302 89
+ 15238 1759
+ 1758 15239
* 6989 6989
* 409 15306
+ 15307 14658
= 15308 1
+ 1755 1755
+ 1755 15310
+ 1393 15311
+ 1393 15312
+ 1393 15313
+ 1393 15314
+ 1393 15315
+ 1393 15316
+ 1393 15317
+ 1393 15318
+ 1393 15319
+ 1393 15320
+ 1393 15321
+ 1393 15322
+ 1757 15323
+ 1757 15324
+ 1757 15325
+ 1757 15326
+ 1757 15327
+ 1757 15328
+ 1757 15329
+ 1757 15330
+ 1757 15331
+ 1757 15332
+ 1757 15333
+ 1757 15334
+ 1757 15335
+ 1757 15336
+ 1757 15337
+ 51 15338
+ 51 15307
+ 14657 15340
= 1 15341
= 15341 1
+ 1757 1757
+ 1757 15344
+ 51 15335
+ 15345 15346
* 117 132
+ 1724 1724
+ 1724 15349
+ 15348 15350
+ 15348 15351
+ 15348 15352
+ 15348 15353
+ 15348 15354
+ 15348 15355
+ 15348 15356
+ 15348 15357
+ 15348 15358
+ 15348 15359
+ 15348 15360
+ 15348 15361
+ 1755 15362
+ 1755 15363
+ 1755 15364
+ 1755 15365
+ 1755 15366
+ 1755 15367
+ 1755 15368
+ 1755 15369
+ 1755 15370
+ 1755 15371
+ 1755 15372
+ 1755 15373
+ 51 15374
+ 15311 15375
= 15376 1
+ 51 15337
+ 1757 15378
+ 1755 221
+ 1755 1
+ 51 15381
= 15380 15382
+ 1724 8
+ 1724 1
+ 5 15385
= 15384 15386
all 15387
spec 34 1757 2169
spec 15388 51 15389
spec 15383 15337 15390
+ 15344 15346
+ 1757 15392
+ 15310 15375
+ 1755 15394
= 15395 15381
= 15394 1
+ 51 15336
+ 1757 15398
spec 15383 15336 15390
+ 1757 15346
+ 1757 15401
+ 1755 15375
+ 1755 15403
= 15404 15381
spec 15383 15335 15390
refl 15402
law 15407
subst 15405 15401 15398 15406 15408
+ 15310 1
+ 1755 15381
= 15410 15411
+ 1724 5
+ 15413 1
= 15414 15384
all 15415
spec 23 1757 2169
spec 15416 1757 15417
spec 15412 15346 15418
subst 15397 15402 15399 15409 15419
subst 15397 15399 15378 15400 15420
refl 15393
law 15422
subst 15396 15392 15378 15421 15423
+ 15311 1
+ 1755 15410
= 15425 15426
spec 15416 15344 15417
spec 15427 15346 15428
subst 15377 15393 15379 15424 15429
subst 15377 15379 15339 15391 15430
+ 15345 15239
+ 15311 15340
= 15433 15425
= 15340 221
= 15307 1
+ 1393 1755
+ 1393 15437
+ 1393 15438
+ 1393 15439
+ 1757 15440
+ 1757 15441
+ 1757 15442
+ 1757 15443
* 2260 15444
+ 15348 1724
+ 15348 15446
+ 15348 15447
+ 15348 15448
+ 1755 15449
+ 1755 15450
+ 1755 15451
+ 1755 15452
* 2260 15453
= 15454 1
+ 1393 15310
+ 1393 15456
+ 1393 15457
+ 1393 15458
+ 1393 15459
+ 1393 15460
+ 1393 15461
+ 1393 15462
+ 1757 15463
+ 1757 15464
+ 1757 15465
+ 1757 15466
+ 1757 15467
+ 1757 15468
+ 1757 15469
+ 1757 15470
+ 15444 15471
+ 15348 15349
+ 15348 15473
+ 15348 15474
+ 15348 15475
+ 15348 15476
+ 15348 15477
+ 15348 15478
+ 15348 15479
+ 1755 15480
+ 1755 15481
+ 1755 15482
+ 1755 15483
+ 1755 15484
+ 1755 15485
+ 1755 15486
+ 1755 15487
+ 15453 15488
= 15489 1
+ 15443 15471
+ 1757 15491
+ 15452 15488
+ 1755 15493
= 15494 15381
= 15493 1
+ 15442 15471
+ 1757 15497
+ 15451 15488
+ 1755 15499
= 15500 15381
= 15499 1
+ 15441 15471
+ 1757 15503
+ 15450 15488
+ 1755 15505
= 15506 15381
= 15505 1
+ 15440 15471
+ 1757 15509
+ 15449 15488
+ 1755 15511
= 15512 15381
= 15511 1
+ 1757 15322
+ 1757 15515
+ 1757 15516
+ 1757 15517
+ 1757 15518
+ 1757 15519
+ 1757 15520
+ 1757 15521
+ 1393 15522
+ 1755 15361
+ 1755 15524
+ 1755 15525
+ 1755 15526
+ 1755 15527
+ 1755 15528
+ 1755 15529
+ 1755 15530
+ 15348 15531
= 15532 1
+ 1393 15521
+ 1757 15534
+ 15348 15530
+ 1755 15536
= 15537 15381
= 15536 1
+ 1393 15520
+ 1757 15540
+ 15348 15529
+ 1755 15542
= 15543 15381
= 15542 1
+ 1393 15519
+ 1757 15546
+ 15348 15528
+ 1755 15548
= 15549 15381
= 15548 1
+ 1393 15518
+ 1757 15552
+ 15348 15527
+ 1755 15554
= 15555 15381
= 15554 1
+ 1393 15517
+ 1757 15558
+ 15348 15526
+ 1755 15560
= 15561 15381
= 15560 1
+ 1393 15516
+ 1757 15564
+ 15348 15525
+ 1755 15566
= 15567 15381
= 15566 1
+ 1393 15515
+ 1757 15570
+ 15348 15524
+ 1755 15572
= 15573 15381
+ 15348 15381
+ 15348 1
+ 1755 15576
= 15575 15577
* 132 319
+ 15579 8
+ 15579 1
+ 5 15581
= 15580 15582
all 15583
spec 34 1393 2169
spec 15584 1757 15585
spec 15578 15322 15586
refl 15571
law 15588
subst 15574 15570 15324 15587 15589
spec 15578 15515 15586
subst 15569 15571 15325 15590 15591
refl 15565
law 15593
subst 15568 15564 15325 15592 15594
spec 15578 15516 15586
subst 15563 15565 15326 15595 15596
refl 15559
law 15598
subst 15562 15558 15326 15597 15599
spec 15578 15517 15586
subst 15557 15559 15327 15600 15601
refl 15553
law 15603
subst 15556 15552 15327 15602 15604
spec 15578 15518 15586
subst 15551 15553 15328 15605 15606
refl 15547
law 15608
subst 15550 15546 15328 15607 15609
spec 15578 15519 15586
subst 15545 15547 15329 15610 15611
refl 15541
law 15613
subst 15544 15540 15329 15612 15614
spec 15578 15520 15586
subst 15539 15541 15330 15615 15616
refl 15535
law 15618
subst 15538 15534 15330 15617 15619
spec 15578 15521 15586
subst 15533 15535 15331 15620 15621
+ 15439 15471
+ 1393 15623
+ 15448 15488
+ 15348 15625
= 15626 15576
= 15625 1
+ 1757 15321
+ 1757 15629
+ 1757 15630
+ 1757 15631
+ 1757 15632
+ 1757 15633
+ 1757 15634
+ 1757 15635
+ 1393 15636
+ 1755 15360
+ 1755 15638
+ 1755 15639
+ 1755 15640
+ 1755 15641
+ 1755 15642
+ 1755 15643
+ 1755 15644
+ 15348 15645
= 15646 1
+ 1393 15635
+ 1757 15648
+ 15348 15644
+ 1755 15650
= 15651 15381
= 15650 1
+ 1393 15634
+ 1757 15654
+ 15348 15643
+ 1755 15656
= 15657 15381
= 15656 1
+ 1393 15633
+ 1757 15660
+ 15348 15642
+ 1755 15662
= 15663 15381
= 15662 1
+ 1393 15632
+ 1757 15666
+ 15348 15641
+ 1755 15668
= 15669 15381
= 15668 1
+ 1393 15631
+ 1757 15672
+ 15348 15640
+ 1755 15674
= 15675 15381
= 15674 1
+ 1393 15630
+ 1757 15678
+ 15348 15639
+ 1755 15680
= 15681 15381
= 15680 1
+ 1393 15629
+ 1757 15684
+ 15348 15638
+ 1755 15686
= 15687 15381
spec 15578 15321 15586
refl 15685
law 15690
subst 15688 15684 15515 15689 15691
spec 15578 15629 15586
subst 15683 15685 15516 15692 15693
refl 15679
law 15695
subst 15682 15678 15516 15694 15696
spec 15578 15630 15586
subst 15677 15679 15517 15697 15698
refl 15673
law 15700
subst 15676 15672 15517 15699 15701
spec 15578 15631 15586
subst 15671 15673 15518 15702 15703
refl 15667
law 15705
subst 15670 15666 15518 15704 15706
spec 15578 15632 15586
subst 15665 15667 15519 15707 15708
refl 15661
law 15710
subst 15664 15660 15519 15709 15711
spec 15578 15633 15586
subst 15659 15661 15520 15712 15713
refl 15655
law 15715
subst 15658 15654 15520 15714 15716
spec 15578 15634 15586
subst 15653 15655 15521 15717 15718
refl 15649
law 15720
subst 15652 15648 15521 15719 15721
spec 15578 15635 15586
subst 15647 15649 15522 15722 15723
+ 15438 15471
+ 1393 15725
+ 15447 15488
+ 15348 15727
= 15728 15576
= 15727 1
+ 1757 15320
+ 1757 15731
+ 1757 15732
+ 1757 15733
+ 1757 15734
+ 1757 15735
+ 1757 15736
+ 1757 15737
+ 1393 15738
+ 1755 15359
+ 1755 15740
+ 1755 15741
+ 1755 15742
+ 1755 15743
+ 1755 15744
+ 1755 15745
+ 1755 15746
+ 15348 15747
= 15748 1
+ 1393 15737
+ 1757 15750
+ 15348 15746
+ 1755 15752
= 15753 15381
= 15752 1
+ 1393 15736
+ 1757 15756
+ 15348 15745
+ 1755 15758
= 15759 15381
= 15758 1
+ 1393 15735
+ 1757 15762
+ 15348 15744
+ 1755 15764
= 15765 15381
= 15764 1
+ 1393 15734
+ 1757 15768
+ 15348 15743
+ 1755 15770
= 15771 15381
= 15770 1
+ 1393 15733
+ 1757 15774
+ 15348 15742
+ 1755 15776
= 15777 15381
= 15776 1
+ 1393 15732
+ 1757 15780
+ 15348 15741
+ 1755 15782
= 15783 15381
= 15782 1
+ 1393 15731
+ 1757 15786
+ 15348 15740
+ 1755 15788
= 15789 15381
spec 15578 15320 15586
refl 15787
law 15792
subst 15790 15786 15629 15791 15793
spec 15578 15731 15586
subst 15785 15787 15630 15794 15795
refl 15781
law 15797
subst 15784 15780 15630 15796 15798
spec 15578 15732 15586
subst 15779 15781 15631 15799 15800
refl 15775
law 15802
subst 15778 15774 15631 15801 15803
spec 15578 15733 15586
subst 15773 15775 15632 15804 15805
refl 15769
law 15807
subst 15772 15768 15632 15806 15808
spec 15578 15734 15586
subst 15767 15769 15633 15809 15810
refl 15763
law 15812
subst 15766 15762 15633 15811 15813
spec 15578 15735 15586
subst 15761 15763 15634 15814 15815
refl 15757
law 15817
subst 15760 15756 15634 15816 15818
spec 15578 15736 15586
subst 15755 15757 15635 15819 15820
refl 15751
law 15822
subst 15754 15750 15635 15821 15823
spec 15578 15737 15586
subst 15749 15751 15636 15824 15825
+ 15437 15471
+ 1393 15827
+ 15446 15488
+ 15348 15829
= 15830 15576
= 15829 1
+ 1757 15319
+ 1757 15833
+ 1757 15834
+ 1757 15835
+ 1757 15836
+ 1757 15837
+ 1757 15838
+ 1757 15839
+ 1393 15840
+ 1755 15358
+ 1755 15842
+ 1755 15843
+ 1755 15844
+ 1755 15845
+ 1755 15846
+ 1755 15847
+ 1755 15848
+ 15348 15849
= 15850 1
+ 1393 15839
+ 1757 15852
+ 15348 15848
+ 1755 15854
= 15855 15381
= 15854 1
+ 1393 15838
+ 1757 15858
+ 15348 15847
+ 1755 15860
= 15861 15381
= 15860 1
+ 1393 15837
+ 1757 15864
+ 15348 15846
+ 1755 15866
= 15867 15381
= 15866 1
+ 1393 15836
+ 1757 15870
+ 15348 15845
+ 1755 15872
= 15873 15381
= 15872 1
+ 1393 15835
+ 1757 15876
+ 15348 15844
+ 1755 15878
= 15879 15381
= 15878 1
+ 1393 15834
+ 1757 15882
+ 15348 15843
+ 1755 15884
= 15885 15381
= 15884 1
+ 1393 15833
+ 1757 15888
+ 15348 15842
+ 1755 15890
= 15891 15381
spec 15578 15319 15586
refl 15889
law 15894
subst 15892 15888 15731 15893 15895
spec 15578 15833 15586
subst 15887 15889 15732 15896 15897
refl 15883
law 15899
subst 15886 15882 15732 15898 15900
spec 15578 15834 15586
subst 15881 15883 15733 15901 15902
refl 15877
law 15904
subst 15880 15876 15733 15903 15905
spec 15578 15835 15586
subst 15875 15877 15734 15906 15907
refl 15871
law 15909
subst 15874 15870 15734 15908 15910
spec 15578 15836 15586
subst 15869 15871 15735 15911 15912
refl 15865
law 15914
subst 15868 15864 15735 15913 15915
spec 15578 15837 15586
subst 15863 15865 15736 15916 15917
refl 15859
law 15919
subst 15862 15858 15736 15918 15920
spec 15578 15838 15586
subst 15857 15859 15737 15921 15922
refl 15853
law 15924
subst 15856 15852 15737 15923 15925
spec 15578 15839 15586
subst 15851 15853 15738 15926 15927
+ 1755 15471
+ 1393 15929
+ 1724 15488
+ 15348 15931
= 15932 15576
= 15931 1
+ 1755 15470
+ 1757 15935
+ 1724 15487
+ 1755 15937
= 15938 15381
= 15937 1
+ 1755 15469
+ 1757 15941
+ 1724 15486
+ 1755 15943
= 15944 15381
= 15943 1
+ 1755 15468
+ 1757 15947
+ 1724 15485
+ 1755 15949
= 15950 15381
= 15949 1
+ 1755 15467
+ 1757 15953
+ 1724 15484
+ 1755 15955
= 15956 15381
= 15955 1
+ 1755 15466
+ 1757 15959
+ 1724 15483
+ 1755 15961
= 15962 15381
= 15961 1
+ 1755 15465
+ 1757 15965
+ 1724 15482
+ 1755 15967
= 15968 15381
= 15967 1
+ 1755 15464
+ 1757 15971
+ 1724 15481
+ 1755 15973
= 15974 15381
= 15973 1
+ 1755 15463
+ 1757 15977
+ 1724 15480
+ 1755 15979
= 15980 15381
= 15979 1
+ 1755 15462
+ 1393 15983
+ 1724 15479
+ 15348 15985
= 15986 15576
= 15985 1
+ 1755 15461
+ 1393 15989
+ 1724 15478
+ 15348 15991
= 15992 15576
= 15991 1
+ 1755 15460
+ 1393 15995
+ 1724 15477
+ 15348 15997
= 15998 15576
= 15997 1
+ 1755 15459
+ 1393 16001
+ 1724 15476
+ 15348 16003
= 16004 15576
= 16003 1
+ 1755 15458
+ 1393 16007
+ 1724 15475
+ 15348 16009
= 16010 15576
= 16009 1
+ 1755 15457
+ 1393 16013
+ 1724 15474
+ 15348 16015
= 16016 15576
= 16015 1
+ 1755 15456
+ 1393 16019
+ 1724 15473
+ 15348 16021
= 16022 15576
+ 1724 15576
+ 15348 15385
= 16024 16025
+ 1722 8
+ 1722 1
+ 5 16028
= 16027 16029
all 16030
spec 34 1755 2169
spec 16031 1393 16032
spec 16026 15310 16033
refl 16020
law 16035
subst 16023 16019 15312 16034 16036
spec 16026 15456 16033
subst 16018 16020 15313 16037 16038
refl 16014
law 16040
subst 16017 16013 15313 16039 16041
spec 16026 15457 16033
subst 16012 16014 15314 16042 16043
refl 16008
law 16045
subst 16011 16007 15314 16044 16046
spec 16026 15458 16033
subst 16006 16008 15315 16047 16048
refl 16002
law 16050
subst 16005 16001 15315 16049 16051
spec 16026 15459 16033
subst 16000 16002 15316 16052 16053
refl 15996
law 16055
subst 15999 15995 15316 16054 16056
spec 16026 15460 16033
subst 15994 15996 15317 16057 16058
refl 15990
law 16060
subst 15993 15989 15317 16059 16061
spec 16026 15461 16033
subst 15988 15990 15318 16062 16063
refl 15984
law 16065
subst 15987 15983 15318 16064 16066
spec 16026 15462 16033
subst 15982 15984 15319 16067 16068
refl 15978
law 16070
subst 15981 15977 15319 16069 16071
+ 1724 15381
+ 1755 15385
= 16073 16074
spec 16031 1757 16032
spec 16075 15463 16076
subst 15976 15978 15833 16072 16077
refl 15972
law 16079
subst 15975 15971 15833 16078 16080
spec 16075 15464 16076
subst 15970 15972 15834 16081 16082
refl 15966
law 16084
subst 15969 15965 15834 16083 16085
spec 16075 15465 16076
subst 15964 15966 15835 16086 16087
refl 15960
law 16089
subst 15963 15959 15835 16088 16090
spec 16075 15466 16076
subst 15958 15960 15836 16091 16092
refl 15954
law 16094
subst 15957 15953 15836 16093 16095
spec 16075 15467 16076
subst 15952 15954 15837 16096 16097
refl 15948
law 16099
subst 15951 15947 15837 16098 16100
spec 16075 15468 16076
subst 15946 15948 15838 16101 16102
refl 15942
law 16104
subst 15945 15941 15838 16103 16105
spec 16075 15469 16076
subst 15940 15942 15839 16106 16107
refl 15936
law 16109
subst 15939 15935 15839 16108 16110
spec 16075 15470 16076
subst 15934 15936 15840 16111 16112
refl 15930
law 16114
subst 15933 15929 15840 16113 16115
+ 15446 1
= 16117 16025
+ 15579 5
+ 16119 1
= 16120 15580
all 16121
spec 23 1393 2169
spec 16122 1755 16123
spec 16118 15471 16124
subst 15832 15930 15841 16116 16125
subst 15832 15841 15738 15928 16126
refl 15828
law 16128
subst 15831 15827 15738 16127 16129
+ 15447 1
+ 15348 16117
= 16131 16132
spec 16122 15437 16123
spec 16133 15471 16134
subst 15730 15828 15739 16130 16135
subst 15730 15739 15636 15826 16136
refl 15726
law 16138
subst 15729 15725 15636 16137 16139
+ 15448 1
+ 15348 16131
= 16141 16142
spec 16122 15438 16123
spec 16143 15471 16144
subst 15628 15726 15637 16140 16145
subst 15628 15637 15522 15724 16146
refl 15624
law 16148
subst 15627 15623 15522 16147 16149
+ 15449 1
+ 15348 16141
= 16151 16152
spec 16122 15439 16123
spec 16153 15471 16154
subst 15514 15624 15523 16150 16155
subst 15514 15523 15331 15622 16156
refl 15510
law 16158
subst 15513 15509 15331 16157 16159
+ 15450 1
+ 1755 16151
= 16161 16162
spec 15416 15440 15417
spec 16163 15471 16164
subst 15508 15510 15332 16160 16165
refl 15504
law 16167
subst 15507 15503 15332 16166 16168
+ 15451 1
+ 1755 16161
= 16170 16171
spec 15416 15441 15417
spec 16172 15471 16173
subst 15502 15504 15333 16169 16174
refl 15498
law 16176
subst 15501 15497 15333 16175 16177
+ 15452 1
+ 1755 16170
= 16179 16180
spec 15416 15442 15417
spec 16181 15471 16182
subst 15496 15498 15334 16178 16183
refl 15492
law 16185
subst 15495 15491 15334 16184 16186
+ 15453 1
+ 1755 16179
= 16188 16189
spec 15416 15443 15417
spec 16190 15471 16191
subst 15490 15492 15335 16187 16192
* 51 15444
* 2259 15444
+ 16194 16195
* 51 15453
* 2259 15453
+ 16197 16198
= 16199 1
+ 15444 16195
+ 15453 16198
= 16202 16188
= 16198 1
+ 15444 15444
+ 15453 15453
= 16206 1
+ 15443 15444
+ 1757 16208
+ 15452 15453
+ 1755 16210
= 16211 15381
= 16210 1
+ 15442 15444
+ 1757 16214
+ 15451 15453
+ 1755 16216
= 16217 15381
= 16216 1
+ 15441 15444
+ 1757 16220
+ 15450 15453
+ 1755 16222
= 16223 15381
= 16222 1
+ 15440 15444
+ 1757 16226
+ 15449 15453
+ 1755 16228
= 16229 15381
= 16228 1
+ 1757 15462
+ 1757 16232
+ 1757 16233
+ 1757 16234
+ 1393 16235
+ 1755 15479
+ 1755 16237
+ 1755 16238
+ 1755 16239
+ 15348 16240
= 16241 1
+ 1393 16234
+ 1757 16243
+ 15348 16239
+ 1755 16245
= 16246 15381
= 16245 1
+ 1393 16233
+ 1757 16249
+ 15348 16238
+ 1755 16251
= 16252 15381
= 16251 1
+ 1393 16232
+ 1757 16255
+ 15348 16237
+ 1755 16257
= 16258 15381
spec 15578 15462 15586
refl 16256
law 16261
subst 16259 16255 15464 16260 16262
spec 15578 16232 15586
subst 16254 16256 15465 16263 16264
refl 16250
law 16266
subst 16253 16249 15465 16265 16267
spec 15578 16233 15586
subst 16248 16250 15466 16268 16269
refl 16244
law 16271
subst 16247 16243 15466 16270 16272
spec 15578 16234 15586
subst 16242 16244 15467 16273 16274
+ 15439 15444
+ 1393 16276
+ 15448 15453
+ 15348 16278
= 16279 15576
= 16278 1
+ 1757 15461
+ 1757 16282
+ 1757 16283
+ 1757 16284
+ 1393 16285
+ 1755 15478
+ 1755 16287
+ 1755 16288
+ 1755 16289
+ 15348 16290
= 16291 1
+ 1393 16284
+ 1757 16293
+ 15348 16289
+ 1755 16295
= 16296 15381
= 16295 1
+ 1393 16283
+ 1757 16299
+ 15348 16288
+ 1755 16301
= 16302 15381
= 16301 1
+ 1393 16282
+ 1757 16305
+ 15348 16287
+ 1755 16307
= 16308 15381
spec 15578 15461 15586
refl 16306
law 16311
subst 16309 16305 16232 16310 16312
spec 15578 16282 15586
subst 16304 16306 16233 16313 16314
refl 16300
law 16316
subst 16303 16299 16233 16315 16317
spec 15578 16283 15586
subst 16298 16300 16234 16318 16319
refl 16294
law 16321
subst 16297 16293 16234 16320 16322
spec 15578 16284 15586
subst 16292 16294 16235 16323 16324
+ 15438 15444
+ 1393 16326
+ 15447 15453
+ 15348 16328
= 16329 15576
= 16328 1
+ 1757 15460
+ 1757 16332
+ 1757 16333
+ 1757 16334
+ 1393 16335
+ 1755 15477
+ 1755 16337
+ 1755 16338
+ 1755 16339
+ 15348 16340
= 16341 1
+ 1393 16334
+ 1757 16343
+ 15348 16339
+ 1755 16345
= 16346 15381
= 16345 1
+ 1393 16333
+ 1757 16349
+ 15348 16338
+ 1755 16351
= 16352 15381
= 16351 1
+ 1393 16332
+ 1757 16355
+ 15348 16337
+ 1755 16357
= 16358 15381
spec 15578 15460 15586
refl 16356
law 16361
subst 16359 16355 16282 16360 16362
spec 15578 16332 15586
subst 16354 16356 16283 16363 16364
refl 16350
law 16366
subst 16353 16349 16283 16365 16367
spec 15578 16333 15586
subst 16348 16350 16284 16368 16369
refl 16344
law 16371
subst 16347 16343 16284 16370 16372
spec 15578 16334 15586
subst 16342 16344 16285 16373 16374
+ 15437 15444
+ 1393 16376
+ 15446 15453
+ 15348 16378
= 16379 15576
= 16378 1
+ 1757 15459
+ 1757 16382
+ 1757 16383
+ 1757 16384
+ 1393 16385
+ 1755 15476
+ 1755 16387
+ 1755 16388
+ 1755 16389
+ 15348 16390
= 16391 1
+ 1393 16384
+ 1757 16393
+ 15348 16389
+ 1755 16395
= 16396 15381
= 16395 1
+ 1393 16383
+ 1757 16399
+ 15348 16388
+ 1755 16401
= 16402 15381
= 16401 1
+ 1393 16382
+ 1757 16405
+ 15348 16387
+ 1755 16407
= 16408 15381
spec 15578 15459 15586
refl 16406
law 16411
subst 16409 16405 16332 16410 16412
spec 15578 16382 15586
subst 16404 16406 16333 16413 16414
refl 16400
law 16416
subst 16403 16399 16333 16415 16417
spec 15578 16383 15586
subst 16398 16400 16334 16418 16419
refl 16394
law 16421
subst 16397 16393 16334 16420 16422
spec 15578 16384 15586
subst 16392 16394 16335 16423 16424
+ 1755 15444
+ 1393 16426
+ 1724 15453
+ 15348 16428
= 16429 15576
= 16428 1
+ 1755 15443
+ 1757 16432
+ 1724 15452
+ 1755 16434
= 16435 15381
= 16434 1
+ 1755 15442
+ 1757 16438
+ 1724 15451
+ 1755 16440
= 16441 15381
= 16440 1
+ 1755 15441
+ 1757 16444
+ 1724 15450
+ 1755 16446
= 16447 15381
= 16446 1
+ 1755 15440
+ 1757 16450
+ 1724 15449
+ 1755 16452
= 16453 15381
= 16452 1
+ 1755 15439
+ 1393 16456
+ 1724 15448
+ 15348 16458
= 16459 15576
= 16458 1
+ 1755 15438
+ 1393 16462
+ 1724 15447
+ 15348 16464
= 16465 15576
= 16464 1
+ 1755 15437
+ 1393 16468
+ 1724 15446
+ 15348 16470
= 16471 15576
spec 16026 1755 16033
refl 16469
law 16474
subst 16472 16468 15456 16473 16475
spec 16026 15437 16033
subst 16467 16469 15457 16476 16477
refl 16463
law 16479
subst 16466 16462 15457 16478 16480
spec 16026 15438 16033
subst 16461 16463 15458 16481 16482
refl 16457
law 16484
subst 16460 16456 15458 16483 16485
spec 16026 15439 16033
subst 16455 16457 15459 16486 16487
refl 16451
law 16489
subst 16454 16450 15459 16488 16490
spec 16075 15440 16076
subst 16449 16451 16382 16491 16492
refl 16445
law 16494
subst 16448 16444 16382 16493 16495
spec 16075 15441 16076
subst 16443 16445 16383 16496 16497
refl 16439
law 16499
subst 16442 16438 16383 16498 16500
spec 16075 15442 16076
subst 16437 16439 16384 16501 16502
refl 16433
law 16504
subst 16436 16432 16384 16503 16505
spec 16075 15443 16076
subst 16431 16433 16385 16506 16507
refl 16427
law 16509
subst 16430 16426 16385 16508 16510
spec 16118 15444 16124
subst 16381 16427 16386 16511 16512
subst 16381 16386 16335 16425 16513
refl 16377
law 16515
subst 16380 16376 16335 16514 16516
spec 16133 15444 16134
subst 16331 16377 16336 16517 16518
subst 16331 16336 16285 16375 16519
refl 16327
law 16521
subst 16330 16326 16285 16520 16522
spec 16143 15444 16144
subst 16281 16327 16286 16523 16524
subst 16281 16286 16235 16325 16525
refl 16277
law 16527
subst 16280 16276 16235 16526 16528
spec 16153 15444 16154
subst 16231 16277 16236 16529 16530
subst 16231 16236 15467 16275 16531
refl 16227
law 16533
subst 16230 16226 15467 16532 16534
spec 16163 15444 16164
subst 16225 16227 15468 16535 16536
refl 16221
law 16538
subst 16224 16220 15468 16537 16539
spec 16172 15444 16173
subst 16219 16221 15469 16540 16541
refl 16215
law 16543
subst 16218 16214 15469 16542 16544
spec 16181 15444 16182
subst 16213 16215 15470 16545 16546
refl 16209
law 16548
subst 16212 16208 15470 16547 16549
spec 16190 15444 16191
subst 16207 16209 15471 16550 16551
+ 16194 16194
+ 16197 16197
= 16554 1
+ 15444 16194
+ 15453 16197
= 16557 16188
= 16197 1
* 51 1757
* 51 15443
+ 16560 16561
* 51 1755
* 51 15452
+ 16563 16564
= 16565 1
+ 1757 16561
+ 1755 16564
= 16568 15381
= 16564 1
* 51 15442
+ 16560 16571
* 51 15451
+ 16563 16573
= 16574 1
+ 1757 16571
+ 1755 16573
= 16577 15381
= 16573 1
* 51 15441
+ 16560 16580
* 51 15450
+ 16563 16582
= 16583 1
+ 1757 16580
+ 1755 16582
= 16586 15381
= 16582 1
* 51 15440
+ 16560 16589
* 51 15449
+ 16563 16591
= 16592 1
+ 1757 16589
+ 1755 16591
= 16595 15381
= 16591 1
* 51 1393
* 51 15439
+ 16598 16599
* 51 15348
* 51 15448
+ 16601 16602
= 16603 1
+ 1393 16599
+ 15348 16602
= 16606 15576
= 16602 1
* 51 15438
+ 16598 16609
* 51 15447
+ 16601 16611
= 16612 1
+ 1393 16609
+ 15348 16611
= 16615 15576
= 16611 1
* 51 15437
+ 16598 16618
* 51 15446
+ 16601 16620
= 16621 1
+ 1393 16618
+ 15348 16620
= 16624 15576
= 16620 1
+ 16598 16563
* 51 1724
+ 16601 16628
= 16629 1
+ 1393 16563
+ 15348 16628
= 16632 15576
spec 56 1755 2169
refl 16631
law 16635
subst 16633 16563 1755 16634 16636
+ 1 16628
= 16629 16638
spec 56 1393 2169
refl 16627
law 16641
subst 16639 16598 1393 16640 16642
subst 16630 16631 15437 16637 16643
* 51 15576
+ 16601 55
= 16645 16646
spec 10192 1393 10193
spec 16647 1755 16648
subst 16626 16627 15437 16644 16649
refl 16623
law 16651
subst 16625 16618 15437 16650 16652
+ 1 16620
= 16621 16654
refl 16619
law 16656
subst 16655 16598 1393 16640 16657
subst 16622 16623 15438 16653 16658
spec 16647 15437 16648
subst 16617 16619 15438 16659 16660
refl 16614
law 16662
subst 16616 16609 15438 16661 16663
+ 1 16611
= 16612 16665
refl 16610
law 16667
subst 16666 16598 1393 16640 16668
subst 16613 16614 15439 16664 16669
spec 16647 15438 16648
subst 16608 16610 15439 16670 16671
refl 16605
law 16673
subst 16607 16599 15439 16672 16674
+ 1 16602
= 16603 16676
refl 16600
law 16678
subst 16677 16598 1393 16640 16679
subst 16604 16605 15440 16675 16680
spec 16647 15439 16648
subst 16597 16600 15440 16681 16682
refl 16594
law 16684
subst 16596 16589 15440 16683 16685
+ 1 16591
= 16592 16687
spec 56 1757 2169
refl 16590
law 16690
subst 16688 16560 1757 16689 16691
subst 16593 16594 15441 16686 16692
* 51 15381
+ 16563 55
= 16694 16695
spec 10192 1757 10193
spec 16696 15440 16697
subst 16588 16590 15441 16693 16698
refl 16585
law 16700
subst 16587 16580 15441 16699 16701
+ 1 16582
= 16583 16703
refl 16581
law 16705
subst 16704 16560 1757 16689 16706
subst 16584 16585 15442 16702 16707
spec 16696 15441 16697
subst 16579 16581 15442 16708 16709
refl 16576
law 16711
subst 16578 16571 15442 16710 16712
+ 1 16573
= 16574 16714
refl 16572
law 16716
subst 16715 16560 1757 16689 16717
subst 16575 16576 15443 16713 16718
spec 16696 15442 16697
subst 16570 16572 15443 16719 16720
refl 16567
law 16722
subst 16569 16561 15443 16721 16723
+ 1 16564
= 16565 16725
refl 16562
law 16727
subst 16726 16560 1757 16689 16728
subst 16566 16567 15444 16724 16729
spec 16696 15443 16697
subst 16559 16562 15444 16730 16731
refl 16556
law 16733
subst 16558 16194 15444 16732 16734
+ 1 16197
= 16554 16736
refl 16553
law 16738
subst 16737 16194 15444 16732 16739
subst 16555 16556 16205 16735 16740
spec 9464 15444 9470
subst 16204 16553 16205 16741 16742
subst 16204 16205 15471 16552 16743
refl 16201
law 16745
subst 16203 16195 15471 16744 16746
+ 1 16198
= 16199 16748
refl 16196
law 16750
subst 16749 16194 15444 16732 16751
subst 16200 16201 15472 16747 16752
spec 9483 15444 9484
subst 15455 16196 15472 16753 16754
subst 15455 15472 15335 16193 16755
* 2260 15237
* 2260 15306
= 16758 2266
= 15306 1
* 10483 10483
* 10487 10487
= 16762 1
+ 1757 1393
+ 1757 16764
+ 1757 15439
+ 1757 16766
+ 16765 16767
+ 1755 15348
+ 1755 16769
+ 1755 15448
+ 1755 16771
+ 16770 16772
= 16773 1
+ 16764 16767
+ 1757 16775
+ 16769 16772
+ 1755 16777
= 16778 15381
= 16777 1
+ 1393 16767
+ 1757 16781
+ 15348 16772
+ 1755 16783
= 16784 15381
= 16783 1
+ 1393 16766
+ 1757 16787
+ 15348 16771
+ 1755 16789
= 16790 15381
spec 15578 15439 15586
refl 16788
law 16793
subst 16791 16787 15441 16792 16794
spec 15578 16766 15586
subst 16786 16788 15442 16795 16796
refl 16782
law 16798
subst 16785 16781 15442 16797 16799
+ 16769 1
= 16801 15577
spec 15416 1393 15417
spec 16802 16767 16803
subst 16780 16782 15443 16800 16804
refl 16776
law 16806
subst 16779 16775 15443 16805 16807
+ 16770 1
+ 1755 16801
= 16809 16810
spec 15416 16764 15417
spec 16811 16767 16812
subst 16774 16776 15444 16808 16813
* 17 10483
* 1013 10483
+ 16815 16816
* 117 10487
* 10486 10487
+ 16818 16819
= 16820 1
+ 16765 16816
+ 16770 16819
= 16823 16809
= 16819 1
+ 16765 15438
+ 16770 15447
= 16827 1
+ 16764 15438
+ 1757 16829
+ 16769 15447
+ 1755 16831
= 16832 15381
spec 16802 15438 16803
refl 16830
law 16835
subst 16833 16829 16766 16834 16836
spec 16811 15438 16812
subst 16828 16830 16767 16837 16838
* 117 10483
+ 16815 16840
* 132 10487
+ 16818 16842
= 16843 1
+ 16765 16840
+ 16770 16842
= 16846 16809
= 16842 1
* 117 1013
+ 1377 16849
* 132 117
* 132 10486
+ 16851 16852
= 16853 1
+ 1393 16849
+ 15348 16852
= 16856 15576
= 16852 1
+ 1377 1755
+ 16851 1724
+ 1 1724
= 16860 16861
= 1039 9891
spec 66 117 2169
spec 16863 17 16864
refl 16859
law 16866
subst 16862 1377 1393 16865 16867
* 132 118
+ 16851 1039
= 16869 16870
* 319 8
+ 1011 1014
= 16872 16873
all 16874
spec 74 117 2169
spec 16875 17 16876
spec 16871 117 16877
subst 16858 16859 15437 16868 16878
refl 16855
law 16880
subst 16857 16849 15437 16879 16881
+ 1 16852
= 16853 16883
refl 16850
law 16885
subst 16884 1377 1393 16865 16886
subst 16854 16855 15438 16882 16887
spec 16871 1013 16877
subst 16848 16850 15438 16888 16889
refl 16845
law 16891
subst 16847 16840 15438 16890 16892
+ 1 16842
= 16843 16894
= 16818 1
* 17 1013
+ 1757 16897
* 117 10486
+ 1755 16899
= 16900 15381
* 117 118
+ 1755 975
= 16902 16903
* 132 8
+ 1037 1039
= 16905 16906
all 16907
spec 74 17 2169
spec 16908 17 16909
spec 16904 117 16910
refl 16898
law 16912
subst 16901 16897 16764 16911 16913
spec 16904 1013 16910
subst 16896 16898 16765 16914 16915
refl 16841
law 16917
subst 16895 16815 16765 16916 16918
subst 16844 16845 16826 16893 16919
* 10486 1
+ 975 1039
= 16921 16922
* 8101 1
+ 1039 59
= 16924 16925
all 16926
spec 80 17 2169
spec 16927 117 16928
spec 16923 10483 16929
subst 16825 16841 16826 16920 16930
subst 16825 16826 16767 16839 16931
refl 16822
law 16933
subst 16824 16816 16767 16932 16934
+ 1 16819
= 16820 16936
refl 16817
law 16938
subst 16937 16815 16765 16916 16939
subst 16821 16822 16768 16935 16940
* 10487 1
+ 975 16921
= 16942 16943
spec 16927 1013 16928
spec 16944 10483 16945
subst 16763 16817 16768 16941 16946
subst 16763 16768 15444 16814 16947
* 10483 643
* 10487 6989
= 16950 16942
refl 16949
law 16952
subst 16951 643 10483 12087 16953
= 15306 12091
refl 15237
law 16956
subst 16955 643 10483 12087 16957
subst 16760 16949 16761 16954 16958
subst 16760 16761 15444 16948 16959
refl 16757
law 16961
subst 16759 15237 15444 16960 16962
* 1 15306
= 15307 16964
refl 15238
law 16966
subst 16965 409 2260 2326 16967
subst 15436 16757 15445 16963 16968
subst 15436 15445 15335 16756 16969
refl 15239
law 16971
subst 15435 15238 15335 16970 16972
refl 15432
law 16974
subst 15434 15239 15346 16973 16975
+ 1 15340
= 15341 16977
= 14657 1
* 2260 1757
* 2260 1755
= 16981 1
* 2259 1757
+ 16560 16983
* 2259 1755
+ 16563 16985
= 16986 1
+ 1757 16983
+ 1755 16985
= 16989 15381
= 16985 1
+ 16560 16560
+ 16563 16563
= 16993 1
+ 1757 16560
+ 1755 16563
= 16996 15381
refl 16995
law 16998
subst 16997 16560 1757 16689 16999
+ 1 16563
= 16993 17001
refl 16992
law 17003
subst 17002 16560 1757 16689 17004
subst 16994 16995 15344 17000 17005
spec 9464 1757 9470
subst 16991 16992 15344 17006 17007
refl 16988
law 17009
subst 16990 16983 15344 17008 17010
+ 1 16985
= 16986 17012
refl 16984
law 17014
subst 17013 16560 1757 16689 17015
subst 16987 16988 15345 17011 17016
spec 9483 1757 9484
subst 16982 16984 15345 17017 17018
* 1 1755
= 14657 17020
refl 1758
law 17022
subst 17021 409 2260 2326 17023
subst 16979 16980 15345 17019 17024
refl 15305
law 17026
subst 16978 1758 15345 17025 17027
subst 15343 15432 15347 16976 17028
subst 15343 15347 15339 15431 17029
subst 15342 15305 15339 17030 17027
+ 51 15345
+ 15335 17032
+ 51 15311
+ 15374 17034
= 17035 1
+ 15334 17032
+ 1757 17037
+ 15373 17034
+ 1755 17039
= 17040 15381
= 17039 1
+ 15333 17032
+ 1757 17043
+ 15372 17034
+ 1755 17045
= 17046 15381
= 17045 1
+ 15332 17032
+ 1757 17049
+ 15371 17034
+ 1755 17051
= 17052 15381
= 17051 1
+ 51 15334
+ 1757 17055
spec 15383 15334 15390
+ 15331 17032
+ 1757 17058
+ 15370 17034
+ 1755 17060
= 17061 15381
= 17060 1
+ 51 15333
+ 1757 17064
spec 15383 15333 15390
+ 15330 17032
+ 1757 17067
+ 15369 17034
+ 1755 17069
= 17070 15381
= 17069 1
+ 51 15332
+ 1757 17073
spec 15383 15332 15390
+ 15329 17032
+ 1757 17076
+ 15368 17034
+ 1755 17078
= 17079 15381
= 17078 1
+ 51 15331
+ 1757 17082
spec 15383 15331 15390
+ 15328 17032
+ 1757 17085
+ 15367 17034
+ 1755 17087
= 17088 15381
= 17087 1
+ 51 15330
+ 1757 17091
spec 15383 15330 15390
+ 15327 17032
+ 1757 17094
+ 15366 17034
+ 1755 17096
= 17097 15381
= 17096 1
+ 51 15329
+ 1757 17100
spec 15383 15329 15390
+ 15326 17032
+ 1757 17103
+ 15365 17034
+ 1755 17105
= 17106 15381
= 17105 1
+ 51 15328
+ 1757 17109
spec 15383 15328 15390
+ 15325 17032
+ 1757 17112
+ 15364 17034
+ 1755 17114
= 17115 15381
= 17114 1
+ 51 15327
+ 1757 17118
spec 15383 15327 15390
+ 15324 17032
+ 1757 17121
+ 15363 17034
+ 1755 17123
= 17124 15381
= 17123 1
+ 51 15326
+ 1757 17127
spec 15383 15326 15390
+ 15323 17032
+ 1757 17130
+ 15362 17034
+ 1755 17132
= 17133 15381
= 17132 1
+ 51 15517
+ 1393 17136
+ 51 15526
+ 15348 17138
= 17139 1
+ 51 15558
+ 51 15560
= 17142 221
refl 17141
law 17144
subst 17143 15558 15326 15597 17145
+ 15348 221
+ 51 15576
= 17147 17148
spec 15584 51 15585
spec 17149 15517 17150
subst 17140 17141 17127 17146 17151
+ 15322 17032
+ 1393 17153
+ 15361 17034
+ 15348 17155
= 17156 15576
= 17155 1
+ 51 15631
+ 1393 17159
+ 51 15640
+ 15348 17161
= 17162 1
+ 51 15672
+ 51 15674
= 17165 221
refl 17164
law 17167
subst 17166 15672 15517 15699 17168
spec 17149 15631 17150
subst 17163 17164 17136 17169 17170
+ 15321 17032
+ 1393 17172
+ 15360 17034
+ 15348 17174
= 17175 15576
= 17174 1
+ 51 15733
+ 1393 17178
+ 51 15742
+ 15348 17180
= 17181 1
+ 51 15774
+ 51 15776
= 17184 221
refl 17183
law 17186
subst 17185 15774 15631 15801 17187
spec 17149 15733 17150
subst 17182 17183 17159 17188 17189
+ 15320 17032
+ 1393 17191
+ 15359 17034
+ 15348 17193
= 17194 15576
= 17193 1
+ 51 15835
+ 1393 17197
+ 51 15844
+ 15348 17199
= 17200 1
+ 51 15876
+ 51 15878
= 17203 221
refl 17202
law 17205
subst 17204 15876 15733 15903 17206
spec 17149 15835 17150
subst 17201 17202 17178 17207 17208
+ 15319 17032
+ 1393 17210
+ 15358 17034
+ 15348 17212
= 17213 15576
= 17212 1
+ 1757 15318
+ 1757 17216
+ 1757 17217
+ 51 17218
+ 1393 17219
+ 1755 15357
+ 1755 17221
+ 1755 17222
+ 51 17223
+ 15348 17224
= 17225 1
+ 1393 17218
+ 51 17227
+ 15348 17223
+ 51 17229
= 17230 221
= 17229 1
+ 1393 17217
+ 1757 17233
+ 15348 17222
+ 1755 17235
= 17236 15381
= 17235 1
+ 1393 17216
+ 1757 17239
+ 15348 17221
+ 1755 17241
= 17242 15381
spec 15578 15318 15586
refl 17240
law 17245
subst 17243 17239 15833 17244 17246
spec 15578 17216 15586
subst 17238 17240 15834 17247 17248
refl 17234
law 17250
subst 17237 17233 15834 17249 17251
spec 15578 17217 15586
subst 17232 17234 15835 17252 17253
refl 17228
law 17255
subst 17231 17227 15835 17254 17256
spec 17149 17218 17150
subst 17226 17228 17197 17257 17258
+ 15318 17032
+ 1393 17260
+ 15357 17034
+ 15348 17262
= 17263 15576
= 17262 1
+ 1757 15317
+ 1757 17266
+ 1757 17267
+ 51 17268
+ 1393 17269
+ 1755 15356
+ 1755 17271
+ 1755 17272
+ 51 17273
+ 15348 17274
= 17275 1
+ 1393 17268
+ 51 17277
+ 15348 17273
+ 51 17279
= 17280 221
= 17279 1
+ 1393 17267
+ 1757 17283
+ 15348 17272
+ 1755 17285
= 17286 15381
= 17285 1
+ 1393 17266
+ 1757 17289
+ 15348 17271
+ 1755 17291
= 17292 15381
spec 15578 15317 15586
refl 17290
law 17295
subst 17293 17289 17216 17294 17296
spec 15578 17266 15586
subst 17288 17290 17217 17297 17298
refl 17284
law 17300
subst 17287 17283 17217 17299 17301
spec 15578 17267 15586
subst 17282 17284 17218 17302 17303
refl 17278
law 17305
subst 17281 17277 17218 17304 17306
spec 17149 17268 17150
subst 17276 17278 17219 17307 17308
+ 15317 17032
+ 1393 17310
+ 15356 17034
+ 15348 17312
= 17313 15576
= 17312 1
+ 1757 15316
+ 1757 17316
+ 1757 17317
+ 51 17318
+ 1393 17319
+ 1755 15355
+ 1755 17321
+ 1755 17322
+ 51 17323
+ 15348 17324
= 17325 1
+ 1393 17318
+ 51 17327
+ 15348 17323
+ 51 17329
= 17330 221
= 17329 1
+ 1393 17317
+ 1757 17333
+ 15348 17322
+ 1755 17335
= 17336 15381
= 17335 1
+ 1393 17316
+ 1757 17339
+ 15348 17321
+ 1755 17341
= 17342 15381
spec 15578 15316 15586
refl 17340
law 17345
subst 17343 17339 17266 17344 17346
spec 15578 17316 15586
subst 17338 17340 17267 17347 17348
refl 17334
law 17350
subst 17337 17333 17267 17349 17351
spec 15578 17317 15586
subst 17332 17334 17268 17352 17353
refl 17328
law 17355
subst 17331 17327 17268 17354 17356
spec 17149 17318 17150
subst 17326 17328 17269 17357 17358
+ 15316 17032
+ 1393 17360
+ 15355 17034
+ 15348 17362
= 17363 15576
= 17362 1
+ 1757 15315
+ 1757 17366
+ 1757 17367
+ 51 17368
+ 1393 17369
+ 1755 15354
+ 1755 17371
+ 1755 17372
+ 51 17373
+ 15348 17374
= 17375 1
+ 1393 17368
+ 51 17377
+ 15348 17373
+ 51 17379
= 17380 221
= 17379 1
+ 1393 17367
+ 1757 17383
+ 15348 17372
+ 1755 17385
= 17386 15381
= 17385 1
+ 1393 17366
+ 1757 17389
+ 15348 17371
+ 1755 17391
= 17392 15381
spec 15578 15315 15586
refl 17390
law 17395
subst 17393 17389 17316 17394 17396
spec 15578 17366 15586
subst 17388 17390 17317 17397 17398
refl 17384
law 17400
subst 17387 17383 17317 17399 17401
spec 15578 17367 15586
subst 17382 17384 17318 17402 17403
refl 17378
law 17405
subst 17381 17377 17318 17404 17406
spec 17149 17368 17150
subst 17376 17378 17319 17407 17408
+ 15315 17032
+ 1393 17410
+ 15354 17034
+ 15348 17412
= 17413 15576
= 17412 1
+ 1757 15314
+ 1757 17416
+ 1757 17417
+ 51 17418
+ 1393 17419
+ 1755 15353
+ 1755 17421
+ 1755 17422
+ 51 17423
+ 15348 17424
= 17425 1
+ 1393 17418
+ 51 17427
+ 15348 17423
+ 51 17429
= 17430 221
= 17429 1
+ 1393 17417
+ 1757 17433
+ 15348 17422
+ 1755 17435
= 17436 15381
= 17435 1
+ 1393 17416
+ 1757 17439
+ 15348 17421
+ 1755 17441
= 17442 15381
spec 15578 15314 15586
refl 17440
law 17445
subst 17443 17439 17366 17444 17446
spec 15578 17416 15586
subst 17438 17440 17367 17447 17448
refl 17434
law 17450
subst 17437 17433 17367 17449 17451
spec 15578 17417 15586
subst 17432 17434 17368 17452 17453
refl 17428
law 17455
subst 17431 17427 17368 17454 17456
spec 17149 17418 17150
subst 17426 17428 17369 17457 17458
+ 15314 17032
+ 1393 17460
+ 15353 17034
+ 15348 17462
= 17463 15576
= 17462 1
+ 1757 15313
+ 1757 17466
+ 1757 17467
+ 51 17468
+ 1393 17469
+ 1755 15352
+ 1755 17471
+ 1755 17472
+ 51 17473
+ 15348 17474
= 17475 1
+ 1393 17468
+ 51 17477
+ 15348 17473
+ 51 17479
= 17480 221
= 17479 1
+ 1393 17467
+ 1757 17483
+ 15348 17472
+ 1755 17485
= 17486 15381
= 17485 1
+ 1393 17466
+ 1757 17489
+ 15348 17471
+ 1755 17491
= 17492 15381
spec 15578 15313 15586
refl 17490
law 17495
subst 17493 17489 17416 17494 17496
spec 15578 17466 15586
subst 17488 17490 17417 17497 17498
refl 17484
law 17500
subst 17487 17483 17417 17499 17501
spec 15578 17467 15586
subst 17482 17484 17418 17502 17503
refl 17478
law 17505
subst 17481 17477 17418 17504 17506
spec 17149 17468 17150
subst 17476 17478 17419 17507 17508
+ 15313 17032
+ 1393 17510
+ 15352 17034
+ 15348 17512
= 17513 15576
= 17512 1
+ 1757 15312
+ 1757 17516
+ 1757 17517
+ 51 17518
+ 1393 17519
+ 1755 15351
+ 1755 17521
+ 1755 17522
+ 51 17523
+ 15348 17524
= 17525 1
+ 1393 17518
+ 51 17527
+ 15348 17523
+ 51 17529
= 17530 221
= 17529 1
+ 1393 17517
+ 1757 17533
+ 15348 17522
+ 1755 17535
= 17536 15381
= 17535 1
+ 1393 17516
+ 1757 17539
+ 15348 17521
+ 1755 17541
= 17542 15381
spec 15578 15312 15586
refl 17540
law 17545
subst 17543 17539 17466 17544 17546
spec 15578 17516 15586
subst 17538 17540 17467 17547 17548
refl 17534
law 17550
subst 17537 17533 17467 17549 17551
spec 15578 17517 15586
subst 17532 17534 17468 17552 17553
refl 17528
law 17555
subst 17531 17527 17468 17554 17556
spec 17149 17518 17150
subst 17526 17528 17469 17557 17558
+ 15312 17032
+ 1393 17560
+ 15351 17034
+ 15348 17562
= 17563 15576
= 17562 1
+ 1757 15311
+ 1757 17566
+ 1757 17567
+ 51 17568
+ 1393 17569
+ 1755 15350
+ 1755 17571
+ 1755 17572
+ 51 17573
+ 15348 17574
= 17575 1
+ 1393 17568
+ 51 17577
+ 15348 17573
+ 51 17579
= 17580 221
= 17579 1
+ 1393 17567
+ 1757 17583
+ 15348 17572
+ 1755 17585
= 17586 15381
= 17585 1
+ 1393 17566
+ 1757 17589
+ 15348 17571
+ 1755 17591
= 17592 15381
spec 15578 15311 15586
refl 17590
law 17595
subst 17593 17589 17516 17594 17596
spec 15578 17566 15586
subst 17588 17590 17517 17597 17598
refl 17584
law 17600
subst 17587 17583 17517 17599 17601
spec 15578 17567 15586
subst 17582 17584 17518 17602 17603
refl 17578
law 17605
subst 17581 17577 17518 17604 17606
spec 17149 17568 17150
subst 17576 17578 17519 17607 17608
+ 15311 17032
+ 1393 17610
+ 15350 17034
+ 15348 17612
= 17613 15576
= 17612 1
+ 1757 15310
+ 1757 17616
+ 1757 17617
+ 51 17618
+ 1755 17619
+ 1755 15349
+ 1755 17621
+ 1755 17622
+ 51 17623
+ 1724 17624
= 17625 1
+ 1755 17618
+ 51 17627
+ 1724 17623
+ 51 17629
= 17630 221
= 17629 1
+ 1755 17617
+ 1757 17633
+ 1724 17622
+ 1755 17635
= 17636 15381
= 17635 1
+ 1755 17616
+ 1757 17639
+ 1724 17621
+ 1755 17641
= 17642 15381
spec 16075 15310 16076
refl 17640
law 17645
subst 17643 17639 17566 17644 17646
spec 16075 17616 16076
subst 17638 17640 17567 17647 17648
refl 17634
law 17650
subst 17637 17633 17567 17649 17651
spec 16075 17617 16076
subst 17632 17634 17568 17652 17653
refl 17628
law 17655
subst 17631 17627 17568 17654 17656
+ 1724 221
+ 51 15385
= 17658 17659
spec 16031 51 16032
spec 17660 17618 17661
subst 17626 17628 17569 17657 17662
+ 15310 17032
+ 1755 17664
+ 15349 17034
+ 1724 17666
= 17667 15385
= 17666 1
+ 1757 1755
+ 1757 17670
+ 1757 17671
+ 51 17672
+ 1755 17673
+ 1755 1724
+ 1755 17675
+ 1755 17676
+ 51 17677
+ 1724 17678
= 17679 1
+ 1755 17672
+ 51 17681
+ 1724 17677
+ 51 17683
= 17684 221
= 17683 1
+ 1755 17671
+ 1757 17687
+ 1724 17676
+ 1755 17689
= 17690 15381
= 17689 1
+ 1755 17670
+ 1757 17693
+ 1724 17675
+ 1755 17695
= 17696 15381
spec 16075 1755 16076
refl 17694
law 17699
subst 17697 17693 17616 17698 17700
spec 16075 17670 16076
subst 17692 17694 17617 17701 17702
refl 17688
law 17704
subst 17691 17687 17617 17703 17705
spec 16075 17671 16076
subst 17686 17688 17618 17706 17707
refl 17682
law 17709
subst 17685 17681 17618 17708 17710
spec 17660 17672 17661
subst 17680 17682 17619 17711 17712
+ 1755 17032
+ 1755 17714
+ 1724 17034
+ 1724 17716
= 17717 15385
= 17716 1
+ 1755 15345
+ 51 17720
+ 1724 15311
+ 51 17722
= 17723 221
= 17722 1
+ 1755 15344
+ 1757 17726
+ 1724 15310
+ 1755 17728
= 17729 15381
= 17728 1
+ 1755 1757
+ 1757 17732
+ 1724 1755
+ 1755 17734
= 17735 15381
= 15385 16861
spec 15 1755 2169
spec 17737 1757 17738
refl 17733
law 17740
subst 17736 17732 17670 17739 17741
spec 16075 1757 16076
subst 17731 17733 17671 17742 17743
refl 17727
law 17745
subst 17730 17726 17671 17744 17746
spec 16075 15344 16076
subst 17725 17727 17672 17747 17748
refl 17721
law 17750
subst 17724 17720 17672 17749 17751
spec 17660 15345 17661
subst 17719 17721 17673 17752 17753
refl 17715
law 17755
subst 17718 17714 17673 17754 17756
+ 15349 1
+ 1724 15385
= 17758 17759
+ 1722 5
+ 17761 1
= 17762 16027
all 17763
spec 23 1755 2169
spec 17764 1755 17765
spec 17760 17032 17766
subst 17669 17715 17674 17757 17767
subst 17669 17674 17619 17713 17768
refl 17665
law 17770
subst 17668 17664 17619 17769 17771
+ 15350 1
+ 1724 17758
= 17773 17774
spec 17764 15310 17765
spec 17775 17032 17776
subst 17615 17665 17620 17772 17777
subst 17615 17620 17569 17663 17778
refl 17611
law 17780
subst 17614 17610 17569 17779 17781
+ 15351 1
+ 15348 17773
= 17783 17784
spec 16122 15311 16123
spec 17785 17032 17786
subst 17565 17611 17570 17782 17787
subst 17565 17570 17519 17609 17788
refl 17561
law 17790
subst 17564 17560 17519 17789 17791
+ 15352 1
+ 15348 17783
= 17793 17794
spec 16122 15312 16123
spec 17795 17032 17796
subst 17515 17561 17520 17792 17797
subst 17515 17520 17469 17559 17798
refl 17511
law 17800
subst 17514 17510 17469 17799 17801
+ 15353 1
+ 15348 17793
= 17803 17804
spec 16122 15313 16123
spec 17805 17032 17806
subst 17465 17511 17470 17802 17807
subst 17465 17470 17419 17509 17808
refl 17461
law 17810
subst 17464 17460 17419 17809 17811
+ 15354 1
+ 15348 17803
= 17813 17814
spec 16122 15314 16123
spec 17815 17032 17816
subst 17415 17461 17420 17812 17817
subst 17415 17420 17369 17459 17818
refl 17411
law 17820
subst 17414 17410 17369 17819 17821
+ 15355 1
+ 15348 17813
= 17823 17824
spec 16122 15315 16123
spec 17825 17032 17826
subst 17365 17411 17370 17822 17827
subst 17365 17370 17319 17409 17828
refl 17361
law 17830
subst 17364 17360 17319 17829 17831
+ 15356 1
+ 15348 17823
= 17833 17834
spec 16122 15316 16123
spec 17835 17032 17836
subst 17315 17361 17320 17832 17837
subst 17315 17320 17269 17359 17838
refl 17311
law 17840
subst 17314 17310 17269 17839 17841
+ 15357 1
+ 15348 17833
= 17843 17844
spec 16122 15317 16123
spec 17845 17032 17846
subst 17265 17311 17270 17842 17847
subst 17265 17270 17219 17309 17848
refl 17261
law 17850
subst 17264 17260 17219 17849 17851
+ 15358 1
+ 15348 17843
= 17853 17854
spec 16122 15318 16123
spec 17855 17032 17856
subst 17215 17261 17220 17852 17857
subst 17215 17220 17197 17259 17858
refl 17211
law 17860
subst 17214 17210 17197 17859 17861
+ 15359 1
+ 15348 17853
= 17863 17864
spec 16122 15319 16123
spec 17865 17032 17866
subst 17196 17211 17198 17862 17867
subst 17196 17198 17178 17209 17868
refl 17192
law 17870
subst 17195 17191 17178 17869 17871
+ 15360 1
+ 15348 17863
= 17873 17874
spec 16122 15320 16123
spec 17875 17032 17876
subst 17177 17192 17179 17872 17877
subst 17177 17179 17159 17190 17878
refl 17173
law 17880
subst 17176 17172 17159 17879 17881
+ 15361 1
+ 15348 17873
= 17883 17884
spec 16122 15321 16123
spec 17885 17032 17886
subst 17158 17173 17160 17882 17887
subst 17158 17160 17136 17171 17888
refl 17154
law 17890
subst 17157 17153 17136 17889 17891
+ 15362 1
+ 15348 17883
= 17893 17894
spec 16122 15322 16123
spec 17895 17032 17896
subst 17135 17154 17137 17892 17897
subst 17135 17137 17127 17152 17898
refl 17131
law 17900
subst 17134 17130 17127 17899 17901
+ 15363 1
+ 1755 17893
= 17903 17904
spec 15416 15323 15417
spec 17905 17032 17906
subst 17126 17131 17128 17902 17907
subst 17126 17128 17118 17129 17908
refl 17122
law 17910
subst 17125 17121 17118 17909 17911
+ 15364 1
+ 1755 17903
= 17913 17914
spec 15416 15324 15417
spec 17915 17032 17916
subst 17117 17122 17119 17912 17917
subst 17117 17119 17109 17120 17918
refl 17113
law 17920
subst 17116 17112 17109 17919 17921
+ 15365 1
+ 1755 17913
= 17923 17924
spec 15416 15325 15417
spec 17925 17032 17926
subst 17108 17113 17110 17922 17927
subst 17108 17110 17100 17111 17928
refl 17104
law 17930
subst 17107 17103 17100 17929 17931
+ 15366 1
+ 1755 17923
= 17933 17934
spec 15416 15326 15417
spec 17935 17032 17936
subst 17099 17104 17101 17932 17937
subst 17099 17101 17091 17102 17938
refl 17095
law 17940
subst 17098 17094 17091 17939 17941
+ 15367 1
+ 1755 17933
= 17943 17944
spec 15416 15327 15417
spec 17945 17032 17946
subst 17090 17095 17092 17942 17947
subst 17090 17092 17082 17093 17948
refl 17086
law 17950
subst 17089 17085 17082 17949 17951
+ 15368 1
+ 1755 17943
= 17953 17954
spec 15416 15328 15417
spec 17955 17032 17956
subst 17081 17086 17083 17952 17957
subst 17081 17083 17073 17084 17958
refl 17077
law 17960
subst 17080 17076 17073 17959 17961
+ 15369 1
+ 1755 17953
= 17963 17964
spec 15416 15329 15417
spec 17965 17032 17966
subst 17072 17077 17074 17962 17967
subst 17072 17074 17064 17075 17968
refl 17068
law 17970
subst 17071 17067 17064 17969 17971
+ 15370 1
+ 1755 17963
= 17973 17974
spec 15416 15330 15417
spec 17975 17032 17976
subst 17063 17068 17065 17972 17977
subst 17063 17065 17055 17066 17978
refl 17059
law 17980
subst 17062 17058 17055 17979 17981
+ 15371 1
+ 1755 17973
= 17983 17984
spec 15416 15331 15417
spec 17985 17032 17986
subst 17054 17059 17056 17982 17987
subst 17054 17056 15346 17057 17988
refl 17050
law 17990
subst 17053 17049 15346 17989 17991
+ 15372 1
+ 1755 17983
= 17993 17994
spec 15416 15332 15417
spec 17995 17032 17996
subst 17048 17050 15401 17992 17997
subst 17048 15401 15398 15406 17998
refl 17044
law 18000
subst 17047 17043 15398 17999 18001
+ 15373 1
+ 1755 17993
= 18003 18004
spec 15416 15333 15417
spec 18005 17032 18006
subst 17042 17044 15399 18002 18007
subst 17042 15399 15378 15400 18008
refl 17038
law 18010
subst 17041 17037 15378 18009 18011
+ 15374 1
+ 1755 18003
= 18013 18014
spec 15416 15334 15417
spec 18015 17032 18016
subst 17036 17038 15379 18012 18017
subst 17036 15379 15339 15391 18018
+ 15335 1759
+ 15374 14658
= 18021 18013
= 14658 221
refl 1759
law 18024
subst 18023 1758 15345 17025 18025
refl 18020
law 18027
subst 18022 1759 17032 18026 18028
+ 1 14658
= 15308 18030
refl 15304
law 18032
subst 18031 15238 15335 16970 18033
subst 15309 18020 17033 18029 18034
subst 15309 17033 15339 18019 18035
subst 15309 15339 15305 17031 18036
+ 51 15294
+ 15198 18038
+ 18039 633
= 15147 18040
imp 18041 89
all 18042
imp 18043 89
imp 18044 89
all 18045
imp 18046 89
+ 15238 1755
+ 1758 15019
+ 15307 1724
= 18050 1
+ 1755 15311
+ 1393 18052
+ 1393 18053
+ 1393 18054
+ 1393 18055
+ 1393 18056
+ 1393 18057
+ 1393 18058
+ 1393 18059
+ 1393 18060
+ 1393 18061
+ 1393 18062
+ 1393 18063
+ 1757 18064
+ 1757 18065
+ 1757 18066
+ 1757 18067
+ 1757 18068
+ 1757 18069
+ 1757 18070
+ 1757 18071
+ 1757 18072
+ 1757 18073
+ 1757 18074
+ 1757 18075
* 6980 6980
+ 14657 18077
= 1 18078
= 18078 1
+ 15345 18073
+ 1724 15350
+ 15348 18082
+ 15348 18083
+ 15348 18084
+ 15348 18085
+ 15348 18086
+ 15348 18087
+ 15348 18088
+ 15348 18089
+ 15348 18090
+ 15348 18091
+ 15348 18092
+ 15348 18093
+ 1755 18094
+ 1755 18095
+ 1755 18096
+ 1755 18097
+ 1755 18098
+ 1755 18099
+ 1755 18100
+ 1755 18101
+ 1755 18102
+ 15311 18103
= 18104 1
+ 15344 18073
+ 1757 18106
+ 15310 18103
+ 1755 18108
= 18109 15381
spec 15412 18073 15418
refl 18107
law 18112
subst 18110 18106 18075 18111 18113
spec 15427 18073 15428
subst 18105 18107 18076 18114 18115
+ 15345 15019
+ 15311 18077
= 18118 15425
= 18077 1
* 10265 10265
* 10269 10269
= 18122 1
+ 1393 1393
+ 1757 18124
+ 1757 18125
+ 1757 18126
+ 1757 18062
+ 1757 18128
+ 1757 18129
+ 1757 18130
+ 1757 18131
+ 1757 18132
+ 18127 18133
+ 15348 15348
+ 1755 18135
+ 1755 18136
+ 1755 18137
+ 1755 18092
+ 1755 18139
+ 1755 18140
+ 1755 18141
+ 1755 18142
+ 1755 18143
+ 18138 18144
= 18145 1
+ 18126 18133
+ 1757 18147
+ 18137 18144
+ 1755 18149
= 18150 15381
= 18149 1
+ 18125 18133
+ 1757 18153
+ 18136 18144
+ 1755 18155
= 18156 15381
= 18155 1
+ 18124 18133
+ 1757 18159
+ 18135 18144
+ 1755 18161
= 18162 15381
= 18161 1
+ 1757 18063
+ 1757 18165
+ 1757 18166
+ 1757 18167
+ 1757 18168
+ 1757 18169
+ 1393 18170
+ 1755 18093
+ 1755 18172
+ 1755 18173
+ 1755 18174
+ 1755 18175
+ 1755 18176
+ 15348 18177
= 18178 1
+ 1393 18169
+ 1757 18180
+ 15348 18176
+ 1755 18182
= 18183 15381
= 18182 1
+ 1393 18168
+ 1757 18186
+ 15348 18175
+ 1755 18188
= 18189 15381
= 18188 1
+ 1393 18167
+ 1757 18192
+ 15348 18174
+ 1755 18194
= 18195 15381
= 18194 1
+ 1393 18166
+ 1757 18198
+ 15348 18173
+ 1755 18200
= 18201 15381
= 18200 1
+ 1393 18165
+ 1757 18204
+ 15348 18172
+ 1755 18206
= 18207 15381
spec 15578 18063 15586
refl 18205
law 18210
subst 18208 18204 18065 18209 18211
spec 15578 18165 15586
subst 18203 18205 18066 18212 18213
refl 18199
law 18215
subst 18202 18198 18066 18214 18216
spec 15578 18166 15586
subst 18197 18199 18067 18217 18218
refl 18193
law 18220
subst 18196 18192 18067 18219 18221
spec 15578 18167 15586
subst 18191 18193 18068 18222 18223
refl 18187
law 18225
subst 18190 18186 18068 18224 18226
spec 15578 18168 15586
subst 18185 18187 18069 18227 18228
refl 18181
law 18230
subst 18184 18180 18069 18229 18231
spec 15578 18169 15586
subst 18179 18181 18070 18232 18233
+ 1393 18133
+ 1393 18235
+ 15348 18144
+ 15348 18237
= 18238 15576
= 18237 1
+ 1393 18132
+ 1757 18241
+ 15348 18143
+ 1755 18243
= 18244 15381
= 18243 1
+ 1393 18131
+ 1757 18247
+ 15348 18142
+ 1755 18249
= 18250 15381
= 18249 1
+ 1393 18130
+ 1757 18253
+ 15348 18141
+ 1755 18255
= 18256 15381
= 18255 1
+ 1393 18129
+ 1757 18259
+ 15348 18140
+ 1755 18261
= 18262 15381
= 18261 1
+ 1393 18128
+ 1757 18265
+ 15348 18139
+ 1755 18267
= 18268 15381
spec 15578 18062 15586
refl 18266
law 18271
subst 18269 18265 18165 18270 18272
spec 15578 18128 15586
subst 18264 18266 18166 18273 18274
refl 18260
law 18276
subst 18263 18259 18166 18275 18277
spec 15578 18129 15586
subst 18258 18260 18167 18278 18279
refl 18254
law 18281
subst 18257 18253 18167 18280 18282
spec 15578 18130 15586
subst 18252 18254 18168 18283 18284
refl 18248
law 18286
subst 18251 18247 18168 18285 18287
spec 15578 18131 15586
subst 18246 18248 18169 18288 18289
refl 18242
law 18291
subst 18245 18241 18169 18290 18292
spec 15578 18132 15586
subst 18240 18242 18170 18293 18294
refl 18236
law 18296
subst 18239 18235 18170 18295 18297
+ 18135 1
+ 15348 15576
= 18299 18300
spec 16122 1393 16123
spec 18301 18133 18302
subst 18164 18236 18171 18298 18303
subst 18164 18171 18070 18234 18304
refl 18160
law 18306
subst 18163 18159 18070 18305 18307
+ 18136 1
+ 1755 18299
= 18309 18310
spec 15416 18124 15417
spec 18311 18133 18312
subst 18158 18160 18071 18308 18313
refl 18154
law 18315
subst 18157 18153 18071 18314 18316
+ 18137 1
+ 1755 18309
= 18318 18319
spec 15416 18125 15417
spec 18320 18133 18321
subst 18152 18154 18072 18317 18322
refl 18148
law 18324
subst 18151 18147 18072 18323 18325
+ 18138 1
+ 1755 18318
= 18327 18328
spec 15416 18126 15417
spec 18329 18133 18330
subst 18146 18148 18073 18326 18331
* 17 10265
* 10264 10265
+ 18333 18334
* 117 10269
* 10268 10269
+ 18336 18337
= 18338 1
+ 18127 18334
+ 18138 18337
= 18341 18327
= 18337 1
+ 1757 18060
+ 1757 18344
+ 1757 18345
+ 18127 18346
+ 1755 18090
+ 1755 18348
+ 1755 18349
+ 18138 18350
= 18351 1
+ 18126 18346
+ 1757 18353
+ 18137 18350
+ 1755 18355
= 18356 15381
= 18355 1
+ 18125 18346
+ 1757 18359
+ 18136 18350
+ 1755 18361
= 18362 15381
= 18361 1
+ 18124 18346
+ 1757 18365
+ 18135 18350
+ 1755 18367
= 18368 15381
= 18367 1
+ 1757 18061
+ 1757 18371
+ 1757 18372
+ 1393 18373
+ 1755 18091
+ 1755 18375
+ 1755 18376
+ 15348 18377
= 18378 1
+ 1393 18372
+ 1757 18380
+ 15348 18376
+ 1755 18382
= 18383 15381
= 18382 1
+ 1393 18371
+ 1757 18386
+ 15348 18375
+ 1755 18388
= 18389 15381
spec 15578 18061 15586
refl 18387
law 18392
subst 18390 18386 18128 18391 18393
spec 15578 18371 15586
subst 18385 18387 18129 18394 18395
refl 18381
law 18397
subst 18384 18380 18129 18396 18398
spec 15578 18372 15586
subst 18379 18381 18130 18399 18400
+ 1393 18346
+ 1393 18402
+ 15348 18350
+ 15348 18404
= 18405 15576
= 18404 1
+ 1393 18345
+ 1757 18408
+ 15348 18349
+ 1755 18410
= 18411 15381
= 18410 1
+ 1393 18344
+ 1757 18414
+ 15348 18348
+ 1755 18416
= 18417 15381
spec 15578 18060 15586
refl 18415
law 18420
subst 18418 18414 18371 18419 18421
spec 15578 18344 15586
subst 18413 18415 18372 18422 18423
refl 18409
law 18425
subst 18412 18408 18372 18424 18426
spec 15578 18345 15586
subst 18407 18409 18373 18427 18428
refl 18403
law 18430
subst 18406 18402 18373 18429 18431
spec 18301 18346 18302
subst 18370 18403 18374 18432 18433
subst 18370 18374 18130 18401 18434
refl 18366
law 18436
subst 18369 18365 18130 18435 18437
spec 18311 18346 18312
subst 18364 18366 18131 18438 18439
refl 18360
law 18441
subst 18363 18359 18131 18440 18442
spec 18320 18346 18321
subst 18358 18360 18132 18443 18444
refl 18354
law 18446
subst 18357 18353 18132 18445 18447
spec 18329 18346 18330
subst 18352 18354 18133 18448 18449
* 10263 10265
+ 18333 18451
* 10267 10269
+ 18336 18453
= 18454 1
+ 18127 18451
+ 18138 18453
= 18457 18327
= 18453 1
+ 18127 18058
+ 18138 18088
= 18461 1
+ 18126 18058
+ 1757 18463
+ 18137 18088
+ 1755 18465
= 18466 15381
= 18465 1
+ 18125 18058
+ 1757 18469
+ 18136 18088
+ 1755 18471
= 18472 15381
= 18471 1
+ 18124 18058
+ 1757 18475
+ 18135 18088
+ 1755 18477
= 18478 15381
spec 18301 18058 18302
refl 18476
law 18481
subst 18479 18475 18060 18480 18482
spec 18311 18058 18312
subst 18474 18476 18344 18483 18484
refl 18470
law 18486
subst 18473 18469 18344 18485 18487
spec 18320 18058 18321
subst 18468 18470 18345 18488 18489
refl 18464
law 18491
subst 18467 18463 18345 18490 18492
spec 18329 18058 18330
subst 18462 18464 18346 18493 18494
* 8910 10265
+ 18333 18496
* 8160 10269
+ 18336 18498
= 18499 1
+ 18127 18496
+ 18138 18498
= 18502 18327
= 18498 1
+ 15458 15458
+ 15475 15475
= 18506 1
+ 15457 15458
+ 1393 18508
+ 15474 15475
+ 15348 18510
= 18511 15576
= 18510 1
+ 15456 15458
+ 1393 18514
+ 15473 15475
+ 15348 18516
= 18517 15576
= 18516 1
+ 15310 15458
+ 1393 18520
+ 15349 15475
+ 15348 18522
= 18523 15576
= 18522 1
+ 1755 15314
+ 1724 15353
= 18527 1
+ 1755 15313
+ 1393 18529
+ 1724 15352
+ 15348 18531
= 18532 15576
= 18531 1
+ 1755 15312
+ 1393 18535
+ 1724 15351
+ 15348 18537
= 18538 15576
spec 16026 15311 16033
refl 18536
law 18541
subst 18539 18535 18053 18540 18542
spec 16026 15312 16033
subst 18534 18536 18054 18543 18544
refl 18530
law 18546
subst 18533 18529 18054 18545 18547
spec 16026 15313 16033
subst 18528 18530 18055 18548 18549
+ 1755 16007
+ 1724 16009
= 18552 15385
refl 18551
law 18554
subst 18553 16007 15314 16044 18555
spec 17760 15458 17766
subst 18525 18551 18526 18556 18557
subst 18525 18526 18055 18550 18558
refl 18521
law 18560
subst 18524 18520 18055 18559 18561
+ 15473 1
+ 15348 17758
= 18563 18564
spec 16122 15310 16123
spec 18565 15458 18566
subst 18519 18521 18056 18562 18567
refl 18515
law 18569
subst 18518 18514 18056 18568 18570
+ 15474 1
+ 15348 18563
= 18572 18573
spec 16122 15456 16123
spec 18574 15458 18575
subst 18513 18515 18057 18571 18576
refl 18509
law 18578
subst 18512 18508 18057 18577 18579
+ 15475 1
+ 15348 18572
= 18581 18582
spec 16122 15457 16123
spec 18583 15458 18584
subst 18507 18509 18058 18580 18585
* 117 10265
+ 18587 18587
* 132 10269
+ 18589 18589
= 18590 1
+ 15458 18587
+ 15475 18589
= 18593 18581
= 18589 1
* 117 10264
+ 1377 18596
* 132 10268
+ 16851 18598
= 18599 1
+ 1393 18596
+ 15348 18598
= 18602 15576
= 18598 1
* 117 10263
+ 1377 18605
* 132 10267
+ 16851 18607
= 18608 1
+ 1393 18605
+ 15348 18607
= 18611 15576
= 18607 1
* 117 8910
+ 1377 18614
* 132 8160
+ 16851 18616
= 18617 1
+ 1393 18614
+ 15348 18616
= 18620 15576
* 132 133
+ 1724 1039
= 18622 18623
spec 16875 117 16876
spec 18624 117 18625
refl 18619
law 18627
subst 18621 18614 15310 18626 18628
+ 1 18616
= 18617 18630
refl 18615
law 18632
subst 18631 1377 1393 16865 18633
subst 18618 18619 15456 18629 18634
spec 16871 8910 16877
subst 18613 18615 15456 18635 18636
refl 18610
law 18638
subst 18612 18605 15456 18637 18639
+ 1 18607
= 18608 18641
refl 18606
law 18643
subst 18642 1377 1393 16865 18644
subst 18609 18610 15457 18640 18645
spec 16871 10263 16877
subst 18604 18606 15457 18646 18647
refl 18601
law 18649
subst 18603 18596 15457 18648 18650
+ 1 18598
= 18599 18652
refl 18597
law 18654
subst 18653 1377 1393 16865 18655
subst 18600 18601 15458 18651 18656
spec 16871 10264 16877
subst 18595 18597 15458 18657 18658
refl 18592
law 18660
subst 18594 18587 15458 18659 18661
+ 1 18589
= 18590 18663
refl 18588
law 18665
subst 18664 18587 15458 18659 18666
subst 18591 18592 18505 18662 18667
* 8160 1
+ 1039 1039
= 18669 18670
* 8068 1
+ 1014 59
= 18672 18673
all 18674
spec 80 117 2169
spec 18675 117 18676
spec 18671 10265 18677
subst 18504 18588 18505 18668 18678
subst 18504 18505 18058 18586 18679
refl 18501
law 18681
subst 18503 18496 18058 18680 18682
+ 1 18498
= 18499 18684
= 18336 1
* 17 10264
+ 1757 18687
* 117 10268
+ 1755 18689
= 18690 15381
= 18689 1
* 17 10263
+ 1757 18693
* 117 10267
+ 1755 18695
= 18696 15381
= 18695 1
* 17 8910
+ 1757 18699
* 117 8160
+ 1755 18701
= 18702 15381
* 117 133
+ 15348 975
= 18704 18705
spec 16908 117 16909
spec 18706 117 18707
refl 18700
law 18709
subst 18703 18699 18124 18708 18710
spec 16904 8910 16910
subst 18698 18700 18125 18711 18712
refl 18694
law 18714
subst 18697 18693 18125 18713 18715
spec 16904 10263 16910
subst 18692 18694 18126 18716 18717
refl 18688
law 18719
subst 18691 18687 18126 18718 18720
spec 16904 10264 16910
subst 18686 18688 18127 18721 18722
refl 18497
law 18724
subst 18685 18333 18127 18723 18725
subst 18500 18501 18460 18683 18726
* 10267 1
+ 975 18669
= 18728 18729
spec 16927 8910 16928
spec 18730 10265 18731
subst 18459 18497 18460 18727 18732
subst 18459 18460 18346 18495 18733
refl 18456
law 18735
subst 18458 18451 18346 18734 18736
+ 1 18453
= 18454 18738
refl 18452
law 18740
subst 18739 18333 18127 18723 18741
subst 18455 18456 18347 18737 18742
* 10268 1
+ 975 18728
= 18744 18745
spec 16927 10263 16928
spec 18746 10265 18747
subst 18343 18452 18347 18743 18748
subst 18343 18347 18133 18450 18749
refl 18340
law 18751
subst 18342 18334 18133 18750 18752
+ 1 18337
= 18338 18754
refl 18335
law 18756
subst 18755 18333 18127 18723 18757
subst 18339 18340 18134 18753 18758
* 10269 1
+ 975 18744
= 18760 18761
spec 16927 10264 16928
spec 18762 10265 18763
subst 18123 18335 18134 18759 18764
subst 18123 18134 18073 18332 18765
* 10265 630
* 10269 6980
= 18768 18760
refl 18767
law 18770
subst 18769 630 10265 10572 18771
= 18077 10576
refl 15019
law 18774
subst 18773 630 10265 10572 18775
subst 18120 18767 18121 18772 18776
subst 18120 18121 18073 18766 18777
refl 18117
law 18779
subst 18119 15019 18073 18778 18780
+ 1 18077
= 18078 18782
refl 18049
law 18784
subst 18783 1758 15345 17025 18785
subst 18080 18117 18081 18781 18786
subst 18080 18081 18076 18116 18787
subst 18079 18049 18076 18788 18785
+ 15335 1755
+ 15374 1724
= 18791 1
+ 15334 1755
+ 1757 18793
+ 15373 1724
+ 1755 18795
= 18796 15381
= 18795 1
+ 15333 1755
+ 1757 18799
+ 15372 1724
+ 1755 18801
= 18802 15381
= 18801 1
+ 15332 1755
+ 1757 18805
+ 15371 1724
+ 1755 18807
= 18808 15381
= 18807 1
+ 15331 1755
+ 1757 18811
+ 15370 1724
+ 1755 18813
= 18814 15381
= 18813 1
+ 15330 1755
+ 1757 18817
+ 15369 1724
+ 1755 18819
= 18820 15381
= 18819 1
+ 15329 1755
+ 1757 18823
+ 15368 1724
+ 1755 18825
= 18826 15381
= 18825 1
+ 15328 1755
+ 1757 18829
+ 15367 1724
+ 1755 18831
= 18832 15381
= 18831 1
+ 15327 1755
+ 1757 18835
+ 15366 1724
+ 1755 18837
= 18838 15381
= 18837 1
+ 15326 1755
+ 1757 18841
+ 15365 1724
+ 1755 18843
= 18844 15381
= 18843 1
+ 15325 1755
+ 1757 18847
+ 15364 1724
+ 1755 18849
= 18850 15381
= 18849 1
+ 15324 1755
+ 1757 18853
+ 15363 1724
+ 1755 18855
= 18856 15381
= 18855 1
+ 15323 1755
+ 1757 18859
+ 15362 1724
+ 1755 18861
= 18862 15381
= 18861 1
+ 15322 1755
+ 1393 18865
+ 15361 1724
+ 15348 18867
= 18868 15576
= 18867 1
+ 15321 1755
+ 1393 18871
+ 15360 1724
+ 15348 18873
= 18874 15576
= 18873 1
+ 15320 1755
+ 1393 18877
+ 15359 1724
+ 15348 18879
= 18880 15576
= 18879 1
+ 15319 1755
+ 1393 18883
+ 15358 1724
+ 15348 18885
= 18886 15576
= 18885 1
+ 15318 1755
+ 1393 18889
+ 15357 1724
+ 15348 18891
= 18892 15576
= 18891 1
+ 15317 1755
+ 1393 18895
+ 15356 1724
+ 15348 18897
= 18898 15576
= 18897 1
+ 15316 1755
+ 1393 18901
+ 15355 1724
+ 15348 18903
= 18904 15576
= 18903 1
+ 15315 1755
+ 1393 18907
+ 15354 1724
+ 15348 18909
= 18910 15576
= 18909 1
+ 15314 1755
+ 1393 18913
+ 15353 1724
+ 15348 18915
= 18916 15576
= 18915 1
+ 15313 1755
+ 1393 18919
+ 15352 1724
+ 15348 18921
= 18922 15576
= 18921 1
+ 15312 1755
+ 1393 18925
+ 15351 1724
+ 15348 18927
= 18928 15576
= 18927 1
+ 15311 1755
+ 1393 18931
+ 15350 1724
+ 15348 18933
= 18934 15576
= 18933 1
+ 15310 1755
+ 1755 18937
+ 15349 1724
+ 1724 18939
= 18940 15385
spec 17760 1755 17766
refl 18938
law 18943
subst 18941 18937 15311 18942 18944
spec 17775 1755 17776
subst 18936 18938 18052 18945 18946
refl 18932
law 18948
subst 18935 18931 18052 18947 18949
spec 17785 1755 17786
subst 18930 18932 18053 18950 18951
refl 18926
law 18953
subst 18929 18925 18053 18952 18954
spec 17795 1755 17796
subst 18924 18926 18054 18955 18956
refl 18920
law 18958
subst 18923 18919 18054 18957 18959
spec 17805 1755 17806
subst 18918 18920 18055 18960 18961
refl 18914
law 18963
subst 18917 18913 18055 18962 18964
spec 17815 1755 17816
subst 18912 18914 18056 18965 18966
refl 18908
law 18968
subst 18911 18907 18056 18967 18969
spec 17825 1755 17826
subst 18906 18908 18057 18970 18971
refl 18902
law 18973
subst 18905 18901 18057 18972 18974
spec 17835 1755 17836
subst 18900 18902 18058 18975 18976
refl 18896
law 18978
subst 18899 18895 18058 18977 18979
spec 17845 1755 17846
subst 18894 18896 18059 18980 18981
refl 18890
law 18983
subst 18893 18889 18059 18982 18984
spec 17855 1755 17856
subst 18888 18890 18060 18985 18986
refl 18884
law 18988
subst 18887 18883 18060 18987 18989
spec 17865 1755 17866
subst 18882 18884 18061 18990 18991
refl 18878
law 18993
subst 18881 18877 18061 18992 18994
spec 17875 1755 17876
subst 18876 18878 18062 18995 18996
refl 18872
law 18998
subst 18875 18871 18062 18997 18999
spec 17885 1755 17886
subst 18870 18872 18063 19000 19001
refl 18866
law 19003
subst 18869 18865 18063 19002 19004
spec 17895 1755 17896
subst 18864 18866 18064 19005 19006
refl 18860
law 19008
subst 18863 18859 18064 19007 19009
spec 17905 1755 17906
subst 18858 18860 18065 19010 19011
refl 18854
law 19013
subst 18857 18853 18065 19012 19014
spec 17915 1755 17916
subst 18852 18854 18066 19015 19016
refl 18848
law 19018
subst 18851 18847 18066 19017 19019
spec 17925 1755 17926
subst 18846 18848 18067 19020 19021
refl 18842
law 19023
subst 18845 18841 18067 19022 19024
spec 17935 1755 17936
subst 18840 18842 18068 19025 19026
refl 18836
law 19028
subst 18839 18835 18068 19027 19029
spec 17945 1755 17946
subst 18834 18836 18069 19030 19031
refl 18830
law 19033
subst 18833 18829 18069 19032 19034
spec 17955 1755 17956
subst 18828 18830 18070 19035 19036
refl 18824
law 19038
subst 18827 18823 18070 19037 19039
spec 17965 1755 17966
subst 18822 18824 18071 19040 19041
refl 18818
law 19043
subst 18821 18817 18071 19042 19044
spec 17975 1755 17976
subst 18816 18818 18072 19045 19046
refl 18812
law 19048
subst 18815 18811 18072 19047 19049
spec 17985 1755 17986
subst 18810 18812 18073 19050 19051
refl 18806
law 19053
subst 18809 18805 18073 19052 19054
spec 17995 1755 17996
subst 18804 18806 18074 19055 19056
refl 18800
law 19058
subst 18803 18799 18074 19057 19059
spec 18005 1755 18006
subst 18798 18800 18075 19060 19061
refl 18794
law 19063
subst 18797 18793 18075 19062 19064
spec 18015 1755 18016
subst 18792 18794 18076 19065 19066
= 18050 16861
refl 18048
law 19069
subst 19068 15238 15335 16970 19070
subst 18051 18790 18076 19067 19071
subst 18051 18076 18049 18789 19072
+ 15179 1339
+ 15179 1341
= 19074 19075
imp 19076 89
all 19077
imp 19078 89
imp 19079 89
all 19080
imp 19081 89
+ 15198 631
+ 15198 633
= 19083 19084
imp 19085 89
all 19086
imp 19087 89
imp 19088 89
all 19089
imp 19090 89
+ 14713 631
= 19092 14974
imp 19093 89
all 19094
imp 19095 89
imp 19096 89
all 19097
imp 19098 89
+ 15198 14713
+ 19100 631
+ 15198 17
+ 19102 633
= 19101 19103
imp 19104 89
all 19105
imp 19106 89
imp 19107 89
all 19108
imp 19109 89
imp 19099 19110
imp 19091 19111
* 1179 1179
* 409 19113
+ 19114 1167
+ 19114 1169
= 19115 19116
imp 19117 89
all 19118
imp 19119 89
imp 19120 89
all 19121
imp 19122 89
+ 19114 117
+ 19124 1167
+ 19114 17
+ 19126 1169
= 19125 19127
imp 19128 89
all 19129
imp 19130 89
imp 19131 89
all 19132
imp 19133 89
imp 15008 19134
imp 19123 19135
all 19136
* 7066 7066
* 409 19138
+ 19139 2191
= 19140 2240
imp 19141 89
all 19142
imp 19143 89
imp 19144 89
all 19145
imp 19146 89
+ 19139 117
+ 19148 2191
+ 138 2193
= 19149 19150
imp 19151 89
all 19152
imp 19153 89
imp 19154 89
all 19155
imp 19156 89
imp 12836 19157
imp 19147 19158
all 19159
all 19160
+ 1359 1684
+ 138 1686
= 19162 19163
imp 19164 89
all 19165
imp 19166 89
imp 19167 89
all 19168
imp 19169 89
imp 2221 19170
imp 15119 19171
all 19172
all 19173
all 19174
spec 1374 132 2169
spec 19175 15238 19176
spec 19161 15238 19177
spec 19137 1755 19178
spec 19112 1759 19179
= 15147 14974
imp 19181 89
all 19182
imp 19183 89
imp 19184 89
all 19185
imp 19186 89
spec 1294 132 2169
spec 19187 15238 19188
mp 19082 19180 19189
mp 1734 19190 2169
subst 18047 18048 18049 19073 19191
subst 15303 15304 15305 18037 19192
mp 15253 15293 19193
mp 15196 15242 19194
+ 1758 1341
= 19074 19196
imp 19197 89
all 19198
imp 19199 89
imp 19200 89
all 19201
imp 19202 89
+ 51 1339
+ 51 1341
= 19204 19205
imp 19206 89
all 19207
imp 19208 89
imp 19209 89
all 19210
imp 19211 89
+ 51 631
+ 51 633
= 19213 19214
imp 19215 89
all 19216
imp 19217 89
imp 19218 89
all 19219
imp 19220 89
= 19083 14974
imp 19222 89
all 19223
imp 19224 89
imp 19225 89
all 19226
imp 19227 89
+ 51 17
+ 19229 633
= 15208 19230
imp 19231 89
all 19232
imp 19233 89
imp 19234 89
all 19235
imp 19236 89
imp 19228 19237
imp 19221 19238
+ 51 1167
+ 51 1169
= 19240 19241
imp 19242 89
all 19243
imp 19244 89
imp 19245 89
all 19246
imp 19247 89
+ 51 117
+ 19249 1167
+ 19229 1169
= 19250 19251
imp 19252 89
all 19253
imp 19254 89
imp 19255 89
all 19256
imp 19257 89
imp 15008 19258
imp 19248 19259
all 19260
+ 51 2191
= 19262 2240
imp 19263 89
all 19264
imp 19265 89
imp 19266 89
all 19267
imp 19268 89
+ 19249 2191
= 19270 19150
imp 19271 89
all 19272
imp 19273 89
imp 19274 89
all 19275
imp 19276 89
imp 12836 19277
imp 19269 19278
all 19279
all 19280
spec 19175 51 19176
spec 19281 51 19282
spec 19261 15238 19283
spec 19239 14992 19284
spec 19187 51 19188
mp 19212 19285 19286
+ 15178 1339
+ 1757 1341
= 19288 19289
imp 19290 89
all 19291
imp 19292 89
imp 19293 89
all 19294
imp 19295 89
+ 409 1339
+ 409 1341
= 19297 19298
imp 19299 89
all 19300
imp 19301 89
imp 19302 89
all 19303
imp 19304 89
+ 409 631
+ 409 633
= 19306 19307
imp 19308 89
all 19309
imp 19310 89
imp 19311 89
all 19312
imp 19313 89
+ 15197 631
= 19315 14974
imp 19316 89
all 19317
imp 19318 89
imp 19319 89
all 19320
imp 19321 89
+ 629 633
= 19083 19323
imp 19324 89
all 19325
imp 19326 89
imp 19327 89
all 19328
imp 19329 89
imp 19322 19330
imp 19314 19331
+ 6979 1167
+ 629 1169
= 19333 19334
imp 19335 89
all 19336
imp 19337 89
imp 19338 89
all 19339
imp 19340 89
imp 15008 19341
imp 12712 19342
all 19343
= 12713 2240
imp 19345 89
all 19346
imp 19347 89
imp 19348 89
all 19349
imp 19350 89
+ 6979 2191
= 19352 15100
imp 19353 89
all 19354
imp 19355 89
imp 19356 89
all 19357
imp 19358 89
imp 12836 19359
imp 19351 19360
all 19361
all 19362
spec 15133 409 15134
spec 19363 409 19364
spec 19344 15237 19365
spec 19332 14991 19366
spec 19187 409 19188
mp 19305 19367 19368
+ 6967 631
+ 117 633
= 19370 19371
imp 19372 89
all 19373
imp 19374 89
imp 19375 89
all 19376
imp 19377 89
= 19370 14974
imp 19379 89
all 19380
imp 19381 89
imp 19382 89
all 19383
imp 19384 89
+ 1377 633
= 19315 19386
imp 19387 89
all 19388
imp 19389 89
imp 19390 89
all 19391
imp 19392 89
imp 19385 19393
imp 19378 19394
* 1179 117
+ 19396 1167
+ 151 1169
= 19397 19398
imp 19399 89
all 19400
imp 19401 89
imp 19402 89
all 19403
imp 19404 89
imp 15008 19405
imp 1188 19406
all 19407
= 12795 2240
imp 19409 89
all 19410
imp 19411 89
imp 19412 89
all 19413
imp 19414 89
* 7066 117
+ 19416 2191
= 19417 15100
imp 19418 89
all 19419
imp 19420 89
imp 19421 89
all 19422
imp 19423 89
imp 12836 19424
imp 19415 19425
all 19426
all 19427
spec 15133 643 15134
spec 19428 1 19429
spec 19408 643 19430
spec 19395 1 19431
mp 1751 2169 2169
intro 19433
intro 19434
mp 1753 2169 19435
intro 19436
dne 19437
mp 1751 19432 19438
mp 1751 19439 19438
mp 19296 19369 19440
mp 19203 19287 19441
mp 15188 19195 19442
mp 14954 15177 19443
intro 19444
intro 19445
gen 19446
gen 19447
gen 19448
gen 19449
gen 19450
mp 1774 14945 19451
intro 19452
imp 4068 1585
all 19454
all 19455
all 19456
all 19457
all 19458
imp 19459 4109
imp 19460 89
imp 19461 89
imp 318 19462
imp 19463 89
imp 19464 89
imp 303 19465
imp 19466 89
imp 19467 89
all 19468
imp 19469 89
imp 19470 89
all 19471
imp 19472 89
imp 19473 89
all 19474
imp 19475 89
imp 19476 89
all 19477
imp 19478 89
+ 1612 2980
= 321 19480
imp 19481 89
all 19482
imp 19483 89
imp 19484 1585
all 19485
all 19486
all 19487
all 19488
all 19489
+ 322 562
s 19491
* 19492 117
s 19493
= 452 19494
imp 19495 89
all 19496
imp 19497 89
* 1 19494
+ 19499 348
= 132 19500
imp 19501 89
all 19502
imp 19503 89
imp 19504 89
imp 19498 19505
imp 19506 89
* 19492 5
s 19508
= 321 19509
imp 19510 89
all 19511
imp 19512 89
* 1 19509
+ 19514 319
= 17 19515
imp 19516 89
all 19517
imp 19518 89
imp 19519 89
imp 19513 19520
imp 19521 89
imp 19522 89
imp 19507 19523
imp 19524 89
imp 19525 89
imp 19490 19526
imp 19527 89
imp 19528 89
imp 318 19529
imp 19530 89
imp 19531 89
imp 303 19532
imp 19533 89
imp 19534 89
all 19535
imp 19536 89
imp 19537 89
all 19538
imp 19539 89
imp 19540 89
all 19541
imp 19542 89
imp 19543 89
all 19544
imp 19545 89
imp 19546 1709
imp 19479 19547
all 19548
all 19549
all 19550
all 19551
imp 1715 19552
all 19553
imp 4388 4238
imp 19555 89
imp 19556 89
imp 318 19557
imp 19558 89
imp 19559 89
imp 303 19560
imp 19561 89
imp 19562 89
all 19563
imp 19564 89
imp 19565 89
all 19566
imp 19567 89
imp 19568 89
all 19569
imp 19570 89
imp 19571 89
all 19572
imp 19573 89
+ 525 0
= 321 19575
imp 19576 89
all 19577
imp 19578 89
imp 19579 2411
all 19580
all 19581
all 19582
all 19583
all 19584
+ 1424 0
s 19586
* 19587 117
s 19588
= 452 19589
imp 19590 89
all 19591
imp 19592 89
* 1 19589
+ 19594 348
= 132 19595
imp 19596 89
all 19597
imp 19598 89
imp 19599 89
imp 19593 19600
imp 19601 89
* 19587 5
s 19603
= 321 19604
imp 19605 89
all 19606
imp 19607 89
* 1 19604
+ 19609 319
= 17 19610
imp 19611 89
all 19612
imp 19613 89
imp 19614 89
imp 19608 19615
imp 19616 89
imp 19617 89
imp 19602 19618
imp 19619 89
imp 19620 89
imp 19585 19621
imp 19622 89
imp 19623 89
imp 318 19624
imp 19625 89
imp 19626 89
imp 303 19627
imp 19628 89
imp 19629 89
all 19630
imp 19631 89
imp 19632 89
all 19633
imp 19634 89
imp 19635 89
all 19636
imp 19637 89
imp 19638 89
all 19639
imp 19640 89
* 348 132
* 409 19642
+ 1696 19643
+ 19644 2191
= 19645 3999
imp 19646 89
all 19647
imp 19648 89
imp 19649 89
all 19650
imp 19651 89
* 348 319
+ 1681 19653
+ 19654 2191
= 19655 2194
imp 19656 89
all 19657
imp 19658 89
imp 19659 89
all 19660
imp 19661 89
imp 19662 89
imp 19652 19663
imp 19664 89
imp 19641 19665
imp 19574 19666
all 19667
all 19668
all 19669
all 19670
ind 1715
* 330 348
* 355 17
* 409 19674
+ 19673 19675
+ 19676 1684
= 19677 14625
imp 19678 89
all 19679
imp 19680 89
imp 19681 89
all 19682
imp 19683 89
* 330 17
* 355 348
+ 19685 19686
+ 19687 1684
= 19688 1687
imp 19689 89
all 19690
imp 19691 89
imp 19692 89
all 19693
imp 19694 89
imp 19695 89
imp 19684 19696
imp 19697 89
imp 766 1585
all 19699
all 19700
all 19701
all 19702
all 19703
imp 19704 4358
imp 19705 89
imp 19706 89
imp 318 19707
imp 19708 89
imp 19709 89
imp 303 19710
imp 19711 89
imp 19712 89
all 19713
imp 19714 89
imp 19715 89
all 19716
imp 19717 89
imp 19718 89
all 19719
imp 19720 89
imp 19721 89
all 19722
imp 19723 89
imp 19724 4381
imp 766 2769
all 19726
all 19727
all 19728
all 19729
all 19730
imp 19731 841
imp 19732 89
imp 19733 89
imp 318 19734
imp 19735 89
imp 19736 89
imp 303 19737
imp 19738 89
imp 19739 89
all 19740
imp 19741 89
imp 19742 89
all 19743
imp 19744 89
imp 19745 89
all 19746
imp 19747 89
imp 19748 89
all 19749
imp 19750 89
imp 19751 864
all 19752
spec 867 355 2169
spec 19753 117 19754
spec 19725 17 19755
mp 19574 19756 2169
mp 4337 19757 4897
intro 19758
dne 19759
subst 6922 17 0 19760 7467
* 409 2708
+ 19685 19762
+ 19763 1684
= 19764 14625
imp 19765 89
all 19766
imp 19767 89
imp 19768 89
all 19769
imp 19770 89
* 330 0
+ 19772 19674
+ 19773 1684
= 19774 1687
imp 19775 89
all 19776
imp 19777 89
imp 19778 89
all 19779
imp 19780 89
imp 19781 89
imp 19771 19782
imp 19783 89
mp 4337 19757 4417
intro 19785
dne 19786
subst 7517 117 51 19787 7525
+ 2898 19762
+ 19789 1684
= 19790 14625
imp 19791 89
all 19792
imp 19793 89
imp 19794 89
all 19795
imp 19796 89
+ 19772 2697
+ 19798 1684
= 19799 1699
imp 19800 89
all 19801
imp 19802 89
imp 19803 89
all 19804
imp 19805 89
imp 19806 89
imp 19797 19807
imp 19808 89
= 319 5
imp 2210 89
imp 19810 19811
= 5390 2420
imp 19813 89
all 19814
imp 19815 89
+ 2425 1426
= 132 19817
imp 19818 89
all 19819
imp 19820 89
imp 19821 89
imp 19816 19822
imp 19823 89
= 3302 2435
imp 19825 89
all 19826
imp 19827 89
+ 2440 337
= 17 19829
imp 19830 89
all 19831
imp 19832 89
imp 19833 89
imp 19828 19834
imp 19835 89
imp 19836 89
imp 19824 19837
imp 19838 89
imp 19839 89
imp 2417 19840
imp 19841 89
imp 19842 89
imp 318 19843
imp 19844 89
imp 19845 89
imp 303 19846
imp 19847 89
imp 19848 89
all 19849
imp 19850 89
imp 19851 89
all 19852
imp 19853 89
imp 19854 89
all 19855
imp 19856 89
imp 19857 89
all 19858
imp 19859 89
= 5457 2577
imp 19861 89
all 19862
imp 19863 89
+ 2582 1424
= 132 19865
imp 19866 89
all 19867
imp 19868 89
imp 19869 89
imp 19864 19870
imp 19871 89
= 5390 2592
imp 19873 89
all 19874
imp 19875 89
+ 2597 1426
= 17 19877
imp 19878 89
all 19879
imp 19880 89
imp 19881 89
imp 19876 19882
imp 19883 89
imp 19884 89
imp 19872 19885
imp 19886 89
imp 19887 89
imp 2575 19888
imp 19889 89
imp 19890 89
imp 318 19891
imp 19892 89
imp 19893 89
imp 303 19894
imp 19895 89
imp 19896 89
all 19897
imp 19898 89
imp 19899 89
all 19900
imp 19901 89
imp 19902 89
all 19903
imp 19904 89
imp 19905 89
all 19906
imp 19907 89
= 1241 2577
imp 19909 89
all 19910
imp 19911 89
+ 2582 355
= 132 19913
imp 19914 89
all 19915
imp 19916 89
imp 19917 89
imp 19912 19918
imp 19919 89
imp 19920 4641
imp 19921 89
imp 19922 89
imp 2575 19923
imp 19924 89
imp 19925 89
imp 318 19926
imp 19927 89
imp 19928 89
imp 303 19929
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
imp 12925 89
imp 7152 19944
imp 19945 89
imp 19943 19946
imp 19908 19947
+ 323 1
= 19949 2778
imp 19950 89
all 19951
imp 19952 89
+ 2783 322
= 132 19954
imp 19955 89
all 19956
imp 19957 89
imp 19958 89
imp 19953 19959
imp 19960 89
= 5457 2793
imp 19962 89
all 19963
imp 19964 89
+ 2798 1424
= 17 19966
imp 19967 89
all 19968
imp 19969 89
imp 19970 89
imp 19965 19971
imp 19972 89
imp 19973 89
imp 19961 19974
imp 19975 89
imp 19976 89
imp 2775 19977
imp 19978 89
imp 19979 89
imp 318 19980
imp 19981 89
imp 19982 89
imp 303 19983
imp 19984 89
imp 19985 89
all 19986
imp 19987 89
imp 19988 89
all 19989
imp 19990 89
imp 19991 89
all 19992
imp 19993 89
imp 19994 89
all 19995
imp 19996 89
= 355 5
imp 7658 89
imp 19998 19999
imp 20000 89
imp 4754 20001
imp 19997 20002
all 20003
+ 2776 1
= 20005 2982
imp 20006 89
all 20007
imp 20008 89
+ 2987 396
= 132 20010
imp 20011 89
all 20012
imp 20013 89
imp 20014 89
imp 20009 20015
imp 20016 89
imp 20017 3011
imp 20018 89
imp 20019 89
imp 2979 20020
imp 20021 89
imp 20022 89
imp 318 20023
imp 20024 89
imp 20025 89
imp 303 20026
imp 20027 89
imp 20028 89
all 20029
imp 20030 89
imp 20031 89
all 20032
imp 20033 89
imp 20034 89
all 20035
imp 20036 89
imp 20037 89
all 20038
imp 20039 89
= 452 2982
imp 20041 89
all 20042
imp 20043 89
+ 2987 348
= 132 20045
imp 20046 89
all 20047
imp 20048 89
imp 20049 89
imp 20044 20050
imp 20051 89
imp 20052 7287
imp 20053 89
imp 20054 89
imp 2979 20055
imp 20056 89
imp 20057 89
imp 318 20058
imp 20059 89
imp 20060 89
imp 303 20061
imp 20062 89
imp 20063 89
all 20064
imp 20065 89
imp 20066 89
all 20067
imp 20068 89
imp 20069 89
all 20070
imp 20071 89
imp 20072 89
all 20073
imp 20074 89
= 330 5
imp 20076 1213
imp 20077 89
imp 20075 20078
imp 20040 20079
all 20080
all 20081
= 1228 6286
imp 20083 89
all 20084
imp 20085 89
+ 6291 330
= 132 20087
imp 20088 89
all 20089
imp 20090 89
imp 20091 89
imp 20086 20092
imp 20093 89
= 1241 6301
imp 20095 89
all 20096
imp 20097 89
+ 6306 355
= 17 20099
imp 20100 89
all 20101
imp 20102 89
imp 20103 89
imp 20098 20104
imp 20105 89
imp 20106 89
imp 20094 20107
imp 20108 89
imp 20109 89
imp 6284 20110
imp 20111 89
imp 20112 89
imp 318 20113
imp 20114 89
imp 20115 89
imp 303 20116
imp 20117 89
imp 20118 89
all 20119
imp 20120 89
imp 20121 89
all 20122
imp 20123 89
imp 20124 89
all 20125
imp 20126 89
imp 20127 89
all 20128
imp 20129 89
imp 6284 7333
imp 20131 89
imp 20132 89
imp 318 20133
imp 20134 89
imp 20135 89
imp 303 20136
imp 20137 89
imp 20138 89
all 20139
imp 20140 89
imp 20141 89
all 20142
imp 20143 89
imp 20144 89
all 20145
imp 20146 89
imp 20147 89
all 20148
imp 20149 89
imp 20150 1215
imp 20130 20151
all 20152
all 20153
all 20154
imp 3385 596
imp 20156 89
imp 20157 89
imp 318 20158
imp 20159 89
imp 20160 89
imp 303 20161
imp 20162 89
imp 20163 89
all 20164
imp 20165 89
imp 20166 89
all 20167
imp 20168 89
imp 20169 89
all 20170
imp 20171 89
imp 20172 89
all 20173
imp 20174 89
imp 20175 1215
imp 3405 20176
all 20177
all 20178
all 20179
all 20180
spec 1284 355 2169
spec 20181 348 20182
spec 20155 319 20183
spec 20082 132 20184
spec 20004 5 20185
spec 19948 1 20186
mp 19860 20187 2169
imp 4822 1585
all 20189
all 20190
all 20191
all 20192
all 20193
= 1241 4830
imp 20195 89
all 20196
imp 20197 89
+ 4835 355
= 132 20199
imp 20200 89
all 20201
imp 20202 89
imp 20203 89
imp 20198 20204
imp 20205 89
= 452 4845
imp 20207 89
all 20208
imp 20209 89
+ 4850 348
= 17 20211
imp 20212 89
all 20213
imp 20214 89
imp 20215 89
imp 20210 20216
imp 20217 89
imp 20218 89
imp 20206 20219
imp 20220 89
imp 20221 89
imp 20194 20222
imp 20223 89
imp 20224 89
imp 318 20225
imp 20226 89
imp 20227 89
imp 303 20228
imp 20229 89
imp 20230 89
all 20231
imp 20232 89
imp 20233 89
all 20234
imp 20235 89
imp 20236 89
all 20237
imp 20238 89
imp 20239 89
all 20240
imp 20241 89
subst 20242 6024 348 6030 2169
mp 4565 20188 20243
mp 2210 2169 2169
intro 20245
intro 20246
mp 19812 20244 20247
intro 20248
dne 20249
= 19790 1699
imp 20251 89
all 20252
imp 20253 89
imp 20254 89
all 20255
imp 20256 89
= 19799 4930
imp 20258 89
all 20259
imp 20260 89
imp 20261 89
all 20262
imp 20263 89
imp 20264 89
imp 20257 20265
imp 20266 89
mp 19810 2169 2169
intro 20268
intro 20269
mp 19812 20244 20270
intro 20271
dne 20272
+ 2898 1298
+ 20274 1684
+ 330 1686
= 20275 20276
imp 20277 89
all 20278
imp 20279 89
imp 20280 89
all 20281
imp 20282 89
+ 19772 1309
+ 20284 1684
= 20285 1699
imp 20286 89
all 20287
imp 20288 89
imp 20289 89
all 20290
imp 20291 89
imp 20292 89
imp 20283 20293
imp 20294 89
+ 1299 2900
= 20296 2903
imp 20297 89
all 20298
imp 20299 89
imp 20300 89
all 20301
imp 20302 89
+ 1310 2900
= 20304 2913
imp 20305 89
all 20306
imp 20307 89
imp 20308 89
all 20309
imp 20310 89
imp 20311 89
imp 20303 20312
imp 20313 89
all 20314
spec 1323 355 2169
spec 20315 319 20316
spec 20295 132 20317
subst 20267 319 5 20273 20318
subst 19809 132 1 20250 20319
subst 19784 51 117 19788 20320
subst 19698 0 17 19761 20321
intro 20322
intro 20323
gen 20324
gen 20325
gen 20326
gen 20327
mp 19671 19672 20328
imp 2370 2973
all 20330
all 20331
all 20332
all 20333
all 20334
imp 20335 3537
imp 20336 89
imp 20337 89
imp 318 20338
imp 20339 89
imp 20340 89
imp 303 20341
imp 20342 89
imp 20343 89
all 20344
imp 20345 89
imp 20346 89
all 20347
imp 20348 89
imp 20349 89
all 20350
imp 20351 89
imp 20352 89
all 20353
imp 20354 89
= 452 1424
imp 20356 89
all 20357
imp 20358 89
= 321 1424
imp 20360 89
all 20361
imp 20362 89
imp 20363 89
imp 20359 20364
imp 20365 89
= 5201 1460
imp 20367 89
all 20368
imp 20369 89
imp 20370 89
all 20371
imp 20372 89
= 5209 1471
imp 20374 89
all 20375
imp 20376 89
imp 20377 89
all 20378
imp 20379 89
imp 20380 89
imp 20373 20381
imp 20382 89
imp 20383 89
imp 20366 20384
imp 20385 89
imp 20386 89
imp 20355 20387
imp 20388 89
imp 20389 89
all 20390
imp 20391 89
imp 20392 89
all 20393
imp 4965 2769
all 20395
all 20396
all 20397
all 20398
all 20399
imp 20400 5006
imp 20401 89
imp 20402 89
imp 318 20403
imp 20404 89
imp 20405 89
imp 303 20406
imp 20407 89
imp 20408 89
all 20409
imp 20410 89
imp 20411 89
all 20412
imp 20413 89
imp 20414 89
all 20415
imp 20416 89
imp 20417 89
all 20418
imp 20419 89
imp 2569 3172
all 20421
all 20422
all 20423
all 20424
all 20425
imp 20426 4644
imp 20427 89
imp 20428 89
imp 318 20429
imp 20430 89
imp 20431 89
imp 303 20432
imp 20433 89
imp 20434 89
all 20435
imp 20436 89
imp 20437 89
all 20438
imp 20439 89
imp 20440 89
all 20441
imp 20442 89
imp 20443 89
all 20444
imp 20445 89
= 1241 322
imp 20447 89
all 20448
imp 20449 89
imp 20450 5288
imp 20451 89
+ 330 780
= 5291 20453
imp 20454 89
all 20455
imp 20456 89
imp 20457 89
all 20458
imp 20459 89
imp 20460 5309
imp 20461 89
imp 20462 89
imp 20452 20463
imp 20464 89
imp 20465 89
imp 20446 20466
imp 20467 89
imp 20468 89
all 20469
imp 20470 89
imp 20471 89
all 20472
imp 20473 89
imp 20420 20474
imp 5102 2973
all 20476
all 20477
all 20478
all 20479
all 20480
imp 20481 5143
imp 20482 89
imp 20483 89
imp 318 20484
imp 20485 89
imp 20486 89
imp 303 20487
imp 20488 89
imp 20489 89
all 20490
imp 20491 89
imp 20492 89
all 20493
imp 20494 89
imp 20495 89
all 20496
imp 20497 89
imp 20498 89
all 20499
imp 20500 89
imp 2727 3379
all 20502
all 20503
all 20504
all 20505
all 20506
imp 20507 4734
imp 20508 89
imp 20509 89
imp 318 20510
imp 20511 89
imp 20512 89
imp 303 20513
imp 20514 89
imp 20515 89
all 20516
imp 20517 89
imp 20518 89
all 20519
imp 20520 89
imp 20521 89
all 20522
imp 20523 89
imp 20524 89
all 20525
imp 20526 89
imp 20527 5775
imp 20528 89
imp 20529 89
all 20530
imp 20531 89
imp 20532 89
all 20533
imp 20534 89
imp 20501 20535
all 20536
spec 5878 132 5880
spec 20537 117 20538
spec 20475 17 20539
mp 19479 20540 2169
* 337 348
* 409 1680
+ 20542 20543
+ 20544 2900
= 20545 5074
imp 20546 89
all 20547
imp 20548 89
imp 20549 89
all 20550
imp 20551 89
+ 3102 19673
+ 20553 2900
= 20554 2903
imp 20555 89
all 20556
imp 20557 89
imp 20558 89
all 20559
imp 20560 89
imp 20561 89
imp 20552 20562
imp 20563 89
* 409 20542
+ 1516 20565
+ 20566 1430
= 20567 1433
imp 20568 89
all 20569
imp 20570 89
imp 20571 89
all 20572
imp 20573 89
* 337 355
+ 1504 20575
+ 20576 1430
= 20577 1445
imp 20578 89
all 20579
imp 20580 89
imp 20581 89
all 20582
imp 20583 89
imp 20584 89
imp 20574 20585
imp 20586 89
+ 2943 1543
= 321 20588
imp 20589 89
all 20590
imp 20591 89
imp 20592 3379
all 20593
all 20594
all 20595
all 20596
all 20597
+ 525 396
s 20599
* 20600 117
s 20601
= 452 20602
imp 20603 89
all 20604
imp 20605 89
* 1 20602
+ 20607 348
= 132 20608
imp 20609 89
all 20610
imp 20611 89
imp 20612 89
imp 20606 20613
imp 20614 89
* 20600 5
s 20616
= 321 20617
imp 20618 89
all 20619
imp 20620 89
* 1 20617
+ 20622 319
= 17 20623
imp 20624 89
all 20625
imp 20626 89
imp 20627 89
imp 20621 20628
imp 20629 89
imp 20630 89
imp 20615 20631
imp 20632 89
imp 20633 89
imp 20598 20634
imp 20635 89
imp 20636 89
imp 318 20637
imp 20638 89
imp 20639 89
imp 303 20640
imp 20641 89
imp 20642 89
all 20643
imp 20644 89
imp 20645 89
all 20646
imp 20647 89
imp 20648 89
all 20649
imp 20650 89
imp 20651 89
all 20652
imp 20653 89
+ 355 415
= 5751 20655
imp 20656 89
all 20657
imp 20658 89
imp 20659 89
all 20660
imp 20661 89
+ 348 415
= 5760 20663
imp 20664 89
all 20665
imp 20666 89
imp 20667 89
all 20668
imp 20669 89
imp 20670 89
imp 20662 20671
imp 20672 89
imp 20673 89
imp 7018 20674
imp 20675 89
imp 20676 89
imp 20654 20677
imp 20678 89
imp 20679 89
all 20680
imp 20681 89
imp 20682 89
all 20683
+ 1555 525
s 20685
= 321 20686
imp 20687 89
all 20688
imp 20689 89
imp 20690 2973
all 20691
all 20692
all 20693
all 20694
all 20695
+ 412 1424
s 20697
s 20698
* 20699 117
s 20700
= 1228 20701
imp 20702 89
all 20703
imp 20704 89
* 1 20701
+ 20706 330
= 132 20707
imp 20708 89
all 20709
imp 20710 89
imp 20711 89
imp 20705 20712
imp 20713 89
* 20699 5
s 20715
= 1241 20716
imp 20717 89
all 20718
imp 20719 89
* 1 20716
+ 20721 355
= 17 20722
imp 20723 89
all 20724
imp 20725 89
imp 20726 89
imp 20720 20727
imp 20728 89
imp 20729 89
imp 20714 20730
imp 20731 89
imp 20732 89
imp 20696 20733
imp 20734 89
imp 20735 89
imp 318 20736
imp 20737 89
imp 20738 89
imp 303 20739
imp 20740 89
imp 20741 89
all 20742
imp 20743 89
imp 20744 89
all 20745
imp 20746 89
imp 20747 89
all 20748
imp 20749 89
imp 20750 89
all 20751
imp 20752 89
+ 2739 1612
s 20754
= 321 20755
imp 20756 89
all 20757
imp 20758 89
imp 20759 3172
all 20760
all 20761
all 20762
all 20763
all 20764
+ 513 322
s 20766
s 20767
* 20768 117
s 20769
= 3302 20770
imp 20771 89
all 20772
imp 20773 89
* 1 20770
+ 20775 337
= 132 20776
imp 20777 89
all 20778
imp 20779 89
imp 20780 89
imp 20774 20781
imp 20782 89
* 20768 5
s 20784
= 321 20785
imp 20786 89
all 20787
imp 20788 89
* 1 20785
+ 20790 319
= 17 20791
imp 20792 89
all 20793
imp 20794 89
imp 20795 89
imp 20789 20796
imp 20797 89
imp 20798 89
imp 20783 20799
imp 20800 89
imp 20801 89
imp 20765 20802
imp 20803 89
imp 20804 89
imp 318 20805
imp 20806 89
imp 20807 89
imp 303 20808
imp 20809 89
imp 20810 89
all 20811
imp 20812 89
imp 20813 89
all 20814
imp 20815 89
imp 20816 89
all 20817
imp 20818 89
imp 20819 89
all 20820
imp 20821 89
+ 3142 1555
= 321 20823
imp 20824 89
all 20825
imp 20826 89
imp 20827 3599
all 20828
all 20829
all 20830
all 20831
all 20832
s 1613
* 20834 117
s 20835
= 452 20836
imp 20837 89
all 20838
imp 20839 89
* 1 20836
+ 20841 348
= 132 20842
imp 20843 89
all 20844
imp 20845 89
imp 20846 89
imp 20840 20847
imp 20848 89
* 20834 5
s 20850
= 321 20851
imp 20852 89
all 20853
imp 20854 89
* 1 20851
+ 20856 319
= 17 20857
imp 20858 89
all 20859
imp 20860 89
imp 20861 89
imp 20855 20862
imp 20863 89
imp 20864 89
imp 20849 20865
imp 20866 89
imp 20867 89
imp 20833 20868
imp 20869 89
imp 20870 89
imp 318 20871
imp 20872 89
imp 20873 89
imp 303 20874
imp 20875 89
imp 20876 89
all 20877
imp 20878 89
imp 20879 89
all 20880
imp 20881 89
imp 20882 89
all 20883
imp 20884 89
imp 20885 89
all 20886
imp 20887 89
imp 7046 5840
imp 20889 89
+ 330 3695
= 5843 20891
imp 20892 89
all 20893
imp 20894 89
imp 20895 89
all 20896
imp 20897 89
imp 20898 5861
imp 20899 89
imp 20900 89
imp 20890 20901
imp 20902 89
imp 20903 89
imp 20888 20904
imp 20905 89
imp 20906 89
all 20907
imp 20908 89
imp 20909 89
all 20910
imp 20911 89
imp 20822 20912
s 20588
= 321 20914
imp 20915 89
all 20916
imp 20917 89
imp 20918 3379
all 20919
all 20920
all 20921
all 20922
all 20923
s 20600
* 20925 117
s 20926
= 452 20927
imp 20928 89
all 20929
imp 20930 89
* 1 20927
+ 20932 348
= 132 20933
imp 20934 89
all 20935
imp 20936 89
imp 20937 89
imp 20931 20938
imp 20939 89
* 20925 5
s 20941
= 321 20942
imp 20943 89
all 20944
imp 20945 89
* 1 20942
+ 20947 319
= 17 20948
imp 20949 89
all 20950
imp 20951 89
imp 20952 89
imp 20946 20953
imp 20954 89
imp 20955 89
imp 20940 20956
imp 20957 89
imp 20958 89
imp 20924 20959
imp 20960 89
imp 20961 89
imp 318 20962
imp 20963 89
imp 20964 89
imp 303 20965
imp 20966 89
imp 20967 89
all 20968
imp 20969 89
imp 20970 89
all 20971
imp 20972 89
imp 20973 89
all 20974
imp 20975 89
imp 20976 89
all 20977
imp 20978 89
+ 3349 2739
= 321 20980
imp 20981 89
all 20982
imp 20983 89
imp 20984 3792
all 20985
all 20986
all 20987
all 20988
all 20989
+ 1543 513
s 20991
* 20992 117
s 20993
= 452 20994
imp 20995 89
all 20996
imp 20997 89
* 1 20994
+ 20999 348
= 132 21000
imp 21001 89
all 21002
imp 21003 89
imp 21004 89
imp 20998 21005
imp 21006 89
* 20992 5
s 21008
= 321 21009
imp 21010 89
all 21011
imp 21012 89
* 1 21009
+ 21014 319
= 17 21015
imp 21016 89
all 21017
imp 21018 89
imp 21019 89
imp 21013 21020
imp 21021 89
imp 21022 89
imp 21007 21023
imp 21024 89
imp 21025 89
imp 20990 21026
imp 21027 89
imp 21028 89
imp 318 21029
imp 21030 89
imp 21031 89
imp 303 21032
imp 21033 89
imp 21034 89
all 21035
imp 21036 89
imp 21037 89
all 21038
imp 21039 89
imp 21040 89
all 21041
imp 21042 89
imp 21043 89
all 21044
imp 21045 89
+ 630 526
+ 319 528
= 21047 21048
imp 21049 89
all 21050
imp 21051 89
imp 21052 89
all 21053
imp 21054 89
+ 643 526
+ 132 528
= 21056 21057
imp 21058 89
all 21059
imp 21060 89
imp 21061 89
all 21062
imp 21063 89
imp 21064 89
imp 21055 21065
imp 21066 89
imp 21067 89
imp 7131 21068
imp 21069 89
imp 21070 89
imp 21046 21071
imp 21072 89
imp 21073 89
all 21074
imp 21075 89
imp 21076 89
all 21077
imp 21078 89
imp 20979 21079
all 21080
imp 327 3599
all 21082
all 21083
all 21084
all 21085
all 21086
imp 21087 488
imp 21088 89
imp 21089 89
imp 318 21090
imp 21091 89
imp 21092 89
imp 303 21093
imp 21094 89
imp 21095 89
all 21096
imp 21097 89
imp 21098 89
all 21099
imp 21100 89
imp 21101 89
all 21102
imp 21103 89
imp 21104 89
all 21105
imp 21106 89
= 174 3762
imp 21108 89
all 21109
imp 21110 89
= 7 3762
imp 21112 89
all 21113
imp 21114 89
imp 21115 89
imp 21111 21116
imp 21117 89
v n26
* 21119 5
+ 411 21120
* 21119 1
+ 117 21122
= 21121 21123
imp 21124 89
all 21125
imp 21126 89
imp 21127 89
all 21128
imp 21129 89
+ 425 21120
+ 17 21122
= 21131 21132
imp 21133 89
all 21134
imp 21135 89
imp 21136 89
all 21137
imp 21138 89
imp 21139 89
imp 21130 21140
imp 21141 89
imp 21142 89
imp 21118 21143
imp 21144 89
imp 395 21145
imp 380 21146
imp 364 21147
imp 346 21148
imp 512 21149
all 21150
all 21151
all 21152
all 21153
all 21154
imp 21155 596
imp 21156 89
imp 21157 89
imp 318 21158
imp 21159 89
imp 21160 89
imp 303 21161
imp 21162 89
imp 21163 89
all 21164
imp 21165 89
imp 21166 89
all 21167
imp 21168 89
imp 21169 89
all 21170
imp 21171 89
imp 21172 89
all 21173
imp 21174 89
+ 630 1850
+ 319 1852
= 21176 21177
imp 21178 89
all 21179
imp 21180 89
imp 21181 89
all 21182
imp 21183 89
+ 643 1850
+ 132 1852
= 21185 21186
imp 21187 89
all 21188
imp 21189 89
imp 21190 89
all 21191
imp 21192 89
imp 21193 89
imp 21184 21194
imp 21195 89
imp 21196 89
imp 7180 21197
imp 21198 89
imp 21199 89
imp 21175 21200
imp 21201 89
imp 21202 89
all 21203
imp 21204 89
imp 21205 89
all 21206
imp 21207 89
imp 21107 21208
all 21209
all 21210
+ 337 348
spec 671 1426 2169
spec 21211 21212 21213
spec 21081 117 21214
spec 20913 17 21215
imp 4822 3172
all 21217
all 21218
all 21219
all 21220
all 21221
imp 21222 4862
imp 21223 89
imp 21224 89
imp 318 21225
imp 21226 89
imp 21227 89
imp 303 21228
imp 21229 89
imp 21230 89
all 21231
imp 21232 89
imp 21233 89
all 21234
imp 21235 89
imp 21236 89
all 21237
imp 21238 89
imp 21239 89
all 21240
imp 21241 89
+ 337 451
s 21212
+ 1426 453
= 21245 1
+ 348 337
+ 51 21247
+ 1426 355
s 21249
= 1 21250
= 21250 1
+ 21247 51
+ 355 1426
+ 21254 51
= 21255 1
+ 51 337
+ 348 21257
spec 5955 337 5962
+ 337 51
+ 348 21260
+ 1426 51
+ 355 21262
= 21263 5953
+ 1426 1
+ 1 1426
= 21265 21266
spec 15 337 2169
spec 21267 51 21268
refl 21261
law 21270
subst 21264 21260 21257 21269 21271
+ 21254 1
+ 355 21265
= 21273 21274
spec 5982 337 5983
spec 21275 51 21276
subst 21256 21261 21258 21272 21277
subst 21256 21258 21248 21259 21278
s 21247
= 1 21255
+ 21247 0
s 21282
+ 21254 0
s 21284
= 21285 198
add0 21247
law 21287
refl 21283
law 21289
subst 21286 21282 21247 21288 21290
addS 21247 0
law 21292
subst 21256 21283 21280 21291 21293
refl 21253
law 21295
subst 21281 21253 21280 21294 21296
= 21250 198
spec 21267 348 21268
refl 21244
law 21300
subst 21298 21212 21247 21299 21301
subst 21252 21280 21253 21297 21302
subst 21252 21253 21248 21279 21303
subst 21251 21244 21248 21304 21301
+ 337 6009
+ 1426 5950
= 21307 1
+ 51 21212
+ 51 21249
= 21310 221
refl 21309
law 21312
subst 21311 21212 21247 21299 21313
+ 1426 221
+ 51 21265
= 21315 21316
+ 1424 8
+ 1424 1
+ 5 21319
= 21318 21320
all 21321
spec 34 337 2169
spec 21322 51 21323
spec 21317 348 21324
subst 21308 21309 21248 21314 21325
= 21245 21265
refl 21243
law 21328
subst 21327 451 6009 6040 21329
subst 21246 21306 21248 21326 21330
subst 21246 21248 21244 21305 21331
subst 21242 21243 21244 21332 2169
mp 20753 21216 21333
* 409 1516
+ 1441 21335
+ 21336 778
+ 348 780
= 21337 21338
imp 21339 89
all 21340
imp 21341 89
imp 21342 89
all 21343
imp 21344 89
+ 1503 1427
+ 21346 778
= 21347 5292
imp 21348 89
all 21349
imp 21350 89
imp 21351 89
all 21352
imp 21353 89
imp 21354 89
imp 21345 21355
imp 21356 89
* 322 337
* 409 1441
+ 21358 21359
+ 21360 413
= 21361 20655
imp 21362 89
all 21363
imp 21364 89
imp 21365 89
all 21366
imp 21367 89
* 322 330
+ 21369 1425
+ 21370 413
= 21371 20663
imp 21372 89
all 21373
imp 21374 89
imp 21375 89
all 21376
imp 21377 89
imp 21378 89
imp 21368 21379
imp 21380 89
+ 337 415
= 414 21382
imp 21383 89
all 21384
imp 21385 89
imp 21386 89
all 21387
imp 21388 89
+ 330 415
= 426 21390
imp 21391 89
all 21392
imp 21393 89
imp 21394 89
all 21395
imp 21396 89
imp 21397 89
imp 21389 21398
imp 21399 89
* 322 319
* 409 3483
+ 21401 21402
+ 21403 413
= 21404 416
imp 21405 89
all 21406
imp 21407 89
imp 21408 89
all 21409
imp 21410 89
* 322 132
+ 21412 3473
+ 21413 413
= 21414 427
imp 21415 89
all 21416
imp 21417 89
imp 21418 89
all 21419
imp 21420 89
imp 21421 89
imp 21411 21422
imp 21423 89
* 396 348
* 409 21401
+ 21425 21426
+ 21427 3693
= 21428 5853
imp 21429 89
all 21430
imp 21431 89
imp 21432 89
all 21433
imp 21434 89
* 396 319
* 322 348
+ 21436 21437
+ 21438 3693
= 21439 3696
imp 21440 89
all 21441
imp 21442 89
imp 21443 89
all 21444
imp 21445 89
imp 21446 89
imp 21435 21447
imp 21448 89
+ 6958 3693
+ 1426 3695
= 21450 21451
imp 21452 89
all 21453
imp 21454 89
imp 21455 89
all 21456
imp 21457 89
+ 6967 3693
+ 337 3695
= 21459 21460
imp 21461 89
all 21462
imp 21463 89
imp 21464 89
all 21465
imp 21466 89
imp 21467 89
imp 21458 21468
imp 21469 89
+ 6980 3693
= 21471 20891
imp 21472 89
all 21473
imp 21474 89
imp 21475 89
all 21476
imp 21477 89
+ 6989 3693
= 21479 3705
imp 21480 89
all 21481
imp 21482 89
imp 21483 89
all 21484
imp 21485 89
imp 21486 89
imp 21478 21487
imp 21488 89
* 396 1426
* 409 21358
+ 21490 21491
+ 21492 3693
= 21493 20891
imp 21494 89
all 21495
imp 21496 89
imp 21497 89
all 21498
imp 21499 89
* 396 337
* 322 1426
+ 21501 21502
+ 21503 3693
= 21504 3705
imp 21505 89
all 21506
imp 21507 89
imp 21508 89
all 21509
imp 21510 89
imp 21511 89
imp 21500 21512
imp 21513 89
imp 21489 21514
imp 21470 21515
imp 21449 21516
* 412 355
* 409 21425
+ 21518 21519
+ 21520 526
= 21521 21048
imp 21522 89
all 21523
imp 21524 89
imp 21525 89
all 21526
imp 21527 89
* 412 348
* 396 355
+ 21529 21530
+ 21531 526
= 21532 21057
imp 21533 89
all 21534
imp 21535 89
imp 21536 89
all 21537
imp 21538 89
imp 21539 89
imp 21528 21540
imp 21541 89
+ 1166 526
+ 1424 528
= 21543 21544
imp 21545 89
all 21546
imp 21547 89
imp 21548 89
all 21549
imp 21550 89
+ 1179 526
+ 1426 528
= 21552 21553
imp 21554 89
all 21555
imp 21556 89
imp 21557 89
all 21558
imp 21559 89
imp 21560 89
imp 21551 21561
imp 21562 89
* 412 1424
* 409 21490
+ 21564 21565
+ 21566 526
= 21567 529
imp 21568 89
all 21569
imp 21570 89
imp 21571 89
all 21572
imp 21573 89
* 412 1426
* 396 1424
+ 21575 21576
+ 21577 526
= 21578 538
imp 21579 89
all 21580
imp 21581 89
imp 21582 89
all 21583
imp 21584 89
imp 21585 89
imp 21574 21586
imp 21587 89
imp 548 21588
imp 21563 21589
imp 21542 21590
all 21591
* 513 330
* 409 21518
+ 21593 21594
+ 21595 1850
+ 348 1852
= 21596 21597
imp 21598 89
all 21599
imp 21600 89
imp 21601 89
all 21602
imp 21603 89
* 513 355
* 412 330
+ 21605 21606
+ 21607 1850
= 21608 21186
imp 21609 89
all 21610
imp 21611 89
imp 21612 89
all 21613
imp 21614 89
imp 21615 89
imp 21604 21616
imp 21617 89
+ 7057 1850
+ 322 1852
= 21619 21620
imp 21621 89
all 21622
imp 21623 89
imp 21624 89
all 21625
imp 21626 89
+ 7066 1850
+ 1424 1852
= 21628 21629
imp 21630 89
all 21631
imp 21632 89
imp 21633 89
all 21634
imp 21635 89
imp 21636 89
imp 21627 21637
imp 21638 89
+ 7078 1850
= 21640 1853
imp 21641 89
all 21642
imp 21643 89
imp 21644 89
all 21645
imp 21646 89
+ 7087 1850
= 21648 1862
imp 21649 89
all 21650
imp 21651 89
imp 21652 89
all 21653
imp 21654 89
imp 21655 89
imp 21647 21656
imp 21657 89
* 513 322
* 409 21564
+ 21659 21660
+ 21661 1850
= 21662 1853
imp 21663 89
all 21664
imp 21665 89
imp 21666 89
all 21667
imp 21668 89
* 513 1424
* 412 322
+ 21670 21671
+ 21672 1850
= 21673 1862
imp 21674 89
all 21675
imp 21676 89
imp 21677 89
all 21678
imp 21679 89
imp 21680 89
imp 21669 21681
imp 21682 89
imp 21658 21683
imp 21639 21684
imp 21618 21685
all 21686
all 21687
* 525 337
* 409 21593
+ 21689 21690
+ 21691 2382
+ 319 2384
= 21692 21693
imp 21694 89
all 21695
imp 21696 89
imp 21697 89
all 21698
imp 21699 89
* 525 330
* 513 337
+ 21701 21702
+ 21703 2382
+ 132 2384
= 21704 21705
imp 21706 89
all 21707
imp 21708 89
imp 21709 89
all 21710
imp 21711 89
imp 21712 89
imp 21700 21713
imp 21714 89
+ 1458 2382
+ 396 2384
= 21716 21717
imp 21718 89
all 21719
imp 21720 89
imp 21721 89
all 21722
imp 21723 89
+ 1469 2382
+ 322 2384
= 21725 21726
imp 21727 89
all 21728
imp 21729 89
imp 21730 89
all 21731
imp 21732 89
imp 21733 89
imp 21724 21734
imp 21735 89
* 525 396
* 409 21659
+ 21737 21738
+ 21739 2382
= 21740 2385
imp 21741 89
all 21742
imp 21743 89
imp 21744 89
all 21745
imp 21746 89
* 525 322
* 513 396
+ 21748 21749
+ 21750 2382
= 21751 2394
imp 21752 89
all 21753
imp 21754 89
imp 21755 89
all 21756
imp 21757 89
imp 21758 89
imp 21747 21759
imp 21760 89
imp 2404 21761
imp 21736 21762
imp 21715 21763
all 21764
all 21765
all 21766
* 1612 1426
* 409 21689
+ 21768 21769
+ 21770 1556
+ 319 1558
= 21771 21772
imp 21773 89
all 21774
imp 21775 89
imp 21776 89
all 21777
imp 21778 89
* 1612 337
* 525 1426
+ 21780 21781
+ 21782 1556
+ 132 1558
= 21783 21784
imp 21785 89
all 21786
imp 21787 89
imp 21788 89
all 21789
imp 21790 89
imp 21791 89
imp 21779 21792
imp 21793 89
+ 12409 1556
+ 412 1558
= 21795 21796
imp 21797 89
all 21798
imp 21799 89
imp 21800 89
all 21801
imp 21802 89
+ 14066 1556
+ 348 1558
= 21804 21805
imp 21806 89
all 21807
imp 21808 89
imp 21809 89
all 21810
imp 21811 89
imp 21812 89
imp 21803 21813
imp 21814 89
* 1612 412
* 525 348
* 409 21817
+ 21816 21818
+ 21819 1556
= 21820 1559
imp 21821 89
all 21822
imp 21823 89
imp 21824 89
all 21825
imp 21826 89
* 1612 348
* 525 412
+ 21828 21829
+ 21830 1556
= 21831 1568
imp 21832 89
all 21833
imp 21834 89
imp 21835 89
all 21836
imp 21837 89
imp 21838 89
imp 21827 21839
imp 21840 89
imp 1578 21841
imp 21815 21842
imp 21794 21843
all 21844
all 21845
all 21846
all 21847
* 1543 1424
* 409 21768
+ 21849 21850
+ 21851 2740
+ 319 2742
= 21852 21853
imp 21854 89
all 21855
imp 21856 89
imp 21857 89
all 21858
imp 21859 89
* 1543 1426
* 1612 1424
+ 21861 21862
+ 21863 2740
+ 132 2742
= 21864 21865
imp 21866 89
all 21867
imp 21868 89
imp 21869 89
all 21870
imp 21871 89
imp 21872 89
imp 21860 21873
imp 21874 89
* 287 1424
* 409 1426
+ 21876 21877
+ 21878 2740
+ 355 2742
= 21879 21880
imp 21881 89
all 21882
imp 21883 89
imp 21884 89
all 21885
imp 21886 89
+ 1424 7181
+ 21888 2740
+ 348 2742
= 21889 21890
imp 21891 89
all 21892
imp 21893 89
imp 21894 89
all 21895
imp 21896 89
imp 21897 89
imp 21887 21898
imp 21899 89
* 1543 355
* 409 21828
+ 21901 21902
+ 21903 2740
= 21904 2743
imp 21905 89
all 21906
imp 21907 89
imp 21908 89
all 21909
imp 21910 89
* 1543 348
* 1612 355
+ 21912 21913
+ 21914 2740
= 21915 2752
imp 21916 89
all 21917
imp 21918 89
imp 21919 89
all 21920
imp 21921 89
imp 21922 89
imp 21911 21923
imp 21924 89
imp 2762 21925
imp 21900 21926
imp 21875 21927
all 21928
all 21929
all 21930
all 21931
all 21932
* 1555 322
* 1543 330
* 409 21935
+ 21934 21936
+ 21937 2944
+ 319 2946
= 21938 21939
imp 21940 89
all 21941
imp 21942 89
imp 21943 89
all 21944
imp 21945 89
* 1555 330
* 1543 322
+ 21947 21948
+ 21949 2944
+ 132 2946
= 21950 21951
imp 21952 89
all 21953
imp 21954 89
imp 21955 89
all 21956
imp 21957 89
imp 21958 89
imp 21946 21959
imp 21960 89
* 287 322
+ 21962 1457
+ 21963 2944
+ 355 2946
= 21964 21965
imp 21966 89
all 21967
imp 21968 89
imp 21969 89
all 21970
imp 21971 89
+ 322 1468
+ 21973 2944
+ 348 2946
= 21974 21975
imp 21976 89
all 21977
imp 21978 89
imp 21979 89
all 21980
imp 21981 89
imp 21982 89
imp 21972 21983
imp 21984 89
* 1555 355
* 409 21912
+ 21986 21987
+ 21988 2944
= 21989 2947
imp 21990 89
all 21991
imp 21992 89
imp 21993 89
all 21994
imp 21995 89
* 1555 348
+ 21997 21901
+ 21998 2944
= 21999 2956
imp 22000 89
all 22001
imp 22002 89
imp 22003 89
all 22004
imp 22005 89
imp 22006 89
imp 21996 22007
imp 22008 89
imp 2966 22009
imp 21985 22010
imp 21961 22011
all 22012
all 22013
all 22014
all 22015
all 22016
all 22017
* 2739 337
* 409 21947
+ 22019 22020
+ 22021 3143
+ 319 3145
= 22022 22023
imp 22024 89
all 22025
imp 22026 89
imp 22027 89
all 22028
imp 22029 89
* 2739 330
* 1555 337
+ 22031 22032
+ 22033 3143
+ 132 3145
= 22034 22035
imp 22036 89
all 22037
imp 22038 89
imp 22039 89
all 22040
imp 22041 89
imp 22042 89
imp 22030 22043
imp 22044 89
+ 1458 3143
+ 355 3145
= 22046 22047
imp 22048 89
all 22049
imp 22050 89
imp 22051 89
all 22052
imp 22053 89
+ 1469 3143
+ 348 3145
= 22055 22056
imp 22057 89
all 22058
imp 22059 89
imp 22060 89
all 22061
imp 22062 89
imp 22063 89
imp 22054 22064
imp 22065 89
* 2739 355
* 409 21997
+ 22067 22068
+ 22069 3143
= 22070 3146
imp 22071 89
all 22072
imp 22073 89
imp 22074 89
all 22075
imp 22076 89
* 2739 348
+ 22078 21986
+ 22079 3143
= 22080 3155
imp 22081 89
all 22082
imp 22083 89
imp 22084 89
all 22085
imp 22086 89
imp 22087 89
imp 22077 22088
imp 22089 89
imp 3165 22090
imp 22066 22091
imp 22045 22092
all 22093
all 22094
all 22095
all 22096
all 22097
all 22098
all 22099
* 2943 337
+ 22101 1428
+ 22102 3350
+ 319 3352
= 22103 22104
imp 22105 89
all 22106
imp 22107 89
imp 22108 89
all 22109
imp 22110 89
* 2943 330
+ 22112 1442
+ 22113 3350
+ 132 3352
= 22114 22115
imp 22116 89
all 22117
imp 22118 89
imp 22119 89
all 22120
imp 22121 89
imp 22122 89
imp 22111 22123
imp 22124 89
+ 1458 3350
+ 355 3352
= 22126 22127
imp 22128 89
all 22129
imp 22130 89
imp 22131 89
all 22132
imp 22133 89
+ 1469 3350
+ 348 3352
= 22135 22136
imp 22137 89
all 22138
imp 22139 89
imp 22140 89
all 22141
imp 22142 89
imp 22143 89
imp 22134 22144
imp 22145 89
* 2943 355
+ 22147 1505
+ 22148 3350
= 22149 3353
imp 22150 89
all 22151
imp 22152 89
imp 22153 89
all 22154
imp 22155 89
* 2943 348
+ 22157 1516
+ 22158 3350
= 22159 3362
imp 22160 89
all 22161
imp 22162 89
imp 22163 89
all 22164
imp 22165 89
imp 22166 89
imp 22156 22167
imp 22168 89
imp 3372 22169
imp 22146 22170
imp 22125 22171
all 22172
all 22173
all 22174
all 22175
all 22176
all 22177
all 22178
all 22179
+ 1429 3570
+ 319 3572
= 22181 22182
imp 22183 89
all 22184
imp 22185 89
imp 22186 89
all 22187
imp 22188 89
+ 1443 3570
+ 132 3572
= 22190 22191
imp 22192 89
all 22193
imp 22194 89
imp 22195 89
all 22196
imp 22197 89
imp 22198 89
imp 22189 22199
imp 22200 89
+ 1458 3570
+ 355 3572
= 22202 22203
imp 22204 89
all 22205
imp 22206 89
imp 22207 89
all 22208
imp 22209 89
+ 1469 3570
+ 348 3572
= 22211 22212
imp 22213 89
all 22214
imp 22215 89
imp 22216 89
all 22217
imp 22218 89
imp 22219 89
imp 22210 22220
imp 22221 89
+ 1506 3570
= 22223 3573
imp 22224 89
all 22225
imp 22226 89
imp 22227 89
all 22228
imp 22229 89
+ 1517 3570
= 22231 3582
imp 22232 89
all 22233
imp 22234 89
imp 22235 89
all 22236
imp 22237 89
imp 22238 89
imp 22230 22239
imp 22240 89
imp 3592 22241
imp 22222 22242
imp 22201 22243
all 22244
all 22245
all 22246
all 22247
all 22248
all 22249
all 22250
all 22251
all 22252
spec 1541 322 2169
spec 22253 1426 22254
spec 22180 337 22255
spec 22100 117 22256
spec 22018 17 22257
spec 21933 355 22258
spec 21848 348 22259
spec 21767 5 22260
spec 21688 1 22261
spec 21592 319 22262
spec 21517 132 22263
imp 20507 4686
imp 22265 89
imp 22266 89
imp 318 22267
imp 22268 89
imp 22269 89
imp 303 22270
imp 22271 89
imp 22272 89
all 22273
imp 22274 89
imp 22275 89
all 22276
imp 22277 89
imp 22278 89
all 22279
imp 22280 89
imp 22281 89
all 22282
imp 22283 89
imp 2931 3599
all 22285
all 22286
all 22287
all 22288
all 22289
imp 22290 6206
imp 22291 89
imp 22292 89
imp 318 22293
imp 22294 89
imp 22295 89
imp 303 22296
imp 22297 89
imp 22298 89
all 22299
imp 22300 89
imp 22301 89
all 22302
imp 22303 89
imp 22304 89
all 22305
imp 22306 89
imp 22307 89
all 22308
imp 22309 89
= 1241 20836
imp 22311 89
all 22312
imp 22313 89
+ 20841 355
= 132 22315
imp 22316 89
all 22317
imp 22318 89
imp 22319 89
imp 22314 22320
imp 22321 89
imp 22322 20865
imp 22323 89
imp 22324 89
imp 20833 22325
imp 22326 89
imp 22327 89
imp 318 22328
imp 22329 89
imp 22330 89
imp 303 22331
imp 22332 89
imp 22333 89
all 22334
imp 22335 89
imp 22336 89
all 22337
imp 22338 89
imp 22339 89
all 22340
imp 22341 89
imp 22342 89
all 22343
imp 22344 89
= 21439 3705
imp 22346 89
all 22347
imp 22348 89
imp 22349 89
all 22350
imp 22351 89
imp 22352 89
imp 21435 22353
imp 22354 89
imp 22345 22355
imp 22310 22356
imp 6278 3792
all 22358
all 22359
all 22360
all 22361
all 22362
imp 22363 6378
imp 22364 89
imp 22365 89
imp 318 22366
imp 22367 89
imp 22368 89
imp 303 22369
imp 22370 89
imp 22371 89
all 22372
imp 22373 89
imp 22374 89
all 22375
imp 22376 89
imp 22377 89
all 22378
imp 22379 89
imp 22380 89
all 22381
imp 22382 89
= 21521 529
imp 22384 89
all 22385
imp 22386 89
imp 22387 89
all 22388
imp 22389 89
= 21532 538
imp 22391 89
all 22392
imp 22393 89
imp 22394 89
all 22395
imp 22396 89
imp 22397 89
imp 22390 22398
imp 22399 89
imp 21046 22400
imp 22383 22401
all 22402
imp 6450 21149
all 22404
all 22405
all 22406
all 22407
all 22408
imp 22409 6548
imp 22410 89
imp 22411 89
imp 318 22412
imp 22413 89
imp 22414 89
imp 303 22415
imp 22416 89
imp 22417 89
all 22418
imp 22419 89
imp 22420 89
all 22421
imp 22422 89
imp 22423 89
all 22424
imp 22425 89
imp 22426 89
all 22427
imp 22428 89
+ 3569 2943
= 321 22430
imp 22431 89
all 22432
imp 22433 89
imp 22434 21149
all 22435
all 22436
all 22437
all 22438
all 22439
* 20686 117
s 22441
= 452 22442
imp 22443 89
all 22444
imp 22445 89
* 1 22442
+ 22447 348
= 132 22448
imp 22449 89
all 22450
imp 22451 89
imp 22452 89
imp 22446 22453
imp 22454 89
* 20686 5
s 22456
= 321 22457
imp 22458 89
all 22459
imp 22460 89
* 1 22457
+ 22462 319
= 17 22463
imp 22464 89
all 22465
imp 22466 89
imp 22467 89
imp 22461 22468
imp 22469 89
imp 22470 89
imp 22455 22471
imp 22472 89
imp 22473 89
imp 22440 22474
imp 22475 89
imp 22476 89
imp 318 22477
imp 22478 89
imp 22479 89
imp 303 22480
imp 22481 89
imp 22482 89
all 22483
imp 22484 89
imp 22485 89
all 22486
imp 22487 89
imp 22488 89
all 22489
imp 22490 89
imp 22491 89
all 22492
imp 22493 89
* 412 132
* 409 22495
+ 21593 22496
+ 22497 1850
= 22498 1853
imp 22499 89
all 22500
imp 22501 89
imp 22502 89
all 22503
imp 22504 89
* 513 132
+ 22506 21606
+ 22507 1850
= 22508 1862
imp 22509 89
all 22510
imp 22511 89
imp 22512 89
all 22513
imp 22514 89
imp 22515 89
imp 22505 22516
imp 22517 89
imp 22494 22518
imp 22429 22519
all 22520
all 22521
= 174 21119
imp 22523 89
all 22524
imp 22525 89
= 7 21119
imp 22527 89
all 22528
imp 22529 89
imp 22530 89
imp 22526 22531
imp 22532 89
v n27
* 22534 5
+ 411 22535
* 22534 1
+ 117 22537
= 22536 22538
imp 22539 89
all 22540
imp 22541 89
imp 22542 89
all 22543
imp 22544 89
+ 425 22535
+ 17 22537
= 22546 22547
imp 22548 89
all 22549
imp 22550 89
imp 22551 89
all 22552
imp 22553 89
imp 22554 89
imp 22545 22555
imp 22556 89
imp 22557 89
imp 22533 22558
imp 22559 89
imp 395 22560
imp 380 22561
imp 364 22562
imp 346 22563
imp 6637 22564
all 22565
all 22566
all 22567
all 22568
all 22569
imp 22570 6737
imp 22571 89
imp 22572 89
imp 318 22573
imp 22574 89
imp 22575 89
imp 303 22576
imp 22577 89
imp 22578 89
all 22579
imp 22580 89
imp 22581 89
all 22582
imp 22583 89
imp 22584 89
all 22585
imp 22586 89
imp 22587 89
all 22588
imp 22589 89
+ 3762 3142
= 321 22591
imp 22592 89
all 22593
imp 22594 89
imp 22595 22564
all 22596
all 22597
all 22598
all 22599
all 22600
* 20755 117
s 22602
= 452 22603
imp 22604 89
all 22605
imp 22606 89
* 1 22603
+ 22608 348
= 132 22609
imp 22610 89
all 22611
imp 22612 89
imp 22613 89
imp 22607 22614
imp 22615 89
* 20755 5
s 22617
= 321 22618
imp 22619 89
all 22620
imp 22621 89
* 1 22618
+ 22623 319
= 17 22624
imp 22625 89
all 22626
imp 22627 89
imp 22628 89
imp 22622 22629
imp 22630 89
imp 22631 89
imp 22616 22632
imp 22633 89
imp 22634 89
imp 22601 22635
imp 22636 89
imp 22637 89
imp 318 22638
imp 22639 89
imp 22640 89
imp 303 22641
imp 22642 89
imp 22643 89
all 22644
imp 22645 89
imp 22646 89
all 22647
imp 22648 89
imp 22649 89
all 22650
imp 22651 89
imp 22652 89
all 22653
imp 22654 89
* 525 319
* 409 22506
+ 22656 22657
+ 22658 2382
= 22659 2385
imp 22660 89
all 22661
imp 22662 89
imp 22663 89
all 22664
imp 22665 89
* 525 132
* 513 319
+ 22667 22668
+ 22669 2382
= 22670 2394
imp 22671 89
all 22672
imp 22673 89
imp 22674 89
all 22675
imp 22676 89
imp 22677 89
imp 22666 22678
imp 22679 89
imp 22655 22680
imp 22590 22681
all 22682
all 22683
all 22684
spec 22685 117 2169
spec 22522 17 22686
spec 22403 5 22687
spec 22357 1 22688
mp 22284 22689 2169
mp 20654 22690 2169
mp 21424 22264 22691
mp 21400 22692 2169
mp 20673 22693 2169
intro 22694
mp 20673 2169 2169
intro 22696
intro 22697
mp 20675 2169 22698
intro 22699
dne 22700
mp 20673 22695 22701
intro 22702
mp 7018 2169 2169
intro 22704
intro 22705
mp 20675 2169 22706
intro 22707
dne 22708
mp 7018 22703 22709
intro 22710
mp 20676 2169 2169
intro 22712
intro 22713
mp 20678 2169 22714
intro 22715
dne 22716
mp 20676 22711 22717
intro 22718
mp 20654 2169 2169
intro 22720
intro 22721
mp 20678 2169 22722
intro 22723
dne 22724
mp 20654 22719 22725
intro 22726
mp 20679 22727 2169
mp 21381 2169 22728
intro 22729
gen 22730
mp 20681 2169 22731
intro 22732
dne 22733
mp 21357 2169 22734
intro 22735
gen 22736
mp 20684 21334 22737
intro 22738
dne 22739
intro 22740
mp 20383 2169 2169
intro 22742
intro 22743
mp 20385 2169 22744
intro 22745
dne 22746
mp 20383 22741 22747
intro 22748
mp 20366 2169 2169
intro 22750
intro 22751
mp 20385 2169 22752
intro 22753
dne 22754
mp 20366 22749 22755
intro 22756
mp 20386 2169 2169
intro 22758
intro 22759
mp 20388 2169 22760
intro 22761
dne 22762
mp 20386 22757 22763
intro 22764
mp 20355 2169 2169
intro 22766
intro 22767
mp 20388 2169 22768
intro 22769
dne 22770
mp 20355 22765 22771
intro 22772
mp 20389 22773 2169
mp 20587 2169 22774
intro 22775
gen 22776
mp 20391 2169 22777
intro 22778
dne 22779
mp 20564 2169 22780
intro 22781
gen 22782
mp 20394 20541 22783
intro 22784
dne 22785
intro 22786
intro 22787
gen 22788
gen 22789
gen 22790
gen 22791
intro 22792
gen 22793
mp 19554 20329 22794
intro 22795
gen 22796
gen 22797
gen 22798
gen 22799
mp 1721 19453 22800
intro 22801
+ 411 1432
= 1507 22803
imp 22804 89
all 22805
imp 22806 89
imp 22807 89
all 22808
imp 22809 89
* 409 1503
+ 21369 22811
+ 22812 778
+ 6958 780
= 22813 22814
imp 22815 89
all 22816
imp 22817 89
imp 22818 89
all 22819
imp 22820 89
= 6959 790
imp 22822 89
all 22823
imp 22824 89
imp 22825 89
all 22826
imp 22827 89
= 22813 790
imp 22829 89
all 22830
imp 22831 89
imp 22832 89
all 22833
imp 22834 89
imp 22828 22835
imp 22821 22836
* 409 21369
+ 21501 22838
+ 22839 413
= 22840 416
imp 22841 89
all 22842
imp 22843 89
imp 22844 89
all 22845
imp 22846 89
+ 117 413
= 22848 427
imp 22849 89
all 22850
imp 22851 89
imp 22852 89
all 22853
imp 22854 89
= 22840 427
imp 22856 89
all 22857
imp 22858 89
imp 22859 89
all 22860
imp 22861 89
imp 22855 22862
imp 22847 22863
all 22864
+ 132 3693
= 22866 3696
imp 22867 89
all 22868
imp 22869 89
imp 22870 89
all 22871
imp 22872 89
+ 117 3693
= 22874 3705
imp 22875 89
all 22876
imp 22877 89
imp 22878 89
all 22879
imp 22880 89
= 22866 3705
imp 22882 89
all 22883
imp 22884 89
imp 22885 89
all 22886
imp 22887 89
imp 22881 22888
imp 22873 22889
all 22890
all 22891
spec 1140 1426 2169
spec 22892 3104 22893
spec 22865 630 22894
spec 22837 5 22895
* 287 1429
* 409 1443
+ 22897 22898
+ 22899 1430
= 22900 22803
imp 22901 89
all 22902
imp 22903 89
imp 22904 89
all 22905
imp 22906 89
+ 22899 1432
= 1507 22908
imp 22909 89
all 22910
imp 22911 89
imp 22912 89
all 22913
imp 22914 89
* 409 1425
+ 21502 22916
* 287 22917
* 1424 1426
+ 21358 22919
* 409 22920
+ 22918 22921
+ 22922 780
= 22813 22923
imp 22924 89
all 22925
imp 22926 89
imp 22927 89
all 22928
imp 22929 89
+ 22922 778
= 22931 790
imp 22932 89
all 22933
imp 22934 89
imp 22935 89
all 22936
imp 22937 89
imp 22938 22835
imp 22930 22939
* 409 19673
+ 20575 22941
* 287 22942
* 330 355
+ 20542 22944
* 409 22945
+ 22943 22946
spec 22865 22947 22894
spec 22940 630 22948
* 337 1166
* 1457 1179
+ 22950 22951
* 1426 7057
* 12408 7066
+ 22953 22954
= 22955 1
* 348 330
* 348 337
* 355 330
* 355 337
+ 22960 22960
+ 22959 22961
+ 22959 22962
+ 22959 22963
+ 22958 22964
+ 22958 22965
+ 22958 22966
+ 22957 22967
+ 22957 22968
+ 22957 22969
+ 22957 22970
+ 22957 22971
+ 22957 22972
* 409 20575
+ 1427 22974
* 287 22975
* 337 330
+ 1516 22977
* 409 22978
+ 22976 22979
= 1 22980
= 22980 1
+ 22957 22961
+ 22957 22983
+ 22957 22984
+ 22957 22985
+ 22957 22986
+ 22957 22987
+ 22959 22959
+ 22959 22989
+ 22958 22990
+ 22958 22991
+ 22958 22992
+ 22988 22993
* 330 1426
+ 22995 22995
+ 22960 22996
+ 22960 22997
+ 22960 22998
+ 22960 22999
+ 22960 23000
+ 22960 23001
* 355 1426
* 330 337
+ 23004 23004
+ 23004 23005
+ 23003 23006
+ 23003 23007
+ 23003 23008
+ 23002 23009
= 23010 1
+ 22987 22993
+ 22957 23012
+ 23001 23009
+ 22960 23014
+ 22960 1
= 23015 23016
= 23014 1
+ 22986 22993
+ 22957 23019
+ 23000 23009
+ 22960 23021
= 23022 23016
= 23021 1
+ 22985 22993
+ 22957 23025
+ 22999 23009
+ 22960 23027
= 23028 23016
= 23027 1
+ 22984 22993
+ 22957 23031
+ 22998 23009
+ 22960 23033
= 23034 23016
= 23033 1
+ 22983 22993
+ 22957 23037
+ 22997 23009
+ 22960 23039
= 23040 23016
= 23039 1
+ 22961 22993
+ 22957 23043
+ 22996 23009
+ 22960 23045
= 23046 23016
= 23045 1
+ 22959 22960
+ 22959 23049
+ 22959 23050
+ 22958 23051
+ 22958 23052
+ 22958 23053
+ 22960 23054
+ 23004 22995
+ 23004 23056
+ 23004 23057
+ 23003 23058
+ 23003 23059
+ 23003 23060
+ 22995 23061
= 23062 1
+ 22960 23053
+ 22958 23064
+ 22995 23060
+ 23003 23066
+ 23003 1
= 23067 23068
= 23066 1
+ 22960 23052
+ 22958 23071
+ 22995 23059
+ 23003 23073
= 23074 23068
= 23073 1
+ 22960 23051
+ 22958 23077
+ 22995 23058
+ 23003 23079
= 23080 23068
= 23079 1
+ 22960 23050
+ 22959 23083
+ 22995 23057
+ 23004 23085
+ 23004 1
= 23086 23087
= 23085 1
+ 22960 23049
+ 22959 23090
+ 22995 23056
+ 23004 23092
= 23093 23087
+ 22995 23087
+ 22995 1
+ 23004 23096
= 23095 23097
* 337 1424
+ 23099 8
+ 23099 1
+ 5 23101
= 23100 23102
all 23103
spec 34 22960 2169
spec 23104 22959 23105
spec 23098 22960 23106
refl 23091
law 23108
subst 23094 23090 22962 23107 23109
spec 23098 23049 23106
subst 23089 23091 22963 23110 23111
refl 23084
law 23113
subst 23088 23083 22963 23112 23114
spec 23098 23050 23106
subst 23082 23084 22964 23115 23116
refl 23078
law 23118
subst 23081 23077 22964 23117 23119
+ 22995 23068
+ 23003 23096
= 23121 23122
spec 23104 22958 23105
spec 23123 23051 23124
subst 23076 23078 22965 23120 23125
refl 23072
law 23127
subst 23075 23071 22965 23126 23128
spec 23123 23052 23124
subst 23070 23072 22966 23129 23130
refl 23065
law 23132
subst 23069 23064 22966 23131 23133
spec 23123 23053 23124
subst 23063 23065 22967 23134 23135
+ 22960 22993
+ 22960 23137
+ 22995 23009
+ 22995 23139
= 23140 23096
= 23139 1
+ 22960 22992
+ 22958 23143
+ 22995 23008
+ 23003 23145
= 23146 23068
= 23145 1
+ 22960 22991
+ 22958 23149
+ 22995 23007
+ 23003 23151
= 23152 23068
= 23151 1
+ 22960 22990
+ 22958 23155
+ 22995 23006
+ 23003 23157
= 23158 23068
= 23157 1
+ 22960 22989
+ 22959 23161
+ 22995 23005
+ 23004 23163
= 23164 23087
= 23163 1
+ 22960 22959
+ 22959 23167
+ 22995 23004
+ 23004 23169
= 23170 23087
+ 1 22995
= 23096 23172
spec 15 22960 2169
spec 23173 22959 23174
refl 23168
law 23176
subst 23171 23167 23049 23175 23177
spec 23098 22959 23106
subst 23166 23168 23050 23178 23179
refl 23162
law 23181
subst 23165 23161 23050 23180 23182
spec 23098 22989 23106
subst 23160 23162 23051 23183 23184
refl 23156
law 23186
subst 23159 23155 23051 23185 23187
spec 23123 22990 23124
subst 23154 23156 23052 23188 23189
refl 23150
law 23191
subst 23153 23149 23052 23190 23192
spec 23123 22991 23124
subst 23148 23150 23053 23193 23194
refl 23144
law 23196
subst 23147 23143 23053 23195 23197
spec 23123 22992 23124
subst 23142 23144 23054 23198 23199
refl 23138
law 23201
subst 23141 23137 23054 23200 23202
+ 22996 1
+ 22995 23096
= 23204 23205
+ 23099 5
+ 23207 1
= 23208 23100
all 23209
spec 23 22960 2169
spec 23210 22960 23211
spec 23206 22993 23212
subst 23048 23138 23055 23203 23213
subst 23048 23055 22967 23136 23214
refl 23044
law 23216
subst 23047 23043 22967 23215 23217
+ 22997 1
+ 22960 23204
= 23219 23220
+ 22995 5
+ 23222 1
+ 22995 8
= 23223 23224
all 23225
spec 23 22957 2169
spec 23226 22961 23227
spec 23221 22993 23228
subst 23042 23044 22968 23218 23229
refl 23038
law 23231
subst 23041 23037 22968 23230 23232
+ 22998 1
+ 22960 23219
= 23234 23235
spec 23226 22983 23227
spec 23236 22993 23237
subst 23036 23038 22969 23233 23238
refl 23032
law 23240
subst 23035 23031 22969 23239 23241
+ 22999 1
+ 22960 23234
= 23243 23244
spec 23226 22984 23227
spec 23245 22993 23246
subst 23030 23032 22970 23242 23247
refl 23026
law 23249
subst 23029 23025 22970 23248 23250
+ 23000 1
+ 22960 23243
= 23252 23253
spec 23226 22985 23227
spec 23254 22993 23255
subst 23024 23026 22971 23251 23256
refl 23020
law 23258
subst 23023 23019 22971 23257 23259
+ 23001 1
+ 22960 23252
= 23261 23262
spec 23226 22986 23227
spec 23263 22993 23264
subst 23018 23020 22972 23260 23265
refl 23013
law 23267
subst 23017 23012 22972 23266 23268
+ 23002 1
+ 22960 23261
= 23270 23271
spec 23226 22987 23227
spec 23272 22993 23273
subst 23011 23013 22973 23269 23274
+ 22988 22946
+ 23002 22979
= 23277 23270
= 22979 1
+ 22958 22959
* 2260 23280
+ 23003 23004
* 2260 23282
= 23283 1
+ 22958 22989
+ 22958 23285
+ 23280 23286
+ 23003 23005
+ 23003 23288
+ 23282 23289
= 23290 1
+ 22959 23286
+ 22958 23292
+ 23004 23289
+ 23003 23294
= 23295 23068
= 23294 1
+ 22959 23285
+ 22958 23298
+ 23004 23288
+ 23003 23300
= 23301 23068
+ 23004 23068
+ 23003 23087
= 23303 23304
* 337 1426
+ 23306 8
+ 23306 1
+ 5 23308
= 23307 23309
all 23310
spec 34 22959 2169
spec 23311 22958 23312
spec 23305 22989 23313
refl 23299
law 23315
subst 23302 23298 22991 23314 23316
spec 23305 23285 23313
subst 23297 23299 22992 23317 23318
refl 23293
law 23320
subst 23296 23292 22992 23319 23321
+ 23282 1
= 23323 23304
* 330 1424
+ 23325 5
+ 23326 1
+ 23325 8
= 23327 23328
all 23329
spec 23 22958 2169
spec 23330 22959 23331
spec 23324 23286 23332
subst 23291 23293 22993 23322 23333
* 51 23280
* 2259 23280
+ 23335 23336
* 51 23282
* 2259 23282
+ 23338 23339
= 23340 1
+ 23280 23336
+ 23282 23339
= 23343 23323
= 23339 1
+ 23280 23280
+ 23282 23282
= 23347 1
+ 22959 23280
+ 22958 23349
+ 23004 23282
+ 23003 23351
= 23352 23068
spec 23305 22959 23313
refl 23350
law 23355
subst 23353 23349 23285 23354 23356
spec 23324 23280 23332
subst 23348 23350 23286 23357 23358
+ 23335 23335
+ 23338 23338
= 23361 1
+ 23280 23335
+ 23282 23338
= 23364 23323
= 23338 1
* 51 22958
* 51 22959
+ 23367 23368
* 51 23003
* 51 23004
+ 23370 23371
= 23372 1
+ 22958 23368
+ 23003 23371
= 23375 23068
spec 56 22959 2169
refl 23374
law 23378
subst 23376 23368 22959 23377 23379
+ 1 23371
= 23372 23381
spec 56 22958 2169
refl 23369
law 23384
subst 23382 23367 22958 23383 23385
subst 23373 23374 23280 23380 23386
* 51 23068
+ 23370 55
= 23388 23389
spec 10192 22958 10193
spec 23390 22959 23391
subst 23366 23369 23280 23387 23392
refl 23363
law 23394
subst 23365 23335 23280 23393 23395
+ 1 23338
= 23361 23397
refl 23360
law 23399
subst 23398 23335 23280 23393 23400
subst 23362 23363 23346 23396 23401
spec 9464 23280 9470
subst 23345 23360 23346 23402 23403
subst 23345 23346 23286 23359 23404
refl 23342
law 23406
subst 23344 23336 23286 23405 23407
+ 1 23339
= 23340 23409
refl 23337
law 23411
subst 23410 23335 23280 23393 23412
subst 23341 23342 23287 23408 23413
spec 9483 23280 9484
subst 23284 23337 23287 23414 23415
subst 23284 23287 22993 23334 23416
* 2260 22945
* 2260 22978
= 23419 2266
= 22978 1
+ 22958 22944
+ 23003 22977
= 23423 23068
* 1 337
= 2193 23425
spec 66 330 2169
spec 23426 355 23427
refl 23422
law 23429
subst 23424 22944 22959 23428 23430
+ 1 22977
= 22978 23432
* 1 1426
= 1686 23434
spec 66 337 2169
spec 23435 348 23436
refl 22945
law 23438
subst 23433 20542 22958 23437 23439
subst 23421 23422 23280 23431 23440
refl 23418
law 23442
subst 23420 22945 23280 23441 23443
* 1 22978
= 22979 23445
refl 22946
law 23447
subst 23446 409 2260 2326 23448
subst 23279 23418 23281 23444 23449
subst 23279 23281 22993 23417 23450
refl 23276
law 23452
subst 23278 22946 22993 23451 23453
+ 1 22979
= 22980 23455
= 22976 1
+ 22957 22960
+ 22957 23458
+ 22957 23459
* 2259 23460
+ 22960 22995
+ 22960 23462
+ 22960 23463
* 2259 23464
= 23465 1
+ 23460 23460
+ 23464 23464
= 23468 1
+ 23459 23460
+ 22957 23470
+ 23463 23464
+ 22960 23472
= 23473 23016
= 23472 1
+ 23458 23460
+ 22957 23476
+ 23462 23464
+ 22960 23478
= 23479 23016
= 23478 1
+ 22960 23460
+ 22957 23482
+ 22995 23464
+ 22960 23484
= 23485 23016
= 23484 1
+ 22960 23459
+ 22957 23488
+ 22995 23463
+ 22960 23490
= 23491 23016
= 23490 1
+ 22960 23458
+ 22957 23494
+ 22995 23462
+ 22960 23496
= 23497 23016
+ 22995 23016
+ 22960 23096
= 23499 23500
spec 23104 22957 23105
spec 23501 22960 23502
refl 23495
law 23504
subst 23498 23494 22983 23503 23505
spec 23501 23458 23502
subst 23493 23495 22984 23506 23507
refl 23489
law 23509
subst 23492 23488 22984 23508 23510
spec 23501 23459 23502
subst 23487 23489 22985 23511 23512
refl 23483
law 23514
subst 23486 23482 22985 23513 23515
+ 23462 1
= 23517 23500
spec 23226 22960 23227
spec 23518 23460 23519
subst 23481 23483 22986 23516 23520
refl 23477
law 23522
subst 23480 23476 22986 23521 23523
+ 23463 1
+ 22960 23517
= 23525 23526
spec 23226 23458 23227
spec 23527 23460 23528
subst 23475 23477 22987 23524 23529
refl 23471
law 23531
subst 23474 23470 22987 23530 23532
+ 23464 1
+ 22960 23525
= 23534 23535
spec 23226 23459 23227
spec 23536 23460 23537
subst 23469 23471 22988 23533 23538
* 51 23460
+ 23540 23540
* 51 23464
+ 23542 23542
= 23543 1
+ 23460 23540
+ 23464 23542
= 23546 23534
= 23542 1
* 51 22957
* 51 23459
+ 23549 23550
* 51 22960
* 51 23463
+ 23552 23553
= 23554 1
+ 22957 23550
+ 22960 23553
= 23557 23016
= 23553 1
* 51 23458
+ 23549 23560
* 51 23462
+ 23552 23562
= 23563 1
+ 22957 23560
+ 22960 23562
= 23566 23016
= 23562 1
+ 23549 23552
* 51 22995
+ 23552 23570
= 23571 1
+ 22957 23552
+ 22960 23570
= 23574 23016
spec 56 22960 2169
refl 23573
law 23577
subst 23575 23552 22960 23576 23578
+ 1 23570
= 23571 23580
spec 56 22957 2169
refl 23569
law 23583
subst 23581 23549 22957 23582 23584
subst 23572 23573 23458 23579 23585
* 51 23016
+ 23552 55
= 23587 23588
spec 10192 22957 10193
spec 23589 22960 23590
subst 23568 23569 23458 23586 23591
refl 23565
law 23593
subst 23567 23560 23458 23592 23594
+ 1 23562
= 23563 23596
refl 23561
law 23598
subst 23597 23549 22957 23582 23599
subst 23564 23565 23459 23595 23600
spec 23589 23458 23590
subst 23559 23561 23459 23601 23602
refl 23556
law 23604
subst 23558 23550 23459 23603 23605
+ 1 23553
= 23554 23607
refl 23551
law 23609
subst 23608 23549 22957 23582 23610
subst 23555 23556 23460 23606 23611
spec 23589 23459 23590
subst 23548 23551 23460 23612 23613
refl 23545
law 23615
subst 23547 23540 23460 23614 23616
+ 1 23542
= 23543 23618
refl 23541
law 23620
subst 23619 23540 23460 23614 23621
subst 23544 23545 23467 23617 23622
spec 9464 23460 9470
subst 23466 23541 23467 23623 23624
subst 23466 23467 22988 23539 23625
* 2259 22942
* 2259 22975
= 23628 9462
= 22975 1
+ 22957 22957
+ 22957 23631
+ 22960 23632
+ 22960 22961
+ 22995 23634
= 23635 1
+ 22960 23631
+ 22957 23637
+ 22995 22961
+ 22960 23639
= 23640 23016
= 23639 1
+ 22960 22957
+ 22957 23643
+ 22995 22960
+ 22960 23645
= 23646 23016
spec 23173 22957 23174
refl 23644
law 23649
subst 23647 23643 23458 23648 23650
spec 23501 22957 23502
subst 23642 23644 23459 23651 23652
refl 23638
law 23654
subst 23641 23637 23459 23653 23655
spec 23501 23631 23502
subst 23636 23638 23460 23656 23657
+ 22960 22941
+ 22995 22974
= 23660 23096
= 22974 1
* 2260 22957
* 2260 22960
= 23664 1
* 2259 22957
+ 23549 23666
* 2259 22960
+ 23552 23668
= 23669 1
+ 22957 23666
+ 22960 23668
= 23672 23016
= 23668 1
+ 23549 23549
+ 23552 23552
= 23676 1
+ 22957 23549
+ 22960 23552
= 23679 23016
refl 23678
law 23681
subst 23680 23549 22957 23582 23682
+ 1 23552
= 23676 23684
refl 23675
law 23686
subst 23685 23549 22957 23582 23687
subst 23677 23678 23631 23683 23688
spec 9464 22957 9470
subst 23674 23675 23631 23689 23690
refl 23671
law 23692
subst 23673 23666 23631 23691 23693
+ 1 23668
= 23669 23695
refl 23667
law 23697
subst 23696 23549 22957 23582 23698
subst 23670 23671 23632 23694 23699
spec 9483 22957 9484
subst 23665 23667 23632 23700 23701
* 2260 19673
* 2260 20575
= 23704 2266
spec 23426 348 23427
refl 23703
law 23707
subst 23705 19673 22957 23706 23708
* 1 20575
= 22974 23710
refl 22941
law 23712
subst 23711 409 2260 2326 23713
subst 23662 23703 23663 23709 23714
subst 23662 23663 23632 23702 23715
refl 23659
law 23717
subst 23661 22941 23632 23716 23718
+ 1 22974
= 22975 23720
spec 23435 355 23436
refl 22942
law 23723
subst 23721 20575 22960 23722 23724
subst 23630 23659 23633 23719 23725
subst 23630 23633 23460 23658 23726
refl 23627
law 23728
subst 23629 22942 23460 23727 23729
* 1 22975
= 22976 23731
refl 22943
law 23733
subst 23732 287 2259 2321 23734
subst 23457 23627 23461 23730 23735
subst 23457 23461 22988 23626 23736
refl 22947
law 23738
subst 23456 22943 22988 23737 23739
subst 22982 23276 22994 23454 23740
subst 22982 22994 22973 23275 23741
subst 22981 22947 22973 23742 23739
+ 22958 22961
+ 22958 23744
+ 22958 23745
+ 22957 22990
+ 22957 23747
+ 22957 23748
+ 22957 23749
+ 22957 23750
+ 22957 23751
+ 23746 23752
+ 23003 22996
+ 23003 23754
+ 23003 23755
+ 22960 23006
+ 22960 23757
+ 22960 23758
+ 22960 23759
+ 22960 23760
+ 22960 23761
+ 23756 23762
= 23763 1
+ 22957 22966
+ 22957 23765
+ 22957 23766
+ 22957 23767
+ 22957 23768
+ 22957 23769
+ 22958 23770
+ 23004 22996
+ 23004 23772
+ 23004 23773
+ 23003 23774
+ 23003 23775
+ 22960 23776
+ 22960 23777
+ 22960 23778
+ 22960 23779
+ 22960 23780
+ 22960 23781
+ 23003 23782
= 23783 1
+ 22958 23769
+ 22957 23785
+ 23003 23781
+ 22960 23787
= 23788 23016
= 23787 1
+ 22958 23768
+ 22957 23791
+ 23003 23780
+ 22960 23793
= 23794 23016
= 23793 1
+ 22958 23767
+ 22957 23797
+ 23003 23779
+ 22960 23799
= 23800 23016
= 23799 1
+ 22958 23766
+ 22957 23803
+ 23003 23778
+ 22960 23805
= 23806 23016
= 23805 1
+ 22958 23765
+ 22957 23809
+ 23003 23777
+ 22960 23811
= 23812 23016
+ 23003 23016
+ 22960 23068
= 23814 23815
+ 23325 1
+ 5 23817
= 23328 23818
all 23819
spec 34 22958 2169
spec 23820 22957 23821
spec 23816 22966 23822
refl 23810
law 23824
subst 23813 23809 22968 23823 23825
spec 23816 23765 23822
subst 23808 23810 22969 23826 23827
refl 23804
law 23829
subst 23807 23803 22969 23828 23830
spec 23816 23766 23822
subst 23802 23804 22970 23831 23832
refl 23798
law 23834
subst 23801 23797 22970 23833 23835
spec 23816 23767 23822
subst 23796 23798 22971 23836 23837
refl 23792
law 23839
subst 23795 23791 22971 23838 23840
spec 23816 23768 23822
subst 23790 23792 22972 23841 23842
refl 23786
law 23844
subst 23789 23785 22972 23843 23845
spec 23816 23769 23822
subst 23784 23786 22973 23846 23847
+ 23745 23752
+ 22958 23849
+ 23755 23762
+ 23003 23851
= 23852 23068
= 23851 1
+ 22957 22965
+ 22957 23855
+ 22957 23856
+ 22957 23857
+ 22957 23858
+ 22957 23859
+ 22958 23860
+ 22960 23775
+ 22960 23862
+ 22960 23863
+ 22960 23864
+ 22960 23865
+ 22960 23866
+ 23003 23867
= 23868 1
+ 22958 23859
+ 22957 23870
+ 23003 23866
+ 22960 23872
= 23873 23016
= 23872 1
+ 22958 23858
+ 22957 23876
+ 23003 23865
+ 22960 23878
= 23879 23016
= 23878 1
+ 22958 23857
+ 22957 23882
+ 23003 23864
+ 22960 23884
= 23885 23016
= 23884 1
+ 22958 23856
+ 22957 23888
+ 23003 23863
+ 22960 23890
= 23891 23016
= 23890 1
+ 22958 23855
+ 22957 23894
+ 23003 23862
+ 22960 23896
= 23897 23016
spec 23816 22965 23822
refl 23895
law 23900
subst 23898 23894 23765 23899 23901
spec 23816 23855 23822
subst 23893 23895 23766 23902 23903
refl 23889
law 23905
subst 23892 23888 23766 23904 23906
spec 23816 23856 23822
subst 23887 23889 23767 23907 23908
refl 23883
law 23910
subst 23886 23882 23767 23909 23911
spec 23816 23857 23822
subst 23881 23883 23768 23912 23913
refl 23877
law 23915
subst 23880 23876 23768 23914 23916
spec 23816 23858 23822
subst 23875 23877 23769 23917 23918
refl 23871
law 23920
subst 23874 23870 23769 23919 23921
spec 23816 23859 23822
subst 23869 23871 23770 23922 23923
+ 23744 23752
+ 22958 23925
+ 23754 23762
+ 23003 23927
= 23928 23068
= 23927 1
+ 22957 22964
+ 22957 23931
+ 22957 23932
+ 22957 23933
+ 22957 23934
+ 22957 23935
+ 22958 23936
+ 22960 23774
+ 22960 23938
+ 22960 23939
+ 22960 23940
+ 22960 23941
+ 22960 23942
+ 23003 23943
= 23944 1
+ 22958 23935
+ 22957 23946
+ 23003 23942
+ 22960 23948
= 23949 23016
= 23948 1
+ 22958 23934
+ 22957 23952
+ 23003 23941
+ 22960 23954
= 23955 23016
= 23954 1
+ 22958 23933
+ 22957 23958
+ 23003 23940
+ 22960 23960
= 23961 23016
= 23960 1
+ 22958 23932
+ 22957 23964
+ 23003 23939
+ 22960 23966
= 23967 23016
= 23966 1
+ 22958 23931
+ 22957 23970
+ 23003 23938
+ 22960 23972
= 23973 23016
spec 23816 22964 23822
refl 23971
law 23976
subst 23974 23970 23855 23975 23977
spec 23816 23931 23822
subst 23969 23971 23856 23978 23979
refl 23965
law 23981
subst 23968 23964 23856 23980 23982
spec 23816 23932 23822
subst 23963 23965 23857 23983 23984
refl 23959
law 23986
subst 23962 23958 23857 23985 23987
spec 23816 23933 23822
subst 23957 23959 23858 23988 23989
refl 23953
law 23991
subst 23956 23952 23858 23990 23992
spec 23816 23934 23822
subst 23951 23953 23859 23993 23994
refl 23947
law 23996
subst 23950 23946 23859 23995 23997
spec 23816 23935 23822
subst 23945 23947 23860 23998 23999
+ 22961 23752
+ 22958 24001
+ 22996 23762
+ 23003 24003
= 24004 23068
= 24003 1
+ 22957 23051
+ 22957 24007
+ 22957 24008
+ 22957 24009
+ 22957 24010
+ 22957 24011
+ 22960 24012
+ 22960 23058
+ 22960 24014
+ 22960 24015
+ 22960 24016
+ 22960 24017
+ 22960 24018
+ 22995 24019
= 24020 1
+ 22960 24011
+ 22957 24022
+ 22995 24018
+ 22960 24024
= 24025 23016
= 24024 1
+ 22960 24010
+ 22957 24028
+ 22995 24017
+ 22960 24030
= 24031 23016
= 24030 1
+ 22960 24009
+ 22957 24034
+ 22995 24016
+ 22960 24036
= 24037 23016
= 24036 1
+ 22960 24008
+ 22957 24040
+ 22995 24015
+ 22960 24042
= 24043 23016
= 24042 1
+ 22960 24007
+ 22957 24046
+ 22995 24014
+ 22960 24048
= 24049 23016
= 24048 1
+ 22957 23077
+ 22960 23079
= 24053 23016
refl 24052
law 24055
subst 24054 23077 22964 23117 24056
spec 23501 23051 23502
subst 24051 24052 23931 24057 24058
refl 24047
law 24060
subst 24050 24046 23931 24059 24061
spec 23501 24007 23502
subst 24045 24047 23932 24062 24063
refl 24041
law 24065
subst 24044 24040 23932 24064 24066
spec 23501 24008 23502
subst 24039 24041 23933 24067 24068
refl 24035
law 24070
subst 24038 24034 23933 24069 24071
spec 23501 24009 23502
subst 24033 24035 23934 24072 24073
refl 24029
law 24075
subst 24032 24028 23934 24074 24076
spec 23501 24010 23502
subst 24027 24029 23935 24077 24078
refl 24023
law 24080
subst 24026 24022 23935 24079 24081
spec 23501 24011 23502
subst 24021 24023 23936 24082 24083
+ 22960 23752
+ 22960 24085
+ 22995 23762
+ 22995 24087
= 24088 23096
= 24087 1
+ 22960 23751
+ 22957 24091
+ 22995 23761
+ 22960 24093
= 24094 23016
= 24093 1
+ 22960 23750
+ 22957 24097
+ 22995 23760
+ 22960 24099
= 24100 23016
= 24099 1
+ 22960 23749
+ 22957 24103
+ 22995 23759
+ 22960 24105
= 24106 23016
= 24105 1
+ 22960 23748
+ 22957 24109
+ 22995 23758
+ 22960 24111
= 24112 23016
= 24111 1
+ 22960 23747
+ 22957 24115
+ 22995 23757
+ 22960 24117
= 24118 23016
= 24117 1
+ 22957 23155
+ 22960 23157
= 24122 23016
refl 24121
law 24124
subst 24123 23155 23051 23185 24125
spec 23501 22990 23502
subst 24120 24121 24007 24126 24127
refl 24116
law 24129
subst 24119 24115 24007 24128 24130
spec 23501 23747 23502
subst 24114 24116 24008 24131 24132
refl 24110
law 24134
subst 24113 24109 24008 24133 24135
spec 23501 23748 23502
subst 24108 24110 24009 24136 24137
refl 24104
law 24139
subst 24107 24103 24009 24138 24140
spec 23501 23749 23502
subst 24102 24104 24010 24141 24142
refl 24098
law 24144
subst 24101 24097 24010 24143 24145
spec 23501 23750 23502
subst 24096 24098 24011 24146 24147
refl 24092
law 24149
subst 24095 24091 24011 24148 24150
spec 23501 23751 23502
subst 24090 24092 24012 24151 24152
refl 24086
law 24154
subst 24089 24085 24012 24153 24155
spec 23206 23752 23212
subst 24006 24086 24013 24156 24157
subst 24006 24013 23936 24084 24158
refl 24002
law 24160
subst 24005 24001 23936 24159 24161
+ 23754 1
+ 23003 23204
= 24163 24164
spec 23330 22961 23331
spec 24165 23752 24166
subst 23930 24002 23937 24162 24167
subst 23930 23937 23860 24000 24168
refl 23926
law 24170
subst 23929 23925 23860 24169 24171
+ 23755 1
+ 23003 24163
= 24173 24174
spec 23330 23744 23331
spec 24175 23752 24176
subst 23854 23926 23861 24172 24177
subst 23854 23861 23770 23924 24178
refl 23850
law 24180
subst 23853 23849 23770 24179 24181
+ 23756 1
+ 23003 24173
= 24183 24184
spec 23330 23745 23331
spec 24185 23752 24186
subst 23764 23850 23771 24182 24187
subst 23764 23771 22973 23848 24188
+ 23746 22951
+ 23756 22954
= 24191 24183
= 22954 1
+ 330 330
+ 330 24194
+ 348 5879
* 24195 24196
+ 337 337
+ 337 24198
+ 355 5943
* 24199 24200
= 24201 1
+ 22957 22959
+ 22957 24203
+ 22957 22989
+ 22957 24205
+ 22957 24206
+ 22957 24207
+ 24204 24208
+ 22960 23004
+ 22960 24210
+ 22960 23005
+ 22960 24212
+ 22960 24213
+ 22960 24214
+ 24211 24215
= 24216 1
+ 24203 24208
+ 22957 24218
+ 24210 24215
+ 22960 24220
= 24221 23016
= 24220 1
+ 22959 24208
+ 22957 24224
+ 23004 24215
+ 22960 24226
= 24227 23016
= 24226 1
+ 22959 24207
+ 22957 24230
+ 23004 24214
+ 22960 24232
= 24233 23016
= 24232 1
+ 22959 24206
+ 22957 24236
+ 23004 24213
+ 22960 24238
= 24239 23016
= 24238 1
+ 22959 24205
+ 22957 24242
+ 23004 24212
+ 22960 24244
= 24245 23016
+ 23004 23016
+ 22960 23087
= 24247 24248
spec 23311 22957 23312
spec 24249 22989 24250
refl 24243
law 24252
subst 24246 24242 23747 24251 24253
spec 24249 24205 24250
subst 24241 24243 23748 24254 24255
refl 24237
law 24257
subst 24240 24236 23748 24256 24258
spec 24249 24206 24250
subst 24235 24237 23749 24259 24260
refl 24231
law 24262
subst 24234 24230 23749 24261 24263
spec 24249 24207 24250
subst 24229 24231 23750 24264 24265
refl 24225
law 24267
subst 24228 24224 23750 24266 24268
+ 24210 1
= 24270 24248
spec 23226 22959 23227
spec 24271 24208 24272
subst 24223 24225 23751 24269 24273
refl 24219
law 24275
subst 24222 24218 23751 24274 24276
+ 24211 1
+ 22960 24270
= 24278 24279
spec 23226 24203 23227
spec 24280 24208 24281
subst 24217 24219 23752 24277 24282
* 330 24196
* 24194 24196
+ 24284 24285
* 337 24200
* 24198 24200
+ 24287 24288
= 24289 1
+ 24204 24285
+ 24211 24288
= 24292 24278
= 24288 1
+ 24204 24204
+ 24211 24211
= 24296 1
+ 24203 24204
+ 22957 24298
+ 24210 24211
+ 22960 24300
= 24301 23016
= 24300 1
+ 22959 24204
+ 22957 24304
+ 23004 24211
+ 22960 24306
= 24307 23016
= 24306 1
+ 22959 24203
+ 22957 24310
+ 23004 24210
+ 22960 24312
= 24313 23016
spec 24249 22959 24250
refl 24311
law 24316
subst 24314 24310 24205 24315 24317
spec 24249 24203 24250
subst 24309 24311 24206 24318 24319
refl 24305
law 24321
subst 24308 24304 24206 24320 24322
spec 24271 24204 24272
subst 24303 24305 24207 24323 24324
refl 24299
law 24326
subst 24302 24298 24207 24325 24327
spec 24280 24204 24281
subst 24297 24299 24208 24328 24329
+ 24284 24284
+ 24287 24287
= 24332 1
+ 24204 24284
+ 24211 24287
= 24335 24278
= 24287 1
* 330 5879
+ 19673 24338
* 337 5943
+ 20575 24340
= 24341 1
+ 22957 24338
+ 22960 24340
= 24344 23016
= 24340 1
+ 19673 22944
+ 20575 22977
= 24348 1
+ 22957 22944
+ 22960 22977
= 24351 23016
refl 24350
law 24353
subst 24352 22944 22959 23428 24354
= 24348 23432
refl 24347
law 24357
subst 24356 19673 22957 23706 24358
subst 24349 24350 24203 24355 24359
* 337 5953
+ 20575 2193
= 24361 24362
* 1426 8
+ 1684 1686
= 24364 24365
all 24366
spec 74 330 2169
spec 24367 348 24368
spec 24363 355 24369
subst 24346 24347 24203 24360 24370
refl 24343
law 24372
subst 24345 24338 24203 24371 24373
+ 1 24340
= 24341 24375
refl 24339
law 24377
subst 24376 19673 22957 23706 24378
subst 24342 24343 24204 24374 24379
spec 24363 5879 24369
subst 24337 24339 24204 24380 24381
refl 24334
law 24383
subst 24336 24284 24204 24382 24384
+ 1 24287
= 24332 24386
refl 24331
law 24388
subst 24387 24284 24204 24382 24389
subst 24333 24334 24295 24385 24390
* 24198 1
+ 2193 2193
= 24392 24393
+ 1426 5
* 24395 1
+ 1686 59
= 24396 24397
all 24398
spec 80 330 2169
spec 24399 330 24400
spec 24394 24196 24401
subst 24294 24331 24295 24391 24402
subst 24294 24295 24208 24330 24403
refl 24291
law 24405
subst 24293 24285 24208 24404 24406
+ 1 24288
= 24289 24408
refl 24286
law 24410
subst 24409 24284 24204 24382 24411
subst 24290 24291 24209 24407 24412
* 24199 1
+ 2193 24392
= 24414 24415
spec 24399 24194 24400
spec 24416 24196 24417
subst 24202 24286 24209 24413 24418
subst 24202 24209 23752 24283 24419
* 24195 1179
* 24199 7066
= 24422 24414
= 7066 1
+ 355 7805
+ 355 355
+ 330 24426
= 24427 1
+ 355 348
+ 348 24429
+ 330 355
+ 355 24431
= 24432 5953
spec 5970 348 5971
refl 24430
law 24435
subst 24433 24429 5879 24434 24436
+ 330 5953
= 24438 5977
+ 337 8
+ 337 1
+ 5 24441
= 24440 24442
all 24443
spec 34 355 2169
spec 24444 348 24445
spec 24439 348 24446
subst 24428 24430 24196 24437 24447
= 7066 5957
= 1164 1
* 2259 355
= 24451 1
* 51 355
+ 24453 24453
= 24454 1
+ 355 24453
= 24456 5953
spec 56 348 2169
refl 9914
law 24459
subst 24457 9905 348 24458 24460
+ 1 24453
= 24454 24462
refl 9912
law 24464
subst 24463 9905 348 24458 24465
subst 24455 9914 7805 24461 24466
spec 9464 348 9470
subst 24452 9912 7805 24467 24468
* 1 355
= 1164 24470
refl 1178
law 24472
subst 24471 287 2259 2321 24473
subst 24450 9906 7805 24469 24474
refl 1179
law 24476
subst 24449 1178 7805 24475 24477
subst 24424 24425 24196 24448 24478
refl 24421
law 24480
subst 24423 1179 24196 24479 24481
* 1 7066
= 22954 24483
= 12408 1
* 2260 330
* 2260 337
= 24487 1
* 51 330
* 2259 330
+ 24489 24490
* 51 337
* 2259 337
+ 24492 24493
= 24494 1
+ 330 24490
+ 337 24493
= 24497 24441
= 24493 1
+ 24489 24489
+ 24492 24492
= 24501 1
+ 330 24489
+ 337 24492
= 24504 24441
spec 56 330 2169
refl 24503
law 24507
subst 24505 24489 330 24506 24508
+ 1 24492
= 24501 24510
refl 24500
law 24512
subst 24511 24489 330 24506 24513
subst 24502 24503 24194 24509 24514
spec 9464 330 9470
subst 24499 24500 24194 24515 24516
refl 24496
law 24518
subst 24498 24490 24194 24517 24519
+ 1 24493
= 24494 24521
refl 24491
law 24523
subst 24522 24489 330 24506 24524
subst 24495 24496 24195 24520 24525
spec 9483 330 9484
subst 24488 24491 24195 24526 24527
= 12408 23425
refl 1457
law 24530
subst 24529 409 2260 2326 24531
subst 24485 24486 24195 24528 24532
refl 22951
law 24534
subst 24484 1457 24195 24533 24535
subst 24193 24421 24197 24482 24536
subst 24193 24197 23752 24420 24537
refl 24190
law 24539
subst 24192 22951 23752 24538 24540
+ 1 22954
= 22955 24542
= 22953 1
+ 348 24426
+ 348 24545
+ 348 24546
* 337 24547
+ 355 24194
+ 355 24549
+ 355 24550
* 1426 24551
= 24552 1
* 337 24546
+ 20542 24554
* 1426 24550
+ 1516 24556
= 24557 1
+ 22958 24554
+ 23003 24556
= 24560 23068
= 24556 1
* 337 24545
+ 20542 24563
* 1426 24549
+ 1516 24565
= 24566 1
+ 22958 24563
+ 23003 24565
= 24569 23068
= 24565 1
* 337 24426
+ 20542 24572
* 1426 24194
+ 1516 24574
= 24575 1
+ 22958 24572
+ 23003 24574
= 24578 23068
= 24574 1
+ 20575 20575
+ 1427 1427
= 24582 1
+ 22960 20575
+ 22995 1427
= 24585 23096
refl 24584
law 24587
subst 24586 20575 22960 23722 24588
+ 1 1427
= 24582 24590
refl 24581
law 24592
subst 24591 20575 22960 23722 24593
subst 24583 24584 22961 24589 24594
* 1426 5957
+ 1427 1686
= 24596 24597
* 1424 8
+ 2900 2902
= 24599 24600
all 24601
spec 74 337 2169
spec 24602 355 24603
spec 24598 355 24604
subst 24580 24581 22961 24595 24605
refl 24577
law 24607
subst 24579 24572 22961 24606 24608
+ 1 24574
= 24575 24610
refl 24573
law 24612
subst 24611 20542 22958 23437 24613
subst 24576 24577 23744 24609 24614
* 1426 5953
+ 1516 1686
= 24616 24617
spec 24602 348 24603
spec 24618 24426 24619
subst 24571 24573 23744 24615 24620
refl 24568
law 24622
subst 24570 24563 23744 24621 24623
+ 1 24565
= 24566 24625
refl 24564
law 24627
subst 24626 20542 22958 23437 24628
subst 24567 24568 23745 24624 24629
spec 24618 24545 24619
subst 24562 24564 23745 24630 24631
refl 24559
law 24633
subst 24561 24554 23745 24632 24634
+ 1 24556
= 24557 24636
refl 24555
law 24638
subst 24637 20542 22958 23437 24639
subst 24558 24559 23746 24635 24640
spec 24618 24546 24619
subst 24553 24555 23746 24641 24642
= 22953 1686
= 7057 1
+ 24426 7806
+ 355 24426
+ 24194 24647
= 24648 1
+ 348 24196
+ 355 24650
+ 355 24200
+ 330 24652
= 24653 1
+ 355 24196
+ 348 24655
+ 330 24200
+ 355 24657
= 24658 5953
= 24657 1
+ 355 5879
+ 348 24661
+ 330 5943
+ 355 24663
= 24664 5953
spec 24439 355 24446
refl 24662
law 24667
subst 24665 24661 24545 24666 24668
spec 24439 5879 24446
subst 24660 24662 24546 24669 24670
refl 24656
law 24672
subst 24659 24655 24546 24671 24673
spec 24439 24196 24446
subst 24654 24656 24547 24674 24675
+ 355 7806
+ 355 24677
+ 330 24647
+ 330 24679
= 24680 5957
= 24679 1
+ 348 24425
+ 355 24427
= 24684 5953
refl 24683
law 24686
subst 24685 24425 24196 24448 24687
spec 24439 7805 24446
subst 24682 24683 24650 24688 24689
refl 24678
law 24691
subst 24681 24677 24650 24690 24692
+ 24194 1
+ 330 5957
= 24694 24695
+ 337 5
+ 24697 1
= 24698 24440
all 24699
spec 23 355 2169
spec 24700 355 24701
spec 24696 7806 24702
subst 24649 24678 24651 24693 24703
subst 24649 24651 24547 24676 24704
+ 24426 1165
+ 24194 7056
= 24707 24694
= 7056 1
* 2260 355
= 24710 1
+ 24453 24451
= 24712 1
+ 355 24451
= 24714 5953
refl 9909
law 24716
subst 24715 9906 7805 24469 24717
+ 1 24451
= 24712 24719
refl 9907
law 24721
subst 24720 9905 348 24458 24722
subst 24713 9909 7806 24718 24723
spec 9483 348 9484
subst 24711 9907 7806 24724 24725
= 7056 24470
refl 1165
law 24728
subst 24727 409 2260 2326 24729
subst 24709 9903 7806 24726 24730
refl 24706
law 24732
subst 24708 1165 7806 24731 24733
+ 1 7056
= 7057 24735
= 1468 1
= 24490 1
= 24500 1
= 24503 5957
spec 56 355 2169
refl 24456
law 24742
subst 24740 24453 355 24741 24743
+ 1 24489
= 24500 24745
refl 24454
law 24747
subst 24746 24453 355 24741 24748
subst 24739 24456 24426 24744 24749
spec 9464 355 9470
subst 24738 24454 24426 24750 24751
* 1 330
= 1468 24753
refl 1164
law 24755
subst 24754 287 2259 2321 24756
subst 24737 24451 24426 24752 24757
refl 1166
law 24759
subst 24736 1164 24426 24758 24760
subst 24645 24706 24646 24734 24761
subst 24645 24646 24547 24705 24762
refl 22950
law 24764
subst 24644 1166 24547 24763 24765
subst 24544 24548 23746 24643 24766
refl 22952
law 24768
subst 24543 22950 23746 24767 24769
subst 22956 24190 23753 24541 24770
subst 22956 23753 22973 24189 24771
subst 22956 22973 22947 23743 24772
+ 17 778
* 322 12409
* 409 1424
* 24776 14066
+ 24775 24777
+ 24778 780
= 24774 24779
imp 24780 89
all 24781
imp 24782 89
imp 24783 89
all 24784
imp 24785 89
* 1457 132
+ 3102 24787
* 12408 319
+ 1504 24789
= 24790 1
* 132 330
* 319 337
+ 24792 24793
+ 24792 24794
+ 24792 24795
* 409 3102
+ 1504 24797
= 1 24798
= 24798 1
+ 24792 24792
+ 24792 24801
+ 24793 24802
* 348 1426
+ 24793 24793
+ 24793 24805
+ 24804 24806
= 24807 1
+ 24793 24801
+ 24792 24809
+ 24804 24805
+ 24793 24811
+ 24793 1
= 24812 24813
= 24811 1
+ 24793 24792
+ 24792 24816
+ 24804 24793
+ 24793 24818
= 24819 24813
+ 24804 1
+ 1 24804
= 24821 24822
spec 15 24793 2169
spec 24823 24792 24824
refl 24817
law 24826
subst 24820 24816 24794 24825 24827
+ 24804 24813
+ 24793 24821
= 24829 24830
* 355 1424
+ 24832 8
+ 24832 1
+ 5 24834
= 24833 24835
all 24836
spec 34 24793 2169
spec 24837 24792 24838
spec 24831 24792 24839
subst 24815 24817 24795 24828 24840
refl 24810
law 24842
subst 24814 24809 24795 24841 24843
spec 24831 24801 24839
subst 24808 24810 24796 24844 24845
+ 24793 3103
+ 24804 24797
= 24848 24821
= 24797 1
* 2260 24792
* 2260 24793
= 24852 1
* 51 24792
* 2259 24792
+ 24854 24855
* 51 24793
* 2259 24793
+ 24857 24858
= 24859 1
+ 24792 24855
+ 24793 24858
= 24862 24813
= 24858 1
+ 24854 24854
+ 24857 24857
= 24866 1
+ 24792 24854
+ 24793 24857
= 24869 24813
spec 56 24792 2169
refl 24868
law 24872
subst 24870 24854 24792 24871 24873
+ 1 24857
= 24866 24875
refl 24865
law 24877
subst 24876 24854 24792 24871 24878
subst 24867 24868 24801 24874 24879
spec 9464 24792 9470
subst 24864 24865 24801 24880 24881
refl 24861
law 24883
subst 24863 24855 24801 24882 24884
+ 1 24858
= 24859 24886
refl 24856
law 24888
subst 24887 24854 24792 24871 24889
subst 24860 24861 24802 24885 24890
spec 9483 24792 9484
subst 24853 24856 24802 24891 24892
* 2260 1695
* 2260 3102
= 24895 2266
spec 23426 132 23427
refl 24894
law 24898
subst 24896 1695 24792 24897 24899
* 1 3102
= 24797 24901
refl 3103
law 24903
subst 24902 409 2260 2326 24904
subst 24850 24894 24851 24900 24905
subst 24850 24851 24802 24893 24906
refl 24847
law 24908
subst 24849 3103 24802 24907 24909
+ 1 24797
= 24798 24911
spec 23435 319 23436
refl 3104
law 24914
subst 24912 3102 24793 24913 24915
subst 24800 24847 24803 24910 24916
subst 24800 24803 24796 24846 24917
subst 24799 3104 24796 24918 24915
+ 24793 24787
+ 24804 24789
= 24921 24821
= 24789 1
* 24195 132
* 24199 319
= 24925 1
* 24194 132
+ 1695 24927
* 24198 319
+ 3102 24929
= 24930 1
+ 24792 24927
+ 24793 24929
= 24933 24813
= 24929 1
+ 1695 1695
+ 3102 3102
= 24937 1
+ 24792 1695
+ 24793 3102
= 24940 24813
refl 24939
law 24942
subst 24941 1695 24792 24897 24943
+ 1 3102
= 24937 24945
refl 24936
law 24947
subst 24946 1695 24792 24897 24948
subst 24938 24939 24801 24944 24949
spec 24394 132 24401
subst 24935 24936 24801 24950 24951
refl 24932
law 24953
subst 24934 24927 24801 24952 24954
+ 1 24929
= 24930 24956
refl 24928
law 24958
subst 24957 1695 24792 24897 24959
subst 24931 24932 24802 24955 24960
spec 24416 132 24417
subst 24926 24928 24802 24961 24962
= 24789 9755
refl 24787
law 24965
subst 24964 1457 24195 24533 24966
subst 24923 24924 24802 24963 24967
refl 24920
law 24969
subst 24922 24787 24802 24968 24970
+ 1 24789
= 24790 24972
refl 24788
law 24974
subst 24973 3102 24793 24913 24975
subst 24791 24920 24803 24971 24976
subst 24791 24803 24796 24846 24977
subst 24791 24796 3104 24919 24978
* 21877 348
+ 24980 1430
* 21877 1469
+ 24982 1432
= 24981 24983
imp 24984 89
all 24985
imp 24986 89
imp 24987 89
all 24988
imp 24989 89
+ 1503 1430
* 1424 1458
+ 24992 1432
= 24991 24993
imp 24994 89
all 24995
imp 24996 89
imp 24997 89
all 24998
imp 24999 89
+ 21369 778
+ 24775 780
= 25001 25002
imp 25003 89
all 25004
imp 25005 89
imp 25006 89
all 25007
imp 25008 89
* 24776 355
+ 25010 778
= 25011 790
imp 25012 89
all 25013
imp 25014 89
imp 25015 89
all 25016
imp 25017 89
+ 21369 25010
+ 25019 778
+ 24775 17
+ 25021 780
= 25020 25022
imp 25023 89
all 25024
imp 25025 89
imp 25026 89
all 25027
imp 25028 89
imp 25018 25029
imp 25009 25030
+ 21501 413
* 396 21878
+ 25033 415
= 25032 25034
imp 25035 89
all 25036
imp 25037 89
imp 25038 89
all 25039
imp 25040 89
+ 21501 117
+ 25042 413
+ 25033 17
+ 25044 415
= 25043 25045
imp 25046 89
all 25047
imp 25048 89
imp 25049 89
all 25050
imp 25051 89
imp 22855 25052
imp 25041 25053
all 25054
+ 21575 3693
= 25056 5853
imp 25057 89
all 25058
imp 25059 89
imp 25060 89
all 25061
imp 25062 89
+ 21575 117
+ 25064 3693
+ 138 3695
= 25065 25066
imp 25067 89
all 25068
imp 25069 89
imp 25070 89
all 25071
imp 25072 89
imp 22881 25073
imp 25063 25074
all 25075
all 25076
+ 319 526
= 25078 21057
imp 25079 89
all 25080
imp 25081 89
imp 25082 89
all 25083
imp 25084 89
+ 117 526
= 25086 538
imp 25087 89
all 25088
imp 25089 89
imp 25090 89
all 25091
imp 25092 89
+ 1359 526
+ 138 528
= 25094 25095
imp 25096 89
all 25097
imp 25098 89
imp 25099 89
all 25100
imp 25101 89
imp 25093 25102
imp 25085 25103
all 25104
all 25105
all 25106
spec 1374 1426 2169
spec 25107 3102 25108
spec 25077 22950 25109
spec 25055 24787 25110
spec 25031 22951 25111
+ 355 1430
+ 1458 1432
= 25113 25114
imp 25115 89
all 25116
imp 25117 89
imp 25118 89
all 25119
imp 25120 89
+ 1424 1430
+ 1424 1432
= 25122 25123
imp 25124 89
all 25125
imp 25126 89
imp 25127 89
all 25128
imp 25129 89
+ 322 778
+ 322 780
= 25131 25132
imp 25133 89
all 25134
imp 25135 89
imp 25136 89
all 25137
imp 25138 89
+ 330 778
= 25140 790
imp 25141 89
all 25142
imp 25143 89
imp 25144 89
all 25145
imp 25146 89
* 322 17
+ 25148 780
= 25001 25149
imp 25150 89
all 25151
imp 25152 89
imp 25153 89
all 25154
imp 25155 89
imp 25147 25156
imp 25139 25157
+ 396 413
+ 396 415
= 25159 25160
imp 25161 89
all 25162
imp 25163 89
imp 25164 89
all 25165
imp 25166 89
* 396 117
+ 25168 413
* 396 17
+ 25170 415
= 25169 25171
imp 25172 89
all 25173
imp 25174 89
imp 25175 89
all 25176
imp 25177 89
imp 22855 25178
imp 25167 25179
all 25180
+ 412 3693
= 25182 5853
imp 25183 89
all 25184
imp 25185 89
imp 25186 89
all 25187
imp 25188 89
* 412 117
+ 25190 3693
+ 151 3695
= 25191 25192
imp 25193 89
all 25194
imp 25195 89
imp 25196 89
all 25197
imp 25198 89
imp 22881 25199
imp 25189 25200
all 25201
all 25202
+ 1407 526
+ 151 528
= 25204 25205
imp 25206 89
all 25207
imp 25208 89
imp 25209 89
all 25210
imp 25211 89
imp 25093 25212
imp 25085 25213
all 25214
all 25215
all 25216
spec 1422 1426 2169
spec 25217 337 25218
spec 25203 337 25219
spec 25181 319 25220
spec 25158 1166 25221
= 24774 790
imp 25223 89
all 25224
imp 25225 89
imp 25226 89
all 25227
imp 25228 89
spec 1294 1426 2169
spec 25229 337 25230
mp 25130 25222 25231
+ 12409 778
= 25233 790
imp 25234 89
all 25235
imp 25236 89
imp 25237 89
all 25238
imp 25239 89
+ 12409 780
= 24774 25241
imp 25242 89
all 25243
imp 25244 89
imp 25245 89
all 25246
imp 25247 89
imp 25240 25248
+ 17 413
= 25250 416
imp 25251 89
all 25252
imp 25253 89
imp 25254 89
all 25255
imp 25256 89
imp 22855 25257
all 25258
spec 1059 1426 2169
spec 25259 1166 25260
spec 25249 319 25261
mp 1467 2169 2169
intro 25263
intro 25264
mp 1480 2169 25265
intro 25266
dne 25267
mp 1467 25262 25268
mp 25121 25232 25269
mp 25000 25112 25270
+ 348 1430
+ 1469 1432
= 25272 25273
imp 25274 89
all 25275
imp 25276 89
imp 25277 89
all 25278
imp 25279 89
+ 21877 1430
+ 21877 1432
= 25281 25282
imp 25283 89
all 25284
imp 25285 89
imp 25286 89
all 25287
imp 25288 89
+ 24776 778
+ 24776 780
= 25290 25291
imp 25292 89
all 25293
imp 25294 89
imp 25295 89
all 25296
imp 25297 89
+ 355 778
= 25299 790
imp 25300 89
all 25301
imp 25302 89
imp 25303 89
all 25304
imp 25305 89
* 24776 17
+ 25307 780
= 25011 25308
imp 25309 89
all 25310
imp 25311 89
imp 25312 89
all 25313
imp 25314 89
imp 25306 25315
imp 25298 25316
* 409 322
+ 25318 413
+ 25318 415
= 25319 25320
imp 25321 89
all 25322
imp 25323 89
imp 25324 89
all 25325
imp 25326 89
* 25318 117
+ 25328 413
* 25318 17
+ 25330 415
= 25329 25331
imp 25332 89
all 25333
imp 25334 89
imp 25335 89
all 25336
imp 25337 89
imp 22855 25338
imp 25327 25339
all 25340
* 409 396
+ 25342 3693
= 25343 5853
imp 25344 89
all 25345
imp 25346 89
imp 25347 89
all 25348
imp 25349 89
* 25342 117
+ 25351 3693
= 25352 25192
imp 25353 89
all 25354
imp 25355 89
imp 25356 89
all 25357
imp 25358 89
imp 22881 25359
imp 25350 25360
all 25361
all 25362
spec 25217 1457 25218
spec 25363 1457 25364
spec 25341 132 25365
spec 25317 1179 25366
spec 25229 1457 25230
mp 25289 25367 25368
+ 14066 778
= 25370 790
imp 25371 89
all 25372
imp 25373 89
imp 25374 89
all 25375
imp 25376 89
+ 14066 780
= 24774 25378
imp 25379 89
all 25380
imp 25381 89
imp 25382 89
all 25383
imp 25384 89
imp 25377 25385
spec 25259 1179 25260
spec 25386 132 25387
mp 1478 2169 2169
intro 25389
intro 25390
mp 1480 2169 25391
intro 25392
dne 25393
mp 1478 25388 25394
mp 25280 25369 25395
mp 24990 25271 25396
subst 24786 24788 3104 24979 25397
subst 22835 22952 22947 24773 25398
mp 22915 22949 25399
+ 22898 1430
+ 410 1432
= 25401 25402
imp 25403 89
all 25404
imp 25405 89
imp 25406 89
all 25407
imp 25408 89
+ 22897 1430
+ 408 1432
= 25410 25411
imp 25412 89
all 25413
imp 25414 89
imp 25415 89
all 25416
imp 25417 89
+ 22918 778
+ 1178 780
= 25419 25420
imp 25421 89
all 25422
imp 25423 89
imp 25424 89
all 25425
imp 25426 89
+ 22921 778
= 25428 790
imp 25429 89
all 25430
imp 25431 89
imp 25432 89
all 25433
imp 25434 89
+ 1178 17
+ 25436 780
= 22931 25437
imp 25438 89
all 25439
imp 25440 89
imp 25441 89
all 25442
imp 25443 89
imp 25435 25444
imp 25427 25445
* 409 21502
+ 21576 25447
* 287 25448
+ 25449 413
+ 1164 415
= 25450 25451
imp 25452 89
all 25453
imp 25454 89
imp 25455 89
all 25456
imp 25457 89
+ 25449 117
+ 25459 413
+ 1164 17
+ 25461 415
= 25460 25462
imp 25463 89
all 25464
imp 25465 89
imp 25466 89
all 25467
imp 25468 89
imp 22855 25469
imp 25458 25470
all 25471
* 409 21576
+ 21671 25473
* 287 25474
+ 25475 3693
= 25476 5853
imp 25477 89
all 25478
imp 25479 89
imp 25480 89
all 25481
imp 25482 89
+ 25475 117
+ 25484 3693
= 25485 25066
imp 25486 89
all 25487
imp 25488 89
imp 25489 89
all 25490
imp 25491 89
imp 22881 25492
imp 25483 25493
all 25494
all 25495
spec 25107 22943 25108
spec 25496 628 25497
spec 25472 22946 25498
spec 25446 629 25499
+ 287 1430
+ 287 1432
= 25501 25502
imp 25503 89
all 25504
imp 25505 89
imp 25506 89
all 25507
imp 25508 89
+ 287 778
+ 287 780
= 25510 25511
imp 25512 89
all 25513
imp 25514 89
imp 25515 89
all 25516
imp 25517 89
+ 22917 778
= 25519 790
imp 25520 89
all 25521
imp 25522 89
imp 25523 89
all 25524
imp 25525 89
+ 642 780
= 25419 25527
imp 25528 89
all 25529
imp 25530 89
imp 25531 89
all 25532
imp 25533 89
imp 25526 25534
imp 25518 25535
+ 287 413
+ 287 415
= 25537 25538
imp 25539 89
all 25540
imp 25541 89
imp 25542 89
all 25543
imp 25544 89
+ 628 413
+ 642 415
= 25546 25547
imp 25548 89
all 25549
imp 25550 89
imp 25551 89
all 25552
imp 25553 89
imp 22855 25554
imp 25545 25555
all 25556
+ 287 3693
= 25558 5853
imp 25559 89
all 25560
imp 25561 89
imp 25562 89
all 25563
imp 25564 89
+ 628 3693
= 25566 25192
imp 25567 89
all 25568
imp 25569 89
imp 25570 89
all 25571
imp 25572 89
imp 22881 25573
imp 25565 25574
all 25575
all 25576
spec 25217 287 25218
spec 25577 287 25578
spec 25557 22942 25579
spec 25536 117 25580
spec 25229 287 25230
mp 25509 25581 25582
mp 1440 2169 2169
intro 25584
intro 25585
mp 1454 2169 25586
intro 25587
dne 25588
mp 1440 25583 25589
mp 25418 25500 25590
+ 409 1430
+ 409 1432
= 25592 25593
imp 25594 89
all 25595
imp 25596 89
imp 25597 89
all 25598
imp 25599 89
+ 409 778
+ 409 780
= 25601 25602
imp 25603 89
all 25604
imp 25605 89
imp 25606 89
all 25607
imp 25608 89
+ 22920 778
= 25610 790
imp 25611 89
all 25612
imp 25613 89
imp 25614 89
all 25615
imp 25616 89
+ 629 780
= 25428 25618
imp 25619 89
all 25620
imp 25621 89
imp 25622 89
all 25623
imp 25624 89
imp 25617 25625
imp 25609 25626
+ 409 413
+ 409 415
= 25628 25629
imp 25630 89
all 25631
imp 25632 89
imp 25633 89
all 25634
imp 25635 89
+ 6979 413
+ 629 415
= 25637 25638
imp 25639 89
all 25640
imp 25641 89
imp 25642 89
all 25643
imp 25644 89
imp 22855 25645
imp 25636 25646
all 25647
+ 409 3693
= 25649 5853
imp 25650 89
all 25651
imp 25652 89
imp 25653 89
all 25654
imp 25655 89
+ 6979 3693
= 25657 25192
imp 25658 89
all 25659
imp 25660 89
imp 25661 89
all 25662
imp 25663 89
imp 22881 25664
imp 25656 25665
all 25666
all 25667
spec 25217 409 25218
spec 25668 409 25669
spec 25648 22945 25670
spec 25627 17 25671
spec 25229 409 25230
mp 25600 25672 25673
mp 1452 2169 2169
intro 25675
intro 25676
mp 1454 2169 25677
intro 25678
dne 25679
mp 1452 25674 25680
mp 25409 25591 25681
mp 22907 25400 25682
mp 22810 22896 25683
mp 1490 2169 2169
intro 25685
intro 25686
mp 1501 2169 25687
intro 25688
dne 25689
mp 1490 25684 25690
mp 1514 2169 25691
+ 425 1432
= 1518 25693
imp 25694 89
all 25695
imp 25696 89
imp 25697 89
all 25698
imp 25699 89
* 322 355
+ 25701 1441
+ 25702 778
+ 6967 780
= 25703 25704
imp 25705 89
all 25706
imp 25707 89
imp 25708 89
all 25709
imp 25710 89
= 25703 790
imp 25712 89
all 25713
imp 25714 89
imp 25715 89
all 25716
imp 25717 89
imp 6975 25718
imp 25711 25719
* 396 330
+ 25721 21358
+ 25722 413
= 25723 416
imp 25724 89
all 25725
imp 25726 89
imp 25727 89
all 25728
imp 25729 89
= 25723 427
imp 25731 89
all 25732
imp 25733 89
imp 25734 89
all 25735
imp 25736 89
imp 22855 25737
imp 25730 25738
all 25739
spec 22892 3114 22893
spec 25740 643 25741
spec 25720 1 25742
* 287 1443
+ 1429 25744
+ 25745 1430
= 25746 25693
imp 25747 89
all 25748
imp 25749 89
imp 25750 89
all 25751
imp 25752 89
+ 25745 1432
= 1518 25754
imp 25755 89
all 25756
imp 25757 89
imp 25758 89
all 25759
imp 25760 89
* 287 22920
+ 22917 25762
+ 25763 780
= 25703 25764
imp 25765 89
all 25766
imp 25767 89
imp 25768 89
all 25769
imp 25770 89
+ 25763 778
= 25772 790
imp 25773 89
all 25774
imp 25775 89
imp 25776 89
all 25777
imp 25778 89
imp 25779 25718
imp 25771 25780
* 287 22945
+ 22942 25782
spec 25740 25783 25741
spec 25781 643 25784
* 337 1179
* 330 1166
+ 25786 25787
* 1426 7066
* 337 7057
+ 25789 25790
= 25791 1
+ 22958 23050
+ 22958 25793
+ 22957 25794
+ 22957 25795
+ 22957 25796
* 287 22978
+ 22975 25798
= 1 25799
= 25799 1
+ 23460 23286
+ 23464 23289
= 25803 1
+ 23459 23286
+ 22957 25805
+ 23463 23289
+ 22960 25807
= 25808 23016
= 25807 1
+ 23458 23286
+ 22957 25811
+ 23462 23289
+ 22960 25813
= 25814 23016
= 25813 1
+ 22960 23286
+ 22957 25817
+ 22995 23289
+ 22960 25819
= 25820 23016
= 25819 1
+ 22960 23285
+ 22958 25823
+ 22995 23288
+ 23003 25825
= 25826 23068
= 25825 1
+ 22958 23161
+ 23003 23163
= 25830 23068
refl 25829
law 25832
subst 25831 23161 23050 23180 25833
spec 23123 22989 23124
subst 25828 25829 25793 25834 25835
refl 25824
law 25837
subst 25827 25823 25793 25836 25838
spec 23123 23285 23124
subst 25822 25824 25794 25839 25840
refl 25818
law 25842
subst 25821 25817 25794 25841 25843
spec 23518 23286 23519
subst 25816 25818 25795 25844 25845
refl 25812
law 25847
subst 25815 25811 25795 25846 25848
spec 23527 23286 23528
subst 25810 25812 25796 25849 25850
refl 25806
law 25852
subst 25809 25805 25796 25851 25853
spec 23536 23286 23537
subst 25804 25806 25797 25854 25855
+ 23460 25782
+ 23464 25798
= 25858 23534
= 25798 1
* 2259 22945
* 2259 22978
= 25862 9462
refl 25861
law 25864
subst 25863 22945 23280 23441 25865
= 25798 23445
refl 25782
law 25868
subst 25867 287 2259 2321 25869
subst 25860 25861 23336 25866 25870
subst 25860 23336 23286 23405 25871
refl 25857
law 25873
subst 25859 25782 23286 25872 25874
+ 1 25798
= 25799 25876
refl 25783
law 25878
subst 25877 22942 23460 23727 25879
subst 25801 25857 25802 25875 25880
subst 25801 25802 25797 25856 25881
subst 25800 25783 25797 25882 25879
+ 22958 22960
+ 22958 25884
+ 25885 24207
+ 23003 22995
+ 23003 25887
+ 25888 24214
= 25889 1
+ 22957 25793
+ 22957 25891
+ 22957 25892
+ 22958 25893
+ 23003 23057
+ 22960 25895
+ 22960 25896
+ 22960 25897
+ 23003 25898
= 25899 1
+ 22958 25892
+ 22957 25901
+ 23003 25897
+ 22960 25903
= 25904 23016
= 25903 1
+ 22958 25891
+ 22957 25907
+ 23003 25896
+ 22960 25909
= 25910 23016
spec 23816 25793 23822
refl 25908
law 25913
subst 25911 25907 25795 25912 25914
spec 23816 25891 23822
subst 25906 25908 25796 25915 25916
refl 25902
law 25918
subst 25905 25901 25796 25917 25919
spec 23816 25892 23822
subst 25900 25902 25797 25920 25921
+ 25884 24207
+ 22958 25923
+ 25887 24214
+ 23003 25925
= 25926 23068
= 25925 1
+ 22957 23050
+ 22957 25929
+ 22957 25930
+ 22958 25931
+ 22960 23057
+ 22960 25933
+ 22960 25934
+ 23003 25935
= 25936 1
+ 22958 25930
+ 22957 25938
+ 23003 25934
+ 22960 25940
= 25941 23016
= 25940 1
+ 22958 25929
+ 22957 25944
+ 23003 25933
+ 22960 25946
= 25947 23016
spec 23816 23050 23822
refl 25945
law 25950
subst 25948 25944 25891 25949 25951
spec 23816 25929 23822
subst 25943 25945 25892 25952 25953
refl 25939
law 25955
subst 25942 25938 25892 25954 25956
spec 23816 25930 23822
subst 25937 25939 25893 25957 25958
+ 22960 24207
+ 22958 25960
+ 22995 24214
+ 23003 25962
= 25963 23068
= 25962 1
+ 22960 24206
+ 22957 25966
+ 22995 24213
+ 22960 25968
= 25969 23016
= 25968 1
+ 22960 24205
+ 22957 25972
+ 22995 24212
+ 22960 25974
= 25975 23016
= 25974 1
+ 22957 23161
+ 22960 23163
= 25979 23016
refl 25978
law 25981
subst 25980 23161 23050 23180 25982
spec 23501 22989 23502
subst 25977 25978 25929 25983 25984
refl 25973
law 25986
subst 25976 25972 25929 25985 25987
spec 23501 24205 23502
subst 25971 25973 25930 25988 25989
refl 25967
law 25991
subst 25970 25966 25930 25990 25992
spec 23501 24206 23502
subst 25965 25967 25931 25993 25994
refl 25961
law 25996
subst 25964 25960 25931 25995 25997
+ 25887 1
= 25999 23122
spec 23330 22960 23331
spec 26000 24207 26001
subst 25928 25961 25932 25998 26002
subst 25928 25932 25893 25959 26003
refl 25924
law 26005
subst 25927 25923 25893 26004 26006
+ 25888 1
+ 23003 25999
= 26008 26009
spec 23330 25884 23331
spec 26010 24207 26011
subst 25890 25924 25894 26007 26012
subst 25890 25894 25797 25922 26013
+ 25885 25787
+ 25888 25790
= 26016 26008
= 25790 1
* 330 24547
* 337 24551
= 26020 1
* 330 24546
+ 19673 26022
* 337 24550
+ 20575 26024
= 26025 1
+ 22957 26022
+ 22960 26024
= 26028 23016
= 26024 1
* 330 24545
+ 19673 26031
* 337 24549
+ 20575 26033
= 26034 1
+ 22957 26031
+ 22960 26033
= 26037 23016
= 26033 1
* 330 24426
+ 19673 26040
* 337 24194
+ 20575 26042
= 26043 1
+ 22957 26040
+ 22960 26042
= 26046 23016
= 26042 1
+ 22944 22944
+ 22977 22977
= 26050 1
+ 22959 22944
+ 23004 22977
= 26053 23087
refl 26052
law 26055
subst 26054 22944 22959 23428 26056
= 26050 23432
refl 26049
law 26059
subst 26058 22944 22959 23428 26060
subst 26051 26052 22989 26057 26061
* 337 5957
+ 22977 2193
= 26063 26064
spec 24367 355 24368
spec 26065 355 26066
subst 26048 26049 22989 26062 26067
refl 26045
law 26069
subst 26047 26040 22989 26068 26070
+ 1 26042
= 26043 26072
refl 26041
law 26074
subst 26073 19673 22957 23706 26075
subst 26044 26045 24205 26071 26076
spec 24363 24426 24369
subst 26039 26041 24205 26077 26078
refl 26036
law 26080
subst 26038 26031 24205 26079 26081
+ 1 26033
= 26034 26083
refl 26032
law 26085
subst 26084 19673 22957 23706 26086
subst 26035 26036 24206 26082 26087
spec 24363 24545 24369
subst 26030 26032 24206 26088 26089
refl 26027
law 26091
subst 26029 26022 24206 26090 26092
+ 1 26024
= 26025 26094
refl 26023
law 26096
subst 26095 19673 22957 23706 26097
subst 26026 26027 24207 26093 26098
spec 24363 24546 24369
subst 26021 26023 24207 26099 26100
= 25790 2193
refl 25787
law 26103
subst 26102 1166 24547 24763 26104
subst 26018 26019 24207 26101 26105
refl 26015
law 26107
subst 26017 25787 24207 26106 26108
+ 1 25790
= 25791 26110
= 25789 1
* 337 24196
* 1426 24200
= 26114 1
* 337 5879
+ 20542 26116
* 1426 5943
+ 1516 26118
= 26119 1
+ 22958 26116
+ 23003 26118
= 26122 23068
= 26118 1
+ 20542 20575
+ 1516 1427
= 26126 1
+ 22958 20575
+ 23003 1427
= 26129 23068
refl 26128
law 26131
subst 26130 20575 22960 23722 26132
= 26126 24590
refl 26125
law 26135
subst 26134 20542 22958 23437 26136
subst 26127 26128 25884 26133 26137
spec 24618 355 24619
subst 26124 26125 25884 26138 26139
refl 26121
law 26141
subst 26123 26116 25884 26140 26142
+ 1 26118
= 26119 26144
refl 26117
law 26146
subst 26145 20542 22958 23437 26147
subst 26120 26121 25885 26143 26148
spec 24618 5879 24619
subst 26115 26117 25885 26149 26150
= 25789 1686
refl 25786
law 26153
subst 26152 1179 24196 24479 26154
subst 26112 26113 25885 26151 26155
refl 25788
law 26157
subst 26111 25786 25885 26156 26158
subst 25792 26015 25886 26109 26159
subst 25792 25886 25797 26014 26160
subst 25792 25797 25783 25883 26161
* 322 14066
* 1424 12409
+ 26163 26164
+ 26165 780
= 24774 26166
imp 26167 89
all 26168
imp 26169 89
imp 26170 89
all 26171
imp 26172 89
refl 3114
law 26174
+ 1516 1430
* 1426 1458
+ 26177 1432
= 26176 26178
imp 26179 89
all 26180
imp 26181 89
imp 26182 89
all 26183
imp 26184 89
+ 1515 1430
* 1424 1469
+ 26187 1432
= 26186 26188
imp 26189 89
all 26190
imp 26191 89
imp 26192 89
all 26193
imp 26194 89
+ 25701 778
+ 26163 780
= 26196 26197
imp 26198 89
all 26199
imp 26200 89
imp 26201 89
all 26202
imp 26203 89
+ 1441 778
= 26205 790
imp 26206 89
all 26207
imp 26208 89
imp 26209 89
all 26210
imp 26211 89
+ 26163 17
+ 26213 780
= 25703 26214
imp 26215 89
all 26216
imp 26217 89
imp 26218 89
all 26219
imp 26220 89
imp 26212 26221
imp 26204 26222
+ 25721 413
* 396 21888
+ 26225 415
= 26224 26226
imp 26227 89
all 26228
imp 26229 89
imp 26230 89
all 26231
imp 26232 89
+ 25721 117
+ 26234 413
+ 26225 17
+ 26236 415
= 26235 26237
imp 26238 89
all 26239
imp 26240 89
imp 26241 89
all 26242
imp 26243 89
imp 22855 26244
imp 26233 26245
all 26246
* 412 337
+ 26248 3693
= 26249 5853
imp 26250 89
all 26251
imp 26252 89
imp 26253 89
all 26254
imp 26255 89
+ 26248 117
+ 26257 3693
= 26258 25066
imp 26259 89
all 26260
imp 26261 89
imp 26262 89
all 26263
imp 26264 89
imp 22881 26265
imp 26256 26266
all 26267
all 26268
spec 25107 3113 25108
spec 26269 25786 26270
spec 26247 1680 26271
spec 26223 25787 26272
= 26196 25149
imp 26274 89
all 26275
imp 26276 89
imp 26277 89
all 26278
imp 26279 89
imp 25306 26280
imp 25139 26281
spec 25181 132 25220
spec 26282 1179 26283
mp 25130 26284 25231
mp 25280 26285 25395
mp 26195 26273 26286
+ 1426 1430
+ 1426 1432
= 26288 26289
imp 26290 89
all 26291
imp 26292 89
imp 26293 89
all 26294
imp 26295 89
+ 1424 778
+ 1424 780
= 26297 26298
imp 26299 89
all 26300
imp 26301 89
imp 26302 89
all 26303
imp 26304 89
* 1424 17
+ 26306 780
= 26205 26307
imp 26308 89
all 26309
imp 26310 89
imp 26311 89
all 26312
imp 26313 89
imp 25147 26314
imp 26305 26315
+ 322 413
+ 322 415
= 26317 26318
imp 26319 89
all 26320
imp 26321 89
imp 26322 89
all 26323
imp 26324 89
* 322 117
+ 26326 413
+ 25148 415
= 26327 26328
imp 26329 89
all 26330
imp 26331 89
imp 26332 89
all 26333
imp 26334 89
imp 22855 26335
imp 26325 26336
all 26337
+ 396 3693
= 26339 5853
imp 26340 89
all 26341
imp 26342 89
imp 26343 89
all 26344
imp 26345 89
+ 25168 3693
= 26347 25192
imp 26348 89
all 26349
imp 26350 89
imp 26351 89
all 26352
imp 26353 89
imp 22881 26354
imp 26346 26355
all 26356
all 26357
spec 25217 330 25218
spec 26358 330 26359
spec 26338 319 26360
spec 26316 1166 26361
spec 25229 330 25230
mp 26296 26362 26363
mp 25121 26364 25269
mp 26185 26287 26365
subst 26173 3114 3114 26175 26366
subst 25718 25788 25783 26162 26367
mp 25761 25785 26368
+ 25744 1430
+ 424 1432
= 26370 26371
imp 26372 89
all 26373
imp 26374 89
imp 26375 89
all 26376
imp 26377 89
= 25519 21338
imp 26379 89
all 26380
imp 26381 89
imp 26382 89
all 26383
imp 26384 89
+ 25762 778
= 26386 790
imp 26387 89
all 26388
imp 26389 89
imp 26390 89
all 26391
imp 26392 89
+ 348 17
+ 26394 780
= 25772 26395
imp 26396 89
all 26397
imp 26398 89
imp 26399 89
all 26400
imp 26401 89
imp 26393 26402
imp 26385 26403
+ 25448 413
= 26405 20655
imp 26406 89
all 26407
imp 26408 89
imp 26409 89
all 26410
imp 26411 89
+ 25448 117
+ 26413 413
+ 355 17
+ 26415 415
= 26414 26416
imp 26417 89
all 26418
imp 26419 89
imp 26420 89
all 26421
imp 26422 89
imp 22855 26423
imp 26412 26424
all 26425
+ 25474 3693
= 26427 5853
imp 26428 89
all 26429
imp 26430 89
imp 26431 89
all 26432
imp 26433 89
+ 25474 117
+ 26435 3693
= 26436 25066
imp 26437 89
all 26438
imp 26439 89
imp 26440 89
all 26441
imp 26442 89
imp 22881 26443
imp 26434 26444
all 26445
all 26446
spec 25107 22942 25108
spec 26447 117 26448
spec 26426 25782 26449
spec 26404 642 26450
mp 1440 26451 25589
= 26386 25527
imp 26453 89
all 26454
imp 26455 89
imp 26456 89
all 26457
imp 26458 89
imp 25617 26459
imp 25518 26460
spec 25557 22945 25579
spec 26461 17 26462
mp 25509 26463 25582
mp 1452 26464 25680
mp 26378 26452 26465
mp 25753 26369 26466
mp 25700 25743 26467
mp 1499 2169 2169
intro 26469
intro 26470
mp 1501 2169 26471
intro 26472
dne 26473
mp 1499 26468 26474
mp 1525 25692 26475
intro 26476
intro 26477
intro 26478
intro 26479
gen 26480
gen 26481
gen 26482
gen 26483
gen 26484
gen 26485
gen 26486
gen 26487
gen 26488
gen 26489
gen 26490
mp 1542 22802 26491
intro 26492
+ 16851 1339
= 26494 1409
imp 26495 89
all 26496
imp 26497 89
imp 26498 89
all 26499
imp 26500 89
+ 16851 1341
= 1408 26502
imp 26503 89
all 26504
imp 26505 89
imp 26506 89
all 26507
imp 26508 89
+ 19642 631
* 319 132
+ 26511 633
= 26510 26512
imp 26513 89
all 26514
imp 26515 89
imp 26516 89
all 26517
imp 26518 89
+ 26511 631
= 26520 14974
imp 26521 89
all 26522
imp 26523 89
imp 26524 89
all 26525
imp 26526 89
= 26510 14974
imp 26528 89
all 26529
imp 26530 89
imp 26531 89
all 26532
imp 26533 89
imp 26527 26534
imp 26519 26535
+ 1696 1167
= 26537 1192
imp 26538 89
all 26539
imp 26540 89
imp 26541 89
all 26542
imp 26543 89
= 26537 1200
imp 26545 89
all 26546
imp 26547 89
imp 26548 89
all 26549
imp 26550 89
imp 15008 26551
imp 26544 26552
all 26553
spec 15030 153 15032
spec 26554 69 26555
spec 26536 70 26556
+ 348 631
= 26558 634
imp 26559 89
all 26560
imp 26561 89
imp 26562 89
all 26563
imp 26564 89
* 348 17
+ 26566 631
* 319 17
+ 26568 633
= 26567 26569
imp 26570 89
all 26571
imp 26572 89
imp 26573 89
all 26574
imp 26575 89
imp 26565 26576
= 7638 1192
imp 26578 89
all 26579
imp 26580 89
imp 26581 89
all 26582
imp 26583 89
+ 19674 1167
+ 1377 1169
= 26585 26586
imp 26587 89
all 26588
imp 26589 89
imp 26590 89
all 26591
imp 26592 89
imp 26584 26593
all 26594
+ 151 2191
+ 1377 2193
= 26596 26597
imp 26598 89
all 26599
imp 26600 89
imp 26601 89
all 26602
imp 26603 89
imp 15026 26604
all 26605
all 26606
spec 1389 132 2169
spec 26607 117 26608
spec 26595 17 26609
spec 26577 5 26610
mp 1349 26611 2169
mp 26509 26557 26612
= 15044 19371
imp 26614 89
all 26615
imp 26616 89
imp 26617 89
all 26618
imp 26619 89
+ 1391 631
+ 1393 633
= 26621 26622
imp 26623 89
all 26624
imp 26625 89
imp 26626 89
all 26627
imp 26628 89
imp 26620 26629
* 17 319
+ 26631 1167
+ 1393 1169
= 26632 26633
imp 26634 89
all 26635
imp 26636 89
imp 26637 89
all 26638
imp 26639 89
imp 2190 26640
all 26641
+ 1391 2191
+ 1393 2193
= 26643 26644
imp 26645 89
all 26646
imp 26647 89
imp 26648 89
all 26649
imp 26650 89
imp 15026 26651
all 26652
all 26653
spec 1405 132 2169
spec 26654 5 26655
spec 26642 1 26656
spec 26630 17 26657
mp 1358 26658 2169
mp 26501 26613 26659
intro 26660
intro 26661
gen 26662
gen 26663
gen 26664
gen 26665
gen 26666
mp 1423 26493 26667
intro 26668
* 117 319
+ 26670 1339
+ 15348 1341
= 26671 26672
imp 26673 89
all 26674
imp 26675 89
imp 26676 89
all 26677
imp 26678 89
* 132 348
+ 26680 631
+ 15579 633
= 26681 26682
imp 26683 89
all 26684
imp 26685 89
imp 26686 89
all 26687
imp 26688 89
* 348 1377
+ 26670 26690
= 26691 26672
imp 26692 89
all 26693
imp 26694 89
spec 26687 69 2169
* 319 69
+ 1391 26697
* 319 70
+ 1393 26699
= 26698 26700
spec 26693 70 2169
= 26691 1
* 17 1023
+ 319 26566
* 117 26705
= 26706 1
* 17 1024
+ 132 1339
* 117 26709
= 26710 1
* 1 26631
+ 26712 1393
* 348 153
+ 15348 26714
= 1 26715
= 26715 1
+ 1393 26712
+ 1 15348
= 15576 26719
spec 15 1393 2169
spec 26720 26712 26721
= 26715 15576
= 26714 1
* 1 17
* 319 26725
* 5 117
* 348 26727
= 26728 1
* 1 26568
* 5 15098
= 26731 59
= 1341 9939
spec 66 319 2169
spec 26733 17 26734
refl 26730
law 26736
subst 26732 26568 26631 26735 26737
* 9755 17
* 5 348
* 26740 1
* 5 1341
= 26741 26742
spec 86 1 2169
spec 85 319 26744
spec 26743 17 26745
* 1014 17
* 1339 117
= 26748 9532
spec 26733 1 26734
refl 26747
law 26751
subst 26749 1014 9755 26750 26752
= 1 26748
* 1339 1
* 348 59
= 26755 26756
* 631 1
* 355 59
= 26758 26759
all 26760
spec 86 319 2169
spec 26761 1 26762
spec 26757 17 26763
subst 26754 26747 26726 26764 26752
subst 26729 26747 26739 26753 26765
subst 26729 26739 26730 26746 26766
subst 26729 26730 26712 26738 26767
= 26714 1341
= 975 9532
spec 66 17 2169
spec 26770 1 26771
refl 26699
law 26773
subst 26769 70 26725 26772 26774
subst 26724 26726 26712 26768 26775
refl 26700
law 26777
subst 26723 26699 26712 26776 26778
subst 26717 26718 26713 26722 26779
subst 26716 26700 26713 26780 26778
+ 9755 117
* 17 26782
+ 26740 132
* 117 26784
= 26785 1
* 17 9755
+ 26787 1393
* 117 26740
+ 26789 15348
= 26790 26719
= 26789 1
* 26725 319
* 26727 1
* 5 975
= 26794 26795
spec 85 17 26744
spec 26796 319 26797
* 70 319
* 153 348
= 26800 9939
refl 26799
law 26802
subst 26801 70 26725 26772 26803
= 1 26800
* 153 1
* 117 59
= 26806 26807
* 1037 1
* 132 59
= 26809 26810
all 26811
spec 86 17 2169
spec 26812 1 26813
spec 26808 319 26814
subst 26805 26799 26787 26815 26803
subst 26792 26799 26793 26804 26816
subst 26792 26793 26712 26798 26817
refl 26788
law 26819
subst 26791 26787 26712 26818 26820
+ 26740 1
* 117 26822
+ 26789 975
= 26823 26824
spec 16908 9755 16909
spec 26825 117 26826
subst 26786 26788 26713 26821 26827
= 26710 975
= 26709 1
+ 117 9755
spec 10529 9755 10530
= 26709 133
refl 1024
law 26834
subst 26833 1014 9755 26750 26835
subst 26830 26831 26782 26832 26836
refl 26708
law 26838
subst 26829 1024 26782 26837 26839
subst 26711 26783 26713 26828 26840
subst 26711 26713 26700 26781 26841
= 26706 975
refl 26704
law 26844
subst 26843 1023 1024 2169 26845
subst 26707 26708 26700 26842 26846
* 5 26631
+ 26848 1391
= 1 26706
* 5 319
+ 26851 132
* 17 26852
* 17 348
+ 26854 319
* 117 26855
= 26856 1
* 17 26851
+ 26858 1391
* 117 26854
+ 26860 26670
+ 1 26670
= 26861 26862
= 26860 1
* 5 17
* 26865 319
* 1393 1
* 17 975
= 26867 26868
all 26808
spec 86 5 2169
spec 26870 17 26871
spec 26869 319 26872
* 69 319
* 1377 348
= 26875 9939
spec 26770 5 26771
refl 26874
law 26878
subst 26876 69 26865 26877 26879
= 1 26875
* 1377 1
* 117 70
= 26882 26883
spec 26812 5 26813
spec 26884 319 26885
subst 26881 26874 26858 26886 26879
subst 26864 26874 26866 26880 26887
subst 26864 26866 26848 26873 26888
refl 26859
law 26890
subst 26863 26858 26848 26889 26891
+ 26854 1
* 117 26893
+ 26860 975
= 26894 26895
spec 16908 26851 16909
spec 26896 132 26897
subst 26857 26859 26849 26892 26898
= 26705 1
+ 132 26851
spec 9321 26851 9322
= 26705 7881
spec 26733 5 26734
refl 1023
law 26905
subst 26903 1011 26851 26904 26906
subst 26900 26901 26852 26902 26907
subst 26843 1023 26852 26908 26845
subst 26707 26853 26849 26899 26909
subst 26850 26704 26849 26910 26845
+ 1391 26848
+ 26670 1
= 26913 26862
spec 15 1391 2169
spec 26914 26848 26915
= 26691 26913
= 26690 1
* 319 26865
* 348 1393
= 26920 1
* 5 26568
* 17 15098
= 26923 70
refl 26922
law 26925
subst 26924 26568 26631 26735 26926
* 26851 17
* 26854 1
* 17 1341
= 26929 26930
spec 26870 319 26871
spec 26931 17 26932
* 1011 17
* 26566 117
= 26935 9532
refl 26934
law 26937
subst 26936 1011 26851 26904 26938
= 1 26935
* 26566 1
* 348 70
= 26941 26942
spec 26761 5 26762
spec 26943 17 26944
subst 26940 26934 26919 26945 26938
subst 26921 26934 26928 26939 26946
subst 26921 26928 26922 26933 26947
subst 26921 26922 26848 26927 26948
= 26690 1341
refl 26697
law 26951
subst 26950 69 26865 26877 26952
subst 26918 26919 26848 26949 26953
refl 26698
law 26955
subst 26917 26697 26848 26954 26956
subst 26703 26912 26849 26916 26957
subst 26703 26849 26704 26911 26958
subst 26703 26704 26700 26847 26959
mp 26701 26702 26960
intro 26961
mp 26695 26696 26962
intro 26963
mp 26689 2169 26964
intro 26965
gen 26966
mp 1027 2169 26967
intro 26968
dne 26969
mp 26679 2169 26970
intro 26971
gen 26972
mp 1030 2169 26973
intro 26974
dne 26975
intro 26976
gen 26977
gen 26978
gen 26979
gen 26980
mp 1406 26669 26981
intro 26982
+ 1407 26690
= 26984 26502
imp 26985 89
all 26986
imp 26987 89
spec 26517 69 2169
+ 151 26697
+ 1377 26699
= 26990 26991
spec 26986 70 2169
= 26984 1
* 1023 17
* 26705 117
= 26996 1
* 1024 17
* 26709 117
= 26999 1
+ 16851 26714
= 1 27001
= 27001 1
+ 1 26714
= 27001 27004
refl 26991
law 27006
subst 27005 1377 1393 16865 27007
subst 27003 26700 26718 26779 27008
subst 27003 26718 26713 26722 27009
subst 27002 26991 26713 27010 27007
* 26782 17
* 26784 117
= 27013 1
+ 26739 1377
* 26740 117
+ 27016 16851
= 27017 1
+ 26712 1377
* 117 348
* 5 27020
+ 27021 16851
+ 27021 1
= 27022 27023
refl 27019
law 27025
subst 27024 1377 1393 16865 27026
+ 1 16851
= 27017 27028
= 27016 1
subst 27030 26730 26712 26738 26746
refl 27015
law 27032
subst 27029 26739 26712 27031 27033
subst 27018 27019 26713 27027 27034
* 26784 1
+ 26741 1039
= 27036 27037
* 17 355
+ 27039 5
* 27040 1
* 27039 1
+ 27042 59
= 27041 27043
all 27044
spec 80 9755 2169
spec 27045 117 27046
spec 27038 17 27047
subst 27014 27015 26713 27035 27048
= 26999 9532
refl 26998
law 27051
subst 27050 1024 26782 26837 27052
subst 27000 27012 26713 27049 27053
subst 27000 26713 26991 27011 27054
= 26996 9532
refl 26995
law 27057
subst 27056 1023 1024 2169 27058
subst 26997 26998 26991 27055 27059
= 1 26996
* 26852 17
* 26855 117
= 27063 1
+ 26928 151
* 26854 117
+ 27066 1407
= 27067 1
+ 26848 151
* 17 27020
+ 27070 1407
+ 27070 1
= 27071 27072
= 1014 9755
spec 66 132 2169
spec 27074 17 27075
refl 27069
law 27077
subst 27073 151 1391 27076 27078
+ 1 1407
= 27067 27080
= 27066 1
subst 27082 26922 26848 26927 26933
refl 27065
law 27084
subst 27081 26928 26848 27083 27085
subst 27068 27069 26849 27079 27086
* 26855 1
+ 26929 1014
= 27088 27089
* 117 355
+ 27091 5
* 27092 1
* 27091 1
+ 27094 59
= 27093 27095
all 27096
spec 80 26851 2169
spec 27097 132 27098
spec 27090 17 27099
subst 27064 27065 26849 27087 27100
subst 27056 1023 26852 26908 27058
subst 26997 27062 26849 27101 27102
subst 27061 26995 26849 27103 27058
+ 1 26690
= 26984 27105
refl 26990
law 27107
subst 27106 151 1391 27076 27108
subst 26994 26698 26912 26957 27109
subst 26994 26912 26849 26916 27110
subst 26994 26849 26995 27104 27111
subst 26994 26995 26991 27060 27112
mp 26992 26993 27113
intro 27114
mp 26988 26989 27115
intro 27116
mp 26519 2169 27117
intro 27118
gen 27119
mp 1027 2169 27120
intro 27121
dne 27122
mp 26509 2169 27123
intro 27124
gen 27125
mp 1030 2169 27126
intro 27127
dne 27128
intro 27129
gen 27130
gen 27131
gen 27132
gen 27133
mp 1390 26983 27134
intro 27135
+ 10526 1339
= 27137 1361
imp 27138 89
all 27139
imp 27140 89
imp 27141 89
all 27142
imp 27143 89
+ 10526 1341
= 1360 27145
imp 27146 89
all 27147
imp 27148 89
imp 27149 89
all 27150
imp 27151 89
+ 7965 631
+ 8797 633
= 27153 27154
imp 27155 89
all 27156
imp 27157 89
imp 27158 89
all 27159
imp 27160 89
+ 8797 631
= 27162 14974
imp 27163 89
all 27164
imp 27165 89
imp 27166 89
all 27167
imp 27168 89
= 27153 14974
imp 27170 89
all 27171
imp 27172 89
imp 27173 89
all 27174
imp 27175 89
imp 27169 27176
imp 27161 27177
+ 355 319
+ 27179 1167
= 27180 1192
imp 27181 89
all 27182
imp 27183 89
imp 27184 89
all 27185
imp 27186 89
= 27180 1200
imp 27188 89
all 27189
imp 27190 89
imp 27191 89
all 27192
imp 27193 89
imp 15008 27194
imp 27187 27195
all 27196
spec 15030 140 15032
spec 27197 18 27198
spec 27178 25 27199
+ 26394 631
+ 13089 633
= 27201 27202
imp 27203 89
all 27204
imp 27205 89
imp 27206 89
all 27207
imp 27208 89
imp 26565 27209
+ 26415 1167
+ 1069 1169
= 27211 27212
imp 27213 89
all 27214
imp 27215 89
imp 27216 89
all 27217
imp 27218 89
imp 26584 27219
all 27220
+ 138 2191
+ 1069 2193
= 27222 27223
imp 27224 89
all 27225
imp 27226 89
imp 27227 89
all 27228
imp 27229 89
imp 15026 27230
all 27231
all 27232
spec 1337 132 2169
spec 27233 117 27234
spec 27221 17 27235
spec 27210 5 27236
mp 1349 27237 2169
mp 27152 27200 27238
+ 1010 631
+ 1013 633
= 27240 27241
imp 27242 89
all 27243
imp 27244 89
imp 27245 89
all 27246
imp 27247 89
imp 26620 27248
+ 12946 1167
= 27250 15268
imp 27251 89
all 27252
imp 27253 89
imp 27254 89
all 27255
imp 27256 89
imp 2190 27257
all 27258
imp 15026 15286
all 27260
all 27261
spec 1064 132 2169
spec 27262 5 27263
spec 27259 1 27264
spec 27249 17 27265
mp 1358 27266 2169
mp 27144 27239 27267
intro 27268
intro 27269
gen 27270
gen 27271
gen 27272
gen 27273
gen 27274
mp 1375 27136 27275
intro 27276
+ 1359 26566
= 27278 27145
imp 27279 89
all 27280
imp 27281 89
spec 27159 5 2169
spec 27280 1 2169
= 27278 1
+ 1023 17
+ 26705 117
= 27287 1
+ 1024 17
+ 26709 117
= 27290 1
+ 9755 1013
= 1 27137
= 27137 1
+ 1013 9755
+ 10486 26740
= 27296 1
+ 17 26782
+ 117 26822
+ 26740 118
= 27299 27300
+ 5 133
= 8103 27302
all 27303
spec 34 17 2169
spec 27304 9755 27305
spec 27301 117 27306
+ 17 26831
+ 132 26740
+ 117 27309
= 27310 118
refl 27308
law 27312
subst 27311 26831 26782 26832 27313
spec 11966 9755 11967
subst 27297 27308 27298 27314 27315
subst 27297 27298 27292 27307 27316
+ 10486 1339
= 27318 11965
refl 1015
law 27320
subst 27319 1014 9755 26750 27321
+ 1 1339
= 27137 27323
refl 1326
law 27325
subst 27324 1069 1013 10531 27326
subst 27294 1015 27295 27322 27327
subst 27294 27295 27292 27317 27328
subst 27293 1326 27292 27329 27326
+ 26782 17
+ 26784 117
= 27332 1
+ 9755 1069
+ 26740 10526
= 27335 26822
refl 27334
law 27337
subst 27336 1069 1013 10531 27338
+ 26784 1
+ 26740 133
= 27340 27341
+ 27040 1
+ 27039 8
= 27343 27344
all 27345
spec 23 9755 2169
spec 27346 117 27347
spec 27342 17 27348
subst 27333 27334 27292 27339 27349
= 27290 13166
refl 27289
law 27352
subst 27351 1024 26782 26837 27353
subst 27291 27331 27292 27350 27354
subst 27291 27292 1326 27330 27355
= 27287 13166
refl 27286
law 27358
subst 27357 1023 1024 2169 27359
subst 27288 27289 1326 27356 27360
+ 26851 1010
= 1 27287
+ 26852 17
+ 26855 117
= 27365 1
+ 26851 138
+ 26854 1359
= 27368 26893
refl 27367
law 27370
subst 27369 138 1010 9323 27371
+ 26855 1
+ 26854 7881
= 27373 27374
+ 27092 1
+ 27091 8
= 27376 27377
all 27378
spec 23 26851 2169
spec 27379 132 27380
spec 27375 17 27381
subst 27366 27367 27362 27372 27382
subst 27357 1023 26852 26908 27359
subst 27288 27364 27362 27383 27384
subst 27363 27286 27362 27385 27359
+ 1010 26851
+ 7961 26854
= 27388 1
+ 17 26852
+ 117 26893
+ 26854 118
= 27391 27392
spec 27304 26851 27305
spec 27393 132 27394
+ 17 26901
+ 319 26854
+ 117 27397
= 27398 118
refl 27396
law 27400
subst 27399 26901 26852 26902 27401
+ 7961 1
= 27403 8962
spec 8105 132 8106
spec 27404 26851 27405
subst 27389 27396 27390 27402 27406
subst 27389 27390 27362 27395 27407
+ 7961 26566
= 27409 27403
refl 1012
law 27411
subst 27410 1011 26851 26904 27412
+ 1 26566
= 27278 27414
refl 1325
law 27416
subst 27415 138 1010 9323 27417
subst 27285 1012 27387 27413 27418
subst 27285 27387 27362 27408 27419
subst 27285 27362 27286 27386 27420
subst 27285 27286 1326 27361 27421
mp 1327 27284 27422
intro 27423
mp 27282 27283 27424
intro 27425
mp 27161 2169 27426
intro 27427
gen 27428
mp 1027 2169 27429
intro 27430
dne 27431
mp 27152 2169 27432
intro 27433
gen 27434
mp 1030 2169 27435
intro 27436
dne 27437
intro 27438
gen 27439
gen 27440
gen 27441
gen 27442
mp 1338 27277 27443
intro 27444
+ 2250 1011
= 27446 1121
imp 27447 89
all 27448
imp 27449 89
imp 27450 89
all 27451
imp 27452 89
* 5 51
* 1 0
* 409 27455
+ 27454 27456
* 5 0
* 409 27458
+ 1309 27459
= 27460 1
+ 5 0
add0 5
law 27463
+ 5 27456
+ 17 27459
= 27466 25
= 27459 1
* 2260 27455
* 2260 27458
= 27470 2266
mul0 1
law 27472
refl 27469
law 27474
subst 27471 27455 0 27473 27475
* 1 27458
= 27459 27477
refl 27456
law 27479
subst 27478 409 2260 2326 27480
subst 27468 27469 2261 27476 27481
subst 27468 2261 0 2263 27482
refl 27465
law 27484
subst 27467 27456 0 27483 27485
+ 1 27459
= 27460 27487
spec 53 5 2169
refl 27457
law 27490
subst 27488 27454 5 27489 27491
subst 27461 27465 27462 27486 27492
subst 27461 27462 5 27464 27493
+ 2250 1014
= 14238 27495
imp 27496 89
all 27497
imp 27498 89
imp 27499 89
all 27500
imp 27501 89
spec 14255 27457 14256
subst 27502 27457 27457 27491 27503
subst 27453 27457 5 27494 27504
mp 1307 2169 27505
+ 4007 1011
= 27507 1121
imp 27508 89
all 27509
imp 27510 89
imp 27511 89
all 27512
imp 27513 89
+ 27458 52
+ 1297 27454
= 27516 1
spec 3 1 2169
+ 0 52
+ 0 27454
= 27520 2
spec 53 1 2169
refl 27519
law 27523
subst 27521 52 1 27522 27524
+ 1 27454
= 27516 27526
mul0 5
law 27528
refl 27515
law 27530
subst 27527 27458 0 27529 27531
subst 27517 27519 2 27525 27532
subst 27517 2 1 27518 27533
+ 4007 1014
= 14238 27535
imp 27536 89
all 27537
imp 27538 89
imp 27539 89
all 27540
imp 27541 89
spec 14255 27515 14256
subst 27542 27515 27515 27531 27543
subst 27514 27515 1 27534 27544
mp 1318 27506 27545
intro 27546
gen 27547
gen 27548
gen 27549
mp 1324 27445 27550
intro 27551
+ 5 1297
+ 5 70
= 27553 27554
imp 27555 89
all 27556
imp 27557 89
spec 1291 0 2169
+ 1 27458
= 27560 27560
spec 27556 0 2169
refl 27560
law 27563
mp 27561 27562 27564
intro 27565
mp 27558 27559 27566
intro 27567
gen 27568
gen 27569
mp 1295 27552 27570
intro 27571
imp 14475 4109
imp 27573 89
imp 27574 89
imp 318 27575
imp 27576 89
imp 27577 89
imp 303 27578
imp 27579 89
imp 27580 89
all 27581
imp 27582 89
imp 27583 89
all 27584
imp 27585 89
imp 27586 89
all 27587
imp 27588 89
imp 27589 89
all 27590
imp 27591 89
imp 14523 1215
imp 27592 27593
all 27594
all 27595
all 27596
all 27597
imp 1283 27598
all 27599
imp 14338 4238
imp 27601 89
imp 27602 89
imp 318 27603
imp 27604 89
imp 27605 89
imp 303 27606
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
imp 27617 89
all 27618
imp 27619 89
imp 14358 1215
imp 27620 27621
all 27622
all 27623
all 27624
all 27625
ind 1283
imp 4210 14283
imp 27628 89
imp 27629 89
imp 318 27630
imp 27631 89
imp 27632 89
imp 303 27633
imp 27634 89
imp 27635 89
all 27636
imp 27637 89
imp 27638 89
all 27639
imp 27640 89
imp 27641 89
all 27642
imp 27643 89
imp 27644 89
all 27645
imp 27646 89
imp 27647 14305
imp 4343 841
imp 27649 89
imp 27650 89
imp 318 27651
imp 27652 89
imp 27653 89
imp 303 27654
imp 27655 89
imp 27656 89
all 27657
imp 27658 89
imp 27659 89
all 27660
imp 27661 89
imp 27662 89
all 27663
imp 27664 89
imp 27665 89
all 27666
imp 27667 89
imp 27668 864
all 27669
spec 867 132 2169
spec 27670 5 27671
spec 27648 1 27672
mp 14358 27673 2169
mp 863 27674 14198
intro 27675
dne 27676
subst 4422 5 51 27677 2238
imp 4210 4358
imp 27679 89
imp 27680 89
imp 318 27681
imp 27682 89
imp 27683 89
imp 303 27684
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
imp 27695 89
all 27696
imp 27697 89
imp 27698 4381
spec 27670 117 27671
spec 27699 17 27700
mp 27620 27701 2169
mp 4337 27702 4417
intro 27703
dne 27704
subst 2210 51 5 27678 27705
mp 1211 2169 27706
mp 863 27674 14179
intro 27708
dne 27709
subst 14176 1 0 27710 3998
mp 4337 27702 4897
intro 27712
dne 27713
subst 3991 0 1 27711 27714
mp 1212 27707 27715
intro 27716
intro 27717
intro 27718
gen 27719
gen 27720
gen 27721
gen 27722
mp 27626 27627 27723
imp 2205 89
imp 12924 27725
imp 27726 89
+ 355 2193
= 14527 27728
imp 27729 89
all 27730
imp 27731 89
imp 27732 89
all 27733
imp 27734 89
= 14535 7694
imp 27736 89
all 27737
imp 27738 89
imp 27739 89
all 27740
imp 27741 89
imp 27742 89
imp 27735 27743
imp 27744 89
imp 27745 89
imp 27727 27746
imp 27747 89
imp 27748 89
imp 4565 27749
imp 27750 89
imp 27751 89
all 27752
imp 27753 89
imp 27754 89
all 27755
imp 4965 1879
all 27757
all 27758
all 27759
all 27760
all 27761
imp 27762 5006
imp 27763 89
imp 27764 89
imp 318 27765
imp 27766 89
imp 27767 89
imp 303 27768
imp 27769 89
imp 27770 89
all 27771
imp 27772 89
imp 27773 89
all 27774
imp 27775 89
imp 27776 89
all 27777
imp 27778 89
imp 27779 89
all 27780
imp 27781 89
= 1241 337
imp 27783 89
all 27784
imp 27785 89
imp 27786 14614
imp 27787 89
= 4929 20276
imp 27789 89
all 27790
imp 27791 89
imp 27792 89
all 27793
imp 27794 89
imp 27795 14633
imp 27796 89
imp 27797 89
imp 27788 27798
imp 27799 89
imp 27800 89
imp 4664 27801
imp 27802 89
imp 27803 89
all 27804
imp 27805 89
imp 27806 89
all 27807
imp 27808 89
imp 27782 27809
imp 5102 2411
all 27811
all 27812
all 27813
all 27814
all 27815
imp 27816 5143
imp 27817 89
imp 27818 89
imp 318 27819
imp 27820 89
imp 27821 89
imp 303 27822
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
imp 27833 89
all 27834
imp 27835 89
= 329 1426
imp 27837 89
all 27838
imp 27839 89
imp 27840 5061
imp 27841 89
+ 319 2902
= 5064 27843
imp 27844 89
all 27845
imp 27846 89
imp 27847 89
all 27848
imp 27849 89
imp 27850 5082
imp 27851 89
imp 27852 89
imp 27842 27853
imp 27854 89
imp 27855 89
imp 4754 27856
imp 27857 89
imp 27858 89
all 27859
imp 27860 89
imp 27861 89
all 27862
imp 27863 89
imp 27836 27864
all 27865
imp 327 1585
all 27867
all 27868
all 27869
all 27870
all 27871
imp 27872 488
imp 27873 89
imp 27874 89
imp 318 27875
imp 27876 89
imp 27877 89
imp 303 27878
imp 27879 89
imp 27880 89
all 27881
imp 27882 89
imp 27883 89
all 27884
imp 27885 89
imp 27886 89
all 27887
imp 27888 89
imp 27889 89
all 27890
imp 27891 89
imp 4805 5223
imp 27893 89
imp 27894 89
all 27895
imp 27896 89
imp 27897 89
all 27898
imp 27899 89
imp 27892 27900
all 27901
all 27902
spec 671 319 2169
spec 27903 132 27904
spec 27866 117 27905
spec 27810 17 27906
mp 27592 27907 2169
= 452 1426
imp 27909 89
all 27910
imp 27911 89
imp 4822 89
imp 27912 27913
imp 27914 89
+ 355 2902
= 5064 27916
imp 27917 89
all 27918
imp 27919 89
imp 27920 89
all 27921
imp 27922 89
+ 348 2902
= 5073 27924
imp 27925 89
all 27926
imp 27927 89
imp 27928 89
all 27929
imp 27930 89
imp 27931 89
imp 27923 27932
imp 27933 89
imp 27934 89
imp 27915 27935
imp 27936 89
imp 27937 89
imp 4754 27938
imp 27939 89
imp 27940 89
all 27941
imp 27942 89
imp 27943 89
all 27944
= 1228 5111
imp 27946 89
all 27947
imp 27948 89
+ 5116 330
= 132 27950
imp 27951 89
all 27952
imp 27953 89
imp 27954 89
imp 27949 27955
imp 27956 89
= 1241 5126
imp 27958 89
all 27959
imp 27960 89
+ 5131 355
= 17 27962
imp 27963 89
all 27964
imp 27965 89
imp 27966 89
imp 27961 27967
imp 27968 89
imp 27969 89
imp 27957 27970
imp 27971 89
imp 27972 89
imp 27816 27973
imp 27974 89
imp 27975 89
imp 318 27976
imp 27977 89
imp 27978 89
imp 303 27979
imp 27980 89
imp 27981 89
all 27982
imp 27983 89
imp 27984 89
all 27985
imp 27986 89
imp 27987 89
all 27988
imp 27989 89
imp 27990 89
all 27991
imp 27992 89
= 321 6644
imp 27994 89
all 27995
imp 27996 89
imp 27997 1585
all 27998
all 27999
all 28000
all 28001
all 28002
s 323
* 28004 117
s 28005
= 3302 28006
imp 28007 89
all 28008
imp 28009 89
* 1 28006
+ 28011 337
= 132 28012
imp 28013 89
all 28014
imp 28015 89
imp 28016 89
imp 28010 28017
imp 28018 89
* 28004 5
s 28020
= 321 28021
imp 28022 89
all 28023
imp 28024 89
* 1 28021
+ 28026 319
= 17 28027
imp 28028 89
all 28029
imp 28030 89
imp 28031 89
imp 28025 28032
imp 28033 89
imp 28034 89
imp 28019 28035
imp 28036 89
imp 28037 89
imp 28003 28038
imp 28039 89
imp 28040 89
imp 318 28041
imp 28042 89
imp 28043 89
imp 303 28044
imp 28045 89
imp 28046 89
all 28047
imp 28048 89
imp 28049 89
all 28050
imp 28051 89
imp 28052 89
all 28053
imp 28054 89
imp 28055 89
all 28056
imp 28057 89
imp 5345 5198
imp 28059 89
= 5201 5357
imp 28061 89
all 28062
imp 28063 89
imp 28064 89
all 28065
imp 28066 89
imp 28067 5217
imp 28068 89
imp 28069 89
imp 28060 28070
imp 28071 89
imp 28072 89
imp 20075 28073
imp 28074 89
imp 28075 89
all 28076
imp 28077 89
imp 28078 89
all 28079
imp 28080 89
imp 28058 28081
= 321 6833
imp 28083 89
all 28084
imp 28085 89
imp 28086 2769
all 28087
all 28088
all 28089
all 28090
all 28091
s 2776
* 28093 117
s 28094
= 452 28095
imp 28096 89
all 28097
imp 28098 89
* 1 28095
+ 28100 348
= 132 28101
imp 28102 89
all 28103
imp 28104 89
imp 28105 89
imp 28099 28106
imp 28107 89
* 28093 5
s 28109
= 321 28110
imp 28111 89
all 28112
imp 28113 89
* 1 28110
+ 28115 319
= 17 28116
imp 28117 89
all 28118
imp 28119 89
imp 28120 89
imp 28114 28121
imp 28122 89
imp 28123 89
imp 28108 28124
imp 28125 89
imp 28126 89
imp 28092 28127
imp 28128 89
imp 28129 89
imp 318 28130
imp 28131 89
imp 28132 89
imp 303 28133
imp 28134 89
imp 28135 89
all 28136
imp 28137 89
imp 28138 89
all 28139
imp 28140 89
imp 28141 89
all 28142
imp 28143 89
imp 28144 89
all 28145
imp 28146 89
imp 20150 5315
imp 28148 89
imp 28149 89
all 28150
imp 28151 89
imp 28152 89
all 28153
imp 28154 89
imp 28147 28155
all 28156
imp 327 2973
all 28158
all 28159
all 28160
all 28161
all 28162
imp 28163 488
imp 28164 89
imp 28165 89
imp 318 28166
imp 28167 89
imp 28168 89
imp 303 28169
imp 28170 89
imp 28171 89
all 28172
imp 28173 89
imp 28174 89
all 28175
imp 28176 89
imp 28177 89
all 28178
imp 28179 89
imp 28180 89
all 28181
imp 28182 89
imp 20175 5775
imp 28184 89
imp 28185 89
all 28186
imp 28187 89
imp 28188 89
all 28189
imp 28190 89
imp 28183 28191
all 28192
all 28193
spec 671 355 2169
spec 28194 348 28195
spec 28157 117 28196
spec 28082 17 28197
mp 27993 28198 2169
imp 1819 89
imp 7099 28200
imp 28201 89
= 355 319
imp 7099 89
imp 28203 28204
imp 28205 89
= 14815 27916
imp 28207 89
all 28208
imp 28209 89
imp 28210 89
all 28211
imp 28212 89
= 14823 27924
imp 28214 89
all 28215
imp 28216 89
imp 28217 89
all 28218
imp 28219 89
imp 28220 89
imp 28213 28221
imp 28222 89
+ 337 2902
= 14815 28224
imp 28225 89
all 28226
imp 28227 89
imp 28228 89
all 28229
imp 28230 89
= 14823 5065
imp 28232 89
all 28233
imp 28234 89
imp 28235 89
all 28236
imp 28237 89
imp 28238 89
imp 28231 28239
imp 28240 89
= 1228 1426
imp 28242 89
all 28243
imp 28244 89
imp 5056 89
imp 28245 28246
imp 28247 89
= 3302 1424
imp 28249 89
all 28250
imp 28251 89
imp 5341 89
imp 28252 28253
imp 28254 89
imp 5345 6948
imp 28256 89
+ 6958 1430
= 28258 26289
imp 28259 89
all 28260
imp 28261 89
imp 28262 89
all 28263
imp 28264 89
+ 6967 1430
= 28266 5349
imp 28267 89
all 28268
imp 28269 89
imp 28270 89
all 28271
imp 28272 89
imp 28273 89
imp 28265 28274
imp 28275 89
= 28258 5357
imp 28277 89
all 28278
imp 28279 89
imp 28280 89
all 28281
imp 28282 89
= 28266 1492
imp 28284 89
all 28285
imp 28286 89
imp 28287 89
all 28288
imp 28289 89
imp 28290 89
imp 28283 28291
imp 28292 89
= 330 348
= 355 1
imp 28295 89
imp 28294 28296
imp 28297 89
imp 28293 28298
imp 28276 28299
imp 28257 28300
imp 28255 28301
= 5390 322
imp 28303 89
all 28304
imp 28305 89
imp 5582 89
imp 28306 28307
imp 28308 89
+ 1166 778
= 28310 26298
imp 28311 89
all 28312
imp 28313 89
imp 28314 89
all 28315
imp 28316 89
+ 1179 778
= 28318 5585
imp 28319 89
all 28320
imp 28321 89
imp 28322 89
all 28323
imp 28324 89
imp 28325 89
imp 28317 28326
imp 28327 89
= 28310 781
imp 28329 89
all 28330
imp 28331 89
imp 28332 89
all 28333
imp 28334 89
= 28318 790
imp 28336 89
all 28337
imp 28338 89
imp 28339 89
all 28340
imp 28341 89
imp 28342 89
imp 28335 28343
imp 28344 89
= 337 5
= 330 1
imp 28347 89
imp 28346 28348
imp 28349 89
imp 28345 28350
imp 28328 28351
imp 777 28352
imp 28309 28353
all 28354
= 5457 396
imp 28356 89
all 28357
imp 28358 89
imp 28359 5748
imp 28360 89
+ 7057 413
= 28362 26318
imp 28363 89
all 28364
imp 28365 89
imp 28366 89
all 28367
imp 28368 89
+ 7066 413
= 28370 5761
imp 28371 89
all 28372
imp 28373 89
imp 28374 89
all 28375
imp 28376 89
imp 28377 89
imp 28369 28378
imp 28379 89
= 28362 416
imp 28381 89
all 28382
imp 28383 89
imp 28384 89
all 28385
imp 28386 89
= 28370 427
imp 28388 89
all 28389
imp 28390 89
imp 28391 89
all 28392
imp 28393 89
imp 28394 89
imp 28387 28395
imp 28396 89
= 1426 5
imp 28398 1213
imp 28399 89
imp 28397 28400
imp 28380 28401
imp 407 28402
imp 28361 28403
all 28404
all 28405
+ 1458 3693
= 28407 5844
imp 28408 89
all 28409
imp 28410 89
imp 28411 89
all 28412
imp 28413 89
+ 1469 3693
= 28415 5853
imp 28416 89
all 28417
imp 28418 89
imp 28419 89
all 28420
imp 28421 89
imp 28422 89
imp 28414 28423
imp 28424 89
= 28407 3696
imp 28426 89
all 28427
imp 28428 89
imp 28429 89
all 28430
imp 28431 89
= 28415 3705
imp 28433 89
all 28434
imp 28435 89
imp 28436 89
all 28437
imp 28438 89
imp 28439 89
imp 28432 28440
imp 28441 89
imp 28442 1215
imp 28425 28443
imp 7397 28444
imp 5842 28445
all 28446
all 28447
all 28448
+ 7182 526
= 28450 21048
imp 28451 89
all 28452
imp 28453 89
imp 28454 89
all 28455
imp 28456 89
+ 7191 526
= 28458 21057
imp 28459 89
all 28460
imp 28461 89
imp 28462 89
all 28463
imp 28464 89
imp 28465 89
imp 28457 28466
imp 28467 89
= 28450 529
imp 28469 89
all 28470
imp 28471 89
imp 28472 89
all 28473
imp 28474 89
= 28458 538
imp 28476 89
all 28477
imp 28478 89
imp 28479 89
all 28480
imp 28481 89
imp 28482 89
imp 28475 28483
imp 28484 89
imp 28485 1215
imp 28468 28486
imp 524 28487
imp 7131 28488
all 28489
all 28490
all 28491
all 28492
+ 1166 1850
= 28494 21177
imp 28495 89
all 28496
imp 28497 89
imp 28498 89
all 28499
imp 28500 89
+ 1179 1850
= 28502 21186
imp 28503 89
all 28504
imp 28505 89
imp 28506 89
all 28507
imp 28508 89
imp 28509 89
imp 28501 28510
imp 28511 89
= 28494 1853
imp 28513 89
all 28514
imp 28515 89
imp 28516 89
all 28517
imp 28518 89
= 28502 1862
imp 28520 89
all 28521
imp 28522 89
imp 28523 89
all 28524
imp 28525 89
imp 28526 89
imp 28519 28527
imp 28528 89
imp 28529 1215
imp 28512 28530
imp 1849 28531
imp 7180 28532
all 28533
all 28534
all 28535
all 28536
all 28537
spec 1225 337 2169
spec 28538 117 28539
spec 28493 17 28540
spec 28449 355 28541
spec 28406 348 28542
spec 28355 319 28543
spec 28302 132 28544
mp 28248 28545 2169
mp 27915 28546 2169
mp 28241 28547 2169
+ 642 6957
+ 28549 1430
= 28550 5357
imp 28551 89
all 28552
imp 28553 89
imp 28554 89
all 28555
imp 28556 89
+ 17 408
+ 28558 1430
= 28559 1460
imp 28560 89
all 28561
imp 28562 89
imp 28563 89
all 28564
imp 28565 89
imp 28566 89
imp 28557 28567
imp 28568 89
imp 2979 6206
imp 28570 89
imp 28571 89
imp 318 28572
imp 28573 89
imp 28574 89
imp 303 28575
imp 28576 89
imp 28577 89
all 28578
imp 28579 89
imp 28580 89
all 28581
imp 28582 89
imp 28583 89
all 28584
imp 28585 89
imp 28586 89
all 28587
imp 28588 89
= 1241 2982
imp 28590 89
all 28591
imp 28592 89
+ 2987 355
= 132 28594
imp 28595 89
all 28596
imp 28597 89
imp 28598 89
imp 28593 28599
imp 28600 89
imp 28601 7287
imp 28602 89
imp 28603 89
imp 2979 28604
imp 28605 89
imp 28606 89
imp 318 28607
imp 28608 89
imp 28609 89
imp 303 28610
imp 28611 89
imp 28612 89
all 28613
imp 28614 89
imp 28615 89
all 28616
imp 28617 89
imp 28618 89
all 28619
imp 28620 89
imp 28621 89
all 28622
imp 28623 89
imp 3991 89
imp 1820 28625
imp 28626 89
imp 28624 28627
imp 28589 28628
imp 6284 6378
imp 28630 89
imp 28631 89
imp 318 28632
imp 28633 89
imp 28634 89
imp 303 28635
imp 28636 89
imp 28637 89
all 28638
imp 28639 89
imp 28640 89
all 28641
imp 28642 89
imp 28643 89
all 28644
imp 28645 89
imp 28646 89
all 28647
imp 28648 89
imp 19812 89
imp 20150 28650
imp 28649 28651
all 28652
imp 6456 6548
imp 28654 89
imp 28655 89
imp 318 28656
imp 28657 89
imp 28658 89
imp 303 28659
imp 28660 89
imp 28661 89
all 28662
imp 28663 89
imp 28664 89
all 28665
imp 28666 89
imp 28667 89
all 28668
imp 28669 89
imp 28670 89
all 28671
imp 28672 89
= 348 5
imp 28674 1213
imp 28675 89
imp 6510 28676
imp 28673 28677
all 28678
all 28679
imp 6643 6737
imp 28681 89
imp 28682 89
imp 318 28683
imp 28684 89
imp 28685 89
imp 303 28686
imp 28687 89
imp 28688 89
all 28689
imp 28690 89
imp 28691 89
all 28692
imp 28693 89
imp 28694 89
all 28695
imp 28696 89
imp 28697 89
all 28698
imp 28699 89
imp 6698 1215
imp 28700 28701
all 28702
all 28703
all 28704
spec 28705 117 2169
spec 28680 17 28706
spec 28653 5 28707
spec 28629 1 28708
mp 4706 28709 2169
mp 4754 28710 2169
mp 1214 28711 7520
intro 28712
dne 28713
subst 7517 117 5 28714 7525
+ 424 629
+ 28716 1430
= 28717 5357
imp 28718 89
all 28719
imp 28720 89
imp 28721 89
all 28722
imp 28723 89
+ 132 642
+ 28725 1430
= 28726 1460
imp 28727 89
all 28728
imp 28729 89
imp 28730 89
all 28731
imp 28732 89
imp 28733 89
imp 28724 28734
imp 28735 89
mp 1214 28711 7462
intro 28737
dne 28738
subst 6922 17 1 28739 7467
subst 28736 1 17 28740 2169
subst 28569 5 117 28715 28741
mp 28223 28548 28742
intro 28743
mp 27934 2169 2169
intro 28745
intro 28746
mp 27936 2169 28747
intro 28748
dne 28749
mp 27934 28744 28750
intro 28751
mp 27915 2169 2169
intro 28753
intro 28754
mp 27936 2169 28755
intro 28756
dne 28757
mp 27915 28752 28758
intro 28759
mp 27937 2169 2169
intro 28761
intro 28762
mp 27939 2169 28763
intro 28764
dne 28765
mp 27937 28760 28766
intro 28767
mp 4754 2169 2169
intro 28769
intro 28770
mp 27939 2169 28771
intro 28772
dne 28773
mp 4754 28768 28774
intro 28775
mp 27940 28776 2169
mp 28206 2169 28777
intro 28778
gen 28779
mp 27942 2169 28780
intro 28781
dne 28782
mp 28202 2169 28783
intro 28784
gen 28785
mp 27945 28199 28786
intro 28787
dne 28788
intro 28789
mp 27745 2169 2169
intro 28791
intro 28792
mp 27747 2169 28793
intro 28794
dne 28795
mp 27745 28790 28796
intro 28797
mp 27727 2169 2169
intro 28799
intro 28800
mp 27747 2169 28801
intro 28802
dne 28803
mp 27727 28798 28804
intro 28805
mp 27748 2169 2169
intro 28807
intro 28808
mp 27750 2169 28809
intro 28810
dne 28811
mp 27748 28806 28812
intro 28813
mp 4565 2169 2169
intro 28815
intro 28816
mp 27750 2169 28817
intro 28818
dne 28819
mp 4565 28814 28820
intro 28821
mp 27751 28822 2169
mp 1823 2169 28823
intro 28824
gen 28825
mp 27753 2169 28826
intro 28827
dne 28828
mp 7003 2169 28829
intro 28830
gen 28831
mp 27756 27908 28832
intro 28833
dne 28834
intro 28835
intro 28836
gen 28837
gen 28838
gen 28839
gen 28840
intro 28841
gen 28842
mp 27600 27724 28843
gen 28844
mp 1285 27572 28845
intro 28846
= 2192 14107
imp 28848 89
all 28849
imp 28850 89
imp 28851 89
all 28852
imp 28853 89
imp 12509 2201
imp 28854 28855
+ 355 1684
= 28857 1687
imp 28858 89
all 28859
imp 28860 89
imp 28861 89
all 28862
imp 28863 89
= 28857 1699
imp 28865 89
all 28866
imp 28867 89
imp 28868 89
all 28869
imp 28870 89
imp 2221 28871
imp 28864 28872
all 28873
spec 12644 117 12645
spec 28874 411 28875
spec 28856 5 28876
spec 14115 117 14116
mp 1177 2169 2169
intro 28879
intro 28880
mp 1190 2169 28881
intro 28882
dne 28883
mp 1177 28878 28884
mp 15077 28877 28885
mp 1199 28886 12654
mp 2190 2236 28887
mp 1145 28888 12902
mp 1162 2169 3965
intro 28890
dne 28891
mp 1156 28889 28892
mp 1211 2169 28893
= 3971 12696
imp 28895 89
all 28896
imp 28897 89
imp 28898 89
all 28899
imp 28900 89
= 3979 12803
imp 28902 89
all 28903
imp 28904 89
imp 28905 89
all 28906
imp 28907 89
imp 12802 3986
imp 28908 28909
+ 348 1684
= 28911 1687
imp 28912 89
all 28913
imp 28914 89
imp 28915 89
all 28916
imp 28917 89
= 28911 1699
imp 28919 89
all 28920
imp 28921 89
imp 28922 89
all 28923
imp 28924 89
imp 2221 28925
imp 28918 28926
all 28927
spec 12644 17 12645
spec 28928 425 28929
spec 28910 1 28930
spec 12811 17 12812
mp 1188 2169 2169
intro 28933
intro 28934
mp 1190 2169 28935
intro 28936
dne 28937
mp 1188 28932 28938
mp 28901 28931 28939
mp 1207 28940 12865
mp 3978 3996 28941
mp 1149 28942 14133
mp 1162 2169 4045
intro 28944
dne 28945
mp 1160 28943 28946
mp 1212 28894 28947
intro 28948
intro 28949
intro 28950
intro 28951
intro 28952
gen 28953
gen 28954
gen 28955
gen 28956
gen 28957
gen 28958
gen 28959
mp 1226 28847 28960
intro 28961
= 1340 1736
imp 28963 89
all 28964
imp 28965 89
imp 28966 89
all 28967
imp 28968 89
= 26558 645
imp 28970 89
all 28971
imp 28972 89
imp 28973 89
all 28974
imp 28975 89
+ 319 631
= 28977 645
imp 28978 89
all 28979
imp 28980 89
imp 28981 89
all 28982
* 330 138
+ 355 28984
= 28985 1170
imp 28986 89
all 28987
imp 28988 89
spec 7699 140 2169
* 355 140
+ 348 28991
* 355 25
+ 132 28993
= 28992 28994
spec 28987 25 2169
= 28985 1
* 355 117
+ 348 28998
+ 28999 631
+ 355 1695
+ 29001 19685
= 29002 1
+ 319 19674
+ 29004 631
* 330 117
+ 348 29006
+ 29007 19685
= 29008 1
+ 28977 19674
+ 348 19685
+ 29011 29006
= 29012 1
+ 645 19674
+ 2183 29006
= 29015 1
+ 27039 132
+ 24470 29017
* 330 140
+ 319 29019
= 1 29020
= 29020 1
+ 24470 27039
+ 132 29023
* 5 330
* 117 330
+ 29025 29026
+ 319 29027
= 29028 1
+ 132 27039
+ 24470 29030
+ 319 29026
+ 29025 29032
+ 29025 1
= 29033 29034
spec 9321 27039 9322
refl 29031
law 29037
subst 29035 29030 29017 29036 29038
+ 319 29034
+ 29025 7881
= 29040 29041
spec 7888 24470 7889
spec 29042 27039 29043
subst 29029 29031 29018 29039 29044
= 29020 7881
= 29019 1
* 355 42
* 330 1096
= 29049 1
+ 633 19674
+ 1167 29006
= 29052 1
+ 24470 19674
+ 29025 29006
= 29055 29034
= 1169 24753
spec 66 355 2169
spec 29057 17 29058
refl 29054
law 29060
subst 29056 19674 27039 29059 29061
+ 1 29006
= 29052 29063
spec 29057 1 29058
refl 29051
law 29066
subst 29064 633 24470 29065 29067
subst 29053 29054 29023 29062 29068
* 330 8
+ 1167 1169
= 29070 29071
* 337 8
+ 2191 2193
= 29073 29074
all 29075
spec 74 355 2169
spec 29076 1 29077
spec 29072 17 29078
subst 29050 29051 29023 29069 29079
= 29019 1169
= 118 13166
spec 15 17 2169
spec 29082 1 29083
refl 28993
law 29085
subst 29081 25 42 29084 29086
subst 29047 29048 29023 29080 29087
refl 28994
law 29089
subst 29046 28993 29023 29088 29090
subst 29022 29024 29018 29045 29091
subst 29021 28994 29018 29092 29090
+ 24470 132
+ 29094 27039
+ 29025 319
+ 29096 29026
= 29097 1
+ 29096 1
= 29099 29041
* 17 337
+ 29101 5
+ 29102 1
+ 29101 8
= 29103 29104
all 29105
spec 23 24470 2169
spec 29106 132 29107
spec 29100 27039 29108
subst 29098 29031 29018 29039 29109
+ 29094 19674
+ 29096 29006
= 29112 29099
refl 29111
law 29114
subst 29113 19674 27039 29059 29115
= 29015 29063
= 2183 1
+ 132 24470
spec 9321 24470 9322
= 2183 7881
refl 645
law 29122
subst 29121 633 24470 29065 29123
subst 29118 29119 29094 29120 29124
refl 29014
law 29126
subst 29117 645 29094 29125 29127
subst 29016 29111 29095 29116 29128
subst 29016 29095 29018 29110 29129
subst 29016 29018 28994 29093 29130
= 29012 29063
refl 29010
law 29133
subst 29132 28977 645 2169 29134
subst 29013 29014 28994 29131 29135
* 5 355
+ 27039 319
+ 29137 29138
= 1 29012
+ 29137 319
+ 29141 27039
* 17 330
+ 29143 348
+ 29144 29026
= 29145 1
+ 319 27039
+ 29137 29147
+ 348 29026
+ 29143 29149
+ 29143 1
= 29150 29151
spec 7969 27039 7970
refl 29148
law 29154
subst 29152 29147 29138 29153 29155
+ 29144 1
+ 29143 7885
= 29157 29158
* 117 337
+ 29160 5
+ 29161 1
+ 29160 8
= 29162 29163
all 29164
spec 23 29137 2169
spec 29165 319 29166
spec 29159 27039 29167
subst 29146 29148 29139 29156 29168
+ 29141 19674
+ 29144 29006
= 29171 29157
refl 29170
law 29173
subst 29172 19674 27039 29059 29174
= 29011 1
+ 319 29137
spec 7969 29137 7970
= 29011 7885
spec 29057 5 29058
refl 28977
law 29181
subst 29179 631 29137 29180 29182
subst 29176 29177 29141 29178 29183
subst 29132 28977 29141 29184 29134
subst 29013 29170 29142 29175 29185
subst 29013 29142 29139 29169 29186
subst 29140 29010 29139 29187 29134
+ 29138 29137
+ 29026 348
+ 29190 29143
= 29191 1
+ 27039 29141
+ 29026 29151
+ 29026 1
+ 29143 29195
= 29194 29196
* 132 337
+ 29198 8
+ 29198 1
+ 5 29200
= 29199 29201
all 29202
spec 34 27039 2169
spec 29203 29137 29204
spec 29197 319 29205
+ 27039 29177
+ 348 29143
+ 29026 29208
= 29209 29195
refl 29207
law 29211
subst 29210 29177 29141 29178 29212
+ 29190 1
+ 29026 7885
= 29214 29215
+ 29198 5
+ 29217 1
= 29218 29199
all 29219
spec 23 27039 2169
spec 29220 319 29221
spec 29216 29137 29222
subst 29192 29207 29193 29213 29223
subst 29192 29193 29139 29206 29224
+ 29138 631
+ 29190 19685
= 29227 29214
refl 29226
law 29229
subst 29228 631 29137 29180 29230
+ 1 19685
= 29008 29232
= 29007 1
= 29007 7885
refl 29004
law 29236
subst 29235 19674 27039 29059 29237
subst 29234 29147 29138 29153 29238
refl 29005
law 29240
subst 29233 29004 29138 29239 29241
subst 29009 29226 29189 29231 29242
subst 29009 29189 29139 29225 29243
subst 29009 29139 29010 29188 29244
subst 29009 29010 28994 29136 29245
= 29002 29232
refl 29000
law 29248
subst 29247 28999 29004 2169 29249
subst 29003 29005 28994 29246 29250
+ 27091 348
+ 29137 29252
= 1 29002
+ 29252 29137
+ 24792 355
+ 29256 29143
= 29257 1
+ 29137 348
+ 27091 29259
+ 24792 29151
+ 24792 1
+ 29143 29262
= 29261 29263
+ 24793 8
+ 5 24813
= 29265 29266
all 29267
spec 34 27091 2169
spec 29268 29137 29269
spec 29264 348 29270
+ 348 29137
+ 27091 29272
+ 355 29143
+ 24792 29274
= 29275 29262
spec 6019 29137 6020
refl 29273
law 29278
subst 29276 29272 29259 29277 29279
+ 29256 1
+ 24792 5953
= 29281 29282
+ 24793 5
+ 29284 1
= 29285 29265
all 29286
spec 23 27091 2169
spec 29287 348 29288
spec 29283 29137 29289
subst 29258 29273 29260 29280 29290
subst 29258 29260 29253 29271 29291
+ 29252 631
+ 29256 19685
= 29294 29281
refl 29293
law 29296
subst 29295 631 29137 29180 29297
= 29001 1
+ 348 27091
spec 6019 27091 6020
= 29001 5953
spec 29057 117 29058
refl 28999
law 29304
subst 29302 28998 27091 29303 29305
subst 29299 29300 29252 29301 29306
subst 29247 28999 29252 29307 29249
subst 29003 29293 29255 29298 29308
subst 29003 29255 29253 29292 29309
subst 29254 29000 29253 29310 29249
+ 29137 27091
+ 348 29312
+ 29143 24792
+ 355 29314
= 29315 1
+ 29137 29300
+ 355 24792
+ 29143 29318
= 29319 29151
refl 29317
law 29321
subst 29320 29300 29252 29301 29322
+ 355 29151
+ 29143 5953
= 29324 29325
spec 5960 29137 5961
spec 29326 27091 29327
subst 29316 29317 29253 29323 29328
= 28985 5953
= 28984 1
* 355 1096
* 330 1010
= 29333 1
+ 631 28998
+ 19685 1695
= 29336 1
+ 29137 28998
+ 29143 1695
= 29339 29151
refl 29338
law 29341
subst 29340 28998 27091 29303 29342
+ 1 1695
= 29336 29344
refl 29335
law 29346
subst 29345 631 29137 29180 29347
subst 29337 29338 29312 29343 29348
* 330 25
+ 19685 1169
= 29350 29351
spec 29076 5 29077
spec 29352 117 29353
subst 29334 29335 29312 29349 29354
= 28984 1169
spec 10529 5 10530
refl 28991
law 29358
subst 29356 140 1096 29357 29359
subst 29331 29332 29312 29355 29360
refl 28992
law 29362
subst 29330 28991 29312 29361 29363
subst 28997 29313 29253 29329 29364
subst 28997 29253 29000 29311 29365
subst 28997 29000 28994 29251 29366
mp 28995 28996 29367
intro 29368
mp 28989 28990 29369
intro 29370
mp 7701 2169 29371
intro 29372
gen 29373
mp 28980 2169 29374
intro 29375
dne 29376
mp 7645 2169 29377
intro 29378
gen 29379
mp 28983 2169 29380
intro 29381
dne 29382
mp 28976 2169 29383
intro 29384
gen 29385
mp 1027 2169 29386
intro 29387
dne 29388
mp 28969 2169 29389
intro 29390
gen 29391
mp 1030 2169 29392
intro 29393
dne 29394
intro 29395
intro 29396
gen 29397
gen 29398
gen 29399
gen 29400
mp 1141 28962 29401
intro 29402
= 8 117
imp 29404 89
all 29405
imp 29406 89
imp 29407 1212
imp 126 29408
spec 219 5 2169
spec 29409 1 29410
+ 5 132
= 347 29412
imp 29413 89
all 29414
imp 29415 89
imp 29416 126
imp 1135 29417
+ 5 319
= 174 29419
imp 29420 89
all 29421
imp 29422 89
imp 29423 113
imp 1358 29424
all 29425
spec 1104 17 2169
spec 29426 5 29427
spec 29418 1 29428
mp 1047 29429 2169
= 118 1096
imp 29431 89
all 29432
imp 29433 89
= 347 132
imp 29435 89
all 29436
imp 29437 89
= 133 5
imp 29439 89
all 29440
imp 29441 89
= 347 5
imp 29443 89
all 29444
imp 29445 89
imp 29442 29446
imp 29438 29447
= 329 17
imp 29449 89
all 29450
imp 29451 89
= 329 5
imp 29453 89
all 29454
imp 29455 89
imp 113 29456
imp 29452 29457
all 29458
spec 130 6 2169
spec 29459 17 29460
spec 29448 42 29461
mp 1109 29462 2169
= 25 42
spec 29432 1 2169
mp 29464 29465 29084
intro 29466
mp 29434 29463 29467
mp 1100 29430 29468
mp 113 29411 29469
= 7 1013
imp 29471 89
all 29472
imp 29473 89
= 174 29412
imp 29475 89
all 29476
imp 29477 89
imp 29478 113
imp 1128 29479
spec 29426 1 29427
spec 29480 5 29481
+ 132 1014
= 14238 29483
imp 29484 89
all 29485
imp 29486 89
imp 29487 89
all 29488
imp 29489 89
imp 1135 29490
+ 17 1339
= 29492 1736
imp 29493 89
all 29494
imp 29495 89
imp 29496 89
all 29497
imp 29498 89
imp 1358 29499
all 29500
spec 1059 17 2169
spec 29501 5 29502
spec 29491 1 29503
mp 1047 29504 2169
mp 1056 29482 29505
= 118 1013
imp 29507 89
all 29508
imp 29509 89
imp 29442 191
imp 940 29511
+ 5 17
= 347 17
imp 29514 89
all 29515
imp 29516 89
imp 113 29446
imp 29517 29518
all 29519
spec 130 198 2169
spec 29520 17 29521
spec 29512 29513 29522
mp 1113 29523 2169
= 18 29513
spec 29508 5 2169
spec 29082 5 29083
mp 29525 29526 29527
intro 29528
mp 29510 29524 29529
mp 29474 29506 29530
mp 209 29470 29531
intro 29532
intro 29533
intro 29534
gen 29535
gen 29536
gen 29537
mp 1119 29403 29538
intro 29539
= 174 17
imp 29541 89
all 29542
imp 29543 89
spec 186 5 2169
+ 1096 1
= 29546 17
imp 29547 89
all 29548
imp 29549 89
= 347 1010
imp 29551 89
all 29552
imp 29553 89
+ 1010 1
= 29555 5
imp 29556 89
all 29557
imp 29558 89
imp 29559 29446
imp 29554 29560
spec 29459 42 29460
spec 29561 5 29562
mp 1100 29563 2169
imp 191 29559
imp 1128 29565
+ 12946 1
= 29567 5
imp 29568 89
all 29569
imp 29570 89
imp 191 29571
imp 1358 29572
all 29573
spec 1094 17 2169
spec 29574 1 29575
spec 29566 5 29576
mp 1056 29577 29505
imp 126 89
imp 29579 1113
spec 678 5 2169
spec 29580 1 29581
mp 205 29582 2169
mp 676 29578 29583
mp 29550 29564 29584
mp 29544 29545 29585
intro 29586
dne 29587
intro 29588
intro 29589
gen 29590
gen 29591
gen 29592
mp 1105 29540 29593
intro 29594
= 25 173
imp 29596 89
all 29597
imp 29598 89
= 118 233
imp 29600 89
all 29601
imp 29602 89
imp 29446 126
imp 29603 29604
= 133 17
imp 29606 89
all 29607
imp 29608 89
imp 113 29442
imp 29609 29610
all 29611
spec 130 5 2169
spec 29612 6 29613
spec 29605 1 29614
spec 107 5 2169
mp 29599 29615 29616
mp 191 29617 2169
= 11965 17
imp 29619 89
all 29620
imp 29621 89
= 164 17
imp 29623 89
all 29624
imp 29625 89
= 11965 140
imp 29627 89
all 29628
imp 29629 89
+ 3957 1
= 29631 138
imp 29632 89
all 29633
imp 29634 89
= 139 5
imp 29636 89
all 29637
imp 29638 89
= 29631 5
imp 29640 89
all 29641
imp 29642 89
imp 29639 29643
imp 29635 29644
= 10115 17
imp 29646 89
all 29647
imp 29648 89
= 10115 5
imp 29650 89
all 29651
imp 29652 89
imp 113 29653
imp 29649 29654
all 29655
spec 130 1013 2169
spec 29656 25 29657
spec 29645 5 29658
= 118 117
imp 29660 89
all 29661
imp 29662 89
= 133 132
imp 29664 89
all 29665
imp 29666 89
= 7881 5
imp 29668 89
all 29669
imp 29670 89
= 29631 8101
imp 29672 89
all 29673
imp 29674 89
imp 29671 29675
imp 29667 29676
= 7881 319
imp 29678 89
all 29679
imp 29680 89
+ 13089 1
= 29682 8068
imp 29683 89
all 29684
imp 29685 89
imp 113 29686
imp 29681 29687
all 29688
= 7885 117
imp 29690 89
all 29691
imp 29692 89
+ 26394 1
= 29694 140
imp 29695 89
all 29696
imp 29697 89
imp 113 29698
imp 29693 29699
all 29700
all 29701
spec 149 17 2169
spec 29702 17 29703
spec 29689 117 29704
spec 29677 1 29705
spec 97 17 2169
mp 29663 29706 29707
= 1039 5
imp 29709 89
all 29710
imp 29711 89
= 1014 5
imp 29713 89
all 29714
imp 29715 89
imp 197 29671
imp 29716 29717
spec 967 117 2169
spec 29718 1 29719
+ 138 1014
= 1023 29721
imp 29722 89
all 29723
imp 29724 89
imp 29725 89
all 29726
imp 29727 89
imp 29728 29712
imp 29712 29728
imp 29730 89
imp 29729 29731
+ 13089 1341
= 1340 29733
imp 29734 89
all 29735
imp 29736 89
imp 29737 89
all 29738
imp 29739 89
imp 29740 29716
imp 29716 29740
imp 29742 89
imp 29741 29743
imp 29744 89
+ 117 631
+ 1069 633
= 29746 29747
imp 29748 89
all 29749
imp 29750 89
imp 29751 89
all 29752
imp 29753 89
= 1341 5
imp 29755 89
all 29756
imp 29757 89
imp 29754 29758
imp 29758 29754
imp 29760 89
imp 29759 29761
imp 29762 89
all 29763
spec 1084 117 2169
spec 29764 17 29765
spec 29745 1 29766
mp 29729 2169 2169
intro 29768
intro 29769
mp 29732 29767 29770
intro 29771
dne 29772
= 1340 1351
imp 29774 89
all 29775
imp 29776 89
imp 29777 89
all 29778
imp 29779 89
= 1 140
refl 25
law 29782
subst 29781 25 5 2169 29783
subst 29780 5 25 29784 2169
mp 29728 29773 29785
mp 29712 29720 29786
mp 197 29787 2169
mp 29442 29708 29788
mp 29630 29659 29789
= 140 1
imp 29791 29639
spec 115 25 2169
spec 29792 5 29793
mp 110 29794 2169
mp 29626 29790 29795
intro 29796
imp 29456 28625
spec 194 17 2169
spec 29798 5 29799
mp 29517 29800 2169
+ 17 0
= 2252 1
= 2252 118
subst 14176 1 0 2169 3998
refl 29802
law 29806
subst 29804 0 1 29805 29807
subst 29803 25 5 2169 29808
= 1 2252
add0 17
law 29811
subst 29810 29802 17 29812 29807
subst 3991 29802 5 29809 29813
mp 37 29801 29814
intro 29815
mp 197 29797 29816
mp 29622 2169 29817
intro 29818
gen 29819
mp 112 29618 29820
intro 29821
dne 29822
intro 29823
intro 29824
gen 29825
gen 29826
gen 29827
mp 1095 29595 29828
intro 29829
+ 0 1039
= 1048 29831
imp 29832 89
all 29833
imp 29834 89
imp 29835 89
all 29836
imp 29837 89
+ 0 1014
= 14238 29839
imp 29840 89
all 29841
imp 29842 89
imp 29843 89
all 29844
imp 29845 89
imp 29846 29712
spec 1008 17 2169
spec 29847 1 29848
+ 1069 1037
+ 2252 1039
= 29850 29851
imp 29852 89
all 29853
imp 29854 89
imp 29855 89
all 29856
imp 29857 89
+ 1013 1011
+ 29802 1014
= 29859 29860
imp 29861 89
all 29862
imp 29863 89
imp 29864 89
all 29865
imp 29866 89
= 1120 29839
imp 29868 89
all 29869
imp 29870 89
imp 29871 89
all 29872
imp 29873 89
imp 29867 29874
+ 1010 1339
+ 1013 1341
= 29876 29877
imp 29878 89
all 29879
imp 29880 89
imp 29881 89
all 29882
imp 29883 89
= 26709 1736
imp 29885 89
all 29886
imp 29887 89
imp 29888 89
all 29889
imp 29890 89
imp 29884 29891
all 29892
imp 27248 26620
all 29894
all 29895
spec 1035 17 2169
spec 29896 1 29897
spec 29893 0 29898
spec 29875 5 29899
+ 10526 1011
= 29901 1121
imp 29902 89
all 29903
imp 29904 89
imp 29905 89
all 29906
imp 29907 89
= 1 29802
refl 27462
law 29910
subst 29909 27462 5 27464 29911
refl 8
law 29913
spec 29491 8 29503
mp 1077 29915 2169
subst 29490 8 8 29914 29916
subst 29908 5 27462 29912 29917
mp 29858 29900 29918
mp 29838 29849 29919
intro 29920
mp 1078 2169 29921
= 29850 1049
imp 29923 89
all 29924
imp 29925 89
imp 29926 89
all 29927
imp 29928 89
+ 10526 1014
= 14238 29930
imp 29931 89
all 29932
imp 29933 89
imp 29934 89
all 29935
imp 29936 89
imp 29908 29937
spec 29501 8 29502
spec 29938 5 29939
+ 132 0
+ 29941 1014
= 14238 29942
imp 29943 89
all 29944
imp 29945 89
imp 29946 89
all 29947
imp 29948 89
imp 29874 29867
imp 29891 29884
all 29951
all 27249
all 29953
spec 1064 17 2169
spec 29954 1 29955
spec 29952 0 29956
spec 29950 5 29957
imp 29712 29846
spec 1067 17 2169
spec 29959 1 29960
mp 987 29961 2169
mp 29838 29958 29962
subst 29949 8 8 29914 29963
subst 29908 27462 5 27464 29964
mp 29929 29940 29965
intro 29966
mp 1079 29922 29967
intro 29968
gen 29969
gen 29970
gen 29971
mp 1085 29830 29972
intro 29973
= 1038 29831
imp 29975 89
all 29976
imp 29977 89
imp 29978 89
all 29979
imp 29980 89
+ 17 1308
= 29982 999
imp 29983 89
all 29984
imp 29985 89
spec 29979 0 2169
+ 0 70
= 27553 29988
spec 29984 1 2169
= 29982 1
= 153 1
+ 0 153
= 1 29993
= 29993 1
+ 0 26725
spec 3 26725 2169
= 29993 2
refl 29988
law 29999
subst 29998 70 26725 26772 30000
subst 29995 29996 26725 29997 30001
subst 29994 29988 26725 30002 30000
subst 29992 26725 29988 30003 26772
= 1 153
refl 70
law 30006
subst 30005 70 5 2169 30007
subst 1212 70 29988 30004 30008
= 29982 25
refl 27553
law 30011
subst 30010 1297 0 2269 30012
subst 29991 27462 5 27464 30013
subst 29991 5 29988 30009 30014
mp 29989 29990 30015
intro 30016
mp 29986 29987 30017
intro 30018
mp 29981 2169 30019
intro 30020
gen 30021
mp 963 2169 30022
intro 30023
dne 30024
intro 30025
gen 30026
gen 30027
mp 1068 29974 30028
intro 30029
+ 7961 1339
+ 10486 1341
= 30031 30032
imp 30033 89
all 30034
imp 30035 89
imp 30036 89
all 30037
imp 30038 89
+ 9803 631
+ 3957 633
= 30040 30041
imp 30042 89
all 30043
imp 30044 89
imp 30045 89
all 30046
imp 30047 89
= 27409 30032
imp 30049 89
all 30050
imp 30051 89
spec 30046 5 2169
spec 30050 1 2169
= 27409 1
+ 17 1023
+ 117 26705
= 30057 1
+ 17 1024
+ 117 26709
= 30060 1
= 1 27318
= 27318 1
subst 30063 27295 27292 27317 27322
subst 30062 1015 27292 30064 27321
= 30060 118
refl 30059
law 30067
subst 30066 1024 26782 26837 30068
subst 30061 27298 27292 27307 30069
subst 30061 27292 1015 30065 30070
= 30057 118
refl 30056
law 30073
subst 30072 1023 1024 2169 30074
subst 30058 30059 1015 30071 30075
= 1 30057
subst 30072 1023 26852 26908 30074
subst 30058 27390 27362 27395 30078
subst 30077 30056 27362 30079 30074
subst 30055 27387 27362 27408 27413
subst 30055 27362 30056 30080 30081
subst 30055 30056 1015 30076 30082
mp 1016 30054 30083
intro 30084
mp 30052 30053 30085
intro 30086
mp 30048 2169 30087
intro 30088
gen 30089
mp 1027 2169 30090
intro 30091
dne 30092
mp 30039 2169 30093
intro 30094
gen 30095
mp 1030 2169 30096
intro 30097
dne 30098
intro 30099
gen 30100
gen 30101
gen 30102
gen 30103
mp 1065 30030 30104
intro 30105
= 1120 29483
imp 30107 89
all 30108
imp 30109 89
imp 30110 89
all 30111
imp 30112 89
+ 319 1341
= 26709 30114
imp 30115 89
all 30116
imp 30117 89
imp 30118 89
all 30119
imp 30120 89
spec 30119 1 2169
= 1040 1038
spec 30108 5 2169
+ 132 26568
= 1 30125
refl 1038
law 30127
subst 30126 1038 1040 2169 30128
mp 30123 30124 30129
intro 30130
mp 30110 30122 30131
intro 30132
mp 30121 2169 30133
intro 30134
gen 30135
mp 1043 2169 30136
intro 30137
dne 30138
mp 30113 2169 30139
intro 30140
gen 30141
mp 1046 2169 30142
intro 30143
dne 30144
intro 30145
gen 30146
gen 30147
gen 30148
mp 1060 30106 30149
intro 30150
= 26705 1342
imp 30152 89
all 30153
imp 30154 89
spec 26563 5 2169
spec 30153 1 2169
= 30056 30059
+ 1 26705
+ 1 26709
= 30159 30160
= 26705 26709
imp 30161 30162
+ 1 28999
= 30164 13
= 28999 5
imp 30165 30166
all 30167
spec 46 1023 2169
spec 30168 1024 30169
spec 30163 17 30170
= 1 30060
subst 30172 30059 27292 30070 30068
subst 30063 27292 30059 30173 30064
subst 30055 1015 30059 30174 2169
= 1 27409
subst 30176 1012 27362 30081 27412
subst 30058 27362 1012 30177 30079
subst 30058 1012 30059 30175 30178
mp 30158 30171 30179
mp 1025 30157 30180
intro 30181
mp 30155 30156 30182
intro 30183
mp 26565 2169 30184
intro 30185
gen 30186
mp 1018 2169 30187
intro 30188
dne 30189
mp 1349 2169 30190
intro 30191
gen 30192
mp 1021 2169 30193
intro 30194
dne 30195
intro 30196
gen 30197
gen 30198
gen 30199
gen 30200
mp 1036 30151 30201
intro 30202
= 1039 117
imp 30204 89
all 30205
imp 30206 89
+ 117 151
= 1039 30208
imp 30209 89
all 30210
imp 30211 89
= 1039 151
imp 30213 89
all 30214
imp 30215 89
= 1014 8101
imp 30217 89
all 30218
imp 30219 89
= 1014 132
imp 30221 89
all 30222
imp 30223 89
imp 30220 30224
imp 29716 30225
= 1341 18
imp 30227 89
all 30228
imp 30229 89
= 1341 17
imp 30231 89
all 30232
imp 30233 89
imp 30230 30234
imp 29758 30235
all 30236
spec 996 117 2169
spec 30237 17 30238
spec 30226 153 30239
= 153 153
spec 30214 5 2169
refl 153
law 30243
mp 30241 30242 30244
intro 30245
mp 30216 30240 30246
= 975 998
spec 30210 1 2169
= 1037 1
= 1 30208
refl 998
law 30252
subst 30251 998 999 2169 30253
+ 0 1037
= 1 30255
= 30255 1
+ 0 9532
spec 3 9532 2169
= 30255 2
spec 16863 1 16864
refl 999
law 30262
subst 30260 975 9532 30261 30263
subst 30257 30258 9532 30259 30264
subst 30256 999 9532 30265 30263
subst 30250 9532 999 30266 30261
subst 30250 999 998 30254 30267
mp 30248 30249 30268
intro 30269
mp 30212 30247 30270
mp 30207 2169 30271
intro 30272
gen 30273
mp 1002 2169 30274
intro 30275
dne 30276
mp 979 2169 30277
intro 30278
gen 30279
mp 1005 2169 30280
intro 30281
dne 30282
intro 30283
gen 30284
gen 30285
mp 1009 30203 30286
intro 30287
= 975 29513
imp 30289 89
all 30290
imp 30291 89
= 1039 17
imp 30293 89
all 30294
imp 30295 89
= 1039 18
imp 30297 89
all 30298
imp 30299 89
imp 30300 29712
imp 30296 30301
= 1014 17
imp 30303 89
all 30304
imp 30305 89
= 1014 18
imp 30307 89
all 30308
imp 30309 89
imp 30310 29716
imp 30306 30311
all 30312
spec 991 17 2169
spec 30313 1 30314
spec 30302 5 30315
mp 987 30316 2169
spec 15 5 2169
spec 29464 1 30318
subst 29712 8 13 30319 2169
mp 30292 30317 30320
intro 30321
intro 30322
gen 30323
gen 30324
gen 30325
mp 997 30288 30326
intro 30327
= 1039 1069
imp 30329 89
all 30330
= 1014 117
imp 30332 89
all 30333
imp 30334 89
+ 10526 1
= 30336 132
imp 30337 89
all 30338
imp 30339 89
subst 6922 17 0 2169 7467
spec 92 132 2169
subst 29758 0 17 30341 30342
intro 30343
= 118 0
imp 30345 89
all 30346
imp 30347 89
spec 973 17 2169
= 11965 4883
imp 30350 89
all 30351
imp 30352 89
+ 0 5
= 8102 30354
imp 30355 89
all 30356
imp 30357 89
= 133 0
imp 30359 89
all 30360
imp 30361 89
imp 30358 30362
= 8069 18
imp 30364 89
all 30365
imp 30366 89
= 7881 17
imp 30368 89
all 30369
imp 30370 89
imp 30367 30371
all 30372
spec 171 17 2169
spec 30373 0 30374
spec 30363 117 30375
= 30336 4883
imp 30377 89
all 30378
imp 30379 89
= 11965 10526
imp 30381 89
all 30382
imp 30383 89
= 29631 8797
imp 30385 89
all 30386
imp 30387 89
+ 8797 1
= 30389 5
imp 30390 89
all 30391
imp 30392 89
imp 30393 29643
imp 30388 30394
+ 0 117
spec 29656 1069 29657
spec 30395 30396 30397
= 1013 1069
= 10486 1
imp 30400 29643
spec 115 1013 2169
spec 30401 1069 30402
= 1 10526
refl 1069
law 30405
subst 30404 1069 1013 10531 30406
mp 30399 30403 30407
mp 30384 30398 30408
= 133 4883
imp 30410 89
all 30411
imp 30412 89
= 30389 319
imp 30414 89
all 30415
imp 30416 89
imp 29671 30393
imp 30417 30418
+ 8799 1
= 30420 17
imp 30421 89
all 30422
imp 30423 89
= 30420 5
imp 30425 89
all 30426
imp 30427 89
imp 113 30428
imp 30424 30429
all 30430
spec 130 1069 2169
spec 30431 117 30432
spec 30419 30396 30433
mp 30340 30434 2169
= 117 30396
imp 2210 29671
spec 115 117 2169
spec 30437 30396 30438
= 1 4883
spec 3 117 2169
refl 30396
law 30442
subst 30440 30396 117 30441 30443
mp 30436 30439 30444
mp 30413 30435 30445
mp 30380 30409 30446
mp 30353 30376 30447
mp 30348 30349 30448
mp 4335 30344 30449
intro 30450
+ 1011 1
= 30452 132
imp 30453 89
all 30454
imp 30455 89
= 30336 1011
imp 30457 89
all 30458
imp 30459 89
= 30389 26566
imp 30461 89
all 30462
imp 30463 89
+ 26566 1
= 30465 5
imp 30466 89
all 30467
imp 30468 89
imp 30469 30393
imp 30464 30470
spec 30431 1039 30432
spec 30471 117 30472
= 1069 1039
= 10526 1
imp 30475 30393
spec 115 1069 2169
spec 30476 1039 30477
= 1 1011
refl 1039
law 30480
subst 30479 1039 1069 2169 30481
mp 30474 30478 30482
mp 30460 30473 30483
+ 26568 1
= 30485 132
imp 30486 89
all 30487
imp 30488 89
= 30452 26568
imp 30490 89
all 30491
imp 30492 89
= 30465 15098
imp 30494 89
all 30495
imp 30496 89
+ 15098 1
= 30498 5
imp 30499 89
all 30500
imp 30501 89
imp 30502 30469
imp 30497 30503
+ 28998 1
= 30505 17
imp 30506 89
all 30507
imp 30508 89
= 30505 5
imp 30510 89
all 30511
imp 30512 89
imp 113 30513
imp 30509 30514
all 30515
spec 130 1039 2169
spec 30516 1037 30517
spec 30504 117 30518
= 7885 348
imp 30520 89
all 30521
imp 30522 89
= 30465 1339
imp 30524 89
all 30525
imp 30526 89
imp 113 30527
imp 30523 30528
= 5953 355
imp 30530 89
all 30531
imp 30532 89
+ 19674 1
= 30534 631
imp 30535 89
all 30536
imp 30537 89
imp 113 30538
imp 30533 30539
all 30540
= 5957 117
imp 30542 89
all 30543
imp 30544 89
+ 19685 1
= 30546 153
imp 30547 89
all 30548
imp 30549 89
imp 113 30550
imp 30545 30551
all 30552
all 30553
spec 162 132 2169
spec 30554 132 30555
spec 30541 1 30556
spec 30529 5 30557
spec 97 132 2169
mp 29681 30558 30559
imp 29579 29407
spec 211 5 2169
spec 30561 1 30562
mp 205 30563 2169
mp 209 30560 30564
mp 30493 30519 30565
= 1037 117
= 26568 1
imp 30568 30502
spec 115 1037 2169
spec 30569 117 30570
mp 30567 30571 2169
mp 30489 30566 30572
mp 30456 30484 30573
mp 30340 30451 30574
mp 30335 2169 30575
intro 30576
= 1341 132
imp 30578 89
all 30579
imp 30580 89
spec 30579 1 2169
= 29483 10526
= 27323 8155
= 1339 132
imp 30584 30585
+ 1 19674
= 30587 13
= 19674 5
imp 30588 30589
all 30590
spec 46 1014 2169
spec 30591 117 30592
spec 30586 132 30593
= 1340 1
+ 26568 1014
+ 15098 1339
= 30597 1
* 319 25
* 348 140
= 30600 1
= 30600 1341
refl 30599
law 30603
subst 30602 25 5 2169 30604
subst 30601 1011 10526 2169 30605
= 1 30600
* 348 118
+ 15098 1341
= 30608 30609
* 355 8
+ 631 633
= 30611 30612
all 30613
spec 74 319 2169
spec 30614 17 30615
spec 30610 1 30616
subst 30607 30599 30596 30617 30604
subst 30598 30599 10526 30606 30618
= 1340 27323
= 1 15098
refl 26568
law 30622
subst 30621 26568 132 2169 30623
refl 29483
law 30625
subst 30620 132 26568 30624 30626
subst 30595 30596 10526 30619 30627
mp 30583 30594 30628
mp 30332 30582 30629
intro 30630
mp 30581 2169 30631
intro 30632
gen 30633
mp 112 2169 30634
intro 30635
dne 30636
mp 30335 2169 30637
intro 30638
mp 205 30577 30639
intro 30640
dne 30641
mp 30335 2169 30642
intro 30643
gen 30644
mp 30331 2169 30645
intro 30646
dne 30647
mp 30296 2169 30648
intro 30649
gen 30650
mp 978 2169 30651
intro 30652
dne 30653
intro 30654
intro 30655
gen 30656
gen 30657
gen 30658
mp 992 30328 30659
intro 30660
spec 219 1 2169
spec 218 0 30662
mp 972 30663 2169
spec 102 1 2169
mp 102 30664 30665
intro 30666
gen 30667
mp 974 30661 30668
intro 30669
+ 153 1
= 30671 17
imp 30672 89
all 30673
imp 30674 89
= 118 153
imp 30676 89
all 30677
imp 30678 89
= 133 151
imp 30680 89
all 30681
imp 30682 89
= 152 5
imp 30684 89
all 30685
imp 30686 89
imp 30687 29442
imp 30683 30688
imp 113 29671
imp 30371 30690
all 30691
spec 130 17 2169
spec 30692 70 30693
spec 30689 5 30694
= 133 1037
imp 30696 89
all 30697
imp 30698 89
imp 225 30699
spec 959 17 2169
spec 30700 1 30701
= 0 1
imp 30703 89
imp 30704 225
imp 102 30705
spec 215 0 2169
spec 30706 1 30707
mp 102 30708 30665
refl 0
law 30710
subst 196 0 1 2169 30711
mp 196 2169 30712
intro 30713
mp 30704 30709 30714
mp 225 30702 30715
mp 30679 30695 30716
imp 29992 30687
spec 115 70 2169
spec 30718 5 30719
mp 961 30720 2169
mp 30675 30717 30721
intro 30722
= 153 975
subst 30724 1 0 2169 30007
subst 29992 1297 0 2269 30725
subst 1212 70 0 30726 30008
mp 5333 2169 30727
intro 30728
mp 197 30723 30729
mp 122 2169 30730
intro 30731
gen 30732
mp 963 2169 30733
intro 30734
dne 30735
intro 30736
intro 30737
gen 30738
gen 30739
mp 968 30670 30740
intro 30741
+ 1309 1
= 30743 69
imp 30744 89
all 30745
imp 30746 89
= 25 1309
imp 30748 89
all 30749
imp 30750 89
= 118 1296
imp 30752 89
all 30753
imp 30754 89
+ 1296 1
= 30756 5
imp 30757 89
all 30758
imp 30759 89
imp 30760 126
imp 30755 30761
spec 29612 27454 29613
spec 30762 59 30763
= 5 27454
imp 1212 126
spec 115 5 2169
spec 30766 27454 30767
= 1 1309
refl 27454
law 30770
subst 30769 27454 5 27489 30771
mp 30765 30768 30772
mp 30751 30764 30773
= 25 17
imp 30775 89
all 30776
imp 30777 89
= 30756 153
imp 30779 89
all 30780
imp 30781 89
imp 225 30782
imp 29663 30783
= 152 1037
imp 30785 89
all 30786
imp 30787 89
imp 113 30788
imp 29667 30789
all 30790
= 7881 117
imp 30792 89
all 30793
imp 30794 89
= 30485 153
imp 30796 89
all 30797
imp 30798 89
imp 113 30799
imp 30795 30800
all 30801
all 30802
spec 162 5 2169
spec 30803 5 30804
spec 30791 51 30805
spec 30784 1 30806
spec 97 5 2169
mp 30778 30807 30808
mp 225 30809 2169
mp 30747 30774 30810
intro 30811
gen 30812
gen 30813
mp 960 30742 30814
intro 30815
= 117 198
imp 30817 89
all 30818
= 221 117
imp 30820 89
all 30821
imp 30822 89
spec 226 17 2169
= 0 17
imp 30825 89
= 2 117
imp 30827 89
all 30828
imp 30829 89
spec 30706 17 30707
spec 102 17 2169
mp 30830 30831 30832
subst 196 0 17 2169 30711
mp 4335 2169 30834
intro 30835
mp 30826 30833 30836
mp 30823 30824 30837
= 347 319
imp 30839 89
all 30840
imp 30841 89
= 174 319
imp 30843 89
all 30844
imp 30845 89
imp 30846 89
imp 30842 30847
imp 30848 89
imp 876 1879
all 30850
all 30851
all 30852
all 30853
all 30854
imp 30855 916
imp 30856 89
imp 30857 89
imp 318 30858
imp 30859 89
imp 30860 89
imp 303 30861
imp 30862 89
imp 30863 89
all 30864
imp 30865 89
imp 30866 89
all 30867
imp 30868 89
imp 30869 89
all 30870
imp 30871 89
imp 30872 89
all 30873
imp 30874 89
imp 1145 89
imp 1796 30876
imp 30877 89
= 14446 1170
imp 30879 89
all 30880
imp 30881 89
imp 30882 89
all 30883
imp 30884 89
imp 30885 89
imp 14445 30886
imp 30887 89
imp 30888 89
imp 30878 30889
imp 30890 89
imp 30891 89
imp 30875 30892
imp 30893 89
imp 30894 89
all 30895
imp 30896 89
imp 30897 89
all 30898
= 321 1983
imp 30900 89
all 30901
imp 30902 89
imp 30903 14332
all 30904
all 30905
all 30906
all 30907
all 30908
* 365 117
s 30910
= 1241 30911
imp 30912 89
all 30913
imp 30914 89
* 1 30911
+ 30916 355
= 132 30917
imp 30918 89
all 30919
imp 30920 89
imp 30921 89
imp 30915 30922
imp 30923 89
* 365 5
s 30925
= 452 30926
imp 30927 89
all 30928
imp 30929 89
* 1 30926
+ 30931 348
= 17 30932
imp 30933 89
all 30934
imp 30935 89
imp 30936 89
imp 30930 30937
imp 30938 89
imp 30939 89
imp 30924 30940
imp 30941 89
imp 30942 89
imp 30909 30943
imp 30944 89
imp 30945 89
imp 318 30946
imp 30947 89
imp 30948 89
imp 303 30949
imp 30950 89
imp 30951 89
all 30952
imp 30953 89
imp 30954 89
all 30955
imp 30956 89
imp 30957 89
all 30958
imp 30959 89
imp 30960 89
all 30961
imp 30962 89
= 321 2418
imp 30964 89
all 30965
imp 30966 89
imp 30967 555
all 30968
all 30969
all 30970
all 30971
all 30972
s 451
* 30974 117
s 30975
= 1228 30976
imp 30977 89
all 30978
imp 30979 89
* 1 30976
+ 30981 330
= 132 30982
imp 30983 89
all 30984
imp 30985 89
imp 30986 89
imp 30980 30987
imp 30988 89
* 30974 5
s 30990
= 321 30991
imp 30992 89
all 30993
imp 30994 89
* 1 30991
+ 30996 319
= 17 30997
imp 30998 89
all 30999
imp 31000 89
imp 31001 89
imp 30995 31002
imp 31003 89
imp 31004 89
imp 30989 31005
imp 31006 89
imp 31007 89
imp 30973 31008
imp 31009 89
imp 31010 89
imp 318 31011
imp 31012 89
imp 31013 89
imp 303 31014
imp 31015 89
imp 31016 89
all 31017
imp 31018 89
imp 31019 89
all 31020
imp 31021 89
imp 31022 89
all 31023
imp 31024 89
imp 31025 89
all 31026
imp 31027 89
imp 7015 2411
all 31029
all 31030
all 31031
all 31032
all 31033
* 1227 117
s 31035
= 452 31036
imp 31037 89
all 31038
imp 31039 89
* 1 31036
+ 31041 348
= 132 31042
imp 31043 89
all 31044
imp 31045 89
imp 31046 89
imp 31040 31047
imp 31048 89
* 1227 5
s 31050
= 321 31051
imp 31052 89
all 31053
imp 31054 89
* 1 31051
+ 31056 319
= 17 31057
imp 31058 89
all 31059
imp 31060 89
imp 31061 89
imp 31055 31062
imp 31063 89
imp 31064 89
imp 31049 31065
imp 31066 89
imp 31067 89
imp 31034 31068
imp 31069 89
imp 31070 89
imp 318 31071
imp 31072 89
imp 31073 89
imp 303 31074
imp 31075 89
imp 31076 89
all 31077
imp 31078 89
imp 31079 89
all 31080
imp 31081 89
imp 31082 89
all 31083
imp 31084 89
imp 31085 89
all 31086
imp 31087 89
imp 12924 14524
imp 31089 89
imp 27735 14543
imp 31091 89
imp 31092 89
imp 31090 31093
imp 31094 89
imp 31095 89
imp 31088 31096
imp 31097 89
imp 31098 89
all 31099
imp 31100 89
imp 31101 89
all 31102
imp 31103 89
imp 31028 31104
imp 327 2411
all 31106
all 31107
all 31108
all 31109
all 31110
imp 31111 488
imp 31112 89
imp 31113 89
imp 318 31114
imp 31115 89
imp 31116 89
imp 303 31117
imp 31118 89
imp 31119 89
all 31120
imp 31121 89
imp 31122 89
all 31123
imp 31124 89
imp 31125 89
all 31126
imp 31127 89
imp 31128 89
all 31129
imp 31130 89
imp 512 2769
all 31132
all 31133
all 31134
all 31135
all 31136
imp 31137 596
imp 31138 89
imp 31139 89
imp 318 31140
imp 31141 89
imp 31142 89
imp 303 31143
imp 31144 89
imp 31145 89
all 31146
imp 31147 89
imp 31148 89
all 31149
imp 31150 89
imp 31151 89
all 31152
imp 31153 89
imp 31154 89
all 31155
imp 31156 89
imp 31157 27856
imp 31158 89
imp 31159 89
all 31160
imp 31161 89
imp 31162 89
all 31163
imp 31164 89
imp 31131 31165
all 31166
all 31167
spec 671 132 2169
spec 31168 1 31169
spec 14649 17 31170
spec 31105 5 31171
imp 4822 555
all 31173
all 31174
all 31175
all 31176
all 31177
= 1228 4830
imp 31179 89
all 31180
imp 31181 89
+ 4835 330
= 132 31183
imp 31184 89
all 31185
imp 31186 89
imp 31187 89
imp 31182 31188
imp 31189 89
= 1241 4845
imp 31191 89
all 31192
imp 31193 89
+ 4850 355
= 17 31195
imp 31196 89
all 31197
imp 31198 89
imp 31199 89
imp 31194 31200
imp 31201 89
imp 31202 89
imp 31190 31203
imp 31204 89
imp 31205 89
imp 31178 31206
imp 31207 89
imp 31208 89
imp 318 31209
imp 31210 89
imp 31211 89
imp 303 31212
imp 31213 89
imp 31214 89
all 31215
imp 31216 89
imp 31217 89
all 31218
imp 31219 89
imp 31220 89
all 31221
imp 31222 89
imp 31223 89
all 31224
imp 31225 89
subst 31226 117 198 2169 2169
mp 30963 31172 31227
mp 30891 2169 2169
intro 31229
intro 31230
mp 30893 2169 31231
intro 31232
dne 31233
mp 30878 2169 2169
intro 31235
intro 31236
mp 30890 31234 31237
intro 31238
dne 31239
mp 30878 2169 31240
intro 31241
gen 31242
mp 30896 2169 31243
intro 31244
dne 31245
mp 627 2169 31246
intro 31247
gen 31248
mp 30899 31228 31249
intro 31250
dne 31251
mp 30849 2169 31252
intro 31253
gen 31254
mp 30819 30838 31255
intro 31256
dne 31257
mp 947 2169 31258
intro 31259
= 7 319
imp 31261 89
all 31262
imp 31263 89
imp 31264 89
imp 30842 31265
imp 31266 89
imp 14268 841
imp 31268 89
imp 31269 89
imp 318 31270
imp 31271 89
imp 31272 89
imp 303 31273
imp 31274 89
imp 31275 89
all 31276
imp 31277 89
imp 31278 89
all 31279
imp 31280 89
imp 31281 89
all 31282
imp 31283 89
imp 31284 89
all 31285
imp 31286 89
imp 14338 14283
imp 31288 89
imp 31289 89
imp 318 31290
imp 31291 89
imp 31292 89
imp 303 31293
imp 31294 89
imp 31295 89
all 31296
imp 31297 89
imp 31298 89
all 31299
imp 31300 89
imp 31301 89
all 31302
imp 31303 89
imp 31304 89
all 31305
imp 31306 89
imp 31307 14305
imp 4210 841
imp 31309 89
imp 31310 89
imp 318 31311
imp 31312 89
imp 31313 89
imp 303 31314
imp 31315 89
imp 31316 89
all 31317
imp 31318 89
imp 31319 89
all 31320
imp 31321 89
imp 31322 89
all 31323
imp 31324 89
imp 31325 89
all 31326
imp 31327 89
imp 31328 864
all 31329
spec 867 117 2169
spec 31330 5 31331
spec 31308 1 31332
imp 4822 14332
all 31334
all 31335
all 31336
all 31337
all 31338
imp 31339 20222
imp 31340 89
imp 31341 89
imp 318 31342
imp 31343 89
imp 31344 89
imp 303 31345
imp 31346 89
imp 31347 89
all 31348
imp 31349 89
imp 31350 89
all 31351
imp 31352 89
imp 31353 89
all 31354
imp 31355 89
imp 31356 89
all 31357
imp 31358 89
subst 31359 17 0 2169 2169
mp 31287 31333 31360
mp 863 31361 14179
intro 31362
dne 31363
subst 14176 1 0 31364 3998
= 221 319
imp 31366 89
all 31367
imp 31368 89
imp 31369 89
imp 31264 31370
imp 31371 89
mp 863 31361 14198
intro 31373
dne 31374
subst 4422 5 51 31375 2238
= 221 132
imp 31377 89
all 31378
imp 31379 89
mp 872 2169 2169
= 221 287
imp 31382 89
all 31383
imp 31384 89
= 288 5
imp 31386 89
all 31387
imp 31388 89
imp 31389 225
imp 31385 31390
= 221 17
imp 31392 89
all 31393
imp 31394 89
imp 113 225
imp 31395 31396
all 31397
spec 130 51 2169
spec 31398 287 31399
spec 31391 117 31400
spec 107 51 2169
mp 31385 31401 31402
mp 872 31403 2169
mp 31380 31381 31404
intro 31405
subst 31372 51 5 31376 31406
subst 31267 0 1 31365 31407
mp 947 2169 31408
intro 31409
mp 4336 31260 31410
intro 31411
dne 31412
intro 31413
intro 31414
gen 31415
gen 31416
gen 31417
gen 31418
mp 953 30816 31419
intro 31420
s 9655
= 1241 31422
imp 31423 89
all 31424
imp 31425 89
* 1 31422
+ 31427 355
= 319 31428
imp 31429 89
all 31430
imp 31431 89
imp 31432 89
imp 31426 31433
imp 31434 89
= 7 31422
imp 31436 89
all 31437
imp 31438 89
+ 31427 5
= 319 31440
imp 31441 89
all 31442
imp 31443 89
imp 31444 89
imp 31439 31445
imp 31446 89
imp 31447 7658
imp 31435 31448
s 9658
= 174 31450
imp 31451 89
all 31452
imp 31453 89
* 1 31450
+ 31455 17
= 348 31456
imp 31457 89
all 31458
imp 31459 89
imp 31460 89
imp 31454 31461
imp 31462 89
= 7 31450
imp 31464 89
all 31465
imp 31466 89
+ 31455 5
= 348 31468
imp 31469 89
all 31470
imp 31471 89
imp 31472 89
imp 31467 31473
imp 31474 89
imp 31475 109
imp 31463 31476
all 31477
* 233 348
s 31479
= 174 31480
imp 31481 89
all 31482
imp 31483 89
* 1 31480
+ 31485 17
= 355 31486
imp 31487 89
all 31488
imp 31489 89
imp 31490 89
imp 31484 31491
imp 31492 89
= 7 31480
imp 31494 89
all 31495
imp 31496 89
+ 31485 5
= 355 31498
imp 31499 89
all 31500
imp 31501 89
imp 31502 89
imp 31497 31503
imp 31504 89
imp 31505 109
imp 31493 31506
all 31507
all 31508
= 330 736
imp 31510 89
all 31511
imp 31512 89
imp 31513 89
imp 734 31514
imp 31515 89
= 330 748
imp 31517 89
all 31518
imp 31519 89
imp 31520 89
imp 747 31521
imp 31522 89
imp 31523 109
imp 31516 31524
all 31525
all 31526
all 31527
spec 761 117 2169
spec 31528 17 31529
spec 31509 0 31530
spec 31478 319 31531
spec 31449 51 31532
mp 825 31533 2169
mp 303 31534 2169
mp 6052 2169 31535
s 9409
= 452 31537
imp 31538 89
all 31539
imp 31540 89
* 1 31537
+ 31542 348
= 117 31543
imp 31544 89
all 31545
imp 31546 89
imp 31547 89
imp 31541 31548
imp 31549 89
= 7 31537
imp 31551 89
all 31552
imp 31553 89
+ 31542 5
= 117 31555
imp 31556 89
all 31557
imp 31558 89
imp 31559 89
imp 31554 31560
imp 31561 89
imp 31562 12925
imp 31550 31563
= 174 290
imp 31565 89
all 31566
imp 31567 89
+ 295 17
= 132 31569
imp 31570 89
all 31571
imp 31572 89
imp 31573 89
imp 31568 31574
imp 31575 89
= 7 290
imp 31577 89
all 31578
imp 31579 89
+ 295 5
= 132 31581
imp 31582 89
all 31583
imp 31584 89
imp 31585 89
imp 31580 31586
imp 31587 89
imp 31588 109
imp 31576 31589
all 31590
= 348 736
imp 31592 89
all 31593
imp 31594 89
imp 31595 89
imp 734 31596
imp 31597 89
= 348 748
imp 31599 89
all 31600
imp 31601 89
imp 31602 89
imp 747 31603
imp 31604 89
imp 31605 109
imp 31598 31606
all 31607
all 31608
all 31609
spec 761 5 2169
spec 31610 1 31611
spec 759 0 31612
spec 31591 132 31613
spec 31564 0 31614
mp 837 31615 2169
mp 318 31616 2169
mp 6053 31536 31617
intro 31618
intro 31619
mp 837 2169 2169
intro 31621
intro 31622
mp 839 2169 31623
intro 31624
dne 31625
mp 837 31620 31626
intro 31627
mp 825 2169 2169
intro 31629
intro 31630
mp 839 2169 31631
intro 31632
dne 31633
mp 825 31628 31634
intro 31635
mp 840 2169 2169
intro 31637
intro 31638
mp 842 2169 31639
intro 31640
dne 31641
mp 840 31636 31642
intro 31643
mp 813 2169 2169
intro 31645
intro 31646
mp 842 2169 31647
intro 31648
dne 31649
mp 813 31644 31650
intro 31651
mp 843 2169 2169
intro 31653
intro 31654
mp 845 2169 31655
intro 31656
dne 31657
mp 843 31652 31658
intro 31659
mp 318 2169 2169
intro 31661
intro 31662
mp 845 2169 31663
intro 31664
dne 31665
mp 318 31660 31666
intro 31667
mp 846 2169 2169
intro 31669
intro 31670
mp 848 2169 31671
intro 31672
dne 31673
mp 846 31668 31674
intro 31675
mp 303 2169 2169
intro 31677
intro 31678
mp 848 2169 31679
intro 31680
dne 31681
mp 303 31676 31682
intro 31683
mp 849 31684 2169
mp 6056 2169 31685
intro 31686
gen 31687
mp 851 2169 31688
intro 31689
dne 31690
mp 6051 2169 31691
intro 31692
gen 31693
mp 854 2169 31694
intro 31695
dne 31696
mp 5337 2169 31697
intro 31698
gen 31699
mp 857 2169 31700
intro 31701
dne 31702
mp 5336 2169 31703
intro 31704
gen 31705
mp 860 2169 31706
intro 31707
dne 31708
intro 31709
gen 31710
gen 31711
gen 31712
mp 868 31421 31713
intro 31714
* 730 1
+ 31716 5
= 31717 319
imp 31718 89
all 31719
imp 31720 89
imp 31721 89
imp 747 31722
imp 31723 89
+ 31716 17
= 31725 319
imp 31726 89
all 31727
imp 31728 89
imp 31729 89
imp 734 31730
imp 31731 89
* 328 319
s 31733
= 347 31734
imp 31735 89
all 31736
imp 31737 89
* 31734 1
+ 31739 117
= 31740 348
imp 31741 89
all 31742
imp 31743 89
imp 31744 89
imp 31738 31745
imp 31746 89
= 7 31734
imp 31748 89
all 31749
imp 31750 89
+ 31739 5
= 31752 348
imp 31753 89
all 31754
imp 31755 89
imp 31756 89
imp 31751 31757
imp 31758 89
imp 31759 1212
imp 31747 31760
= 174 350
imp 31762 89
all 31763
imp 31764 89
* 350 1
+ 31766 17
= 31767 355
imp 31768 89
all 31769
imp 31770 89
imp 31771 89
imp 31765 31772
imp 31773 89
= 7 350
imp 31775 89
all 31776
imp 31777 89
+ 31766 5
= 31779 355
imp 31780 89
all 31781
imp 31782 89
imp 31783 89
imp 31778 31784
imp 31785 89
imp 31786 109
imp 31774 31787
all 31788
= 703 330
imp 31790 89
all 31791
imp 31792 89
imp 31793 89
imp 702 31794
imp 31795 89
= 239 330
imp 31797 89
all 31798
imp 31799 89
imp 31800 89
imp 237 31801
imp 31802 89
imp 31803 109
imp 31796 31804
all 31805
all 31806
spec 722 132 2169
spec 31807 252 31808
spec 31789 5 31809
spec 31761 1 31810
* 1 31734
+ 31812 5
= 348 31813
imp 31814 89
all 31815
imp 31816 89
imp 31817 89
imp 31751 31818
imp 31819 89
imp 31820 31759
* 173 348
s 31822
= 7 31823
imp 31824 89
all 31825
imp 31826 89
* 1 31823
+ 31828 5
= 355 31829
imp 31830 89
all 31831
imp 31832 89
imp 31833 89
imp 31827 31834
imp 31835 89
* 31823 1
+ 31837 5
= 31838 355
imp 31839 89
all 31840
imp 31841 89
imp 31842 89
imp 31827 31843
imp 31844 89
imp 31836 31845
all 31846
= 330 268
imp 31848 89
all 31849
imp 31850 89
imp 31851 89
imp 257 31852
imp 31853 89
= 259 330
imp 31855 89
all 31856
imp 31857 89
imp 31858 89
imp 257 31859
imp 31860 89
imp 31854 31861
all 31862
all 31863
spec 727 132 2169
spec 31864 117 31865
spec 31847 17 31866
spec 31821 5 31867
mp 743 31868 2169
mp 31732 31811 31869
spec 31821 1 31867
mp 755 31871 2169
mp 31724 31870 31872
intro 31873
intro 31874
gen 31875
gen 31876
gen 31877
gen 31878
gen 31879
mp 762 31715 31880
intro 31881
mp 257 2169 2169
intro 31883
intro 31884
mp 274 2169 31885
intro 31886
dne 31887
mp 257 2169 31888
mp 272 2169 2169
intro 31890
intro 31891
mp 274 2169 31892
intro 31893
dne 31894
spec 31727 1 2169
* 730 5
+ 31897 17
= 31898 1
= 1 319
refl 132
law 31901
subst 31900 132 268 2169 31902
= 31898 42
= 31716 735
spec 66 253 2169
spec 31905 1 31906
refl 259
law 31908
subst 31904 258 267 31907 31909
subst 31899 268 132 31903 31910
mp 260 31896 31911
intro 31912
mp 31729 2169 31913
intro 31914
gen 31915
mp 271 31895 31916
intro 31917
dne 31918
mp 263 31889 31919
intro 31920
intro 31921
gen 31922
gen 31923
gen 31924
gen 31925
mp 728 31882 31926
intro 31927
imp 689 89
all 31929
= 117 17
+ 684 17
= 685 31932
= 8155 13166
= 132 117
imp 31934 31935
= 9320 13
imp 31937 19810
all 31938
spec 46 117 2169
spec 31939 17 31940
spec 31936 684 31941
* 320 17
+ 31943 132
= 31944 1
* 320 1
+ 31946 117
+ 31943 117
= 31947 31948
= 347 320
imp 31950 89
all 31951
imp 31952 89
= 329 451
imp 31954 89
all 31955
imp 31956 89
+ 4844 117
= 31958 348
+ 31946 132
= 31960 348
imp 31961 209
imp 31959 31962
imp 31957 31963
= 321 453
imp 31965 89
all 31966
imp 31967 89
* 451 5
+ 31969 132
= 31970 355
* 451 1
+ 31972 319
= 31973 355
imp 31974 209
imp 31971 31975
imp 31968 31976
all 31977
= 452 1227
imp 31979 89
all 31980
imp 31981 89
+ 898 319
= 31983 330
* 453 1
+ 31985 17
= 31986 330
imp 31987 209
imp 31984 31988
imp 31982 31989
all 31990
all 31991
= 329 562
imp 31993 89
all 31994
imp 31995 89
+ 31050 117
= 31997 337
* 1227 1
+ 31999 17
= 32000 337
imp 32001 209
imp 31998 32002
imp 31996 32003
all 32004
all 32005
all 32006
= 685 1426
= 688 1426
imp 32009 209
imp 32008 32010
imp 683 32011
all 32012
all 32013
all 32014
all 32015
spec 697 319 2169
spec 32016 132 32017
spec 32007 17 32018
spec 31992 117 32019
spec 31978 1 32020
spec 31964 5 32021
mp 31953 32022 2169
mp 689 32023 2169
mp 686 32024 2169
mp 113 29411 32025
= 321 451
imp 32027 89
all 32028
imp 32029 89
= 31944 348
= 31947 348
imp 32032 29407
imp 32031 32033
imp 32030 32034
= 452 453
imp 32036 89
all 32037
imp 32038 89
+ 31969 319
= 32040 355
+ 31972 132
= 32042 355
imp 32043 209
imp 32041 32044
imp 32039 32045
all 32046
= 1241 1227
imp 32048 89
all 32049
imp 32050 89
+ 898 348
= 32052 330
imp 32053 31988
imp 32051 32054
all 32055
all 32056
spec 32007 117 32018
spec 32057 17 32058
spec 32047 5 32059
spec 32035 1 32060
mp 683 32061 2169
mp 686 32062 2169
mp 689 32063 2169
mp 209 32026 32064
subst 4422 5 1 32065 2238
subst 14176 1 5 32066 3998
refl 31932
law 32068
subst 31949 5 1 32067 32069
= 1 31958
refl 688
law 32072
subst 32071 688 319 2169 32073
subst 7658 688 31932 32070 32074
subst 31945 319 31932 32075 2169
mp 31933 31942 32076
mp 31931 2169 32077
intro 32078
gen 32079
mp 31930 2169 32080
intro 32081
dne 32082
mp 37 2169 32083
intro 32084
gen 32085
mp 706 2169 32086
intro 32087
dne 32088
intro 32089
mp 714 2169 2169
intro 32091
intro 32092
mp 716 2169 32093
intro 32094
dne 32095
mp 714 32090 32096
intro 32097
mp 237 2169 2169
intro 32099
intro 32100
mp 716 2169 32101
intro 32102
dne 32103
mp 237 32098 32104
intro 32105
mp 717 32106 2169
intro 32107
mp 707 2169 2169
intro 32109
intro 32110
mp 709 2169 32111
intro 32112
dne 32113
mp 707 32108 32114
intro 32115
mp 702 2169 2169
intro 32117
intro 32118
mp 709 2169 32119
intro 32120
dne 32121
mp 702 32116 32122
intro 32123
mp 710 32124 2169
intro 32125
intro 32126
gen 32127
gen 32128
gen 32129
gen 32130
mp 723 31928 32131
intro 32132
s 31944
+ 32134 1
= 32135 31944
imp 32136 89
all 32137
imp 32138 89
spec 186 685 2169
+ 31958 1
= 32141 31944
imp 32142 89
all 32143
imp 32144 89
= 32135 31958
imp 32146 89
all 32147
imp 32148 89
* 451 117
+ 32150 319
s 32151
+ 32152 1
* 451 17
+ 32154 132
= 32153 32155
imp 32156 89
all 32157
imp 32158 89
+ 32155 1
= 32160 5
imp 32161 89
all 32162
imp 32163 89
= 32153 5
imp 32165 89
all 32166
imp 32167 89
imp 32164 32168
imp 32159 32169
* 453 132
+ 32171 348
s 32172
+ 32173 1
= 32174 17
imp 32175 89
all 32176
imp 32177 89
= 32174 5
imp 32179 89
all 32180
imp 32181 89
imp 113 32182
imp 32178 32183
all 32184
s 685
spec 130 32186 2169
spec 32185 688 32187
spec 32170 685 32188
+ 31943 320
+ 32190 1
= 32191 31958
imp 32192 89
all 32193
imp 32194 89
= 32135 32190
imp 32196 89
all 32197
imp 32198 89
+ 32150 451
= 32153 32200
imp 32201 89
all 32202
imp 32203 89
+ 32200 1
= 32205 5
imp 32206 89
all 32207
imp 32208 89
imp 32209 32168
imp 32204 32210
+ 684 328
spec 32185 32212 32187
spec 32211 688 32213
+ 31943 328
+ 32215 1
= 32216 32190
imp 32217 89
all 32218
imp 32219 89
= 32135 32215
imp 32221 89
all 32222
imp 32223 89
+ 32150 320
= 32153 32225
imp 32226 89
all 32227
imp 32228 89
+ 32225 1
= 32230 5
imp 32231 89
all 32232
imp 32233 89
imp 32234 32168
imp 32229 32235
+ 684 233
spec 32185 32237 32187
spec 32236 32212 32238
= 32186 32237
= 32134 1
imp 32241 32168
spec 115 32186 2169
spec 32242 32237 32243
= 1 32215
addS 684 117
law 32246
refl 32237
law 32248
subst 32245 32237 32186 32247 32249
mp 32240 32244 32250
mp 32224 32239 32251
+ 31943 1
= 32253 31943
imp 32254 89
all 32255
imp 32256 89
+ 32150 1
= 32258 32150
imp 32259 89
all 32260
imp 32261 89
= 321 5
imp 32263 89
all 32264
imp 32265 89
+ 32150 5
= 32230 32267
imp 32268 89
all 32269
imp 32270 89
imp 32266 32271
imp 32262 32272
+ 32171 1
= 32274 32171
imp 32275 89
all 32276
imp 32277 89
+ 32171 17
+ 32279 1
+ 32171 5
= 32280 32281
imp 32282 89
all 32283
imp 32284 89
imp 113 32285
imp 32278 32286
all 32287
* 1227 319
+ 32289 1
= 32290 117
imp 32291 89
all 32292
imp 32293 89
+ 32289 17
+ 32295 1
= 32296 140
imp 32297 89
all 32298
imp 32299 89
imp 113 32300
imp 32294 32301
all 32302
all 32303
spec 149 684 2169
spec 32304 684 32305
spec 32288 233 32306
spec 32273 328 32307
spec 97 684 2169
mp 32257 32308 32309
mp 683 32310 2169
mp 32220 32252 32311
mp 32199 32214 32312
+ 4844 1
= 32314 31958
imp 32315 89
all 32316
imp 32317 89
= 32191 4844
imp 32319 89
all 32320
imp 32321 89
= 32205 32154
imp 32323 89
all 32324
imp 32325 89
+ 32154 1
= 32327 5
imp 32328 89
all 32329
imp 32330 89
imp 32331 32209
imp 32326 32332
+ 32171 453
+ 32334 1
= 32335 17
imp 32336 89
all 32337
imp 32338 89
= 32335 5
imp 32340 89
all 32341
imp 32342 89
imp 113 32343
imp 32339 32344
all 32345
spec 130 32212 2169
spec 32346 687 32347
spec 32333 688 32348
* 320 173
+ 32350 1
= 32351 4844
imp 32352 89
all 32353
imp 32354 89
= 32191 32350
imp 32356 89
all 32357
imp 32358 89
* 451 233
= 32205 32360
imp 32361 89
all 32362
imp 32363 89
+ 32360 1
= 32365 5
imp 32366 89
all 32367
imp 32368 89
imp 32369 32209
imp 32364 32370
* 328 6
spec 32346 32372 32347
spec 32371 687 32373
= 32212 32372
= 32190 1
imp 32376 32209
spec 115 32212 2169
spec 32377 32372 32378
= 1 32350
mulS 328 5
law 32381
refl 32372
law 32383
subst 32380 32372 32212 32382 32384
mp 32375 32379 32385
mp 32359 32374 32386
= 321 320
imp 32388 89
all 32389
imp 32390 89
= 452 451
imp 32392 89
all 32393
imp 32394 89
= 32365 31969
imp 32396 89
all 32397
imp 32398 89
imp 29446 32399
imp 32395 32400
= 1241 453
imp 32402 89
all 32403
imp 32404 89
* 453 17
+ 32406 1
= 32407 898
imp 32408 89
all 32409
imp 32410 89
imp 113 32411
imp 32405 32412
all 32413
= 1228 117
imp 32415 89
all 32416
imp 32417 89
* 1227 17
+ 32419 1
= 32420 153
imp 32421 89
all 32422
imp 32423 89
imp 113 32424
imp 32418 32425
all 32426
all 32427
spec 162 328 2169
spec 32428 328 32429
spec 32414 6 32430
spec 32401 1 32431
spec 97 328 2169
mp 32391 32432 32433
mp 191 32434 2169
mp 32355 32387 32435
mp 32322 32349 32436
= 688 688
spec 32316 17 2169
mp 32438 32439 32073
intro 32440
mp 32318 32437 32441
mp 32195 32313 32442
mp 32149 32189 32443
= 688 685
= 31958 1
imp 32446 32164
spec 115 688 2169
spec 32447 685 32448
= 1 31944
refl 685
law 32451
subst 32450 685 319 2169 32452
subst 32446 319 685 32453 2169
mp 32445 32449 32454
mp 32145 32444 32455
mp 32139 32140 32456
intro 32457
imp 209 89
spec 678 1 2169
spec 677 5 32460
mp 32459 32461 2169
mp 191 32458 32462
intro 32463
dne 32464
intro 32465
intro 32466
intro 32467
gen 32468
gen 32469
gen 32470
gen 32471
gen 32472
gen 32473
mp 698 32133 32474
intro 32475
imp 14176 89
spec 215 1 2169
spec 214 5 32478
mp 209 32479 30564
spec 30766 1 30767
subst 14176 1 5 2169 3998
mp 109 32481 32482
mp 113 2169 32483
intro 32484
mp 32477 32480 32485
intro 32486
gen 32487
gen 32488
mp 679 32476 32489
intro 32490
imp 2037 30892
imp 32492 89
imp 32493 89
all 32494
imp 32495 89
imp 32496 89
all 32497
imp 32498 89
imp 27756 89
imp 4921 89
imp 27786 32501
imp 32502 89
= 4938 4930
imp 32504 89
all 32505
imp 32506 89
imp 32507 89
all 32508
imp 32509 89
imp 32510 89
imp 27795 32511
imp 32512 89
imp 32513 89
imp 32503 32514
imp 32515 89
imp 32516 89
imp 4664 32517
imp 32518 89
imp 32519 89
all 32520
imp 32521 89
imp 32522 89
all 32523
imp 32524 89
= 5064 28224
imp 32526 89
all 32527
imp 32528 89
imp 32529 89
all 32530
imp 32531 89
= 5073 5065
imp 32533 89
all 32534
imp 32535 89
imp 32536 89
all 32537
imp 32538 89
imp 32539 89
imp 32532 32540
imp 32541 89
imp 32542 89
imp 28248 32543
imp 32544 89
imp 32545 89
imp 4754 32546
imp 32547 89
imp 32548 89
all 32549
imp 32550 89
imp 32551 89
all 32552
imp 32553 89
* 1227 132
s 32555
= 7 32556
imp 32557 89
all 32558
imp 32559 89
* 1 32556
+ 32561 5
= 319 32562
imp 32563 89
all 32564
imp 32565 89
imp 32566 89
imp 32560 32567
imp 32568 89
imp 32569 89
all 32570
* 173 319
s 32572
= 7 32573
imp 32574 89
all 32575
imp 32576 89
* 1 32573
+ 32578 5
= 348 32579
imp 32580 89
all 32581
imp 32582 89
imp 32583 89
imp 32577 32584
imp 32585 89
imp 32586 89
all 32587
imp 32588 89
= 355 268
imp 32590 89
all 32591
imp 32592 89
imp 32593 89
imp 257 32594
imp 32595 89
imp 32596 89
all 32597
imp 32598 89
all 32599
spec 285 117 2169
spec 32600 17 32601
spec 32589 348 32602
= 5201 26289
imp 32604 89
all 32605
imp 32606 89
imp 32607 89
all 32608
imp 32609 89
= 5209 5349
imp 32611 89
all 32612
imp 32613 89
imp 32614 89
all 32615
imp 32616 89
imp 32617 89
imp 32610 32618
imp 32619 89
imp 32620 89
imp 28255 32621
imp 32622 89
imp 32623 89
imp 20075 32624
imp 32625 89
imp 32626 89
all 32627
imp 32628 89
imp 32629 89
all 32630
imp 32631 89
= 7 564
imp 32633 89
all 32634
imp 32635 89
+ 569 5
= 132 32637
imp 32638 89
all 32639
imp 32640 89
imp 32641 89
imp 32636 32642
imp 32643 89
imp 32644 89
all 32645
* 173 132
s 32647
= 7 32648
imp 32649 89
all 32650
imp 32651 89
* 1 32648
+ 32653 5
= 319 32654
imp 32655 89
all 32656
imp 32657 89
imp 32658 89
imp 32652 32659
imp 32660 89
imp 32661 89
all 32662
imp 32663 89
= 348 268
imp 32665 89
all 32666
imp 32667 89
imp 32668 89
imp 257 32669
imp 32670 89
imp 32671 89
all 32672
imp 32673 89
all 32674
spec 285 17 2169
spec 32675 5 32676
spec 32664 355 32677
= 5291 26298
imp 32679 89
all 32680
imp 32681 89
imp 32682 89
all 32683
imp 32684 89
= 5300 5585
imp 32686 89
all 32687
imp 32688 89
imp 32689 89
all 32690
imp 32691 89
imp 32692 89
imp 32685 32693
imp 32694 89
imp 32695 89
imp 28309 32696
imp 32697 89
imp 32698 89
imp 20150 32699
imp 32700 89
imp 32701 89
all 32702
imp 32703 89
imp 32704 89
all 32705
imp 32706 89
= 28717 26289
imp 32708 89
all 32709
imp 32710 89
imp 32711 89
all 32712
imp 32713 89
= 28726 5349
imp 32715 89
all 32716
imp 32717 89
imp 32718 89
all 32719
imp 32720 89
imp 32721 89
imp 32714 32722
imp 32723 89
imp 32724 89
imp 28255 32725
imp 32726 89
imp 32727 89
imp 28624 32728
imp 32729 89
imp 32730 89
all 32731
imp 32732 89
spec 32705 5 2169
spec 32731 1 2169
= 337 296
imp 32736 89
all 32737
imp 32738 89
imp 32739 89
imp 294 32740
imp 32741 89
= 412 339
imp 32743 89
all 32744
imp 32745 89
imp 32746 89
imp 336 32747
imp 32748 89
= 412 373
imp 32750 89
all 32751
imp 32752 89
imp 32753 89
imp 371 32754
imp 32755 89
imp 32756 1582
imp 364 32757
imp 32749 32758
imp 2569 32759
all 32760
all 32761
all 32762
all 32763
all 32764
= 321 2577
imp 32766 89
all 32767
imp 32768 89
+ 2582 319
= 337 32770
imp 32771 89
all 32772
imp 32773 89
imp 32774 89
imp 32769 32775
imp 32776 89
= 329 2592
imp 32778 89
all 32779
imp 32780 89
+ 2597 132
= 17 32782
imp 32783 89
all 32784
imp 32785 89
imp 32786 89
imp 32781 32787
imp 32788 89
imp 32789 89
imp 32777 32790
imp 32791 89
imp 32792 89
imp 32765 32793
imp 32794 89
imp 32795 89
imp 318 32796
imp 32797 89
imp 32798 89
imp 32742 32799
imp 32800 89
imp 32801 89
all 32802
imp 32803 89
imp 32804 89
all 32805
imp 32806 89
imp 32807 89
all 32808
imp 32809 89
spec 4752 319 2169
s 24453
= 288 32812
imp 32813 89
all 32814
imp 32815 89
* 1 32812
+ 32817 51
= 330 32818
imp 32819 89
all 32820
imp 32821 89
imp 32822 89
imp 32816 32823
imp 32824 89
* 320 322
s 32826
= 329 32827
imp 32828 89
all 32829
imp 32830 89
* 1 32827
+ 32832 132
= 396 32833
imp 32834 89
all 32835
imp 32836 89
imp 32837 89
imp 32831 32838
imp 32839 89
* 365 322
s 32841
= 174 32842
imp 32843 89
all 32844
imp 32845 89
* 1 32842
+ 32847 17
= 396 32848
imp 32849 89
all 32850
imp 32851 89
imp 32852 89
imp 32846 32853
imp 32854 89
imp 32855 2408
imp 364 32856
imp 32840 32857
imp 2370 32858
all 32859
all 32860
all 32861
all 32862
all 32863
* 2418 355
s 32865
= 329 32866
imp 32867 89
all 32868
imp 32869 89
* 1 32866
+ 32871 132
= 330 32872
imp 32873 89
all 32874
imp 32875 89
imp 32876 89
imp 32870 32877
imp 32878 89
= 347 2435
imp 32880 89
all 32881
imp 32882 89
+ 2440 117
= 17 32884
imp 32885 89
all 32886
imp 32887 89
imp 32888 89
imp 32883 32889
imp 32890 89
imp 32891 89
imp 32879 32892
imp 32893 89
imp 32894 89
imp 32864 32895
imp 32896 89
imp 32897 89
imp 318 32898
imp 32899 89
imp 32900 89
imp 32825 32901
imp 32902 89
imp 32903 89
all 32904
imp 32905 89
imp 32906 89
all 32907
imp 32908 89
spec 32808 132 2169
s 9905
= 288 32911
imp 32912 89
all 32913
imp 32914 89
* 1 32911
+ 32916 51
= 355 32917
imp 32918 89
all 32919
imp 32920 89
imp 32921 89
imp 32915 32922
imp 32923 89
= 319 311
imp 32925 89
all 32926
imp 32927 89
imp 32928 89
imp 309 32929
imp 32930 89
* 320 1424
s 32932
= 329 32933
imp 32934 89
all 32935
imp 32936 89
* 1 32933
+ 32938 132
= 322 32939
imp 32940 89
all 32941
imp 32942 89
imp 32943 89
imp 32937 32944
imp 32945 89
= 1426 357
imp 32947 89
all 32948
imp 32949 89
imp 32950 89
imp 354 32951
imp 32952 89
* 365 1424
s 32954
= 174 32955
imp 32956 89
all 32957
imp 32958 89
* 1 32955
+ 32960 17
= 322 32961
imp 32962 89
all 32963
imp 32964 89
imp 32965 89
imp 32959 32966
imp 32967 89
= 1426 388
imp 32969 89
all 32970
imp 32971 89
imp 32972 89
imp 386 32973
imp 32974 89
imp 32975 1875
imp 32968 32976
imp 32953 32977
imp 32946 32978
imp 1976 32979
all 32980
all 32981
all 32982
all 32983
all 32984
* 1983 348
s 32986
= 347 32987
imp 32988 89
all 32989
imp 32990 89
* 1 32987
+ 32992 117
= 355 32993
imp 32994 89
all 32995
imp 32996 89
imp 32997 89
imp 32991 32998
imp 32999 89
= 174 2000
imp 33001 89
all 33002
imp 33003 89
+ 2005 17
= 319 33005
imp 33006 89
all 33007
imp 33008 89
imp 33009 89
imp 33004 33010
imp 33011 89
imp 33012 89
imp 33000 33013
imp 33014 89
imp 33015 89
imp 32985 33016
imp 33017 89
imp 33018 89
imp 32931 33019
imp 33020 89
imp 33021 89
imp 32924 33022
imp 33023 89
imp 33024 89
all 33025
imp 33026 89
spec 32907 117 2169
= 288 31450
imp 33029 89
all 33030
imp 33031 89
+ 31455 51
= 348 33033
imp 33034 89
all 33035
imp 33036 89
imp 33037 89
imp 33032 33038
imp 33039 89
= 221 290
imp 33041 89
all 33042
imp 33043 89
+ 295 0
= 132 33045
imp 33046 89
all 33047
imp 33048 89
imp 33049 89
imp 33044 33050
imp 33051 89
* 320 1426
s 33053
= 329 33054
imp 33055 89
all 33056
imp 33057 89
* 1 33054
+ 33059 132
= 1424 33060
imp 33061 89
all 33062
imp 33063 89
imp 33064 89
imp 33058 33065
imp 33066 89
= 347 332
imp 33068 89
all 33069
imp 33070 89
+ 338 117
= 337 33072
imp 33073 89
all 33074
imp 33075 89
imp 33076 89
imp 33071 33077
imp 33078 89
* 365 1426
s 33080
= 174 33081
imp 33082 89
all 33083
imp 33084 89
* 1 33081
+ 33086 17
= 1424 33087
imp 33088 89
all 33089
imp 33090 89
imp 33091 89
imp 33085 33092
imp 33093 89
= 7 367
imp 33095 89
all 33096
imp 33097 89
+ 372 5
= 337 33099
imp 33100 89
all 33101
imp 33102 89
imp 33103 89
imp 33098 33104
imp 33105 89
imp 33106 551
imp 33094 33107
imp 33079 33108
imp 33067 33109
imp 512 33110
all 33111
all 33112
all 33113
all 33114
all 33115
* 562 319
s 33117
= 174 33118
imp 33119 89
all 33120
imp 33121 89
* 1 33118
+ 33123 17
= 348 33124
imp 33125 89
all 33126
imp 33127 89
imp 33128 89
imp 33122 33129
imp 33130 89
imp 33131 32645
imp 33132 89
imp 33133 89
imp 33116 33134
imp 33135 89
imp 33136 89
imp 33052 33137
imp 33138 89
imp 33139 89
imp 33040 33140
imp 33141 89
spec 33025 17 2169
mp 33040 2169 2169
mp 33052 2169 2169
= 452 4961
imp 33146 89
all 33147
imp 33148 89
* 451 1424
s 33150
= 321 33151
imp 33152 89
all 33153
imp 33154 89
* 1 33151
+ 33156 319
= 322 33157
imp 33158 89
all 33159
imp 33160 89
imp 33161 89
imp 33155 33162
imp 33163 89
* 451 337
s 33165
= 329 33166
imp 33167 89
all 33168
imp 33169 89
* 1 33166
+ 33171 132
= 1426 33172
imp 33173 89
all 33174
imp 33175 89
imp 33176 89
imp 33170 33177
imp 33178 89
* 30974 1424
s 33180
= 347 33181
imp 33182 89
all 33183
imp 33184 89
* 1 33181
+ 33186 117
= 322 33187
imp 33188 89
all 33189
imp 33190 89
imp 33191 89
imp 33185 33192
imp 33193 89
* 30974 337
s 33195
= 7 33196
imp 33197 89
all 33198
imp 33199 89
* 1 33196
+ 33201 5
= 1426 33202
imp 33203 89
all 33204
imp 33205 89
imp 33206 89
imp 33200 33207
imp 33208 89
imp 7177 1847
imp 33210 89
+ 6958 1850
= 33212 21186
imp 33213 89
all 33214
imp 33215 89
imp 33216 89
all 33217
imp 33218 89
+ 6967 1850
= 33220 1862
imp 33221 89
all 33222
imp 33223 89
imp 33224 89
all 33225
imp 33226 89
imp 33227 89
imp 33219 33228
imp 33229 89
imp 33230 89
imp 33211 33231
imp 33232 89
imp 33209 33233
imp 33194 33234
imp 33179 33235
imp 33164 33236
imp 33149 33237
= 1241 5098
imp 33239 89
all 33240
imp 33241 89
* 453 322
s 33243
= 452 33244
imp 33245 89
all 33246
imp 33247 89
* 1 33244
+ 33249 348
= 396 33250
imp 33251 89
all 33252
imp 33253 89
imp 33254 89
imp 33248 33255
imp 33256 89
* 453 1426
s 33258
= 321 33259
imp 33260 89
all 33261
imp 33262 89
* 1 33259
+ 33264 319
= 1424 33265
imp 33266 89
all 33267
imp 33268 89
imp 33269 89
imp 33263 33270
imp 33271 89
* 454 322
s 33273
= 174 33274
imp 33275 89
all 33276
imp 33277 89
* 1 33274
+ 33279 17
= 396 33280
imp 33281 89
all 33282
imp 33283 89
imp 33284 89
imp 33278 33285
imp 33286 89
* 454 1426
s 33288
= 7 33289
imp 33290 89
all 33291
imp 33292 89
* 1 33289
+ 33294 5
= 1424 33295
imp 33296 89
all 33297
imp 33298 89
imp 33299 89
imp 33293 33300
imp 33301 89
imp 7250 89
imp 2381 33303
imp 33304 89
imp 33302 33305
imp 33287 33306
imp 33272 33307
imp 33257 33308
imp 33242 33309
all 33310
= 1228 6644
imp 33312 89
all 33313
imp 33314 89
* 1227 396
s 33316
= 1241 33317
imp 33318 89
all 33319
imp 33320 89
* 1 33317
+ 33322 355
= 412 33323
imp 33324 89
all 33325
imp 33326 89
imp 33327 89
imp 33321 33328
imp 33329 89
* 1227 1424
s 33331
= 347 33332
imp 33333 89
all 33334
imp 33335 89
* 1 33332
+ 33337 117
= 322 33338
imp 33339 89
all 33340
imp 33341 89
imp 33342 89
imp 33336 33343
imp 33344 89
* 14380 396
s 33346
= 174 33347
imp 33348 89
all 33349
imp 33350 89
* 1 33347
+ 33352 17
= 412 33353
imp 33354 89
all 33355
imp 33356 89
imp 33357 89
imp 33351 33358
imp 33359 89
* 14380 1424
s 33361
= 7 33362
imp 33363 89
all 33364
imp 33365 89
* 1 33362
+ 33367 5
= 322 33368
imp 33369 89
all 33370
imp 33371 89
imp 33372 89
imp 33366 33373
imp 33374 89
+ 1468 410
+ 33376 1556
= 33377 1559
imp 33378 89
all 33379
imp 33380 89
imp 33381 89
all 33382
imp 33383 89
+ 330 424
+ 33385 1556
= 33386 1568
imp 33387 89
all 33388
imp 33389 89
imp 33390 89
all 33391
imp 33392 89
imp 33393 89
imp 33384 33394
imp 33395 89
imp 33396 89
imp 1554 33397
imp 33398 89
imp 33375 33399
imp 33360 33400
imp 33345 33401
imp 33330 33402
imp 33315 33403
all 33404
all 33405
= 3302 6833
imp 33407 89
all 33408
imp 33409 89
* 562 412
s 33411
= 329 33412
imp 33413 89
all 33414
imp 33415 89
* 1 33412
+ 33417 132
= 513 33418
imp 33419 89
all 33420
imp 33421 89
imp 33422 89
imp 33416 33423
imp 33424 89
* 562 322
s 33426
= 347 33427
imp 33428 89
all 33429
imp 33430 89
* 1 33427
+ 33432 117
= 396 33433
imp 33434 89
all 33435
imp 33436 89
imp 33437 89
imp 33431 33438
imp 33439 89
* 4075 412
s 33441
= 174 33442
imp 33443 89
all 33444
imp 33445 89
* 1 33442
+ 33447 17
= 513 33448
imp 33449 89
all 33450
imp 33451 89
imp 33452 89
imp 33446 33453
imp 33454 89
* 4075 322
s 33456
= 7 33457
imp 33458 89
all 33459
imp 33460 89
* 1 33457
+ 33462 5
= 396 33463
imp 33464 89
all 33465
imp 33466 89
imp 33467 89
imp 33461 33468
imp 33469 89
imp 33470 2765
imp 33455 33471
imp 33440 33472
imp 33425 33473
imp 33410 33474
all 33475
all 33476
all 33477
s 1555
= 321 33479
imp 33480 89
all 33481
imp 33482 89
* 320 513
s 33484
= 329 33485
imp 33486 89
all 33487
imp 33488 89
* 1 33485
+ 33490 132
= 525 33491
imp 33492 89
all 33493
imp 33494 89
imp 33495 89
imp 33489 33496
imp 33497 89
* 320 396
s 33499
= 347 33500
imp 33501 89
all 33502
imp 33503 89
* 1 33500
+ 33505 117
= 412 33506
imp 33507 89
all 33508
imp 33509 89
imp 33510 89
imp 33504 33511
imp 33512 89
* 365 513
s 33514
= 174 33515
imp 33516 89
all 33517
imp 33518 89
* 1 33515
+ 33520 17
= 525 33521
imp 33522 89
all 33523
imp 33524 89
imp 33525 89
imp 33519 33526
imp 33527 89
* 365 396
s 33529
= 7 33530
imp 33531 89
all 33532
imp 33533 89
* 1 33530
+ 33535 5
= 412 33536
imp 33537 89
all 33538
imp 33539 89
imp 33540 89
imp 33534 33541
imp 33542 89
imp 33543 2969
imp 33528 33544
imp 33513 33545
imp 33498 33546
imp 33483 33547
all 33548
all 33549
all 33550
all 33551
spec 33552 132 2169
spec 33478 117 33553
spec 33406 17 33554
spec 33311 5 33555
spec 33238 1 33556
+ 412 1
= 33558 2980
imp 33559 89
all 33560
imp 33561 89
= 452 513
imp 33563 89
all 33564
imp 33565 89
+ 513 1
= 33567 5
imp 33568 89
all 33569
imp 33570 89
= 452 5
imp 33572 89
all 33573
imp 33574 89
imp 33571 33575
imp 33566 33576
= 1241 17
imp 33578 89
all 33579
imp 33580 89
= 1241 5
imp 33582 89
all 33583
imp 33584 89
imp 113 33585
imp 33581 33586
all 33587
spec 130 328 2169
spec 33588 396 33589
spec 33577 2776 33590
mp 512 33591 2169
spec 107 396 2169
mp 33562 33592 33593
mp 4068 33557 33594
mp 33067 33595 2169
mp 33079 33596 2169
mp 33094 33597 2169
mp 33106 33598 2169
intro 33599
intro 33600
intro 33601
intro 33602
intro 33603
gen 33604
gen 33605
gen 33606
gen 33607
gen 33608
mp 33116 2169 33609
mp 33131 2169 2169
mp 32644 33611 2169
intro 33612
mp 33133 33610 33613
intro 33614
mp 33136 33145 33615
intro 33616
mp 33139 33144 33617
intro 33618
mp 33142 33143 33619
intro 33620
mp 33027 33028 33621
intro 33622
mp 32909 32910 33623
intro 33624
mp 32810 32811 33625
intro 33626
mp 4754 2169 33627
= 1241 4077
imp 33629 89
all 33630
imp 33631 89
+ 4082 355
= 132 33633
imp 33634 89
all 33635
imp 33636 89
imp 33637 89
imp 33632 33638
imp 33639 89
* 4075 319
s 33641
= 1228 33642
imp 33643 89
all 33644
imp 33645 89
* 1 33642
+ 33647 330
= 348 33648
imp 33649 89
all 33650
imp 33651 89
imp 33652 89
imp 33646 33653
imp 33654 89
= 3302 562
imp 33656 89
all 33657
imp 33658 89
= 5390 1983
imp 33660 89
all 33661
imp 33662 89
* 1983 132
s 33664
= 174 33665
imp 33666 89
all 33667
imp 33668 89
* 1 33665
+ 33670 17
= 319 33671
imp 33672 89
all 33673
imp 33674 89
imp 33675 89
imp 33669 33676
imp 33677 89
* 4972 348
s 33679
= 3302 33680
imp 33681 89
all 33682
imp 33683 89
* 1 33680
+ 33685 337
= 355 33686
imp 33687 89
all 33688
imp 33689 89
imp 33690 89
imp 33684 33691
imp 33692 89
* 4972 132
s 33694
= 7 33695
imp 33696 89
all 33697
imp 33698 89
* 1 33695
+ 33700 5
= 319 33701
imp 33702 89
all 33703
imp 33704 89
imp 33705 89
imp 33699 33706
imp 33707 89
imp 28252 6948
imp 33709 89
+ 6980 1430
= 33711 26289
imp 33712 89
all 33713
imp 33714 89
imp 33715 89
all 33716
imp 33717 89
+ 6989 1430
= 33719 1492
imp 33720 89
all 33721
imp 33722 89
imp 33723 89
all 33724
imp 33725 89
imp 33726 89
imp 33718 33727
imp 33728 89
imp 33729 89
imp 33710 33730
imp 33731 89
imp 33708 33732
imp 33693 33733
imp 33678 33734
imp 33000 33735
imp 33663 33736
= 5457 2418
imp 33738 89
all 33739
imp 33740 89
* 2418 319
s 33742
= 347 33743
imp 33744 89
all 33745
imp 33746 89
* 1 33743
+ 33748 117
= 348 33749
imp 33750 89
all 33751
imp 33752 89
imp 33753 89
imp 33747 33754
imp 33755 89
* 5109 355
s 33757
= 174 33758
imp 33759 89
all 33760
imp 33761 89
* 1 33758
+ 33763 17
= 330 33764
imp 33765 89
all 33766
imp 33767 89
imp 33768 89
imp 33762 33769
imp 33770 89
* 5109 319
s 33772
= 7 33773
imp 33774 89
all 33775
imp 33776 89
* 1 33773
+ 33778 5
= 348 33779
imp 33780 89
all 33781
imp 33782 89
imp 33783 89
imp 33777 33784
imp 33785 89
imp 33786 803
imp 33771 33787
imp 33756 33788
imp 32879 33789
imp 33741 33790
all 33791
= 19949 323
imp 33793 89
all 33794
imp 33795 89
* 323 330
s 33797
= 321 33798
imp 33799 89
all 33800
imp 33801 89
* 1 33798
+ 33803 319
= 337 33804
imp 33805 89
all 33806
imp 33807 89
imp 33808 89
imp 33802 33809
imp 33810 89
* 323 348
s 33812
= 347 33813
imp 33814 89
all 33815
imp 33816 89
* 1 33813
+ 33818 117
= 355 33819
imp 33820 89
all 33821
imp 33822 89
imp 33823 89
imp 33817 33824
imp 33825 89
* 28004 330
s 33827
= 174 33828
imp 33829 89
all 33830
imp 33831 89
* 1 33828
+ 33833 17
= 337 33834
imp 33835 89
all 33836
imp 33837 89
imp 33838 89
imp 33832 33839
imp 33840 89
* 28004 348
s 33842
= 7 33843
imp 33844 89
all 33845
imp 33846 89
* 1 33843
+ 33848 5
= 355 33849
imp 33850 89
all 33851
imp 33852 89
imp 33853 89
imp 33847 33854
imp 33855 89
+ 7078 413
= 33857 416
imp 33858 89
all 33859
imp 33860 89
imp 33861 89
all 33862
imp 33863 89
+ 7087 413
= 33865 427
imp 33866 89
all 33867
imp 33868 89
imp 33869 89
all 33870
imp 33871 89
imp 33872 89
imp 33864 33873
imp 33874 89
imp 33875 89
imp 407 33876
imp 33877 89
imp 33856 33878
imp 33841 33879
imp 33826 33880
imp 33811 33881
imp 33796 33882
all 33883
all 33884
= 20005 2776
imp 33886 89
all 33887
imp 33888 89
* 2776 337
s 33890
= 329 33891
imp 33892 89
all 33893
imp 33894 89
* 1 33891
+ 33896 132
= 1426 33897
imp 33898 89
all 33899
imp 33900 89
imp 33901 89
imp 33895 33902
imp 33903 89
* 2776 355
s 33905
= 347 33906
imp 33907 89
all 33908
imp 33909 89
* 1 33906
+ 33911 117
= 330 33912
imp 33913 89
all 33914
imp 33915 89
imp 33916 89
imp 33910 33917
imp 33918 89
* 28093 337
s 33920
= 174 33921
imp 33922 89
all 33923
imp 33924 89
* 1 33921
+ 33926 17
= 1426 33927
imp 33928 89
all 33929
imp 33930 89
imp 33931 89
imp 33925 33932
imp 33933 89
* 28093 355
s 33935
= 7 33936
imp 33937 89
all 33938
imp 33939 89
* 1 33936
+ 33941 5
= 330 33942
imp 33943 89
all 33944
imp 33945 89
imp 33946 89
imp 33940 33947
imp 33948 89
imp 33949 14328
imp 33934 33950
imp 33919 33951
imp 33904 33952
imp 33889 33953
all 33954
all 33955
all 33956
imp 4068 33110
all 33958
all 33959
all 33960
all 33961
spec 33962 330 2169
spec 33957 5 33963
spec 33885 1 33964
spec 33792 355 33965
spec 33737 348 33966
spec 97 1227 2169
mp 33659 33967 33968
mp 33131 33969 2169
mp 32644 33970 2169
mp 33655 33971 2169
mp 33640 33972 2169
mp 32545 33628 33973
intro 33974
mp 32548 32735 33975
intro 33976
mp 32733 32734 33977
intro 33978
mp 32707 2169 33979
intro 33980
gen 33981
mp 32646 32678 33982
intro 33983
dne 33984
mp 32632 2169 33985
intro 33986
gen 33987
mp 32571 32603 33988
intro 33989
dne 33990
intro 33991
mp 484 2169 2169
intro 33993
intro 33994
mp 486 2169 33995
intro 33996
dne 33997
mp 484 33992 33998
intro 33999
mp 469 2169 2169
intro 34001
intro 34002
mp 486 2169 34003
intro 34004
dne 34005
mp 469 34000 34006
intro 34007
mp 487 2169 2169
intro 34009
intro 34010
mp 489 2169 34011
intro 34012
dne 34013
mp 487 34008 34014
intro 34015
mp 450 2169 2169
intro 34017
intro 34018
mp 489 2169 34019
intro 34020
dne 34021
mp 450 34016 34022
intro 34023
mp 490 2169 2169
intro 34025
intro 34026
mp 492 2169 34027
intro 34028
dne 34029
mp 490 34024 34030
intro 34031
mp 492 2169 31663
intro 34033
dne 34034
mp 318 34032 34035
intro 34036
mp 493 2169 2169
intro 34038
intro 34039
mp 495 2169 34040
intro 34041
dne 34042
mp 493 34037 34043
intro 34044
mp 495 2169 31679
intro 34046
dne 34047
mp 303 34045 34048
intro 34049
mp 496 34050 2169
mp 32554 2169 34051
intro 34052
gen 34053
mp 498 2169 34054
intro 34055
dne 34056
mp 32525 2169 34057
intro 34058
gen 34059
mp 501 2169 34060
intro 34061
dne 34062
mp 32500 2169 34063
intro 34064
gen 34065
mp 504 2169 34066
intro 34067
dne 34068
mp 32499 2169 34069
intro 34070
gen 34071
mp 507 2169 34072
intro 34073
dne 34074
intro 34075
gen 34076
gen 34077
gen 34078
gen 34079
mp 672 32491 34080
intro 34081
imp 266 89
all 34083
= 31717 17
imp 34085 89
all 34086
imp 34087 89
imp 34088 89
imp 747 34089
imp 34090 89
imp 34091 89
all 34092
imp 34093 89
* 198 5
spec 250 34095 2169
spec 34094 17 34096
imp 755 89
all 34098
imp 34099 89
spec 34098 1 2169
imp 31724 755
* 32573 1
+ 34103 5
= 34104 348
imp 34105 89
all 34106
imp 34107 89
imp 34108 89
imp 32577 34109
imp 34110 89
imp 34111 32586
all 34112
= 259 355
imp 34114 89
all 34115
imp 34116 89
imp 34117 89
imp 257 34118
imp 34119 89
imp 34120 32596
all 34121
all 34122
spec 279 117 2169
spec 34123 17 34124
spec 34113 5 34125
spec 34102 1 34126
mp 266 34127 2169
mp 275 34101 34128
intro 34129
mp 34100 2169 34130
intro 34131
gen 34132
mp 34084 34097 34133
intro 34134
dne 34135
gen 34136
gen 34137
gen 34138
mp 286 34082 34139
intro 34140
mp 265 2169 31885
intro 34142
dne 34143
mp 257 2169 34144
mp 263 2169 2169
intro 34146
intro 34147
mp 265 2169 34148
intro 34149
dne 34150
spec 738 1 2169
= 1 31898
subst 34153 259 132 2169 31909
subst 12925 259 268 31910 34154
mp 269 34152 34155
intro 34156
mp 740 2169 34157
intro 34158
gen 34159
mp 262 34151 34160
intro 34161
dne 34162
mp 272 34145 34163
intro 34164
intro 34165
gen 34166
gen 34167
gen 34168
gen 34169
mp 280 34141 34170
intro 34171
= 239 173
imp 34173 89
all 34174
imp 34175 89
imp 34176 89
imp 237 34177
imp 34178 89
imp 34179 89
all 34180
imp 34181 89
imp 249 34182
all 34183
= 7 173
imp 34185 89
all 34186
imp 34187 89
* 173 1
+ 34189 5
= 34190 0
imp 34191 89
all 34192
imp 34193 89
imp 34194 89
imp 34188 34195
imp 34196 89
imp 34197 89
all 34198
imp 34199 89
ind 249
+ 58 0
= 34202 0
imp 34203 89
all 34204
imp 34205 89
imp 34206 89
imp 231 34207
imp 34208 89
spec 34198 0 2169
spec 231 1 2169
mp 231 2169 34211
* 198 0
+ 34213 0
= 34214 0
spec 34204 0 2169
* 6 0
+ 34217 0
= 34218 1
mul0 198
law 34220
add0 34213
law 34222
subst 34219 34213 0 34221 34223
mp 34215 34216 34224
intro 34225
mp 34206 34212 34226
intro 34227
mp 34209 34210 34228
intro 34229
mp 34200 34201 34230
= 7 328
imp 34232 89
all 34233
imp 34234 89
+ 687 5
= 34236 233
imp 34237 89
all 34238
imp 34239 89
imp 34240 89
imp 34235 34241
imp 34242 89
imp 34243 89
all 34244
imp 34245 89
mp 243 2169 2169
intro 34247
intro 34248
mp 245 2169 34249
intro 34250
dne 34251
= 7 320
imp 34253 89
all 34254
imp 34255 89
+ 31946 5
= 34257 328
imp 34258 89
all 34259
imp 34260 89
imp 34261 89
imp 34256 34262
imp 34263 89
imp 34264 89
all 34265
imp 34266 89
= 6 233
imp 34268 89
s 173
+ 34270 1
= 34271 328
imp 34272 89
all 34273
imp 34274 89
+ 687 173
= 34276 233
imp 34277 89
all 34278
imp 34279 89
imp 34280 89
imp 34275 34281
imp 34282 89
spec 34265 6 2169
= 174 328
imp 34285 89
all 34286
imp 34287 89
= 173 1
imp 34289 89
s 233
+ 34291 1
= 34292 5
imp 34293 89
all 34294
imp 34295 89
imp 34290 34296
imp 29446 34297
spec 215 6 2169
spec 34298 233 34299
mp 34288 34300 2169
mp 34269 34301 2169
mp 34275 2169 34302
+ 238 6
= 34304 173
spec 34278 1 2169
+ 684 173
= 34307 1
s 239
s 31932
= 34310 198
refl 34309
law 34312
subst 34311 239 17 2169 34313
addS 238 5
law 34315
subst 34308 34309 173 34314 34316
mp 34305 34306 34317
intro 34318
mp 34280 34303 34319
intro 34320
mp 34283 34284 34321
intro 34322
mp 34267 2169 34323
intro 34324
= 221 328
imp 34326 89
all 34327
imp 34328 89
+ 687 0
= 34330 233
imp 34331 89
all 34332
imp 34333 89
imp 34334 89
imp 34329 34335
imp 34336 89
spec 34265 0 2169
spec 231 117 2169
mp 34329 2169 34339
* 233 198
+ 34341 0
= 34342 173
spec 34332 198 2169
+ 32372 0
= 34345 1
+ 238 233
= 32212 1
+ 64 1
+ 64 173
= 34349 34350
= 1 328
= 1 173
refl 6
law 34354
subst 34353 6 233 2169 34355
refl 233
law 34357
subst 34352 233 6 34356 34358
+ 58 6
refl 34360
law 34361
subst 34351 6 233 34359 34362
subst 34348 34304 173 34317 34363
mulS 233 1
law 34365
add0 34341
law 34367
subst 34346 34341 34347 34366 34368
subst 34346 34347 173 34364 34369
mp 34343 34344 34370
intro 34371
mp 34334 34340 34372
intro 34373
mp 34337 34338 34374
intro 34375
mp 34267 2169 34376
intro 34377
mp 34269 34325 34378
intro 34379
dne 34380
mp 34267 2169 34381
intro 34382
gen 34383
mp 242 34252 34384
intro 34385
dne 34386
intro 34387
mp 245 2169 32101
intro 34389
dne 34390
mp 237 34388 34391
mp 34246 2169 34392
intro 34393
gen 34394
mp 248 2169 34395
intro 34396
dne 34397
intro 34398
gen 34399
mp 34184 34231 34400
gen 34401
mp 251 34172 34402
intro 34403
imp 102 231
spec 180 0 2169
spec 34405 1 34406
mp 102 34407 30665
gen 34408
mp 232 34404 34409
intro 34410
spec 203 1 2169
imp 225 30704
spec 194 0 2169
spec 34413 1 34414
mp 225 34415 2169
mp 30703 34416 29805
intro 34417
mp 197 34412 34418
intro 34419
gen 34420
mp 227 34411 34421
intro 34422
spec 29459 1 29460
spec 29519 5 34424
imp 1213 29446
imp 126 34426
spec 215 5 2169
spec 34427 1 34428
mp 113 34429 2169
mp 192 34430 2169
mp 191 34425 34431
mp 209 34432 2169
mp 29544 29545 34433
intro 34434
dne 34435
intro 34436
intro 34437
gen 34438
gen 34439
mp 220 34423 34440
intro 34441
mp 197 34412 2169
= 329 117
imp 34444 89
all 34445
imp 34446 89
spec 34445 1 2169
+ 328 5
= 34449 1
= 1 138
refl 140
law 34452
subst 34451 140 17 2169 34453
subst 6922 17 140 34454 7467
= 34449 133
subst 4422 5 198 2169 2238
+ 51 13166
+ 117 198
+ 132 6
= 1 34460
= 34460 1
+ 117 221
+ 132 2280
= 34464 1
+ 51 118
+ 51 8101
= 34467 221
spec 10529 1 10530
refl 34466
law 34470
subst 34468 118 13166 34469 34471
+ 132 221
+ 51 133
= 34473 34474
spec 8235 51 8236
spec 34475 1 34476
subst 34465 34466 34458 34472 34477
= 34460 133
= 6 1
+ 1 51
spec 15 1 2169
spec 14 51 34482
+ 5 51
= 1 34484
= 34484 1
+ 1 0
s 34487
s 27462
= 34489 198
add0 1
law 34491
refl 34488
law 34493
subst 34490 34487 1 34492 34494
addS 1 0
law 34496
subst 34486 34488 198 34495 34497
refl 34481
law 34499
subst 34485 34481 198 34498 34500
subst 34480 34481 221 34483 34501
refl 34459
law 34503
subst 34479 198 221 34502 34504
subst 34462 34463 34458 34478 34505
subst 34461 34459 34458 34506 34504
+ 19249 1
+ 51 132
+ 34509 5
= 34510 1
+ 34509 1
= 34512 34474
spec 2284 117 2285
spec 34513 1 34514
subst 34511 34466 34458 34472 34515
= 34449 13
= 328 1
+ 117 51
spec 10529 51 10530
+ 132 51
= 1 34521
= 34521 1
s 2252
s 29941
= 34525 198
refl 34524
law 34527
subst 34526 2252 117 2254 34528
addS 117 0
law 34530
subst 34523 34524 233 34529 34531
refl 34519
law 34533
subst 34522 34519 233 34532 34534
subst 34518 34519 19249 34520 34535
refl 347
law 34537
subst 34517 233 19249 34536 34538
subst 34450 34508 34458 34516 34539
subst 34450 34458 34459 34507 34540
subst 34456 198 5 34457 34541
subst 34450 140 17 34455 34542
mp 29514 34448 34543
intro 34544
mp 34447 2169 34545
intro 34546
gen 34547
mp 201 34443 34548
intro 34549
dne 34550
mp 29517 2169 34551
intro 34552
= 117 118
subst 34554 0 1 29805 29813
subst 3991 25 5 2169 34555
mp 37 2169 34556
intro 34557
dne 34558
mp 29517 2169 34559
intro 34560
mp 197 34553 34561
intro 34562
dne 34563
mp 29517 2169 34564
intro 34565
gen 34566
mp 112 2169 34567
intro 34568
dne 34569
intro 34570
intro 34571
gen 34572
gen 34573
mp 216 34442 34574
intro 34575
imp 191 89
= 8 173
imp 34578 89
all 34579
imp 34580 89
imp 34577 34581
all 34582
imp 211 34583
all 34584
imp 102 89
imp 34586 972
all 34587
ind 211
mp 102 2169 30665
intro 34590
dne 34591
intro 34592
gen 34593
mp 34588 34589 34594
= 25 233
imp 34596 89
all 34597
imp 34598 89
= 8 328
imp 34600 89
all 34601
imp 34602 89
spec 180 1 2169
spec 179 17 34604
imp 29442 89
= 8 132
imp 34607 89
all 34608
imp 34609 89
imp 34606 34610
spec 34611 1 2169
= 329 6
imp 34613 89
all 34614
imp 34615 89
imp 29442 34616
spec 180 17 2169
spec 34617 1 34618
mp 126 34619 2169
subst 29456 198 5 34457 34620
mp 29517 2169 34621
intro 34622
mp 29579 34612 34623
mp 29407 34605 34624
subst 34603 198 5 34457 34625
mp 34599 2169 34626
intro 34627
gen 34628
mp 201 34443 34629
intro 34630
dne 34631
mp 34581 2169 34632
intro 34633
= 8 233
imp 34635 89
all 34636
imp 34637 89
spec 102 6 2169
subst 34638 0 1 29805 34639
mp 34581 2169 34640
intro 34641
mp 197 34634 34642
intro 34643
dne 34644
intro 34645
gen 34646
intro 34647
gen 34648
mp 34585 34595 34649
mp 212 34576 34650
intro 34651
= 198 0
imp 34653 89
= 6 198
imp 34655 89
all 34656
imp 34657 89
imp 34654 34658
imp 203 34659
all 34660
= 0 0
imp 34662 89
= 0 198
imp 34664 89
all 34665
imp 34666 89
imp 34663 34667
ind 203
mp 34662 2169 30711
intro 34670
dne 34671
intro 34672
mp 34668 34669 34673
= 198 198
spec 34656 1 2169
refl 198
law 34677
mp 34675 34676 34678
intro 34679
intro 34680
intro 34681
gen 34682
mp 34661 34674 34683
mp 204 34652 34684
intro 34685
mp 191 34425 2169
spec 115 1 2169
spec 114 5 34688
subst 4422 5 1 2169 2238
mp 14176 34689 34690
mp 209 34687 34691
mp 29544 29545 34692
intro 34693
intro 34694
gen 34695
gen 34696
mp 195 34686 34697
intro 34698
nz 1
law 34700
+ 5 198
= 34702 27462
+ 1 6
= 34704 34487
= 6 0
imp 34705 34706
+ 1 173
= 34708 13
= 173 5
imp 34709 34710
all 34711
spec 46 198 2169
spec 34712 0 34713
spec 34707 5 34714
+ 17 6
= 34716 1
+ 173 5
= 34718 1
subst 34719 5 27462 29912 2169
+ 51 13
= 1 34718
+ 19229 5
= 34723 1
+ 51 18
= 34725 221
refl 2282
law 34727
subst 34726 8 13 30319 34728
+ 19229 1
+ 51 25
= 34730 34731
spec 2284 5 2285
spec 34732 1 34733
subst 34724 2282 34721 34729 34734
= 34718 13
spec 29464 51 30318
+ 17 51
= 1 34738
= 34738 1
s 29802
= 34741 198
refl 34489
law 34743
subst 34742 27462 5 27464 34744
addS 5 0
law 34746
subst 34740 34489 6 34745 34747
refl 34484
law 34749
subst 34739 34484 6 34748 34750
subst 34289 34484 2280 34737 34751
refl 7
law 34753
subst 34736 6 2280 34752 34754
subst 34719 2281 34721 34735 34755
subst 34722 7 34721 34756 34754
+ 5 221
+ 17 2280
= 34759 1
+ 17 221
= 34761 34731
+ 117 8
+ 5 118
= 34763 34764
all 34765
spec 34 5 2169
spec 34766 51 34767
spec 34762 1 34768
subst 34760 2282 34721 34729 34769
= 34716 25
refl 34702
law 34772
subst 34771 198 221 34502 34773
subst 34717 34758 34721 34770 34774
subst 34717 34721 7 34757 34775
subst 34717 7 27462 34720 34776
mp 34703 34715 34777
mp 34653 34701 34778
mp 89 2169 34779
intro 34780
gen 34781
mp 184 2169 34782
intro 34783
dne 34784
intro 34785
gen 34786
mp 187 34699 34787
intro 34788
= 347 173
imp 34790 89
all 34791
imp 34792 89
spec 34791 1 2169
+ 233 5
= 34795 198
subst 4422 5 25 29784 2238
= 34795 1
+ 51 42
s 25
s 140
= 1 34801
= 34801 1
+ 42 51
+ 1096 51
= 34805 1
+ 1 19229
= 34758 2282
spec 34 1 2169
spec 33 51 34809
spec 34808 17 34810
+ 1 34738
+ 5 34519
= 34813 8
spec 29082 51 29083
refl 34812
law 34816
subst 34814 34738 19229 34815 34817
= 29546 34764
spec 23 1 2169
spec 22 17 34820
spec 34819 51 34821
subst 34806 34812 34807 34818 34822
subst 34806 34807 34799 34811 34823
s 42
= 1 34805
+ 42 0
s 34827
+ 1096 0
s 34829
= 34830 198
add0 42
law 34832
refl 34828
law 34834
subst 34831 34827 42 34833 34835
addS 42 0
law 34837
subst 34806 34828 34825 34836 34838
refl 34804
law 34840
subst 34826 34804 34825 34839 34841
= 34801 198
refl 34800
law 34844
subst 34843 25 42 29084 34845
subst 34803 34825 34804 34842 34846
subst 34803 34804 34799 34824 34847
subst 34802 34800 34799 34848 34845
+ 19249 5
= 34850 1
+ 51 140
= 34852 221
refl 34731
law 34854
subst 34853 25 42 29084 34855
= 34508 34466
spec 2284 17 2285
spec 34857 1 34858
subst 34851 34731 34799 34856 34859
= 34795 13
= 233 1
= 1 34519
= 34519 1
= 34524 198
refl 34741
law 34866
subst 34865 29802 17 29812 34867
addS 17 0
law 34869
subst 34864 34741 173 34868 34870
refl 34738
law 34872
subst 34863 34738 173 34871 34873
subst 34862 34738 19229 34815 34874
refl 174
law 34876
subst 34861 173 19229 34875 34877
subst 34798 34730 34799 34860 34878
subst 34798 34799 34800 34849 34879
subst 34796 25 5 34797 34880
mp 175 34794 34881
intro 34882
mp 34793 2169 34883
intro 34884
gen 34885
mp 112 2169 34886
intro 34887
dne 34888
intro 34889
gen 34890
gen 34891
mp 181 34789 34892
intro 34893
spec 135 1 2169
+ 118 5
= 34896 18
= 8102 118
= 8101 117
imp 34898 34899
= 29682 8
= 13089 5
imp 34901 34902
all 34903
spec 40 118 2169
spec 34904 17 34905
spec 34900 5 34906
+ 8101 17
= 34908 1
+ 1 1096
+ 138 5
= 1 34911
= 34911 1
+ 1010 5
= 34914 1
+ 5 13166
spec 34766 1 34767
spec 32 117 34917
+ 17 8101
= 34919 25
refl 34764
law 34921
subst 34920 118 13166 34469 34922
+ 17 133
= 29555 34924
= 164 34763
all 34926
spec 23 5 2169
spec 34927 117 34928
spec 34925 1 34929
subst 34915 34764 34916 34923 34930
subst 34915 34916 34910 34918 34931
= 34911 13
refl 164
law 34934
subst 34933 140 1096 29357 34935
subst 34913 29546 34910 34932 34936
subst 34912 164 34910 34937 34935
+ 13166 5
+ 29412 17
= 34940 1
+ 1 140
+ 5 138
= 34943 8
refl 34942
law 34945
subst 34944 140 1096 29357 34946
+ 29412 1
= 34948 27302
spec 22 117 34820
spec 34949 5 34950
subst 34941 34942 34910 34947 34951
= 34908 42
refl 34896
law 34954
subst 34953 118 13166 34469 34955
subst 34909 34939 34910 34952 34956
subst 34909 34910 164 34938 34957
subst 34909 164 18 2169 34958
mp 34897 34907 34959
mp 119 34895 34960
intro 34961
mp 137 2169 34962
intro 34963
gen 34964
mp 167 2169 34965
intro 34966
dne 34967
intro 34968
gen 34969
gen 34970
gen 34971
mp 172 34894 34972
intro 34973
+ 1407 1
= 34975 151
imp 34976 89
all 34977
imp 34978 89
+ 19642 1
= 34980 1407
imp 34981 89
all 34982
imp 34983 89
+ 26727 1039
+ 1407 34985
= 34986 151
spec 34982 34985 2169
+ 1391 64
+ 19642 34989
= 34990 9532
= 1 26394
refl 8068
law 34993
subst 34992 8068 132 2169 34994
subst 31900 132 8068 34995 31902
* 26394 5
+ 1391 34997
+ 19642 34998
* 26394 1
= 34999 35000
= 1 8101
refl 118
law 35003
subst 35002 118 17 2169 35004
subst 6922 17 118 35005 7467
= 34999 1
+ 26727 26670
+ 9755 35008
+ 64 35009
* 8068 118
* 26394 8101
= 1 35012
= 35012 1
* 29419 13166
* 7685 29412
= 35016 1
+ 64 26727
+ 9755 26670
+ 35018 35019
+ 26865 1391
+ 26740 26680
+ 35021 35022
= 35023 1
+ 26727 35019
+ 64 35025
+ 1391 35022
+ 26865 35027
+ 26865 1
= 35028 35029
+ 1391 26822
+ 1391 1
+ 26740 35032
= 35031 35033
+ 26670 8
+ 5 26913
= 35035 35036
all 35037
spec 34 26727 2169
spec 35038 9755 35039
spec 35034 26670 35040
refl 35026
law 35042
subst 35030 35025 35009 35041 35043
+ 35021 1
+ 26865 35032
= 35045 35046
+ 1393 5
+ 35048 1
+ 1393 8
= 35049 35050
all 35051
spec 23 64 2169
spec 35052 26727 35053
spec 35047 35019 35054
subst 35024 35026 35010 35044 35055
* 5 13166
* 319 13166
+ 35057 35058
* 17 29412
* 348 29412
+ 35060 35061
= 35062 1
+ 35018 35058
+ 35021 35061
= 35065 35045
= 35061 1
+ 1014 1407
+ 1339 19642
= 35069 1
+ 9755 1407
+ 26740 19642
= 35072 26822
spec 26733 117 26734
refl 35071
law 35075
subst 35073 1407 26670 35074 35076
+ 1 19642
= 35069 35078
refl 35068
law 35080
subst 35079 1014 9755 26750 35081
subst 35070 35071 35019 35077 35082
* 348 8
+ 1339 1341
= 35084 35085
spec 30614 1 30615
spec 35086 117 35087
subst 35067 35068 35019 35083 35088
refl 35064
law 35090
subst 35066 35058 35019 35089 35091
+ 1 35061
= 35062 35093
= 35060 1
+ 59 26727
+ 69 1391
+ 1 1391
= 35097 35098
= 70 26725
spec 66 5 2169
spec 35100 1 35101
refl 35096
law 35103
subst 35099 59 64 35102 35104
* 117 8
+ 153 975
= 35106 35107
all 35108
spec 74 5 2169
spec 35109 1 35110
spec 72 117 35111
subst 35095 35096 35018 35105 35112
refl 35059
law 35114
subst 35094 35057 35018 35113 35115
subst 35063 35064 35020 35092 35116
* 7685 1
+ 70 1341
= 35118 35119
* 140 1
+ 975 59
= 35121 35122
all 35123
spec 80 5 2169
spec 35124 319 35125
spec 35120 13166 35126
subst 35017 35059 35020 35117 35127
subst 35017 35020 35010 35056 35128
* 29419 118
* 7685 8101
= 35131 35118
refl 35130
law 35133
subst 35132 118 13166 34469 35134
* 1 8101
= 35012 35136
spec 7969 5 7970
refl 35011
law 35139
subst 35137 8068 29419 35138 35140
subst 35014 35130 35015 35135 35141
subst 35014 35015 35010 35129 35142
subst 35013 35011 35010 35143 35140
+ 9755 26727
+ 64 35145
+ 26670 35146
+ 26740 1391
+ 26865 35148
+ 26680 35149
= 35150 1
+ 26670 35145
+ 64 35152
+ 26680 35148
+ 26865 35154
= 35155 35029
= 35154 1
+ 26670 26727
+ 9755 35158
+ 26680 1391
+ 26740 35160
= 35161 26822
+ 26680 1
+ 1 26680
= 35163 35164
spec 15 26670 2169
spec 35165 26727 35166
refl 35159
law 35168
subst 35162 35158 35008 35167 35169
+ 26680 26822
+ 26740 35163
= 35171 35172
* 319 355
+ 35174 8
+ 35174 1
+ 5 35176
= 35175 35177
all 35178
spec 34 26670 2169
spec 35179 9755 35180
spec 35173 26727 35181
subst 35157 35159 35009 35170 35182
refl 35153
law 35184
subst 35156 35152 35009 35183 35185
+ 26680 35029
+ 26865 35163
= 35187 35188
spec 35179 64 35180
spec 35189 35145 35190
subst 35151 35153 35010 35186 35191
+ 26727 18672
+ 26670 35193
+ 26680 34998
= 35195 35163
= 34998 1
+ 64 9755
+ 26727 35198
+ 26865 26740
+ 1391 35200
= 35201 1
+ 26727 9755
+ 64 35203
+ 1391 26740
+ 26865 35205
= 35206 35029
= 35032 35098
spec 15 26727 2169
spec 35208 9755 35209
refl 35204
law 35211
subst 35207 35203 35145 35210 35212
+ 1391 35029
= 35214 35046
spec 35038 64 35039
spec 35215 9755 35216
subst 35202 35204 35146 35213 35217
= 34998 35032
= 34997 1
* 29419 1
* 7685 5
= 35222 1
+ 59 1014
+ 69 1339
= 35225 1
+ 64 1014
+ 26865 1339
= 35228 35029
refl 35227
law 35230
subst 35229 1014 9755 26750 35231
= 35225 27323
refl 35224
law 35234
subst 35233 59 64 35102 35235
subst 35226 35227 35198 35232 35236
spec 35120 1 35126
subst 35223 35224 35198 35237 35238
= 34997 64
refl 18672
law 35241
subst 35240 8068 29419 35138 35242
subst 35220 35221 35198 35239 35243
refl 35193
law 35245
subst 35219 18672 35198 35244 35246
subst 35197 35199 35146 35218 35247
refl 35194
law 35249
subst 35196 35193 35146 35248 35250
+ 1 34998
= 34999 35252
+ 1407 35193
refl 35254
law 35255
subst 35253 1407 26670 35074 35256
subst 35007 35194 35147 35251 35257
subst 35007 35147 35010 35192 35258
subst 35007 35010 35011 35144 35259
subst 35001 118 17 35006 35260
subst 34991 8068 132 34996 35261
mp 34987 34988 35262
intro 35263
mp 34984 2169 35264
intro 35265
gen 35266
mp 121 2169 35267
intro 35268
dne 35269
mp 34979 2169 35270
intro 35271
gen 35272
mp 136 2169 35273
intro 35274
dne 35275
intro 35276
intro 35277
gen 35278
gen 35279
gen 35280
gen 35281
mp 163 34974 35282
intro 35283
+ 1359 1
= 35285 138
imp 35286 89
all 35287
imp 35288 89
+ 7965 1
= 35290 1359
imp 35291 89
all 35292
imp 35293 89
+ 1359 8
= 35295 138
spec 35292 8 2169
+ 7965 18
= 35298 13166
= 35298 29694
= 35298 1
+ 5 7961
+ 1 35302
+ 8068 118
+ 26394 8101
= 1 35305
= 35305 1
+ 29419 13166
+ 7685 29412
= 35309 1
+ 1 7961
+ 5 35311
spec 32 7961 34917
+ 319 13166
+ 5 35314
+ 348 29412
+ 17 35316
= 35317 25
= 35316 1
+ 1 1359
+ 5 7965
= 35321 8
refl 35320
law 35323
subst 35322 1359 7961 7971 35324
spec 7951 1 7952
spec 7887 117 35326
subst 35319 35320 35311 35325 35327
refl 35315
law 35329
subst 35318 35314 35311 35328 35330
+ 7685 1
+ 17 7885
= 35332 35333
spec 34927 319 34928
spec 35334 13166 35335
subst 35310 35315 35312 35331 35336
subst 35310 35312 35303 35313 35337
+ 29419 118
+ 7685 8101
= 35340 35332
refl 35339
law 35342
subst 35341 118 13166 34469 35343
+ 1 8101
= 35305 35345
refl 35304
law 35347
subst 35346 8068 29419 35138 35348
subst 35307 35339 35308 35344 35349
subst 35307 35308 35303 35338 35350
subst 35306 35304 35303 35351 35348
+ 7961 13
+ 9803 29513
= 35354 1
+ 1 29419
+ 117 35356
+ 5 7685
+ 132 35358
= 35359 1
+ 117 29419
+ 1 35361
+ 132 7685
+ 5 35363
= 35364 8
+ 132 25
= 35366 34924
spec 8235 5 8236
spec 35367 319 35368
refl 35362
law 35370
subst 35365 35361 35302 35369 35371
spec 8235 1 8236
spec 27303 29419 35373
subst 35360 35362 35303 35372 35374
+ 319 13
+ 117 35376
+ 348 29513
+ 132 35378
= 35379 133
= 35378 1
+ 1 8068
+ 5 26394
= 35383 8
refl 35382
law 35385
subst 35384 8068 29419 35138 35386
spec 7887 5 35326
subst 35381 35382 35356 35387 35388
refl 35377
law 35390
subst 35380 35376 35356 35389 35391
+ 9803 1
= 35393 7946
spec 8072 319 8073
spec 35394 13 35395
subst 35355 35377 35357 35392 35396
subst 35355 35357 35303 35375 35397
+ 7961 8
+ 9803 18
= 35400 35393
refl 35399
law 35402
subst 35401 8 13 30319 35403
+ 1 18
= 35298 35405
refl 35295
law 35407
subst 35406 1359 7961 7971 35408
subst 35301 35399 35353 35404 35409
subst 35301 35353 35303 35398 35410
subst 35301 35303 35304 35352 35411
subst 35300 118 17 35006 35412
subst 35299 8068 132 34996 35413
mp 35296 35297 35414
intro 35415
mp 35294 2169 35416
intro 35417
gen 35418
mp 121 2169 35419
intro 35420
dne 35421
mp 35289 2169 35422
intro 35423
gen 35424
mp 136 2169 35425
intro 35426
dne 35427
intro 35428
intro 35429
gen 35430
gen 35431
gen 35432
gen 35433
mp 150 35284 35434
intro 35435
= 8103 17
spec 30793 8 2169
+ 319 18
= 35439 1
= 35439 13
= 1 13089
refl 8101
law 35443
subst 35442 8101 117 2169 35444
subst 7517 117 8101 35445 7525
+ 1 29412
+ 13089 5
= 1 35448
= 35448 1
+ 12946 5
= 35451 1
+ 5 8155
spec 32 132 34917
+ 17 8068
= 35455 25
spec 9321 1 9322
refl 27302
law 35458
subst 35456 133 8155 35457 35459
+ 17 7881
= 29567 35461
spec 34927 132 34928
spec 35462 1 35463
subst 35452 27302 35453 35460 35464
subst 35452 35453 35447 35454 35465
= 35448 13
spec 9321 5 9322
refl 8102
law 35469
subst 35467 8101 29412 35468 35470
subst 35450 34948 35447 35466 35471
subst 35449 8102 35447 35472 35470
+ 132 13
+ 319 29513
= 35475 1
+ 5 13089
= 35477 8
refl 35345
law 35479
subst 35478 8101 29412 35468 35480
spec 7888 1 7889
spec 8234 5 35482
subst 35476 35345 35447 35481 35483
= 35439 7881
refl 8103
law 35486
subst 35485 8 13 30319 35487
subst 35440 35474 35447 35484 35488
subst 35440 35447 8102 35473 35489
subst 35441 8101 117 35446 35490
subst 35440 118 17 35006 35491
mp 35437 35438 35492
intro 35493
mp 30795 2169 35494
intro 35495
gen 35496
mp 121 2169 35497
intro 35498
dne 35499
mp 29609 2169 35500
intro 35501
gen 35502
mp 121 2169 35503
intro 35504
dne 35505
intro 35506
intro 35507
gen 35508
gen 35509
gen 35510
mp 131 35436 35511
intro 35512
= 27462 1
spec 111 0 2169
= 29802 1
subst 35516 5 1 2169 27464
mp 35514 35515 35517
intro 35518
intro 35519
gen 35520
gen 35521
mp 116 35513 35522
intro 35523
= 34481 198
spec 105 51 2169
= 1 6
subst 35527 198 221 34502 34678
subst 34486 221 198 35528 34483
mp 35525 35526 35529
intro 35530
gen 35531
mp 108 35524 35532
intro 35533
spec 100 1 2169
mp 3 35535 27518
intro 35536
gen 35537
mp 103 35534 35538
intro 35539
= 34487 1
spec 95 0 2169
mp 35541 35542 34492
intro 35543
gen 35544
mp 98 35540 35545
intro 35546
= 27455 0
spec 90 0 2169
mp 35548 35549 27473
intro 35550
gen 35551
mp 93 35547 35552
intro 35553
* 69 198
* 5 198
* 17 35556
= 35555 35557
imp 84 35558
all 35559
* 59 0
* 5 27455
= 35561 35562
ind 84
* 69 0
= 35565 1
= 1297 70
= 1 27458
refl 27455
law 35569
subst 35568 27455 0 27473 35570
refl 27458
law 35572
subst 35567 0 27455 35571 35573
= 1 1297
subst 35575 27458 0 27529 35573
subst 30703 27458 35562 35574 35576
mul0 59
law 35578
subst 35566 0 35562 35577 35579
mp 35563 35564 35580
* 1377 6
= 35582 1
+ 82 69
* 1377 5
+ 35585 1377
= 35586 1
+ 83 69
* 117 69
+ 35589 1377
= 35590 1
+ 59 5
* 17 35592
+ 69 17
* 117 35594
= 35595 975
* 17 6
= 1 35597
mulS 5 1
law 35599
refl 35556
law 35601
subst 35598 35556 35592 35600 35602
refl 35593
law 35604
subst 35596 35592 35556 35603 35605
= 1 35595
+ 69 1
* 117 35608
+ 35589 975
= 35609 35610
spec 16908 59 16909
spec 35611 5 35612
subst 35607 35593 35588 35613 35605
subst 35591 35593 35557 35606 35614
+ 1 1377
= 35586 35616
refl 35584
law 35618
subst 35617 82 83 2169 35619
subst 35587 35588 35557 35615 35620
mulS 69 1
law 35622
subst 35583 35584 35557 35621 35623
intro 35624
gen 35625
mp 35560 35581 35626
gen 35627
gen 35628
mp 87 35554 35629
intro 35630
* 1069 5
= 35632 1
* 1 18
* 5 1069
= 35635 1
+ 26725 64
+ 26727 26865
= 35638 1
+ 70 64
+ 153 26865
= 35641 30671
spec 66 1 2169
spec 65 5 35643
refl 35640
law 35645
subst 35642 64 59 35644 35646
+ 1 26865
= 35638 35648
spec 65 17 35643
refl 35637
law 35651
subst 35649 26725 70 35650 35652
subst 35639 35640 77 35647 35653
* 5 118
+ 26727 59
= 35655 35656
spec 74 1 2169
spec 73 17 35658
spec 35657 5 35659
subst 35636 35637 77 35654 35660
* 1069 1
* 1 1069
= 35662 35663
spec 66 18 2169
spec 35664 1 35665
subst 35633 35634 77 35661 35666
gen 35667
gen 35668
gen 35669
mp 81 35631 35670
intro 35671
* 17 34702
* 17 198
+ 69 35674
= 35673 35675
imp 72 35676
all 35677
* 5 34487
+ 59 27458
= 35679 35680
ind 72
* 17 27462
= 35683 1
= 69 1
+ 59 0
+ 69 0
= 35687 35608
refl 35686
law 35689
subst 35688 0 27458 35576 35690
= 1 35687
add0 59
law 35693
subst 35692 35686 59 35694 35690
subst 35685 35686 35680 35691 35695
= 35683 70
refl 35679
law 35698
subst 35697 34487 1 34492 35699
subst 35684 59 35680 35696 35700
mp 35681 35682 35701
* 117 34716
= 35703 1
* 17 9
s 18
* 117 35706
= 35707 1
+ 68 17
* 117 18
+ 35710 117
= 35711 1
+ 71 17
+ 1377 153
+ 35714 117
= 35715 1
+ 70 17
+ 69 35717
+ 153 117
+ 1377 35719
+ 1377 1
= 35720 35721
* 117 6
= 1 35723
mulS 17 1
law 35725
refl 35674
law 35727
subst 35724 35674 35717 35726 35728
refl 35718
law 35730
subst 35722 35717 35674 35729 35731
+ 35714 1
+ 1377 30671
= 35733 35734
+ 16851 5
+ 35736 1
+ 16851 8
= 35737 35738
all 35739
spec 23 69 2169
spec 35740 70 35741
spec 35735 17 35742
subst 35716 35718 35675 35732 35743
= 35711 13166
refl 35709
law 35746
subst 35745 68 71 2169 35747
subst 35712 35713 35675 35744 35748
mulS 17 8
law 35750
subst 35708 35709 35675 35749 35751
= 35703 975
addS 5 1
law 35754
refl 35673
law 35756
subst 35753 34702 9 35755 35757
subst 35704 35705 35675 35752 35758
intro 35759
gen 35760
mp 35678 35702 35761
gen 35762
gen 35763
mp 75 35672 35764
intro 35765
= 35556 34095
imp 65 35767
all 35768
= 27455 48
ind 65
= 27458 1
* 0 5
= 1 35773
spec 49 1 2169
refl 48
law 35776
subst 35774 48 0 35775 35777
subst 35772 0 48 35778 27473
mp 35770 35771 35779
= 35597 1
= 35594 1
+ 64 5
* 6 17
= 1 35784
spec 62 1 2169
spec 61 5 35786
refl 34095
law 35788
subst 35785 34095 35783 35787 35789
= 35594 42
refl 35592
law 35792
subst 35791 59 64 2169 35793
subst 35782 35783 34095 35790 35794
subst 35781 35592 34095 35795 35600
intro 35796
gen 35797
mp 35769 35780 35798
gen 35799
mp 67 35766 35800
intro 35801
* 6 198
+ 35556 198
= 35803 35804
imp 61 35805
all 35806
+ 27455 0
= 34213 35808
ind 61
= 34217 1
+ 27458 0
= 1 35812
add0 27455
law 35814
refl 35808
law 35816
subst 35813 35808 27455 35815 35817
subst 30703 27455 35808 35818 35571
subst 35811 0 35808 35819 34221
mp 35809 35810 35820
* 173 6
= 35822 1
* 173 5
+ 35824 173
= 35825 1
+ 60 6
+ 69 5
+ 35828 173
= 35829 1
+ 60 5
s 35831
+ 35828 17
s 35833
= 35834 1
+ 35592 1
s 35836
+ 35594 5
s 35838
= 35839 1
+ 35592 198
+ 35594 6
= 35842 34704
refl 35841
law 35844
subst 35843 35592 35556 35603 35845
= 1 35842
addS 35592 1
law 35848
subst 35847 35841 35837 35849 35845
subst 35840 35841 35804 35846 35850
= 35834 198
+ 35828 1
+ 35608 5
= 35853 35854
+ 1377 5
+ 35856 1
+ 35721 5
= 35857 35858
all 35859
spec 29 59 2169
spec 35860 1 35861
spec 35855 5 35862
refl 35832
law 35864
subst 35852 35831 35836 35863 35865
subst 35835 35837 35804 35851 35866
addS 60 5
law 35868
subst 35830 35832 35804 35867 35869
= 35825 34708
subst 35871 58 60 2169 34362
subst 35826 35827 35804 35870 35872
mulS 6 1
law 35874
subst 35823 34360 35804 35873 35875
intro 35876
gen 35877
mp 35807 35821 35878
gen 35879
mp 63 35802 35880
intro 35881
* 51 198
= 35883 198
imp 56 35884
all 35885
* 51 0
= 35887 0
ind 56
mul0 51
law 35890
mp 35888 35889 35891
* 51 6
= 35893 1
+ 55 51
+ 304 51
= 35896 1
+ 55 0
s 35898
+ 304 0
s 35900
= 35901 1
s 55
= 305 198
refl 35903
law 35905
subst 35904 55 1 2169 35906
= 35901 198
add0 55
law 35909
refl 35899
law 35911
subst 35908 35898 55 35910 35912
subst 35902 35903 198 35907 35913
addS 55 0
law 35915
subst 35897 35899 198 35914 35916
mulS 51 1
law 35918
subst 35894 35895 198 35917 35919
intro 35920
gen 35921
mp 35886 35892 35922
mp 57 35882 35923
intro 35924
= 27454 1
+ 27455 1
+ 27458 5
= 35928 1
= 35928 13
refl 35927
law 35931
subst 35930 27455 0 27473 35932
subst 35929 2 1 27518 35933
mulS 1 0
law 35935
subst 35926 35927 1 35934 35936
gen 35937
mp 54 35925 35938
intro 35939
* 0 198
= 35941 0
imp 49 35942
all 35943
= 14185 0
ind 49
mp 35945 35946 14220
* 0 6
= 35948 1
+ 48 0
+ 35773 0
= 35951 1
add0 48
law 35953
subst 35952 48 0 2169 35954
mulS 0 1
law 35956
subst 35949 35950 0 35955 35957
intro 35958
gen 35959
mp 35944 35947 35960
mp 50 35940 35961
intro 35962
= 118 25
imp 35964 31931
= 133 8
imp 35966 4665
all 35967
spec 40 17 2169
spec 35968 5 35969
spec 35965 1 35970
= 1096 1
spec 14 5 34482
subst 35972 13 8 35973 2169
subst 29791 42 8 35974 29084
mp 36 35971 35975
intro 35976
gen 35977
gen 35978
gen 35979
mp 47 35963 35980
intro 35981
+ 17 198
= 35983 34702
imp 35984 37
imp 38 35985
all 35986
= 27462 34487
imp 35988 109
ind 38
subst 35516 34487 1 34492 2169
subst 1212 27462 1 35991 29912
intro 35992
mp 35989 35990 35993
= 34800 9
inj 25 8
law 35996
+ 117 6
= 35998 1
subst 35999 34702 9 35755 2169
= 1 35998
addS 17 1
law 36002
refl 35983
law 36004
subst 36001 35983 34800 36003 36005
subst 34803 35983 9 36000 36006
mp 35995 35997 36007
mp 36 2169 36008
intro 36009
intro 36010
gen 36011
mp 35987 35994 36012
gen 36013
gen 36014
mp 41 35982 36015
intro 36016
+ 117 18
= 36018 1
+ 1069 5
= 36020 1
+ 29513 1
+ 17 118
= 1086 36023
spec 34927 17 34928
spec 36024 1 36025
= 36020 13
refl 19
law 36028
subst 36027 18 29513 29527 36029
subst 36021 36022 31 36026 36030
= 1 36020
+ 1069 1
+ 117 25
= 36033 36034
spec 8105 5 8106
spec 36035 1 36036
subst 36032 19 20 36037 36029
subst 36019 19 31 36031 36038
gen 36039
gen 36040
gen 36041
mp 35 36017 36042
intro 36043
+ 17 13
+ 140 17
= 1 36046
spec 8105 1 8106
spec 34926 5 36048
refl 26
law 36050
subst 36047 26 36045 36049 36051
= 36018 118
refl 20
law 36054
subst 36053 8 13 30319 36055
subst 36019 36045 26 36052 36056
subst 36021 20 26 36057 36037
gen 36058
gen 36059
gen 36060
mp 30 36044 36061
intro 36062
+ 18 198
+ 17 34702
= 36064 36065
imp 21 36066
all 36067
+ 8 0
+ 5 34487
= 36069 36070
ind 21
+ 18 0
= 36073 1
= 18 25
= 1 27462
refl 34487
law 36077
subst 36076 34487 1 34492 36078
subst 36075 1 34487 36079 29914
add0 8
law 36081
subst 36074 8 36070 36080 36082
mp 36071 36072 36083
+ 1069 6
= 36085 1
s 19
s 36020
= 36088 1
s 20
s 36018
= 36091 1
+ 17 9
+ 117 35706
= 36094 118
= 1 34716
subst 36096 34702 9 35755 34773
refl 36093
law 36098
subst 36095 9 34702 36097 36099
= 1 36094
addS 17 8
law 36102
subst 36101 36093 36090 36103 36099
subst 36092 36093 36065 36100 36104
= 36088 198
refl 36087
law 36107
subst 36106 19 20 2169 36108
subst 36089 36090 36065 36105 36109
addS 18 1
law 36111
subst 36086 36087 36065 36110 36112
intro 36113
gen 36114
mp 36068 36084 36115
gen 36116
gen 36117
mp 24 36063 36118
intro 36119
+ 198 5
= 34702 36121
imp 14 36122
all 36123
= 34487 2
ind 14
= 1 30354
refl 2
law 36128
subst 36127 2 1 27518 36129
subst 35514 1 2 36130 34492
mp 36125 36126 36131
= 35706 1
s 13
+ 6 17
= 1 36135
spec 11 1 2169
spec 10 5 36137
refl 36121
law 36139
subst 36136 36121 36134 36138 36140
= 35706 198
refl 9
law 36143
subst 36142 8 13 2169 36144
subst 36133 36134 36121 36141 36145
subst 34717 9 36121 36146 35755
intro 36147
gen 36148
mp 36124 36132 36149
gen 36150
mp 16 36120 36151
intro 36152
+ 6 198
s 34702
= 36154 36155
imp 10 36156
all 36157
+ 198 0
= 36159 34488
ind 10
+ 6 0
= 36162 1
subst 34655 1 34487 36079 34678
add0 198
law 36165
subst 36163 198 34488 36164 36166
mp 36160 36161 36167
+ 173 6
= 36169 1
s 7
s 34718
= 36172 1
s 9
s 35706
= 36175 198
refl 36174
law 36177
subst 36176 9 34702 36097 36178
= 36172 198
refl 36171
law 36181
subst 36180 7 9 2169 36182
subst 36173 36174 36155 36179 36183
addS 6 1
law 36185
subst 36170 36171 36155 36184 36186
intro 36187
gen 36188
mp 36158 36168 36189
gen 36190
mp 12 36153 36191
intro 36192
+ 0 198
= 36194 198
imp 3 36195
all 36196
+ 0 0
= 36198 0
ind 3
add0 0
law 36201
mp 36199 36200 36202
+ 0 6
= 36204 1
s 2
s 30354
= 36207 198
refl 36206
law 36209
subst 36208 2 1 2169 36210
addS 0 1
law 36212
subst 36205 36206 198 36211 36213
intro 36214
gen 36215
mp 36197 36203 36216
mp 4 36193 36217"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 12
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 5
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 6
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 1
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 1
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 1
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 2
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 12 result3
    (link Peanis.Theory.pa target part3.rest 5 result4
    (link Peanis.Theory.pa target part4.rest 6 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 1 result7
    (link Peanis.Theory.pa target part7.rest 1 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 1 result11
    (link Peanis.Theory.pa target part11.rest 2 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n8) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)) → False)) → False) → False)) → False) → ((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n0) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, ((((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))) → False)) → False) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, ((((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n8) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)) → False)) → False) → False)) → False) → ((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n0) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, ((((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))) → False)) → False) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, ((((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n13) + n18) = n4) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n13) * n10))) → False)) → False) → (((∀ n18 : Nat, ((n9 = ((n18 * (Nat.succ ((Nat.succ n13) * n10))) + n14)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ n13) * n12))) + n15)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n10))) → False)) → False) → (((∀ n18 : Nat, ((n9 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n10))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n17)) → False)) → False) → False)) → False) → ((((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n0) → False)) → False) → (((∀ n18 : Nat, ((((Nat.succ n17) + n18) = n0) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, ((((((Nat.succ (Nat.succ 0)) * n14) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n15)) + (n0 * n18)) = (n16 + (n0 * n19))) → False)) → False) → False)) → False) → (((∀ n18 : Nat, (((∀ n19 : Nat, ((((n14 + ((Nat.succ (Nat.succ 0)) * n15)) + (n0 * n18)) = (n17 + (n0 * n19))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n13 : Nat, ((((Nat.succ n5) + n13) = (Nat.succ ((Nat.succ n4) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n4) * n10))) + n5)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n6) + n13) = (Nat.succ ((Nat.succ n4) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n4) * n12))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (n1 + n4)) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n13) * n10))) → False)) → False) → (((∀ n18 : Nat, ((n9 = ((n18 * (Nat.succ ((Nat.succ n13) * n10))) + n14)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ n13) * n12))) + n15)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n10))) → False)) → False) → (((∀ n18 : Nat, ((n9 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n10))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n17)) → False)) → False) → False)) → False) → ((((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n0) → False)) → False) → (((∀ n18 : Nat, ((((Nat.succ n17) + n18) = n0) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, ((((((Nat.succ (Nat.succ 0)) * n14) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n15)) + (n0 * n18)) = (n16 + (n0 * n19))) → False)) → False) → False)) → False) → (((∀ n18 : Nat, (((∀ n19 : Nat, ((((n14 + ((Nat.succ (Nat.succ 0)) * n15)) + (n0 * n18)) = (n17 + (n0 * n19))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n13 : Nat, ((((Nat.succ n7) + n13) = (Nat.succ ((Nat.succ (n1 + n4)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (n1 + n4)) * n10))) + n7)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ (n1 + n4)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (n1 + n4)) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((((n2 * n5) + ((Nat.succ (Nat.succ (Nat.succ 0))) * (n3 * n6))) + (n0 * n9)) = (n7 + (n0 * n10))) → False)) → False) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n2 * n6) + (n3 * n5)) + (n0 * n9)) = (n8 + (n0 * n10))) → False)) → False) → False)) → False) → False)) → False))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n8) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)) → False)) → False) → False)) → False) → ((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n0) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, ((((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))) → False)) → False) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, ((((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((n2 * n2) + (n0 * n4)) = (((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * (n3 * n3))) + (n0 * n5))) → False)) → False) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n11) + n16) = n2) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n11) * n8))) → False)) → False) → (((∀ n16 : Nat, ((n7 = ((n16 * (Nat.succ ((Nat.succ n11) * n8))) + n12)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n16 : Nat, ((n9 = ((n16 * (Nat.succ ((Nat.succ n11) * n10))) + n13)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) → False)) → False) → (((∀ n16 : Nat, ((n7 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n16 : Nat, ((n9 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + n15)) → False)) → False) → False)) → False) → ((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n0) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n0) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, ((((((Nat.succ (Nat.succ 0)) * n12) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n13)) + (n0 * n16)) = (n14 + (n0 * n17))) → False)) → False) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, ((((n12 + ((Nat.succ (Nat.succ 0)) * n13)) + (n0 * n16)) = (n15 + (n0 * n17))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n11 : Nat, ((((Nat.succ n3) + n11) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n2) * n8))) + n3)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n4) + n11) = (Nat.succ ((Nat.succ n2) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (n2 + n1)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n11) * n8))) → False)) → False) → (((∀ n16 : Nat, ((n7 = ((n16 * (Nat.succ ((Nat.succ n11) * n8))) + n12)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n16 : Nat, ((n9 = ((n16 * (Nat.succ ((Nat.succ n11) * n10))) + n13)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) → False)) → False) → (((∀ n16 : Nat, ((n7 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n16 : Nat, ((n9 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + n15)) → False)) → False) → False)) → False) → ((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n0) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n0) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, ((((((Nat.succ (Nat.succ 0)) * n12) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n13)) + (n0 * n16)) = (n14 + (n0 * n17))) → False)) → False) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, ((((n12 + ((Nat.succ (Nat.succ 0)) * n13)) + (n0 * n16)) = (n15 + (n0 * n17))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n11 : Nat, ((((Nat.succ n3) + n11) = (Nat.succ ((Nat.succ (n2 + n1)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (n2 + n1)) * n8))) + n3)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n4) + n11) = (Nat.succ ((Nat.succ (n2 + n1)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (n2 + n1)) * n10))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n11) + n16) = n1) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n11) * n8))) → False)) → False) → (((∀ n16 : Nat, ((n7 = ((n16 * (Nat.succ ((Nat.succ n11) * n8))) + n12)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n16 : Nat, ((n9 = ((n16 * (Nat.succ ((Nat.succ n11) * n10))) + n13)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) → False)) → False) → (((∀ n16 : Nat, ((n7 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n16 : Nat, ((n9 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + n15)) → False)) → False) → False)) → False) → ((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n0) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n0) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, ((((((Nat.succ (Nat.succ 0)) * n12) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n13)) + (n0 * n16)) = (n14 + (n0 * n17))) → False)) → False) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, ((((n12 + ((Nat.succ (Nat.succ 0)) * n13)) + (n0 * n16)) = (n15 + (n0 * n17))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n11 : Nat, ((((Nat.succ n5) + n11) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 = (Nat.succ 0)) → ((n6 = 0) → False)) → False)))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n11) + n16) = n1) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n11) * n8))) → False)) → False) → (((∀ n16 : Nat, ((n7 = ((n16 * (Nat.succ ((Nat.succ n11) * n8))) + n12)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n16 : Nat, ((n9 = ((n16 * (Nat.succ ((Nat.succ n11) * n10))) + n13)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) → False)) → False) → (((∀ n16 : Nat, ((n7 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n16 : Nat, ((n9 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + n15)) → False)) → False) → False)) → False) → ((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n0) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n0) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, ((((((Nat.succ (Nat.succ 0)) * n12) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n13)) + (n0 * n16)) = (n14 + (n0 * n17))) → False)) → False) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, ((((n12 + ((Nat.succ (Nat.succ 0)) * n13)) + (n0 * n16)) = (n15 + (n0 * n17))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n1) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n11) + n16) = n2) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n11) * n8))) → False)) → False) → (((∀ n16 : Nat, ((n7 = ((n16 * (Nat.succ ((Nat.succ n11) * n8))) + n12)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n16 : Nat, ((n9 = ((n16 * (Nat.succ ((Nat.succ n11) * n10))) + n13)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) → False)) → False) → (((∀ n16 : Nat, ((n7 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n16 : Nat, ((n9 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + n15)) → False)) → False) → False)) → False) → ((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n0) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n0) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, ((((((Nat.succ (Nat.succ 0)) * n12) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n13)) + (n0 * n16)) = (n14 + (n0 * n17))) → False)) → False) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, ((((n12 + ((Nat.succ (Nat.succ 0)) * n13)) + (n0 * n16)) = (n15 + (n0 * n17))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n11 : Nat, ((((Nat.succ n3) + n11) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n2) * n8))) + n3)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n4) + n11) = (Nat.succ ((Nat.succ n2) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (n2 + n1)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n11) * n8))) → False)) → False) → (((∀ n16 : Nat, ((n7 = ((n16 * (Nat.succ ((Nat.succ n11) * n8))) + n12)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n16 : Nat, ((n9 = ((n16 * (Nat.succ ((Nat.succ n11) * n10))) + n13)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) → False)) → False) → (((∀ n16 : Nat, ((n7 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n16 : Nat, ((n9 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + n15)) → False)) → False) → False)) → False) → ((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n0) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n0) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, ((((((Nat.succ (Nat.succ 0)) * n12) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n13)) + (n0 * n16)) = (n14 + (n0 * n17))) → False)) → False) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, ((((n12 + ((Nat.succ (Nat.succ 0)) * n13)) + (n0 * n16)) = (n15 + (n0 * n17))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n11 : Nat, ((((Nat.succ n5) + n11) = (Nat.succ ((Nat.succ (n2 + n1)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (n2 + n1)) * n8))) + n5)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (n2 + n1)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (n2 + n1)) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 = n5) → ((n4 = n6) → False)) → False)))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n8) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)))) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) ∧ (∃ n13 : Nat, (((Nat.succ n12) + n13) = n0))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))))) ∧ (∃ n13 : Nat, (∃ n14 : Nat, (((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))))))))))))))))) ∧ (((∃ n8 : Nat, (((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)))))))))))) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) ∧ (∃ n4 : Nat, (((Nat.succ n3) + n4) = n0))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n8) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)))) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) ∧ (∃ n13 : Nat, (((Nat.succ n12) + n13) = n0))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))))) ∧ (∃ n13 : Nat, (∃ n14 : Nat, (((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))))))))))))))))) ∧ (((∃ n8 : Nat, (((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)))))))))))) → (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ (((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n13) + n18) = n4)) → (((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n13) * n10)))) ∧ (∃ n18 : Nat, (n9 = ((n18 * (Nat.succ ((Nat.succ n13) * n10))) + n14)))) → (((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ n13) * n12))) + n15)))) → (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n10)))) ∧ (∃ n18 : Nat, (n9 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n10))) + n16)))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n17)))) → (((∃ n18 : Nat, (((Nat.succ n16) + n18) = n0)) ∧ (∃ n18 : Nat, (((Nat.succ n17) + n18) = n0))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((((Nat.succ (Nat.succ 0)) * n14) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n15)) + (n0 * n18)) = (n16 + (n0 * n19))))) ∧ (∃ n18 : Nat, (∃ n19 : Nat, (((n14 + ((Nat.succ (Nat.succ 0)) * n15)) + (n0 * n18)) = (n17 + (n0 * n19))))))))))))))))) ∧ (((∃ n13 : Nat, (((Nat.succ n5) + n13) = (Nat.succ ((Nat.succ n4) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n4) * n10))) + n5)))) ∧ ((∃ n13 : Nat, (((Nat.succ n6) + n13) = (Nat.succ ((Nat.succ n4) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n4) * n12))) + n6)))))))))))) → ((∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ (((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (n1 + n4))) → (((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n13) * n10)))) ∧ (∃ n18 : Nat, (n9 = ((n18 * (Nat.succ ((Nat.succ n13) * n10))) + n14)))) → (((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ n13) * n12))) + n15)))) → (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n10)))) ∧ (∃ n18 : Nat, (n9 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n10))) + n16)))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n17)))) → (((∃ n18 : Nat, (((Nat.succ n16) + n18) = n0)) ∧ (∃ n18 : Nat, (((Nat.succ n17) + n18) = n0))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((((Nat.succ (Nat.succ 0)) * n14) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n15)) + (n0 * n18)) = (n16 + (n0 * n19))))) ∧ (∃ n18 : Nat, (∃ n19 : Nat, (((n14 + ((Nat.succ (Nat.succ 0)) * n15)) + (n0 * n18)) = (n17 + (n0 * n19))))))))))))))))) ∧ (((∃ n13 : Nat, (((Nat.succ n7) + n13) = (Nat.succ ((Nat.succ (n1 + n4)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (n1 + n4)) * n10))) + n7)))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ (n1 + n4)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (n1 + n4)) * n12))) + n8)))))))))))) → ((∃ n9 : Nat, (∃ n10 : Nat, ((((n2 * n5) + ((Nat.succ (Nat.succ (Nat.succ 0))) * (n3 * n6))) + (n0 * n9)) = (n7 + (n0 * n10))))) ∧ (∃ n9 : Nat, (∃ n10 : Nat, ((((n2 * n6) + (n3 * n5)) + (n0 * n9)) = (n8 + (n0 * n10)))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n8) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)))) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) ∧ (∃ n13 : Nat, (((Nat.succ n12) + n13) = n0))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))))) ∧ (∃ n13 : Nat, (∃ n14 : Nat, (((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))))))))))))))))) ∧ (((∃ n8 : Nat, (((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)))))))))))) → (∃ n4 : Nat, (∃ n5 : Nat, (((n2 * n2) + (n0 * n4)) = (((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * (n3 * n3))) + (n0 * n5)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n11) + n16) = n2)) → (((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n11) * n8)))) ∧ (∃ n16 : Nat, (n7 = ((n16 * (Nat.succ ((Nat.succ n11) * n8))) + n12)))) → (((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n16 : Nat, (n9 = ((n16 * (Nat.succ ((Nat.succ n11) * n10))) + n13)))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8)))) ∧ (∃ n16 : Nat, (n7 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n16 : Nat, (n9 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + n15)))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = n0)) ∧ (∃ n16 : Nat, (((Nat.succ n15) + n16) = n0))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n13)) + (n0 * n16)) = (n14 + (n0 * n17))))) ∧ (∃ n16 : Nat, (∃ n17 : Nat, (((n12 + ((Nat.succ (Nat.succ 0)) * n13)) + (n0 * n16)) = (n15 + (n0 * n17))))))))))))))))) ∧ (((∃ n11 : Nat, (((Nat.succ n3) + n11) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n2) * n8))) + n3)))) ∧ ((∃ n11 : Nat, (((Nat.succ n4) + n11) = (Nat.succ ((Nat.succ n2) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n4)))))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (n2 + n1))) → (((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n11) * n8)))) ∧ (∃ n16 : Nat, (n7 = ((n16 * (Nat.succ ((Nat.succ n11) * n8))) + n12)))) → (((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n16 : Nat, (n9 = ((n16 * (Nat.succ ((Nat.succ n11) * n10))) + n13)))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8)))) ∧ (∃ n16 : Nat, (n7 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n16 : Nat, (n9 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + n15)))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = n0)) ∧ (∃ n16 : Nat, (((Nat.succ n15) + n16) = n0))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n13)) + (n0 * n16)) = (n14 + (n0 * n17))))) ∧ (∃ n16 : Nat, (∃ n17 : Nat, (((n12 + ((Nat.succ (Nat.succ 0)) * n13)) + (n0 * n16)) = (n15 + (n0 * n17))))))))))))))))) ∧ (((∃ n11 : Nat, (((Nat.succ n3) + n11) = (Nat.succ ((Nat.succ (n2 + n1)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (n2 + n1)) * n8))) + n3)))) ∧ ((∃ n11 : Nat, (((Nat.succ n4) + n11) = (Nat.succ ((Nat.succ (n2 + n1)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (n2 + n1)) * n10))) + n4)))))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n11) + n16) = n1)) → (((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n11) * n8)))) ∧ (∃ n16 : Nat, (n7 = ((n16 * (Nat.succ ((Nat.succ n11) * n8))) + n12)))) → (((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n16 : Nat, (n9 = ((n16 * (Nat.succ ((Nat.succ n11) * n10))) + n13)))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8)))) ∧ (∃ n16 : Nat, (n7 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n16 : Nat, (n9 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + n15)))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = n0)) ∧ (∃ n16 : Nat, (((Nat.succ n15) + n16) = n0))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n13)) + (n0 * n16)) = (n14 + (n0 * n17))))) ∧ (∃ n16 : Nat, (∃ n17 : Nat, (((n12 + ((Nat.succ (Nat.succ 0)) * n13)) + (n0 * n16)) = (n15 + (n0 * n17))))))))))))))))) ∧ (((∃ n11 : Nat, (((Nat.succ n5) + n11) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n6)))))))))))) → ((n5 = (Nat.succ 0)) ∧ (n6 = 0))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → ((∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n11) + n16) = n1)) → (((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n11) * n8)))) ∧ (∃ n16 : Nat, (n7 = ((n16 * (Nat.succ ((Nat.succ n11) * n8))) + n12)))) → (((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n16 : Nat, (n9 = ((n16 * (Nat.succ ((Nat.succ n11) * n10))) + n13)))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8)))) ∧ (∃ n16 : Nat, (n7 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n16 : Nat, (n9 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + n15)))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = n0)) ∧ (∃ n16 : Nat, (((Nat.succ n15) + n16) = n0))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n13)) + (n0 * n16)) = (n14 + (n0 * n17))))) ∧ (∃ n16 : Nat, (∃ n17 : Nat, (((n12 + ((Nat.succ (Nat.succ 0)) * n13)) + (n0 * n16)) = (n15 + (n0 * n17))))))))))))))))) ∧ (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n1) * n8))) + (Nat.succ 0))))) ∧ ((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + 0)))))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n11) + n16) = n2)) → (((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n11) * n8)))) ∧ (∃ n16 : Nat, (n7 = ((n16 * (Nat.succ ((Nat.succ n11) * n8))) + n12)))) → (((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n16 : Nat, (n9 = ((n16 * (Nat.succ ((Nat.succ n11) * n10))) + n13)))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8)))) ∧ (∃ n16 : Nat, (n7 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n16 : Nat, (n9 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + n15)))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = n0)) ∧ (∃ n16 : Nat, (((Nat.succ n15) + n16) = n0))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n13)) + (n0 * n16)) = (n14 + (n0 * n17))))) ∧ (∃ n16 : Nat, (∃ n17 : Nat, (((n12 + ((Nat.succ (Nat.succ 0)) * n13)) + (n0 * n16)) = (n15 + (n0 * n17))))))))))))))))) ∧ (((∃ n11 : Nat, (((Nat.succ n3) + n11) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n2) * n8))) + n3)))) ∧ ((∃ n11 : Nat, (((Nat.succ n4) + n11) = (Nat.succ ((Nat.succ n2) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n4)))))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (n2 + n1))) → (((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n11) * n8)))) ∧ (∃ n16 : Nat, (n7 = ((n16 * (Nat.succ ((Nat.succ n11) * n8))) + n12)))) → (((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n16 : Nat, (n9 = ((n16 * (Nat.succ ((Nat.succ n11) * n10))) + n13)))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8)))) ∧ (∃ n16 : Nat, (n7 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n16 : Nat, (n9 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + n15)))) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = n0)) ∧ (∃ n16 : Nat, (((Nat.succ n15) + n16) = n0))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n13)) + (n0 * n16)) = (n14 + (n0 * n17))))) ∧ (∃ n16 : Nat, (∃ n17 : Nat, (((n12 + ((Nat.succ (Nat.succ 0)) * n13)) + (n0 * n16)) = (n15 + (n0 * n17))))))))))))))))) ∧ (((∃ n11 : Nat, (((Nat.succ n5) + n11) = (Nat.succ ((Nat.succ (n2 + n1)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (n2 + n1)) * n8))) + n5)))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (n2 + n1)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (n2 + n1)) * n10))) + n6)))))))))))) → ((n3 = n5) ∧ (n4 = n6))))))))))))))))) :=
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
