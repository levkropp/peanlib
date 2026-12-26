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
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
+ 1 3
v n1
= 11 12
imp 13 7
all 14
imp 15 7
s 12
+ 17 3
= 18 5
imp 19 7
all 20
imp 21 7
v n3
* 1 23
s 24
= 4 25
imp 26 7
all 27
imp 28 7
v n4
* 3 25
+ 31 1
= 30 32
imp 33 7
all 34
imp 35 7
imp 36 7
imp 29 37
imp 38 7
* 1 12
s 40
= 11 41
imp 42 7
all 43
imp 44 7
* 3 41
+ 46 0
= 5 47
imp 48 7
all 49
imp 50 7
imp 51 7
imp 45 52
imp 53 7
v n5
s 55
+ 56 3
v n10
= 57 58
imp 59 7
all 60
imp 61 7
s 30
+ 63 3
v n8
* 56 65
s 66
= 64 67
imp 68 7
all 69
imp 70 7
v n9
* 3 67
+ 73 30
= 72 74
imp 75 7
all 76
imp 77 7
imp 78 7
imp 71 79
imp 80 7
s 23
+ 82 3
v n6
* 56 84
s 85
= 83 86
imp 87 7
all 88
imp 89 7
v n7
* 3 86
+ 92 23
= 91 93
imp 94 7
all 95
imp 96 7
imp 97 7
imp 90 98
imp 99 7
s 5
+ 101 3
s 56
* 103 65
s 104
= 102 105
imp 106 7
all 107
imp 108 7
* 3 105
+ 110 5
= 72 111
imp 112 7
all 113
imp 114 7
imp 115 7
imp 109 116
imp 117 7
* 103 84
s 119
= 18 120
imp 121 7
all 122
imp 123 7
* 3 120
+ 125 12
= 91 126
imp 127 7
all 128
imp 129 7
imp 130 7
imp 124 131
imp 132 7
v n12
= 102 134
imp 135 7
all 136
imp 137 7
= 18 134
imp 139 7
all 140
imp 141 7
imp 142 7
imp 138 143
imp 144 7
* 2 55
s 2
* 147 30
+ 146 148
v n13
* 150 12
+ 149 151
* 150 3
+ 23 153
= 152 154
imp 155 7
all 156
imp 157 7
imp 158 7
all 159
imp 160 7
* 2 30
+ 55 162
+ 163 151
+ 5 153
= 164 165
imp 166 7
all 167
imp 168 7
imp 169 7
all 170
imp 171 7
imp 172 7
imp 161 173
imp 174 7
imp 175 7
imp 145 176
imp 177 7
imp 133 178
imp 118 179
imp 100 180
imp 81 181
imp 62 182
all 183
all 184
all 185
all 186
all 187
* 56 23
s 189
= 4 190
imp 191 7
all 192
imp 193 7
* 3 190
+ 195 1
= 30 196
imp 197 7
all 198
imp 199 7
imp 200 7
imp 194 201
imp 202 7
* 56 12
s 204
= 11 205
imp 206 7
all 207
imp 208 7
* 3 205
+ 210 0
= 5 211
imp 212 7
all 213
imp 214 7
imp 215 7
imp 209 216
imp 217 7
imp 218 7
imp 203 219
imp 220 7
imp 221 7
imp 188 222
imp 223 7
imp 224 7
imp 54 225
imp 226 7
imp 227 7
imp 39 228
imp 229 7
imp 230 7
all 231
imp 232 7
imp 233 7
all 234
imp 235 7
imp 236 7
all 237
imp 238 7
imp 239 7
all 240
imp 241 7
imp 242 7
imp 22 243
imp 16 244
all 245
+ 12 3
* 5 5
= 247 248
imp 249 7
all 250
imp 251 7
imp 246 252
imp 10 253
all 254
all 255"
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
= 221 6
imp 222 89
all 223
imp 224 89
all 225
= 221 17
imp 227 89
all 228
imp 229 89
= 221 5
imp 231 89
all 232
imp 233 89
= 221 69
imp 235 89
all 236
imp 237 89
imp 234 238
imp 230 239
all 240
all 241
* 117 1
= 243 17
imp 244 89
all 245
imp 246 89
= 243 69
imp 248 89
all 249
imp 250 89
imp 247 251
all 252
all 253
all 254
imp 178 113
all 256
all 257
= 25 69
imp 259 89
all 260
imp 261 89
imp 234 262
all 263
all 264
= 8 117
imp 266 89
all 267
imp 268 89
= 59 17
imp 270 89
all 271
imp 272 89
imp 269 273
imp 234 274
all 275
imp 126 89
imp 276 277
imp 278 89
imp 279 89
imp 234 280
imp 281 89
imp 282 89
all 283
imp 284 89
all 285
all 286
s 117
= 7 288
imp 289 89
all 290
imp 291 89
* 288 1
+ 293 5
= 294 17
imp 295 89
all 296
imp 297 89
imp 298 89
imp 292 299
imp 300 89
imp 301 89
all 302
imp 303 89
all 304
all 305
* 173 117
s 307
= 7 308
imp 309 89
all 310
imp 311 89
* 308 1
+ 313 5
= 314 132
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
* 1 308
+ 322 5
= 132 323
imp 324 89
all 325
imp 326 89
imp 327 89
imp 312 328
imp 329 89
imp 321 330
all 331
all 332
all 333
all 334
imp 330 89
all 336
imp 337 89
all 338
all 339
all 340
imp 234 202
all 342
* 5 5
* 5 344
s 345
= 58 346
imp 347 89
all 348
imp 349 89
imp 234 350
all 351
* 117 17
* 353 59
* 153 70
= 354 355
all 356
all 357
all 358
all 359
= 221 132
imp 361 89
all 362
imp 363 89
= 8 132
imp 365 89
all 366
imp 367 89
v n5
= 59 369
imp 370 89
all 371
imp 372 89
imp 368 373
imp 234 374
all 375
= 25 117
imp 377 89
all 378
imp 379 89
= 7 17
imp 381 89
all 382
imp 383 89
* 173 369
s 385
* 386 5
* 288 369
s 388
* 389 1
s 390
= 387 391
imp 392 89
all 393
imp 394 89
imp 395 89
all 396
imp 397 89
imp 384 398
imp 380 399
imp 376 400
imp 364 401
all 402
all 403
all 404
all 405
s 70
* 5 407
+ 408 1
* 17 409
s 410
s 69
* 412 407
= 411 413
all 414
all 415
all 416
= 59 117
imp 418 89
all 419
imp 420 89
imp 209 421
imp 234 422
all 423
= 7 117
imp 425 89
all 426
imp 427 89
* 6 132
s 429
* 430 1
* 288 132
s 432
* 433 17
s 434
= 431 435
imp 436 89
all 437
imp 438 89
imp 428 439
all 440
imp 441 89
all 442
imp 443 89
imp 424 444
imp 230 445
all 446
all 447
s 293
+ 353 5
* 449 450
+ 17 451
* 1 450
+ 453 17
* 454 288
+ 455 5
= 452 456
all 457
all 458
all 459
all 460
= 174 433
imp 462 89
all 463
imp 464 89
* 1 433
+ 466 17
= 369 467
imp 468 89
all 469
imp 470 89
imp 471 89
imp 465 472
imp 473 89
* 433 1
= 475 5
imp 476 89
all 477
imp 478 89
+ 369 5
= 480 467
imp 481 89
all 482
imp 483 89
imp 484 89
imp 465 485
imp 486 89
imp 479 487
imp 474 488
all 489
all 490
all 491
all 492
all 493
= 221 117
imp 495 89
all 496
imp 497 89
= 59 132
imp 499 89
all 500
imp 501 89
imp 269 502
imp 234 503
all 504
= 5 467
imp 506 89
all 507
imp 508 89
imp 509 89
imp 465 510
imp 511 89
= 174 369
imp 513 89
all 514
imp 515 89
v n6
* 173 517
s 518
= 7 519
imp 520 89
all 521
imp 522 89
v n7
* 1 519
+ 525 5
= 524 526
imp 527 89
all 528
imp 529 89
imp 530 89
imp 523 531
imp 532 89
= 117 526
imp 534 89
all 535
imp 536 89
imp 537 89
imp 523 538
imp 539 89
imp 533 540
imp 516 541
all 542
all 543
imp 544 89
imp 512 545
imp 546 89
imp 547 89
all 548
imp 549 89
imp 269 550
imp 505 551
imp 498 552
all 553
all 554
all 555
all 556
imp 330 368
all 558
all 559
all 560
all 561
imp 205 384
all 563
all 564
s 132
+ 566 1
s 369
= 567 568
imp 569 89
all 570
imp 571 89
* 566 5
+ 573 117
= 574 369
* 566 1
+ 576 17
= 577 369
imp 578 209
imp 575 579
imp 572 580
all 581
all 582
all 583
all 584
all 585
all 586
= 174 288
imp 588 89
all 589
imp 590 89
+ 293 17
= 592 132
imp 593 89
all 594
imp 595 89
imp 596 89
imp 591 597
imp 598 89
= 294 132
imp 600 89
all 601
imp 602 89
imp 603 89
imp 292 604
imp 605 89
imp 606 109
imp 599 607
all 608
all 609
all 610
all 611
imp 330 321
all 613
all 614
all 615
all 616
= 7 433
imp 618 89
all 619
imp 620 89
+ 466 5
= 369 622
imp 623 89
all 624
imp 625 89
imp 626 89
imp 621 627
imp 628 89
imp 629 109
imp 474 630
all 631
all 632
all 633
all 634
all 635
= 133 5
imp 637 89
all 638
imp 639 89
* 173 132
s 641
= 7 642
imp 643 89
all 644
imp 645 89
* 1 642
+ 647 5
= 117 648
imp 649 89
all 650
imp 651 89
imp 652 89
imp 646 653
imp 654 89
imp 533 655
imp 516 656
all 657
all 658
imp 659 89
all 660
imp 661 89
imp 640 662
imp 276 663
imp 234 664
all 665
all 666
all 667
all 668
+ 288 1
s 573
= 670 671
imp 672 89
all 673
imp 674 89
* 1 671
+ 676 117
= 17 677
imp 678 89
all 679
imp 680 89
imp 681 89
imp 675 682
imp 683 89
= 174 517
imp 685 89
all 686
imp 687 89
* 173 524
s 689
= 7 690
imp 691 89
all 692
imp 693 89
v n8
* 1 690
+ 696 5
= 695 697
imp 698 89
all 699
imp 700 89
imp 701 89
imp 694 702
imp 703 89
imp 704 330
imp 688 705
all 706
all 707
imp 708 89
imp 684 709
imp 710 89
imp 711 89
all 712
imp 713 89
imp 714 89
all 715
imp 716 89
all 717
all 718
all 719
all 720
* 173 695
s 722
= 7 723
imp 724 89
all 725
imp 726 89
v n9
* 1 723
+ 729 5
= 728 730
imp 731 89
all 732
imp 733 89
imp 734 89
imp 727 735
imp 736 89
imp 737 533
imp 516 738
all 739
all 740
= 174 117
imp 742 89
all 743
imp 744 89
= 369 648
imp 746 89
all 747
imp 748 89
imp 749 89
imp 646 750
imp 751 89
imp 752 533
imp 745 753
imp 741 754
all 755
all 756
all 757
all 758
all 759
all 760
all 761
s 51
+ 763 1
* 51 117
s 765
= 764 766
imp 767 89
all 768
imp 769 89
* 1 766
+ 771 51
= 132 772
imp 773 89
all 774
imp 775 89
imp 776 89
imp 770 777
imp 778 89
* 51 5
s 780
= 221 781
imp 782 89
all 783
imp 784 89
* 1 781
+ 786 0
= 17 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 785 792
imp 793 89
+ 568 1
v n13
= 795 796
imp 797 89
all 798
imp 799 89
* 568 695
s 801
= 567 802
imp 803 89
all 804
imp 805 89
* 1 802
+ 807 132
= 728 808
imp 809 89
all 810
imp 811 89
imp 812 89
imp 806 813
imp 814 89
* 568 517
s 816
= 670 817
imp 818 89
all 819
imp 820 89
* 1 817
+ 822 117
= 524 823
imp 824 89
all 825
imp 826 89
imp 827 89
imp 821 828
imp 829 89
s 568
* 831 695
s 832
= 174 833
imp 834 89
all 835
imp 836 89
* 1 833
+ 838 17
= 728 839
imp 840 89
all 841
imp 842 89
imp 843 89
imp 837 844
imp 845 89
* 831 517
s 847
= 7 848
imp 849 89
all 850
imp 851 89
* 1 848
+ 853 5
= 524 854
imp 855 89
all 856
imp 857 89
imp 858 89
imp 852 859
imp 860 89
v n15
= 174 862
imp 863 89
all 864
imp 865 89
= 7 862
imp 867 89
all 868
imp 869 89
imp 870 89
imp 866 871
imp 872 89
* 763 369
s 763
* 875 132
+ 874 876
v n16
* 878 5
+ 877 879
* 878 1
+ 117 881
= 880 882
imp 883 89
all 884
imp 885 89
imp 886 89
all 887
imp 888 89
* 763 132
+ 369 890
+ 891 879
+ 17 881
= 892 893
imp 894 89
all 895
imp 896 89
imp 897 89
all 898
imp 899 89
imp 900 89
imp 889 901
imp 902 89
imp 903 89
imp 873 904
imp 905 89
imp 861 906
imp 846 907
imp 830 908
imp 815 909
imp 800 910
all 911
all 912
all 913
all 914
all 915
s 517
+ 917 1
s 695
* 919 117
s 920
= 918 921
imp 922 89
all 923
imp 924 89
* 1 921
+ 926 517
= 132 927
imp 928 89
all 929
imp 930 89
imp 931 89
imp 925 932
imp 933 89
* 919 5
s 935
= 795 936
imp 937 89
all 938
imp 939 89
* 1 936
+ 941 369
= 17 942
imp 943 89
all 944
imp 945 89
imp 946 89
imp 940 947
imp 948 89
imp 949 89
imp 934 950
imp 951 89
imp 952 89
imp 916 953
imp 954 89
imp 955 89
imp 794 956
imp 957 89
imp 958 89
imp 779 959
imp 960 89
imp 961 89
all 962
imp 963 89
imp 964 89
all 965
imp 966 89
imp 967 89
all 968
imp 969 89
imp 970 89
all 971
imp 972 89
= 7 517
imp 974 89
all 975
imp 976 89
imp 977 89
imp 688 978
imp 979 89
* 369 1
+ 981 5
= 17 982
imp 983 89
imp 980 984
imp 985 89
imp 986 89
imp 973 987
imp 988 89
imp 989 89
all 990
imp 991 89
imp 992 89
all 993
imp 994 89
imp 995 89
all 996
imp 997 89
imp 384 998
all 999
v n17
= 174 1001
imp 1002 89
all 1003
imp 1004 89
= 7 1001
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
imp 1005 1010
imp 1011 89
v n18
* 1013 5
+ 877 1014
* 1013 1
+ 117 1016
= 1015 1017
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
all 1022
imp 1023 89
+ 891 1014
+ 17 1016
= 1025 1026
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
imp 1024 1034
imp 1035 89
imp 1036 89
imp 1012 1037
imp 1038 89
imp 861 1039
imp 846 1040
imp 830 1041
imp 815 1042
imp 800 1043
all 1044
all 1045
all 1046
all 1047
all 1048
imp 1049 953
imp 1050 89
imp 1051 89
imp 794 1052
imp 1053 89
imp 1054 89
imp 779 1055
imp 1056 89
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
all 1064
imp 1065 89
imp 1066 89
all 1067
imp 1068 89
= 174 695
imp 1070 89
all 1071
imp 1072 89
= 7 695
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
imp 1073 1078
imp 1079 89
* 524 1
+ 1081 5
= 17 1082
imp 1083 89
imp 1080 1084
imp 1085 89
imp 1086 89
imp 1069 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
imp 1092 89
all 1093
imp 1094 89
imp 330 1095
imp 516 1096
all 1097
all 1098
imp 1099 89
all 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
imp 1000 1105
all 1106
all 1107
= 795 0
imp 1109 89
all 1110
imp 1111 89
v n10
= 174 1113
imp 1114 89
all 1115
imp 1116 89
= 7 1113
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
imp 1117 1122
imp 1123 89
v n11
* 1125 5
+ 877 1126
* 1125 1
+ 117 1128
= 1127 1129
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
all 1134
imp 1135 89
+ 891 1126
+ 17 1128
= 1137 1138
imp 1139 89
all 1140
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
imp 1145 89
imp 1136 1146
imp 1147 89
imp 1148 89
imp 1124 1149
imp 1150 89
imp 861 1151
imp 846 1152
imp 830 1153
imp 815 1154
imp 1112 1155
all 1156
all 1157
all 1158
all 1159
all 1160
imp 794 89
imp 779 1162
imp 1163 89
imp 1164 89
imp 1161 1165
imp 1166 89
imp 1167 89
imp 794 1168
imp 1169 89
imp 1170 89
imp 779 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
all 1183
imp 1184 89
all 1185
+ 69 1
= 1187 117
imp 1188 89
imp 428 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 234 1197
all 1198
all 1199
= 17 0
= 1 117
imp 1201 1202
+ 243 5
= 1204 132
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
imp 428 1209
imp 1210 89
imp 498 1211
imp 1212 89
imp 1203 1213
imp 1214 89
imp 1191 1215
all 1216
all 1217
all 1218
all 1219
= 5 0
= 1 17
imp 1221 1222
+ 70 5
= 1224 117
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
imp 384 1229
imp 1230 89
imp 230 1231
imp 1232 89
imp 1223 1233
imp 1234 89
imp 1235 89
all 1236
imp 1237 89
all 1238
all 1239
* 132 5
+ 117 1241
* 132 1
+ 17 1243
= 1242 1244
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
all 1249
imp 1250 89
+ 17 1241
+ 117 1243
= 1252 1253
imp 1254 89
all 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
imp 1251 1260
all 1261
all 1262
all 1263
imp 1201 1221
= 7 132
imp 1266 89
all 1267
imp 1268 89
+ 353 1
= 1270 132
imp 1271 89
imp 1269 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
imp 498 1277
imp 1278 89
imp 1265 1279
imp 1280 89
imp 1191 1281
all 1282
all 1283
all 1284
all 1285
imp 1221 196
imp 230 1194
imp 1288 89
imp 1287 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
all 1294
all 1295
= 670 369
imp 1297 89
all 1298
imp 1299 89
* 132 117
+ 1301 17
= 1302 369
imp 1303 89
imp 1300 1304
imp 1305 89
= 7 369
imp 1307 89
all 1308
imp 1309 89
+ 1241 1
= 1311 369
imp 1312 89
imp 1310 1313
imp 1314 89
= 117 5
= 17 1
imp 1317 89
imp 1316 1318
imp 1319 89
imp 1315 1320
imp 1306 1321
all 1322
all 1323
all 1324
all 1325
all 1326
all 1327
imp 1215 1191
imp 1281 1329
imp 498 1330
all 1331
all 1332
all 1333
all 1334
imp 1215 1188
imp 1281 1336
all 1337
all 1338
all 1339
all 1340
+ 17 153
+ 132 243
= 1342 1343
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
all 1348
imp 1349 89
imp 1235 1350
all 1351
all 1352
all 1353
imp 1310 89
imp 516 1355
imp 1356 89
* 517 5
+ 877 1358
* 517 1
+ 117 1360
= 1359 1361
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
+ 891 1358
+ 17 1360
= 1369 1370
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
imp 1368 1378
imp 1379 89
imp 1380 89
imp 1357 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 498 1389
all 1390
all 1391
all 1392
v n14
= 795 1394
imp 1395 89
all 1396
imp 1397 89
imp 1398 910
all 1399
all 1400
all 1401
all 1402
all 1403
+ 919 1
s 728
* 1406 117
s 1407
= 1405 1408
imp 1409 89
all 1410
imp 1411 89
* 1 1408
+ 1413 695
= 132 1414
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
imp 1412 1419
imp 1420 89
s 524
+ 1422 1
* 1406 5
s 1424
= 1423 1425
imp 1426 89
all 1427
imp 1428 89
* 1 1425
+ 1430 524
= 17 1431
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
imp 1429 1436
imp 1437 89
imp 1438 89
imp 1421 1439
imp 1440 89
imp 1441 89
imp 1404 1442
imp 1443 89
imp 1444 89
imp 794 1445
imp 1446 89
imp 1447 89
imp 779 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
* 524 5
+ 877 1463
+ 117 1081
= 1464 1465
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
+ 891 1463
+ 17 1081
= 1473 1474
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
imp 1472 1482
imp 1483 89
s 1394
= 795 1485
imp 1486 89
all 1487
imp 1488 89
imp 1489 910
all 1490
all 1491
all 1492
all 1493
all 1494
s 1406
* 1496 117
s 1497
= 918 1498
imp 1499 89
all 1500
imp 1501 89
* 1 1498
+ 1503 517
= 132 1504
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
imp 1502 1509
imp 1510 89
* 1496 5
s 1512
= 795 1513
imp 1514 89
all 1515
imp 1516 89
* 1 1513
+ 1518 369
= 17 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1517 1524
imp 1525 89
imp 1526 89
imp 1511 1527
imp 1528 89
imp 1529 89
imp 1495 1530
imp 1531 89
imp 1532 89
imp 794 1533
imp 1534 89
imp 1535 89
imp 779 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 1484 1550
imp 980 1551
imp 1462 1552
all 1553
all 1554
all 1555
all 1556
all 1557
all 1558
v n12
= 795 1560
imp 1561 89
all 1562
imp 1563 89
= 174 796
imp 1565 89
all 1566
imp 1567 89
= 7 796
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
imp 1568 1573
imp 1574 89
* 1394 5
+ 877 1576
* 1394 1
+ 117 1578
= 1577 1579
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
+ 891 1576
+ 17 1578
= 1587 1588
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
imp 1586 1596
imp 1597 89
imp 1598 89
imp 1575 1599
imp 1600 89
imp 861 1601
imp 846 1602
imp 830 1603
imp 815 1604
imp 1564 1605
all 1606
all 1607
all 1608
all 1609
all 1610
* 1422 117
s 1612
= 918 1613
imp 1614 89
all 1615
imp 1616 89
* 1 1613
+ 1618 517
= 132 1619
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
imp 1617 1624
imp 1625 89
* 1422 5
s 1627
= 795 1628
imp 1629 89
all 1630
imp 1631 89
* 1 1628
+ 1633 369
= 17 1634
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
imp 1632 1639
imp 1640 89
imp 1641 89
imp 1626 1642
imp 1643 89
imp 1644 89
imp 1611 1645
imp 1646 89
imp 1647 89
imp 794 1648
imp 1649 89
imp 1650 89
imp 779 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
all 1671
imp 234 1672
all 1673
s 1560
= 795 1675
imp 1676 89
all 1677
imp 1678 89
imp 1679 1605
all 1680
all 1681
all 1682
all 1683
all 1684
s 1422
* 1686 117
s 1687
= 918 1688
imp 1689 89
all 1690
imp 1691 89
* 1 1688
+ 1693 517
= 132 1694
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
imp 1692 1699
imp 1700 89
* 1686 5
s 1702
= 795 1703
imp 1704 89
all 1705
imp 1706 89
* 1 1703
+ 1708 369
= 17 1709
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
imp 1707 1714
imp 1715 89
imp 1716 89
imp 1701 1717
imp 1718 89
imp 1719 89
imp 1685 1720
imp 1721 89
imp 1722 89
imp 794 1723
imp 1724 89
imp 1725 89
imp 779 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
= 918 1408
imp 1741 89
all 1742
imp 1743 89
+ 1413 517
= 132 1745
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
imp 1744 1750
imp 1751 89
= 795 1425
imp 1753 89
all 1754
imp 1755 89
+ 1430 369
= 17 1757
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
imp 1756 1762
imp 1763 89
imp 1764 89
imp 1752 1765
imp 1766 89
imp 1767 89
imp 1404 1768
imp 1769 89
imp 1770 89
imp 794 1771
imp 1772 89
imp 1773 89
imp 779 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
= 567 517
imp 1789 89
all 1790
imp 1791 89
= 670 517
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
imp 1792 1797
imp 1798 89
* 763 117
* 875 17
+ 1800 1801
+ 1802 1463
+ 369 1081
= 1803 1804
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
* 763 17
+ 117 1812
+ 1813 1463
+ 132 1081
= 1814 1815
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
imp 1811 1823
imp 1824 89
imp 1825 89
imp 1799 1826
imp 1827 89
imp 1828 89
imp 1788 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1740 1837
all 1838
all 1839
all 1840
all 1841
= 174 1560
imp 1843 89
all 1844
imp 1845 89
= 7 1560
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
imp 1846 1851
imp 1852 89
* 796 5
+ 877 1854
* 796 1
+ 117 1856
= 1855 1857
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
+ 891 1854
+ 17 1856
= 1865 1866
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
imp 1864 1874
imp 1875 89
imp 1876 89
imp 1853 1877
imp 1878 89
imp 861 1879
imp 846 1880
imp 830 1881
imp 815 1882
imp 1112 1883
all 1884
all 1885
all 1886
all 1887
all 1888
= 918 766
imp 1890 89
all 1891
imp 1892 89
+ 771 517
= 132 1894
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
imp 1893 1899
imp 1900 89
= 795 781
imp 1902 89
all 1903
imp 1904 89
+ 786 369
= 17 1906
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
imp 1905 1911
imp 1912 89
imp 1913 89
imp 1901 1914
imp 1915 89
imp 1916 89
imp 1889 1917
imp 1918 89
imp 1919 89
imp 794 1920
imp 1921 89
imp 1922 89
imp 779 1923
imp 1924 89
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
= 5 51
imp 1938 197
imp 1939 89
imp 1937 1940
all 1941
all 1942
all 1943
= 764 132
imp 1945 89
all 1946
imp 1947 89
= 174 132
imp 1949 89
all 1950
imp 1951 89
imp 1269 89
imp 1952 1953
imp 1954 89
imp 1665 1955
imp 1948 1956
all 1957
all 1958
all 1959
all 1960
* 288 524
s 1962
= 7 1963
imp 1964 89
all 1965
imp 1966 89
* 1 1963
+ 1968 5
= 695 1969
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
imp 1967 1974
imp 1975 89
= 1 369
= 5 132
imp 1977 1978
imp 1977 89
imp 1980 109
imp 1981 89
imp 1979 1982
imp 1983 89
imp 1984 89
imp 1976 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 384 1993
all 1994
* 288 728
s 1996
= 7 1997
imp 1998 89
all 1999
imp 2000 89
* 1 1997
+ 2002 5
= 1113 2003
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
imp 2001 2008
imp 2009 89
= 1 524
= 5 517
imp 2011 2012
imp 2011 89
imp 2014 109
imp 2015 89
imp 2013 2016
imp 2017 89
imp 2018 89
imp 2010 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 330 2024
imp 516 2025
all 2026
all 2027
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 1995 2034
all 2035
all 2036
all 2037
all 2038
all 2039
= 132 117
imp 2041 1222
imp 2041 89
= 1 5
imp 2043 2044
imp 2045 89
imp 2042 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
all 2051
all 2052
all 2053
all 2054
all 2034
all 2056
all 2057
all 2058
all 2059
= 118 132
imp 2061 89
all 2062
imp 2063 89
= 25 132
imp 2065 89
all 2066
imp 2067 89
= 5 17
imp 2069 89
= 5 117
imp 2071 1222
imp 2071 89
imp 2073 2044
imp 2074 89
imp 2072 2075
imp 2076 89
imp 2077 1269
imp 2070 2078
imp 2068 2079
imp 2064 2080
all 2081
all 2082
all 2083
all 2084
= 17 117
imp 2086 89
= 17 132
imp 2088 1202
imp 2088 89
imp 2090 1222
imp 2091 89
imp 2089 2092
imp 2093 89
imp 1978 1202
imp 1978 89
imp 2096 2044
imp 2097 89
imp 2095 2098
imp 2099 89
imp 2100 37
imp 2094 2101
imp 2073 2102
imp 2087 2103
all 2104
all 2105
all 2106
all 2107
all 2108
= 174 568
imp 2110 89
all 2111
imp 2112 89
= 7 566
imp 2114 89
all 2115
imp 2116 89
imp 737 2117
imp 2113 2118
all 2119
all 2120
= 670 917
imp 2122 89
all 2123
imp 2124 89
= 174 917
imp 2126 89
all 2127
imp 2128 89
* 173 728
s 2130
= 7 2131
imp 2132 89
all 2133
imp 2134 89
* 1 2131
+ 2136 5
= 1113 2137
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
imp 2135 2142
imp 2143 89
imp 2144 37
imp 2010 2145
imp 2129 2146
imp 2125 2147
all 2148
all 2149
all 2150
* 288 517
s 2152
= 7 2153
imp 2154 89
all 2155
imp 2156 89
* 1 2153
+ 2158 5
= 524 2159
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
imp 2157 2164
imp 2165 89
= 1 132
imp 2167 2071
imp 2167 89
imp 2169 109
imp 2170 89
imp 2168 2171
imp 2172 89
imp 2173 89
imp 2010 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 533 2179
imp 516 2180
all 2181
all 2182
imp 533 1269
imp 516 2184
all 2185
all 2186
imp 704 37
imp 1976 2188
imp 688 2189
imp 1796 2190
all 2191
all 2192
all 2193
imp 2194 89
imp 2187 2195
imp 2196 89
imp 2183 2197
imp 2166 2198
imp 2151 2199
imp 2121 2200
all 2201
all 2202
all 2203
all 2204
all 2205
all 2206
all 2207
= 7 728
imp 2209 89
all 2210
imp 2211 89
imp 330 2212
imp 516 2213
all 2214
all 2215
imp 752 37
imp 629 2217
imp 688 2218
imp 1796 2219
all 2220
all 2221
all 2222
= 118 524
imp 2224 89
all 2225
imp 2226 89
imp 2223 2227
imp 2216 2228
all 2229
all 2230
all 2231
= 7 917
imp 2233 89
all 2234
imp 2235 89
imp 330 2236
imp 2113 2237
all 2238
all 2239
imp 2129 2218
imp 2125 2241
all 2242
all 2243
all 2244
= 670 566
imp 2246 89
all 2247
imp 2248 89
imp 2245 2249
imp 2240 2250
imp 2232 2251
all 2252
all 2253
all 2254
all 2255
imp 330 977
imp 516 2257
all 2258
all 2259
imp 2223 2064
imp 2260 2261
all 2262
all 2263
all 2264
all 2265
= 567 117
imp 2267 89
all 2268
imp 2269 89
s 138
+ 2271 1
= 2272 140
imp 2273 89
all 2274
imp 2275 89
imp 113 2276
imp 2270 2277
all 2278
all 2279
all 2280
all 2281
imp 191 89
imp 2283 209
all 2284
all 2285
= 70 5
imp 2287 89
all 2288
imp 2289 89
imp 197 113
imp 2290 2291
all 2292
all 2293
= 8 0
imp 2295 89
all 2296
imp 2297 89
imp 2298 196
all 2299
= 243 18
imp 2301 89
all 2302
imp 2303 89
= 243 5
imp 2305 89
all 2306
imp 2307 89
imp 2304 2308
imp 247 2309
all 2310
all 2311
all 2312
imp 2304 247
imp 2308 2314
all 2315
all 2316
all 2317
+ 0 243
= 1342 2319
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 2326 2290
all 2327
all 2328
+ 17 132
* 369 5
+ 2330 2331
+ 17 117
+ 2333 981
= 2332 2334
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
+ 132 2331
+ 117 981
= 2342 2343
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 2341 2350
all 2351
all 2352
all 2353
all 2354
imp 2350 2341
all 2356
all 2357
all 2358
all 2359
imp 2290 2326
all 2361
all 2362
+ 117 17
+ 2364 1243
= 1242 2365
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
imp 2372 2308
imp 2308 2372
imp 2374 89
imp 2373 2375
imp 2376 89
all 2377
all 2378
all 2379
+ 2333 1
= 2381 5
imp 2382 89
all 2383
imp 2384 89
imp 191 2385
imp 1251 2386
all 2387
all 2388
all 2389
+ 5 117
= 174 2391
imp 2392 89
all 2393
imp 2394 89
imp 2395 113
imp 1251 2396
all 2397
all 2398
all 2399
imp 428 109
imp 745 2401
imp 1251 2402
all 2403
all 2404
all 2405
+ 117 2331
+ 17 981
= 2407 2408
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
= 2342 2408
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2415 2422
imp 2350 2423
all 2424
all 2425
all 2426
all 2427
= 567 524
imp 2429 89
all 2430
imp 2431 89
= 670 524
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
imp 2432 2437
imp 2438 89
= 174 524
imp 2440 89
all 2441
imp 2442 89
= 7 524
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
imp 2443 2448
imp 2449 89
* 763 524
* 875 517
+ 2451 2452
* 695 5
+ 2453 2454
* 695 1
+ 369 2456
= 2455 2457
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
* 763 517
+ 524 2465
+ 2466 2454
+ 132 2456
= 2467 2468
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
imp 2464 2476
imp 2477 89
+ 117 2456
= 2455 2479
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
+ 17 2456
= 2467 2487
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
imp 2486 2495
imp 2496 89
imp 2497 1320
imp 2478 2498
imp 2450 2499
imp 2439 2500
all 2501
all 2502
all 2503
all 2504
all 2505
all 2506
all 2507
imp 1788 1320
imp 1462 2509
all 2510
all 2511
all 2512
all 2513
all 2514
all 2515
+ 138 2331
+ 2364 981
= 2517 2518
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2350 2525
all 2526
all 2527
all 2528
all 2529
+ 369 1358
+ 132 1360
= 2531 2532
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
+ 117 1358
= 2540 1370
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
+ 369 117
+ 2548 1358
+ 138 1360
= 2549 2550
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 2547 2557
imp 2539 2558
all 2559
all 2560
all 2561
all 2562
all 2563
+ 151 2331
+ 353 981
= 2565 2566
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
imp 2350 2573
all 2574
all 2575
all 2576
all 2577
* 17 132
+ 2579 2331
* 17 117
+ 2581 981
= 2580 2582
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
imp 2350 2589
all 2590
all 2591
all 2592
all 2593
* 369 117
+ 2595 1358
+ 151 1360
= 2596 2597
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 2547 2604
imp 2539 2605
all 2606
all 2607
all 2608
all 2609
all 2610
+ 17 243
= 1342 2612
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
all 2619
all 2620
= 918 524
imp 2622 89
all 2623
imp 2624 89
= 795 524
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
imp 2625 2630
imp 2631 89
+ 877 2454
= 2633 2479
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
+ 891 2454
= 2641 2487
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
imp 2640 2649
imp 2650 89
= 369 117
= 132 17
imp 2653 89
imp 2652 2654
imp 2655 89
imp 2651 2656
imp 2497 2657
imp 2439 2658
imp 2632 2659
all 2660
all 2661
all 2662
all 2663
all 2664
all 2665
all 2666
= 764 17
imp 2668 89
all 2669
imp 2670 89
= 174 878
imp 2672 89
all 2673
imp 2674 89
= 7 878
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
imp 2675 2680
imp 2681 89
* 1001 5
+ 877 2683
* 1001 1
+ 117 2685
= 2684 2686
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
+ 891 2683
+ 17 2685
= 2694 2695
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
imp 2693 2703
imp 2704 89
imp 2705 89
imp 2682 2706
imp 2707 89
imp 861 2708
imp 846 2709
imp 830 2710
imp 815 2711
imp 1398 2712
all 2713
all 2714
all 2715
all 2716
all 2717
imp 2718 1442
imp 2719 89
imp 2720 89
imp 794 2721
imp 2722 89
imp 2723 89
imp 779 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
+ 1394 862
= 795 2739
imp 2740 89
all 2741
imp 2742 89
imp 2743 2712
all 2744
all 2745
all 2746
all 2747
all 2748
+ 728 1113
s 2750
* 2751 117
s 2752
= 1405 2753
imp 2754 89
all 2755
imp 2756 89
* 1 2753
+ 2758 695
= 132 2759
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
imp 2757 2764
imp 2765 89
* 2751 5
s 2767
= 1423 2768
imp 2769 89
all 2770
imp 2771 89
* 1 2768
+ 2773 524
= 17 2774
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
imp 2772 2779
imp 2780 89
imp 2781 89
imp 2766 2782
imp 2783 89
imp 2784 89
imp 2749 2785
imp 2786 89
imp 2787 89
imp 794 2788
imp 2789 89
imp 2790 89
imp 779 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
= 795 862
imp 2806 89
all 2807
imp 2808 89
imp 2809 2712
all 2810
all 2811
all 2812
all 2813
all 2814
s 1113
* 2816 117
s 2817
= 918 2818
imp 2819 89
all 2820
imp 2821 89
* 1 2818
+ 2823 517
= 132 2824
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
imp 2822 2829
imp 2830 89
* 2816 5
s 2832
= 795 2833
imp 2834 89
all 2835
imp 2836 89
* 1 2833
+ 2838 369
= 17 2839
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
imp 2837 2844
imp 2845 89
imp 2846 89
imp 2831 2847
imp 2848 89
imp 2849 89
imp 2815 2850
imp 2851 89
imp 2852 89
imp 794 2853
imp 2854 89
imp 2855 89
imp 779 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2870 1940
imp 2805 2871
imp 2738 2872
all 2873
all 2874
all 2875
all 2876
all 2877
imp 2671 2878
all 2879
all 2880
imp 800 2712
all 2882
all 2883
all 2884
all 2885
all 2886
imp 2887 953
imp 2888 89
imp 2889 89
imp 794 2890
imp 2891 89
imp 2892 89
imp 779 2893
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
imp 2904 89
all 2905
imp 2906 89
+ 1360 5
= 17 2908
imp 2909 89
imp 2450 2910
imp 2911 89
imp 2912 89
imp 2907 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 384 2924
all 2925
= 174 1013
imp 2927 89
all 2928
imp 2929 89
= 7 1013
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
imp 2930 2935
imp 2936 89
v n19
* 2938 5
+ 877 2939
* 2938 1
+ 117 2941
= 2940 2942
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
+ 891 2939
+ 17 2941
= 2950 2951
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
imp 2949 2959
imp 2960 89
imp 2961 89
imp 2937 2962
imp 2963 89
imp 861 2964
imp 846 2965
imp 830 2966
imp 815 2967
imp 800 2968
all 2969
all 2970
all 2971
all 2972
all 2973
imp 2974 953
imp 2975 89
imp 2976 89
imp 794 2977
imp 2978 89
imp 2979 89
imp 779 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
= 174 728
imp 2995 89
all 2996
imp 2997 89
imp 2212 89
imp 2998 2999
imp 3000 89
+ 2456 5
= 17 3002
imp 3003 89
imp 3001 3004
imp 3005 89
imp 3006 89
imp 2994 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
imp 330 3015
imp 516 3016
all 3017
all 3018
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 2926 3025
hyp
spec 1107 5 3027
spec 3026 1 3028
= 174 1394
imp 3030 89
all 3031
imp 3032 89
= 7 1394
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
imp 3033 3038
imp 3039 89
* 862 5
+ 877 3041
* 862 1
+ 117 3043
= 3042 3044
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
+ 891 3041
+ 17 3043
= 3052 3053
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
imp 3051 3061
imp 3062 89
imp 3063 89
imp 3040 3064
imp 3065 89
imp 861 3066
imp 846 3067
imp 830 3068
imp 815 3069
imp 1564 3070
all 3071
all 3072
all 3073
all 3074
all 3075
imp 3076 1645
imp 3077 89
imp 3078 89
imp 794 3079
imp 3080 89
imp 3081 89
imp 779 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
all 3088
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
imp 1564 910
all 3102
all 3103
all 3104
all 3105
all 3106
imp 3107 1645
imp 3108 89
imp 3109 89
imp 794 3110
imp 3111 89
imp 3112 89
imp 779 3113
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
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
spec 1673 17 3027
= 764 117
imp 3135 89
all 3136
imp 3137 89
= 221 763
imp 3139 89
all 3140
imp 3141 89
= 764 5
imp 3143 89
all 3144
imp 3145 89
imp 3146 234
imp 3142 3147
imp 113 234
imp 230 3149
all 3150
spec 130 51 3027
spec 3151 763 3152
spec 3148 17 3153
spec 107 51 3027
mp 3142 3154 3155
mp 3138 3156 3027
mp 498 3134 3157
spec 3133 1 3158
imp 2718 1768
imp 3160 89
imp 3161 89
imp 794 3162
imp 3163 89
imp 3164 89
imp 779 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 3179 2913
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 2809 1043
all 3191
all 3192
all 3193
all 3194
all 3195
imp 3196 2850
imp 3197 89
imp 3198 89
imp 794 3199
imp 3200 89
imp 3201 89
imp 779 3202
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
imp 3216 1087
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
* 517 17
+ 3228 117
= 3229 2908
imp 3230 89
imp 2450 3231
imp 3232 89
imp 3233 89
imp 3179 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
+ 1243 5
spec 3225 3243 3027
= 1423 921
imp 3245 89
all 3246
imp 3247 89
+ 926 524
= 132 3249
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
imp 3248 3254
imp 3255 89
imp 3256 950
imp 3257 89
imp 3258 89
imp 916 3259
imp 3260 89
imp 3261 89
imp 794 3262
imp 3263 89
imp 3264 89
imp 779 3265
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
imp 1796 978
imp 3280 89
+ 2331 17
+ 981 17
= 3282 3283
imp 3284 89
imp 3281 3285
imp 3286 89
imp 3287 89
imp 3279 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
spec 3240 5 3027
= 3243 3243
imp 3295 89
imp 1357 3296
imp 3297 89
imp 3298 89
imp 3096 3299
imp 3300 89
spec 3291 1 3027
mp 3096 3027 3027
= 764 369
imp 3304 89
all 3305
imp 3306 89
= 764 517
imp 3308 89
all 3309
imp 3310 89
imp 3279 3281
imp 3311 3312
= 764 524
imp 3314 89
all 3315
imp 3316 89
imp 3179 2450
imp 3317 3318
all 3319
= 764 695
imp 3321 89
all 3322
imp 3323 89
imp 1564 1043
all 3325
all 3326
all 3327
all 3328
all 3329
imp 3330 1645
imp 3331 89
imp 3332 89
imp 794 3333
imp 3334 89
imp 3335 89
imp 779 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 3350 1080
imp 3324 3351
all 3352
all 3353
spec 1960 132 3027
spec 3354 17 3355
spec 3320 5 3356
spec 3313 1 3357
mp 3307 3358 3027
mp 3096 3359 3027
mp 1357 3027 3360
refl 3243
law 3362
mp 3295 3361 3363
intro 3364
mp 3298 3303 3365
intro 3366
mp 3301 3302 3367
intro 3368
mp 3293 3294 3369
intro 3370
mp 3242 3244 3371
intro 3372
mp 3227 3027 3373
intro 3374
gen 3375
mp 3098 3027 3376
intro 3377
dne 3378
mp 3190 3027 3379
intro 3380
gen 3381
mp 3101 3159 3382
intro 3383
dne 3384
intro 3385
gen 3386
mp 1000 3029 3387
* 117 117
= 25 3389
imp 3390 89
all 3391
imp 3392 89
* 132 132
= 118 3394
imp 3395 89
all 3396
imp 3397 89
* 517 517
= 7 3399
imp 3400 89
all 3401
imp 3402 89
imp 330 3403
imp 516 3404
all 3405
all 3406
= 369 323
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
imp 312 3412
imp 3413 89
* 524 524
= 7 3415
imp 3416 89
all 3417
imp 3418 89
imp 3414 3419
imp 688 3420
all 3421
all 3422
= 517 622
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
imp 621 3428
imp 3429 89
= 517 648
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
imp 646 3435
imp 3436 89
imp 3437 37
imp 3430 3438
imp 2443 3439
imp 2436 3440
all 3441
all 3442
all 3443
* 369 369
= 133 3445
imp 3446 89
all 3447
imp 3448 89
imp 3444 3449
imp 3423 3450
* 695 695
= 7 3452
imp 3453 89
all 3454
imp 3455 89
imp 330 3456
imp 2443 3457
all 3458
all 3459
= 670 695
imp 3461 89
all 3462
imp 3463 89
imp 1073 2218
imp 3464 3465
all 3466
all 3467
all 3468
+ 369 1
= 3470 3399
imp 3471 89
all 3472
imp 3473 89
imp 3469 3474
imp 3460 3475
all 3476
* 728 728
= 7 3478
imp 3479 89
all 3480
imp 3481 89
imp 330 3482
imp 516 3483
all 3484
all 3485
= 118 3415
imp 3487 89
all 3488
imp 3489 89
imp 2223 3490
imp 3486 3491
all 3492
all 3493
spec 2265 3389 3027
spec 3494 17 3495
spec 3477 5 3496
spec 3451 1 3497
imp 1398 2968
all 3499
all 3500
all 3501
all 3502
all 3503
imp 3504 1768
imp 3505 89
imp 3506 89
imp 794 3507
imp 3508 89
imp 3509 89
imp 779 3510
imp 3511 89
imp 3512 89
all 3513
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
imp 3524 3007
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 629 3532
imp 1796 3533
= 7 386
imp 3535 89
all 3536
imp 3537 89
* 1 386
+ 3539 5
= 517 3540
imp 3541 89
all 3542
imp 3543 89
imp 3544 89
imp 3538 3545
imp 3546 89
= 174 2938
imp 3548 89
all 3549
imp 3550 89
= 7 2938
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
imp 3551 3556
imp 3557 89
v n20
* 3559 5
+ 877 3560
* 3559 1
+ 117 3562
= 3561 3563
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
+ 891 3560
+ 17 3562
= 3571 3572
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
imp 3570 3580
imp 3581 89
imp 3582 89
imp 3558 3583
imp 3584 89
imp 861 3585
imp 846 3586
imp 830 3587
imp 815 3588
imp 800 3589
all 3590
all 3591
all 3592
all 3593
all 3594
imp 3595 953
imp 3596 89
imp 3597 89
imp 794 3598
imp 3599 89
imp 3600 89
imp 779 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
* 728 1
+ 3616 5
= 17 3617
imp 3618 89
imp 1124 3619
imp 3620 89
imp 3621 89
imp 3615 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3547 3630
imp 2443 3631
all 3632
spec 3633 5 3027
spec 3534 1 3634
mp 516 3635 3027
mp 330 3636 3027
= 174 3415
imp 3638 89
all 3639
imp 3640 89
= 670 3452
imp 3642 89
all 3643
imp 3644 89
refl 17
law 3646
subst 1202 17 1082 3027 3647
+ 2454 695
+ 3649 1
= 3650 3452
imp 3651 89
all 3652
imp 3653 89
+ 2454 17
s 3655
+ 3656 1
= 3657 3649
imp 3658 89
all 3659
imp 3660 89
* 728 17
+ 3662 117
s 3663
+ 3664 1
+ 3662 728
= 3665 3666
imp 3667 89
all 3668
imp 3669 89
+ 3666 1
= 3671 5
imp 3672 89
all 3673
imp 3674 89
= 3665 5
imp 3676 89
all 3677
imp 3678 89
imp 3675 3679
imp 3670 3680
* 1113 117
+ 3682 132
s 3683
+ 3684 1
= 3685 17
imp 3686 89
all 3687
imp 3688 89
= 3685 5
imp 3690 89
all 3691
imp 3692 89
imp 113 3693
imp 3689 3694
all 3695
+ 1081 524
s 1082
spec 130 3698 3027
spec 3696 3697 3699
spec 3681 3415 3700
= 7 3666
imp 3702 89
all 3703
imp 3704 89
+ 5 1081
+ 17 2454
= 3707 1
* 1 524
+ 3709 5
= 1 3655
= 3655 42
* 1 695
= 2456 3713
spec 66 524 3027
spec 3714 1 3715
refl 1082
law 3717
subst 3712 1081 3709 3716 3718
subst 3711 1082 3710 3719 3718
+ 5 3709
= 25 42
spec 15 5 3027
spec 3722 3709 3723
= 3707 25
refl 3706
law 3726
subst 3725 1081 3709 3716 3727
subst 3708 3721 3710 3724 3728
subst 3708 3710 1082 3720 3729
+ 117 3662
s 3731
+ 3732 1
= 3733 5
imp 3734 89
all 3735
imp 3736 89
+ 524 1081
+ 695 2454
= 3739 1
+ 3709 524
= 1 3649
+ 1 695
= 3649 3743
refl 3697
law 3745
subst 3744 1081 3709 3716 3746
subst 3742 3697 3741 3747 3746
+ 524 3709
+ 695 1
= 3750 3743
spec 15 524 3027
spec 3751 3709 3752
= 3739 3750
refl 3738
law 3755
subst 3754 1081 3709 3716 3756
subst 3740 3749 3741 3753 3757
subst 3740 3741 3697 3748 3758
+ 2454 1
= 3760 2454
imp 3761 89
all 3762
imp 3763 89
= 670 728
imp 3765 89
all 3766
imp 3767 89
+ 3662 1
= 3769 5
imp 3770 89
all 3771
imp 3772 89
+ 728 5
= 3733 3774
imp 3775 89
all 3776
imp 3777 89
imp 3773 3778
imp 3768 3779
= 567 1113
imp 3781 89
all 3782
imp 3783 89
+ 1113 5
= 2272 3785
imp 3786 89
all 3787
imp 3788 89
imp 113 3789
imp 3784 3790
all 3791
= 795 117
imp 3793 89
all 3794
imp 3795 89
+ 369 17
s 3797
+ 3798 1
= 3799 140
imp 3800 89
all 3801
imp 3802 89
imp 113 3803
imp 3796 3804
all 3805
all 3806
spec 2281 5 3027
spec 3807 524 3808
spec 3792 1081 3809
spec 3780 1081 3810
mp 1073 3027 3027
intro 3812
intro 3813
mp 1079 3027 3814
intro 3815
dne 3816
mp 1073 3811 3817
spec 97 1081 3027
mp 3764 3818 3819
subst 3737 3738 3697 3759 3820
subst 3705 3706 1082 3730 3821
mp 3661 3701 3822
* 695 6
+ 3824 1
= 3825 3452
imp 3826 89
all 3827
imp 3828 89
= 3650 3824
imp 3830 89
all 3831
imp 3832 89
* 728 173
= 3671 3834
imp 3835 89
all 3836
imp 3837 89
+ 3834 1
= 3839 5
imp 3840 89
all 3841
imp 3842 89
imp 3843 3675
imp 3838 3844
+ 3682 1113
+ 3846 1
= 3847 17
imp 3848 89
all 3849
imp 3850 89
= 3847 5
imp 3852 89
all 3853
imp 3854 89
imp 113 3855
imp 3851 3856
all 3857
* 524 198
spec 130 3697 3027
spec 3858 3859 3860
spec 3845 3415 3861
= 3697 3859
= 3649 1
imp 3864 3675
spec 115 3697 3027
spec 3865 3859 3866
= 1 3824
= 3824 1
* 524 221
+ 51 5
* 695 3871
= 3872 1
* 524 51
+ 3874 1081
* 695 51
+ 3876 2454
= 3877 1
+ 1 2454
= 3877 3879
spec 53 524 3027
refl 3875
law 3882
subst 3880 3874 524 3881 3883
subst 3878 3738 3749 3757 3884
* 695 221
+ 3876 2456
= 3886 3887
* 728 8
* 728 5
+ 3890 3616
= 3889 3891
all 3892
spec 74 524 3027
spec 3893 51 3894
spec 3888 1 3895
subst 3873 3875 3749 3885 3896
subst 3873 3749 3741 3753 3897
= 3824 2456
= 6 1
+ 1 51
spec 15 1 3027
spec 14 51 3902
+ 5 51
= 1 3904
= 3904 1
+ 1 0
s 3907
+ 5 0
s 3909
= 3910 198
add0 1
law 3912
refl 3908
law 3914
subst 3911 3907 1 3913 3915
addS 1 0
law 3917
subst 3906 3908 198 3916 3918
refl 3901
law 3920
subst 3905 3901 198 3919 3921
subst 3900 3901 221 3903 3922
refl 3859
law 3924
subst 3899 198 221 3923 3925
subst 3869 3870 3741 3898 3926
subst 3868 3859 3741 3927 3925
subst 3864 3741 3859 3928 3747
mp 3863 3867 3929
mp 3833 3862 3930
+ 3452 1
= 3932 3452
imp 3933 89
all 3934
imp 3935 89
= 3839 3478
imp 3937 89
all 3938
imp 3939 89
+ 3478 1
= 3941 5
imp 3942 89
all 3943
imp 3944 89
imp 3945 3843
imp 3940 3946
* 1113 288
+ 3948 1
= 3949 17
imp 3950 89
all 3951
imp 3952 89
= 3949 5
imp 3954 89
all 3955
imp 3956 89
imp 113 3957
imp 3953 3958
all 3959
spec 130 3859 3027
spec 3960 3415 3961
spec 3947 3415 3962
= 3750 695
imp 3964 89
all 3965
imp 3966 89
+ 728 1
= 3968 728
imp 3969 89
all 3970
imp 3971 89
= 3839 3890
imp 3973 89
all 3974
imp 3975 89
imp 191 3976
imp 3972 3977
+ 1113 1
= 3979 1113
imp 3980 89
all 3981
imp 3982 89
* 1113 17
+ 3984 1
* 1113 5
= 3985 3986
imp 3987 89
all 3988
imp 3989 89
imp 113 3990
imp 3983 3991
all 3992
+ 1125 1
= 3994 117
imp 3995 89
all 3996
imp 3997 89
* 1125 17
+ 3999 1
= 4000 153
imp 4001 89
all 4002
imp 4003 89
imp 113 4004
imp 3998 4005
all 4006
all 4007
spec 162 524 3027
spec 4008 524 4009
spec 3993 198 4010
spec 3978 524 4011
spec 97 524 3027
mp 3967 4012 4013
mp 1077 3027 3027
intro 4015
intro 4016
mp 1079 3027 4017
intro 4018
dne 4019
mp 1077 4014 4020
mp 3829 3963 4021
= 3415 3415
= 3452 1
imp 4024 3945
spec 115 3415 3027
spec 4025 3415 4026
refl 3415
law 4028
mp 4023 4027 4029
mp 3936 4022 4030
mp 3829 3931 4031
mp 3654 3823 4032
subst 3482 1082 17 3648 4033
intro 4034
mp 1083 3027 3027
intro 4036
intro 4037
mp 1085 3027 4038
intro 4039
dne 4040
mp 1083 4035 4041
intro 4042
mp 1080 3027 3027
intro 4044
intro 4045
mp 1085 3027 4046
intro 4047
dne 4048
mp 1080 4043 4049
intro 4050
mp 1086 3027 3027
intro 4052
intro 4053
mp 1088 3027 4054
intro 4055
dne 4056
mp 1086 4051 4057
intro 4058
mp 1069 3027 3027
intro 4060
intro 4061
mp 1088 3027 4062
intro 4063
dne 4064
mp 1069 4059 4065
intro 4066
mp 1089 4067 3027
mp 3645 3027 4068
intro 4069
gen 4070
mp 1091 3027 4071
intro 4072
dne 4073
mp 3641 3027 4074
intro 4075
gen 4076
mp 1094 3637 4077
intro 4078
dne 4079
intro 4080
intro 4081
gen 4082
gen 4083
mp 3407 3498 4084
* 566 369
s 4086
= 7 4087
imp 4088 89
all 4089
imp 4090 89
* 1 4087
+ 4092 5
= 517 4093
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
imp 4091 4098
imp 4099 89
imp 2809 3589
all 4101
all 4102
all 4103
all 4104
all 4105
imp 4106 2850
imp 4107 89
imp 4108 89
imp 794 4109
imp 4110 89
imp 4111 89
imp 779 4112
imp 4113 89
imp 4114 89
all 4115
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
imp 4126 3622
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4100 4134
imp 2432 4135
= 174 3559
imp 4137 89
all 4138
imp 4139 89
= 7 3559
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
imp 4140 4145
imp 4146 89
v n21
* 4148 5
+ 877 4149
* 4148 1
+ 117 4151
= 4150 4152
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
+ 891 4149
+ 17 4151
= 4160 4161
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
imp 4159 4169
imp 4170 89
imp 4171 89
imp 4147 4172
imp 4173 89
imp 861 4174
imp 846 4175
imp 830 4176
imp 815 4177
imp 800 4178
all 4179
all 4180
all 4181
all 4182
all 4183
imp 4184 953
imp 4185 89
imp 4186 89
imp 794 4187
imp 4188 89
imp 4189 89
imp 779 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
= 174 1125
imp 4205 89
all 4206
imp 4207 89
= 7 1125
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
imp 4208 4213
imp 4214 89
* 1113 1
+ 4216 5
= 17 4217
imp 4218 89
imp 4215 4219
imp 4220 89
imp 4221 89
imp 4204 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 533 4230
imp 1073 4231
all 4232
spec 4233 17 3027
spec 4136 1 4234
mp 1796 4235 3027
mp 629 4236 3027
= 117 17
imp 2809 4178
all 4239
all 4240
all 4241
all 4242
all 4243
imp 4244 2850
imp 4245 89
imp 4246 89
imp 794 4247
imp 4248 89
imp 4249 89
imp 779 4250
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
imp 4261 89
all 4262
imp 4263 89
= 132 4217
imp 4265 89
imp 4215 4266
imp 4267 89
imp 4268 89
imp 4264 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
all 4275
* 566 517
s 4277
= 670 4278
imp 4279 89
all 4280
imp 4281 89
* 1 4278
+ 4283 117
= 524 4284
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
imp 4282 4289
imp 4290 89
= 567 695
imp 4292 89
all 4293
imp 4294 89
= 795 728
imp 4296 89
all 4297
imp 4298 89
* 568 524
s 4300
= 7 4301
imp 4302 89
all 4303
imp 4304 89
* 1 4301
+ 4306 5
= 695 4307
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
imp 4305 4312
imp 4313 89
= 795 878
imp 4315 89
all 4316
imp 4317 89
= 174 4148
imp 4319 89
all 4320
imp 4321 89
= 7 4148
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
imp 4322 4327
imp 4328 89
v n22
* 4330 5
+ 877 4331
* 4330 1
+ 117 4333
= 4332 4334
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
+ 891 4331
+ 17 4333
= 4342 4343
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
imp 4341 4351
imp 4352 89
imp 4353 89
imp 4329 4354
imp 4355 89
imp 861 4356
imp 846 4357
imp 830 4358
imp 815 4359
imp 4318 4360
all 4361
all 4362
all 4363
all 4364
all 4365
s 1125
* 4367 117
s 4368
= 918 4369
imp 4370 89
all 4371
imp 4372 89
* 1 4369
+ 4374 517
= 132 4375
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
imp 4373 4380
imp 4381 89
* 4367 5
s 4383
= 795 4384
imp 4385 89
all 4386
imp 4387 89
* 1 4384
+ 4389 369
= 17 4390
imp 4391 89
all 4392
imp 4393 89
imp 4394 89
imp 4388 4395
imp 4396 89
imp 4397 89
imp 4382 4398
imp 4399 89
imp 4400 89
imp 4366 4401
imp 4402 89
imp 4403 89
imp 794 4404
imp 4405 89
imp 4406 89
imp 779 4407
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
+ 1128 5
= 17 4422
imp 4423 89
imp 1853 4424
imp 4425 89
imp 4426 89
imp 4421 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 4314 4435
imp 4299 4436
= 174 4330
imp 4438 89
all 4439
imp 4440 89
= 7 4330
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
imp 4441 4446
imp 4447 89
v n23
* 4449 5
+ 877 4450
* 4449 1
+ 117 4452
= 4451 4453
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
+ 891 4450
+ 17 4452
= 4461 4462
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
imp 4460 4470
imp 4471 89
imp 4472 89
imp 4448 4473
imp 4474 89
imp 861 4475
imp 846 4476
imp 830 4477
imp 815 4478
imp 800 4479
all 4480
all 4481
all 4482
all 4483
all 4484
imp 4485 953
imp 4486 89
imp 4487 89
imp 794 4488
imp 4489 89
imp 4490 89
imp 779 4491
imp 4492 89
imp 4493 89
all 4494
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
* 1560 1
+ 4506 5
= 17 4507
imp 4508 89
imp 1575 4509
imp 4510 89
imp 4511 89
imp 4505 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 737 4520
imp 1117 4521
all 4522
spec 4523 117 3027
spec 4437 17 4524
mp 4295 4525 3027
mp 4291 4526 3027
= 369 132
= 517 369
imp 4529 89
= 1423 517
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
+ 517 1
= 4536 524
imp 4537 89
all 4538
= 4536 917
imp 4540 89
all 4541
imp 4542 89
+ 524 1
= 4544 1422
imp 4545 89
all 4546
imp 4547 89
= 1423 5
imp 4549 89
all 4550
imp 4551 89
= 4544 5
imp 4553 89
all 4554
imp 4555 89
imp 4552 4556
imp 4548 4557
= 3750 17
imp 4559 89
all 4560
imp 4561 89
= 3750 5
imp 4563 89
all 4564
imp 4565 89
imp 113 4566
imp 4562 4567
all 4568
spec 130 369 3027
spec 4569 568 4570
spec 4558 517 4571
spec 107 369 3027
mp 4543 4572 4573
= 369 517
imp 4575 89
imp 4539 89
= 517 1
imp 4578 89
imp 4579 4552
imp 4556 4580
spec 215 369 3027
spec 4581 517 4582
= 1405 5
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
= 8 695
imp 4589 89
all 4590
imp 4591 89
imp 4588 4592
spec 2285 517 3027
spec 4593 369 4594
mp 4535 4595 3027
mp 4577 4583 4596
= 1 517
refl 369
law 4599
subst 4598 369 517 3027 4600
mp 4529 3027 4601
intro 4602
mp 4576 4597 4603
mp 2625 4574 4604
= 795 1113
imp 4606 89
all 4607
imp 4608 89
imp 4609 4360
all 4610
all 4611
all 4612
all 4613
all 4614
* 568 117
s 4616
= 764 4617
imp 4618 89
all 4619
imp 4620 89
* 1 4617
+ 4622 51
= 132 4623
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
imp 4621 4628
imp 4629 89
* 568 5
s 4631
= 221 4632
imp 4633 89
all 4634
imp 4635 89
* 1 4632
+ 4637 0
= 17 4638
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
imp 4636 4643
imp 4644 89
imp 4645 89
imp 4630 4646
imp 4647 89
imp 4648 89
imp 4615 4649
imp 4650 89
imp 4651 89
imp 794 4652
imp 4653 89
imp 4654 89
imp 779 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 4609 4479
all 4670
all 4671
all 4672
all 4673
all 4674
imp 4675 4649
imp 4676 89
imp 4677 89
imp 794 4678
imp 4679 89
imp 4680 89
imp 779 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
imp 1850 4696
imp 234 4697
spec 4698 1 3027
= 0 1
imp 4700 89
imp 4701 234
imp 102 4702
spec 215 0 3027
spec 4703 1 4704
spec 102 1 3027
mp 102 4705 4706
= 517 524
= 1423 695
imp 4709 89
all 4710
imp 4711 89
= 524 1
imp 4713 89
imp 4587 4714
spec 194 517 3027
spec 4715 524 4716
imp 4708 89
= 4544 695
imp 4719 89
all 4720
imp 4721 89
imp 4714 4587
imp 4566 4723
spec 215 517 3027
spec 4724 524 4725
= 1405 524
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
+ 1406 1
= 4732 5
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
= 8 728
imp 4738 89
all 4739
imp 4740 89
imp 4737 4741
spec 2285 524 3027
spec 4742 517 4743
mp 4731 4744 3027
mp 4722 4726 4745
= 524 517
refl 517
law 4748
subst 2011 517 524 3027 4749
mp 4747 3027 4750
intro 4751
mp 4718 4746 4752
mp 4712 4717 4753
= 524 4544
refl 1
law 4756
subst 2044 1 0 3027 4757
+ 524 0
= 1 4759
+ 517 0
add0 517
law 4762
refl 4761
law 4764
subst 4760 4761 517 4763 4765
subst 4755 0 1 4758 4766
subst 4713 4536 524 3027 4767
mp 4708 4754 4768
intro 4769
refl 0
law 4771
subst 196 0 1 3027 4772
mp 196 4770 4773
intro 4774
mp 4701 4707 4775
mp 234 4699 4776
= 1405 1125
imp 4778 89
all 4779
imp 4780 89
= 7 919
imp 4782 89
all 4783
imp 4784 89
= 174 1406
imp 4786 89
all 4787
imp 4788 89
imp 4736 191
imp 4789 4790
= 670 17
imp 4792 89
all 4793
imp 4794 89
= 670 5
imp 4796 89
all 4797
imp 4798 89
imp 113 4799
imp 4795 4800
all 4801
spec 130 198 3027
spec 4802 1422 4803
spec 4791 1113 4804
spec 180 1 3027
spec 179 524 4806
+ 1 517
= 4808 524
spec 4590 517 3027
+ 5 524
= 4811 1
+ 524 5
= 1 4813
+ 1 524
= 4544 4815
spec 15 517 3027
spec 4816 1 4817
refl 4536
law 4819
subst 4814 4536 4808 4818 4820
subst 4812 4536 524 3027 4821
mp 4809 4810 4822
intro 4823
mp 4592 4807 4824
mp 4785 4805 4825
mp 4781 4826 3027
mp 4212 4777 4827
= 174 4449
imp 4829 89
all 4830
imp 4831 89
= 7 4449
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
imp 4832 4837
imp 4838 89
v n24
* 4840 5
+ 877 4841
* 4840 1
+ 117 4843
= 4842 4844
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
+ 891 4841
+ 17 4843
= 4852 4853
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
imp 4851 4861
imp 4862 89
imp 4863 89
imp 4839 4864
imp 4865 89
imp 861 4866
imp 846 4867
imp 830 4868
imp 815 4869
imp 1564 4870
all 4871
all 4872
all 4873
all 4874
all 4875
imp 4876 1645
imp 4877 89
imp 4878 89
imp 794 4879
imp 4880 89
imp 4881 89
imp 779 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
all 4900
= 174 4840
imp 4902 89
all 4903
imp 4904 89
= 7 4840
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
imp 4905 4910
imp 4911 89
v n25
* 4913 5
+ 877 4914
* 4913 1
+ 117 4916
= 4915 4917
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
+ 891 4914
+ 17 4916
= 4925 4926
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
imp 4924 4934
imp 4935 89
imp 4936 89
imp 4912 4937
imp 4938 89
imp 861 4939
imp 846 4940
imp 830 4941
imp 815 4942
imp 1564 4943
all 4944
all 4945
all 4946
all 4947
all 4948
imp 4949 1645
imp 4950 89
imp 4951 89
imp 794 4952
imp 4953 89
imp 4954 89
imp 779 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
= 221 1560
imp 4976 89
all 4977
imp 4978 89
spec 1673 1125 3027
= 764 1560
imp 4981 89
all 4982
imp 4983 89
spec 3148 1125 3153
mp 3142 4985 3155
mp 4984 4986 3027
mp 4979 4980 4987
spec 4975 1 4988
= 795 1125
imp 4990 89
all 4991
imp 4992 89
imp 4993 4479
all 4994
all 4995
all 4996
all 4997
all 4998
* 917 117
s 5000
= 764 5001
imp 5002 89
all 5003
imp 5004 89
* 1 5001
+ 5006 51
= 132 5007
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
imp 5005 5012
imp 5013 89
* 917 5
s 5015
= 221 5016
imp 5017 89
all 5018
imp 5019 89
* 1 5016
+ 5021 0
= 17 5022
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
imp 5020 5027
imp 5028 89
imp 5029 89
imp 5014 5030
imp 5031 89
imp 5032 89
imp 4999 5033
imp 5034 89
imp 5035 89
imp 794 5036
imp 5037 89
imp 5038 89
imp 779 5039
imp 5040 89
imp 5041 89
all 5042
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
= 764 1613
imp 5054 89
all 5055
imp 5056 89
+ 1618 51
= 132 5058
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
imp 5057 5063
imp 5064 89
= 221 1628
imp 5066 89
all 5067
imp 5068 89
+ 1633 0
= 17 5070
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
imp 5069 5075
imp 5076 89
imp 5077 89
imp 5065 5078
imp 5079 89
imp 5080 89
imp 4876 5081
imp 5082 89
imp 5083 89
imp 794 5084
imp 5085 89
imp 5086 89
imp 779 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
imp 800 4943
all 5102
all 5103
all 5104
all 5105
all 5106
= 764 921
imp 5108 89
all 5109
imp 5110 89
+ 926 51
= 132 5112
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
imp 5111 5117
imp 5118 89
imp 5119 950
imp 5120 89
imp 5121 89
imp 5107 5122
imp 5123 89
imp 5124 89
imp 794 5125
imp 5126 89
imp 5127 89
imp 779 5128
imp 5129 89
imp 5130 89
all 5131
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
= 795 921
imp 5143 89
all 5144
imp 5145 89
+ 926 369
= 132 5147
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
imp 5146 5152
imp 5153 89
= 918 936
imp 5155 89
all 5156
imp 5157 89
+ 941 517
= 17 5159
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
imp 5158 5164
imp 5165 89
imp 5166 89
imp 5154 5167
imp 5168 89
imp 5169 89
imp 5107 5170
imp 5171 89
imp 5172 89
imp 794 5173
imp 5174 89
imp 5175 89
imp 779 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
subst 5190 5 51 3027 3027
subst 5142 1 0 3027 5191
intro 5192
mp 196 3027 3027
intro 5194
intro 5195
mp 1939 3027 5196
intro 5197
dne 5198
mp 196 5193 5199
intro 5200
mp 1938 3027 3027
intro 5202
intro 5203
mp 1939 3027 5204
intro 5205
dne 5206
mp 1938 5201 5207
intro 5208
+ 1013 1560
= 795 5210
imp 5211 89
all 5212
imp 5213 89
imp 5214 4870
all 5215
all 5216
all 5217
all 5218
all 5219
+ 796 524
s 5221
* 5222 117
s 5223
= 4732 5224
imp 5225 89
all 5226
imp 5227 89
* 1 5224
+ 5229 728
= 132 5230
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
imp 5228 5235
imp 5236 89
* 5222 5
s 5238
= 1405 5239
imp 5240 89
all 5241
imp 5242 89
* 1 5239
+ 5244 695
= 17 5245
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
imp 5243 5250
imp 5251 89
imp 5252 89
imp 5237 5253
imp 5254 89
imp 5255 89
imp 5220 5256
imp 5257 89
imp 5258 89
imp 794 5259
imp 5260 89
imp 5261 89
imp 779 5262
imp 5263 89
imp 5264 89
all 5265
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
= 795 1013
imp 5277 89
all 5278
imp 5279 89
imp 5280 4870
all 5281
all 5282
all 5283
all 5284
all 5285
s 796
* 5287 117
s 5288
= 4732 5289
imp 5290 89
all 5291
imp 5292 89
* 1 5289
+ 5294 728
= 132 5295
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
imp 5293 5300
imp 5301 89
* 5287 5
s 5303
= 1405 5304
imp 5305 89
all 5306
imp 5307 89
* 1 5304
+ 5309 695
= 17 5310
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
imp 5308 5315
imp 5316 89
imp 5317 89
imp 5302 5318
imp 5319 89
imp 5320 89
imp 5286 5321
imp 5322 89
imp 5323 89
imp 794 5324
imp 5325 89
imp 5326 89
imp 779 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
= 795 2938
imp 5342 89
all 5343
imp 5344 89
imp 5345 4943
all 5346
all 5347
all 5348
all 5349
all 5350
+ 2816 1
* 1485 117
s 5353
= 5352 5354
imp 5355 89
all 5356
imp 5357 89
* 1 5354
+ 5359 1113
= 132 5360
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
imp 5358 5365
imp 5366 89
* 1485 5
s 5368
= 4732 5369
imp 5370 89
all 5371
imp 5372 89
* 1 5369
+ 5374 728
= 17 5375
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
imp 5373 5380
imp 5381 89
imp 5382 89
imp 5367 5383
imp 5384 89
imp 5385 89
imp 5351 5386
imp 5387 89
imp 5388 89
imp 794 5389
imp 5390 89
imp 5391 89
imp 779 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
all 5404
imp 5405 89
+ 2938 796
= 795 5407
imp 5408 89
all 5409
imp 5410 89
imp 5411 4943
all 5412
all 5413
all 5414
all 5415
all 5416
+ 1394 695
s 5418
* 5419 117
s 5420
= 5352 5421
imp 5422 89
all 5423
imp 5424 89
* 1 5421
+ 5426 1113
= 132 5427
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
imp 5425 5432
imp 5433 89
* 5419 5
s 5435
= 4732 5436
imp 5437 89
all 5438
imp 5439 89
* 1 5436
+ 5441 728
= 17 5442
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
imp 5440 5447
imp 5448 89
imp 5449 89
imp 5434 5450
imp 5451 89
imp 5452 89
imp 5417 5453
imp 5454 89
imp 5455 89
imp 794 5456
imp 5457 89
imp 5458 89
imp 779 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 5107 3259
imp 5474 89
imp 5475 89
imp 794 5476
imp 5477 89
imp 5478 89
imp 779 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
all 5491
imp 5492 89
= 17 51
imp 5494 197
imp 5495 89
imp 5493 5496
imp 5473 5497
imp 5406 5498
= 795 3559
imp 5500 89
all 5501
imp 5502 89
= 174 4913
imp 5504 89
all 5505
imp 5506 89
= 7 4913
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
imp 5507 5512
imp 5513 89
v n26
* 5515 5
+ 877 5516
* 5515 1
+ 117 5518
= 5517 5519
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
+ 891 5516
+ 17 5518
= 5527 5528
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
imp 5526 5536
imp 5537 89
imp 5538 89
imp 5514 5539
imp 5540 89
imp 861 5541
imp 846 5542
imp 830 5543
imp 815 5544
imp 5503 5545
all 5546
all 5547
all 5548
all 5549
all 5550
+ 4367 1
s 862
* 5553 117
s 5554
= 5552 5555
imp 5556 89
all 5557
imp 5558 89
* 1 5555
+ 5560 1125
= 132 5561
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
imp 5559 5566
imp 5567 89
* 5553 5
s 5569
= 5352 5570
imp 5571 89
all 5572
imp 5573 89
* 1 5570
+ 5575 1113
= 17 5576
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
imp 5574 5581
imp 5582 89
imp 5583 89
imp 5568 5584
imp 5585 89
imp 5586 89
imp 5551 5587
imp 5588 89
imp 5589 89
imp 794 5590
imp 5591 89
imp 5592 89
imp 779 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
+ 3559 1394
= 795 5608
imp 5609 89
all 5610
imp 5611 89
imp 5612 5545
all 5613
all 5614
all 5615
all 5616
all 5617
+ 862 728
s 5619
* 5620 117
s 5621
= 5552 5622
imp 5623 89
all 5624
imp 5625 89
* 1 5622
+ 5627 1125
= 132 5628
imp 5629 89
all 5630
imp 5631 89
imp 5632 89
imp 5626 5633
imp 5634 89
* 5620 5
s 5636
= 5352 5637
imp 5638 89
all 5639
imp 5640 89
* 1 5637
+ 5642 1113
= 17 5643
imp 5644 89
all 5645
imp 5646 89
imp 5647 89
imp 5641 5648
imp 5649 89
imp 5650 89
imp 5635 5651
imp 5652 89
imp 5653 89
imp 5618 5654
imp 5655 89
imp 5656 89
imp 794 5657
imp 5658 89
imp 5659 89
imp 779 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
imp 1398 5545
all 5675
all 5676
all 5677
all 5678
all 5679
imp 5680 1768
imp 5681 89
imp 5682 89
imp 794 5683
imp 5684 89
imp 5685 89
imp 779 5686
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
imp 5697 89
all 5698
imp 5699 89
imp 5700 1940
imp 5674 5701
imp 5607 5702
all 5703
= 795 4148
imp 5705 89
all 5706
imp 5707 89
= 174 5515
imp 5709 89
all 5710
imp 5711 89
= 7 5515
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
imp 5712 5717
imp 5718 89
v n27
* 5720 5
+ 877 5721
* 5720 1
+ 117 5723
= 5722 5724
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
all 5729
imp 5730 89
+ 891 5721
+ 17 5723
= 5732 5733
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
imp 5731 5741
imp 5742 89
imp 5743 89
imp 5719 5744
imp 5745 89
imp 861 5746
imp 846 5747
imp 830 5748
imp 815 5749
imp 5708 5750
all 5751
all 5752
all 5753
all 5754
all 5755
+ 1675 1
s 878
* 5758 117
s 5759
= 5757 5760
imp 5761 89
all 5762
imp 5763 89
* 1 5760
+ 5765 1560
= 132 5766
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 5764 5771
imp 5772 89
* 5758 5
s 5774
= 1423 5775
imp 5776 89
all 5777
imp 5778 89
* 1 5775
+ 5780 524
= 17 5781
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
imp 5779 5786
imp 5787 89
imp 5788 89
imp 5773 5789
imp 5790 89
imp 5791 89
imp 5756 5792
imp 5793 89
imp 5794 89
imp 794 5795
imp 5796 89
imp 5797 89
imp 779 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
+ 4148 862
= 795 5813
imp 5814 89
all 5815
imp 5816 89
imp 5817 5750
all 5818
all 5819
all 5820
all 5821
all 5822
+ 878 1113
s 5824
* 5825 117
s 5826
= 5757 5827
imp 5828 89
all 5829
imp 5830 89
* 1 5827
+ 5832 1560
= 132 5833
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
imp 5831 5838
imp 5839 89
* 5825 5
s 5841
= 1423 5842
imp 5843 89
all 5844
imp 5845 89
* 1 5842
+ 5847 524
= 17 5848
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
imp 5846 5853
imp 5854 89
imp 5855 89
imp 5840 5856
imp 5857 89
imp 5858 89
imp 5823 5859
imp 5860 89
imp 5861 89
imp 794 5862
imp 5863 89
imp 5864 89
imp 779 5865
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
imp 2809 5750
all 5880
all 5881
all 5882
all 5883
all 5884
imp 5885 2850
imp 5886 89
imp 5887 89
imp 794 5888
imp 5889 89
imp 5890 89
imp 779 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
imp 5905 1940
imp 5879 5906
imp 5812 5907
all 5908
all 5909
= 795 4330
imp 5911 89
all 5912
imp 5913 89
= 174 5720
imp 5915 89
all 5916
imp 5917 89
= 7 5720
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
imp 5918 5923
imp 5924 89
v n28
* 5926 5
+ 877 5927
* 5926 1
+ 117 5929
= 5928 5930
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
+ 891 5927
+ 17 5929
= 5938 5939
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
imp 5937 5947
imp 5948 89
imp 5949 89
imp 5925 5950
imp 5951 89
imp 861 5952
imp 846 5953
imp 830 5954
imp 815 5955
imp 5914 5956
all 5957
all 5958
all 5959
all 5960
all 5961
s 1001
* 5963 117
s 5964
= 1405 5965
imp 5966 89
all 5967
imp 5968 89
* 1 5965
+ 5970 695
= 132 5971
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
imp 5969 5976
imp 5977 89
* 5963 5
s 5979
= 1423 5980
imp 5981 89
all 5982
imp 5983 89
* 1 5980
+ 5985 524
= 17 5986
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
imp 5984 5991
imp 5992 89
imp 5993 89
imp 5978 5994
imp 5995 89
imp 5996 89
imp 5962 5997
imp 5998 89
imp 5999 89
imp 794 6000
imp 6001 89
imp 6002 89
imp 779 6003
imp 6004 89
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
all 6012
imp 6013 89
imp 6014 89
all 6015
imp 6016 89
+ 4330 878
= 795 6018
imp 6019 89
all 6020
imp 6021 89
imp 6022 5956
all 6023
all 6024
all 6025
all 6026
all 6027
+ 1001 1125
s 6029
* 6030 117
s 6031
= 1405 6032
imp 6033 89
all 6034
imp 6035 89
* 1 6032
+ 6037 695
= 132 6038
imp 6039 89
all 6040
imp 6041 89
imp 6042 89
imp 6036 6043
imp 6044 89
* 6030 5
s 6046
= 1423 6047
imp 6048 89
all 6049
imp 6050 89
* 1 6047
+ 6052 524
= 17 6053
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
imp 6051 6058
imp 6059 89
imp 6060 89
imp 6045 6061
imp 6062 89
imp 6063 89
imp 6028 6064
imp 6065 89
imp 6066 89
imp 794 6067
imp 6068 89
imp 6069 89
imp 779 6070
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
imp 4318 5956
all 6085
all 6086
all 6087
all 6088
all 6089
imp 6090 4401
imp 6091 89
imp 6092 89
imp 794 6093
imp 6094 89
imp 6095 89
imp 779 6096
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
all 6108
imp 6109 89
imp 6110 1940
imp 6084 6111
imp 6017 6112
all 6113
all 6114
all 6115
= 174 5926
imp 6117 89
all 6118
imp 6119 89
= 7 5926
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
imp 6120 6125
imp 6126 89
v n29
* 6128 5
+ 877 6129
* 6128 1
+ 117 6131
= 6130 6132
imp 6133 89
all 6134
imp 6135 89
imp 6136 89
all 6137
imp 6138 89
+ 891 6129
+ 17 6131
= 6140 6141
imp 6142 89
all 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
imp 6139 6149
imp 6150 89
imp 6151 89
imp 6127 6152
imp 6153 89
imp 861 6154
imp 846 6155
imp 830 6156
imp 815 6157
imp 1398 6158
all 6159
all 6160
all 6161
all 6162
all 6163
imp 6164 1442
imp 6165 89
imp 6166 89
imp 794 6167
imp 6168 89
imp 6169 89
imp 779 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
imp 6175 89
all 6176
imp 6177 89
imp 6178 89
all 6179
imp 6180 89
imp 6181 89
all 6182
imp 6183 89
+ 1394 1001
= 795 6185
imp 6186 89
all 6187
imp 6188 89
imp 6189 6158
all 6190
all 6191
all 6192
all 6193
all 6194
+ 728 1560
s 6196
* 6197 117
s 6198
= 1405 6199
imp 6200 89
all 6201
imp 6202 89
* 1 6199
+ 6204 695
= 132 6205
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
imp 6203 6210
imp 6211 89
* 6197 5
s 6213
= 1423 6214
imp 6215 89
all 6216
imp 6217 89
* 1 6214
+ 6219 524
= 17 6220
imp 6221 89
all 6222
imp 6223 89
imp 6224 89
imp 6218 6225
imp 6226 89
imp 6227 89
imp 6212 6228
imp 6229 89
imp 6230 89
imp 6195 6231
imp 6232 89
imp 6233 89
imp 794 6234
imp 6235 89
imp 6236 89
imp 779 6237
imp 6238 89
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
all 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
= 795 1001
imp 6252 89
all 6253
imp 6254 89
imp 6255 6158
all 6256
all 6257
all 6258
all 6259
all 6260
* 1675 117
s 6262
= 918 6263
imp 6264 89
all 6265
imp 6266 89
* 1 6263
+ 6268 517
= 132 6269
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
imp 6267 6274
imp 6275 89
* 1675 5
s 6277
= 795 6278
imp 6279 89
all 6280
imp 6281 89
* 1 6278
+ 6283 369
= 17 6284
imp 6285 89
all 6286
imp 6287 89
imp 6288 89
imp 6282 6289
imp 6290 89
imp 6291 89
imp 6276 6292
imp 6293 89
imp 6294 89
imp 6261 6295
imp 6296 89
imp 6297 89
imp 794 6298
imp 6299 89
imp 6300 89
imp 779 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
all 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
imp 6315 1940
imp 6251 6316
imp 6184 6317
all 6318
all 6319
all 6320
all 6321
= 764 1394
imp 6323 89
all 6324
imp 6325 89
= 764 862
imp 6327 89
all 6328
imp 6329 89
= 174 6128
imp 6331 89
all 6332
imp 6333 89
= 7 6128
imp 6335 89
all 6336
imp 6337 89
imp 6338 89
imp 6334 6339
imp 6340 89
v n30
* 6342 5
+ 877 6343
* 6342 1
+ 117 6345
= 6344 6346
imp 6347 89
all 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
+ 891 6343
+ 17 6345
= 6354 6355
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
imp 6353 6363
imp 6364 89
imp 6365 89
imp 6341 6366
imp 6367 89
imp 861 6368
imp 846 6369
imp 830 6370
imp 815 6371
imp 1398 6372
all 6373
all 6374
all 6375
all 6376
all 6377
imp 6378 1442
imp 6379 89
imp 6380 89
imp 794 6381
imp 6382 89
imp 6383 89
imp 779 6384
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
imp 2743 6372
all 6399
all 6400
all 6401
all 6402
all 6403
imp 6404 2785
imp 6405 89
imp 6406 89
imp 794 6407
imp 6408 89
imp 6409 89
imp 779 6410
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
imp 2809 6372
all 6425
all 6426
all 6427
all 6428
all 6429
imp 6430 2850
imp 6431 89
imp 6432 89
imp 794 6433
imp 6434 89
imp 6435 89
imp 779 6436
imp 6437 89
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
all 6448
imp 6449 89
imp 6450 1940
imp 6424 6451
imp 6398 6452
all 6453
all 6454
all 6455
all 6456
all 6457
imp 6330 6458
spec 2880 796 3027
spec 6459 17 6460
mp 6326 6461 3027
spec 6322 695 6462
spec 6116 132 6463
spec 5910 117 6464
spec 5704 5 6465
spec 5499 1 6466
mp 5341 6467 3027
= 795 5436
imp 6469 89
all 6470
imp 6471 89
+ 5441 369
= 17 6473
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
imp 6472 6478
imp 6479 89
imp 6480 89
imp 5434 6481
imp 6482 89
imp 6483 89
imp 5417 6484
imp 6485 89
imp 6486 89
imp 794 6487
imp 6488 89
imp 6489 89
imp 779 6490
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
imp 6501 89
all 6502
imp 6503 89
= 117 369
= 132 517
imp 6506 89
imp 6505 6507
= 1423 1394
imp 6509 89
all 6510
imp 6511 89
* 796 369
+ 6513 517
= 6514 524
imp 6515 89
imp 6512 6516
imp 6517 89
* 796 117
+ 6519 132
= 6520 524
imp 6521 89
imp 1398 6522
imp 6523 89
= 918 862
imp 6525 89
all 6526
imp 6527 89
* 1394 132
+ 6529 369
= 6530 695
imp 6531 89
imp 6528 6532
imp 6533 89
* 1394 517
+ 6535 1
= 6536 695
imp 6537 89
imp 870 6538
imp 6539 89
= 369 1
imp 6541 89
imp 6506 6542
imp 6543 89
imp 6540 6544
imp 6534 6545
= 1423 878
imp 6547 89
all 6548
imp 6549 89
* 862 369
+ 6551 517
= 6552 728
imp 6553 89
imp 6550 6554
imp 6555 89
+ 3041 1
= 6557 728
imp 6558 89
imp 2679 6559
imp 6560 89
= 369 5
imp 6562 4579
imp 6563 89
imp 6561 6564
imp 6556 6565
all 6566
= 670 1001
imp 6568 89
all 6569
imp 6570 89
* 878 517
+ 6572 17
= 6573 1113
imp 6574 89
imp 6571 6575
imp 6576 89
+ 879 1
= 6578 1113
imp 6579 89
imp 1009 6580
imp 6581 89
= 517 5
imp 6583 1318
imp 6584 89
imp 6582 6585
imp 6577 6586
all 6587
all 6588
= 670 1013
imp 6590 89
all 6591
imp 6592 89
* 1001 117
+ 6594 17
= 6595 1125
imp 6596 89
imp 6593 6597
imp 6598 89
+ 2683 1
= 6600 1125
imp 6601 89
imp 2934 6602
imp 6603 89
imp 6604 1320
imp 6599 6605
all 6606
all 6607
all 6608
= 1302 1560
imp 6610 89
imp 1300 6611
imp 6612 89
= 1311 1560
imp 6614 89
imp 1310 6615
imp 6616 89
imp 6617 1320
imp 6613 6618
all 6619
all 6620
all 6621
all 6622
spec 1327 524 3027
spec 6623 796 6624
spec 6609 117 6625
spec 6589 132 6626
spec 6567 369 6627
spec 6546 517 6628
= 567 1394
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
imp 1398 6634
mp 1398 3027 3027
intro 6636
intro 6637
mp 6635 3027 6638
intro 6639
dne 6640
mp 1398 3027 6641
= 1 695
refl 524
law 6644
subst 6643 524 6520 3027 6645
mp 6521 6642 6646
intro 6647
mp 6524 6629 6648
= 918 1394
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
imp 6512 6654
mp 6512 3027 3027
intro 6656
intro 6657
mp 6655 3027 6658
intro 6659
dne 6660
mp 6512 3027 6661
subst 6643 524 6514 3027 6645
mp 6515 6662 6663
intro 6664
mp 6518 6649 6665
mp 6505 3027 3027
intro 6667
intro 6668
mp 6508 6666 6669
intro 6670
dne 6671
refl 117
law 6673
subst 2167 117 369 6672 6674
= 795 5421
imp 6676 89
all 6677
imp 6678 89
+ 5426 369
= 132 6680
imp 6681 89
all 6682
imp 6683 89
imp 6684 89
imp 6679 6685
imp 6686 89
= 5552 5436
imp 6688 89
all 6689
imp 6690 89
+ 5441 1125
= 17 6692
imp 6693 89
all 6694
imp 6695 89
imp 6696 89
imp 6691 6697
imp 6698 89
imp 6699 89
imp 6687 6700
imp 6701 89
imp 6702 89
imp 5417 6703
imp 6704 89
imp 6705 89
imp 794 6706
imp 6707 89
imp 6708 89
imp 779 6709
imp 6710 89
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
all 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
mp 6506 3027 3027
intro 6724
intro 6725
mp 6508 6666 6726
intro 6727
dne 6728
refl 132
law 6730
subst 1977 132 517 6729 6731
imp 4609 4943
all 6733
all 6734
all 6735
all 6736
all 6737
= 5757 4617
imp 6739 89
all 6740
imp 6741 89
+ 4622 1560
= 132 6743
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
imp 6742 6748
imp 6749 89
= 5552 4632
imp 6751 89
all 6752
imp 6753 89
+ 4637 1125
= 17 6755
imp 6756 89
all 6757
imp 6758 89
imp 6759 89
imp 6754 6760
imp 6761 89
imp 6762 89
imp 6750 6763
imp 6764 89
imp 6765 89
imp 6738 6766
imp 6767 89
imp 6768 89
imp 794 6769
imp 6770 89
imp 6771 89
imp 779 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
all 6784
imp 6785 89
+ 695 17
+ 728 117
= 1 6788
refl 6787
law 6790
subst 6789 6787 728 3027 6791
subst 6786 728 6787 6792 3027
subst 6723 517 132 6732 6793
subst 6504 369 117 6675 6794
mp 5276 6468 6795
mp 4896 6796 3027
mp 1940 5209 6797
mp 5101 3027 6798
intro 6799
gen 6800
mp 4898 3027 6801
intro 6802
dne 6803
mp 5053 3027 6804
intro 6805
gen 6806
mp 4901 4989 6807
intro 6808
dne 6809
mp 4669 4828 6810
mp 89 3027 6811
intro 6812
gen 6813
mp 4539 4605 6814
intro 6815
dne 6816
intro 6817
dne 6818
mp 4529 3027 6819
intro 6820
= 4544 517
imp 6822 89
all 6823
= 3750 919
imp 6825 89
all 6826
imp 6827 89
imp 4587 4566
imp 6828 6829
= 3968 17
imp 6831 89
all 6832
imp 6833 89
= 3968 5
imp 6835 89
all 6836
imp 6837 89
imp 113 6838
imp 6834 6839
all 6840
spec 130 517 3027
spec 6841 917 6842
spec 6830 369 6843
spec 107 517 3027
mp 4548 6844 6845
mp 4534 6846 3027
= 695 1
imp 6848 89
imp 4736 6849
spec 194 524 3027
spec 6850 517 6851
mp 4730 6852 3027
= 695 3750
+ 695 0
= 1 6855
add0 524
law 6857
refl 4759
law 6859
subst 6856 4759 524 6858 6860
subst 6854 0 1 4758 6861
subst 6848 4544 517 3027 6862
mp 4747 6853 6863
intro 6864
mp 196 6865 4773
intro 6866
mp 4701 4707 6867
mp 234 4699 6868
= 1423 1125
imp 6870 89
all 6871
imp 6872 89
= 7 1422
imp 6874 89
all 6875
imp 6876 89
= 174 919
imp 6878 89
all 6879
imp 6880 89
imp 4587 191
imp 6881 6882
spec 4802 917 4803
spec 6883 1113 6884
= 8 524
imp 6886 89
all 6887
imp 6888 89
spec 179 517 4806
= 4815 517
spec 6887 524 3027
+ 5 695
= 6893 1
+ 695 5
= 1 6895
spec 3751 1 3752
refl 4544
law 6898
subst 6896 4544 4815 6897 6899
subst 6894 4544 517 3027 6900
mp 6891 6892 6901
intro 6902
mp 6889 6890 6903
mp 6877 6885 6904
mp 6873 6905 3027
mp 4212 6869 6906
+ 2938 1560
= 795 6908
imp 6909 89
all 6910
imp 6911 89
imp 6912 4870
all 6913
all 6914
all 6915
all 6916
all 6917
+ 1394 524
s 6919
* 6920 117
s 6921
= 5552 6922
imp 6923 89
all 6924
imp 6925 89
* 1 6922
+ 6927 1125
= 132 6928
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
imp 6926 6933
imp 6934 89
* 6920 5
s 6936
= 5352 6937
imp 6938 89
all 6939
imp 6940 89
* 1 6937
+ 6942 1113
= 17 6943
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
imp 6941 6948
imp 6949 89
imp 6950 89
imp 6935 6951
imp 6952 89
imp 6953 89
imp 6918 6954
imp 6955 89
imp 6956 89
imp 794 6957
imp 6958 89
imp 6959 89
imp 779 6960
imp 6961 89
imp 6962 89
all 6963
imp 6964 89
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
all 6969
imp 6970 89
imp 6971 89
all 6972
imp 6973 89
imp 5345 4870
all 6975
all 6976
all 6977
all 6978
all 6979
= 5552 5354
imp 6981 89
all 6982
imp 6983 89
+ 5359 1125
= 132 6985
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
imp 6984 6990
imp 6991 89
= 5352 5369
imp 6993 89
all 6994
imp 6995 89
+ 5374 1113
= 17 6997
imp 6998 89
all 6999
imp 7000 89
imp 7001 89
imp 6996 7002
imp 7003 89
imp 7004 89
imp 6992 7005
imp 7006 89
imp 7007 89
imp 6980 7008
imp 7009 89
imp 7010 89
imp 794 7011
imp 7012 89
imp 7013 89
imp 779 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
all 7026
imp 7027 89
imp 5503 4943
all 7029
all 7030
all 7031
all 7032
all 7033
= 5757 5555
imp 7035 89
all 7036
imp 7037 89
+ 5560 1560
= 132 7039
imp 7040 89
all 7041
imp 7042 89
imp 7043 89
imp 7038 7044
imp 7045 89
= 5552 5570
imp 7047 89
all 7048
imp 7049 89
+ 5575 1125
= 17 7051
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
imp 7050 7056
imp 7057 89
imp 7058 89
imp 7046 7059
imp 7060 89
imp 7061 89
imp 7034 7062
imp 7063 89
imp 7064 89
imp 794 7065
imp 7066 89
imp 7067 89
imp 779 7068
imp 7069 89
imp 7070 89
all 7071
imp 7072 89
imp 7073 89
all 7074
imp 7075 89
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
all 7080
imp 7081 89
+ 3559 796
= 795 7083
imp 7084 89
all 7085
imp 7086 89
imp 7087 4943
all 7088
all 7089
all 7090
all 7091
all 7092
+ 862 695
s 7094
* 7095 117
s 7096
= 5757 7097
imp 7098 89
all 7099
imp 7100 89
* 1 7097
+ 7102 1560
= 132 7103
imp 7104 89
all 7105
imp 7106 89
imp 7107 89
imp 7101 7108
imp 7109 89
* 7095 5
s 7111
= 5552 7112
imp 7113 89
all 7114
imp 7115 89
* 1 7112
+ 7117 1125
= 17 7118
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
imp 7116 7123
imp 7124 89
imp 7125 89
imp 7110 7126
imp 7127 89
imp 7128 89
imp 7093 7129
imp 7130 89
imp 7131 89
imp 794 7132
imp 7133 89
imp 7134 89
imp 779 7135
imp 7136 89
imp 7137 89
all 7138
imp 7139 89
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
all 7144
imp 7145 89
imp 7146 89
all 7147
imp 7148 89
imp 7149 5497
imp 7082 7150
imp 5708 5545
all 7152
all 7153
all 7154
all 7155
all 7156
+ 5287 1
= 7158 5760
imp 7159 89
all 7160
imp 7161 89
+ 5765 796
= 132 7163
imp 7164 89
all 7165
imp 7166 89
imp 7167 89
imp 7162 7168
imp 7169 89
= 5757 5775
imp 7171 89
all 7172
imp 7173 89
+ 5780 1560
= 17 7175
imp 7176 89
all 7177
imp 7178 89
imp 7179 89
imp 7174 7180
imp 7181 89
imp 7182 89
imp 7170 7183
imp 7184 89
imp 7185 89
imp 7157 7186
imp 7187 89
imp 7188 89
imp 794 7189
imp 7190 89
imp 7191 89
imp 779 7192
imp 7193 89
imp 7194 89
all 7195
imp 7196 89
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
all 7201
imp 7202 89
imp 7203 89
all 7204
imp 7205 89
+ 4148 1394
= 795 7207
imp 7208 89
all 7209
imp 7210 89
imp 7211 5545
all 7212
all 7213
all 7214
all 7215
all 7216
+ 878 728
s 7218
* 7219 117
s 7220
= 7158 7221
imp 7222 89
all 7223
imp 7224 89
* 1 7221
+ 7226 796
= 132 7227
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
imp 7225 7232
imp 7233 89
* 7219 5
s 7235
= 5757 7236
imp 7237 89
all 7238
imp 7239 89
* 1 7236
+ 7241 1560
= 17 7242
imp 7243 89
all 7244
imp 7245 89
imp 7246 89
imp 7240 7247
imp 7248 89
imp 7249 89
imp 7234 7250
imp 7251 89
imp 7252 89
imp 7217 7253
imp 7254 89
imp 7255 89
imp 794 7256
imp 7257 89
imp 7258 89
imp 779 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
all 7271
imp 7272 89
imp 7273 5701
imp 7206 7274
all 7275
imp 5914 5750
all 7277
all 7278
all 7279
all 7280
all 7281
+ 1485 1
= 7283 5965
imp 7284 89
all 7285
imp 7286 89
+ 5970 1394
= 132 7288
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
imp 7287 7293
imp 7294 89
imp 7295 5994
imp 7296 89
imp 7297 89
imp 7282 7298
imp 7299 89
imp 7300 89
imp 794 7301
imp 7302 89
imp 7303 89
imp 779 7304
imp 7305 89
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
all 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
+ 4330 862
= 795 7319
imp 7320 89
all 7321
imp 7322 89
imp 7323 5750
all 7324
all 7325
all 7326
all 7327
all 7328
+ 1001 1113
s 7330
* 7331 117
s 7332
= 7283 7333
imp 7334 89
all 7335
imp 7336 89
* 1 7333
+ 7338 1394
= 132 7339
imp 7340 89
all 7341
imp 7342 89
imp 7343 89
imp 7337 7344
imp 7345 89
* 7331 5
s 7347
= 1423 7348
imp 7349 89
all 7350
imp 7351 89
* 1 7348
+ 7353 524
= 17 7354
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
imp 7352 7359
imp 7360 89
imp 7361 89
imp 7346 7362
imp 7363 89
imp 7364 89
imp 7329 7365
imp 7366 89
imp 7367 89
imp 794 7368
imp 7369 89
imp 7370 89
imp 779 7371
imp 7372 89
imp 7373 89
all 7374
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
imp 7385 5906
imp 7318 7386
all 7387
all 7388
= 795 4449
imp 7390 89
all 7391
imp 7392 89
imp 7393 5956
all 7394
all 7395
all 7396
all 7397
all 7398
s 1013
* 7400 117
s 7401
= 1405 7402
imp 7403 89
all 7404
imp 7405 89
* 1 7402
+ 7407 695
= 132 7408
imp 7409 89
all 7410
imp 7411 89
imp 7412 89
imp 7406 7413
imp 7414 89
* 7400 5
s 7416
= 1423 7417
imp 7418 89
all 7419
imp 7420 89
* 1 7417
+ 7422 524
= 17 7423
imp 7424 89
all 7425
imp 7426 89
imp 7427 89
imp 7421 7428
imp 7429 89
imp 7430 89
imp 7415 7431
imp 7432 89
imp 7433 89
imp 7399 7434
imp 7435 89
imp 7436 89
imp 794 7437
imp 7438 89
imp 7439 89
imp 779 7440
imp 7441 89
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
+ 4449 878
= 795 7455
imp 7456 89
all 7457
imp 7458 89
imp 7459 5956
all 7460
all 7461
all 7462
all 7463
all 7464
+ 1013 1125
s 7466
* 7467 117
s 7468
= 1405 7469
imp 7470 89
all 7471
imp 7472 89
* 1 7469
+ 7474 695
= 132 7475
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
imp 7473 7480
imp 7481 89
* 7467 5
s 7483
= 1423 7484
imp 7485 89
all 7486
imp 7487 89
* 1 7484
+ 7489 524
= 17 7490
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
imp 7488 7495
imp 7496 89
imp 7497 89
imp 7482 7498
imp 7499 89
imp 7500 89
imp 7465 7501
imp 7502 89
imp 7503 89
imp 794 7504
imp 7505 89
imp 7506 89
imp 779 7507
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
imp 7518 89
all 7519
imp 7520 89
imp 7521 6111
imp 7454 7522
all 7523
all 7524
all 7525
spec 6322 728 6462
spec 7526 517 7527
spec 7389 369 7528
spec 7276 5 7529
spec 7151 1 7530
mp 7028 7531 3027
= 795 7112
imp 7533 89
all 7534
imp 7535 89
+ 7117 369
= 17 7537
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
imp 7536 7542
imp 7543 89
imp 7544 89
imp 7110 7545
imp 7546 89
imp 7547 89
imp 7093 7548
imp 7549 89
imp 7550 89
imp 794 7551
imp 7552 89
imp 7553 89
imp 779 7554
imp 7555 89
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
all 7563
imp 7564 89
imp 7565 89
all 7566
imp 7567 89
= 517 132
imp 7569 89
imp 2652 7570
= 1405 862
imp 7572 89
all 7573
imp 7574 89
+ 6535 524
= 7576 695
imp 7577 89
imp 7575 7578
imp 7579 89
+ 6529 1
= 7581 695
imp 7582 89
imp 870 7583
imp 7584 89
imp 7569 4714
imp 7586 89
imp 7585 7587
imp 7580 7588
= 4732 878
imp 7590 89
all 7591
imp 7592 89
* 862 524
+ 7594 695
= 7595 728
imp 7596 89
imp 7593 7597
imp 7598 89
= 524 5
imp 7600 6849
imp 7601 89
imp 6561 7602
imp 7599 7603
all 7604
* 878 695
+ 7606 17
= 7607 1113
imp 7608 89
imp 6571 7609
imp 7610 89
= 695 5
imp 7612 1318
imp 7613 89
imp 6582 7614
imp 7611 7615
all 7616
all 7617
spec 6609 369 6625
spec 7618 517 7619
spec 7605 117 7620
spec 7589 132 7621
mp 6518 7622 6665
mp 6524 7623 6648
mp 2652 3027 3027
intro 7625
intro 7626
mp 7571 7624 7627
intro 7628
dne 7629
subst 4598 369 117 7630 4600
= 795 7097
imp 7632 89
all 7633
imp 7634 89
+ 7102 369
= 132 7636
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
imp 7635 7641
imp 7642 89
= 4732 7112
imp 7644 89
all 7645
imp 7646 89
+ 7117 728
= 17 7648
imp 7649 89
all 7650
imp 7651 89
imp 7652 89
imp 7647 7653
imp 7654 89
imp 7655 89
imp 7643 7656
imp 7657 89
imp 7658 89
imp 7093 7659
imp 7660 89
imp 7661 89
imp 794 7662
imp 7663 89
imp 7664 89
imp 779 7665
imp 7666 89
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
all 7674
imp 7675 89
imp 7676 89
all 7677
imp 7678 89
mp 7569 3027 3027
intro 7680
intro 7681
mp 7571 7624 7682
intro 7683
dne 7684
subst 2011 517 132 7685 4749
= 5352 4617
imp 7687 89
all 7688
imp 7689 89
+ 4622 1113
= 132 7691
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
imp 7690 7696
imp 7697 89
= 4732 4632
imp 7699 89
all 7700
imp 7701 89
+ 4637 728
= 17 7703
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
imp 7702 7708
imp 7709 89
imp 7710 89
imp 7698 7711
imp 7712 89
imp 7713 89
imp 6738 7714
imp 7715 89
imp 7716 89
imp 794 7717
imp 7718 89
imp 7719 89
imp 779 7720
imp 7721 89
imp 7722 89
all 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
all 7732
imp 7733 89
+ 728 17
+ 1113 117
= 1 7736
refl 7735
law 7738
subst 7737 7735 695 3027 7739
subst 7734 695 7735 7740 3027
subst 7679 132 517 7686 7741
subst 7568 117 369 7631 7742
mp 6974 7532 7743
mp 4896 7744 3027
mp 1940 5209 7745
mp 5101 3027 7746
intro 7747
gen 7748
mp 4898 3027 7749
intro 7750
dne 7751
mp 5053 3027 7752
intro 7753
gen 7754
mp 4901 4989 7755
intro 7756
dne 7757
mp 4669 6907 7758
mp 89 3027 7759
intro 7760
gen 7761
mp 6824 6847 7762
intro 7763
dne 7764
intro 7765
dne 7766
mp 4529 3027 7767
intro 7768
mp 4535 6821 7769
intro 7770
dne 7771
mp 4529 3027 7772
intro 7773
mp 4529 3027 3027
intro 7775
mp 4530 7774 7776
intro 7777
dne 7778
intro 7779
mp 4265 3027 3027
intro 7781
intro 7782
mp 4267 3027 7783
intro 7784
dne 7785
mp 4265 7780 7786
intro 7787
mp 4215 3027 3027
intro 7789
intro 7790
mp 4267 3027 7791
intro 7792
dne 7793
mp 4215 7788 7794
intro 7795
mp 4268 3027 3027
intro 7797
intro 7798
mp 4270 3027 7799
intro 7800
dne 7801
mp 4268 7796 7802
intro 7803
mp 4264 3027 3027
intro 7805
intro 7806
mp 4270 3027 7807
intro 7808
dne 7809
mp 4264 7804 7810
intro 7811
mp 4271 7812 3027
mp 4529 3027 7813
intro 7814
gen 7815
mp 4273 3027 7816
intro 7817
dne 7818
mp 4528 3027 7819
intro 7820
gen 7821
mp 4276 4527 7822
intro 7823
dne 7824
intro 7825
mp 3003 3027 3027
intro 7827
intro 7828
mp 3005 3027 7829
intro 7830
dne 7831
mp 3003 7826 7832
intro 7833
mp 3001 3027 3027
intro 7835
intro 7836
mp 3005 3027 7837
intro 7838
dne 7839
mp 3001 7834 7840
intro 7841
mp 3006 3027 3027
intro 7843
intro 7844
mp 3525 3027 7845
intro 7846
dne 7847
mp 3006 7842 7848
intro 7849
mp 3524 3027 3027
intro 7851
intro 7852
mp 3525 3027 7853
intro 7854
dne 7855
mp 3524 7850 7856
intro 7857
mp 3526 7858 3027
mp 2041 3027 7859
intro 7860
gen 7861
mp 3528 3027 7862
intro 7863
dne 7864
mp 4238 3027 7865
intro 7866
gen 7867
mp 3531 4237 7868
intro 7869
dne 7870
intro 7871
intro 7872
intro 7873
intro 7874
gen 7875
gen 7876
gen 7877
mp 2223 4085 7878
mp 3398 3027 7879
intro 7880
gen 7881
mp 1101 3027 7882
intro 7883
dne 7884
mp 3393 3027 7885
intro 7886
gen 7887
mp 1104 3388 7888
intro 7889
dne 7890
intro 7891
intro 7892
gen 7893
gen 7894
intro 7895
imp 1489 2712
all 7897
all 7898
all 7899
all 7900
all 7901
= 1405 1498
imp 7903 89
all 7904
imp 7905 89
+ 1503 695
= 132 7907
imp 7908 89
all 7909
imp 7910 89
imp 7911 89
imp 7906 7912
imp 7913 89
= 1423 1513
imp 7915 89
all 7916
imp 7917 89
+ 1518 524
= 17 7919
imp 7920 89
all 7921
imp 7922 89
imp 7923 89
imp 7918 7924
imp 7925 89
imp 7926 89
imp 7914 7927
imp 7928 89
imp 7929 89
imp 7902 7930
imp 7931 89
imp 7932 89
imp 794 7933
imp 7934 89
imp 7935 89
imp 779 7936
imp 7937 89
imp 7938 89
all 7939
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
+ 1485 862
= 795 7951
imp 7952 89
all 7953
imp 7954 89
imp 7955 2712
all 7956
all 7957
all 7958
all 7959
all 7960
+ 1406 1113
s 7962
* 7963 117
s 7964
= 1405 7965
imp 7966 89
all 7967
imp 7968 89
* 1 7965
+ 7970 695
= 132 7971
imp 7972 89
all 7973
imp 7974 89
imp 7975 89
imp 7969 7976
imp 7977 89
* 7963 5
s 7979
= 1423 7980
imp 7981 89
all 7982
imp 7983 89
* 1 7980
+ 7985 524
= 17 7986
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
imp 7984 7991
imp 7992 89
imp 7993 89
imp 7978 7994
imp 7995 89
imp 7996 89
imp 7961 7997
imp 7998 89
imp 7999 89
imp 794 8000
imp 8001 89
imp 8002 89
imp 779 8003
imp 8004 89
imp 8005 89
all 8006
imp 8007 89
imp 8008 89
all 8009
imp 8010 89
imp 8011 89
all 8012
imp 8013 89
imp 8014 89
all 8015
imp 8016 89
imp 8017 2871
imp 7950 8018
all 8019
all 8020
all 8021
all 8022
imp 2877 8023
all 8024
imp 1112 910
all 8026
all 8027
all 8028
all 8029
all 8030
= 1405 766
imp 8032 89
all 8033
imp 8034 89
+ 771 695
= 132 8036
imp 8037 89
all 8038
imp 8039 89
imp 8040 89
imp 8035 8041
imp 8042 89
= 1423 781
imp 8044 89
all 8045
imp 8046 89
+ 786 524
= 17 8048
imp 8049 89
all 8050
imp 8051 89
imp 8052 89
imp 8047 8053
imp 8054 89
imp 8055 89
imp 8043 8056
imp 8057 89
imp 8058 89
imp 8031 8059
imp 8060 89
imp 8061 89
imp 794 8062
imp 8063 89
imp 8064 89
imp 779 8065
imp 8066 89
imp 8067 89
all 8068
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
+ 0 1394
= 795 8080
imp 8081 89
all 8082
imp 8083 89
imp 8084 910
all 8085
all 8086
all 8087
all 8088
all 8089
+ 0 728
s 8091
* 8092 117
s 8093
= 1405 8094
imp 8095 89
all 8096
imp 8097 89
* 1 8094
+ 8099 695
= 132 8100
imp 8101 89
all 8102
imp 8103 89
imp 8104 89
imp 8098 8105
imp 8106 89
* 8092 5
s 8108
= 1423 8109
imp 8110 89
all 8111
imp 8112 89
* 1 8109
+ 8114 524
= 17 8115
imp 8116 89
all 8117
imp 8118 89
imp 8119 89
imp 8113 8120
imp 8121 89
imp 8122 89
imp 8107 8123
imp 8124 89
imp 8125 89
imp 8090 8126
imp 8127 89
imp 8128 89
imp 794 8129
imp 8130 89
imp 8131 89
imp 779 8132
imp 8133 89
imp 8134 89
all 8135
imp 8136 89
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
all 8141
imp 8142 89
imp 8143 89
all 8144
imp 8145 89
imp 1788 1940
imp 8146 8147
imp 8079 8148
all 8149
all 8150
all 8151
all 8152
ind 2877
= 117 51
imp 1201 89
imp 8155 8156
imp 1112 2712
all 8158
all 8159
all 8160
all 8161
all 8162
= 4732 766
imp 8164 89
all 8165
imp 8166 89
+ 771 728
= 132 8168
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
imp 8167 8173
imp 8174 89
imp 8175 1914
imp 8176 89
imp 8177 89
imp 8163 8178
imp 8179 89
imp 8180 89
imp 794 8181
imp 8182 89
imp 8183 89
imp 779 8184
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
imp 8195 89
all 8196
imp 8197 89
= 132 51
imp 8199 197
imp 8200 89
imp 8198 8201
imp 1112 1043
all 8203
all 8204
all 8205
all 8206
all 8207
imp 8208 1917
imp 8209 89
imp 8210 89
imp 794 8211
imp 8212 89
imp 8213 89
imp 779 8214
imp 8215 89
imp 8216 89
all 8217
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
imp 8228 1940
all 8229
spec 1943 369 3027
spec 8230 117 8231
spec 8202 17 8232
mp 8079 8233 3027
mp 8155 3027 3027
intro 8235
intro 8236
mp 8157 8234 8237
intro 8238
dne 8239
imp 1222 89
imp 2071 8241
= 1423 2818
imp 8243 89
all 8244
imp 8245 89
+ 2823 524
= 132 8247
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
imp 8246 8252
imp 8253 89
= 918 2833
imp 8255 89
all 8256
imp 8257 89
+ 2838 517
= 17 8259
imp 8260 89
all 8261
imp 8262 89
imp 8263 89
imp 8258 8264
imp 8265 89
imp 8266 89
imp 8254 8267
imp 8268 89
imp 8269 89
imp 2815 8270
imp 8271 89
imp 8272 89
imp 794 8273
imp 8274 89
imp 8275 89
imp 779 8276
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
= 4732 2818
imp 8291 89
all 8292
imp 8293 89
+ 2823 728
= 132 8295
imp 8296 89
all 8297
imp 8298 89
imp 8299 89
imp 8294 8300
imp 8301 89
imp 8302 2847
imp 8303 89
imp 8304 89
imp 2815 8305
imp 8306 89
imp 8307 89
imp 794 8308
imp 8309 89
imp 8310 89
imp 779 8311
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
imp 8322 89
all 8323
imp 8324 89
imp 2088 192
imp 8326 89
imp 8325 8327
imp 8290 8328
imp 4318 1043
all 8330
all 8331
all 8332
all 8333
all 8334
= 1405 4369
imp 8336 89
all 8337
imp 8338 89
+ 4374 695
= 132 8340
imp 8341 89
all 8342
imp 8343 89
imp 8344 89
imp 8339 8345
imp 8346 89
= 1423 4384
imp 8348 89
all 8349
imp 8350 89
+ 4389 524
= 17 8352
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
imp 8351 8357
imp 8358 89
imp 8359 89
imp 8347 8360
imp 8361 89
imp 8362 89
imp 8335 8363
imp 8364 89
imp 8365 89
imp 794 8366
imp 8367 89
imp 8368 89
imp 779 8369
imp 8370 89
imp 8371 89
all 8372
imp 8373 89
imp 8374 89
all 8375
imp 8376 89
imp 8377 89
all 8378
imp 8379 89
imp 8380 89
all 8381
imp 8382 89
imp 8335 4401
imp 8384 89
imp 8385 89
imp 794 8386
imp 8387 89
imp 8388 89
imp 779 8389
imp 8390 89
imp 8391 89
all 8392
imp 8393 89
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
all 8398
imp 8399 89
imp 8400 89
all 8401
imp 8402 89
imp 8403 1320
imp 8383 8404
all 8405
imp 6255 2968
all 8407
all 8408
all 8409
all 8410
all 8411
= 4732 6263
imp 8413 89
all 8414
imp 8415 89
+ 6268 728
= 132 8417
imp 8418 89
all 8419
imp 8420 89
imp 8421 89
imp 8416 8422
imp 8423 89
= 1423 6278
imp 8425 89
all 8426
imp 8427 89
+ 6283 524
= 17 8429
imp 8430 89
all 8431
imp 8432 89
imp 8433 89
imp 8428 8434
imp 8435 89
imp 8436 89
imp 8424 8437
imp 8438 89
imp 8439 89
imp 8412 8440
imp 8441 89
imp 8442 89
imp 794 8443
imp 8444 89
imp 8445 89
imp 779 8446
imp 8447 89
imp 8448 89
all 8449
imp 8450 89
imp 8451 89
all 8452
imp 8453 89
imp 8454 89
all 8455
imp 8456 89
imp 8457 89
all 8458
imp 8459 89
imp 8412 6295
imp 8461 89
imp 8462 89
imp 794 8463
imp 8464 89
imp 8465 89
imp 779 8466
imp 8467 89
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
all 8475
imp 8476 89
imp 8477 89
all 8478
imp 8479 89
= 132 5
imp 8481 1318
imp 8482 89
imp 8480 8483
imp 8460 8484
all 8485
all 8486
imp 5280 3589
all 8488
all 8489
all 8490
all 8491
all 8492
= 1405 5289
imp 8494 89
all 8495
imp 8496 89
+ 5294 695
= 132 8498
imp 8499 89
all 8500
imp 8501 89
imp 8502 89
imp 8497 8503
imp 8504 89
= 1423 5304
imp 8506 89
all 8507
imp 8508 89
+ 5309 524
= 17 8510
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
imp 8509 8515
imp 8516 89
imp 8517 89
imp 8505 8518
imp 8519 89
imp 8520 89
imp 8493 8521
imp 8522 89
imp 8523 89
imp 794 8524
imp 8525 89
imp 8526 89
imp 779 8527
imp 8528 89
imp 8529 89
all 8530
imp 8531 89
imp 8532 89
all 8533
imp 8534 89
imp 8535 89
all 8536
imp 8537 89
imp 8538 89
all 8539
imp 8540 89
= 918 5289
imp 8542 89
all 8543
imp 8544 89
+ 5294 517
= 132 8546
imp 8547 89
all 8548
imp 8549 89
imp 8550 89
imp 8545 8551
imp 8552 89
= 795 5304
imp 8554 89
all 8555
imp 8556 89
+ 5309 369
= 17 8558
imp 8559 89
all 8560
imp 8561 89
imp 8562 89
imp 8557 8563
imp 8564 89
imp 8565 89
imp 8553 8566
imp 8567 89
imp 8568 89
imp 8493 8569
imp 8570 89
imp 8571 89
imp 794 8572
imp 8573 89
imp 8574 89
imp 779 8575
imp 8576 89
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
all 8581
imp 8582 89
imp 8583 89
all 8584
imp 8585 89
imp 8586 89
all 8587
imp 8588 89
imp 8589 1320
imp 8541 8590
all 8591
all 8592
all 8593
imp 1398 4178
all 8595
all 8596
all 8597
all 8598
all 8599
imp 8600 1442
imp 8601 89
imp 8602 89
imp 794 8603
imp 8604 89
imp 8605 89
imp 779 8606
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
imp 8617 89
all 8618
imp 8619 89
imp 8600 1768
imp 8621 89
imp 8622 89
imp 794 8623
imp 8624 89
imp 8625 89
imp 779 8626
imp 8627 89
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
all 8632
imp 8633 89
imp 8634 89
all 8635
imp 8636 89
imp 8637 89
all 8638
imp 8639 89
imp 8640 1320
imp 8620 8641
all 8642
all 8643
all 8644
all 8645
spec 2515 369 3027
spec 8646 132 8647
spec 8594 5 8648
spec 8487 1 8649
spec 8406 117 8650
spec 8329 17 8651
mp 1788 8652 3027
imp 4609 2712
all 8654
all 8655
all 8656
all 8657
all 8658
= 4732 4617
imp 8660 89
all 8661
imp 8662 89
+ 4622 728
= 132 8664
imp 8665 89
all 8666
imp 8667 89
imp 8668 89
imp 8663 8669
imp 8670 89
= 1405 4632
imp 8672 89
all 8673
imp 8674 89
+ 4637 695
= 17 8676
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
imp 8675 8681
imp 8682 89
imp 8683 89
imp 8671 8684
imp 8685 89
imp 8686 89
imp 8659 8687
imp 8688 89
imp 8689 89
imp 794 8690
imp 8691 89
imp 8692 89
imp 779 8693
imp 8694 89
imp 8695 89
all 8696
imp 8697 89
imp 8698 89
all 8699
imp 8700 89
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
all 8705
imp 8706 89
+ 0 132
spec 3 132 3027
subst 8707 8708 132 8709 3027
mp 1462 8653 8710
mp 2071 3027 3027
intro 8712
intro 8713
mp 8242 8711 8714
intro 8715
dne 8716
subst 1317 117 51 8240 8717
mp 1938 3027 8718
mp 1201 3027 3027
intro 8720
intro 8721
mp 8157 8234 8722
intro 8723
dne 8724
mp 1222 3027 3027
intro 8726
intro 8727
mp 8242 8711 8728
intro 8729
dne 8730
subst 109 17 0 8725 8731
mp 196 8719 8732
intro 8733
intro 8734
intro 8735
intro 8736
gen 8737
gen 8738
gen 8739
gen 8740
mp 8153 8154 8741
imp 4318 2968
all 8743
all 8744
all 8745
all 8746
all 8747
imp 8748 4401
imp 8749 89
imp 8750 89
imp 794 8751
imp 8752 89
imp 8753 89
imp 779 8754
imp 8755 89
imp 8756 89
all 8757
imp 8758 89
imp 8759 89
all 8760
imp 8761 89
imp 8762 89
all 8763
imp 8764 89
imp 8765 89
all 8766
imp 8767 89
= 918 728
imp 8769 89
all 8770
imp 8771 89
imp 4299 89
imp 8772 8773
imp 8774 89
+ 1802 3986
+ 524 4216
= 8776 8777
imp 8778 89
all 8779
imp 8780 89
imp 8781 89
all 8782
imp 8783 89
+ 1813 3986
+ 517 4216
= 8785 8786
imp 8787 89
all 8788
imp 8789 89
imp 8790 89
all 8791
imp 8792 89
imp 8793 89
imp 8784 8794
imp 8795 89
imp 8796 89
imp 8775 8797
imp 8798 89
imp 8799 89
imp 8768 8800
imp 8801 89
imp 8802 89
all 8803
imp 8804 89
imp 8805 89
all 8806
= 795 5553
imp 8808 89
all 8809
imp 8810 89
imp 8811 1043
all 8812
all 8813
all 8814
all 8815
all 8816
s 2816
* 8818 117
s 8819
= 4732 8820
imp 8821 89
all 8822
imp 8823 89
* 1 8820
+ 8825 728
= 132 8826
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
imp 8824 8831
imp 8832 89
* 8818 5
s 8834
= 795 8835
imp 8836 89
all 8837
imp 8838 89
* 1 8835
+ 8840 369
= 17 8841
imp 8842 89
all 8843
imp 8844 89
imp 8845 89
imp 8839 8846
imp 8847 89
imp 8848 89
imp 8833 8849
imp 8850 89
imp 8851 89
imp 8817 8852
imp 8853 89
imp 8854 89
imp 794 8855
imp 8856 89
imp 8857 89
imp 779 8858
imp 8859 89
imp 8860 89
all 8861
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
imp 6255 3589
all 8873
all 8874
all 8875
all 8876
all 8877
imp 8878 6295
imp 8879 89
imp 8880 89
imp 794 8881
imp 8882 89
imp 8883 89
imp 779 8884
imp 8885 89
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
all 8890
imp 8891 89
imp 8892 89
all 8893
imp 8894 89
imp 8895 89
all 8896
imp 8897 89
= 1423 1113
imp 8899 89
all 8900
imp 8901 89
= 670 1113
imp 8903 89
all 8904
imp 8905 89
imp 8906 89
imp 8902 8907
imp 8908 89
+ 1802 1126
+ 695 1128
= 8910 8911
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
all 8916
imp 8917 89
+ 1813 1126
+ 132 1128
= 8919 8920
imp 8921 89
all 8922
imp 8923 89
imp 8924 89
all 8925
imp 8926 89
imp 8927 89
imp 8918 8928
imp 8929 89
imp 8930 89
imp 8909 8931
imp 8932 89
imp 8933 89
imp 8898 8934
imp 8935 89
imp 8936 89
all 8937
imp 8938 89
imp 8939 89
all 8940
imp 8941 89
imp 8872 8942
= 795 5758
imp 8944 89
all 8945
imp 8946 89
imp 8947 2968
all 8948
all 8949
all 8950
all 8951
all 8952
s 4367
* 8954 117
s 8955
= 918 8956
imp 8957 89
all 8958
imp 8959 89
* 1 8956
+ 8961 517
= 132 8962
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
imp 8960 8967
imp 8968 89
* 8954 5
s 8970
= 795 8971
imp 8972 89
all 8973
imp 8974 89
* 1 8971
+ 8976 369
= 17 8977
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
imp 8975 8982
imp 8983 89
imp 8984 89
imp 8969 8985
imp 8986 89
imp 8987 89
imp 8953 8988
imp 8989 89
imp 8990 89
imp 794 8991
imp 8992 89
imp 8993 89
imp 779 8994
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
imp 9005 89
all 9006
imp 9007 89
imp 5280 4178
all 9009
all 9010
all 9011
all 9012
all 9013
imp 9014 8569
imp 9015 89
imp 9016 89
imp 794 9017
imp 9018 89
imp 9019 89
imp 779 9020
imp 9021 89
imp 9022 89
all 9023
imp 9024 89
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
all 9032
imp 9033 89
= 567 1125
imp 9035 89
all 9036
imp 9037 89
= 670 1125
imp 9039 89
all 9040
imp 9041 89
imp 9042 89
imp 9038 9043
imp 9044 89
* 1560 5
+ 1802 9046
+ 369 4506
= 9047 9048
imp 9049 89
all 9050
imp 9051 89
imp 9052 89
all 9053
imp 9054 89
+ 1813 9046
+ 132 4506
= 9056 9057
imp 9058 89
all 9059
imp 9060 89
imp 9061 89
all 9062
imp 9063 89
imp 9064 89
imp 9055 9065
imp 9066 89
imp 9067 89
imp 9045 9068
imp 9069 89
imp 9070 89
imp 9034 9071
imp 9072 89
imp 9073 89
all 9074
imp 9075 89
imp 9076 89
all 9077
imp 9078 89
imp 9008 9079
all 9080
imp 1679 3589
all 9082
all 9083
all 9084
all 9085
all 9086
imp 9087 1720
imp 9088 89
imp 9089 89
imp 794 9090
imp 9091 89
imp 9092 89
imp 779 9093
imp 9094 89
imp 9095 89
all 9096
imp 9097 89
imp 9098 89
all 9099
imp 9100 89
imp 9101 89
all 9102
imp 9103 89
imp 9104 89
all 9105
imp 9106 89
imp 1398 4360
all 9108
all 9109
all 9110
all 9111
all 9112
imp 9113 1768
imp 9114 89
imp 9115 89
imp 794 9116
imp 9117 89
imp 9118 89
imp 779 9119
imp 9120 89
imp 9121 89
all 9122
imp 9123 89
imp 9124 89
all 9125
imp 9126 89
imp 9127 89
all 9128
imp 9129 89
imp 9130 89
all 9131
imp 9132 89
= 567 1560
imp 9134 89
all 9135
imp 9136 89
= 670 1560
imp 9138 89
all 9139
imp 9140 89
imp 9141 89
imp 9137 9142
imp 9143 89
+ 1802 1854
+ 369 1856
= 9145 9146
imp 9147 89
all 9148
imp 9149 89
imp 9150 89
all 9151
imp 9152 89
+ 1813 1854
+ 132 1856
= 9154 9155
imp 9156 89
all 9157
imp 9158 89
imp 9159 89
all 9160
imp 9161 89
imp 9162 89
imp 9153 9163
imp 9164 89
imp 9165 89
imp 9144 9166
imp 9167 89
imp 9168 89
imp 9133 9169
imp 9170 89
imp 9171 89
all 9172
imp 9173 89
imp 9174 89
all 9175
imp 9176 89
imp 9107 9177
all 9178
all 9179
spec 1841 517 3027
spec 9180 132 9181
spec 9081 117 9182
spec 8943 17 9183
mp 7950 9184 3027
imp 1221 89
imp 5494 9186
imp 9187 89
imp 8157 89
+ 1013 2938
= 795 9190
imp 9191 89
all 9192
imp 9193 89
imp 9194 4178
all 9195
all 9196
all 9197
all 9198
all 9199
+ 796 1394
s 9201
* 9202 117
s 9203
= 918 9204
imp 9205 89
all 9206
imp 9207 89
* 1 9204
+ 9209 517
= 132 9210
imp 9211 89
all 9212
imp 9213 89
imp 9214 89
imp 9208 9215
imp 9216 89
* 9202 5
s 9218
= 795 9219
imp 9220 89
all 9221
imp 9222 89
* 1 9219
+ 9224 369
= 17 9225
imp 9226 89
all 9227
imp 9228 89
imp 9229 89
imp 9223 9230
imp 9231 89
imp 9232 89
imp 9217 9233
imp 9234 89
imp 9235 89
imp 9200 9236
imp 9237 89
imp 9238 89
imp 794 9239
imp 9240 89
imp 9241 89
imp 779 9242
imp 9243 89
imp 9244 89
all 9245
imp 9246 89
imp 9247 89
all 9248
imp 9249 89
imp 9250 89
all 9251
imp 9252 89
imp 9253 89
all 9254
imp 9255 89
imp 6873 89
imp 4781 9257
imp 9258 89
+ 728 4506
= 9047 9260
imp 9261 89
all 9262
imp 9263 89
imp 9264 89
all 9265
imp 9266 89
+ 695 4506
= 9056 9268
imp 9269 89
all 9270
imp 9271 89
imp 9272 89
all 9273
imp 9274 89
imp 9275 89
imp 9267 9276
imp 9277 89
imp 9278 89
imp 9259 9279
imp 9280 89
imp 9281 89
imp 9256 9282
imp 9283 89
imp 9284 89
all 9285
imp 9286 89
imp 9287 89
all 9288
+ 878 1001
s 9290
= 795 9291
imp 9292 89
all 9293
imp 9294 89
imp 9295 2968
all 9296
all 9297
all 9298
all 9299
all 9300
+ 1125 1560
s 9302
s 9303
* 9304 117
s 9305
= 5352 9306
imp 9307 89
all 9308
imp 9309 89
* 1 9306
+ 9311 1113
= 132 9312
imp 9313 89
all 9314
imp 9315 89
imp 9316 89
imp 9310 9317
imp 9318 89
* 9304 5
s 9320
= 4732 9321
imp 9322 89
all 9323
imp 9324 89
* 1 9321
+ 9326 728
= 17 9327
imp 9328 89
all 9329
imp 9330 89
imp 9331 89
imp 9325 9332
imp 9333 89
imp 9334 89
imp 9319 9335
imp 9336 89
imp 9337 89
imp 9301 9338
imp 9339 89
imp 9340 89
imp 794 9341
imp 9342 89
imp 9343 89
imp 779 9344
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
+ 1001 1013
s 9359
= 795 9360
imp 9361 89
all 9362
imp 9363 89
imp 9364 3589
all 9365
all 9366
all 9367
all 9368
all 9369
+ 1560 796
s 9371
s 9372
* 9373 117
s 9374
= 5552 9375
imp 9376 89
all 9377
imp 9378 89
* 1 9375
+ 9380 1125
= 132 9381
imp 9382 89
all 9383
imp 9384 89
imp 9385 89
imp 9379 9386
imp 9387 89
* 9373 5
s 9389
= 795 9390
imp 9391 89
all 9392
imp 9393 89
* 1 9390
+ 9395 369
= 17 9396
imp 9397 89
all 9398
imp 9399 89
imp 9400 89
imp 9394 9401
imp 9402 89
imp 9403 89
imp 9388 9404
imp 9405 89
imp 9406 89
imp 9370 9407
imp 9408 89
imp 9409 89
imp 794 9410
imp 9411 89
imp 9412 89
imp 779 9413
imp 9414 89
imp 9415 89
all 9416
imp 9417 89
imp 9418 89
all 9419
imp 9420 89
imp 9421 89
all 9422
imp 9423 89
imp 9424 89
all 9425
imp 9426 89
+ 2938 3559
= 795 9428
imp 9429 89
all 9430
imp 9431 89
imp 9432 4360
all 9433
all 9434
all 9435
all 9436
all 9437
s 2739
* 9439 117
s 9440
= 918 9441
imp 9442 89
all 9443
imp 9444 89
* 1 9441
+ 9446 517
= 132 9447
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
imp 9445 9452
imp 9453 89
* 9439 5
s 9455
= 795 9456
imp 9457 89
all 9458
imp 9459 89
* 1 9456
+ 9461 369
= 17 9462
imp 9463 89
all 9464
imp 9465 89
imp 9466 89
imp 9460 9467
imp 9468 89
imp 9469 89
imp 9454 9470
imp 9471 89
imp 9472 89
imp 9438 9473
imp 9474 89
imp 9475 89
imp 794 9476
imp 9477 89
imp 9478 89
imp 779 9479
imp 9480 89
imp 9481 89
all 9482
imp 9483 89
imp 9484 89
all 9485
imp 9486 89
imp 9487 89
all 9488
imp 9489 89
imp 9490 89
all 9491
imp 9492 89
= 4732 1560
imp 9494 89
all 9495
imp 9496 89
imp 9497 9142
imp 9498 89
+ 1113 1856
= 9145 9500
imp 9501 89
all 9502
imp 9503 89
imp 9504 89
all 9505
imp 9506 89
imp 9507 9163
imp 9508 89
imp 9509 89
imp 9499 9510
imp 9511 89
imp 9512 89
imp 9493 9513
imp 9514 89
imp 9515 89
all 9516
imp 9517 89
imp 9518 89
all 9519
imp 9520 89
imp 9427 9521
s 9190
= 795 9523
imp 9524 89
all 9525
imp 9526 89
imp 9527 4178
all 9528
all 9529
all 9530
all 9531
all 9532
s 9202
* 9534 117
s 9535
= 918 9536
imp 9537 89
all 9538
imp 9539 89
* 1 9536
+ 9541 517
= 132 9542
imp 9543 89
all 9544
imp 9545 89
imp 9546 89
imp 9540 9547
imp 9548 89
* 9534 5
s 9550
= 795 9551
imp 9552 89
all 9553
imp 9554 89
* 1 9551
+ 9556 369
= 17 9557
imp 9558 89
all 9559
imp 9560 89
imp 9561 89
imp 9555 9562
imp 9563 89
imp 9564 89
imp 9549 9565
imp 9566 89
imp 9567 89
imp 9533 9568
imp 9569 89
imp 9570 89
imp 794 9571
imp 9572 89
imp 9573 89
imp 779 9574
imp 9575 89
imp 9576 89
all 9577
imp 9578 89
imp 9579 89
all 9580
imp 9581 89
imp 9582 89
all 9583
imp 9584 89
imp 9585 89
all 9586
imp 9587 89
+ 3559 4148
= 795 9589
imp 9590 89
all 9591
imp 9592 89
imp 9593 4479
all 9594
all 9595
all 9596
all 9597
all 9598
+ 862 878
s 9600
* 9601 117
s 9602
= 918 9603
imp 9604 89
all 9605
imp 9606 89
* 1 9603
+ 9608 517
= 132 9609
imp 9610 89
all 9611
imp 9612 89
imp 9613 89
imp 9607 9614
imp 9615 89
* 9601 5
s 9617
= 795 9618
imp 9619 89
all 9620
imp 9621 89
* 1 9618
+ 9623 369
= 17 9624
imp 9625 89
all 9626
imp 9627 89
imp 9628 89
imp 9622 9629
imp 9630 89
imp 9631 89
imp 9616 9632
imp 9633 89
imp 9634 89
imp 9599 9635
imp 9636 89
imp 9637 89
imp 794 9638
imp 9639 89
imp 9640 89
imp 779 9641
imp 9642 89
imp 9643 89
all 9644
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
= 567 796
imp 9656 89
all 9657
imp 9658 89
= 670 796
imp 9660 89
all 9661
imp 9662 89
imp 9663 89
imp 9659 9664
imp 9665 89
+ 1802 1576
+ 369 1578
= 9667 9668
imp 9669 89
all 9670
imp 9671 89
imp 9672 89
all 9673
imp 9674 89
+ 1813 1576
+ 132 1578
= 9676 9677
imp 9678 89
all 9679
imp 9680 89
imp 9681 89
all 9682
imp 9683 89
imp 9684 89
imp 9675 9685
imp 9686 89
imp 9687 89
imp 9666 9688
imp 9689 89
imp 9690 89
imp 9655 9691
imp 9692 89
imp 9693 89
all 9694
imp 9695 89
imp 9696 89
all 9697
imp 9698 89
imp 9588 9699
all 9700
imp 1679 4360
all 9702
all 9703
all 9704
all 9705
all 9706
imp 9707 1720
imp 9708 89
imp 9709 89
imp 794 9710
imp 9711 89
imp 9712 89
imp 779 9713
imp 9714 89
imp 9715 89
all 9716
imp 9717 89
imp 9718 89
all 9719
imp 9720 89
imp 9721 89
all 9722
imp 9723 89
imp 9724 89
all 9725
imp 9726 89
imp 1398 4870
all 9728
all 9729
all 9730
all 9731
all 9732
imp 9733 1768
imp 9734 89
imp 9735 89
imp 794 9736
imp 9737 89
imp 9738 89
imp 779 9739
imp 9740 89
imp 9741 89
all 9742
imp 9743 89
imp 9744 89
all 9745
imp 9746 89
imp 9747 89
all 9748
imp 9749 89
imp 9750 89
all 9751
imp 9752 89
= 670 1394
imp 9754 89
all 9755
imp 9756 89
imp 9757 89
imp 6633 9758
imp 9759 89
+ 1802 3041
+ 369 3043
= 9761 9762
imp 9763 89
all 9764
imp 9765 89
imp 9766 89
all 9767
imp 9768 89
+ 1813 3041
+ 132 3043
= 9770 9771
imp 9772 89
all 9773
imp 9774 89
imp 9775 89
all 9776
imp 9777 89
imp 9778 89
imp 9769 9779
imp 9780 89
imp 9781 89
imp 9760 9782
imp 9783 89
imp 9784 89
imp 9753 9785
imp 9786 89
imp 9787 89
all 9788
imp 9789 89
imp 9790 89
all 9791
imp 9792 89
imp 9727 9793
all 9794
all 9795
+ 517 524
spec 1841 695 3027
spec 9796 9797 9798
spec 9701 369 9799
spec 9522 132 9800
imp 4609 3589
all 9802
all 9803
all 9804
all 9805
all 9806
= 5552 4617
imp 9808 89
all 9809
imp 9810 89
+ 4622 1125
= 132 9812
imp 9813 89
all 9814
imp 9815 89
imp 9816 89
imp 9811 9817
imp 9818 89
= 5352 4632
imp 9820 89
all 9821
imp 9822 89
+ 4637 1113
= 17 9824
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
imp 9823 9829
imp 9830 89
imp 9831 89
imp 9819 9832
imp 9833 89
imp 9834 89
imp 9807 9835
imp 9836 89
imp 9837 89
imp 794 9838
imp 9839 89
imp 9840 89
imp 779 9841
imp 9842 89
imp 9843 89
all 9844
imp 9845 89
imp 9846 89
all 9847
imp 9848 89
imp 9849 89
all 9850
imp 9851 89
imp 9852 89
all 9853
imp 9854 89
+ 917 524
s 9797
+ 1422 695
= 9858 1
+ 51 9797
+ 524 695
s 9861
= 1 9862
= 9862 1
+ 9797 51
+ 9861 51
= 9866 1
+ 51 524
+ 517 9868
+ 524 221
+ 51 4544
= 9870 9871
+ 695 8
+ 5 3750
= 9873 9874
all 9875
spec 34 517 3027
spec 9876 51 9877
spec 9872 524 9878
+ 524 51
+ 517 9880
+ 695 51
+ 524 9882
= 9883 4544
spec 3751 51 3752
refl 9881
law 9886
subst 9884 9880 9868 9885 9887
+ 9861 1
+ 524 3750
= 9889 9890
+ 6895 1
= 9892 9873
all 9893
spec 23 517 3027
spec 9894 524 9895
spec 9891 51 9896
subst 9867 9881 9869 9888 9897
subst 9867 9869 9860 9879 9898
= 1 9866
+ 9797 0
s 9901
+ 9861 0
s 9903
= 9904 198
add0 9797
law 9906
refl 9902
law 9908
subst 9905 9901 9797 9907 9909
addS 9797 0
law 9911
subst 9867 9902 9857 9910 9912
refl 9865
law 9914
subst 9900 9865 9857 9913 9915
subst 9864 9865 9860 9899 9916
refl 9857
law 9918
subst 9863 9857 9860 9917 9919
+ 51 517
+ 9921 524
+ 9868 1
= 9923 9871
+ 3871 1
+ 51 8
= 9925 9926
all 9927
spec 23 51 3027
spec 9928 517 9929
spec 9924 524 9930
= 9858 3743
= 1422 1
+ 517 51
spec 4816 51 4817
= 1 9880
= 9880 1
s 4761
s 4759
= 9939 198
refl 9938
law 9941
subst 9940 4761 517 4763 9942
addS 517 0
law 9944
subst 9937 9938 917 9943 9945
refl 9934
law 9947
subst 9936 9934 917 9946 9948
subst 9933 9934 9921 9935 9949
refl 9856
law 9951
subst 9932 917 9921 9950 9952
subst 9859 9922 9860 9931 9953
subst 9859 9860 9857 9920 9954
subst 9855 9856 9857 9955 3027
mp 9358 9801 9956
= 117 0
imp 9958 89
imp 8199 9959
imp 9960 89
= 369 51
= 132 0
imp 9963 89
imp 9962 9964
imp 9965 89
imp 5345 4178
all 9967
all 9968
all 9969
all 9970
all 9971
imp 9972 5386
imp 9973 89
imp 9974 89
imp 794 9975
imp 9976 89
imp 9977 89
imp 779 9978
imp 9979 89
imp 9980 89
all 9981
imp 9982 89
imp 9983 89
all 9984
imp 9985 89
imp 9986 89
all 9987
imp 9988 89
imp 9989 89
all 9990
imp 9991 89
= 1405 9204
imp 9993 89
all 9994
imp 9995 89
+ 9209 695
= 132 9997
imp 9998 89
all 9999
imp 10000 89
imp 10001 89
imp 9996 10002
imp 10003 89
= 1423 9219
imp 10005 89
all 10006
imp 10007 89
+ 9224 524
= 17 10009
imp 10010 89
all 10011
imp 10012 89
imp 10013 89
imp 10008 10014
imp 10015 89
imp 10016 89
imp 10004 10017
imp 10018 89
imp 10019 89
imp 9200 10020
imp 10021 89
imp 10022 89
imp 794 10023
imp 10024 89
imp 10025 89
imp 779 10026
imp 10027 89
imp 10028 89
all 10029
imp 10030 89
imp 10031 89
all 10032
imp 10033 89
imp 10034 89
all 10035
imp 10036 89
imp 10037 89
all 10038
imp 10039 89
imp 9014 8521
imp 10041 89
imp 10042 89
imp 794 10043
imp 10044 89
imp 10045 89
imp 779 10046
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
imp 10057 89
all 10058
imp 10059 89
imp 5345 4360
all 10061
all 10062
all 10063
all 10064
all 10065
= 4732 5354
imp 10067 89
all 10068
imp 10069 89
+ 5359 728
= 132 10071
imp 10072 89
all 10073
imp 10074 89
imp 10075 89
imp 10070 10076
imp 10077 89
= 1405 5369
imp 10079 89
all 10080
imp 10081 89
+ 5374 695
= 17 10083
imp 10084 89
all 10085
imp 10086 89
imp 10087 89
imp 10082 10088
imp 10089 89
imp 10090 89
imp 10078 10091
imp 10092 89
imp 10093 89
imp 10066 10094
imp 10095 89
imp 10096 89
imp 794 10097
imp 10098 89
imp 10099 89
imp 779 10100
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
= 4732 9441
imp 10115 89
all 10116
imp 10117 89
+ 9446 728
= 132 10119
imp 10120 89
all 10121
imp 10122 89
imp 10123 89
imp 10118 10124
imp 10125 89
= 1405 9456
imp 10127 89
all 10128
imp 10129 89
+ 9461 695
= 17 10131
imp 10132 89
all 10133
imp 10134 89
imp 10135 89
imp 10130 10136
imp 10137 89
imp 10138 89
imp 10126 10139
imp 10140 89
imp 10141 89
imp 9438 10142
imp 10143 89
imp 10144 89
imp 794 10145
imp 10146 89
imp 10147 89
imp 779 10148
imp 10149 89
imp 10150 89
all 10151
imp 10152 89
imp 10153 89
all 10154
imp 10155 89
imp 10156 89
all 10157
imp 10158 89
imp 10159 89
all 10160
imp 10161 89
imp 5503 4360
all 10163
all 10164
all 10165
all 10166
all 10167
= 795 5570
imp 10169 89
all 10170
imp 10171 89
+ 5575 369
= 17 10173
imp 10174 89
all 10175
imp 10176 89
imp 10177 89
imp 10172 10178
imp 10179 89
imp 10180 89
imp 5568 10181
imp 10182 89
imp 10183 89
imp 10168 10184
imp 10185 89
imp 10186 89
imp 794 10187
imp 10188 89
imp 10189 89
imp 779 10190
imp 10191 89
imp 10192 89
all 10193
imp 10194 89
imp 10195 89
all 10196
imp 10197 89
imp 10198 89
all 10199
imp 10200 89
imp 10201 89
all 10202
imp 10203 89
= 517 51
imp 10205 197
imp 10206 89
imp 10204 10207
imp 10162 10208
imp 10114 10209
imp 5503 4479
all 10211
all 10212
all 10213
all 10214
all 10215
= 5352 5555
imp 10217 89
all 10218
imp 10219 89
+ 5560 1113
= 132 10221
imp 10222 89
all 10223
imp 10224 89
imp 10225 89
imp 10220 10226
imp 10227 89
= 4732 5570
imp 10229 89
all 10230
imp 10231 89
+ 5575 728
= 17 10233
imp 10234 89
all 10235
imp 10236 89
imp 10237 89
imp 10232 10238
imp 10239 89
imp 10240 89
imp 10228 10241
imp 10242 89
imp 10243 89
imp 10216 10244
imp 10245 89
imp 10246 89
imp 794 10247
imp 10248 89
imp 10249 89
imp 779 10250
imp 10251 89
imp 10252 89
all 10253
imp 10254 89
imp 10255 89
all 10256
imp 10257 89
imp 10258 89
all 10259
imp 10260 89
imp 10261 89
all 10262
imp 10263 89
= 5352 9603
imp 10265 89
all 10266
imp 10267 89
+ 9608 1113
= 132 10269
imp 10270 89
all 10271
imp 10272 89
imp 10273 89
imp 10268 10274
imp 10275 89
= 4732 9618
imp 10277 89
all 10278
imp 10279 89
+ 9623 728
= 17 10281
imp 10282 89
all 10283
imp 10284 89
imp 10285 89
imp 10280 10286
imp 10287 89
imp 10288 89
imp 10276 10289
imp 10290 89
imp 10291 89
imp 9599 10292
imp 10293 89
imp 10294 89
imp 794 10295
imp 10296 89
imp 10297 89
imp 779 10298
imp 10299 89
imp 10300 89
all 10301
imp 10302 89
imp 10303 89
all 10304
imp 10305 89
imp 10306 89
all 10307
imp 10308 89
imp 10309 89
all 10310
imp 10311 89
imp 5708 4479
all 10313
all 10314
all 10315
all 10316
all 10317
= 918 5760
imp 10319 89
all 10320
imp 10321 89
+ 5765 517
= 132 10323
imp 10324 89
all 10325
imp 10326 89
imp 10327 89
imp 10322 10328
imp 10329 89
= 795 5775
imp 10331 89
all 10332
imp 10333 89
+ 5780 369
= 17 10335
imp 10336 89
all 10337
imp 10338 89
imp 10339 89
imp 10334 10340
imp 10341 89
imp 10342 89
imp 10330 10343
imp 10344 89
imp 10345 89
imp 10318 10346
imp 10347 89
imp 10348 89
imp 794 10349
imp 10350 89
imp 10351 89
imp 779 10352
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
imp 10366 1940
imp 10312 10367
imp 10264 10368
all 10369
imp 5708 4870
all 10371
all 10372
all 10373
all 10374
all 10375
= 5552 5760
imp 10377 89
all 10378
imp 10379 89
+ 5765 1125
= 132 10381
imp 10382 89
all 10383
imp 10384 89
imp 10385 89
imp 10380 10386
imp 10387 89
imp 10388 5789
imp 10389 89
imp 10390 89
imp 10376 10391
imp 10392 89
imp 10393 89
imp 794 10394
imp 10395 89
imp 10396 89
imp 779 10397
imp 10398 89
imp 10399 89
all 10400
imp 10401 89
imp 10402 89
all 10403
imp 10404 89
imp 10405 89
all 10406
imp 10407 89
imp 10408 89
all 10409
imp 10410 89
+ 4148 4330
= 795 10412
imp 10413 89
all 10414
imp 10415 89
imp 10416 4870
all 10417
all 10418
all 10419
all 10420
all 10421
* 9291 117
s 10423
= 5552 10424
imp 10425 89
all 10426
imp 10427 89
* 1 10424
+ 10429 1125
= 132 10430
imp 10431 89
all 10432
imp 10433 89
imp 10434 89
imp 10428 10435
imp 10436 89
* 9291 5
s 10438
= 1423 10439
imp 10440 89
all 10441
imp 10442 89
* 1 10439
+ 10444 524
= 17 10445
imp 10446 89
all 10447
imp 10448 89
imp 10449 89
imp 10443 10450
imp 10451 89
imp 10452 89
imp 10437 10453
imp 10454 89
imp 10455 89
imp 10422 10456
imp 10457 89
imp 10458 89
imp 794 10459
imp 10460 89
imp 10461 89
imp 779 10462
imp 10463 89
imp 10464 89
all 10465
imp 10466 89
imp 10467 89
all 10468
imp 10469 89
imp 10470 89
all 10471
imp 10472 89
imp 10473 89
all 10474
imp 10475 89
imp 5914 4870
all 10477
all 10478
all 10479
all 10480
all 10481
= 918 5965
imp 10483 89
all 10484
imp 10485 89
+ 5970 517
= 132 10487
imp 10488 89
all 10489
imp 10490 89
imp 10491 89
imp 10486 10492
imp 10493 89
= 795 5980
imp 10495 89
all 10496
imp 10497 89
+ 5985 369
= 17 10499
imp 10500 89
all 10501
imp 10502 89
imp 10503 89
imp 10498 10504
imp 10505 89
imp 10506 89
imp 10494 10507
imp 10508 89
imp 10509 89
imp 10482 10510
imp 10511 89
imp 10512 89
imp 794 10513
imp 10514 89
imp 10515 89
imp 779 10516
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
imp 10527 89
all 10528
imp 10529 89
imp 10530 1940
imp 10476 10531
imp 10411 10532
all 10533
all 10534
imp 5914 4943
all 10536
all 10537
all 10538
all 10539
all 10540
imp 10541 5997
imp 10542 89
imp 10543 89
imp 794 10544
imp 10545 89
imp 10546 89
imp 779 10547
imp 10548 89
imp 10549 89
all 10550
imp 10551 89
imp 10552 89
all 10553
imp 10554 89
imp 10555 89
all 10556
imp 10557 89
imp 10558 89
all 10559
imp 10560 89
+ 4330 4449
= 795 10562
imp 10563 89
all 10564
imp 10565 89
imp 10566 4943
all 10567
all 10568
all 10569
all 10570
all 10571
* 9360 117
s 10573
= 1405 10574
imp 10575 89
all 10576
imp 10577 89
* 1 10574
+ 10579 695
= 132 10580
imp 10581 89
all 10582
imp 10583 89
imp 10584 89
imp 10578 10585
imp 10586 89
* 9360 5
s 10588
= 1423 10589
imp 10590 89
all 10591
imp 10592 89
* 1 10589
+ 10594 524
= 17 10595
imp 10596 89
all 10597
imp 10598 89
imp 10599 89
imp 10593 10600
imp 10601 89
imp 10602 89
imp 10587 10603
imp 10604 89
imp 10605 89
imp 10572 10606
imp 10607 89
imp 10608 89
imp 794 10609
imp 10610 89
imp 10611 89
imp 779 10612
imp 10613 89
imp 10614 89
all 10615
imp 10616 89
imp 10617 89
all 10618
imp 10619 89
imp 10620 89
all 10621
imp 10622 89
imp 10623 89
all 10624
imp 10625 89
imp 7393 4943
all 10627
all 10628
all 10629
all 10630
all 10631
= 918 7402
imp 10633 89
all 10634
imp 10635 89
+ 7407 517
= 132 10637
imp 10638 89
all 10639
imp 10640 89
imp 10641 89
imp 10636 10642
imp 10643 89
= 795 7417
imp 10645 89
all 10646
imp 10647 89
+ 7422 369
= 17 10649
imp 10650 89
all 10651
imp 10652 89
imp 10653 89
imp 10648 10654
imp 10655 89
imp 10656 89
imp 10644 10657
imp 10658 89
imp 10659 89
imp 10632 10660
imp 10661 89
imp 10662 89
imp 794 10663
imp 10664 89
imp 10665 89
imp 779 10666
imp 10667 89
imp 10668 89
all 10669
imp 10670 89
imp 10671 89
all 10672
imp 10673 89
imp 10674 89
all 10675
imp 10676 89
imp 10677 89
all 10678
imp 10679 89
imp 10680 1940
imp 10626 10681
imp 10561 10682
all 10683
all 10684
all 10685
spec 10686 117 3027
spec 10535 17 10687
spec 10370 369 10688
spec 10210 132 10689
mp 10060 10690 3027
imp 10126 9470
imp 10692 89
imp 10693 89
imp 9438 10694
imp 10695 89
imp 10696 89
imp 794 10697
imp 10698 89
imp 10699 89
imp 779 10700
imp 10701 89
imp 10702 89
all 10703
imp 10704 89
imp 10705 89
all 10706
imp 10707 89
imp 10708 89
all 10709
imp 10710 89
imp 10711 89
all 10712
imp 10713 89
+ 877 9046
= 10715 9260
imp 10716 89
all 10717
imp 10718 89
imp 10719 89
all 10720
imp 10721 89
+ 891 9046
= 10723 9268
imp 10724 89
all 10725
imp 10726 89
imp 10727 89
all 10728
imp 10729 89
imp 10730 89
imp 10722 10731
imp 10732 89
imp 9137 89
imp 1564 10734
imp 10735 89
imp 1846 89
imp 9141 10737
imp 10738 89
* 875 369
+ 2465 10740
+ 10741 1854
= 10742 9500
imp 10743 89
all 10744
imp 10745 89
imp 10746 89
all 10747
imp 10748 89
+ 517 874
+ 10750 1854
= 10751 1866
imp 10752 89
all 10753
imp 10754 89
imp 10755 89
all 10756
imp 10757 89
imp 10758 89
imp 10749 10759
imp 10760 89
* 875 117
+ 890 10762
+ 10763 1854
= 10764 9500
imp 10765 89
all 10766
imp 10767 89
imp 10768 89
all 10769
imp 10770 89
+ 132 1800
+ 10772 1854
= 10773 1866
imp 10774 89
all 10775
imp 10776 89
imp 10777 89
all 10778
imp 10779 89
imp 10780 89
imp 10771 10781
imp 10782 89
imp 1316 89
imp 2653 10784
imp 10785 89
imp 10783 10786
imp 10761 10787
imp 10739 10788
imp 10736 10789
= 918 796
imp 10791 89
all 10792
imp 10793 89
imp 800 89
imp 10794 10795
imp 10796 89
+ 2453 1576
= 10798 1579
imp 10799 89
all 10800
imp 10801 89
imp 10802 89
all 10803
imp 10804 89
+ 2466 1576
= 10806 1588
imp 10807 89
all 10808
imp 10809 89
imp 10810 89
all 10811
imp 10812 89
imp 10813 89
imp 10805 10814
imp 10815 89
imp 1598 2656
imp 10816 10817
imp 9666 10818
imp 10797 10819
all 10820
imp 6655 89
imp 1398 9758
imp 10823 89
* 763 695
* 875 524
+ 10825 10826
+ 10827 3041
= 10828 3044
imp 10829 89
all 10830
imp 10831 89
imp 10832 89
all 10833
imp 10834 89
+ 695 2451
+ 10836 3041
= 10837 3053
imp 10838 89
all 10839
imp 10840 89
imp 10841 89
all 10842
imp 10843 89
imp 10844 89
imp 10835 10845
imp 10846 89
+ 2465 876
+ 10848 3041
= 10849 3044
imp 10850 89
all 10851
imp 10852 89
imp 10853 89
all 10854
imp 10855 89
+ 517 890
+ 10857 3041
= 10858 3053
imp 10859 89
all 10860
imp 10861 89
imp 10862 89
all 10863
imp 10864 89
imp 10865 89
imp 10856 10866
imp 10867 89
= 369 17
imp 10869 89
imp 7569 10870
imp 10871 89
imp 10868 10872
imp 10847 10873
imp 10824 10874
imp 10822 10875
all 10876
all 10877
= 1423 862
imp 10879 89
all 10880
imp 10881 89
imp 10882 89
imp 7575 10883
imp 10884 89
= 567 862
imp 10886 89
all 10887
imp 10888 89
= 670 862
imp 10890 89
all 10891
imp 10892 89
imp 10893 89
imp 10889 10894
imp 10895 89
* 763 728
* 875 695
+ 10897 10898
+ 10899 879
= 10900 882
imp 10901 89
all 10902
imp 10903 89
imp 10904 89
all 10905
imp 10906 89
+ 728 10825
+ 10908 879
= 10909 893
imp 10910 89
all 10911
imp 10912 89
imp 10913 89
all 10914
imp 10915 89
imp 10916 89
imp 10907 10917
imp 10918 89
= 524 117
= 517 17
imp 10921 89
imp 10920 10922
imp 10923 89
imp 903 10924
imp 10919 10925
imp 10896 10926
imp 10885 10927
all 10928
all 10929
all 10930
imp 4318 89
imp 7593 10932
imp 10933 89
= 567 878
imp 10935 89
all 10936
imp 10937 89
= 670 878
imp 10939 89
all 10940
imp 10941 89
imp 10942 89
imp 10938 10943
imp 10944 89
* 763 1113
+ 10946 2452
+ 10947 2683
= 10948 2686
imp 10949 89
all 10950
imp 10951 89
imp 10952 89
all 10953
imp 10954 89
+ 1113 2465
+ 10956 2683
= 10957 2695
imp 10958 89
all 10959
imp 10960 89
imp 10961 89
all 10962
imp 10963 89
imp 10964 89
imp 10955 10965
imp 10966 89
= 695 117
imp 10968 2654
imp 10969 89
imp 2705 10970
imp 10967 10971
imp 10945 10972
imp 10934 10973
all 10974
all 10975
all 10976
all 10977
= 918 1001
imp 10979 89
all 10980
imp 10981 89
imp 6255 89
imp 10982 10983
imp 10984 89
= 567 1001
imp 10986 89
all 10987
imp 10988 89
imp 6571 89
imp 10989 10990
imp 10991 89
+ 2453 1014
= 10993 1017
imp 10994 89
all 10995
imp 10996 89
imp 10997 89
all 10998
imp 10999 89
+ 2466 1014
= 11001 1026
imp 11002 89
all 11003
imp 11004 89
imp 11005 89
all 11006
imp 11007 89
imp 11008 89
imp 11000 11009
imp 11010 89
imp 1036 2656
imp 11011 11012
imp 10992 11013
imp 10985 11014
all 11015
all 11016
all 11017
all 11018
all 11019
spec 2666 1113 3027
spec 11020 117 11021
spec 10978 17 11022
spec 10931 5 11023
spec 10878 1 11024
spec 10821 524 11025
spec 10790 517 11026
= 764 1125
imp 11028 89
all 11029
imp 11030 89
= 795 5369
imp 11032 89
all 11033
imp 11034 89
+ 5374 369
= 17 11036
imp 11037 89
all 11038
imp 11039 89
imp 11040 89
imp 11035 11041
imp 11042 89
imp 11043 89
imp 10078 11044
imp 11045 89
imp 11046 89
imp 10066 11047
imp 11048 89
imp 11049 89
imp 794 11050
imp 11051 89
imp 11052 89
imp 779 11053
imp 11054 89
imp 11055 89
all 11056
imp 11057 89
imp 11058 89
all 11059
imp 11060 89
imp 11061 89
all 11062
imp 11063 89
imp 11064 89
all 11065
imp 11066 89
imp 1564 1851
imp 11068 89
imp 11067 11069
imp 4984 11070
= 764 796
imp 11072 89
all 11073
imp 11074 89
= 918 5555
imp 11076 89
all 11077
imp 11078 89
+ 5560 517
= 132 11080
imp 11081 89
all 11082
imp 11083 89
imp 11084 89
imp 11079 11085
imp 11086 89
imp 11087 10181
imp 11088 89
imp 11089 89
imp 10216 11090
imp 11091 89
imp 11092 89
imp 794 11093
imp 11094 89
imp 11095 89
imp 779 11096
imp 11097 89
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
all 11102
imp 11103 89
imp 11104 89
all 11105
imp 11106 89
imp 11107 89
all 11108
imp 11109 89
imp 11110 1575
imp 11075 11111
all 11112
imp 4896 3040
imp 6326 11114
all 11115
all 11116
spec 1960 1113 3027
spec 11117 695 11118
spec 11113 117 11119
spec 11071 17 11120
mp 11031 11121 3027
mp 10060 11122 3027
mp 9045 11027 11123
= 1423 9441
imp 11125 89
all 11126
imp 11127 89
+ 9446 524
= 132 11129
imp 11130 89
all 11131
imp 11132 89
imp 11133 89
imp 11128 11134
imp 11135 89
imp 11136 9470
imp 11137 89
imp 11138 89
imp 9438 11139
imp 11140 89
imp 11141 89
imp 794 11142
imp 11143 89
imp 11144 89
imp 779 11145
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
imp 9141 1851
imp 11160 89
imp 11159 11161
imp 4984 11162
imp 9655 1575
imp 11075 11164
all 11165
+ 695 728
spec 11117 11167 11118
spec 11166 5 11168
spec 11163 1 11169
mp 11031 11170 3027
mp 9256 11171 3027
mp 4215 11124 11172
mp 10733 11173 3027
mp 9278 11174 3027
mp 1317 3027 3027
intro 11176
intro 11177
mp 1319 11175 11178
intro 11179
dne 11180
subst 1202 17 1 11181 3647
= 795 9441
imp 11183 89
all 11184
imp 11185 89
+ 9446 369
= 132 11187
imp 11188 89
all 11189
imp 11190 89
imp 11191 89
imp 11186 11192
imp 11193 89
= 918 9456
imp 11195 89
all 11196
imp 11197 89
+ 9461 517
= 17 11199
imp 11200 89
all 11201
imp 11202 89
imp 11203 89
imp 11198 11204
imp 11205 89
imp 11206 89
imp 11194 11207
imp 11208 89
imp 11209 89
imp 9438 11210
imp 11211 89
imp 11212 89
imp 794 11213
imp 11214 89
imp 11215 89
imp 779 11216
imp 11217 89
imp 11218 89
all 11219
imp 11220 89
imp 11221 89
all 11222
imp 11223 89
imp 11224 89
all 11225
imp 11226 89
imp 11227 89
all 11228
imp 11229 89
mp 1316 3027 3027
intro 11231
intro 11232
mp 1319 11175 11233
intro 11234
dne 11235
subst 2167 117 5 11236 6674
subst 11230 5 117 11237 3027
subst 10714 1 17 11182 11238
mp 10040 10691 11239
mp 9992 11240 3027
intro 11241
mp 9278 3027 3027
intro 11243
intro 11244
mp 9280 3027 11245
intro 11246
dne 11247
mp 9278 11242 11248
intro 11249
mp 9259 3027 3027
intro 11251
intro 11252
mp 9280 3027 11253
intro 11254
dne 11255
mp 9259 11250 11256
intro 11257
mp 9281 3027 3027
intro 11259
intro 11260
mp 9283 3027 11261
intro 11262
dne 11263
mp 9281 11258 11264
intro 11265
mp 9256 3027 3027
intro 11267
intro 11268
mp 9283 3027 11269
intro 11270
dne 11271
mp 9256 11266 11272
intro 11273
mp 9284 11274 3027
mp 9966 3027 11275
intro 11276
gen 11277
mp 9286 3027 11278
intro 11279
dne 11280
mp 9961 3027 11281
intro 11282
gen 11283
mp 9289 9957 11284
intro 11285
dne 11286
intro 11287
mp 8796 3027 3027
intro 11289
intro 11290
mp 8798 3027 11291
intro 11292
dne 11293
mp 8796 11288 11294
intro 11295
mp 8775 3027 3027
intro 11297
intro 11298
mp 8798 3027 11299
intro 11300
dne 11301
mp 8775 11296 11302
intro 11303
mp 8799 3027 3027
intro 11305
intro 11306
mp 8801 3027 11307
intro 11308
dne 11309
mp 8799 11304 11310
intro 11311
mp 8768 3027 3027
intro 11313
intro 11314
mp 8801 3027 11315
intro 11316
dne 11317
mp 8768 11312 11318
intro 11319
mp 8802 11320 3027
mp 9189 3027 11321
intro 11322
gen 11323
mp 8804 3027 11324
intro 11325
dne 11326
mp 9188 3027 11327
intro 11328
gen 11329
mp 8807 9185 11330
intro 11331
dne 11332
intro 11333
intro 11334
intro 11335
gen 11336
gen 11337
gen 11338
gen 11339
intro 11340
gen 11341
mp 8025 8742 11342
intro 11343
gen 11344
gen 11345
mp 2881 7896 11346
intro 11347
+ 524 2454
= 11349 2457
imp 11350 89
all 11351
imp 11352 89
imp 11353 89
all 11354
imp 11355 89
+ 695 3890
+ 17 3616
= 11357 11358
imp 11359 89
all 11360
imp 11361 89
imp 11362 89
all 11363
imp 11364 89
imp 1077 4578
imp 4712 11366
imp 11365 11367
+ 117 3986
+ 17 4216
= 11369 11370
imp 11371 89
all 11372
imp 11373 89
imp 11374 89
all 11375
imp 11376 89
imp 2212 109
imp 2998 11378
imp 11377 11379
all 11380
spec 2405 517 3027
spec 11381 369 11382
spec 11368 117 11383
+ 10826 10740
s 875
s 11386
s 11387
* 11388 517
* 11388 132
+ 11389 11390
+ 11385 11391
+ 11392 524
+ 11393 2454
+ 11392 369
+ 11395 2456
= 11394 11396
imp 11397 89
all 11398
imp 11399 89
imp 11400 89
all 11401
imp 11402 89
+ 17 695
+ 11404 3890
+ 17 517
+ 11406 3616
= 11405 11407
imp 11408 89
all 11409
imp 11410 89
imp 11411 89
all 11412
imp 11413 89
+ 517 3616
= 11357 11415
imp 11416 89
all 11417
imp 11418 89
imp 11419 89
all 11420
imp 11421 89
imp 11414 11422
+ 10740 10762
* 11388 17
+ 11390 11425
+ 11424 11426
+ 17 728
+ 11428 3986
+ 2333 4216
= 11429 11430
imp 11431 89
all 11432
imp 11433 89
imp 11434 89
all 11435
imp 11436 89
+ 728 3986
+ 117 4216
= 11438 11439
imp 11440 89
all 11441
imp 11442 89
imp 11443 89
all 11444
imp 11445 89
imp 11437 11446
all 11447
+ 2330 1126
+ 2333 1128
= 11449 11450
imp 11451 89
all 11452
imp 11453 89
imp 11454 89
all 11455
imp 11456 89
+ 132 1126
= 11458 1129
imp 11459 89
all 11460
imp 11461 89
imp 11462 89
all 11463
imp 11464 89
imp 11457 11465
all 11466
all 11467
spec 2354 517 3027
spec 11468 369 11469
spec 11448 117 11470
spec 11423 11427 11471
+ 10898 2452
* 11388 524
* 11388 369
+ 11474 11475
+ 11473 11476
+ 11477 695
+ 11478 3890
= 11479 11358
imp 11480 89
all 11481
imp 11482 89
imp 11483 89
all 11484
imp 11485 89
* 763 1802
* 875 891
+ 11487 11488
+ 11427 117
* 763 10763
* 875 10750
+ 11491 11492
= 11493 1
+ 369 369
+ 369 11495
+ 132 11496
+ 132 11497
+ 132 11498
+ 132 11499
+ 132 11500
+ 132 11501
+ 117 11502
+ 117 11503
+ 117 11504
+ 117 11505
+ 17 11506
+ 17 11507
+ 17 11508
+ 17 11509
+ 17 11510
+ 17 11511
+ 2452 876
* 11388 117
+ 11475 11514
+ 11513 11515
+ 11516 132
= 1 11517
= 11517 1
+ 17 11505
+ 17 11520
+ 17 11521
+ 17 11522
+ 17 11523
+ 17 11524
+ 11525 117
+ 517 517
+ 517 11527
+ 369 11528
+ 369 11529
+ 369 11530
+ 369 11531
+ 369 11532
+ 369 11533
+ 132 11534
+ 132 11535
+ 132 11536
+ 117 11537
+ 117 11538
+ 117 11539
+ 117 11540
+ 117 11541
+ 117 11542
+ 11543 132
= 11544 1
+ 11524 117
+ 17 11546
+ 11542 132
+ 117 11548
= 11549 118
= 11548 1
+ 11523 117
+ 17 11552
+ 11541 132
+ 117 11554
= 11555 118
= 11554 1
+ 11522 117
+ 17 11558
+ 11540 132
+ 117 11560
= 11561 118
= 11560 1
+ 11521 117
+ 17 11564
+ 11539 132
+ 117 11566
= 11567 118
= 11566 1
+ 11520 117
+ 17 11570
+ 11538 132
+ 117 11572
= 11573 118
= 11572 1
+ 11505 117
+ 17 11576
+ 11537 132
+ 117 11578
= 11579 118
= 11578 1
+ 11504 117
+ 117 11582
+ 11536 132
+ 132 11584
= 11585 133
= 11584 1
+ 11503 117
+ 117 11588
+ 11535 132
+ 132 11590
= 11591 133
= 11590 1
+ 11502 117
+ 117 11594
+ 11534 132
+ 132 11596
= 11597 133
= 11596 1
+ 117 11501
+ 132 11600
+ 369 133
+ 132 3470
= 11602 11603
+ 517 8
+ 5 4536
= 11605 11606
all 11607
spec 34 132 3027
spec 11608 117 11609
spec 11604 11501 11610
+ 11501 117
+ 132 11612
+ 11533 132
+ 369 11614
= 11615 3470
= 11614 1
+ 117 11500
+ 132 11618
spec 11604 11500 11610
+ 11500 117
+ 132 11621
+ 11532 132
+ 369 11623
= 11624 3470
= 11623 1
+ 117 11499
+ 132 11627
spec 11604 11499 11610
+ 11499 117
+ 132 11630
+ 11531 132
+ 369 11632
= 11633 3470
= 11632 1
+ 117 11498
+ 132 11636
spec 11604 11498 11610
+ 11498 117
+ 132 11639
+ 11530 132
+ 369 11641
= 11642 3470
= 11641 1
+ 117 11497
+ 132 11645
spec 11604 11497 11610
+ 11497 117
+ 132 11648
+ 11529 132
+ 369 11650
= 11651 3470
= 11650 1
+ 117 11496
+ 132 11654
spec 11604 11496 11610
+ 11496 117
+ 132 11657
+ 11528 132
+ 369 11659
= 11660 3470
= 11659 1
+ 117 11495
+ 369 11663
+ 517 133
+ 132 4536
= 11665 11666
+ 524 8
+ 5 4544
= 11668 11669
all 11670
spec 34 369 3027
spec 11671 117 11672
spec 11667 11495 11673
+ 11495 117
+ 369 11675
+ 11527 132
+ 517 11677
= 11678 4536
= 11677 1
+ 117 369
+ 369 11681
spec 11667 369 11673
+ 369 2548
+ 517 132
+ 517 11685
= 11686 4536
= 4536 4808
spec 15 369 3027
spec 11688 117 11689
refl 11684
law 11691
subst 11687 2548 11681 11690 11692
+ 11527 1
+ 517 4536
= 11694 11695
+ 4813 1
= 11697 11668
all 11698
spec 23 369 3027
spec 11699 369 11700
spec 11696 117 11701
subst 11680 11684 11682 11693 11702
subst 11680 11682 11663 11683 11703
refl 11676
law 11705
subst 11679 11675 11663 11704 11706
+ 11528 1
+ 517 11694
= 11708 11709
spec 11699 11495 11700
spec 11710 117 11711
subst 11662 11676 11664 11707 11712
subst 11662 11664 11654 11674 11713
refl 11658
law 11715
subst 11661 11657 11654 11714 11716
+ 11529 1
+ 369 11708
= 11718 11719
+ 517 5
+ 11721 1
= 11722 11605
all 11723
spec 23 132 3027
spec 11724 11496 11725
spec 11720 117 11726
subst 11653 11658 11655 11717 11727
subst 11653 11655 11645 11656 11728
refl 11649
law 11730
subst 11652 11648 11645 11729 11731
+ 11530 1
+ 369 11718
= 11733 11734
spec 11724 11497 11725
spec 11735 117 11736
subst 11644 11649 11646 11732 11737
subst 11644 11646 11636 11647 11738
refl 11640
law 11740
subst 11643 11639 11636 11739 11741
+ 11531 1
+ 369 11733
= 11743 11744
spec 11724 11498 11725
spec 11745 117 11746
subst 11635 11640 11637 11742 11747
subst 11635 11637 11627 11638 11748
refl 11631
law 11750
subst 11634 11630 11627 11749 11751
+ 11532 1
+ 369 11743
= 11753 11754
spec 11724 11499 11725
spec 11755 117 11756
subst 11626 11631 11628 11752 11757
subst 11626 11628 11618 11629 11758
refl 11622
law 11760
subst 11625 11621 11618 11759 11761
+ 11533 1
+ 369 11753
= 11763 11764
spec 11724 11500 11725
spec 11765 117 11766
subst 11617 11622 11619 11762 11767
subst 11617 11619 11600 11620 11768
refl 11613
law 11770
subst 11616 11612 11600 11769 11771
+ 11534 1
+ 369 11763
= 11773 11774
spec 11724 11501 11725
spec 11775 117 11776
subst 11599 11613 11601 11772 11777
subst 11599 11601 11503 11611 11778
refl 11595
law 11780
subst 11598 11594 11503 11779 11781
+ 11535 1
+ 132 11773
= 11783 11784
+ 480 1
+ 369 8
= 11786 11787
all 11788
spec 23 117 3027
spec 11789 11502 11790
spec 11785 117 11791
subst 11593 11595 11504 11782 11792
refl 11589
law 11794
subst 11592 11588 11504 11793 11795
+ 11536 1
+ 132 11783
= 11797 11798
spec 11789 11503 11790
spec 11799 117 11800
subst 11587 11589 11505 11796 11801
refl 11583
law 11803
subst 11586 11582 11505 11802 11804
+ 11537 1
+ 132 11797
= 11806 11807
spec 11789 11504 11790
spec 11808 117 11809
subst 11581 11583 11506 11805 11810
refl 11577
law 11812
subst 11580 11576 11506 11811 11813
+ 11538 1
+ 117 11806
= 11815 11816
+ 132 5
+ 11818 1
+ 132 8
= 11819 11820
all 11821
spec 23 17 3027
spec 11822 11505 11823
spec 11817 117 11824
subst 11575 11577 11507 11814 11825
refl 11571
law 11827
subst 11574 11570 11507 11826 11828
+ 11539 1
+ 117 11815
= 11830 11831
spec 11822 11520 11823
spec 11832 117 11833
subst 11569 11571 11508 11829 11834
refl 11565
law 11836
subst 11568 11564 11508 11835 11837
+ 11540 1
+ 117 11830
= 11839 11840
spec 11822 11521 11823
spec 11841 117 11842
subst 11563 11565 11509 11838 11843
refl 11559
law 11845
subst 11562 11558 11509 11844 11846
+ 11541 1
+ 117 11839
= 11848 11849
spec 11822 11522 11823
spec 11850 117 11851
subst 11557 11559 11510 11847 11852
refl 11553
law 11854
subst 11556 11552 11510 11853 11855
+ 11542 1
+ 117 11848
= 11857 11858
spec 11822 11523 11823
spec 11859 117 11860
subst 11551 11553 11511 11856 11861
refl 11547
law 11863
subst 11550 11546 11511 11862 11864
+ 11543 1
+ 117 11857
= 11866 11867
spec 11822 11524 11823
spec 11868 117 11869
subst 11545 11547 11512 11865 11870
+ 1 132
= 11517 11872
= 11516 1
+ 117 11654
+ 117 11875
+ 132 132
+ 132 11877
+ 132 11878
+ 132 11879
+ 132 11880
+ 17 11881
+ 17 11882
+ 17 11883
+ 17 11884
+ 17 11885
+ 17 11886
+ 11876 11887
+ 132 11528
+ 132 11889
+ 132 11890
+ 369 11496
+ 369 11892
+ 369 11893
+ 117 11894
+ 117 11895
+ 117 11896
+ 117 11897
+ 117 11898
+ 117 11899
+ 11891 11900
= 11901 1
+ 17 11504
+ 17 11903
+ 17 11904
+ 17 11905
+ 17 11906
+ 17 11907
+ 117 11908
+ 117 11536
+ 117 11910
+ 117 11911
+ 117 11912
+ 117 11913
+ 117 11914
+ 132 11915
= 11916 1
+ 117 11907
+ 17 11918
+ 132 11914
+ 117 11920
= 11921 118
= 11920 1
+ 117 11906
+ 17 11924
+ 132 11913
+ 117 11926
= 11927 118
= 11926 1
+ 117 11905
+ 17 11930
+ 132 11912
+ 117 11932
= 11933 118
= 11932 1
+ 117 11904
+ 17 11936
+ 132 11911
+ 117 11938
= 11939 118
= 11938 1
+ 117 11903
+ 17 11942
+ 132 11910
+ 117 11944
= 11945 118
+ 132 118
+ 117 133
= 11947 11948
+ 5 3470
= 11787 11950
all 11951
spec 34 117 3027
spec 11952 17 11953
spec 11949 11504 11954
refl 11943
law 11956
subst 11946 11942 11520 11955 11957
spec 11949 11903 11954
subst 11941 11943 11521 11958 11959
refl 11937
law 11961
subst 11940 11936 11521 11960 11962
spec 11949 11904 11954
subst 11935 11937 11522 11963 11964
refl 11931
law 11966
subst 11934 11930 11522 11965 11967
spec 11949 11905 11954
subst 11929 11931 11523 11968 11969
refl 11925
law 11971
subst 11928 11924 11523 11970 11972
spec 11949 11906 11954
subst 11923 11925 11524 11973 11974
refl 11919
law 11976
subst 11922 11918 11524 11975 11977
spec 11949 11907 11954
subst 11917 11919 11525 11978 11979
+ 11875 11887
+ 117 11981
+ 11890 11900
+ 132 11983
= 11984 133
= 11983 1
+ 17 11503
+ 17 11987
+ 17 11988
+ 17 11989
+ 17 11990
+ 17 11991
+ 117 11992
+ 117 11535
+ 117 11994
+ 117 11995
+ 117 11996
+ 117 11997
+ 117 11998
+ 132 11999
= 12000 1
+ 117 11991
+ 17 12002
+ 132 11998
+ 117 12004
= 12005 118
= 12004 1
+ 117 11990
+ 17 12008
+ 132 11997
+ 117 12010
= 12011 118
= 12010 1
+ 117 11989
+ 17 12014
+ 132 11996
+ 117 12016
= 12017 118
= 12016 1
+ 117 11988
+ 17 12020
+ 132 11995
+ 117 12022
= 12023 118
= 12022 1
+ 117 11987
+ 17 12026
+ 132 11994
+ 117 12028
= 12029 118
spec 11949 11503 11954
refl 12027
law 12032
subst 12030 12026 11903 12031 12033
spec 11949 11987 11954
subst 12025 12027 11904 12034 12035
refl 12021
law 12037
subst 12024 12020 11904 12036 12038
spec 11949 11988 11954
subst 12019 12021 11905 12039 12040
refl 12015
law 12042
subst 12018 12014 11905 12041 12043
spec 11949 11989 11954
subst 12013 12015 11906 12044 12045
refl 12009
law 12047
subst 12012 12008 11906 12046 12048
spec 11949 11990 11954
subst 12007 12009 11907 12049 12050
refl 12003
law 12052
subst 12006 12002 11907 12051 12053
spec 11949 11991 11954
subst 12001 12003 11908 12054 12055
+ 11654 11887
+ 117 12057
+ 11889 11900
+ 132 12059
= 12060 133
= 12059 1
+ 17 11502
+ 17 12063
+ 17 12064
+ 17 12065
+ 17 12066
+ 17 12067
+ 117 12068
+ 117 11534
+ 117 12070
+ 117 12071
+ 117 12072
+ 117 12073
+ 117 12074
+ 132 12075
= 12076 1
+ 117 12067
+ 17 12078
+ 132 12074
+ 117 12080
= 12081 118
= 12080 1
+ 117 12066
+ 17 12084
+ 132 12073
+ 117 12086
= 12087 118
= 12086 1
+ 117 12065
+ 17 12090
+ 132 12072
+ 117 12092
= 12093 118
= 12092 1
+ 117 12064
+ 17 12096
+ 132 12071
+ 117 12098
= 12099 118
= 12098 1
+ 117 12063
+ 17 12102
+ 132 12070
+ 117 12104
= 12105 118
spec 11949 11502 11954
refl 12103
law 12108
subst 12106 12102 11987 12107 12109
spec 11949 12063 11954
subst 12101 12103 11988 12110 12111
refl 12097
law 12113
subst 12100 12096 11988 12112 12114
spec 11949 12064 11954
subst 12095 12097 11989 12115 12116
refl 12091
law 12118
subst 12094 12090 11989 12117 12119
spec 11949 12065 11954
subst 12089 12091 11990 12120 12121
refl 12085
law 12123
subst 12088 12084 11990 12122 12124
spec 11949 12066 11954
subst 12083 12085 11991 12125 12126
refl 12079
law 12128
subst 12082 12078 11991 12127 12129
spec 11949 12067 11954
subst 12077 12079 11992 12130 12131
+ 11496 11887
+ 117 12133
+ 11528 11900
+ 132 12135
= 12136 133
= 12135 1
+ 132 11495
+ 132 12139
+ 132 12140
+ 132 12141
+ 132 12142
+ 132 12143
+ 17 12144
+ 17 12145
+ 17 12146
+ 17 12147
+ 17 12148
+ 17 12149
+ 369 12150
+ 369 11527
+ 369 12152
+ 369 12153
+ 369 12154
+ 369 12155
+ 369 12156
+ 117 12157
+ 117 12158
+ 117 12159
+ 117 12160
+ 117 12161
+ 117 12162
+ 517 12163
= 12164 1
+ 369 12149
+ 17 12166
+ 517 12162
+ 117 12168
= 12169 118
= 12168 1
+ 369 12148
+ 17 12172
+ 517 12161
+ 117 12174
= 12175 118
= 12174 1
+ 369 12147
+ 17 12178
+ 517 12160
+ 117 12180
= 12181 118
= 12180 1
+ 369 12146
+ 17 12184
+ 517 12159
+ 117 12186
= 12187 118
= 12186 1
+ 369 12145
+ 17 12190
+ 517 12158
+ 117 12192
= 12193 118
= 12192 1
+ 369 12144
+ 17 12196
+ 517 12157
+ 117 12198
= 12199 118
= 12198 1
+ 369 12143
+ 132 12202
+ 517 12156
+ 369 12204
= 12205 3470
= 12204 1
+ 369 12142
+ 132 12208
+ 517 12155
+ 369 12210
= 12211 3470
= 12210 1
+ 369 12141
+ 132 12214
+ 517 12154
+ 369 12216
= 12217 3470
= 12216 1
+ 369 12140
+ 132 12220
+ 517 12153
+ 369 12222
= 12223 3470
= 12222 1
+ 369 12139
+ 132 12226
+ 517 12152
+ 369 12228
= 12229 3470
+ 517 3470
+ 369 4536
= 12231 12232
spec 11671 132 11672
spec 12233 11495 12234
refl 12227
law 12236
subst 12230 12226 11497 12235 12237
spec 12233 12139 12234
subst 12225 12227 11498 12238 12239
refl 12221
law 12241
subst 12224 12220 11498 12240 12242
spec 12233 12140 12234
subst 12219 12221 11499 12243 12244
refl 12215
law 12246
subst 12218 12214 11499 12245 12247
spec 12233 12141 12234
subst 12213 12215 11500 12248 12249
refl 12209
law 12251
subst 12212 12208 11500 12250 12252
spec 12233 12142 12234
subst 12207 12209 11501 12253 12254
refl 12203
law 12256
subst 12206 12202 11501 12255 12257
spec 12233 12143 12234
subst 12201 12203 11502 12258 12259
refl 12197
law 12261
subst 12200 12196 11502 12260 12262
+ 517 118
+ 117 4536
= 12264 12265
spec 11671 17 11672
spec 12266 12144 12267
subst 12195 12197 12063 12263 12268
refl 12191
law 12270
subst 12194 12190 12063 12269 12271
spec 12266 12145 12267
subst 12189 12191 12064 12272 12273
refl 12185
law 12275
subst 12188 12184 12064 12274 12276
spec 12266 12146 12267
subst 12183 12185 12065 12277 12278
refl 12179
law 12280
subst 12182 12178 12065 12279 12281
spec 12266 12147 12267
subst 12177 12179 12066 12282 12283
refl 12173
law 12285
subst 12176 12172 12066 12284 12286
spec 12266 12148 12267
subst 12171 12173 12067 12287 12288
refl 12167
law 12290
subst 12170 12166 12067 12289 12291
spec 12266 12149 12267
subst 12165 12167 12068 12292 12293
+ 11495 11887
+ 369 12295
+ 11527 11900
+ 517 12297
= 12298 4536
= 12297 1
+ 132 369
+ 132 12301
+ 132 12302
+ 132 12303
+ 132 12304
+ 132 12305
+ 17 12306
+ 17 12307
+ 17 12308
+ 17 12309
+ 17 12310
+ 17 12311
+ 369 12312
+ 369 517
+ 369 12314
+ 369 12315
+ 369 12316
+ 369 12317
+ 369 12318
+ 117 12319
+ 117 12320
+ 117 12321
+ 117 12322
+ 117 12323
+ 117 12324
+ 517 12325
= 12326 1
+ 369 12311
+ 17 12328
+ 517 12324
+ 117 12330
= 12331 118
= 12330 1
+ 369 12310
+ 17 12334
+ 517 12323
+ 117 12336
= 12337 118
= 12336 1
+ 369 12309
+ 17 12340
+ 517 12322
+ 117 12342
= 12343 118
= 12342 1
+ 369 12308
+ 17 12346
+ 517 12321
+ 117 12348
= 12349 118
= 12348 1
+ 369 12307
+ 17 12352
+ 517 12320
+ 117 12354
= 12355 118
= 12354 1
+ 369 12306
+ 17 12358
+ 517 12319
+ 117 12360
= 12361 118
= 12360 1
+ 369 12305
+ 132 12364
+ 517 12318
+ 369 12366
= 12367 3470
= 12366 1
+ 369 12304
+ 132 12370
+ 517 12317
+ 369 12372
= 12373 3470
= 12372 1
+ 369 12303
+ 132 12376
+ 517 12316
+ 369 12378
= 12379 3470
= 12378 1
+ 369 12302
+ 132 12382
+ 517 12315
+ 369 12384
= 12385 3470
= 12384 1
+ 369 12301
+ 132 12388
+ 517 12314
+ 369 12390
= 12391 3470
spec 12233 369 12234
refl 12389
law 12394
subst 12392 12388 12139 12393 12395
spec 12233 12301 12234
subst 12387 12389 12140 12396 12397
refl 12383
law 12399
subst 12386 12382 12140 12398 12400
spec 12233 12302 12234
subst 12381 12383 12141 12401 12402
refl 12377
law 12404
subst 12380 12376 12141 12403 12405
spec 12233 12303 12234
subst 12375 12377 12142 12406 12407
refl 12371
law 12409
subst 12374 12370 12142 12408 12410
spec 12233 12304 12234
subst 12369 12371 12143 12411 12412
refl 12365
law 12414
subst 12368 12364 12143 12413 12415
spec 12233 12305 12234
subst 12363 12365 12144 12416 12417
refl 12359
law 12419
subst 12362 12358 12144 12418 12420
spec 12266 12306 12267
subst 12357 12359 12145 12421 12422
refl 12353
law 12424
subst 12356 12352 12145 12423 12425
spec 12266 12307 12267
subst 12351 12353 12146 12426 12427
refl 12347
law 12429
subst 12350 12346 12146 12428 12430
spec 12266 12308 12267
subst 12345 12347 12147 12431 12432
refl 12341
law 12434
subst 12344 12340 12147 12433 12435
spec 12266 12309 12267
subst 12339 12341 12148 12436 12437
refl 12335
law 12439
subst 12338 12334 12148 12438 12440
spec 12266 12310 12267
subst 12333 12335 12149 12441 12442
refl 12329
law 12444
subst 12332 12328 12149 12443 12445
spec 12266 12311 12267
subst 12327 12329 12150 12446 12447
+ 369 11887
+ 369 12449
+ 517 11900
+ 517 12451
= 12452 4536
= 12451 1
+ 369 11886
+ 17 12455
+ 517 11899
+ 117 12457
= 12458 118
= 12457 1
+ 369 11885
+ 17 12461
+ 517 11898
+ 117 12463
= 12464 118
= 12463 1
+ 369 11884
+ 17 12467
+ 517 11897
+ 117 12469
= 12470 118
= 12469 1
+ 369 11883
+ 17 12473
+ 517 11896
+ 117 12475
= 12476 118
= 12475 1
+ 369 11882
+ 17 12479
+ 517 11895
+ 117 12481
= 12482 118
= 12481 1
+ 369 11881
+ 17 12485
+ 517 11894
+ 117 12487
= 12488 118
= 12487 1
+ 369 11880
+ 132 12491
+ 517 11893
+ 369 12493
= 12494 3470
= 12493 1
+ 369 11879
+ 132 12497
+ 517 11892
+ 369 12499
= 12500 3470
= 12499 1
+ 369 11878
+ 132 12503
+ 517 11496
+ 369 12505
= 12506 3470
= 12505 1
+ 369 11877
+ 132 12509
+ 517 11495
+ 369 12511
= 12512 3470
= 12511 1
+ 369 132
+ 132 12515
+ 517 369
+ 369 12517
= 12518 3470
spec 11688 132 11689
refl 12516
law 12521
subst 12519 12515 12301 12520 12522
spec 12233 132 12234
subst 12514 12516 12302 12523 12524
refl 12510
law 12526
subst 12513 12509 12302 12525 12527
spec 12233 11877 12234
subst 12508 12510 12303 12528 12529
refl 12504
law 12531
subst 12507 12503 12303 12530 12532
spec 12233 11878 12234
subst 12502 12504 12304 12533 12534
refl 12498
law 12536
subst 12501 12497 12304 12535 12537
spec 12233 11879 12234
subst 12496 12498 12305 12538 12539
refl 12492
law 12541
subst 12495 12491 12305 12540 12542
spec 12233 11880 12234
subst 12490 12492 12306 12543 12544
refl 12486
law 12546
subst 12489 12485 12306 12545 12547
spec 12266 11881 12267
subst 12484 12486 12307 12548 12549
refl 12480
law 12551
subst 12483 12479 12307 12550 12552
spec 12266 11882 12267
subst 12478 12480 12308 12553 12554
refl 12474
law 12556
subst 12477 12473 12308 12555 12557
spec 12266 11883 12267
subst 12472 12474 12309 12558 12559
refl 12468
law 12561
subst 12471 12467 12309 12560 12562
spec 12266 11884 12267
subst 12466 12468 12310 12563 12564
refl 12462
law 12566
subst 12465 12461 12310 12565 12567
spec 12266 11885 12267
subst 12460 12462 12311 12568 12569
refl 12456
law 12571
subst 12459 12455 12311 12570 12572
spec 12266 11886 12267
subst 12454 12456 12312 12573 12574
refl 12450
law 12576
subst 12453 12449 12312 12575 12577
spec 11696 11887 11701
subst 12300 12450 12313 12578 12579
subst 12300 12313 12150 12448 12580
refl 12296
law 12582
subst 12299 12295 12150 12581 12583
spec 11710 11887 11711
subst 12138 12296 12151 12584 12585
subst 12138 12151 12068 12294 12586
refl 12134
law 12588
subst 12137 12133 12068 12587 12589
+ 11889 1
+ 132 11708
= 12591 12592
spec 11789 11496 11790
spec 12593 11887 12594
subst 12062 12134 12069 12590 12595
subst 12062 12069 11992 12132 12596
refl 12058
law 12598
subst 12061 12057 11992 12597 12599
+ 11890 1
+ 132 12591
= 12601 12602
spec 11789 11654 11790
spec 12603 11887 12604
subst 11986 12058 11993 12600 12605
subst 11986 11993 11908 12056 12606
refl 11982
law 12608
subst 11985 11981 11908 12607 12609
+ 11891 1
+ 132 12601
= 12611 12612
spec 11789 11875 11790
spec 12613 11887 12614
subst 11902 11982 11909 12610 12615
subst 11902 11909 11525 11980 12616
+ 11876 11426
+ 11891 11515
= 12619 12611
= 11515 1
+ 17 17
+ 17 12622
+ 17 12623
+ 17 12624
+ 17 12625
+ 11881 12626
+ 117 117
+ 117 12628
+ 117 12629
+ 117 12630
+ 117 12631
+ 11894 12632
= 12633 1
+ 17 11880
+ 17 12635
+ 17 12636
+ 17 12637
+ 17 12638
+ 17 12639
+ 132 12640
+ 117 11893
+ 117 12642
+ 117 12643
+ 117 12644
+ 117 12645
+ 117 12646
+ 369 12647
= 12648 1
+ 132 12639
+ 17 12650
+ 369 12646
+ 117 12652
= 12653 118
= 12652 1
+ 132 12638
+ 17 12656
+ 369 12645
+ 117 12658
= 12659 118
= 12658 1
+ 132 12637
+ 17 12662
+ 369 12644
+ 117 12664
= 12665 118
= 12664 1
+ 132 12636
+ 17 12668
+ 369 12643
+ 117 12670
= 12671 118
= 12670 1
+ 132 12635
+ 17 12674
+ 369 12642
+ 117 12676
= 12677 118
+ 369 118
+ 117 3470
= 12679 12680
spec 11608 17 11609
spec 12681 11880 12682
refl 12675
law 12684
subst 12678 12674 11882 12683 12685
spec 12681 12635 12682
subst 12673 12675 11883 12686 12687
refl 12669
law 12689
subst 12672 12668 11883 12688 12690
spec 12681 12636 12682
subst 12667 12669 11884 12691 12692
refl 12663
law 12694
subst 12666 12662 11884 12693 12695
spec 12681 12637 12682
subst 12661 12663 11885 12696 12697
refl 12657
law 12699
subst 12660 12656 11885 12698 12700
spec 12681 12638 12682
subst 12655 12657 11886 12701 12702
refl 12651
law 12704
subst 12654 12650 11886 12703 12705
spec 12681 12639 12682
subst 12649 12651 11887 12706 12707
+ 11880 12626
+ 132 12709
+ 11893 12632
+ 369 12711
= 12712 3470
= 12711 1
+ 17 11879
+ 17 12715
+ 17 12716
+ 17 12717
+ 17 12718
+ 17 12719
+ 132 12720
+ 117 11892
+ 117 12722
+ 117 12723
+ 117 12724
+ 117 12725
+ 117 12726
+ 369 12727
= 12728 1
+ 132 12719
+ 17 12730
+ 369 12726
+ 117 12732
= 12733 118
= 12732 1
+ 132 12718
+ 17 12736
+ 369 12725
+ 117 12738
= 12739 118
= 12738 1
+ 132 12717
+ 17 12742
+ 369 12724
+ 117 12744
= 12745 118
= 12744 1
+ 132 12716
+ 17 12748
+ 369 12723
+ 117 12750
= 12751 118
= 12750 1
+ 132 12715
+ 17 12754
+ 369 12722
+ 117 12756
= 12757 118
spec 12681 11879 12682
refl 12755
law 12760
subst 12758 12754 12635 12759 12761
spec 12681 12715 12682
subst 12753 12755 12636 12762 12763
refl 12749
law 12765
subst 12752 12748 12636 12764 12766
spec 12681 12716 12682
subst 12747 12749 12637 12767 12768
refl 12743
law 12770
subst 12746 12742 12637 12769 12771
spec 12681 12717 12682
subst 12741 12743 12638 12772 12773
refl 12737
law 12775
subst 12740 12736 12638 12774 12776
spec 12681 12718 12682
subst 12735 12737 12639 12777 12778
refl 12731
law 12780
subst 12734 12730 12639 12779 12781
spec 12681 12719 12682
subst 12729 12731 12640 12782 12783
+ 11879 12626
+ 132 12785
+ 11892 12632
+ 369 12787
= 12788 3470
= 12787 1
+ 17 11878
+ 17 12791
+ 17 12792
+ 17 12793
+ 17 12794
+ 17 12795
+ 132 12796
+ 117 11876
+ 117 12798
+ 117 12799
+ 369 12800
= 12801 1
+ 132 12795
+ 17 12803
+ 369 12799
+ 117 12805
= 12806 118
= 12805 1
+ 132 12794
+ 17 12809
+ 369 12798
+ 117 12811
= 12812 118
= 12811 1
+ 132 12793
+ 17 12815
+ 369 11876
+ 117 12817
= 12818 118
= 12817 1
+ 132 12792
+ 17 12821
+ 369 11875
+ 117 12823
= 12824 118
= 12823 1
+ 132 12791
+ 17 12827
+ 369 11654
+ 117 12829
= 12830 118
spec 12681 11878 12682
refl 12828
law 12833
subst 12831 12827 12715 12832 12834
spec 12681 12791 12682
subst 12826 12828 12716 12835 12836
refl 12822
law 12838
subst 12825 12821 12716 12837 12839
spec 12681 12792 12682
subst 12820 12822 12717 12840 12841
refl 12816
law 12843
subst 12819 12815 12717 12842 12844
spec 12681 12793 12682
subst 12814 12816 12718 12845 12846
refl 12810
law 12848
subst 12813 12809 12718 12847 12849
spec 12681 12794 12682
subst 12808 12810 12719 12850 12851
refl 12804
law 12853
subst 12807 12803 12719 12852 12854
spec 12681 12795 12682
subst 12802 12804 12720 12855 12856
+ 11878 12626
+ 132 12858
+ 11496 12632
+ 369 12860
= 12861 3470
= 12860 1
+ 17 11877
+ 17 12864
+ 17 12865
+ 17 12866
+ 17 12867
+ 17 12868
+ 132 12869
+ 117 11663
+ 117 12871
+ 117 12872
+ 117 12873
+ 117 12874
+ 369 12875
= 12876 1
+ 132 12868
+ 17 12878
+ 369 12874
+ 117 12880
= 12881 118
= 12880 1
+ 132 12867
+ 17 12884
+ 369 12873
+ 117 12886
= 12887 118
= 12886 1
+ 132 12866
+ 17 12890
+ 369 12872
+ 117 12892
= 12893 118
= 12892 1
+ 132 12865
+ 17 12896
+ 369 12871
+ 117 12898
= 12899 118
= 12898 1
+ 132 12864
+ 17 12902
+ 117 11664
= 12904 118
spec 12681 11877 12682
refl 12903
law 12907
subst 12905 12902 12791 12906 12908
spec 12681 12864 12682
subst 12901 12903 12792 12909 12910
refl 12897
law 12912
subst 12900 12896 12792 12911 12913
spec 12681 12865 12682
subst 12895 12897 12793 12914 12915
refl 12891
law 12917
subst 12894 12890 12793 12916 12918
spec 12681 12866 12682
subst 12889 12891 12794 12919 12920
refl 12885
law 12922
subst 12888 12884 12794 12921 12923
spec 12681 12867 12682
subst 12883 12885 12795 12924 12925
refl 12879
law 12927
subst 12882 12878 12795 12926 12928
spec 12681 12868 12682
subst 12877 12879 12796 12929 12930
+ 11877 12626
+ 132 12932
+ 11495 12632
+ 369 12934
= 12935 3470
= 12934 1
+ 17 2330
+ 17 12938
+ 17 12939
+ 17 12940
+ 17 12941
+ 132 12942
+ 117 11681
+ 117 12944
+ 117 12945
+ 117 12946
+ 117 12947
+ 369 12948
= 12949 1
+ 132 12941
+ 17 12951
+ 369 12947
+ 117 12953
= 12954 118
= 12953 1
+ 132 12940
+ 17 12957
+ 369 12946
+ 117 12959
= 12960 118
= 12959 1
+ 132 12939
+ 17 12963
+ 369 12945
+ 117 12965
= 12966 118
= 12965 1
+ 132 12938
+ 17 12969
+ 369 12944
+ 117 12971
= 12972 118
= 12971 1
+ 132 2330
+ 17 12975
+ 117 11682
= 12977 118
spec 12681 132 12682
refl 12976
law 12980
subst 12978 12975 12864 12979 12981
spec 12681 2330 12682
subst 12974 12976 12865 12982 12983
refl 12970
law 12985
subst 12973 12969 12865 12984 12986
spec 12681 12938 12682
subst 12968 12970 12866 12987 12988
refl 12964
law 12990
subst 12967 12963 12866 12989 12991
spec 12681 12939 12682
subst 12962 12964 12867 12992 12993
refl 12958
law 12995
subst 12961 12957 12867 12994 12996
spec 12681 12940 12682
subst 12956 12958 12868 12997 12998
refl 12952
law 13000
subst 12955 12951 12868 12999 13001
spec 12681 12941 12682
subst 12950 12952 12869 13002 13003
+ 132 12626
+ 132 13005
+ 369 12632
+ 369 13007
= 13008 3470
= 13007 1
+ 132 12625
+ 17 13011
+ 369 12631
+ 117 13013
= 13014 118
= 13013 1
+ 132 12624
+ 17 13017
+ 369 12630
+ 117 13019
= 13020 118
= 13019 1
+ 132 12623
+ 17 13023
+ 369 12629
+ 117 13025
= 13026 118
= 13025 1
+ 132 12622
+ 17 13029
+ 369 12628
+ 117 13031
= 13032 118
= 13031 1
+ 17 138
+ 117 2548
= 13036 118
+ 1 369
= 3470 13038
spec 15 132 3027
spec 13039 17 13040
refl 13035
law 13042
subst 13037 138 2330 13041 13043
spec 12681 17 12682
subst 13034 13035 12938 13044 13045
refl 13030
law 13047
subst 13033 13029 12938 13046 13048
spec 12681 12622 12682
subst 13028 13030 12939 13049 13050
refl 13024
law 13052
subst 13027 13023 12939 13051 13053
spec 12681 12623 12682
subst 13022 13024 12940 13054 13055
refl 13018
law 13057
subst 13021 13017 12940 13056 13058
spec 12681 12624 12682
subst 13016 13018 12941 13059 13060
refl 13012
law 13062
subst 13015 13011 12941 13061 13063
spec 12681 12625 12682
subst 13010 13012 12942 13064 13065
refl 13006
law 13067
subst 13009 13005 12942 13066 13068
+ 11495 1
+ 369 3470
= 13070 13071
spec 11724 132 11725
spec 13072 12626 13073
subst 12937 13006 12943 13069 13074
subst 12937 12943 12869 13004 13075
refl 12933
law 13077
subst 12936 12932 12869 13076 13078
+ 11496 1
+ 369 13070
= 13080 13081
spec 11724 11877 11725
spec 13082 12626 13083
subst 12863 12933 12870 13079 13084
subst 12863 12870 12796 12931 13085
refl 12859
law 13087
subst 12862 12858 12796 13086 13088
+ 11892 1
+ 369 13080
= 13090 13091
spec 11724 11878 11725
spec 13092 12626 13093
subst 12790 12859 12797 13089 13094
subst 12790 12797 12720 12857 13095
refl 12786
law 13097
subst 12789 12785 12720 13096 13098
+ 11893 1
+ 369 13090
= 13100 13101
spec 11724 11879 11725
spec 13102 12626 13103
subst 12714 12786 12721 13099 13104
subst 12714 12721 12640 12784 13105
refl 12710
law 13107
subst 12713 12709 12640 13106 13108
+ 11894 1
+ 369 13100
= 13110 13111
spec 11724 11880 11725
spec 13112 12626 13113
subst 12634 12710 12641 13109 13114
subst 12634 12641 11887 12708 13115
+ 11881 11425
+ 11894 11514
= 13118 13110
= 11514 1
+ 51 51
+ 51 13121
+ 51 13122
+ 51 13123
+ 51 13124
* 13125 17
* 13125 117
= 13127 1
* 51 17
* 13124 17
+ 13129 13130
* 13124 117
+ 765 13132
= 13133 1
+ 17 13130
+ 117 13132
= 13136 118
= 13132 1
* 13123 17
+ 13129 13139
* 13123 117
+ 765 13141
= 13142 1
+ 17 13139
+ 117 13141
= 13145 118
= 13141 1
* 13122 17
+ 13129 13148
* 13122 117
+ 765 13150
= 13151 1
+ 17 13148
+ 117 13150
= 13154 118
= 13150 1
* 13121 17
+ 13129 13157
* 13121 117
+ 765 13159
= 13160 1
+ 17 13157
+ 117 13159
= 13163 118
= 13159 1
+ 13129 13129
+ 765 765
= 13167 1
+ 17 13129
+ 117 765
= 13170 118
spec 56 17 3027
refl 13169
law 13173
subst 13171 13129 17 13172 13174
+ 1 765
= 13167 13176
refl 13166
law 13178
subst 13177 13129 17 13172 13179
subst 13168 13169 12622 13175 13180
* 13121 1
+ 55 55
= 13182 13183
* 3871 1
+ 55 59
= 13185 13186
all 13187
spec 80 51 3027
spec 13188 51 13189
spec 13184 17 13190
subst 13165 13166 12622 13181 13191
refl 13162
law 13193
subst 13164 13157 12622 13192 13194
+ 1 13159
= 13160 13196
refl 13158
law 13198
subst 13197 13129 17 13172 13199
subst 13161 13162 12623 13195 13200
* 13122 1
+ 55 13182
= 13202 13203
spec 13188 13121 13189
spec 13204 17 13205
subst 13156 13158 12623 13201 13206
refl 13153
law 13208
subst 13155 13148 12623 13207 13209
+ 1 13150
= 13151 13211
refl 13149
law 13213
subst 13212 13129 17 13172 13214
subst 13152 13153 12624 13210 13215
* 13123 1
+ 55 13202
= 13217 13218
spec 13188 13122 13189
spec 13219 17 13220
subst 13147 13149 12624 13216 13221
refl 13144
law 13223
subst 13146 13139 12624 13222 13224
+ 1 13141
= 13142 13226
refl 13140
law 13228
subst 13227 13129 17 13172 13229
subst 13143 13144 12625 13225 13230
* 13124 1
+ 55 13217
= 13232 13233
spec 13188 13123 13189
spec 13234 17 13235
subst 13138 13140 12625 13231 13236
refl 13135
law 13238
subst 13137 13130 12625 13237 13239
+ 1 13132
= 13133 13241
refl 13131
law 13243
subst 13242 13129 17 13172 13244
subst 13134 13135 12626 13240 13245
* 13125 1
+ 55 13232
= 13247 13248
spec 13188 13124 13189
spec 13249 17 13250
subst 13128 13131 12626 13246 13251
* 1 117
= 11514 13253
= 11388 1
+ 13124 51
= 13256 1
+ 13123 51
+ 51 13258
= 13259 221
= 13258 1
+ 13122 51
+ 51 13262
= 13263 221
= 13262 1
+ 13121 51
+ 51 13266
= 13267 221
+ 13121 1
+ 51 221
= 13269 13270
spec 9928 51 9929
spec 13271 51 13272
refl 13267
law 13274
subst 13268 13266 13122 13273 13275
+ 13122 1
+ 51 13269
= 13277 13278
spec 9928 13121 9929
spec 13279 51 13280
subst 13265 13267 13123 13276 13281
refl 13263
law 13283
subst 13264 13262 13123 13282 13284
+ 13123 1
+ 51 13277
= 13286 13287
spec 9928 13122 9929
spec 13288 51 13289
subst 13261 13263 13124 13285 13290
refl 13259
law 13292
subst 13260 13258 13124 13291 13293
+ 13124 1
+ 51 13286
= 13295 13296
spec 9928 13123 9929
spec 13297 51 13298
subst 13257 13259 13125 13294 13299
s 13124
= 1 13256
+ 13124 0
s 13303
= 13304 198
add0 13124
law 13306
refl 13304
law 13308
subst 13305 13303 13124 13307 13309
addS 13124 0
law 13311
subst 13257 13304 13301 13310 13312
refl 13256
law 13314
subst 13302 13256 13301 13313 13315
= 11388 198
= 11387 1
s 13123
= 1 13258
+ 13123 0
s 13321
= 13322 198
add0 13123
law 13324
refl 13322
law 13326
subst 13323 13321 13123 13325 13327
addS 13123 0
law 13329
subst 13261 13322 13319 13328 13330
refl 13258
law 13332
subst 13320 13258 13319 13331 13333
= 11387 198
= 11386 1
s 13122
= 1 13262
+ 13122 0
s 13339
= 13340 198
add0 13122
law 13342
refl 13340
law 13344
subst 13341 13339 13122 13343 13345
addS 13122 0
law 13347
subst 13265 13340 13337 13346 13348
refl 13262
law 13350
subst 13338 13262 13337 13349 13351
= 11386 198
= 875 1
s 13121
= 1 13266
= 13266 1
+ 13121 0
s 13358
= 13359 198
add0 13121
law 13361
refl 13359
law 13363
subst 13360 13358 13121 13362 13364
addS 13121 0
law 13366
subst 13357 13359 13355 13365 13367
refl 13266
law 13369
subst 13356 13266 13355 13368 13370
= 875 198
= 1 13121
= 13121 1
+ 51 0
s 13375
= 13376 198
add0 51
law 13378
refl 13376
law 13380
subst 13377 13375 51 13379 13381
addS 51 0
law 13383
subst 13374 13376 763 13382 13384
refl 13121
law 13386
subst 13373 13121 763 13385 13387
refl 875
law 13389
subst 13372 763 13121 13388 13390
subst 13354 13355 13266 13371 13391
subst 13354 13266 13122 13273 13392
refl 11386
law 13394
subst 13353 875 13122 13393 13395
subst 13336 13337 13262 13352 13396
subst 13336 13262 13123 13282 13397
refl 11387
law 13399
subst 13335 11386 13123 13398 13400
subst 13318 13319 13258 13334 13401
subst 13318 13258 13124 13291 13402
refl 11388
law 13404
subst 13317 11387 13124 13403 13405
subst 13255 13301 13256 13316 13406
subst 13255 13256 13125 13300 13407
refl 11425
law 13409
subst 13254 11388 13125 13408 13410
subst 13120 13126 12626 13252 13411
refl 13117
law 13413
subst 13119 11425 12626 13412 13414
+ 1 11514
= 11515 13416
= 11475 1
* 13125 132
* 13125 369
= 13420 1
* 51 132
* 13124 132
+ 13422 13423
* 51 369
* 13124 369
+ 13425 13426
= 13427 1
+ 132 13423
+ 369 13426
= 13430 3470
= 13426 1
* 13123 132
+ 13422 13433
* 13123 369
+ 13425 13435
= 13436 1
+ 132 13433
+ 369 13435
= 13439 3470
= 13435 1
* 13122 132
+ 13422 13442
* 13122 369
+ 13425 13444
= 13445 1
+ 132 13442
+ 369 13444
= 13448 3470
= 13444 1
* 13121 132
+ 13422 13451
* 13121 369
+ 13425 13453
= 13454 1
+ 132 13451
+ 369 13453
= 13457 3470
= 13453 1
+ 13422 13422
+ 13425 13425
= 13461 1
+ 132 13422
+ 369 13425
= 13464 3470
spec 56 132 3027
refl 13463
law 13467
subst 13465 13422 132 13466 13468
+ 1 13425
= 13461 13470
refl 13460
law 13472
subst 13471 13422 132 13466 13473
subst 13462 13463 11877 13469 13474
spec 13184 132 13190
subst 13459 13460 11877 13475 13476
refl 13456
law 13478
subst 13458 13451 11877 13477 13479
+ 1 13453
= 13454 13481
refl 13452
law 13483
subst 13482 13422 132 13466 13484
subst 13455 13456 11878 13480 13485
spec 13204 132 13205
subst 13450 13452 11878 13486 13487
refl 13447
law 13489
subst 13449 13442 11878 13488 13490
+ 1 13444
= 13445 13492
refl 13443
law 13494
subst 13493 13422 132 13466 13495
subst 13446 13447 11879 13491 13496
spec 13219 132 13220
subst 13441 13443 11879 13497 13498
refl 13438
law 13500
subst 13440 13433 11879 13499 13501
+ 1 13435
= 13436 13503
refl 13434
law 13505
subst 13504 13422 132 13466 13506
subst 13437 13438 11880 13502 13507
spec 13234 132 13235
subst 13432 13434 11880 13508 13509
refl 13429
law 13511
subst 13431 13423 11880 13510 13512
+ 1 13426
= 13427 13514
refl 13424
law 13516
subst 13515 13422 132 13466 13517
subst 13428 13429 11881 13513 13518
spec 13249 132 13250
subst 13421 13424 11881 13519 13520
* 1 369
= 11475 13522
refl 11390
law 13524
subst 13523 11388 13125 13408 13525
subst 13418 13419 11881 13521 13526
refl 11426
law 13528
subst 13417 11390 11881 13527 13529
subst 12621 13117 12627 13415 13530
subst 12621 12627 11887 13116 13531
refl 12618
law 13533
subst 12620 11426 11887 13532 13534
+ 1 11515
= 11516 13536
= 11513 1
+ 11496 12629
+ 11528 11878
= 13540 1
+ 132 11527
+ 132 13542
+ 132 13543
+ 517 13544
= 13545 1
+ 517 13543
+ 132 13547
= 13548 133
= 13547 1
+ 517 13542
+ 132 13551
= 13552 133
refl 12904
law 13554
subst 13553 11664 11654 11674 13555
spec 11667 11663 11673
subst 13550 12904 11875 13556 13557
refl 12899
law 13559
subst 13549 12898 11875 13558 13560
spec 11667 12871 11673
subst 13546 12899 11876 13561 13562
+ 11495 12629
+ 369 13564
+ 11527 11878
+ 517 13566
= 13567 4536
= 13566 1
+ 132 517
+ 132 13570
+ 132 13571
+ 517 13572
= 13573 1
+ 517 13571
+ 132 13575
= 13576 133
= 13575 1
+ 517 13570
+ 132 13579
= 13580 133
refl 12977
law 13582
subst 13581 11682 11663 11683 13583
spec 11667 11681 11673
subst 13578 12977 12871 13584 13585
refl 12972
law 13587
subst 13577 12971 12871 13586 13588
spec 11667 12944 11673
subst 13574 12972 12872 13589 13590
+ 369 13025
+ 517 11878
+ 517 13593
= 13594 4536
= 13593 1
+ 517 11877
+ 132 13597
= 13598 133
= 13597 1
+ 132 11685
= 13601 133
refl 13036
law 13603
subst 13602 2548 11681 11690 13604
spec 11667 117 11673
subst 13600 13036 12944 13605 13606
refl 13032
law 13608
subst 13599 13031 12944 13607 13609
spec 11667 12628 11673
subst 13596 13032 12945 13610 13611
refl 13592
law 13613
subst 13595 13025 12945 13612 13614
spec 11696 12629 11701
subst 13569 13592 12965 13615 13616
subst 13569 12965 12872 13591 13617
refl 13565
law 13619
subst 13568 13564 12872 13618 13620
spec 11710 12629 11711
subst 13541 13565 12892 13621 13622
subst 13541 12892 11876 13563 13623
+ 11496 10762
+ 11528 876
= 13626 11708
= 876 1
= 13442 1
= 13452 1
= 13456 133
= 13451 1
= 13460 1
= 13463 133
spec 56 117 3027
refl 13170
law 13636
subst 13634 765 117 13635 13637
+ 1 13422
= 13460 13639
refl 13167
law 13641
subst 13640 765 117 13635 13642
subst 13633 13170 12628 13638 13643
spec 13184 117 13190
subst 13632 13167 12628 13644 13645
refl 13163
law 13647
subst 13631 13159 12628 13646 13648
+ 1 13451
= 13452 13650
refl 13160
law 13652
subst 13651 765 117 13635 13653
subst 13630 13163 12629 13649 13654
spec 13204 117 13205
subst 13629 13160 12629 13655 13656
* 1 132
= 876 13658
refl 10762
law 13660
subst 13659 875 13122 13393 13661
subst 13628 13150 12629 13657 13662
refl 13625
law 13664
subst 13627 10762 12629 13663 13665
+ 1 876
= 11513 13667
= 2452 1
* 13122 517
= 13670 1
* 51 517
* 13121 517
+ 13672 13673
= 13674 1
+ 517 13673
= 13676 4536
= 13673 1
+ 13672 13672
= 13679 1
+ 517 13672
= 13681 4536
spec 56 369 3027
refl 13464
law 13684
subst 13682 13425 369 13683 13685
+ 1 13672
= 13679 13687
refl 13461
law 13689
subst 13688 13425 369 13683 13690
subst 13680 13464 11495 13686 13691
spec 13184 369 13190
subst 13678 13461 11495 13692 13693
refl 13457
law 13695
subst 13677 13453 11495 13694 13696
+ 1 13673
= 13674 13698
refl 13454
law 13700
subst 13699 13425 369 13683 13701
subst 13675 13457 11496 13697 13702
spec 13204 369 13205
subst 13671 13454 11496 13703 13704
* 1 517
= 2452 13706
refl 10740
law 13708
subst 13707 875 13122 13393 13709
subst 13669 13444 11496 13705 13710
refl 11424
law 13712
subst 13668 10740 11496 13711 13713
subst 13538 13625 13539 13666 13714
subst 13538 13539 11876 13624 13715
refl 11427
law 13717
subst 13537 11424 11876 13716 13718
subst 11874 12618 11888 13535 13719
subst 11874 11888 11525 12617 13720
refl 11490
law 13722
subst 11873 11427 11525 13721 13723
subst 11519 11526 11512 11871 13724
subst 11518 11490 11512 13725 13723
+ 17 12630
+ 17 13727
+ 17 13728
+ 17 13729
+ 17 13730
+ 17 13731
+ 13732 11502
+ 117 11879
+ 117 13734
+ 117 13735
+ 117 13736
+ 117 13737
+ 117 13738
+ 13739 11534
= 13740 1
+ 13731 11502
+ 17 13742
+ 13738 11534
+ 117 13744
= 13745 118
= 13744 1
+ 13730 11502
+ 17 13748
+ 13737 11534
+ 117 13750
= 13751 118
= 13750 1
+ 13729 11502
+ 17 13754
+ 13736 11534
+ 117 13756
= 13757 118
= 13756 1
+ 13728 11502
+ 17 13760
+ 13735 11534
+ 117 13762
= 13763 118
= 13762 1
+ 13727 11502
+ 17 13766
+ 13734 11534
+ 117 13768
= 13769 118
= 13768 1
+ 12630 11502
+ 17 13772
+ 11879 11534
+ 117 13774
= 13775 118
= 13774 1
+ 12629 11502
+ 117 13778
+ 11878 11534
+ 132 13780
= 13781 133
= 13780 1
+ 12628 11502
+ 117 13784
+ 11877 11534
+ 132 13786
= 13787 133
+ 11877 1
+ 132 133
= 13789 13790
spec 11789 117 11790
spec 13791 11502 13792
refl 13785
law 13794
subst 13788 13784 11504 13793 13795
+ 11878 1
+ 132 13789
= 13797 13798
spec 11789 12628 11790
spec 13799 11502 13800
subst 13783 13785 11505 13796 13801
refl 13779
law 13803
subst 13782 13778 11505 13802 13804
+ 11879 1
+ 132 13797
= 13806 13807
spec 11789 12629 11790
spec 13808 11502 13809
subst 13777 13779 11506 13805 13810
refl 13773
law 13812
subst 13776 13772 11506 13811 13813
+ 13734 1
+ 117 13806
= 13815 13816
spec 11822 12630 11823
spec 13817 11502 13818
subst 13771 13773 11507 13814 13819
refl 13767
law 13821
subst 13770 13766 11507 13820 13822
+ 13735 1
+ 117 13815
= 13824 13825
spec 11822 13727 11823
spec 13826 11502 13827
subst 13765 13767 11508 13823 13828
refl 13761
law 13830
subst 13764 13760 11508 13829 13831
+ 13736 1
+ 117 13824
= 13833 13834
spec 11822 13728 11823
spec 13835 11502 13836
subst 13759 13761 11509 13832 13837
refl 13755
law 13839
subst 13758 13754 11509 13838 13840
+ 13737 1
+ 117 13833
= 13842 13843
spec 11822 13729 11823
spec 13844 11502 13845
subst 13753 13755 11510 13841 13846
refl 13749
law 13848
subst 13752 13748 11510 13847 13849
+ 13738 1
+ 117 13842
= 13851 13852
spec 11822 13730 11823
spec 13853 11502 13854
subst 13747 13749 11511 13850 13855
refl 13743
law 13857
subst 13746 13742 11511 13856 13858
+ 13739 1
+ 117 13851
= 13860 13861
spec 11822 13731 11823
spec 13862 11502 13863
subst 13741 13743 11512 13859 13864
+ 13732 11488
+ 13739 11492
= 13867 13860
= 11492 1
* 13122 12302
* 13122 12315
= 13871 1
+ 12302 12142
+ 12315 12155
= 13874 1
+ 12301 12142
+ 132 13876
+ 12314 12155
+ 369 13878
= 13879 3470
= 13878 1
+ 12314 1
= 13882 12232
spec 11724 369 11725
spec 13883 12142 13884
subst 13881 12209 11501 12253 13885
refl 13877
law 13887
subst 13880 13876 11501 13886 13888
+ 12315 1
+ 369 13882
= 13890 13891
spec 11724 12301 11725
spec 13892 12142 13893
subst 13875 13877 11502 13889 13894
* 51 12302
* 13121 12302
+ 13896 13897
* 51 12315
* 13121 12315
+ 13899 13900
= 13901 1
+ 12302 13897
+ 12315 13900
= 13904 13890
= 13900 1
+ 12302 12302
+ 12315 12315
= 13908 1
+ 12301 12302
+ 132 13910
+ 12314 12315
+ 369 13912
= 13913 3470
= 13912 1
spec 13883 12302 13884
subst 13915 12383 12141 12401 13916
refl 13911
law 13918
subst 13914 13910 12141 13917 13919
spec 13892 12302 13893
subst 13909 13911 12142 13920 13921
+ 13896 13896
+ 13899 13899
= 13924 1
+ 12302 13896
+ 12315 13899
= 13927 13890
= 13899 1
* 51 12301
+ 13422 13930
* 51 12314
+ 13425 13932
= 13933 1
+ 132 13930
+ 369 13932
= 13936 3470
= 13932 1
+ 13422 13425
+ 13425 13672
= 13940 1
+ 132 13425
+ 369 13672
= 13943 3470
refl 13942
law 13945
subst 13944 13425 369 13683 13946
= 13940 13687
refl 13939
law 13949
subst 13948 13422 132 13466 13950
subst 13941 13942 12301 13947 13951
* 51 3470
+ 13425 55
= 13953 13954
* 51 8
+ 780 55
= 13956 13957
all 13958
spec 74 51 3027
spec 13959 132 13960
spec 13955 369 13961
subst 13938 13939 12301 13952 13962
refl 13935
law 13964
subst 13937 13930 12301 13963 13965
+ 1 13932
= 13933 13967
refl 13931
law 13969
subst 13968 13422 132 13466 13970
subst 13934 13935 12302 13966 13971
spec 13955 12301 13961
subst 13929 13931 12302 13972 13973
refl 13926
law 13975
subst 13928 13896 12302 13974 13976
+ 1 13899
= 13924 13978
refl 13923
law 13980
subst 13979 13896 12302 13974 13981
subst 13925 13926 13907 13977 13982
spec 13184 12302 13190
subst 13906 13923 13907 13983 13984
subst 13906 13907 12142 13922 13985
refl 13903
law 13987
subst 13905 13897 12142 13986 13988
+ 1 13900
= 13901 13990
refl 13898
law 13992
subst 13991 13896 12302 13974 13993
subst 13902 13903 13873 13989 13994
spec 13204 12302 13205
subst 13872 13898 13873 13995 13996
subst 13872 13873 11502 13895 13997
* 13122 891
* 13122 10750
= 14000 13202
= 10750 1
= 10750 4536
= 874 1
= 874 13522
refl 890
law 14006
subst 14005 763 13121 13388 14007
subst 14004 13451 11877 13477 14008
refl 891
law 14010
subst 14003 890 11877 14009 14011
subst 14002 12509 12302 12525 14012
refl 13999
law 14014
subst 14001 891 12302 14013 14015
* 1 10750
= 11492 14017
refl 11488
law 14019
subst 14018 875 13122 13393 14020
subst 13869 13999 13870 14016 14021
subst 13869 13870 11502 13998 14022
refl 13866
law 14024
subst 13868 11488 11502 14023 14025
+ 1 11492
= 11493 14027
= 11491 1
+ 17 12628
+ 17 14030
+ 17 14031
* 13121 14032
+ 117 11877
+ 117 14034
+ 117 14035
* 13121 14036
= 14037 1
+ 14032 14032
+ 14036 14036
= 14040 1
+ 14031 14032
+ 17 14042
+ 14035 14036
+ 117 14044
= 14045 118
= 14044 1
+ 14030 14032
+ 17 14048
+ 14034 14036
+ 117 14050
= 14051 118
= 14050 1
+ 12628 14032
+ 17 14054
+ 11877 14036
+ 117 14056
= 14057 118
= 14056 1
+ 17 12629
+ 17 14060
+ 17 14061
+ 117 14062
+ 117 11878
+ 117 14064
+ 117 14065
+ 132 14066
= 14067 1
+ 117 14061
+ 17 14069
+ 132 14065
+ 117 14071
= 14072 118
= 14071 1
+ 117 14060
+ 17 14075
+ 132 14064
+ 117 14077
= 14078 118
spec 11949 12629 11954
refl 14076
law 14081
subst 14079 14075 13727 14080 14082
spec 11949 14060 11954
subst 14074 14076 13728 14083 14084
refl 14070
law 14086
subst 14073 14069 13728 14085 14087
spec 11949 14061 11954
subst 14068 14070 13729 14088 14089
+ 117 14032
+ 117 14091
+ 132 14036
+ 132 14093
= 14094 133
= 14093 1
+ 117 14031
+ 17 14097
+ 132 14035
+ 117 14099
= 14100 118
= 14099 1
+ 117 14030
+ 17 14103
+ 132 14034
+ 117 14105
= 14106 118
spec 11949 12628 11954
refl 14104
law 14109
subst 14107 14103 14060 14108 14110
spec 11949 14030 11954
subst 14102 14104 14061 14111 14112
refl 14098
law 14114
subst 14101 14097 14061 14113 14115
spec 11949 14031 11954
subst 14096 14098 14062 14116 14117
refl 14092
law 14119
subst 14095 14091 14062 14118 14120
spec 13791 14032 13792
subst 14059 14092 14063 14121 14122
subst 14059 14063 13729 14090 14123
refl 14055
law 14125
subst 14058 14054 13729 14124 14126
+ 14034 1
+ 117 13789
= 14128 14129
spec 11822 12628 11823
spec 14130 14032 14131
subst 14053 14055 13730 14127 14132
refl 14049
law 14134
subst 14052 14048 13730 14133 14135
+ 14035 1
+ 117 14128
= 14137 14138
spec 11822 14030 11823
spec 14139 14032 14140
subst 14047 14049 13731 14136 14141
refl 14043
law 14143
subst 14046 14042 13731 14142 14144
+ 14036 1
+ 117 14137
= 14146 14147
spec 11822 14031 11823
spec 14148 14032 14149
subst 14041 14043 13732 14145 14150
* 51 14032
+ 14152 14152
* 51 14036
+ 14154 14154
= 14155 1
+ 14032 14152
+ 14036 14154
= 14158 14146
= 14154 1
* 51 14031
+ 13129 14161
* 51 14035
+ 765 14163
= 14164 1
+ 17 14161
+ 117 14163
= 14167 118
= 14163 1
* 51 14030
+ 13129 14170
* 51 14034
+ 765 14172
= 14173 1
+ 17 14170
+ 117 14172
= 14176 118
= 14172 1
* 51 12628
+ 13129 14179
* 51 11877
+ 765 14181
= 14182 1
+ 17 14179
+ 117 14181
= 14185 118
= 14181 1
* 51 133
+ 13422 55
= 14188 14189
spec 13959 117 13960
spec 14190 117 14191
subst 14187 13167 12628 13644 14192
refl 14184
law 14194
subst 14186 14179 12628 14193 14195
+ 1 14181
= 14182 14197
refl 14180
law 14199
subst 14198 13129 17 13172 14200
subst 14183 14184 14030 14196 14201
* 51 118
+ 765 55
= 14203 14204
spec 13959 17 13960
spec 14205 12628 14206
subst 14178 14180 14030 14202 14207
refl 14175
law 14209
subst 14177 14170 14030 14208 14210
+ 1 14172
= 14173 14212
refl 14171
law 14214
subst 14213 13129 17 13172 14215
subst 14174 14175 14031 14211 14216
spec 14205 14030 14206
subst 14169 14171 14031 14217 14218
refl 14166
law 14220
subst 14168 14161 14031 14219 14221
+ 1 14163
= 14164 14223
refl 14162
law 14225
subst 14224 13129 17 13172 14226
subst 14165 14166 14032 14222 14227
spec 14205 14031 14206
subst 14160 14162 14032 14228 14229
refl 14157
law 14231
subst 14159 14152 14032 14230 14232
+ 1 14154
= 14155 14234
refl 14153
law 14236
subst 14235 14152 14032 14230 14237
subst 14156 14157 14039 14233 14238
spec 13184 14032 13190
subst 14038 14153 14039 14239 14240
subst 14038 14039 13732 14151 14241
* 13121 1802
* 13121 10763
= 14244 13182
= 10763 1
+ 12628 12623
+ 11877 12629
= 14248 1
+ 17 2333
+ 17 14250
+ 117 14251
+ 117 132
+ 117 14253
+ 117 14254
+ 132 14255
= 14256 1
+ 117 14250
+ 17 14258
+ 132 14254
+ 117 14260
= 14261 118
= 14260 1
+ 117 2333
+ 17 14264
+ 132 14253
+ 117 14266
= 14267 118
spec 11949 117 11954
refl 14265
law 14270
subst 14268 14264 14030 14269 14271
spec 11949 2333 11954
subst 14263 14265 14031 14272 14273
refl 14259
law 14275
subst 14262 14258 14031 14274 14276
spec 11949 14250 11954
subst 14257 14259 14032 14277 14278
+ 117 12623
+ 117 14280
+ 132 12629
+ 132 14282
= 14283 133
= 14282 1
+ 117 12622
+ 17 14286
+ 132 12628
+ 117 14288
= 14289 118
= 14288 1
+ 17 2364
+ 132 117
+ 117 14293
= 14294 118
= 133 11872
spec 15 117 3027
spec 14296 17 14297
refl 14292
law 14299
subst 14295 2364 2333 14298 14300
spec 11949 17 11954
subst 14291 14292 14250 14301 14302
refl 14287
law 14304
subst 14290 14286 14250 14303 14305
spec 11949 12622 11954
subst 14285 14287 14251 14306 14307
refl 14281
law 14309
subst 14284 14280 14251 14308 14310
spec 13791 12623 13792
subst 14249 14281 14252 14311 14312
subst 14249 14252 14032 14279 14313
+ 12628 1801
+ 11877 10762
= 14316 13789
= 10762 1
= 10762 13253
refl 1801
law 14320
subst 14319 875 13122 13393 14321
subst 14318 13148 12623 13207 14322
refl 14315
law 14324
subst 14317 1801 12623 14323 14325
+ 1 10762
= 10763 14327
= 890 1
= 890 13658
refl 1800
law 14331
subst 14330 763 13121 13388 14332
subst 14329 13159 12628 13646 14333
refl 1802
law 14335
subst 14328 1800 12628 14334 14336
subst 14246 14315 14247 14326 14337
subst 14246 14247 14032 14314 14338
refl 14243
law 14340
subst 14245 1802 14032 14339 14341
* 1 10763
= 11491 14343
refl 11487
law 14345
subst 14344 763 13121 13388 14346
subst 14029 14243 14033 14342 14347
subst 14029 14033 13732 14242 14348
refl 11489
law 14350
subst 14028 11487 13732 14349 14351
subst 11494 13866 13733 14026 14352
subst 11494 13733 11512 13865 14353
subst 11494 11512 11490 13726 14354
+ 17 3890
* 763 10741
* 875 10836
+ 14357 14358
+ 14359 3616
= 14356 14360
imp 14361 89
all 14362
imp 14363 89
imp 14364 89
all 14365
imp 14366 89
* 763 877
* 875 1813
+ 14368 14369
+ 11427 369
* 875 10772
+ 14357 14372
= 14373 1
+ 132 11892
+ 132 14375
+ 132 14376
+ 132 14377
+ 132 14378
+ 132 14379
+ 117 14380
+ 117 14381
+ 117 14382
+ 17 14383
+ 17 14384
+ 17 14385
+ 17 14386
+ 17 14387
+ 17 14388
+ 11516 517
= 1 14390
= 14390 1
+ 11525 369
+ 11543 517
= 14394 1
+ 11524 369
+ 17 14396
+ 11542 517
+ 117 14398
= 14399 118
= 14398 1
+ 11523 369
+ 17 14402
+ 11541 517
+ 117 14404
= 14405 118
= 14404 1
+ 11522 369
+ 17 14408
+ 11540 517
+ 117 14410
= 14411 118
= 14410 1
+ 11521 369
+ 17 14414
+ 11539 517
+ 117 14416
= 14417 118
= 14416 1
+ 11520 369
+ 17 14420
+ 11538 517
+ 117 14422
= 14423 118
= 14422 1
+ 11505 369
+ 17 14426
+ 11537 517
+ 117 14428
= 14429 118
= 14428 1
+ 11504 369
+ 117 14432
+ 11536 517
+ 132 14434
= 14435 133
= 14434 1
+ 11503 369
+ 117 14438
+ 11535 517
+ 132 14440
= 14441 133
= 14440 1
+ 11502 369
+ 117 14444
+ 11534 517
+ 132 14446
= 14447 133
= 14446 1
+ 11501 369
+ 132 14450
+ 11533 517
+ 369 14452
= 14453 3470
= 14452 1
+ 11500 369
+ 132 14456
+ 11532 517
+ 369 14458
= 14459 3470
= 14458 1
+ 11499 369
+ 132 14462
+ 11531 517
+ 369 14464
= 14465 3470
= 14464 1
+ 11498 369
+ 132 14468
+ 11530 517
+ 369 14470
= 14471 3470
= 14470 1
+ 11497 369
+ 132 14474
+ 11529 517
+ 369 14476
= 14477 3470
= 14476 1
+ 11496 369
+ 132 14480
+ 11528 517
+ 369 14482
= 14483 3470
= 14482 1
+ 11495 369
+ 369 14486
+ 11527 517
+ 517 14488
= 14489 4536
spec 11696 369 11701
refl 14487
law 14492
subst 14490 14486 11496 14491 14493
spec 11710 369 11711
subst 14485 14487 11892 14494 14495
refl 14481
law 14497
subst 14484 14480 11892 14496 14498
spec 11720 369 11726
subst 14479 14481 14375 14499 14500
refl 14475
law 14502
subst 14478 14474 14375 14501 14503
spec 11735 369 11736
subst 14473 14475 14376 14504 14505
refl 14469
law 14507
subst 14472 14468 14376 14506 14508
spec 11745 369 11746
subst 14467 14469 14377 14509 14510
refl 14463
law 14512
subst 14466 14462 14377 14511 14513
spec 11755 369 11756
subst 14461 14463 14378 14514 14515
refl 14457
law 14517
subst 14460 14456 14378 14516 14518
spec 11765 369 11766
subst 14455 14457 14379 14519 14520
refl 14451
law 14522
subst 14454 14450 14379 14521 14523
spec 11775 369 11776
subst 14449 14451 14380 14524 14525
refl 14445
law 14527
subst 14448 14444 14380 14526 14528
spec 11785 369 11791
subst 14443 14445 14381 14529 14530
refl 14439
law 14532
subst 14442 14438 14381 14531 14533
spec 11799 369 11800
subst 14437 14439 14382 14534 14535
refl 14433
law 14537
subst 14436 14432 14382 14536 14538
spec 11808 369 11809
subst 14431 14433 14383 14539 14540
refl 14427
law 14542
subst 14430 14426 14383 14541 14543
spec 11817 369 11824
subst 14425 14427 14384 14544 14545
refl 14421
law 14547
subst 14424 14420 14384 14546 14548
spec 11832 369 11833
subst 14419 14421 14385 14549 14550
refl 14415
law 14552
subst 14418 14414 14385 14551 14553
spec 11841 369 11842
subst 14413 14415 14386 14554 14555
refl 14409
law 14557
subst 14412 14408 14386 14556 14558
spec 11850 369 11851
subst 14407 14409 14387 14559 14560
refl 14403
law 14562
subst 14406 14402 14387 14561 14563
spec 11859 369 11860
subst 14401 14403 14388 14564 14565
refl 14397
law 14567
subst 14400 14396 14388 14566 14568
spec 11868 369 11869
subst 14395 14397 14389 14569 14570
= 14390 4808
refl 14371
law 14573
subst 14572 11427 11525 13721 14574
subst 14392 14393 14389 14571 14575
subst 14391 14371 14389 14576 14574
+ 17 14062
+ 17 14578
+ 17 14579
+ 14380 14580
+ 517 11528
+ 369 14582
+ 369 14583
+ 369 14584
+ 369 14585
+ 369 14586
+ 369 14587
+ 117 14066
+ 117 14589
+ 117 14590
+ 14588 14591
= 14592 1
+ 117 14379
+ 117 14594
+ 117 14595
+ 17 14596
+ 17 14597
+ 17 14598
+ 17 14599
+ 17 14600
+ 17 14601
+ 132 14602
+ 132 14587
+ 132 14604
+ 132 14605
+ 117 14606
+ 117 14607
+ 117 14608
+ 117 14609
+ 117 14610
+ 117 14611
+ 369 14612
= 14613 1
+ 132 14601
+ 17 14615
+ 369 14611
+ 117 14617
= 14618 118
= 14617 1
+ 132 14600
+ 17 14621
+ 369 14610
+ 117 14623
= 14624 118
= 14623 1
+ 132 14599
+ 17 14627
+ 369 14609
+ 117 14629
= 14630 118
= 14629 1
+ 132 14598
+ 17 14633
+ 369 14608
+ 117 14635
= 14636 118
= 14635 1
+ 132 14597
+ 17 14639
+ 369 14607
+ 117 14641
= 14642 118
= 14641 1
+ 132 14596
+ 17 14645
+ 369 14606
+ 117 14647
= 14648 118
= 14647 1
+ 132 14595
+ 117 14651
+ 369 14605
+ 132 14653
= 14654 133
= 14653 1
+ 132 14594
+ 117 14657
+ 369 14604
+ 132 14659
= 14660 133
spec 11604 14379 11610
refl 14658
law 14663
subst 14661 14657 14381 14662 14664
spec 11604 14594 11610
subst 14656 14658 14382 14665 14666
refl 14652
law 14668
subst 14655 14651 14382 14667 14669
spec 11604 14595 11610
subst 14650 14652 14383 14670 14671
refl 14646
law 14673
subst 14649 14645 14383 14672 14674
spec 12681 14596 12682
subst 14644 14646 14384 14675 14676
refl 14640
law 14678
subst 14643 14639 14384 14677 14679
spec 12681 14597 12682
subst 14638 14640 14385 14680 14681
refl 14634
law 14683
subst 14637 14633 14385 14682 14684
spec 12681 14598 12682
subst 14632 14634 14386 14685 14686
refl 14628
law 14688
subst 14631 14627 14386 14687 14689
spec 12681 14599 12682
subst 14626 14628 14387 14690 14691
refl 14622
law 14693
subst 14625 14621 14387 14692 14694
spec 12681 14600 12682
subst 14620 14622 14388 14695 14696
refl 14616
law 14698
subst 14619 14615 14388 14697 14699
spec 12681 14601 12682
subst 14614 14616 14389 14700 14701
+ 14379 14580
+ 132 14703
+ 14587 14591
+ 369 14705
= 14706 3470
= 14705 1
+ 117 14378
+ 117 14709
+ 117 14710
+ 17 14711
+ 17 14712
+ 17 14713
+ 17 14714
+ 17 14715
+ 17 14716
+ 132 14717
+ 132 14586
+ 132 14719
+ 132 14720
+ 117 14721
+ 117 14722
+ 117 14723
+ 117 14724
+ 117 14725
+ 117 14726
+ 369 14727
= 14728 1
+ 132 14716
+ 17 14730
+ 369 14726
+ 117 14732
= 14733 118
= 14732 1
+ 132 14715
+ 17 14736
+ 369 14725
+ 117 14738
= 14739 118
= 14738 1
+ 132 14714
+ 17 14742
+ 369 14724
+ 117 14744
= 14745 118
= 14744 1
+ 132 14713
+ 17 14748
+ 369 14723
+ 117 14750
= 14751 118
= 14750 1
+ 132 14712
+ 17 14754
+ 369 14722
+ 117 14756
= 14757 118
= 14756 1
+ 132 14711
+ 17 14760
+ 369 14721
+ 117 14762
= 14763 118
= 14762 1
+ 132 14710
+ 117 14766
+ 369 14720
+ 132 14768
= 14769 133
= 14768 1
+ 132 14709
+ 117 14772
+ 369 14719
+ 132 14774
= 14775 133
spec 11604 14378 11610
refl 14773
law 14778
subst 14776 14772 14594 14777 14779
spec 11604 14709 11610
subst 14771 14773 14595 14780 14781
refl 14767
law 14783
subst 14770 14766 14595 14782 14784
spec 11604 14710 11610
subst 14765 14767 14596 14785 14786
refl 14761
law 14788
subst 14764 14760 14596 14787 14789
spec 12681 14711 12682
subst 14759 14761 14597 14790 14791
refl 14755
law 14793
subst 14758 14754 14597 14792 14794
spec 12681 14712 12682
subst 14753 14755 14598 14795 14796
refl 14749
law 14798
subst 14752 14748 14598 14797 14799
spec 12681 14713 12682
subst 14747 14749 14599 14800 14801
refl 14743
law 14803
subst 14746 14742 14599 14802 14804
spec 12681 14714 12682
subst 14741 14743 14600 14805 14806
refl 14737
law 14808
subst 14740 14736 14600 14807 14809
spec 12681 14715 12682
subst 14735 14737 14601 14810 14811
refl 14731
law 14813
subst 14734 14730 14601 14812 14814
spec 12681 14716 12682
subst 14729 14731 14602 14815 14816
+ 14378 14580
+ 132 14818
+ 14586 14591
+ 369 14820
= 14821 3470
= 14820 1
+ 117 14377
+ 117 14824
+ 117 14825
+ 17 14826
+ 17 14827
+ 17 14828
+ 17 14829
+ 17 14830
+ 17 14831
+ 132 14832
+ 132 14585
+ 132 14834
+ 132 14835
+ 117 14836
+ 117 14837
+ 117 14838
+ 117 14839
+ 117 14840
+ 117 14841
+ 369 14842
= 14843 1
+ 132 14831
+ 17 14845
+ 369 14841
+ 117 14847
= 14848 118
= 14847 1
+ 132 14830
+ 17 14851
+ 369 14840
+ 117 14853
= 14854 118
= 14853 1
+ 132 14829
+ 17 14857
+ 369 14839
+ 117 14859
= 14860 118
= 14859 1
+ 132 14828
+ 17 14863
+ 369 14838
+ 117 14865
= 14866 118
= 14865 1
+ 132 14827
+ 17 14869
+ 369 14837
+ 117 14871
= 14872 118
= 14871 1
+ 132 14826
+ 17 14875
+ 369 14836
+ 117 14877
= 14878 118
= 14877 1
+ 132 14825
+ 117 14881
+ 369 14835
+ 132 14883
= 14884 133
= 14883 1
+ 132 14824
+ 117 14887
+ 369 14834
+ 132 14889
= 14890 133
spec 11604 14377 11610
refl 14888
law 14893
subst 14891 14887 14709 14892 14894
spec 11604 14824 11610
subst 14886 14888 14710 14895 14896
refl 14882
law 14898
subst 14885 14881 14710 14897 14899
spec 11604 14825 11610
subst 14880 14882 14711 14900 14901
refl 14876
law 14903
subst 14879 14875 14711 14902 14904
spec 12681 14826 12682
subst 14874 14876 14712 14905 14906
refl 14870
law 14908
subst 14873 14869 14712 14907 14909
spec 12681 14827 12682
subst 14868 14870 14713 14910 14911
refl 14864
law 14913
subst 14867 14863 14713 14912 14914
spec 12681 14828 12682
subst 14862 14864 14714 14915 14916
refl 14858
law 14918
subst 14861 14857 14714 14917 14919
spec 12681 14829 12682
subst 14856 14858 14715 14920 14921
refl 14852
law 14923
subst 14855 14851 14715 14922 14924
spec 12681 14830 12682
subst 14850 14852 14716 14925 14926
refl 14846
law 14928
subst 14849 14845 14716 14927 14929
spec 12681 14831 12682
subst 14844 14846 14717 14930 14931
+ 14377 14580
+ 132 14933
+ 14585 14591
+ 369 14935
= 14936 3470
= 14935 1
+ 117 14376
+ 117 14939
+ 117 14940
+ 17 14941
+ 17 14942
+ 17 14943
+ 17 14944
+ 17 14945
+ 17 14946
+ 132 14947
+ 132 14584
+ 132 14949
+ 132 14950
+ 117 14951
+ 117 14952
+ 117 14953
+ 117 14954
+ 117 14955
+ 117 14956
+ 369 14957
= 14958 1
+ 132 14946
+ 17 14960
+ 369 14956
+ 117 14962
= 14963 118
= 14962 1
+ 132 14945
+ 17 14966
+ 369 14955
+ 117 14968
= 14969 118
= 14968 1
+ 132 14944
+ 17 14972
+ 369 14954
+ 117 14974
= 14975 118
= 14974 1
+ 132 14943
+ 17 14978
+ 369 14953
+ 117 14980
= 14981 118
= 14980 1
+ 132 14942
+ 17 14984
+ 369 14952
+ 117 14986
= 14987 118
= 14986 1
+ 132 14941
+ 17 14990
+ 369 14951
+ 117 14992
= 14993 118
= 14992 1
+ 132 14940
+ 117 14996
+ 369 14950
+ 132 14998
= 14999 133
= 14998 1
+ 132 14939
+ 117 15002
+ 369 14949
+ 132 15004
= 15005 133
spec 11604 14376 11610
refl 15003
law 15008
subst 15006 15002 14824 15007 15009
spec 11604 14939 11610
subst 15001 15003 14825 15010 15011
refl 14997
law 15013
subst 15000 14996 14825 15012 15014
spec 11604 14940 11610
subst 14995 14997 14826 15015 15016
refl 14991
law 15018
subst 14994 14990 14826 15017 15019
spec 12681 14941 12682
subst 14989 14991 14827 15020 15021
refl 14985
law 15023
subst 14988 14984 14827 15022 15024
spec 12681 14942 12682
subst 14983 14985 14828 15025 15026
refl 14979
law 15028
subst 14982 14978 14828 15027 15029
spec 12681 14943 12682
subst 14977 14979 14829 15030 15031
refl 14973
law 15033
subst 14976 14972 14829 15032 15034
spec 12681 14944 12682
subst 14971 14973 14830 15035 15036
refl 14967
law 15038
subst 14970 14966 14830 15037 15039
spec 12681 14945 12682
subst 14965 14967 14831 15040 15041
refl 14961
law 15043
subst 14964 14960 14831 15042 15044
spec 12681 14946 12682
subst 14959 14961 14832 15045 15046
+ 14376 14580
+ 132 15048
+ 14584 14591
+ 369 15050
= 15051 3470
= 15050 1
+ 117 14375
+ 117 15054
+ 117 15055
+ 17 15056
+ 17 15057
+ 17 15058
+ 17 15059
+ 17 15060
+ 17 15061
+ 132 15062
+ 132 14583
+ 132 15064
+ 132 15065
+ 117 15066
+ 117 15067
+ 117 15068
+ 117 15069
+ 117 15070
+ 117 15071
+ 369 15072
= 15073 1
+ 132 15061
+ 17 15075
+ 369 15071
+ 117 15077
= 15078 118
= 15077 1
+ 132 15060
+ 17 15081
+ 369 15070
+ 117 15083
= 15084 118
= 15083 1
+ 132 15059
+ 17 15087
+ 369 15069
+ 117 15089
= 15090 118
= 15089 1
+ 132 15058
+ 17 15093
+ 369 15068
+ 117 15095
= 15096 118
= 15095 1
+ 132 15057
+ 17 15099
+ 369 15067
+ 117 15101
= 15102 118
= 15101 1
+ 132 15056
+ 17 15105
+ 369 15066
+ 117 15107
= 15108 118
= 15107 1
+ 132 15055
+ 117 15111
+ 369 15065
+ 132 15113
= 15114 133
= 15113 1
+ 132 15054
+ 117 15117
+ 369 15064
+ 132 15119
= 15120 133
spec 11604 14375 11610
refl 15118
law 15123
subst 15121 15117 14939 15122 15124
spec 11604 15054 11610
subst 15116 15118 14940 15125 15126
refl 15112
law 15128
subst 15115 15111 14940 15127 15129
spec 11604 15055 11610
subst 15110 15112 14941 15130 15131
refl 15106
law 15133
subst 15109 15105 14941 15132 15134
spec 12681 15056 12682
subst 15104 15106 14942 15135 15136
refl 15100
law 15138
subst 15103 15099 14942 15137 15139
spec 12681 15057 12682
subst 15098 15100 14943 15140 15141
refl 15094
law 15143
subst 15097 15093 14943 15142 15144
spec 12681 15058 12682
subst 15092 15094 14944 15145 15146
refl 15088
law 15148
subst 15091 15087 14944 15147 15149
spec 12681 15059 12682
subst 15086 15088 14945 15150 15151
refl 15082
law 15153
subst 15085 15081 14945 15152 15154
spec 12681 15060 12682
subst 15080 15082 14946 15155 15156
refl 15076
law 15158
subst 15079 15075 14946 15157 15159
spec 12681 15061 12682
subst 15074 15076 14947 15160 15161
+ 14375 14580
+ 132 15163
+ 14583 14591
+ 369 15165
= 15166 3470
= 15165 1
+ 17 12724
+ 17 15169
+ 17 15170
+ 17 15171
+ 17 15172
+ 17 15173
+ 132 15174
+ 132 14582
+ 132 15176
+ 132 15177
+ 117 15178
+ 117 15179
+ 117 15180
+ 117 15181
+ 117 15182
+ 117 15183
+ 369 15184
= 15185 1
+ 132 15173
+ 17 15187
+ 369 15183
+ 117 15189
= 15190 118
= 15189 1
+ 132 15172
+ 17 15193
+ 369 15182
+ 117 15195
= 15196 118
= 15195 1
+ 132 15171
+ 17 15199
+ 369 15181
+ 117 15201
= 15202 118
= 15201 1
+ 132 15170
+ 17 15205
+ 369 15180
+ 117 15207
= 15208 118
= 15207 1
+ 132 15169
+ 17 15211
+ 369 15179
+ 117 15213
= 15214 118
= 15213 1
+ 132 12724
+ 17 15217
+ 369 15178
+ 117 15219
= 15220 118
= 15219 1
+ 132 12723
+ 117 15223
+ 369 15177
+ 132 15225
= 15226 133
= 15225 1
+ 132 12722
+ 117 15229
+ 369 15176
+ 132 15231
= 15232 133
spec 11604 11892 11610
refl 15230
law 15235
subst 15233 15229 15054 15234 15236
spec 11604 12722 11610
subst 15228 15230 15055 15237 15238
refl 15224
law 15240
subst 15227 15223 15055 15239 15241
spec 11604 12723 11610
subst 15222 15224 15056 15242 15243
refl 15218
law 15245
subst 15221 15217 15056 15244 15246
spec 12681 12724 12682
subst 15216 15218 15057 15247 15248
refl 15212
law 15250
subst 15215 15211 15057 15249 15251
spec 12681 15169 12682
subst 15210 15212 15058 15252 15253
refl 15206
law 15255
subst 15209 15205 15058 15254 15256
spec 12681 15170 12682
subst 15204 15206 15059 15257 15258
refl 15200
law 15260
subst 15203 15199 15059 15259 15261
spec 12681 15171 12682
subst 15198 15200 15060 15262 15263
refl 15194
law 15265
subst 15197 15193 15060 15264 15266
spec 12681 15172 12682
subst 15192 15194 15061 15267 15268
refl 15188
law 15270
subst 15191 15187 15061 15269 15271
spec 12681 15173 12682
subst 15186 15188 15062 15272 15273
+ 11892 14580
+ 132 15275
+ 14582 14591
+ 369 15277
= 15278 3470
= 15277 1
+ 17 11876
+ 17 15281
+ 17 15282
+ 17 15283
+ 17 15284
+ 17 15285
+ 369 15286
+ 117 11891
+ 117 15288
+ 117 15289
+ 117 15290
+ 117 15291
+ 117 15292
+ 517 15293
= 15294 1
+ 369 15285
+ 17 15296
+ 517 15292
+ 117 15298
= 15299 118
= 15298 1
+ 369 15284
+ 17 15302
+ 517 15291
+ 117 15304
= 15305 118
= 15304 1
+ 369 15283
+ 17 15308
+ 517 15290
+ 117 15310
= 15311 118
= 15310 1
+ 369 15282
+ 17 15314
+ 517 15289
+ 117 15316
= 15317 118
= 15316 1
+ 369 15281
+ 17 15320
+ 517 15288
+ 117 15322
= 15323 118
= 15322 1
+ 17 12817
+ 517 11891
+ 117 15327
= 15328 118
= 15327 1
+ 517 11890
+ 132 15331
= 15332 133
= 15331 1
+ 517 11889
+ 132 15335
= 15336 133
spec 11667 11496 11673
refl 12830
law 15339
subst 15337 12829 12722 15338 15340
spec 11667 11654 11673
subst 15334 12830 12723 15341 15342
refl 12824
law 15344
subst 15333 12823 12723 15343 15345
spec 11667 11875 11673
subst 15330 12824 12724 15346 15347
refl 15326
law 15349
subst 15329 12817 12724 15348 15350
spec 12266 11876 12267
subst 15325 15326 15169 15351 15352
refl 15321
law 15354
subst 15324 15320 15169 15353 15355
spec 12266 15281 12267
subst 15319 15321 15170 15356 15357
refl 15315
law 15359
subst 15318 15314 15170 15358 15360
spec 12266 15282 12267
subst 15313 15315 15171 15361 15362
refl 15309
law 15364
subst 15312 15308 15171 15363 15365
spec 12266 15283 12267
subst 15307 15309 15172 15366 15367
refl 15303
law 15369
subst 15306 15302 15172 15368 15370
spec 12266 15284 12267
subst 15301 15303 15173 15371 15372
refl 15297
law 15374
subst 15300 15296 15173 15373 15375
spec 12266 15285 12267
subst 15295 15297 15174 15376 15377
+ 11496 14580
+ 369 15379
+ 11528 14591
+ 517 15381
= 15382 4536
= 15381 1
+ 17 12872
+ 17 15385
+ 17 15386
+ 17 15387
+ 17 15388
+ 17 15389
+ 369 15390
+ 117 13544
+ 117 15392
+ 117 15393
+ 117 15394
+ 117 15395
+ 117 15396
+ 517 15397
= 15398 1
+ 369 15389
+ 17 15400
+ 517 15396
+ 117 15402
= 15403 118
= 15402 1
+ 369 15388
+ 17 15406
+ 517 15395
+ 117 15408
= 15409 118
= 15408 1
+ 369 15387
+ 17 15412
+ 517 15394
+ 117 15414
= 15415 118
= 15414 1
+ 369 15386
+ 17 15418
+ 517 15393
+ 117 15420
= 15421 118
= 15420 1
+ 369 15385
+ 17 15424
+ 517 15392
+ 117 15426
= 15427 118
= 15426 1
+ 17 12892
+ 117 13545
= 15431 118
refl 15430
law 15433
subst 15432 12892 11876 13563 15434
spec 12266 12872 12267
subst 15429 15430 15281 15435 15436
refl 15425
law 15438
subst 15428 15424 15281 15437 15439
spec 12266 15385 12267
subst 15423 15425 15282 15440 15441
refl 15419
law 15443
subst 15422 15418 15282 15442 15444
spec 12266 15386 12267
subst 15417 15419 15283 15445 15446
refl 15413
law 15448
subst 15416 15412 15283 15447 15449
spec 12266 15387 12267
subst 15411 15413 15284 15450 15451
refl 15407
law 15453
subst 15410 15406 15284 15452 15454
spec 12266 15388 12267
subst 15405 15407 15285 15455 15456
refl 15401
law 15458
subst 15404 15400 15285 15457 15459
spec 12266 15389 12267
subst 15399 15401 15286 15460 15461
+ 11495 14580
+ 369 15463
+ 11527 14591
+ 517 15465
= 15466 4536
= 15465 1
+ 17 12945
+ 17 15469
+ 17 15470
+ 17 15471
+ 17 15472
+ 17 15473
+ 369 15474
+ 117 13572
+ 117 15476
+ 117 15477
+ 117 15478
+ 117 15479
+ 117 15480
+ 517 15481
= 15482 1
+ 369 15473
+ 17 15484
+ 517 15480
+ 117 15486
= 15487 118
= 15486 1
+ 369 15472
+ 17 15490
+ 517 15479
+ 117 15492
= 15493 118
= 15492 1
+ 369 15471
+ 17 15496
+ 517 15478
+ 117 15498
= 15499 118
= 15498 1
+ 369 15470
+ 17 15502
+ 517 15477
+ 117 15504
= 15505 118
= 15504 1
+ 369 15469
+ 17 15508
+ 517 15476
+ 117 15510
= 15511 118
= 15510 1
+ 17 12965
+ 117 13573
= 15515 118
refl 15514
law 15517
subst 15516 12965 12872 13591 15518
spec 12266 12945 12267
subst 15513 15514 15385 15519 15520
refl 15509
law 15522
subst 15512 15508 15385 15521 15523
spec 12266 15469 12267
subst 15507 15509 15386 15524 15525
refl 15503
law 15527
subst 15506 15502 15386 15526 15528
spec 12266 15470 12267
subst 15501 15503 15387 15529 15530
refl 15497
law 15532
subst 15500 15496 15387 15531 15533
spec 12266 15471 12267
subst 15495 15497 15388 15534 15535
refl 15491
law 15537
subst 15494 15490 15388 15536 15538
spec 12266 15472 12267
subst 15489 15491 15389 15539 15540
refl 15485
law 15542
subst 15488 15484 15389 15541 15543
spec 12266 15473 12267
subst 15483 15485 15390 15544 15545
+ 369 14580
+ 369 15547
+ 517 14591
+ 517 15549
= 15550 4536
= 15549 1
+ 369 14579
+ 17 15553
+ 517 14590
+ 117 15555
= 15556 118
= 15555 1
+ 369 14578
+ 17 15559
+ 517 14589
+ 117 15561
= 15562 118
= 15561 1
+ 369 14062
+ 17 15565
+ 517 14066
+ 117 15567
= 15568 118
= 15567 1
+ 369 14061
+ 17 15571
+ 517 14065
+ 117 15573
= 15574 118
= 15573 1
+ 369 14060
+ 17 15577
+ 517 14064
+ 117 15579
= 15580 118
= 15579 1
+ 17 13025
+ 117 13593
= 15584 118
refl 15583
law 15586
subst 15585 13025 12945 13612 15587
spec 12266 12629 12267
subst 15582 15583 15469 15588 15589
refl 15578
law 15591
subst 15581 15577 15469 15590 15592
spec 12266 14060 12267
subst 15576 15578 15470 15593 15594
refl 15572
law 15596
subst 15575 15571 15470 15595 15597
spec 12266 14061 12267
subst 15570 15572 15471 15598 15599
refl 15566
law 15601
subst 15569 15565 15471 15600 15602
spec 12266 14062 12267
subst 15564 15566 15472 15603 15604
refl 15560
law 15606
subst 15563 15559 15472 15605 15607
spec 12266 14578 12267
subst 15558 15560 15473 15608 15609
refl 15554
law 15611
subst 15557 15553 15473 15610 15612
spec 12266 14579 12267
subst 15552 15554 15474 15613 15614
refl 15548
law 15616
subst 15551 15547 15474 15615 15617
spec 11696 14580 11701
subst 15468 15548 15475 15618 15619
subst 15468 15475 15390 15546 15620
refl 15464
law 15622
subst 15467 15463 15390 15621 15623
spec 11710 14580 11711
subst 15384 15464 15391 15624 15625
subst 15384 15391 15286 15462 15626
refl 15380
law 15628
subst 15383 15379 15286 15627 15629
+ 14582 1
+ 517 11708
= 15631 15632
spec 11699 11496 11700
spec 15633 14580 15634
subst 15280 15380 15287 15630 15635
subst 15280 15287 15174 15378 15636
refl 15276
law 15638
subst 15279 15275 15174 15637 15639
+ 14583 1
+ 369 15631
= 15641 15642
spec 11724 11892 11725
spec 15643 14580 15644
subst 15168 15276 15175 15640 15645
subst 15168 15175 15062 15274 15646
refl 15164
law 15648
subst 15167 15163 15062 15647 15649
+ 14584 1
+ 369 15641
= 15651 15652
spec 11724 14375 11725
spec 15653 14580 15654
subst 15053 15164 15063 15650 15655
subst 15053 15063 14947 15162 15656
refl 15049
law 15658
subst 15052 15048 14947 15657 15659
+ 14585 1
+ 369 15651
= 15661 15662
spec 11724 14376 11725
spec 15663 14580 15664
subst 14938 15049 14948 15660 15665
subst 14938 14948 14832 15047 15666
refl 14934
law 15668
subst 14937 14933 14832 15667 15669
+ 14586 1
+ 369 15661
= 15671 15672
spec 11724 14377 11725
spec 15673 14580 15674
subst 14823 14934 14833 15670 15675
subst 14823 14833 14717 14932 15676
refl 14819
law 15678
subst 14822 14818 14717 15677 15679
+ 14587 1
+ 369 15671
= 15681 15682
spec 11724 14378 11725
spec 15683 14580 15684
subst 14708 14819 14718 15680 15685
subst 14708 14718 14602 14817 15686
refl 14704
law 15688
subst 14707 14703 14602 15687 15689
+ 14588 1
+ 369 15681
= 15691 15692
spec 11724 14379 11725
spec 15693 14580 15694
subst 14593 14704 14603 15690 15695
subst 14593 14603 14389 14702 15696
+ 14380 14369
+ 14588 14372
= 15699 15691
= 14372 1
* 13122 14250
* 13122 14254
= 15703 1
+ 17 14032
+ 14250 15705
+ 117 14036
+ 14254 15707
= 15708 1
+ 2333 15705
+ 17 15710
+ 14253 15707
+ 117 15712
= 15713 118
= 15712 1
+ 117 15705
+ 17 15716
+ 132 15707
+ 117 15718
= 15719 118
= 15718 1
+ 17 14091
+ 117 14093
= 15723 118
refl 15722
law 15725
subst 15724 14091 14062 14118 15726
spec 11949 14032 11954
subst 15721 15722 14578 15727 15728
refl 15717
law 15730
subst 15720 15716 14578 15729 15731
+ 14253 1
= 15733 11948
spec 11822 117 11823
spec 15734 15705 15735
subst 15715 15717 14579 15732 15736
refl 15711
law 15738
subst 15714 15710 14579 15737 15739
+ 14254 1
+ 117 15733
= 15741 15742
spec 11822 2333 11823
spec 15743 15705 15744
subst 15709 15711 14580 15740 15745
* 51 14250
* 13121 14250
+ 15747 15748
* 51 14254
* 13121 14254
+ 15750 15751
= 15752 1
+ 14250 15748
+ 14254 15751
= 15755 15741
= 15751 1
+ 14250 14250
+ 14254 14254
= 15759 1
+ 2333 14250
+ 17 15761
+ 14253 14254
+ 117 15763
= 15764 118
= 15763 1
spec 15734 14250 15735
subst 15766 14259 14032 14277 15767
refl 15762
law 15769
subst 15765 15761 14032 15768 15770
spec 15743 14250 15744
subst 15760 15762 15705 15771 15772
+ 15747 15747
+ 15750 15750
= 15775 1
+ 14250 15747
+ 14254 15750
= 15778 15741
= 15750 1
* 51 2333
+ 13129 15781
* 51 14253
+ 765 15783
= 15784 1
+ 17 15781
+ 117 15783
= 15787 118
= 15783 1
+ 13129 765
+ 765 13422
= 15791 1
+ 17 765
+ 117 13422
= 15794 118
refl 15793
law 15796
subst 15795 765 117 13635 15797
= 15791 13639
refl 15790
law 15800
subst 15799 13129 17 13172 15801
subst 15792 15793 2333 15798 15802
spec 14205 117 14206
subst 15789 15790 2333 15803 15804
refl 15786
law 15806
subst 15788 15781 2333 15805 15807
+ 1 15783
= 15784 15809
refl 15782
law 15811
subst 15810 13129 17 13172 15812
subst 15785 15786 14250 15808 15813
spec 14205 2333 14206
subst 15780 15782 14250 15814 15815
refl 15777
law 15817
subst 15779 15747 14250 15816 15818
+ 1 15750
= 15775 15820
refl 15774
law 15822
subst 15821 15747 14250 15816 15823
subst 15776 15777 15758 15819 15824
spec 13184 14250 13190
subst 15757 15774 15758 15825 15826
subst 15757 15758 15705 15773 15827
refl 15754
law 15829
subst 15756 15748 15705 15828 15830
+ 1 15751
= 15752 15832
refl 15749
law 15834
subst 15833 15747 14250 15816 15835
subst 15753 15754 15706 15831 15836
spec 13204 14250 13205
subst 15704 15749 15706 15837 15838
subst 15704 15706 14580 15746 15839
* 13122 1813
* 13122 10772
= 15842 13202
= 10772 1
= 10772 133
= 1800 1
= 1800 13253
refl 1812
law 15848
subst 15847 763 13121 13388 15849
subst 15846 13157 12622 13192 15850
refl 1813
law 15852
subst 15845 1812 12622 15851 15853
subst 15844 14286 14250 14303 15854
refl 15841
law 15856
subst 15843 1813 14250 15855 15857
* 1 10772
= 14372 15859
refl 14369
law 15861
subst 15860 875 13122 13393 15862
subst 15701 15841 15702 15858 15863
subst 15701 15702 14580 15840 15864
refl 15698
law 15866
subst 15700 14369 14580 15865 15867
+ 1 14372
= 14373 15869
= 14357 1
* 13121 12141
* 13121 12154
= 15873 1
+ 12141 12141
+ 12154 12154
= 15876 1
+ 12140 12141
+ 132 15878
+ 12153 12154
+ 369 15880
= 15881 3470
= 15880 1
+ 12139 12141
+ 132 15884
+ 12152 12154
+ 369 15886
= 15887 3470
= 15886 1
+ 11495 12141
+ 132 15890
+ 11527 12154
+ 369 15892
= 15893 3470
= 15892 1
+ 369 11499
+ 517 11531
= 15897 1
+ 369 11498
+ 132 15899
+ 517 11530
+ 369 15901
= 15902 3470
= 15901 1
+ 369 11497
+ 132 15905
+ 517 11529
+ 369 15907
= 15908 3470
spec 12233 11496 12234
refl 15906
law 15911
subst 15909 15905 14375 15910 15912
spec 12233 11497 12234
subst 15904 15906 14376 15913 15914
refl 15900
law 15916
subst 15903 15899 14376 15915 15917
spec 12233 11498 12234
subst 15898 15900 14377 15918 15919
+ 369 12214
+ 517 12216
= 15922 4536
refl 15921
law 15924
subst 15923 12214 11499 12245 15925
spec 11696 12141 11701
subst 15895 15921 15896 15926 15927
subst 15895 15896 14377 15920 15928
refl 15891
law 15930
subst 15894 15890 14377 15929 15931
+ 12152 1
+ 369 11694
= 15933 15934
spec 11724 11495 11725
spec 15935 12141 15936
subst 15889 15891 14378 15932 15937
refl 15885
law 15939
subst 15888 15884 14378 15938 15940
+ 12153 1
+ 369 15933
= 15942 15943
spec 11724 12139 11725
spec 15944 12141 15945
subst 15883 15885 14379 15941 15946
refl 15879
law 15948
subst 15882 15878 14379 15947 15949
+ 12154 1
+ 369 15942
= 15951 15952
spec 11724 12140 11725
spec 15953 12141 15954
subst 15877 15879 14380 15950 15955
* 51 12141
+ 15957 15957
* 51 12154
+ 15959 15959
= 15960 1
+ 12141 15957
+ 12154 15959
= 15963 15951
= 15959 1
* 51 12140
+ 13422 15966
* 51 12153
+ 13425 15968
= 15969 1
+ 132 15966
+ 369 15968
= 15972 3470
= 15968 1
* 51 12139
+ 13422 15975
* 51 12152
+ 13425 15977
= 15978 1
+ 132 15975
+ 369 15977
= 15981 3470
= 15977 1
* 51 11495
+ 13422 15984
* 51 11527
+ 13425 15986
= 15987 1
+ 132 15984
+ 369 15986
= 15990 3470
= 15986 1
* 51 4536
+ 13672 55
= 15993 15994
spec 13959 369 13960
spec 15995 369 15996
subst 15992 13461 11495 13692 15997
refl 15989
law 15999
subst 15991 15984 11495 15998 16000
+ 1 15986
= 15987 16002
refl 15985
law 16004
subst 16003 13422 132 13466 16005
subst 15988 15989 12139 16001 16006
spec 13955 11495 13961
subst 15983 15985 12139 16007 16008
refl 15980
law 16010
subst 15982 15975 12139 16009 16011
+ 1 15977
= 15978 16013
refl 15976
law 16015
subst 16014 13422 132 13466 16016
subst 15979 15980 12140 16012 16017
spec 13955 12139 13961
subst 15974 15976 12140 16018 16019
refl 15971
law 16021
subst 15973 15966 12140 16020 16022
+ 1 15968
= 15969 16024
refl 15967
law 16026
subst 16025 13422 132 13466 16027
subst 15970 15971 12141 16023 16028
spec 13955 12140 13961
subst 15965 15967 12141 16029 16030
refl 15962
law 16032
subst 15964 15957 12141 16031 16033
+ 1 15959
= 15960 16035
refl 15958
law 16037
subst 16036 15957 12141 16031 16038
subst 15961 15962 15875 16034 16039
spec 13184 12141 13190
subst 15874 15958 15875 16040 16041
subst 15874 15875 14380 15956 16042
* 13121 877
* 13121 10741
= 16045 13182
= 10741 1
+ 11495 11878
+ 11527 11496
= 16049 1
+ 369 12503
+ 517 12505
= 16052 4536
refl 16051
law 16054
subst 16053 12503 12303 12530 16055
spec 11696 11878 11701
subst 16050 16051 12376 16056 16057
subst 16050 12376 12141 12403 16058
+ 11495 876
+ 11527 10740
= 16061 11694
= 10740 1
= 10740 13522
refl 876
law 16065
subst 16064 875 13122 13393 16066
subst 16063 13442 11878 13488 16067
refl 16060
law 16069
subst 16062 876 11878 16068 16070
+ 1 10740
= 10741 16072
= 2465 1
= 2465 13706
refl 874
law 16076
subst 16075 763 13121 13388 16077
subst 16074 13453 11495 13694 16078
refl 877
law 16080
subst 16073 874 11495 16079 16081
subst 16047 16060 16048 16071 16082
subst 16047 16048 12141 16059 16083
refl 16044
law 16085
subst 16046 877 12141 16084 16086
* 1 10741
= 14357 16088
refl 14368
law 16090
subst 16089 763 13121 13388 16091
subst 15871 16044 15872 16087 16092
subst 15871 15872 14380 16043 16093
refl 14370
law 16095
subst 15870 14368 14380 16094 16096
subst 14374 15698 14581 15868 16097
subst 14374 14581 14389 15697 16098
subst 14374 14389 14371 14577 16099
+ 11488 2454
* 875 2466
+ 16102 2456
= 16101 16103
imp 16104 89
all 16105
imp 16106 89
imp 16107 89
all 16108
imp 16109 89
* 763 2453
+ 16111 2454
+ 14368 2456
= 16112 16113
imp 16114 89
all 16115
imp 16116 89
imp 16117 89
all 16118
imp 16119 89
* 763 10827
+ 16121 3890
+ 14357 3616
= 16122 16123
imp 16124 89
all 16125
imp 16126 89
imp 16127 89
all 16128
imp 16129 89
+ 11492 3890
= 16131 11358
imp 16132 89
all 16133
imp 16134 89
imp 16135 89
all 16136
imp 16137 89
+ 16121 11492
+ 16139 3890
+ 14357 17
+ 16141 3616
= 16140 16142
imp 16143 89
all 16144
imp 16145 89
imp 16146 89
all 16147
imp 16148 89
imp 16138 16149
imp 16130 16150
* 763 10899
+ 16152 3986
+ 16111 4216
= 16153 16154
imp 16155 89
all 16156
imp 16157 89
imp 16158 89
all 16159
imp 16160 89
+ 16152 117
+ 16162 3986
+ 16111 17
+ 16164 4216
= 16163 16165
imp 16166 89
all 16167
imp 16168 89
imp 16169 89
all 16170
imp 16171 89
imp 11377 16172
imp 16161 16173
all 16174
* 875 728
+ 10946 16176
* 763 16177
+ 16178 1126
= 16179 8920
imp 16180 89
all 16181
imp 16182 89
imp 16183 89
all 16184
imp 16185 89
+ 117 1126
= 16187 1138
imp 16188 89
all 16189
imp 16190 89
imp 16191 89
all 16192
imp 16193 89
+ 16178 117
+ 16195 1126
+ 138 1128
= 16196 16197
imp 16198 89
all 16199
imp 16200 89
imp 16201 89
all 16202
imp 16203 89
imp 16194 16204
imp 16186 16205
all 16206
all 16207
+ 369 9046
= 16209 9057
imp 16210 89
all 16211
imp 16212 89
imp 16213 89
all 16214
imp 16215 89
+ 117 9046
+ 17 4506
= 16217 16218
imp 16219 89
all 16220
imp 16221 89
imp 16222 89
all 16223
imp 16224 89
+ 2548 9046
+ 138 4506
= 16226 16227
imp 16228 89
all 16229
imp 16230 89
imp 16231 89
all 16232
imp 16233 89
imp 16225 16234
imp 16216 16235
all 16236
all 16237
all 16238
spec 2563 517 3027
spec 16239 14368 16240
spec 16208 11487 16241
spec 16175 14369 16242
spec 16151 11488 16243
+ 877 2456
= 2455 16245
imp 16246 89
all 16247
imp 16248 89
imp 16249 89
all 16250
imp 16251 89
+ 763 2454
+ 763 2456
= 16253 16254
imp 16255 89
all 16256
imp 16257 89
imp 16258 89
all 16259
imp 16260 89
+ 763 3890
+ 763 3616
= 16262 16263
imp 16264 89
all 16265
imp 16266 89
imp 16267 89
all 16268
imp 16269 89
+ 10827 3890
= 16271 11358
imp 16272 89
all 16273
imp 16274 89
imp 16275 89
all 16276
imp 16277 89
+ 1812 3616
= 16122 16279
imp 16280 89
all 16281
imp 16282 89
imp 16283 89
all 16284
imp 16285 89
imp 16278 16286
imp 16270 16287
+ 763 3986
+ 763 4216
= 16289 16290
imp 16291 89
all 16292
imp 16293 89
imp 16294 89
all 16295
imp 16296 89
+ 1800 3986
+ 1812 4216
= 16298 16299
imp 16300 89
all 16301
imp 16302 89
imp 16303 89
all 16304
imp 16305 89
imp 11377 16306
imp 16297 16307
all 16308
+ 763 1126
= 16310 8920
imp 16311 89
all 16312
imp 16313 89
imp 16314 89
all 16315
imp 16316 89
+ 1800 1126
+ 151 1128
= 16318 16319
imp 16320 89
all 16321
imp 16322 89
imp 16323 89
all 16324
imp 16325 89
imp 16194 16326
imp 16317 16327
all 16328
all 16329
+ 2595 9046
+ 151 4506
= 16331 16332
imp 16333 89
all 16334
imp 16335 89
imp 16336 89
all 16337
imp 16338 89
imp 16225 16339
imp 16216 16340
all 16341
all 16342
all 16343
spec 2610 517 3027
spec 16344 763 16345
spec 16330 763 16346
spec 16309 877 16347
spec 16288 1802 16348
= 14356 11358
imp 16350 89
all 16351
imp 16352 89
imp 16353 89
all 16354
imp 16355 89
spec 2620 517 3027
spec 16356 763 16357
mp 16261 16349 16358
+ 117 2454
= 16360 16245
imp 16361 89
all 16362
imp 16363 89
imp 16364 89
all 16365
imp 16366 89
+ 132 3616
= 16271 16368
imp 16369 89
all 16370
imp 16371 89
imp 16372 89
all 16373
imp 16374 89
+ 132 3890
= 16376 11358
imp 16377 89
all 16378
imp 16379 89
imp 16380 89
all 16381
imp 16382 89
imp 16383 16278
imp 16375 16384
+ 10899 3986
= 16386 11439
imp 16387 89
all 16388
imp 16389 89
imp 16390 89
all 16391
imp 16392 89
= 16386 11370
imp 16394 89
all 16395
imp 16396 89
imp 16397 89
all 16398
imp 16399 89
imp 11377 16400
imp 16393 16401
all 16402
= 11458 1138
imp 16404 89
all 16405
imp 16406 89
imp 16407 89
all 16408
imp 16409 89
imp 16194 16410
imp 11465 16411
all 16412
all 16413
spec 2427 517 3027
spec 16414 877 16415
spec 16403 5 16416
spec 16385 1802 16417
mp 2486 3027 3027
intro 16419
intro 16420
mp 2496 3027 16421
intro 16422
dne 16423
mp 2486 16418 16424
+ 10741 3890
= 16426 11358
imp 16427 89
all 16428
imp 16429 89
imp 16430 89
all 16431
imp 16432 89
+ 10741 3616
= 14356 16434
imp 16435 89
all 16436
imp 16437 89
imp 16438 89
all 16439
imp 16440 89
imp 16433 16441
+ 17 3986
= 16443 11439
imp 16444 89
all 16445
imp 16446 89
imp 16447 89
all 16448
imp 16449 89
imp 11377 16450
all 16451
spec 1263 517 3027
spec 16452 1802 16453
spec 16442 5 16454
mp 2640 3027 3027
intro 16456
intro 16457
mp 2650 3027 16458
intro 16459
dne 16460
mp 2640 16455 16461
mp 16367 16425 16462
mp 16252 16359 16463
mp 16120 16244 16464
+ 2466 2456
= 2641 16466
imp 16467 89
all 16468
imp 16469 89
imp 16470 89
all 16471
imp 16472 89
+ 875 2454
+ 875 2456
= 16474 16475
imp 16476 89
all 16477
imp 16478 89
imp 16479 89
all 16480
imp 16481 89
+ 875 3890
+ 875 3616
= 16483 16484
imp 16485 89
all 16486
imp 16487 89
imp 16488 89
all 16489
imp 16490 89
+ 10750 3890
= 16492 11358
imp 16493 89
all 16494
imp 16495 89
imp 16496 89
all 16497
imp 16498 89
+ 1801 3616
= 16131 16500
imp 16501 89
all 16502
imp 16503 89
imp 16504 89
all 16505
imp 16506 89
imp 16499 16507
imp 16491 16508
+ 875 3986
+ 875 4216
= 16510 16511
imp 16512 89
all 16513
imp 16514 89
imp 16515 89
all 16516
imp 16517 89
+ 10762 3986
+ 1801 4216
= 16519 16520
imp 16521 89
all 16522
imp 16523 89
imp 16524 89
all 16525
imp 16526 89
imp 11377 16527
imp 16518 16528
all 16529
+ 875 1126
= 16531 8920
imp 16532 89
all 16533
imp 16534 89
imp 16535 89
all 16536
imp 16537 89
+ 10762 1126
= 16539 16319
imp 16540 89
all 16541
imp 16542 89
imp 16543 89
all 16544
imp 16545 89
imp 16194 16546
imp 16538 16547
all 16548
all 16549
spec 16344 875 16345
spec 16550 875 16551
spec 16530 1813 16552
spec 16509 891 16553
spec 16356 875 16357
mp 16482 16554 16555
+ 891 2456
= 2467 16557
imp 16558 89
all 16559
imp 16560 89
imp 16561 89
all 16562
imp 16563 89
+ 10836 3890
= 16565 11358
imp 16566 89
all 16567
imp 16568 89
imp 16569 89
all 16570
imp 16571 89
+ 10836 3616
= 14356 16573
imp 16574 89
all 16575
imp 16576 89
imp 16577 89
all 16578
imp 16579 89
imp 16572 16580
spec 16452 891 16453
spec 16581 1813 16582
= 3707 16557
imp 16584 89
all 16585
imp 16586 89
imp 16587 89
all 16588
imp 16589 89
+ 117 3616
= 16565 16591
imp 16592 89
all 16593
imp 16594 89
imp 16595 89
all 16596
imp 16597 89
+ 117 3890
= 16599 11358
imp 16600 89
all 16601
imp 16602 89
imp 16603 89
all 16604
imp 16605 89
imp 16606 16572
imp 16598 16607
+ 10908 3986
= 16609 11439
imp 16610 89
all 16611
imp 16612 89
imp 16613 89
all 16614
imp 16615 89
= 16609 11370
imp 16617 89
all 16618
imp 16619 89
imp 16620 89
all 16621
imp 16622 89
imp 11377 16623
imp 16616 16624
all 16625
spec 16414 891 16415
spec 16626 1 16627
spec 16608 1813 16628
mp 2494 3027 3027
intro 16630
intro 16631
mp 2496 3027 16632
intro 16633
dne 16634
mp 2494 16629 16635
+ 10750 3616
= 14356 16637
imp 16638 89
all 16639
imp 16640 89
imp 16641 89
all 16642
imp 16643 89
imp 16499 16644
spec 16452 1813 16453
spec 16645 1 16646
mp 2648 3027 3027
intro 16648
intro 16649
mp 2650 3027 16650
intro 16651
dne 16652
mp 2648 16647 16653
mp 16590 16636 16654
mp 16564 16583 16655
mp 16473 16556 16656
mp 16110 16465 16657
subst 14367 14370 14371 16100 16658
subst 11486 11489 11490 14355 16659
mp 11403 11472 16660
mp 11356 11384 16661
mp 2625 3027 3027
intro 16663
intro 16664
mp 2631 3027 16665
intro 16666
dne 16667
mp 2625 16662 16668
mp 2432 3027 3027
intro 16670
intro 16671
mp 2438 3027 16672
intro 16673
dne 16674
mp 2432 16669 16675
mp 2652 3027 16676
+ 517 2454
= 16678 2468
imp 16679 89
all 16680
imp 16681 89
imp 16682 89
all 16683
imp 16684 89
+ 524 3890
= 16686 11358
imp 16687 89
all 16688
imp 16689 89
imp 16690 89
all 16691
imp 16692 89
= 918 695
imp 16694 89
all 16695
imp 16696 89
imp 1077 6541
imp 16697 16698
imp 16693 16699
spec 11381 132 11382
spec 16700 17 16701
+ 2451 874
+ 16703 11513
+ 16704 517
+ 16705 2454
+ 16704 132
+ 16707 2456
= 16706 16708
imp 16709 89
all 16710
imp 16711 89
imp 16712 89
all 16713
imp 16714 89
+ 17 524
+ 16716 3890
+ 17 369
+ 16718 3616
= 16717 16719
imp 16720 89
all 16721
imp 16722 89
imp 16723 89
all 16724
imp 16725 89
+ 369 3616
= 16686 16727
imp 16728 89
all 16729
imp 16730 89
imp 16731 89
all 16732
imp 16733 89
imp 16726 16734
+ 874 1800
+ 876 1801
+ 16736 16737
+ 11404 3986
= 16739 11430
imp 16740 89
all 16741
imp 16742 89
imp 16743 89
all 16744
imp 16745 89
+ 695 3986
= 16747 11439
imp 16748 89
all 16749
imp 16750 89
imp 16751 89
all 16752
imp 16753 89
imp 16746 16754
all 16755
spec 11468 132 11469
spec 16756 17 16757
spec 16735 16738 16758
+ 10825 2465
+ 16760 11385
+ 16761 524
+ 16762 3890
= 16763 11358
imp 16764 89
all 16765
imp 16766 89
imp 16767 89
all 16768
imp 16769 89
* 763 1813
+ 16771 877
+ 16738 17
* 763 10772
+ 16774 10741
= 16775 1
+ 117 12141
+ 117 16777
+ 17 16778
+ 17 16779
+ 17 16780
+ 17 16781
+ 2465 890
+ 16783 11424
+ 16784 117
= 1 16785
= 16785 1
+ 16781 17
+ 132 12154
+ 132 16789
+ 117 16790
+ 117 16791
+ 117 16792
+ 16793 117
= 16794 1
+ 16780 17
+ 17 16796
+ 16792 117
+ 117 16798
= 16799 118
= 16798 1
+ 16779 17
+ 17 16802
+ 16791 117
+ 117 16804
= 16805 118
= 16804 1
+ 16778 17
+ 17 16808
+ 16790 117
+ 117 16810
= 16811 118
= 16810 1
+ 17 16777
+ 117 16814
spec 11949 16777 11954
+ 16777 17
+ 117 16817
+ 16789 117
+ 132 16819
= 16820 133
= 16819 1
+ 17 12141
+ 117 16823
spec 11949 12141 11954
+ 12141 17
+ 117 16826
+ 12154 117
+ 132 16828
= 16829 133
= 16828 1
+ 17 12140
+ 132 16832
spec 12681 12140 12682
+ 12140 17
+ 132 16835
+ 12153 117
+ 369 16837
= 16838 3470
= 16837 1
+ 17 12139
+ 132 16841
spec 12681 12139 12682
+ 12139 17
+ 132 16844
+ 12152 117
+ 369 16846
= 16847 3470
= 16846 1
+ 17 11495
+ 132 16850
spec 12681 11495 12682
+ 11495 17
+ 132 16853
+ 11527 117
+ 369 16855
= 16856 3470
= 16855 1
+ 369 16718
spec 12266 369 12267
+ 369 3797
+ 517 117
+ 517 16862
= 16863 4536
spec 11688 17 11689
refl 16861
law 16866
subst 16864 3797 16718 16865 16867
spec 11696 17 11701
subst 16858 16861 16859 16868 16869
subst 16858 16859 16850 16860 16870
refl 16854
law 16872
subst 16857 16853 16850 16871 16873
spec 15935 17 15936
subst 16849 16854 16851 16874 16875
subst 16849 16851 16841 16852 16876
refl 16845
law 16878
subst 16848 16844 16841 16877 16879
spec 15944 17 15945
subst 16840 16845 16842 16880 16881
subst 16840 16842 16832 16843 16882
refl 16836
law 16884
subst 16839 16835 16832 16883 16885
spec 15953 17 15954
subst 16831 16836 16833 16886 16887
subst 16831 16833 16823 16834 16888
refl 16827
law 16890
subst 16830 16826 16823 16889 16891
+ 16789 1
+ 132 15951
= 16893 16894
spec 11789 12141 11790
spec 16895 17 16896
subst 16822 16827 16824 16892 16897
subst 16822 16824 16814 16825 16898
refl 16818
law 16900
subst 16821 16817 16814 16899 16901
+ 16790 1
+ 132 16893
= 16903 16904
spec 11789 16777 11790
spec 16905 17 16906
subst 16813 16818 16815 16902 16907
subst 16813 16815 16779 16816 16908
refl 16809
law 16910
subst 16812 16808 16779 16909 16911
+ 16791 1
+ 117 16903
= 16913 16914
spec 11822 16778 11823
spec 16915 17 16916
subst 16807 16809 16780 16912 16917
refl 16803
law 16919
subst 16806 16802 16780 16918 16920
+ 16792 1
+ 117 16913
= 16922 16923
spec 11822 16779 11823
spec 16924 17 16925
subst 16801 16803 16781 16921 16926
refl 16797
law 16928
subst 16800 16796 16781 16927 16929
+ 16793 1
+ 117 16922
= 16931 16932
spec 11822 16780 11823
spec 16933 17 16934
subst 16795 16797 16782 16930 16935
+ 1 117
= 16785 16937
= 16784 1
+ 12871 12793
+ 13543 11876
= 16941 1
+ 17 16814
+ 17 16943
+ 117 16944
+ 117 16789
+ 117 16946
+ 117 16947
+ 132 16948
= 16949 1
+ 117 16943
+ 17 16951
+ 132 16947
+ 117 16953
= 16954 118
= 16953 1
+ 17 16815
+ 132 16946
+ 117 16958
= 16959 118
refl 16957
law 16961
subst 16960 16815 16779 16816 16962
spec 11949 16814 11954
subst 16956 16957 16780 16963 16964
refl 16952
law 16966
subst 16955 16951 16780 16965 16967
spec 11949 16943 11954
subst 16950 16952 16781 16968 16969
+ 11663 12793
+ 117 16971
+ 13542 11876
+ 132 16973
= 16974 133
= 16973 1
+ 17 16823
+ 17 16977
+ 117 16978
+ 117 12154
+ 117 16980
+ 117 16981
+ 132 16982
= 16983 1
+ 117 16977
+ 17 16985
+ 132 16981
+ 117 16987
= 16988 118
= 16987 1
+ 17 16824
+ 132 16980
+ 117 16992
= 16993 118
refl 16991
law 16995
subst 16994 16824 16814 16825 16996
spec 11949 16823 11954
subst 16990 16991 16943 16997 16998
refl 16986
law 17000
subst 16989 16985 16943 16999 17001
spec 11949 16977 11954
subst 16984 16986 16944 17002 17003
+ 11495 12793
+ 117 17005
+ 11527 11876
+ 132 17007
= 17008 133
= 17007 1
+ 17 12303
+ 17 17011
+ 17 17012
+ 369 17013
+ 117 12316
+ 117 17015
+ 117 17016
+ 517 17017
= 17018 1
+ 369 17012
+ 17 17020
+ 517 17016
+ 117 17022
= 17023 118
= 17022 1
+ 369 17011
+ 17 17026
+ 517 17015
+ 117 17028
= 17029 118
= 17028 1
+ 17 12376
+ 117 12378
= 17033 118
refl 17032
law 17035
subst 17034 12376 12141 12403 17036
spec 12266 12303 12267
subst 17031 17032 16823 17037 17038
refl 17027
law 17040
subst 17030 17026 16823 17039 17041
spec 12266 17011 12267
subst 17025 17027 16977 17042 17043
refl 17021
law 17045
subst 17024 17020 16977 17044 17046
spec 12266 17012 12267
subst 17019 17021 16978 17047 17048
+ 369 12793
+ 369 17050
+ 517 11876
+ 517 17052
= 17053 4536
= 17052 1
+ 369 12792
+ 17 17056
+ 517 11875
+ 117 17058
= 17059 118
= 17058 1
+ 369 12791
+ 17 17062
+ 517 11654
+ 117 17064
= 17065 118
= 17064 1
+ 17 12503
+ 117 12505
= 17069 118
refl 17068
law 17071
subst 17070 12503 12303 12530 17072
spec 12266 11878 12267
subst 17067 17068 17011 17073 17074
refl 17063
law 17076
subst 17066 17062 17011 17075 17077
spec 12266 12791 12267
subst 17061 17063 17012 17078 17079
refl 17057
law 17081
subst 17060 17056 17012 17080 17082
spec 12266 12792 12267
subst 17055 17057 17013 17083 17084
refl 17051
law 17086
subst 17054 17050 17013 17085 17087
spec 11696 12793 11701
subst 17010 17051 17014 17088 17089
subst 17010 17014 16978 17049 17090
refl 17006
law 17092
subst 17009 17005 16978 17091 17093
+ 13542 1
+ 132 11694
= 17095 17096
spec 11789 11495 11790
spec 17097 12793 17098
subst 16976 17006 16979 17094 17099
subst 16976 16979 16944 17004 17100
refl 16972
law 17102
subst 16975 16971 16944 17101 17103
+ 13543 1
+ 132 17095
= 17105 17106
spec 11789 11663 11790
spec 17107 12793 17108
subst 16942 16972 16945 17104 17109
subst 16942 16945 16781 16970 17110
+ 12871 16737
+ 13543 11424
= 17113 17105
= 11424 1
+ 11878 12623
= 13539 1
+ 11877 12623
+ 132 17118
= 13565 3470
= 13564 1
+ 132 13023
= 13592 3470
refl 17122
law 17124
subst 17123 13023 12939 13051 17125
spec 13072 12623 13073
subst 17121 17122 12963 17126 17127
subst 17121 12963 12866 12989 17128
refl 17119
law 17130
subst 17120 17118 12866 17129 17131
spec 13082 12623 13083
subst 17117 17119 12890 17132 17133
subst 17117 12890 12793 12916 17134
+ 11878 1801
= 13625 13080
refl 17136
law 17138
subst 17137 1801 12623 14323 17139
= 11424 14327
refl 16737
law 17142
subst 17141 876 11878 16068 17143
subst 17115 17136 17116 17140 17144
subst 17115 17116 12793 17135 17145
refl 17112
law 17147
subst 17114 16737 12793 17146 17148
+ 1 11424
= 16784 17150
= 16783 1
+ 11495 12628
+ 11527 11877
= 17154 1
+ 369 13031
+ 517 13597
= 17157 4536
refl 17156
law 17159
subst 17158 13031 12944 13607 17160
spec 11696 12628 11701
subst 17155 17156 12971 17161 17162
subst 17155 12971 12871 13586 17163
+ 11495 1800
+ 11527 890
= 17166 11694
refl 17165
law 17168
subst 17167 1800 12628 14334 17169
+ 1 890
= 16783 17171
refl 16736
law 17173
subst 17172 874 11495 16079 17174
subst 17152 17165 17153 17170 17175
subst 17152 17153 12871 17164 17176
refl 16738
law 17178
subst 17151 16736 12871 17177 17179
subst 16939 17112 16940 17149 17180
subst 16939 16940 16781 17111 17181
refl 16773
law 17183
subst 16938 16738 16781 17182 17184
subst 16787 16788 16782 16936 17185
subst 16786 16773 16782 17186 17184
+ 15705 12141
+ 15707 12154
= 17189 1
+ 14032 12141
+ 17 17191
+ 14036 12154
+ 117 17193
= 17194 118
= 17193 1
+ 14031 12141
+ 17 17197
+ 14035 12154
+ 117 17199
= 17200 118
= 17199 1
+ 14030 12141
+ 17 17203
+ 14034 12154
+ 117 17205
= 17206 118
= 17205 1
+ 12628 12141
+ 17 17209
+ 11877 12154
+ 117 17211
= 17212 118
spec 13791 12141 13792
refl 17210
law 17215
subst 17213 17209 16778 17214 17216
spec 14130 12141 14131
subst 17208 17210 16779 17217 17218
refl 17204
law 17220
subst 17207 17203 16779 17219 17221
spec 14139 12141 14140
subst 17202 17204 16780 17222 17223
refl 17198
law 17225
subst 17201 17197 16780 17224 17226
spec 14148 12141 14149
subst 17196 17198 16781 17227 17228
refl 17192
law 17230
subst 17195 17191 16781 17229 17231
+ 15707 1
+ 117 14146
= 17233 17234
spec 11822 14032 11823
spec 17235 12141 17236
subst 17190 17192 16782 17232 17237
+ 15705 877
+ 15707 10741
= 17240 17233
refl 17239
law 17242
subst 17241 877 12141 16084 17243
+ 1 10741
= 16775 17245
= 16774 1
* 13121 1813
* 13121 10772
= 17249 13182
refl 17248
law 17251
subst 17250 1813 14250 15855 17252
= 16774 15859
refl 16771
law 17255
subst 17254 763 13121 13388 17256
subst 17247 17248 15748 17253 17257
subst 17247 15748 15705 15828 17258
refl 16772
law 17260
subst 17246 16771 15705 17259 17261
subst 16776 17239 17188 17244 17262
subst 16776 17188 16782 17238 17263
subst 16776 16782 16773 17187 17264
* 763 10750
+ 17266 10827
+ 17267 3616
= 14356 17268
imp 17269 89
all 17270
imp 17271 89
imp 17272 89
all 17273
imp 17274 89
* 763 891
+ 17276 1802
+ 16738 132
+ 17266 10763
= 17279 1
+ 117 12142
+ 117 17281
+ 17 17282
+ 17 17283
+ 17 17284
+ 16784 369
= 1 17286
= 17286 1
+ 16781 132
+ 16793 369
= 17290 1
+ 16780 132
+ 17 17292
+ 16792 369
+ 117 17294
= 17295 118
= 17294 1
+ 16779 132
+ 17 17298
+ 16791 369
+ 117 17300
= 17301 118
= 17300 1
+ 16778 132
+ 17 17304
+ 16790 369
+ 117 17306
= 17307 118
= 17306 1
+ 16777 132
+ 117 17310
+ 16789 369
+ 132 17312
= 17313 133
= 17312 1
+ 12141 132
+ 117 17316
+ 12154 369
+ 132 17318
= 17319 133
= 17318 1
+ 12140 132
+ 132 17322
+ 12153 369
+ 369 17324
= 17325 3470
= 17324 1
+ 12139 132
+ 132 17328
+ 12152 369
+ 369 17330
= 17331 3470
= 17330 1
+ 11495 132
+ 132 17334
+ 11527 369
+ 369 17336
= 17337 3470
= 17336 1
+ 369 12515
+ 517 12517
= 17341 4536
refl 17340
law 17343
subst 17342 12515 12301 12520 17344
spec 11696 132 11701
subst 17339 17340 12388 17345 17346
subst 17339 12388 12139 12393 17347
refl 17335
law 17349
subst 17338 17334 12139 17348 17350
spec 15935 132 15936
subst 17333 17335 12140 17351 17352
refl 17329
law 17354
subst 17332 17328 12140 17353 17355
spec 15944 132 15945
subst 17327 17329 12141 17356 17357
refl 17323
law 17359
subst 17326 17322 12141 17358 17360
spec 15953 132 15954
subst 17321 17323 12142 17361 17362
refl 17317
law 17364
subst 17320 17316 12142 17363 17365
spec 16895 132 16896
subst 17315 17317 17281 17366 17367
refl 17311
law 17369
subst 17314 17310 17281 17368 17370
spec 16905 132 16906
subst 17309 17311 17282 17371 17372
refl 17305
law 17374
subst 17308 17304 17282 17373 17375
spec 16915 132 16916
subst 17303 17305 17283 17376 17377
refl 17299
law 17379
subst 17302 17298 17283 17378 17380
spec 16924 132 16925
subst 17297 17299 17284 17381 17382
refl 17293
law 17384
subst 17296 17292 17284 17383 17385
spec 16933 132 16934
subst 17291 17293 17285 17386 17387
= 17286 13038
refl 17278
law 17390
subst 17389 16738 16781 17182 17391
subst 17288 17289 17285 17388 17392
subst 17287 17278 17285 17393 17391
+ 12142 14032
+ 12155 14036
= 17396 1
+ 132 16781
+ 369 16793
= 17399 1
+ 132 16780
+ 17 17401
+ 369 16792
+ 117 17403
= 17404 118
= 17403 1
+ 132 16779
+ 17 17407
+ 369 16791
+ 117 17409
= 17410 118
= 17409 1
+ 132 16778
+ 17 17413
+ 369 16790
+ 117 17415
= 17416 118
= 17415 1
+ 132 16777
+ 117 17419
+ 369 16789
+ 132 17421
= 17422 133
spec 11604 12141 11610
refl 17420
law 17425
subst 17423 17419 17281 17424 17426
spec 11604 16777 11610
subst 17418 17420 17282 17427 17428
refl 17414
law 17430
subst 17417 17413 17282 17429 17431
spec 12681 16778 12682
subst 17412 17414 17283 17432 17433
refl 17408
law 17435
subst 17411 17407 17283 17434 17436
spec 12681 16779 12682
subst 17406 17408 17284 17437 17438
refl 17402
law 17440
subst 17405 17401 17284 17439 17441
spec 12681 16780 12682
subst 17400 17402 17285 17442 17443
+ 12141 14032
+ 132 17445
+ 12154 14036
+ 369 17447
= 17448 3470
= 17447 1
+ 117 12140
+ 117 17451
+ 17 17452
+ 17 17453
+ 17 17454
+ 132 17455
+ 132 12153
+ 132 17457
+ 117 17458
+ 117 17459
+ 117 17460
+ 369 17461
= 17462 1
+ 132 17454
+ 17 17464
+ 369 17460
+ 117 17466
= 17467 118
= 17466 1
+ 132 17453
+ 17 17470
+ 369 17459
+ 117 17472
= 17473 118
= 17472 1
+ 132 17452
+ 17 17476
+ 369 17458
+ 117 17478
= 17479 118
= 17478 1
+ 132 17451
+ 117 17482
+ 369 17457
+ 132 17484
= 17485 133
spec 11604 12140 11610
refl 17483
law 17488
subst 17486 17482 16777 17487 17489
spec 11604 17451 11610
subst 17481 17483 16778 17490 17491
refl 17477
law 17493
subst 17480 17476 16778 17492 17494
spec 12681 17452 12682
subst 17475 17477 16779 17495 17496
refl 17471
law 17498
subst 17474 17470 16779 17497 17499
spec 12681 17453 12682
subst 17469 17471 16780 17500 17501
refl 17465
law 17503
subst 17468 17464 16780 17502 17504
spec 12681 17454 12682
subst 17463 17465 16781 17505 17506
+ 12140 14032
+ 132 17508
+ 12153 14036
+ 369 17510
= 17511 3470
= 17510 1
+ 117 12139
+ 117 17514
+ 17 17515
+ 17 17516
+ 17 17517
+ 132 17518
+ 132 12152
+ 132 17520
+ 117 17521
+ 117 17522
+ 117 17523
+ 369 17524
= 17525 1
+ 132 17517
+ 17 17527
+ 369 17523
+ 117 17529
= 17530 118
= 17529 1
+ 132 17516
+ 17 17533
+ 369 17522
+ 117 17535
= 17536 118
= 17535 1
+ 132 17515
+ 17 17539
+ 369 17521
+ 117 17541
= 17542 118
= 17541 1
+ 132 17514
+ 117 17545
+ 369 17520
+ 132 17547
= 17548 133
spec 11604 12139 11610
refl 17546
law 17551
subst 17549 17545 17451 17550 17552
spec 11604 17514 11610
subst 17544 17546 17452 17553 17554
refl 17540
law 17556
subst 17543 17539 17452 17555 17557
spec 12681 17515 12682
subst 17538 17540 17453 17558 17559
refl 17534
law 17561
subst 17537 17533 17453 17560 17562
spec 12681 17516 12682
subst 17532 17534 17454 17563 17564
refl 17528
law 17566
subst 17531 17527 17454 17565 17567
spec 12681 17517 12682
subst 17526 17528 17455 17568 17569
+ 12139 14032
+ 132 17571
+ 12152 14036
+ 369 17573
= 17574 3470
= 17573 1
+ 17 12871
+ 17 17577
+ 17 17578
+ 132 17579
+ 117 13543
+ 117 17581
+ 117 17582
+ 369 17583
= 17584 1
+ 132 17578
+ 17 17586
+ 369 17582
+ 117 17588
= 17589 118
= 17588 1
+ 132 17577
+ 17 17592
+ 369 17581
+ 117 17594
= 17595 118
= 17594 1
+ 132 12871
+ 17 17598
+ 369 13543
+ 117 17600
= 17601 118
= 17600 1
+ 132 11663
+ 117 17604
+ 369 13542
+ 132 17606
= 17607 133
spec 11604 11495 11610
refl 17605
law 17610
subst 17608 17604 17514 17609 17611
spec 11604 11663 11610
subst 17603 17605 17515 17612 17613
refl 17599
law 17615
subst 17602 17598 17515 17614 17616
spec 12681 12871 12682
subst 17597 17599 17516 17617 17618
refl 17593
law 17620
subst 17596 17592 17516 17619 17621
spec 12681 17577 12682
subst 17591 17593 17517 17622 17623
refl 17587
law 17625
subst 17590 17586 17517 17624 17626
spec 12681 17578 12682
subst 17585 17587 17518 17627 17628
+ 11495 14032
+ 132 17630
+ 11527 14036
+ 369 17632
= 17633 3470
= 17632 1
+ 17 12944
+ 17 17636
+ 17 17637
+ 369 17638
+ 117 13571
+ 117 17640
+ 117 17641
+ 517 17642
= 17643 1
+ 369 17637
+ 17 17645
+ 517 17641
+ 117 17647
= 17648 118
= 17647 1
+ 369 17636
+ 17 17651
+ 517 17640
+ 117 17653
= 17654 118
= 17653 1
+ 17 12971
+ 117 13575
= 17658 118
refl 17657
law 17660
subst 17659 12971 12871 13586 17661
spec 12266 12944 12267
subst 17656 17657 17577 17662 17663
refl 17652
law 17665
subst 17655 17651 17577 17664 17666
spec 12266 17636 12267
subst 17650 17652 17578 17667 17668
refl 17646
law 17670
subst 17649 17645 17578 17669 17671
spec 12266 17637 12267
subst 17644 17646 17579 17672 17673
+ 369 14032
+ 369 17675
+ 517 14036
+ 517 17677
= 17678 4536
= 17677 1
+ 369 14031
+ 17 17681
+ 517 14035
+ 117 17683
= 17684 118
= 17683 1
+ 369 14030
+ 17 17687
+ 517 14034
+ 117 17689
= 17690 118
= 17689 1
+ 17 13031
+ 117 13597
= 17694 118
refl 17693
law 17696
subst 17695 13031 12944 13607 17697
spec 12266 12628 12267
subst 17692 17693 17636 17698 17699
refl 17688
law 17701
subst 17691 17687 17636 17700 17702
spec 12266 14030 12267
subst 17686 17688 17637 17703 17704
refl 17682
law 17706
subst 17685 17681 17637 17705 17707
spec 12266 14031 12267
subst 17680 17682 17638 17708 17709
refl 17676
law 17711
subst 17679 17675 17638 17710 17712
spec 11696 14032 11701
subst 17635 17676 17639 17713 17714
subst 17635 17639 17579 17674 17715
refl 17631
law 17717
subst 17634 17630 17579 17716 17718
spec 15935 14032 15936
subst 17576 17631 17580 17719 17720
subst 17576 17580 17518 17629 17721
refl 17572
law 17723
subst 17575 17571 17518 17722 17724
spec 15944 14032 15945
subst 17513 17572 17519 17725 17726
subst 17513 17519 17455 17570 17727
refl 17509
law 17729
subst 17512 17508 17455 17728 17730
spec 15953 14032 15954
subst 17450 17509 17456 17731 17732
subst 17450 17456 16781 17507 17733
refl 17446
law 17735
subst 17449 17445 16781 17734 17736
+ 12155 1
+ 369 15951
= 17738 17739
spec 11724 12141 11725
spec 17740 14032 17741
subst 17397 17446 17398 17737 17742
subst 17397 17398 17285 17444 17743
+ 12142 1802
+ 12155 10763
= 17746 17738
refl 17745
law 17748
subst 17747 1802 14032 14339 17749
+ 1 10763
= 17279 17751
= 17266 1
* 13121 891
* 13121 10750
= 17755 13182
refl 17754
law 17757
subst 17756 891 12302 14013 17758
= 17266 14017
refl 17276
law 17761
subst 17760 763 13121 13388 17762
subst 17753 17754 13897 17759 17763
subst 17753 13897 12142 13986 17764
refl 17277
law 17766
subst 17752 17276 12142 17765 17767
subst 17280 17745 17395 17750 17768
subst 17280 17395 17285 17744 17769
subst 17280 17285 17278 17394 17770
+ 2453 2456
= 2633 17772
imp 17773 89
all 17774
imp 17775 89
imp 17776 89
all 17777
imp 17778 89
* 763 2466
+ 17780 2454
+ 17276 2456
= 17781 17782
imp 17783 89
all 17784
imp 17785 89
imp 17786 89
all 17787
imp 17788 89
* 763 10836
+ 17790 3890
+ 17266 3616
= 17791 17792
imp 17793 89
all 17794
imp 17795 89
imp 17796 89
all 17797
imp 17798 89
+ 17790 10741
+ 17800 3890
+ 17266 17
+ 17802 3616
= 17801 17803
imp 17804 89
all 17805
imp 17806 89
imp 17807 89
all 17808
imp 17809 89
imp 16433 17810
imp 17799 17811
* 763 10908
+ 17813 3986
+ 17780 4216
= 17814 17815
imp 17816 89
all 17817
imp 17818 89
imp 17819 89
all 17820
imp 17821 89
+ 17813 117
+ 17823 3986
+ 17780 17
+ 17825 4216
= 17824 17826
imp 17827 89
all 17828
imp 17829 89
imp 17830 89
all 17831
imp 17832 89
imp 11377 17833
imp 17822 17834
all 17835
+ 1113 10897
* 763 17837
+ 17838 1126
= 17839 8920
imp 17840 89
all 17841
imp 17842 89
imp 17843 89
all 17844
imp 17845 89
+ 17838 117
+ 17847 1126
= 17848 16197
imp 17849 89
all 17850
imp 17851 89
imp 17852 89
all 17853
imp 17854 89
imp 16194 17855
imp 17846 17856
all 17857
all 17858
spec 16239 17276 16240
spec 17859 16771 17860
spec 17836 1802 17861
spec 17812 877 17862
= 17791 16279
imp 17864 89
all 17865
imp 17866 89
imp 17867 89
all 17868
imp 17869 89
imp 16572 17870
imp 16270 17871
spec 16309 891 16347
spec 17872 1813 17873
mp 16261 17874 16358
mp 16564 17875 16655
mp 17789 17863 17876
+ 10827 3616
= 14356 17878
imp 17879 89
all 17880
imp 17881 89
imp 17882 89
all 17883
imp 17884 89
imp 16278 17885
spec 16452 877 16453
spec 17886 1802 17887
mp 16252 17888 16463
mp 17779 17877 17889
subst 17275 17277 17278 17771 17890
subst 16770 16772 16773 17265 17891
mp 16715 16759 17892
mp 16685 16702 17893
mp 2629 3027 3027
intro 17895
intro 17896
mp 2631 3027 17897
intro 17898
dne 17899
mp 2629 17894 17900
mp 2436 3027 3027
intro 17902
intro 17903
mp 2438 3027 17904
intro 17905
dne 17906
mp 2436 17901 17907
mp 2653 16677 17908
intro 17909
intro 17910
intro 17911
intro 17912
intro 17913
gen 17914
gen 17915
gen 17916
gen 17917
gen 17918
gen 17919
gen 17920
mp 2667 11348 17921
intro 17922
* 17 0
+ 5 17924
+ 5 70
= 17925 17926
imp 17927 89
all 17928
imp 17929 89
spec 2617 0 3027
* 5 0
+ 1 17932
= 17933 17933
spec 17928 0 3027
refl 17933
law 17936
mp 17934 17935 17937
intro 17938
mp 17930 17931 17939
intro 17940
gen 17941
gen 17942
mp 2621 17923 17943
intro 17944
+ 1301 1358
= 17946 2597
imp 17947 89
all 17948
imp 17949 89
imp 17950 89
all 17951
imp 17952 89
+ 1301 1360
= 2596 17954
imp 17955 89
all 17956
imp 17957 89
imp 17958 89
all 17959
imp 17960 89
* 517 132
+ 17962 1463
* 369 132
+ 17964 1081
= 17963 17965
imp 17966 89
all 17967
imp 17968 89
imp 17969 89
all 17970
imp 17971 89
+ 17964 1463
= 17973 1474
imp 17974 89
all 17975
imp 17976 89
imp 17977 89
all 17978
imp 17979 89
= 17963 1474
imp 17981 89
all 17982
imp 17983 89
imp 17984 89
all 17985
imp 17986 89
imp 17980 17987
imp 17972 17988
* 524 369
+ 17990 2454
= 17991 2479
imp 17992 89
all 17993
imp 17994 89
imp 17995 89
all 17996
imp 17997 89
= 16360 2487
imp 17999 89
all 18000
imp 18001 89
imp 18002 89
all 18003
imp 18004 89
= 17991 2487
imp 18006 89
all 18007
imp 18008 89
imp 18009 89
all 18010
imp 18011 89
imp 18005 18012
imp 17998 18013
all 18014
= 16376 16591
imp 18016 89
all 18017
imp 18018 89
imp 18019 89
all 18020
imp 18021 89
imp 16606 16383
imp 18022 18023
all 18024
all 18025
spec 2427 132 3027
spec 18026 153 18027
spec 18015 69 18028
spec 17989 70 18029
+ 517 1463
= 18031 1804
imp 18032 89
all 18033
imp 18034 89
imp 18035 89
all 18036
imp 18037 89
+ 3228 1463
* 369 17
+ 18040 1081
= 18039 18041
imp 18042 89
all 18043
imp 18044 89
imp 18045 89
all 18046
imp 18047 89
imp 18038 18048
= 11349 2479
imp 18050 89
all 18051
imp 18052 89
imp 18053 89
all 18054
imp 18055 89
* 524 17
+ 18057 2454
+ 353 2456
= 18058 18059
imp 18060 89
all 18061
imp 18062 89
imp 18063 89
all 18064
imp 18065 89
imp 18056 18066
all 18067
+ 151 3890
+ 353 3616
= 18069 18070
imp 18071 89
all 18072
imp 18073 89
imp 18074 89
all 18075
imp 18076 89
imp 18022 18077
all 18078
all 18079
spec 2577 132 3027
spec 18080 117 18081
spec 18068 17 18082
spec 18049 5 18083
mp 2539 18084 3027
mp 17961 18030 18085
+ 132 1463
= 18087 1465
imp 18088 89
all 18089
imp 18090 89
imp 18091 89
all 18092
imp 18093 89
+ 2579 1463
+ 2581 1081
= 18095 18096
imp 18097 89
all 18098
imp 18099 89
imp 18100 89
all 18101
imp 18102 89
imp 18094 18103
+ 369 2454
= 18105 2479
imp 18106 89
all 18107
imp 18108 89
imp 18109 89
all 18110
imp 18111 89
* 17 369
+ 18113 2454
+ 2581 2456
= 18114 18115
imp 18116 89
all 18117
imp 18118 89
imp 18119 89
all 18120
imp 18121 89
imp 18112 18122
all 18123
+ 2579 3890
+ 2581 3616
= 18125 18126
imp 18127 89
all 18128
imp 18129 89
imp 18130 89
all 18131
imp 18132 89
imp 18022 18133
all 18134
all 18135
spec 2593 132 3027
spec 18136 5 18137
spec 18124 1 18138
spec 18104 17 18139
mp 2547 18140 3027
mp 17953 18086 18141
intro 18142
intro 18143
gen 18144
gen 18145
gen 18146
gen 18147
gen 18148
mp 2611 17945 18149
intro 18150
* 117 369
+ 18152 1358
* 117 132
+ 18154 1360
= 18153 18155
imp 18156 89
all 18157
imp 18158 89
imp 18159 89
all 18160
imp 18161 89
* 132 517
+ 18163 1463
* 132 369
+ 18165 1081
= 18164 18166
imp 18167 89
all 18168
imp 18169 89
imp 18170 89
all 18171
imp 18172 89
* 517 353
+ 18152 18174
= 18175 18155
imp 18176 89
all 18177
imp 18178 89
spec 18171 69 3027
* 369 69
+ 2579 18181
* 369 70
+ 2581 18183
= 18182 18184
spec 18177 70 3027
= 18175 1
* 17 2342
+ 369 3228
* 117 18189
= 18190 1
* 17 2343
+ 132 1358
* 117 18193
= 18194 1
* 1 18113
+ 18196 2581
* 517 153
+ 18154 18198
= 1 18199
= 18199 1
+ 2581 18196
+ 18154 1
+ 1 18154
= 18203 18204
spec 15 2581 3027
spec 18205 18196 18206
= 18199 18203
= 18198 1
* 1 17
* 369 18210
* 5 117
* 517 18212
= 18213 1
* 1 18040
* 517 117
* 5 18216
= 18217 59
= 1360 13706
spec 66 369 3027
spec 18219 17 18220
refl 18215
law 18222
subst 18218 18040 18113 18221 18223
* 13522 17
* 5 517
* 18226 1
* 5 1360
= 18227 18228
spec 86 1 3027
spec 85 369 18230
spec 18229 17 18231
* 981 17
* 1358 117
= 18234 13253
spec 18219 1 18220
refl 18233
law 18237
subst 18235 981 13522 18236 18238
= 1 18234
* 1358 1
* 517 59
= 18241 18242
* 1463 1
* 524 59
= 18244 18245
all 18246
spec 86 369 3027
spec 18247 1 18248
spec 18243 17 18249
subst 18240 18233 18211 18250 18238
subst 18214 18233 18225 18239 18251
subst 18214 18225 18215 18232 18252
subst 18214 18215 18196 18224 18253
= 18198 1360
= 243 13253
spec 66 17 3027
spec 18256 1 18257
refl 18183
law 18259
subst 18255 70 18210 18258 18260
subst 18209 18211 18196 18254 18261
refl 18184
law 18263
subst 18208 18183 18196 18262 18264
subst 18201 18202 18197 18207 18265
subst 18200 18184 18197 18266 18264
+ 13522 117
* 17 18268
+ 18226 132
* 117 18270
= 18271 1
* 17 13522
+ 18273 2581
* 117 18226
+ 18275 18154
= 18276 18204
= 18275 1
* 18210 369
* 18212 1
* 5 243
= 18280 18281
spec 85 17 18230
spec 18282 369 18283
* 70 369
* 153 517
= 18286 13706
refl 18285
law 18288
subst 18287 70 18210 18258 18289
= 1 18286
* 153 1
* 117 59
= 18292 18293
* 1241 1
* 132 59
= 18295 18296
all 18297
spec 86 17 3027
spec 18298 1 18299
spec 18294 369 18300
subst 18291 18285 18273 18301 18289
subst 18278 18285 18279 18290 18302
subst 18278 18279 18196 18284 18303
refl 18274
law 18305
subst 18277 18273 18196 18304 18306
+ 18226 1
* 117 18308
+ 18275 243
= 18309 18310
* 132 8
+ 1241 1243
= 18312 18313
all 18314
spec 74 17 3027
spec 18315 13522 18316
spec 18311 117 18317
subst 18272 18274 18197 18307 18318
= 18194 243
= 18193 1
+ 117 13522
spec 14296 13522 14297
= 18193 133
refl 2343
law 18325
subst 18324 981 13522 18236 18326
subst 18321 18322 18268 18323 18327
refl 18192
law 18329
subst 18320 2343 18268 18328 18330
subst 18195 18269 18197 18319 18331
subst 18195 18197 18184 18267 18332
= 18190 243
refl 18188
law 18335
subst 18334 2342 2343 3027 18336
subst 18191 18192 18184 18333 18337
* 5 18113
+ 18339 2579
= 1 18190
* 5 369
+ 18342 132
* 17 18343
* 17 517
+ 18345 369
* 117 18346
= 18347 1
* 17 18342
+ 18349 2579
* 117 18345
+ 18351 18152
+ 1 18152
= 18352 18353
= 18351 1
* 5 17
* 18356 369
* 2581 1
* 17 243
= 18358 18359
all 18294
spec 86 5 3027
spec 18361 17 18362
spec 18360 369 18363
* 69 369
* 353 517
= 18366 13706
spec 18256 5 18257
refl 18365
law 18369
subst 18367 69 18356 18368 18370
= 1 18366
* 353 1
* 117 70
= 18373 18374
spec 18298 5 18299
spec 18375 369 18376
subst 18372 18365 18349 18377 18370
subst 18355 18365 18357 18371 18378
subst 18355 18357 18339 18364 18379
refl 18350
law 18381
subst 18354 18349 18339 18380 18382
+ 18345 1
* 117 18384
+ 18351 243
= 18385 18386
spec 18315 18342 18316
spec 18387 132 18388
subst 18348 18350 18340 18383 18389
= 18189 1
+ 132 18342
spec 13039 18342 13040
= 18189 3470
spec 18219 5 18220
refl 2342
law 18396
subst 18394 2331 18342 18395 18397
subst 18391 18392 18343 18393 18398
subst 18334 2342 18343 18399 18336
subst 18191 18344 18340 18390 18400
subst 18341 18188 18340 18401 18336
+ 2579 18339
+ 18152 1
= 18404 18353
spec 15 2579 3027
spec 18405 18339 18406
= 18175 18404
= 18174 1
* 369 18356
* 517 2581
= 18411 1
* 5 18040
* 17 18216
= 18414 70
refl 18413
law 18416
subst 18415 18040 18113 18221 18417
* 18342 17
* 18345 1
* 17 1360
= 18420 18421
spec 18361 369 18362
spec 18422 17 18423
* 2331 17
* 3228 117
= 18426 13253
refl 18425
law 18428
subst 18427 2331 18342 18395 18429
= 1 18426
* 3228 1
* 517 70
= 18432 18433
spec 18247 5 18248
spec 18434 17 18435
subst 18431 18425 18410 18436 18429
subst 18412 18425 18419 18430 18437
subst 18412 18419 18413 18424 18438
subst 18412 18413 18339 18418 18439
= 18174 1360
refl 18181
law 18442
subst 18441 69 18356 18368 18443
subst 18409 18410 18339 18440 18444
refl 18182
law 18446
subst 18408 18181 18339 18445 18447
subst 18187 18403 18340 18407 18448
subst 18187 18340 18188 18402 18449
subst 18187 18188 18184 18338 18450
mp 18185 18186 18451
intro 18452
mp 18179 18180 18453
intro 18454
mp 18173 3027 18455
intro 18456
gen 18457
mp 2346 3027 18458
intro 18459
dne 18460
mp 18162 3027 18461
intro 18462
gen 18463
mp 2349 3027 18464
intro 18465
dne 18466
intro 18467
gen 18468
gen 18469
gen 18470
gen 18471
mp 2594 18151 18472
intro 18473
+ 2595 18174
= 18475 17954
imp 18476 89
all 18477
imp 18478 89
spec 17970 69 3027
+ 151 18181
+ 353 18183
= 18481 18482
spec 18477 70 3027
= 18475 1
* 2342 17
* 18189 117
= 18487 1
* 2343 17
* 18193 117
= 18490 1
+ 1301 18198
= 1 18492
= 18492 1
+ 1 18198
= 18492 18495
= 1243 13658
spec 66 117 3027
spec 18497 17 18498
refl 18482
law 18500
subst 18496 353 2581 18499 18501
subst 18494 18184 18202 18265 18502
subst 18494 18202 18197 18207 18503
subst 18493 18482 18197 18504 18501
* 18268 17
* 18270 117
= 18507 1
+ 18225 353
* 18226 117
+ 18510 1301
= 18511 1
+ 18196 353
* 117 517
* 5 18514
+ 18515 1301
+ 18515 1
= 18516 18517
refl 18513
law 18519
subst 18518 353 2581 18499 18520
+ 1 1301
= 18511 18522
= 18510 1
subst 18524 18215 18196 18224 18232
refl 18509
law 18526
subst 18523 18225 18196 18525 18527
subst 18512 18513 18197 18521 18528
* 18270 1
+ 18227 1243
= 18530 18531
* 17 524
+ 18533 5
* 18534 1
* 18533 1
+ 18536 59
= 18535 18537
all 18538
spec 80 13522 3027
spec 18539 117 18540
spec 18532 17 18541
subst 18508 18509 18197 18529 18542
= 18490 13253
refl 18489
law 18545
subst 18544 2343 18268 18328 18546
subst 18491 18506 18197 18543 18547
subst 18491 18197 18482 18505 18548
= 18487 13253
refl 18486
law 18551
subst 18550 2342 2343 3027 18552
subst 18488 18489 18482 18549 18553
= 1 18487
* 18343 17
* 18346 117
= 18557 1
+ 18419 151
* 18345 117
+ 18560 2595
= 18561 1
+ 18339 151
* 17 18514
+ 18564 2595
+ 18564 1
= 18565 18566
= 981 13522
spec 66 132 3027
spec 18568 17 18569
refl 18563
law 18571
subst 18567 151 2579 18570 18572
+ 1 2595
= 18561 18574
= 18560 1
subst 18576 18413 18339 18418 18424
refl 18559
law 18578
subst 18575 18419 18339 18577 18579
subst 18562 18563 18340 18573 18580
* 18346 1
+ 18420 981
= 18582 18583
* 117 524
+ 18585 5
* 18586 1
* 18585 1
+ 18588 59
= 18587 18589
all 18590
spec 80 18342 3027
spec 18591 132 18592
spec 18584 17 18593
subst 18558 18559 18340 18581 18594
subst 18550 2342 18343 18399 18552
subst 18488 18556 18340 18595 18596
subst 18555 18486 18340 18597 18552
+ 1 18174
= 18475 18599
refl 18481
law 18601
subst 18600 151 2579 18570 18602
subst 18485 18182 18403 18448 18603
subst 18485 18403 18340 18407 18604
subst 18485 18340 18486 18598 18605
subst 18485 18486 18482 18554 18606
mp 18483 18484 18607
intro 18608
mp 18479 18480 18609
intro 18610
mp 17972 3027 18611
intro 18612
gen 18613
mp 2346 3027 18614
intro 18615
dne 18616
mp 17961 3027 18617
intro 18618
gen 18619
mp 2349 3027 18620
intro 18621
dne 18622
intro 18623
gen 18624
gen 18625
gen 18626
gen 18627
mp 2578 18474 18628
intro 18629
+ 14293 1358
= 18631 2550
imp 18632 89
all 18633
imp 18634 89
imp 18635 89
all 18636
imp 18637 89
+ 14293 1360
= 2549 18639
imp 18640 89
all 18641
imp 18642 89
imp 18643 89
all 18644
imp 18645 89
+ 11685 1463
+ 12515 1081
= 18647 18648
imp 18649 89
all 18650
imp 18651 89
imp 18652 89
all 18653
imp 18654 89
+ 12515 1463
= 18656 1474
imp 18657 89
all 18658
imp 18659 89
imp 18660 89
all 18661
imp 18662 89
= 18647 1474
imp 18664 89
all 18665
imp 18666 89
imp 18667 89
all 18668
imp 18669 89
imp 18663 18670
imp 18655 18671
+ 524 369
+ 18673 2454
= 18674 2479
imp 18675 89
all 18676
imp 18677 89
imp 18678 89
all 18679
imp 18680 89
= 18674 2487
imp 18682 89
all 18683
imp 18684 89
imp 18685 89
all 18686
imp 18687 89
imp 18005 18688
imp 18681 18689
all 18690
spec 18026 140 18027
spec 18691 18 18692
spec 18672 25 18693
+ 517 17
+ 18695 1463
+ 3797 1081
= 18696 18697
imp 18698 89
all 18699
imp 18700 89
imp 18701 89
all 18702
imp 18703 89
imp 18038 18704
+ 524 17
+ 18706 2454
+ 2364 2456
= 18707 18708
imp 18709 89
all 18710
imp 18711 89
imp 18712 89
all 18713
imp 18714 89
imp 18056 18715
all 18716
+ 138 3890
+ 2364 3616
= 18718 18719
imp 18720 89
all 18721
imp 18722 89
imp 18723 89
all 18724
imp 18725 89
imp 18022 18726
all 18727
all 18728
spec 2529 132 3027
spec 18729 117 18730
spec 18717 17 18731
spec 18705 5 18732
mp 2539 18733 3027
mp 18646 18694 18734
+ 2330 1463
+ 2333 1081
= 18736 18737
imp 18738 89
all 18739
imp 18740 89
imp 18741 89
all 18742
imp 18743 89
imp 18094 18744
+ 16718 2454
+ 2333 2456
= 18746 18747
imp 18748 89
all 18749
imp 18750 89
imp 18751 89
all 18752
imp 18753 89
imp 18112 18754
all 18755
+ 2330 3890
+ 2333 3616
= 18757 18758
imp 18759 89
all 18760
imp 18761 89
imp 18762 89
all 18763
imp 18764 89
imp 18022 18765
all 18766
all 18767
spec 2359 132 3027
spec 18768 5 18769
spec 18756 1 18770
spec 18745 17 18771
mp 2547 18772 3027
mp 18638 18735 18773
intro 18774
intro 18775
gen 18776
gen 18777
gen 18778
gen 18779
gen 18780
mp 2564 18630 18781
intro 18782
+ 2548 3228
= 18784 18639
imp 18785 89
all 18786
imp 18787 89
spec 18653 5 3027
spec 18786 1 3027
= 18784 1
+ 2342 17
+ 18189 117
= 18793 1
+ 2343 17
+ 18193 117
= 18796 1
+ 13522 2333
= 1 18631
= 18631 1
+ 2333 13522
+ 14253 18226
= 18802 1
+ 17 18268
+ 117 18308
+ 18226 118
= 18805 18806
+ 5 133
= 11820 18808
all 18809
spec 34 17 3027
spec 18810 13522 18811
spec 18807 117 18812
+ 17 18322
+ 132 18226
+ 117 18815
= 18816 118
refl 18814
law 18818
subst 18817 18322 18268 18323 18819
spec 15734 13522 15735
subst 18803 18814 18804 18820 18821
subst 18803 18804 18798 18813 18822
+ 14253 1358
= 18824 15733
refl 2334
law 18826
subst 18825 981 13522 18236 18827
+ 1 1358
= 18631 18829
refl 2518
law 18831
subst 18830 2364 2333 14298 18832
subst 18800 2334 18801 18828 18833
subst 18800 18801 18798 18823 18834
subst 18799 2518 18798 18835 18832
+ 18268 17
+ 18270 117
= 18838 1
+ 13522 2364
+ 18226 14293
= 18841 18308
refl 18840
law 18843
subst 18842 2364 2333 14298 18844
+ 18270 1
+ 18226 133
= 18846 18847
+ 18534 1
+ 18533 8
= 18849 18850
all 18851
spec 23 13522 3027
spec 18852 117 18853
spec 18848 17 18854
subst 18839 18840 18798 18845 18855
= 18796 16937
refl 18795
law 18858
subst 18857 2343 18268 18328 18859
subst 18797 18837 18798 18856 18860
subst 18797 18798 2518 18836 18861
= 18793 16937
refl 18792
law 18864
subst 18863 2342 2343 3027 18865
subst 18794 18795 2518 18862 18866
+ 18342 2330
= 1 18793
+ 18343 17
+ 18346 117
= 18871 1
+ 18342 138
+ 18345 2548
= 18874 18384
refl 18873
law 18876
subst 18875 138 2330 13041 18877
+ 18346 1
+ 18345 3470
= 18879 18880
+ 18586 1
+ 18585 8
= 18882 18883
all 18884
spec 23 18342 3027
spec 18885 132 18886
spec 18881 17 18887
subst 18872 18873 18868 18878 18888
subst 18863 2342 18343 18399 18865
subst 18794 18870 18868 18889 18890
subst 18869 18792 18868 18891 18865
+ 2330 18342
+ 11681 18345
= 18894 1
+ 17 18343
+ 117 18384
+ 18345 118
= 18897 18898
spec 18810 18342 18811
spec 18899 132 18900
+ 17 18392
+ 369 18345
+ 117 18903
= 18904 118
refl 18902
law 18906
subst 18905 18392 18343 18393 18907
+ 11681 1
= 18909 12680
spec 11822 132 11823
spec 18910 18342 18911
subst 18895 18902 18896 18908 18912
subst 18895 18896 18868 18901 18913
+ 11681 3228
= 18915 18909
refl 2332
law 18917
subst 18916 2331 18342 18395 18918
+ 1 3228
= 18784 18920
refl 2517
law 18922
subst 18921 138 2330 13041 18923
subst 18791 2332 18893 18919 18924
subst 18791 18893 18868 18914 18925
subst 18791 18868 18792 18892 18926
subst 18791 18792 2518 18867 18927
mp 2519 18790 18928
intro 18929
mp 18788 18789 18930
intro 18931
mp 18655 3027 18932
intro 18933
gen 18934
mp 2346 3027 18935
intro 18936
dne 18937
mp 18646 3027 18938
intro 18939
gen 18940
mp 2349 3027 18941
intro 18942
dne 18943
intro 18944
gen 18945
gen 18946
gen 18947
gen 18948
mp 2530 18783 18949
intro 18950
imp 1495 7930
imp 18952 89
imp 18953 89
imp 794 18954
imp 18955 89
imp 18956 89
imp 779 18957
imp 18958 89
imp 18959 89
all 18960
imp 18961 89
imp 18962 89
all 18963
imp 18964 89
imp 18965 89
all 18966
imp 18967 89
imp 18968 89
all 18969
imp 18970 89
imp 1550 1320
imp 18971 18972
all 18973
all 18974
all 18975
all 18976
imp 2514 18977
all 18978
imp 1112 3070
all 18980
all 18981
all 18982
all 18983
all 18984
imp 18985 8059
imp 18986 89
imp 18987 89
imp 794 18988
imp 18989 89
imp 18990 89
imp 779 18991
imp 18992 89
imp 18993 89
all 18994
imp 18995 89
imp 18996 89
all 18997
imp 18998 89
imp 18999 89
all 19000
imp 19001 89
imp 19002 89
all 19003
imp 19004 89
imp 18985 1917
imp 19006 89
imp 19007 89
imp 794 19008
imp 19009 89
imp 19010 89
imp 779 19011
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
imp 19022 89
all 19023
imp 19024 89
imp 19025 1320
imp 19005 19026
all 19027
all 19028
all 19029
all 19030
ind 2514
= 132 1
= 1423 766
imp 19034 89
all 19035
imp 19036 89
+ 771 524
= 132 19038
imp 19039 89
all 19040
imp 19041 89
imp 19042 89
imp 19037 19043
imp 19044 89
imp 19045 1914
imp 19046 89
imp 19047 89
imp 8031 19048
imp 19049 89
imp 19050 89
imp 794 19051
imp 19052 89
imp 19053 89
imp 779 19054
imp 19055 89
imp 19056 89
all 19057
imp 19058 89
imp 19059 89
all 19060
imp 19061 89
imp 19062 89
all 19063
imp 19064 89
imp 19065 89
all 19066
imp 19067 89
imp 19068 5496
imp 8163 1917
imp 19070 89
imp 19071 89
imp 794 19072
imp 19073 89
imp 19074 89
imp 779 19075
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
imp 19086 89
all 19087
imp 19088 89
imp 19089 1940
all 19090
spec 1943 132 3027
spec 19091 5 19092
spec 19069 1 19093
mp 19025 19094 3027
mp 1939 19095 5204
intro 19096
dne 19097
refl 5
law 19099
subst 1222 5 51 19098 19100
imp 8031 8178
imp 19102 89
imp 19103 89
imp 794 19104
imp 19105 89
imp 19106 89
imp 779 19107
imp 19108 89
imp 19109 89
all 19110
imp 19111 89
imp 19112 89
all 19113
imp 19114 89
imp 19115 89
all 19116
imp 19117 89
imp 19118 89
all 19119
imp 19120 89
imp 19121 8201
spec 19091 117 19092
spec 19122 17 19123
mp 19005 19124 3027
mp 8157 19125 8237
intro 19126
dne 19127
subst 19033 51 5 19101 19128
mp 1316 3027 19129
= 117 1
mp 1939 19095 5196
intro 19132
dne 19133
subst 2044 1 0 19134 4757
mp 8157 19125 8722
intro 19136
dne 19137
subst 19131 0 1 19135 19138
mp 1317 19130 19139
intro 19140
intro 19141
intro 19142
gen 19143
gen 19144
gen 19145
gen 19146
mp 19031 19032 19147
= 795 695
imp 19149 89
all 19150
imp 19151 89
imp 19152 89
imp 16697 19153
imp 19154 89
+ 1802 3890
+ 524 3616
= 19156 19157
imp 19158 89
all 19159
imp 19160 89
imp 19161 89
all 19162
imp 19163 89
+ 1813 3890
= 19165 11415
imp 19166 89
all 19167
imp 19168 89
imp 19169 89
all 19170
imp 19171 89
imp 19172 89
imp 19164 19173
imp 19174 89
imp 19175 89
imp 19155 19176
imp 19177 89
imp 19178 89
imp 8403 19179
imp 19180 89
imp 19181 89
all 19182
imp 19183 89
imp 19184 89
all 19185
imp 8811 2712
all 19187
all 19188
all 19189
all 19190
all 19191
imp 19192 8852
imp 19193 89
imp 19194 89
imp 794 19195
imp 19196 89
imp 19197 89
imp 779 19198
imp 19199 89
imp 19200 89
all 19201
imp 19202 89
imp 19203 89
all 19204
imp 19205 89
imp 19206 89
all 19207
imp 19208 89
imp 19209 89
all 19210
imp 19211 89
= 1423 728
imp 19213 89
all 19214
imp 19215 89
imp 3768 89
imp 19216 19217
imp 19218 89
+ 695 4216
= 8776 19220
imp 19221 89
all 19222
imp 19223 89
imp 19224 89
all 19225
imp 19226 89
+ 132 4216
= 8785 19228
imp 19229 89
all 19230
imp 19231 89
imp 19232 89
all 19233
imp 19234 89
imp 19235 89
imp 19227 19236
imp 19237 89
imp 19238 89
imp 19219 19239
imp 19240 89
imp 19241 89
imp 8480 19242
imp 19243 89
imp 19244 89
all 19245
imp 19246 89
imp 19247 89
all 19248
imp 19249 89
imp 19212 19250
imp 8947 1043
all 19252
all 19253
all 19254
all 19255
all 19256
imp 19257 8988
imp 19258 89
imp 19259 89
imp 794 19260
imp 19261 89
imp 19262 89
imp 779 19263
imp 19264 89
imp 19265 89
all 19266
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
imp 3784 8907
imp 19278 89
+ 369 1128
= 8910 19280
imp 19281 89
all 19282
imp 19283 89
imp 19284 89
all 19285
imp 19286 89
imp 19287 8928
imp 19288 89
imp 19289 89
imp 19279 19290
imp 19291 89
imp 19292 89
imp 8589 19293
imp 19294 89
imp 19295 89
all 19296
imp 19297 89
imp 19298 89
all 19299
imp 19300 89
imp 19277 19301
all 19302
imp 1679 2968
all 19304
all 19305
all 19306
all 19307
all 19308
imp 19309 1720
imp 19310 89
imp 19311 89
imp 794 19312
imp 19313 89
imp 19314 89
imp 779 19315
imp 19316 89
imp 19317 89
all 19318
imp 19319 89
imp 19320 89
all 19321
imp 19322 89
imp 19323 89
all 19324
imp 19325 89
imp 19326 89
all 19327
imp 19328 89
imp 8640 9071
imp 19330 89
imp 19331 89
all 19332
imp 19333 89
imp 19334 89
all 19335
imp 19336 89
imp 19329 19337
all 19338
all 19339
spec 1841 369 3027
spec 19340 132 19341
spec 19303 117 19342
spec 19251 17 19343
mp 18971 19344 3027
= 918 1113
imp 19346 89
all 19347
imp 19348 89
imp 4609 89
imp 19349 19350
imp 19351 89
+ 524 1128
= 8910 19353
imp 19354 89
all 19355
imp 19356 89
imp 19357 89
all 19358
imp 19359 89
+ 517 1128
= 8919 19361
imp 19362 89
all 19363
imp 19364 89
imp 19365 89
all 19366
imp 19367 89
imp 19368 89
imp 19360 19369
imp 19370 89
imp 19371 89
imp 19352 19372
imp 19373 89
imp 19374 89
imp 8589 19375
imp 19376 89
imp 19377 89
all 19378
imp 19379 89
imp 19380 89
all 19381
= 1405 8956
imp 19383 89
all 19384
imp 19385 89
+ 8961 695
= 132 19387
imp 19388 89
all 19389
imp 19390 89
imp 19391 89
imp 19386 19392
imp 19393 89
= 1423 8971
imp 19395 89
all 19396
imp 19397 89
+ 8976 524
= 17 19399
imp 19400 89
all 19401
imp 19402 89
imp 19403 89
imp 19398 19404
imp 19405 89
imp 19406 89
imp 19394 19407
imp 19408 89
imp 19409 89
imp 19257 19410
imp 19411 89
imp 19412 89
imp 794 19413
imp 19414 89
imp 19415 89
imp 779 19416
imp 19417 89
imp 19418 89
all 19419
imp 19420 89
imp 19421 89
all 19422
imp 19423 89
imp 19424 89
all 19425
imp 19426 89
imp 19427 89
all 19428
imp 19429 89
= 795 5963
imp 19431 89
all 19432
imp 19433 89
imp 19434 2968
all 19435
all 19436
all 19437
all 19438
all 19439
s 1675
* 19441 117
s 19442
= 4732 19443
imp 19444 89
all 19445
imp 19446 89
* 1 19443
+ 19448 728
= 132 19449
imp 19450 89
all 19451
imp 19452 89
imp 19453 89
imp 19447 19454
imp 19455 89
* 19441 5
s 19457
= 795 19458
imp 19459 89
all 19460
imp 19461 89
* 1 19458
+ 19463 369
= 17 19464
imp 19465 89
all 19466
imp 19467 89
imp 19468 89
imp 19462 19469
imp 19470 89
imp 19471 89
imp 19456 19472
imp 19473 89
imp 19474 89
imp 19440 19475
imp 19476 89
imp 19477 89
imp 794 19478
imp 19479 89
imp 19480 89
imp 779 19481
imp 19482 89
imp 19483 89
all 19484
imp 19485 89
imp 19486 89
all 19487
imp 19488 89
imp 19489 89
all 19490
imp 19491 89
imp 19492 89
all 19493
imp 19494 89
= 918 5354
imp 19496 89
all 19497
imp 19498 89
+ 5359 517
= 132 19500
imp 19501 89
all 19502
imp 19503 89
imp 19504 89
imp 19499 19505
imp 19506 89
imp 19507 11044
imp 19508 89
imp 19509 89
imp 9972 19510
imp 19511 89
imp 19512 89
imp 794 19513
imp 19514 89
imp 19515 89
imp 779 19516
imp 19517 89
imp 19518 89
all 19519
imp 19520 89
imp 19521 89
all 19522
imp 19523 89
imp 19524 89
all 19525
imp 19526 89
imp 19527 89
all 19528
imp 19529 89
imp 6873 9043
imp 19531 89
= 9047 9268
imp 19533 89
all 19534
imp 19535 89
imp 19536 89
all 19537
imp 19538 89
imp 19539 9065
imp 19540 89
imp 19541 89
imp 19532 19542
imp 19543 89
imp 19544 89
imp 19530 19545
imp 19546 89
imp 19547 89
all 19548
imp 19549 89
imp 19550 89
all 19551
imp 19552 89
imp 19495 19553
= 795 7400
imp 19555 89
all 19556
imp 19557 89
imp 19558 3589
all 19559
all 19560
all 19561
all 19562
all 19563
s 5287
* 19565 117
s 19566
= 918 19567
imp 19568 89
all 19569
imp 19570 89
* 1 19567
+ 19572 517
= 132 19573
imp 19574 89
all 19575
imp 19576 89
imp 19577 89
imp 19571 19578
imp 19579 89
* 19565 5
s 19581
= 795 19582
imp 19583 89
all 19584
imp 19585 89
* 1 19582
+ 19587 369
= 17 19588
imp 19589 89
all 19590
imp 19591 89
imp 19592 89
imp 19586 19593
imp 19594 89
imp 19595 89
imp 19580 19596
imp 19597 89
imp 19598 89
imp 19564 19599
imp 19600 89
imp 19601 89
imp 794 19602
imp 19603 89
imp 19604 89
imp 779 19605
imp 19606 89
imp 19607 89
all 19608
imp 19609 89
imp 19610 89
all 19611
imp 19612 89
imp 19613 89
all 19614
imp 19615 89
imp 19616 89
all 19617
imp 19618 89
imp 10168 11090
imp 19620 89
imp 19621 89
imp 794 19622
imp 19623 89
imp 19624 89
imp 779 19625
imp 19626 89
imp 19627 89
all 19628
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
imp 19639 9169
imp 19640 89
imp 19641 89
all 19642
imp 19643 89
imp 19644 89
all 19645
imp 19646 89
imp 19619 19647
all 19648
imp 1679 4178
all 19650
all 19651
all 19652
all 19653
all 19654
imp 19655 1720
imp 19656 89
imp 19657 89
imp 794 19658
imp 19659 89
imp 19660 89
imp 779 19661
imp 19662 89
imp 19663 89
all 19664
imp 19665 89
imp 19666 89
all 19667
imp 19668 89
imp 19669 89
all 19670
imp 19671 89
imp 19672 89
all 19673
imp 19674 89
imp 1398 4479
all 19676
all 19677
all 19678
all 19679
all 19680
imp 19681 1768
imp 19682 89
imp 19683 89
imp 794 19684
imp 19685 89
imp 19686 89
imp 779 19687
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
imp 19698 89
all 19699
imp 19700 89
imp 19701 9691
imp 19702 89
imp 19703 89
all 19704
imp 19705 89
imp 19706 89
all 19707
imp 19708 89
imp 19675 19709
all 19710
all 19711
spec 1841 524 3027
spec 19712 517 19713
spec 19649 117 19714
spec 19554 17 19715
mp 19430 19716 3027
imp 2652 89
imp 7569 19718
imp 19719 89
= 524 369
imp 19721 7570
imp 19722 89
= 1127 19353
imp 19724 89
all 19725
imp 19726 89
imp 19727 89
all 19728
imp 19729 89
= 1137 19361
imp 19731 89
all 19732
imp 19733 89
imp 19734 89
all 19735
imp 19736 89
imp 19737 89
imp 19730 19738
imp 19739 89
+ 728 1128
= 1127 19741
imp 19742 89
all 19743
imp 19744 89
imp 19745 89
all 19746
imp 19747 89
= 1137 8911
imp 19749 89
all 19750
imp 19751 89
imp 19752 89
all 19753
imp 19754 89
imp 19755 89
imp 19748 19756
imp 19757 89
= 1405 1113
imp 19759 89
all 19760
imp 19761 89
imp 8902 89
imp 19762 19763
imp 19764 89
= 4732 1125
imp 19766 89
all 19767
imp 19768 89
imp 4781 89
imp 19769 19770
imp 19771 89
imp 6873 4213
imp 19773 89
+ 10741 9046
+ 1113 4506
= 19775 19776
imp 19777 89
all 19778
imp 19779 89
imp 19780 89
all 19781
imp 19782 89
+ 10750 9046
= 19784 9260
imp 19785 89
all 19786
imp 19787 89
imp 19788 89
all 19789
imp 19790 89
imp 19791 89
imp 19783 19792
imp 19793 89
= 19775 9268
imp 19795 89
all 19796
imp 19797 89
imp 19798 89
all 19799
imp 19800 89
= 19784 16218
imp 19802 89
all 19803
imp 19804 89
imp 19805 89
all 19806
imp 19807 89
imp 19808 89
imp 19801 19809
imp 19810 89
= 695 517
imp 19812 4714
imp 19813 89
imp 19811 19814
imp 19794 19815
imp 19774 19816
imp 19772 19817
= 5352 1560
imp 19819 89
all 19820
imp 19821 89
imp 9497 89
imp 19822 19823
imp 19824 89
+ 2453 1854
+ 1125 1856
= 19826 19827
imp 19828 89
all 19829
imp 19830 89
imp 19831 89
all 19832
imp 19833 89
+ 2466 1854
= 19835 9500
imp 19836 89
all 19837
imp 19838 89
imp 19839 89
all 19840
imp 19841 89
imp 19842 89
imp 19834 19843
imp 19844 89
= 19826 1857
imp 19846 89
all 19847
imp 19848 89
imp 19849 89
all 19850
imp 19851 89
= 19835 1866
imp 19853 89
all 19854
imp 19855 89
imp 19856 89
all 19857
imp 19858 89
imp 19859 89
imp 19852 19860
imp 19861 89
= 728 5
imp 19863 6849
imp 19864 89
imp 19862 19865
imp 19845 19866
imp 1853 19867
imp 19825 19868
all 19869
= 5552 796
imp 19871 89
all 19872
imp 19873 89
imp 19874 9664
imp 19875 89
+ 10827 1576
+ 1560 1578
= 19877 19878
imp 19879 89
all 19880
imp 19881 89
imp 19882 89
all 19883
imp 19884 89
+ 10836 1576
= 19886 9677
imp 19887 89
all 19888
imp 19889 89
imp 19890 89
all 19891
imp 19892 89
imp 19893 89
imp 19885 19894
imp 19895 89
= 19877 1579
imp 19897 89
all 19898
imp 19899 89
imp 19900 89
all 19901
imp 19902 89
= 19886 1588
imp 19904 89
all 19905
imp 19906 89
imp 19907 89
all 19908
imp 19909 89
imp 19910 89
imp 19903 19911
imp 19912 89
= 1113 5
imp 19914 1318
imp 19915 89
imp 19913 19916
imp 19896 19917
imp 1575 19918
imp 19876 19919
all 19920
all 19921
+ 10899 3041
= 19923 9762
imp 19924 89
all 19925
imp 19926 89
imp 19927 89
all 19928
imp 19929 89
+ 10908 3041
= 19931 9771
imp 19932 89
all 19933
imp 19934 89
imp 19935 89
all 19936
imp 19937 89
imp 19938 89
imp 19930 19939
imp 19940 89
= 19923 3044
imp 19942 89
all 19943
imp 19944 89
imp 19945 89
all 19946
imp 19947 89
= 19931 3053
imp 19949 89
all 19950
imp 19951 89
imp 19952 89
all 19953
imp 19954 89
imp 19955 89
imp 19948 19956
imp 19957 89
imp 19958 1320
imp 19941 19959
imp 3040 19960
imp 9760 19961
all 19962
all 19963
all 19964
+ 10947 879
+ 369 881
= 19966 19967
imp 19968 89
all 19969
imp 19970 89
imp 19971 89
all 19972
imp 19973 89
+ 10956 879
+ 132 881
= 19975 19976
imp 19977 89
all 19978
imp 19979 89
imp 19980 89
all 19981
imp 19982 89
imp 19983 89
imp 19974 19984
imp 19985 89
= 19966 882
imp 19987 89
all 19988
imp 19989 89
imp 19990 89
all 19991
imp 19992 89
= 19975 893
imp 19994 89
all 19995
imp 19996 89
imp 19997 89
all 19998
imp 19999 89
imp 20000 89
imp 19993 20001
imp 20002 89
imp 20003 1320
imp 19986 20004
imp 873 20005
imp 10896 20006
all 20007
all 20008
all 20009
all 20010
+ 2453 2683
+ 369 2685
= 20012 20013
imp 20014 89
all 20015
imp 20016 89
imp 20017 89
all 20018
imp 20019 89
+ 2466 2683
+ 132 2685
= 20021 20022
imp 20023 89
all 20024
imp 20025 89
imp 20026 89
all 20027
imp 20028 89
imp 20029 89
imp 20020 20030
imp 20031 89
= 20012 2686
imp 20033 89
all 20034
imp 20035 89
imp 20036 89
all 20037
imp 20038 89
= 20021 2695
imp 20040 89
all 20041
imp 20042 89
imp 20043 89
all 20044
imp 20045 89
imp 20046 89
imp 20039 20047
imp 20048 89
imp 20049 1320
imp 20032 20050
imp 2682 20051
imp 10945 20052
all 20053
all 20054
all 20055
all 20056
all 20057
spec 2507 728 3027
spec 20058 117 20059
spec 20011 17 20060
spec 19965 524 20061
spec 19922 517 20062
spec 19870 369 20063
spec 19818 132 20064
mp 19765 20065 3027
mp 19352 20066 3027
mp 19758 20067 3027
+ 1812 10740
+ 20069 9046
= 20070 9268
imp 20071 89
all 20072
imp 20073 89
imp 20074 89
all 20075
imp 20076 89
+ 17 874
+ 20078 9046
+ 524 4506
= 20079 20080
imp 20081 89
all 20082
imp 20083 89
imp 20084 89
all 20085
imp 20086 89
imp 20087 89
imp 20077 20088
imp 20089 89
imp 9972 10094
imp 20091 89
imp 20092 89
imp 794 20093
imp 20094 89
imp 20095 89
imp 779 20096
imp 20097 89
imp 20098 89
all 20099
imp 20100 89
imp 20101 89
all 20102
imp 20103 89
imp 20104 89
all 20105
imp 20106 89
imp 20107 89
all 20108
imp 20109 89
= 1423 5354
imp 20111 89
all 20112
imp 20113 89
+ 5359 524
= 132 20115
imp 20116 89
all 20117
imp 20118 89
imp 20119 89
imp 20114 20120
imp 20121 89
imp 20122 11044
imp 20123 89
imp 20124 89
imp 9972 20125
imp 20126 89
imp 20127 89
imp 794 20128
imp 20129 89
imp 20130 89
imp 779 20131
imp 20132 89
imp 20133 89
all 20134
imp 20135 89
imp 20136 89
all 20137
imp 20138 89
imp 20139 89
all 20140
imp 20141 89
imp 20142 89
all 20143
imp 20144 89
imp 19131 89
imp 2653 20146
imp 20147 89
imp 20145 20148
imp 20110 20149
imp 10168 10244
imp 20151 89
imp 20152 89
imp 794 20153
imp 20154 89
imp 20155 89
imp 779 20156
imp 20157 89
imp 20158 89
all 20159
imp 20160 89
imp 20161 89
all 20162
imp 20163 89
imp 20164 89
all 20165
imp 20166 89
imp 20167 89
all 20168
imp 20169 89
imp 19033 89
imp 6562 20171
imp 20172 89
imp 19639 20173
imp 20170 20174
all 20175
imp 10318 10391
imp 20177 89
imp 20178 89
imp 794 20179
imp 20180 89
imp 20181 89
imp 779 20182
imp 20183 89
imp 20184 89
all 20185
imp 20186 89
imp 20187 89
all 20188
imp 20189 89
imp 20190 89
all 20191
imp 20192 89
imp 20193 89
all 20194
imp 20195 89
imp 10366 6585
imp 20196 20197
all 20198
all 20199
imp 10482 5997
imp 20201 89
imp 20202 89
imp 794 20203
imp 20204 89
imp 20205 89
imp 779 20206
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
imp 10530 1320
imp 20220 20221
all 20222
all 20223
all 20224
spec 20225 117 3027
spec 20200 17 20226
spec 20176 5 20227
spec 20150 1 20228
mp 8541 20229 3027
mp 8589 20230 3027
mp 1319 20231 11233
intro 20232
dne 20233
subst 2167 117 5 20234 6674
+ 890 1801
+ 20236 9046
= 20237 9268
imp 20238 89
all 20239
imp 20240 89
imp 20241 89
all 20242
imp 20243 89
+ 132 1812
+ 20245 9046
= 20246 20080
imp 20247 89
all 20248
imp 20249 89
imp 20250 89
all 20251
imp 20252 89
imp 20253 89
imp 20244 20254
imp 20255 89
mp 1319 20231 11178
intro 20257
dne 20258
subst 1202 17 1 20259 3647
subst 20256 1 17 20260 3027
subst 20090 5 117 20235 20261
mp 19740 20068 20262
intro 20263
mp 19371 3027 3027
intro 20265
intro 20266
mp 19373 3027 20267
intro 20268
dne 20269
mp 19371 20264 20270
intro 20271
mp 19352 3027 3027
intro 20273
intro 20274
mp 19373 3027 20275
intro 20276
dne 20277
mp 19352 20272 20278
intro 20279
mp 19374 3027 3027
intro 20281
intro 20282
mp 19376 3027 20283
intro 20284
dne 20285
mp 19374 20280 20286
intro 20287
mp 8589 3027 3027
intro 20289
intro 20290
mp 19376 3027 20291
intro 20292
dne 20293
mp 8589 20288 20294
intro 20295
mp 19377 20296 3027
mp 19723 3027 20297
intro 20298
gen 20299
mp 19379 3027 20300
intro 20301
dne 20302
mp 19720 3027 20303
intro 20304
gen 20305
mp 19382 19717 20306
intro 20307
dne 20308
intro 20309
mp 19175 3027 3027
intro 20311
intro 20312
mp 19177 3027 20313
intro 20314
dne 20315
mp 19175 20310 20316
intro 20317
mp 19155 3027 3027
intro 20319
intro 20320
mp 19177 3027 20321
intro 20322
dne 20323
mp 19155 20318 20324
intro 20325
mp 19178 3027 3027
intro 20327
intro 20328
mp 19180 3027 20329
intro 20330
dne 20331
mp 19178 20326 20332
intro 20333
mp 8403 3027 3027
intro 20335
intro 20336
mp 19180 3027 20337
intro 20338
dne 20339
mp 8403 20334 20340
intro 20341
mp 19181 20342 3027
mp 2656 3027 20343
intro 20344
gen 20345
mp 19183 3027 20346
intro 20347
dne 20348
mp 10786 3027 20349
intro 20350
gen 20351
mp 19186 19345 20352
intro 20353
dne 20354
intro 20355
intro 20356
gen 20357
gen 20358
gen 20359
gen 20360
intro 20361
gen 20362
mp 18979 19148 20363
gen 20364
mp 2516 18951 20365
intro 20366
+ 517 3890
= 20368 11358
imp 20369 89
all 20370
imp 20371 89
imp 20372 89
all 20373
imp 20374 89
imp 1077 19033
imp 19152 20376
imp 20375 20377
spec 11381 117 11382
spec 20378 5 20379
= 18105 17772
imp 20381 89
all 20382
imp 20383 89
imp 20384 89
all 20385
imp 20386 89
= 20368 17878
imp 20388 89
all 20389
imp 20390 89
imp 20391 89
all 20392
imp 20393 89
imp 16278 20375
imp 20394 20395
+ 524 3986
= 20397 11439
imp 20398 89
all 20399
imp 20400 89
imp 20401 89
all 20402
imp 20403 89
= 20397 11370
imp 20405 89
all 20406
imp 20407 89
imp 20408 89
all 20409
imp 20410 89
imp 11377 20411
imp 20404 20412
all 20413
spec 16414 117 16415
spec 20414 877 20415
spec 20396 5 20416
spec 17886 117 17887
mp 2464 3027 3027
intro 20419
intro 20420
mp 2477 3027 20421
intro 20422
dne 20423
mp 2464 20418 20424
mp 20387 20417 20425
mp 2486 20426 16424
mp 18112 20380 20427
mp 2432 20428 16675
mp 2443 3027 3027
intro 20430
intro 20431
mp 2449 3027 20432
intro 20433
dne 20434
mp 2443 20429 20435
mp 1316 3027 20436
+ 132 2454
= 20438 2487
imp 20439 89
all 20440
imp 20441 89
imp 20442 89
all 20443
imp 20444 89
+ 369 3890
= 20446 11358
imp 20447 89
all 20448
imp 20449 89
imp 20450 89
all 20451
imp 20452 89
imp 1077 19131
imp 4295 20454
imp 20453 20455
spec 11381 17 11382
spec 20456 1 20457
= 20438 16466
imp 20459 89
all 20460
imp 20461 89
imp 20462 89
all 20463
imp 20464 89
= 20446 16573
imp 20466 89
all 20467
imp 20468 89
imp 20469 89
all 20470
imp 20471 89
imp 16572 20453
imp 20472 20473
+ 517 3986
= 20475 11439
imp 20476 89
all 20477
imp 20478 89
imp 20479 89
all 20480
imp 20481 89
= 20475 11370
imp 20483 89
all 20484
imp 20485 89
imp 20486 89
all 20487
imp 20488 89
imp 11377 20489
imp 20482 20490
all 20491
spec 16414 17 16415
spec 20492 891 20493
spec 20474 1 20494
spec 16581 17 16582
mp 2475 3027 3027
intro 20497
intro 20498
mp 2477 3027 20499
intro 20500
dne 20501
mp 2475 20496 20502
mp 20465 20495 20503
mp 2494 20504 16635
mp 20445 20458 20505
mp 2436 20506 17907
mp 2447 3027 3027
intro 20508
intro 20509
mp 2449 3027 20510
intro 20511
dne 20512
mp 2447 20507 20513
mp 1317 20437 20514
intro 20515
intro 20516
intro 20517
intro 20518
intro 20519
gen 20520
gen 20521
gen 20522
gen 20523
gen 20524
gen 20525
gen 20526
mp 2508 20367 20527
intro 20528
= 2531 1361
imp 20530 89
all 20531
imp 20532 89
imp 20533 89
all 20534
imp 20535 89
= 18031 1815
imp 20537 89
all 20538
imp 20539 89
imp 20540 89
all 20541
imp 20542 89
+ 369 1463
= 20544 1815
imp 20545 89
all 20546
imp 20547 89
imp 20548 89
all 20549
* 695 138
+ 524 20551
= 20552 2457
imp 20553 89
all 20554
imp 20555 89
spec 11420 140 3027
* 524 140
+ 517 20558
* 524 25
+ 132 20560
= 20559 20561
spec 20554 25 3027
= 20552 1
* 524 117
+ 517 20565
+ 20566 1463
* 695 132
+ 524 20568
* 695 17
+ 20569 20570
= 20571 1
+ 369 18057
+ 20573 1463
* 695 117
+ 517 20575
+ 20576 20570
= 20577 1
+ 20544 18057
+ 517 20570
+ 20580 20575
= 20581 1
+ 1815 18057
+ 18105 20575
= 20584 1
+ 18533 132
+ 3709 20586
* 695 140
+ 369 20588
= 1 20589
= 20589 1
+ 3709 18533
+ 132 20592
* 5 695
* 117 695
+ 20594 20595
+ 369 20596
= 20597 1
+ 132 18533
+ 3709 20599
+ 369 20595
+ 20594 20601
+ 20594 1
= 20602 20603
spec 13039 18533 13040
refl 20600
law 20606
subst 20604 20599 20586 20605 20607
+ 369 20603
+ 20594 3470
= 20609 20610
spec 11608 3709 11609
spec 20611 18533 20612
subst 20598 20600 20587 20608 20613
= 20589 3470
= 20588 1
* 524 42
* 695 2391
= 20618 1
+ 1081 18057
+ 2454 20575
= 20621 1
+ 3709 18057
+ 20594 20575
= 20624 20603
spec 3714 17 3715
refl 20623
law 20627
subst 20625 18057 18533 20626 20628
+ 1 20575
= 20621 20630
refl 20620
law 20632
subst 20631 1081 3709 3716 20633
subst 20622 20623 20592 20629 20634
* 695 8
+ 2454 2456
= 20636 20637
spec 3893 1 3894
spec 20638 17 20639
subst 20619 20620 20592 20635 20640
= 20588 2456
= 118 16937
spec 15 17 3027
spec 20643 1 20644
refl 20560
law 20646
subst 20642 25 42 20645 20647
subst 20616 20617 20592 20641 20648
refl 20561
law 20650
subst 20615 20560 20592 20649 20651
subst 20591 20593 20587 20614 20652
subst 20590 20561 20587 20653 20651
+ 3709 132
+ 20655 18533
+ 20594 369
+ 20657 20595
= 20658 1
+ 20657 1
= 20660 20610
* 17 728
+ 20662 5
+ 20663 1
+ 20662 8
= 20664 20665
all 20666
spec 23 3709 3027
spec 20667 132 20668
spec 20661 18533 20669
subst 20659 20600 20587 20608 20670
+ 20655 18057
+ 20657 20575
= 20673 20660
refl 20672
law 20675
subst 20674 18057 18533 20626 20676
= 20584 20630
= 18105 1
+ 132 3709
spec 13039 3709 13040
= 18105 3470
refl 1815
law 20683
subst 20682 1081 3709 3716 20684
subst 20679 20680 20655 20681 20685
refl 20583
law 20687
subst 20678 1815 20655 20686 20688
subst 20585 20672 20656 20677 20689
subst 20585 20656 20587 20671 20690
subst 20585 20587 20561 20654 20691
= 20581 20630
refl 20579
law 20694
subst 20693 20544 1815 3027 20695
subst 20582 20583 20561 20692 20696
* 5 524
+ 18533 369
+ 20698 20699
= 1 20581
+ 20698 369
+ 20702 18533
* 17 695
+ 20704 517
+ 20705 20595
= 20706 1
+ 369 18533
+ 20698 20708
+ 517 20595
+ 20704 20710
+ 20704 1
= 20711 20712
spec 11688 18533 11689
refl 20709
law 20715
subst 20713 20708 20699 20714 20716
+ 20705 1
+ 20704 4536
= 20718 20719
* 117 728
+ 20721 5
+ 20722 1
+ 20721 8
= 20723 20724
all 20725
spec 23 20698 3027
spec 20726 369 20727
spec 20720 18533 20728
subst 20707 20709 20700 20717 20729
+ 20702 18057
+ 20705 20575
= 20732 20718
refl 20731
law 20734
subst 20733 18057 18533 20626 20735
= 20580 1
+ 369 20698
spec 11688 20698 11689
= 20580 4536
spec 3714 5 3715
refl 20544
law 20742
subst 20740 1463 20698 20741 20743
subst 20737 20738 20702 20739 20744
subst 20693 20544 20702 20745 20695
subst 20582 20731 20703 20736 20746
subst 20582 20703 20700 20730 20747
subst 20701 20579 20700 20748 20695
+ 20699 20698
+ 20595 517
+ 20751 20704
= 20752 1
+ 18533 20702
+ 20595 20712
+ 20595 1
+ 20704 20756
= 20755 20757
* 132 728
+ 20759 8
+ 20759 1
+ 5 20761
= 20760 20762
all 20763
spec 34 18533 3027
spec 20764 20698 20765
spec 20758 369 20766
+ 18533 20738
+ 517 20704
+ 20595 20769
= 20770 20756
refl 20768
law 20772
subst 20771 20738 20702 20739 20773
+ 20751 1
+ 20595 4536
= 20775 20776
+ 20759 5
+ 20778 1
= 20779 20760
all 20780
spec 23 18533 3027
spec 20781 369 20782
spec 20777 20698 20783
subst 20753 20768 20754 20774 20784
subst 20753 20754 20700 20767 20785
+ 20699 1463
+ 20751 20570
= 20788 20775
refl 20787
law 20790
subst 20789 1463 20698 20741 20791
+ 1 20570
= 20577 20793
= 20576 1
= 20576 4536
refl 20573
law 20797
subst 20796 18057 18533 20626 20798
subst 20795 20708 20699 20714 20799
refl 20574
law 20801
subst 20794 20573 20699 20800 20802
subst 20578 20787 20750 20792 20803
subst 20578 20750 20700 20786 20804
subst 20578 20700 20579 20749 20805
subst 20578 20579 20561 20697 20806
= 20571 20793
refl 20567
law 20809
subst 20808 20566 20573 3027 20810
subst 20572 20574 20561 20807 20811
+ 18585 517
+ 20698 20813
= 1 20571
+ 20813 20698
* 132 695
+ 20817 524
+ 20818 20704
= 20819 1
+ 20698 517
+ 18585 20821
+ 20817 20712
+ 20817 1
+ 20704 20824
= 20823 20825
* 369 728
+ 20827 8
+ 20827 1
+ 5 20829
= 20828 20830
all 20831
spec 34 18585 3027
spec 20832 20698 20833
spec 20826 517 20834
+ 517 20698
+ 18585 20836
+ 524 20704
+ 20817 20838
= 20839 20824
spec 4816 20698 4817
refl 20837
law 20842
subst 20840 20836 20821 20841 20843
+ 20818 1
+ 20817 4544
= 20845 20846
+ 20827 5
+ 20848 1
= 20849 20828
all 20850
spec 23 18585 3027
spec 20851 517 20852
spec 20847 20698 20853
subst 20820 20837 20822 20844 20854
subst 20820 20822 20814 20835 20855
+ 20813 1463
+ 20818 20570
= 20858 20845
refl 20857
law 20860
subst 20859 1463 20698 20741 20861
= 20569 1
+ 517 18585
spec 4816 18585 4817
= 20569 4544
spec 3714 117 3715
refl 20566
law 20868
subst 20866 20565 18585 20867 20869
subst 20863 20864 20813 20865 20870
subst 20808 20566 20813 20871 20810
subst 20572 20857 20816 20862 20872
subst 20572 20816 20814 20856 20873
subst 20815 20567 20814 20874 20810
+ 20698 18585
+ 517 20876
+ 20704 20817
+ 524 20878
= 20879 1
+ 20698 20864
+ 524 20817
+ 20704 20882
= 20883 20712
refl 20881
law 20885
subst 20884 20864 20813 20865 20886
+ 524 20712
+ 20704 4544
= 20888 20889
spec 9876 20698 9877
spec 20890 18585 20891
subst 20880 20881 20814 20887 20892
= 20552 4544
= 20551 1
* 524 2391
* 695 2330
= 20897 1
+ 1463 20565
+ 20570 20568
= 20900 1
+ 20698 20565
+ 20704 20568
= 20903 20712
refl 20902
law 20905
subst 20904 20565 18585 20867 20906
+ 1 20568
= 20900 20908
refl 20899
law 20910
subst 20909 1463 20698 20741 20911
subst 20901 20902 20876 20907 20912
* 695 25
+ 20570 2456
= 20914 20915
spec 3893 5 3894
spec 20916 117 20917
subst 20898 20899 20876 20913 20918
= 20551 2456
spec 14296 5 14297
refl 20558
law 20922
subst 20920 140 2391 20921 20923
subst 20895 20896 20876 20919 20924
refl 20559
law 20926
subst 20894 20558 20876 20925 20927
subst 20564 20877 20814 20893 20928
subst 20564 20814 20567 20875 20929
subst 20564 20567 20561 20812 20930
mp 20562 20563 20931
intro 20932
mp 20556 20557 20933
intro 20934
mp 11422 3027 20935
intro 20936
gen 20937
mp 20547 3027 20938
intro 20939
dne 20940
mp 11356 3027 20941
intro 20942
gen 20943
mp 20550 3027 20944
intro 20945
dne 20946
mp 20543 3027 20947
intro 20948
gen 20949
mp 2346 3027 20950
intro 20951
dne 20952
mp 20536 3027 20953
intro 20954
gen 20955
mp 2349 3027 20956
intro 20957
dne 20958
intro 20959
intro 20960
gen 20961
gen 20962
gen 20963
gen 20964
mp 2428 20529 20965
intro 20966
imp 269 1317
imp 126 20968
spec 219 5 3027
spec 20969 1 20970
+ 5 132
= 670 20972
imp 20973 89
all 20974
imp 20975 89
imp 20976 126
imp 2422 20977
+ 5 369
= 174 20979
imp 20980 89
all 20981
imp 20982 89
imp 20983 113
imp 2547 20984
all 20985
spec 2399 17 3027
spec 20986 5 20987
spec 20978 1 20988
mp 1251 20989 3027
= 118 2391
imp 20991 89
all 20992
imp 20993 89
= 670 132
imp 20995 89
all 20996
imp 20997 89
imp 640 4799
imp 20998 20999
= 567 17
imp 21001 89
all 21002
imp 21003 89
= 567 5
imp 21005 89
all 21006
imp 21007 89
imp 113 21008
imp 21004 21009
all 21010
spec 130 6 3027
spec 21011 17 21012
spec 21000 42 21013
mp 745 21014 3027
spec 20992 1 3027
mp 3722 21016 20645
intro 21017
mp 20994 21015 21018
mp 2395 20990 21019
mp 113 20971 21020
= 7 2333
imp 21022 89
all 21023
imp 21024 89
= 174 20972
imp 21026 89
all 21027
imp 21028 89
imp 21029 113
imp 2415 21030
spec 20986 1 20987
spec 21031 5 21032
+ 17 2331
+ 132 981
= 21034 21035
imp 21036 89
all 21037
imp 21038 89
imp 21039 89
all 21040
imp 21041 89
imp 2422 21042
+ 17 1358
= 21044 1361
imp 21045 89
all 21046
imp 21047 89
imp 21048 89
all 21049
imp 21050 89
imp 2547 21051
all 21052
spec 1263 17 3027
spec 21053 5 21054
spec 21043 1 21055
mp 1251 21056 3027
mp 1260 21033 21057
= 118 2333
imp 21059 89
all 21060
imp 21061 89
imp 640 191
imp 1952 21063
+ 5 17
spec 4802 17 4803
spec 21064 21065 21066
mp 428 21067 3027
= 18 21065
spec 21060 5 3027
spec 20643 5 20644
mp 21069 21070 21071
intro 21072
mp 21062 21068 21073
mp 21025 21058 21074
mp 209 21021 21075
intro 21076
intro 21077
intro 21078
gen 21079
gen 21080
gen 21081
mp 2406 20967 21082
intro 21083
= 174 17
imp 21085 89
all 21086
imp 21087 89
spec 186 5 3027
+ 2391 1
= 21090 17
imp 21091 89
all 21092
imp 21093 89
= 670 2330
imp 21095 89
all 21096
imp 21097 89
+ 2330 1
= 21099 5
imp 21100 89
all 21101
imp 21102 89
imp 21103 4799
imp 21098 21104
spec 21011 42 21012
spec 21105 5 21106
mp 2395 21107 3027
imp 191 21103
imp 2415 21109
+ 16718 1
= 21111 5
imp 21112 89
all 21113
imp 21114 89
imp 191 21115
imp 2547 21116
all 21117
spec 2389 17 3027
spec 21118 1 21119
spec 21110 5 21120
mp 1260 21121 21057
imp 277 428
spec 564 5 3027
spec 21123 1 21124
mp 205 21125 3027
mp 384 21122 21126
mp 21094 21108 21127
mp 21088 21089 21128
intro 21129
dne 21130
intro 21131
intro 21132
gen 21133
gen 21134
gen 21135
mp 2400 21084 21136
intro 21137
= 25 173
imp 21139 89
all 21140
imp 21141 89
= 118 288
imp 21143 89
all 21144
imp 21145 89
imp 4799 126
imp 21146 21147
= 133 17
imp 21149 89
all 21150
imp 21151 89
imp 113 640
imp 21152 21153
all 21154
spec 130 5 3027
spec 21155 6 21156
spec 21148 1 21157
spec 107 5 3027
mp 21142 21158 21159
mp 191 21160 3027
= 15733 17
imp 21162 89
all 21163
imp 21164 89
= 164 17
imp 21166 89
all 21167
imp 21168 89
= 15733 140
imp 21170 89
all 21171
imp 21172 89
+ 12301 1
= 21174 138
imp 21175 89
all 21176
imp 21177 89
= 139 5
imp 21179 89
all 21180
imp 21181 89
= 21174 5
imp 21183 89
all 21184
imp 21185 89
imp 21182 21186
imp 21178 21187
= 13882 17
imp 21189 89
all 21190
imp 21191 89
= 13882 5
imp 21193 89
all 21194
imp 21195 89
imp 113 21196
imp 21192 21197
all 21198
spec 130 2333 3027
spec 21199 25 21200
spec 21188 5 21201
= 118 117
imp 21203 89
all 21204
imp 21205 89
= 133 132
imp 21207 89
all 21208
imp 21209 89
= 3470 5
imp 21211 89
all 21212
imp 21213 89
= 21174 11818
imp 21215 89
all 21216
imp 21217 89
imp 21214 21218
imp 21210 21219
= 3470 369
imp 21221 89
all 21222
imp 21223 89
+ 3797 1
= 21225 480
imp 21226 89
all 21227
imp 21228 89
imp 113 21229
imp 21224 21230
all 21231
= 4536 117
imp 21233 89
all 21234
imp 21235 89
+ 18695 1
= 21237 140
imp 21238 89
all 21239
imp 21240 89
imp 113 21241
imp 21236 21242
all 21243
all 21244
spec 149 17 3027
spec 21245 17 21246
spec 21232 117 21247
spec 21220 1 21248
spec 97 17 3027
mp 21206 21249 21250
= 1243 5
imp 21252 89
all 21253
imp 21254 89
= 981 5
imp 21256 89
all 21257
imp 21258 89
imp 197 21214
imp 21259 21260
spec 2293 117 3027
spec 21261 1 21262
+ 138 981
= 2342 21264
imp 21265 89
all 21266
imp 21267 89
imp 21268 89
all 21269
imp 21270 89
imp 21271 21255
imp 21255 21271
imp 21273 89
imp 21272 21274
+ 3797 1360
= 2531 21276
imp 21277 89
all 21278
imp 21279 89
imp 21280 89
all 21281
imp 21282 89
imp 21283 21259
imp 21259 21283
imp 21285 89
imp 21284 21286
imp 21287 89
+ 117 1463
+ 2364 1081
= 21289 21290
imp 21291 89
all 21292
imp 21293 89
imp 21294 89
all 21295
imp 21296 89
= 1360 5
imp 21298 89
all 21299
imp 21300 89
imp 21297 21301
imp 21301 21297
imp 21303 89
imp 21302 21304
imp 21305 89
all 21306
spec 2379 117 3027
spec 21307 17 21308
spec 21288 1 21309
mp 21272 3027 3027
intro 21311
intro 21312
mp 21275 21310 21313
intro 21314
dne 21315
= 2531 1370
imp 21317 89
all 21318
imp 21319 89
imp 21320 89
all 21321
imp 21322 89
= 1 140
refl 25
law 21325
subst 21324 25 5 3027 21326
subst 21323 5 25 21327 3027
mp 21271 21316 21328
mp 21255 21263 21329
mp 197 21330 3027
mp 640 21251 21331
mp 21173 21202 21332
= 140 1
imp 21334 21182
spec 115 25 3027
spec 21335 5 21336
mp 110 21337 3027
mp 21169 21333 21338
intro 21339
imp 21008 20146
spec 194 17 3027
spec 21341 5 21342
mp 4795 21343 3027
+ 17 0
+ 117 0
= 21346 1
= 21346 118
refl 21345
law 21349
subst 21348 0 1 4758 21350
subst 21347 25 5 3027 21351
= 1 21346
add0 17
law 21354
subst 21353 21345 17 21355 21350
subst 19131 21345 5 21352 21356
mp 37 21344 21357
intro 21358
mp 197 21340 21359
mp 21165 3027 21360
intro 21361
gen 21362
mp 112 21161 21363
intro 21364
dne 21365
intro 21366
intro 21367
gen 21368
gen 21369
gen 21370
mp 2390 21138 21371
intro 21372
+ 0 1243
= 1252 21374
imp 21375 89
all 21376
imp 21377 89
imp 21378 89
all 21379
imp 21380 89
+ 0 981
= 21034 21382
imp 21383 89
all 21384
imp 21385 89
imp 21386 89
all 21387
imp 21388 89
imp 21389 21255
spec 2328 17 3027
spec 21390 1 21391
+ 2364 1241
+ 21346 1243
= 21393 21394
imp 21395 89
all 21396
imp 21397 89
imp 21398 89
all 21399
imp 21400 89
+ 2333 2331
+ 21345 981
= 21402 21403
imp 21404 89
all 21405
imp 21406 89
imp 21407 89
all 21408
imp 21409 89
= 2407 21382
imp 21411 89
all 21412
imp 21413 89
imp 21414 89
all 21415
imp 21416 89
imp 21410 21417
+ 2330 1358
+ 2333 1360
= 21419 21420
imp 21421 89
all 21422
imp 21423 89
imp 21424 89
all 21425
imp 21426 89
= 18193 1361
imp 21428 89
all 21429
imp 21430 89
imp 21431 89
all 21432
imp 21433 89
imp 21427 21434
all 21435
imp 18744 18094
all 21437
all 21438
spec 2354 17 3027
spec 21439 1 21440
spec 21436 0 21441
spec 21418 5 21442
+ 14293 2331
= 21444 2408
imp 21445 89
all 21446
imp 21447 89
imp 21448 89
all 21449
imp 21450 89
= 1 21345
add0 5
law 21453
refl 3909
law 21455
subst 21452 3909 5 21454 21456
refl 8
law 21458
spec 21043 8 21055
mp 2372 21460 3027
subst 21042 8 8 21459 21461
subst 21451 5 3909 21457 21462
mp 21401 21443 21463
mp 21381 21392 21464
intro 21465
mp 2373 3027 21466
= 21393 1253
imp 21468 89
all 21469
imp 21470 89
imp 21471 89
all 21472
imp 21473 89
+ 14293 981
= 21034 21475
imp 21476 89
all 21477
imp 21478 89
imp 21479 89
all 21480
imp 21481 89
imp 21451 21482
spec 21053 8 21054
spec 21483 5 21484
+ 132 0
+ 21486 981
= 21034 21487
imp 21488 89
all 21489
imp 21490 89
imp 21491 89
all 21492
imp 21493 89
imp 21417 21410
imp 21434 21427
all 21496
all 18745
all 21498
spec 2359 17 3027
spec 21499 1 21500
spec 21497 0 21501
spec 21495 5 21502
imp 21255 21389
spec 2362 17 3027
spec 21504 1 21505
mp 2308 21506 3027
mp 21381 21503 21507
subst 21494 8 8 21459 21508
subst 21451 3909 5 21454 21509
mp 21474 21485 21510
intro 21511
mp 2374 21467 21512
intro 21513
gen 21514
gen 21515
gen 21516
mp 2380 21373 21517
intro 21518
= 1242 21374
imp 21520 89
all 21521
imp 21522 89
imp 21523 89
all 21524
imp 21525 89
* 117 0
+ 17 21527
= 21528 2319
imp 21529 89
all 21530
imp 21531 89
spec 21524 0 3027
+ 0 70
= 17925 21534
spec 21530 1 3027
= 21528 1
= 153 1
+ 0 153
= 1 21539
= 21539 1
+ 0 18210
spec 3 18210 3027
= 21539 2
refl 21534
law 21545
subst 21544 70 18210 18258 21546
subst 21541 21542 18210 21543 21547
subst 21540 21534 18210 21548 21546
subst 21538 18210 21534 21549 18258
= 1 153
refl 70
law 21552
subst 21551 70 5 3027 21553
subst 1317 70 21534 21550 21554
= 21528 25
mul0 17
law 21557
refl 17925
law 21559
subst 21556 17924 0 21558 21560
subst 21537 3909 5 21454 21561
subst 21537 5 21534 21555 21562
mp 21535 21536 21563
intro 21564
mp 21532 21533 21565
intro 21566
mp 21526 3027 21567
intro 21568
gen 21569
mp 2289 3027 21570
intro 21571
dne 21572
intro 21573
gen 21574
gen 21575
mp 2363 21519 21576
intro 21577
+ 11681 1358
+ 14253 1360
= 21579 21580
imp 21581 89
all 21582
imp 21583 89
imp 21584 89
all 21585
imp 21586 89
+ 13570 1463
+ 12301 1081
= 21588 21589
imp 21590 89
all 21591
imp 21592 89
imp 21593 89
all 21594
imp 21595 89
= 18915 21580
imp 21597 89
all 21598
imp 21599 89
spec 21594 5 3027
spec 21598 1 3027
= 18915 1
+ 17 2342
+ 117 18189
= 21605 1
+ 17 2343
+ 117 18193
= 21608 1
= 1 18824
= 18824 1
subst 21611 18801 18798 18823 18828
subst 21610 2334 18798 21612 18827
= 21608 118
refl 21607
law 21615
subst 21614 2343 18268 18328 21616
subst 21609 18804 18798 18813 21617
subst 21609 18798 2334 21613 21618
= 21605 118
refl 21604
law 21621
subst 21620 2342 2343 3027 21622
subst 21606 21607 2334 21619 21623
= 1 21605
subst 21620 2342 18343 18399 21622
subst 21606 18896 18868 18901 21626
subst 21625 21604 18868 21627 21622
subst 21603 18893 18868 18914 18919
subst 21603 18868 21604 21628 21629
subst 21603 21604 2334 21624 21630
mp 2335 21602 21631
intro 21632
mp 21600 21601 21633
intro 21634
mp 21596 3027 21635
intro 21636
gen 21637
mp 2346 3027 21638
intro 21639
dne 21640
mp 21587 3027 21641
intro 21642
gen 21643
mp 2349 3027 21644
intro 21645
dne 21646
intro 21647
gen 21648
gen 21649
gen 21650
gen 21651
mp 2360 21578 21652
intro 21653
= 18189 2532
imp 21655 89
all 21656
imp 21657 89
spec 18036 5 3027
spec 21656 1 3027
= 21604 21607
+ 1 18189
+ 1 18193
= 21662 21663
= 18189 18193
imp 21664 21665
+ 1 20566
= 21667 13
= 20566 5
imp 21668 21669
all 21670
spec 46 2342 3027
spec 21671 2343 21672
spec 21666 17 21673
= 1 21608
subst 21675 21607 18798 21618 21616
subst 21611 18798 21607 21676 21612
subst 21603 2334 21607 21677 3027
= 1 18915
subst 21679 2332 18868 21629 18918
subst 21606 18868 2332 21680 21627
subst 21606 2332 21607 21678 21681
mp 21661 21674 21682
mp 2344 21660 21683
intro 21684
mp 21658 21659 21685
intro 21686
mp 18038 3027 21687
intro 21688
gen 21689
mp 2337 3027 21690
intro 21691
dne 21692
mp 2539 3027 21693
intro 21694
gen 21695
mp 2340 3027 21696
intro 21697
dne 21698
intro 21699
gen 21700
gen 21701
gen 21702
gen 21703
mp 2355 21654 21704
intro 21705
= 1243 117
imp 21707 89
all 21708
imp 21709 89
+ 117 151
= 1243 21711
imp 21712 89
all 21713
imp 21714 89
= 1243 151
imp 21716 89
all 21717
imp 21718 89
= 981 11818
imp 21720 89
all 21721
imp 21722 89
= 981 132
imp 21724 89
all 21725
imp 21726 89
imp 21723 21727
imp 21259 21728
= 1360 18
imp 21730 89
all 21731
imp 21732 89
= 1360 17
imp 21734 89
all 21735
imp 21736 89
imp 21733 21737
imp 21301 21738
all 21739
spec 2317 117 3027
spec 21740 17 21741
spec 21729 153 21742
= 153 153
spec 21717 5 3027
refl 153
law 21746
mp 21744 21745 21747
intro 21748
mp 21719 21743 21749
= 243 1342
spec 21713 1 3027
= 1241 1
= 1 21711
refl 1342
law 21755
subst 21754 1342 2319 3027 21756
+ 0 1241
= 1 21758
= 21758 1
+ 0 13253
spec 3 13253 3027
= 21758 2
spec 18497 1 18498
refl 2319
law 21765
subst 21763 243 13253 21764 21766
subst 21760 21761 13253 21762 21767
subst 21759 2319 13253 21768 21766
subst 21753 13253 2319 21769 21764
subst 21753 2319 1342 21757 21770
mp 21751 21752 21771
intro 21772
mp 21715 21750 21773
mp 21710 3027 21774
intro 21775
gen 21776
mp 2322 3027 21777
intro 21778
dne 21779
mp 247 3027 21780
intro 21781
gen 21782
mp 2325 3027 21783
intro 21784
dne 21785
intro 21786
gen 21787
gen 21788
mp 2329 21706 21789
intro 21790
= 243 21065
imp 21792 89
all 21793
imp 21794 89
= 1243 17
imp 21796 89
all 21797
imp 21798 89
= 1243 18
imp 21800 89
all 21801
imp 21802 89
imp 21803 21255
imp 21799 21804
= 981 17
imp 21806 89
all 21807
imp 21808 89
= 981 18
imp 21810 89
all 21811
imp 21812 89
imp 21813 21259
imp 21809 21814
all 21815
spec 2312 17 3027
spec 21816 1 21817
spec 21805 5 21818
mp 2308 21819 3027
spec 3722 1 3723
subst 21255 8 13 21821 3027
mp 21795 21820 21822
intro 21823
intro 21824
gen 21825
gen 21826
gen 21827
mp 2318 21791 21828
intro 21829
= 1243 2364
imp 21831 89
all 21832
= 981 117
imp 21834 89
all 21835
imp 21836 89
+ 14293 1
= 21838 132
imp 21839 89
all 21840
imp 21841 89
subst 1202 17 0 3027 3647
spec 92 132 3027
subst 21301 0 17 21843 21844
intro 21845
= 118 0
imp 21847 89
all 21848
imp 21849 89
spec 2299 17 3027
= 15733 8708
imp 21852 89
all 21853
imp 21854 89
+ 0 5
= 11819 21856
imp 21857 89
all 21858
imp 21859 89
= 133 0
imp 21861 89
all 21862
imp 21863 89
imp 21860 21864
= 11786 18
imp 21866 89
all 21867
imp 21868 89
= 3470 17
imp 21870 89
all 21871
imp 21872 89
imp 21869 21873
all 21874
spec 171 17 3027
spec 21875 0 21876
spec 21865 117 21877
= 21838 8708
imp 21879 89
all 21880
imp 21881 89
= 15733 14293
imp 21883 89
all 21884
imp 21885 89
= 21174 12515
imp 21887 89
all 21888
imp 21889 89
+ 12515 1
= 21891 5
imp 21892 89
all 21893
imp 21894 89
imp 21895 21186
imp 21890 21896
+ 0 117
spec 21199 2364 21200
spec 21897 21898 21899
= 2333 2364
= 14253 1
imp 21902 21186
spec 115 2333 3027
spec 21903 2364 21904
= 1 14293
refl 2364
law 21907
subst 21906 2364 2333 14298 21908
mp 21901 21905 21909
mp 21886 21900 21910
= 133 8708
imp 21912 89
all 21913
imp 21914 89
= 21891 369
imp 21916 89
all 21917
imp 21918 89
imp 21214 21895
imp 21919 21920
+ 12517 1
= 21922 17
imp 21923 89
all 21924
imp 21925 89
= 21922 5
imp 21927 89
all 21928
imp 21929 89
imp 113 21930
imp 21926 21931
all 21932
spec 130 2364 3027
spec 21933 117 21934
spec 21921 21898 21935
mp 21842 21936 3027
= 117 21898
imp 19033 21214
spec 115 117 3027
spec 21939 21898 21940
= 1 8708
spec 3 117 3027
refl 21898
law 21944
subst 21942 21898 117 21943 21945
mp 21938 21941 21946
mp 21915 21937 21947
mp 21882 21911 21948
mp 21855 21878 21949
mp 21850 21851 21950
mp 1201 21846 21951
intro 21952
+ 2331 1
= 21954 132
imp 21955 89
all 21956
imp 21957 89
= 21838 2331
imp 21959 89
all 21960
imp 21961 89
= 21891 3228
imp 21963 89
all 21964
imp 21965 89
+ 3228 1
= 21967 5
imp 21968 89
all 21969
imp 21970 89
imp 21971 21895
imp 21966 21972
spec 21933 1243 21934
spec 21973 117 21974
= 2364 1243
= 14293 1
imp 21977 21895
spec 115 2364 3027
spec 21978 1243 21979
= 1 2331
refl 1243
law 21982
subst 21981 1243 2364 3027 21983
mp 21976 21980 21984
mp 21962 21975 21985
+ 18040 1
= 21987 132
imp 21988 89
all 21989
imp 21990 89
= 21954 18040
imp 21992 89
all 21993
imp 21994 89
= 21967 18216
imp 21996 89
all 21997
imp 21998 89
+ 18216 1
= 22000 5
imp 22001 89
all 22002
imp 22003 89
imp 22004 21971
imp 21999 22005
+ 20565 1
= 22007 17
imp 22008 89
all 22009
imp 22010 89
= 22007 5
imp 22012 89
all 22013
imp 22014 89
imp 113 22015
imp 22011 22016
all 22017
spec 130 1243 3027
spec 22018 1241 22019
spec 22006 117 22020
= 4536 517
imp 22022 89
all 22023
imp 22024 89
= 21967 1358
imp 22026 89
all 22027
imp 22028 89
imp 113 22029
imp 22025 22030
= 4544 524
imp 22032 89
all 22033
imp 22034 89
+ 18057 1
= 22036 1463
imp 22037 89
all 22038
imp 22039 89
imp 113 22040
imp 22035 22041
all 22042
= 3750 117
imp 22044 89
all 22045
imp 22046 89
+ 20570 1
= 22048 153
imp 22049 89
all 22050
imp 22051 89
imp 113 22052
imp 22047 22053
all 22054
all 22055
spec 162 132 3027
spec 22056 132 22057
spec 22043 1 22058
spec 22031 5 22059
spec 97 132 3027
mp 21224 22060 22061
imp 277 269
spec 211 5 3027
spec 22063 1 22064
mp 205 22065 3027
mp 209 22062 22066
mp 21995 22021 22067
= 1241 117
= 18040 1
imp 22070 22004
spec 115 1241 3027
spec 22071 117 22072
mp 22069 22073 3027
mp 21991 22068 22074
mp 21958 21986 22075
mp 21842 21953 22076
mp 21837 3027 22077
intro 22078
= 1360 132
imp 22080 89
all 22081
imp 22082 89
spec 22081 1 3027
= 21035 14293
= 18829 11872
= 1358 132
imp 22086 22087
+ 1 18057
= 22089 13
= 18057 5
imp 22090 22091
all 22092
spec 46 981 3027
spec 22093 117 22094
spec 22088 132 22095
= 2531 1
+ 18040 981
+ 18216 1358
= 22099 1
* 369 25
* 517 140
= 22102 1
= 22102 1360
refl 22101
law 22105
subst 22104 25 5 3027 22106
subst 22103 2331 14293 3027 22107
= 1 22102
* 517 118
+ 18216 1360
= 22110 22111
* 524 8
+ 1463 1081
= 22113 22114
all 22115
spec 74 369 3027
spec 22116 17 22117
spec 22112 1 22118
subst 22109 22101 22098 22119 22106
subst 22100 22101 14293 22108 22120
= 2531 18829
= 1 18216
refl 18040
law 22124
subst 22123 18040 132 3027 22125
refl 21035
law 22127
subst 22122 132 18040 22126 22128
subst 22097 22098 14293 22121 22129
mp 22085 22096 22130
mp 21834 22084 22131
intro 22132
mp 22083 3027 22133
intro 22134
gen 22135
mp 112 3027 22136
intro 22137
dne 22138
mp 21837 3027 22139
intro 22140
mp 205 22079 22141
intro 22142
dne 22143
mp 21837 3027 22144
intro 22145
gen 22146
mp 21833 3027 22147
intro 22148
dne 22149
mp 21799 3027 22150
intro 22151
gen 22152
mp 246 3027 22153
intro 22154
dne 22155
intro 22156
intro 22157
gen 22158
gen 22159
gen 22160
mp 2313 21830 22161
intro 22162
spec 219 1 3027
spec 218 0 22164
mp 2298 22165 3027
mp 102 22166 4706
intro 22167
gen 22168
mp 2300 22163 22169
intro 22170
+ 153 1
= 22172 17
imp 22173 89
all 22174
imp 22175 89
= 118 153
imp 22177 89
all 22178
imp 22179 89
= 133 151
imp 22181 89
all 22182
imp 22183 89
= 152 5
imp 22185 89
all 22186
imp 22187 89
imp 22188 640
imp 22184 22189
imp 113 21214
imp 21873 22191
all 22192
spec 130 17 3027
spec 22193 70 22194
spec 22190 5 22195
= 133 1241
imp 22197 89
all 22198
imp 22199 89
imp 234 22200
spec 264 17 3027
spec 22201 1 22202
mp 196 3027 4773
intro 22204
mp 4701 4707 22205
mp 234 22203 22206
mp 22180 22196 22207
imp 21538 22188
spec 115 70 3027
spec 22209 5 22210
mp 2287 22211 3027
mp 22176 22208 22212
intro 22213
= 153 243
subst 22215 1 0 3027 21553
subst 21538 17924 0 21558 22216
subst 1317 70 0 22217 21554
mp 1221 3027 22218
intro 22219
mp 197 22214 22220
mp 122 3027 22221
intro 22222
gen 22223
mp 2289 3027 22224
intro 22225
dne 22226
intro 22227
intro 22228
gen 22229
gen 22230
mp 2294 22171 22231
intro 22232
imp 209 89
spec 564 1 3027
spec 563 5 22235
mp 22234 22236 3027
mp 191 3027 22237
intro 22238
dne 22239
intro 22240
gen 22241
gen 22242
mp 2286 22233 22243
intro 22244
+ 566 17
+ 22246 1
= 22247 140
imp 22248 89
all 22249
imp 22250 89
= 2272 22246
imp 22252 89
all 22253
imp 22254 89
s 2548
+ 22256 1
+ 568 117
= 22257 22258
imp 22259 89
all 22260
imp 22261 89
+ 22258 1
= 22263 5
imp 22264 89
all 22265
imp 22266 89
= 22257 5
imp 22268 89
all 22269
imp 22270 89
imp 22267 22271
imp 22262 22272
s 11685
+ 22274 1
= 22275 17
imp 22276 89
all 22277
imp 22278 89
= 22275 5
imp 22280 89
all 22281
imp 22282 89
imp 113 22283
imp 22279 22284
all 22285
+ 288 5
s 140
spec 130 22288 3027
spec 22286 22287 22289
spec 22273 25 22290
= 22288 22287
= 2271 1
imp 22293 22271
spec 115 22288 3027
spec 22294 22287 22295
= 1 22246
s 133
= 567 22298
spec 11 117 3027
spec 22299 5 22300
refl 22287
law 22302
subst 22297 22287 22288 22301 22303
mp 22292 22296 22304
mp 22255 22291 22305
= 795 132
imp 22307 89
all 22308
imp 22309 89
= 22263 11818
imp 22311 89
all 22312
imp 22313 89
imp 126 22314
imp 22310 22315
= 918 369
imp 22317 89
all 22318
imp 22319 89
+ 917 17
+ 22321 1
= 22322 480
imp 22323 89
all 22324
imp 22325 89
imp 113 22326
imp 22320 22327
all 22328
= 1423 117
imp 22330 89
all 22331
imp 22332 89
+ 1422 17
+ 22334 1
= 22335 140
imp 22336 89
all 22337
imp 22338 89
imp 113 22339
imp 22333 22340
all 22341
all 22342
spec 149 288 3027
spec 22343 17 22344
spec 22329 5 22345
spec 22316 1 22346
mp 2270 22347 3027
mp 113 22348 3027
mp 22251 22306 22349
intro 22350
intro 22351
gen 22352
gen 22353
gen 22354
gen 22355
mp 2282 22245 22356
intro 22357
imp 516 2237
all 22359
all 22360
= 118 566
imp 22362 89
all 22363
imp 22364 89
imp 2223 22365
imp 22361 22366
all 22367
all 22368
all 22369
imp 2265 22370
all 22371
= 7 0
imp 22373 89
all 22374
imp 22375 89
imp 330 22376
imp 516 22377
all 22378
all 22379
imp 2223 21850
imp 22380 22381
all 22382
all 22383
all 22384
ind 2265
s 13129
= 7 22387
imp 22388 89
all 22389
imp 22390 89
* 1 22387
+ 22392 5
= 117 22393
imp 22394 89
all 22395
imp 22396 89
imp 22397 89
imp 22391 22398
imp 22399 89
imp 22400 89
all 22401
imp 3414 89
all 22403
imp 22404 89
all 22405
spec 340 5 3027
spec 22406 1 22407
spec 338 0 22408
spec 186 1 3027
= 174 0
imp 22411 89
all 22412
imp 22413 89
imp 102 191
imp 22414 22415
spec 4802 0 4803
spec 22416 1 22417
= 221 369
imp 22419 89
all 22420
imp 22421 89
= 7 766
imp 22423 89
all 22424
imp 22425 89
+ 771 5
= 132 22427
imp 22428 89
all 22429
imp 22430 89
imp 22431 89
imp 22426 22432
imp 22433 89
imp 22434 22376
imp 22422 22435
imp 752 22376
imp 688 22437
all 22438
spec 22439 0 3027
spec 22436 1 22440
= 0 117
imp 22442 89
= 2 132
imp 22444 89
all 22445
imp 22446 89
spec 4703 117 4704
spec 102 117 3027
mp 22447 22448 22449
subst 196 0 117 3027 4772
mp 9958 3027 22451
intro 22452
mp 22443 22450 22453
mp 364 22441 22454
mp 22400 22455 3027
mp 22376 22418 22456
mp 102 22457 4706
mp 185 22410 22458
intro 22459
dne 22460
mp 21864 3027 22461
intro 22462
gen 22463
mp 22402 22409 22464
intro 22465
dne 22466
mp 21850 3027 22467
intro 22468
spec 102 0 3027
subst 2298 0 17 21843 22470
mp 21850 3027 22471
intro 22472
mp 8156 22469 22473
intro 22474
dne 22475
intro 22476
intro 22477
gen 22478
gen 22479
gen 22480
mp 22385 22386 22481
= 117 198
imp 22483 89
all 22484
spec 203 17 3027
mp 8156 22486 3027
= 133 568
imp 22488 89
all 22489
imp 22490 89
= 8 917
imp 22492 89
all 22493
imp 22494 89
subst 2167 117 198 3027 6674
= 174 566
imp 22497 89
all 22498
imp 22499 89
= 7 389
imp 22501 89
all 22502
imp 22503 89
* 1 389
+ 22505 5
= 517 22506
imp 22507 89
all 22508
imp 22509 89
imp 22510 89
imp 22504 22511
imp 22512 89
imp 3547 37
imp 22513 22514
imp 22500 22515
imp 2249 22516
all 22517
all 22518
all 22519
imp 752 6877
imp 591 22521
all 22522
all 22523
imp 330 1121
imp 516 22525
all 22526
all 22527
= 118 695
imp 22529 89
all 22530
imp 22531 89
imp 2223 22532
imp 22528 22533
all 22534
all 22535
all 22536
imp 330 4212
imp 516 22538
all 22539
all 22540
= 118 728
imp 22542 89
all 22543
imp 22544 89
imp 2223 22545
imp 22541 22546
all 22547
all 22548
all 22549
= 517 323
imp 22551 89
all 22552
imp 22553 89
imp 22554 89
imp 312 22555
imp 22556 89
imp 22557 4785
imp 22500 22558
all 22559
all 22560
= 670 568
imp 22562 89
all 22563
imp 22564 89
= 524 622
imp 22566 89
all 22567
imp 22568 89
imp 22569 89
imp 621 22570
imp 22571 89
= 524 648
imp 22573 89
all 22574
imp 22575 89
imp 22576 89
imp 646 22577
imp 22578 89
imp 22579 37
imp 22572 22580
imp 2113 22581
imp 22565 22582
all 22583
all 22584
all 22585
imp 22586 2129
imp 22561 22587
imp 22550 22588
imp 330 1850
imp 516 22590
all 22591
all 22592
= 118 1113
imp 22594 89
all 22595
imp 22596 89
imp 2223 22597
imp 22593 22598
all 22599
all 22600
all 22601
= 7 1406
imp 22603 89
all 22604
imp 22605 89
imp 330 22606
imp 2113 22607
all 22608
all 22609
= 670 1422
imp 22611 89
all 22612
imp 22613 89
imp 2245 22614
imp 22610 22615
imp 22602 22616
all 22617
imp 330 1572
imp 516 22619
all 22620
all 22621
= 118 1125
imp 22623 89
all 22624
imp 22625 89
imp 2223 22626
imp 22622 22627
all 22628
all 22629
all 22630
= 7 2816
imp 22632 89
all 22633
imp 22634 89
imp 330 22635
imp 2113 22636
all 22637
all 22638
= 670 919
imp 22640 89
all 22641
imp 22642 89
imp 2245 22643
imp 22639 22644
imp 22631 22645
all 22646
all 22647
spec 2255 132 3027
spec 22648 1 22649
spec 22618 17 22650
spec 22589 5 22651
mp 22537 22652 3027
imp 3547 4785
imp 745 22654
all 22655
all 22656
subst 22657 117 198 3027 3027
mp 22524 22653 22658
imp 533 37
imp 2166 22660
imp 1952 22661
imp 20998 22662
all 22663
all 22664
all 22665
subst 22666 117 198 3027 3027
mp 22520 22659 22667
subst 22495 198 117 22496 22668
mp 22491 3027 22669
intro 22670
gen 22671
mp 22485 22487 22672
intro 22673
dne 22674
mp 22365 3027 22675
intro 22676
= 8 568
imp 22678 89
all 22679
imp 22680 89
spec 102 288 3027
subst 22681 0 17 21843 22682
mp 22365 3027 22683
intro 22684
mp 8156 22677 22685
intro 22686
dne 22687
intro 22688
intro 22689
gen 22690
gen 22691
gen 22692
intro 22693
gen 22694
mp 22372 22482 22695
mp 2266 22358 22696
intro 22697
* 566 17
s 22699
= 7 22700
imp 22701 89
all 22702
imp 22703 89
* 1 22700
+ 22705 5
= 117 22706
imp 22707 89
all 22708
imp 22709 89
imp 22710 89
imp 22704 22711
imp 22712 89
imp 22713 89
all 22714
spec 338 17 22408
= 1 728
= 5 369
imp 22717 22718
imp 22717 89
imp 22720 109
imp 22721 89
imp 22719 22722
imp 22723 89
imp 22724 89
imp 1976 22725
imp 22726 89
imp 22727 89
all 22728
imp 22729 89
imp 330 22730
imp 1073 22731
all 22732
all 22733
imp 22734 89
all 22735
imp 22736 89
imp 22737 89
all 22738
* 288 695
s 22740
= 7 22741
imp 22742 89
all 22743
imp 22744 89
* 1 22741
+ 22746 5
= 728 22747
imp 22748 89
all 22749
imp 22750 89
imp 22751 89
imp 22745 22752
imp 22753 89
= 1 1113
imp 22755 2012
imp 22755 89
imp 22757 109
imp 22758 89
imp 22756 22759
imp 22760 89
imp 22761 89
imp 22754 22762
imp 22763 89
imp 22764 89
all 22765
imp 22766 89
imp 330 22767
imp 516 22768
all 22769
all 22770
imp 22771 89
all 22772
imp 22773 89
imp 22774 89
all 22775
imp 22776 89
= 1 1125
imp 22778 2012
imp 22778 89
imp 22780 109
imp 22781 89
imp 22779 22782
imp 22783 89
imp 22784 89
imp 2010 22785
imp 22786 89
imp 22787 89
all 22788
imp 22789 89
imp 330 22790
imp 516 22791
all 22792
all 22793
imp 22794 89
all 22795
imp 22796 89
imp 22797 89
all 22798
imp 22799 89
all 22800
* 288 1113
s 22802
= 7 22803
imp 22804 89
all 22805
imp 22806 89
* 1 22803
+ 22808 5
= 1125 22809
imp 22810 89
all 22811
imp 22812 89
imp 22813 89
imp 22807 22814
imp 22815 89
imp 22816 2019
imp 22817 89
imp 22818 89
all 22819
imp 22820 89
imp 330 22821
imp 516 22822
all 22823
all 22824
imp 22825 89
all 22826
imp 22827 89
imp 22828 89
all 22829
imp 22830 89
all 22831
all 22832
= 1560 2003
imp 22834 89
all 22835
imp 22836 89
imp 22837 89
imp 2001 22838
imp 22839 89
imp 22840 2019
imp 22841 89
imp 22842 89
all 22843
imp 22844 89
imp 330 22845
imp 516 22846
all 22847
all 22848
imp 22849 89
all 22850
imp 22851 89
imp 22852 89
all 22853
imp 22854 89
all 22855
all 22856
all 22857
spec 2059 17 3027
spec 22858 5 22859
spec 22833 132 22860
spec 22801 1 22861
spec 22777 117 22862
= 795 917
imp 22864 89
all 22865
imp 22866 89
= 918 1422
imp 22868 89
all 22869
imp 22870 89
imp 1073 2213
all 22872
all 22873
imp 2998 2218
imp 3768 22875
all 22876
all 22877
all 22878
imp 22879 89
imp 22874 22880
imp 22881 89
= 1423 6
imp 22883 89
all 22884
imp 22885 89
imp 4556 22886
spec 180 369 3027
spec 22887 517 22888
imp 3414 1121
imp 2998 22890
all 22891
all 22892
imp 1117 3439
imp 8906 22894
all 22895
all 22896
all 22897
imp 22898 4722
imp 22893 22899
imp 1117 22538
all 22901
all 22902
imp 4208 2218
imp 9042 22904
all 22905
all 22906
all 22907
= 3750 728
imp 22909 89
all 22910
imp 22911 89
imp 22908 22912
imp 22903 22913
all 22914
spec 22601 369 3027
spec 22915 5 22916
spec 22900 1 22917
mp 22874 22918 3027
mp 22879 22919 3027
mp 4577 22889 22920
intro 22921
mp 22879 3027 3027
intro 22923
intro 22924
mp 22881 3027 22925
intro 22926
dne 22927
mp 22879 22922 22928
intro 22929
mp 22874 3027 3027
intro 22931
intro 22932
mp 22881 3027 22933
intro 22934
dne 22935
mp 22874 22930 22936
intro 22937
* 917 132
s 22939
= 670 22940
imp 22941 89
all 22942
imp 22943 89
* 1 22940
+ 22945 117
= 369 22946
imp 22947 89
all 22948
imp 22949 89
imp 22950 89
imp 22944 22951
imp 22952 89
= 670 1406
imp 22954 89
all 22955
imp 22956 89
imp 4789 2189
imp 22957 22958
all 22959
all 22960
all 22961
imp 533 22606
imp 6881 22963
all 22964
all 22965
imp 704 22635
imp 4789 22967
all 22968
all 22969
= 670 2816
imp 22971 89
all 22972
imp 22973 89
= 174 2816
imp 22975 89
all 22976
imp 22977 89
imp 737 37
imp 22754 22979
imp 22978 22980
imp 22974 22981
all 22982
all 22983
all 22984
* 1422 369
s 22986
= 7 22987
imp 22988 89
all 22989
imp 22990 89
* 1 22987
+ 22992 5
= 517 22993
imp 22994 89
all 22995
imp 22996 89
imp 22997 89
imp 22991 22998
imp 22999 89
imp 22755 2071
imp 23001 22759
imp 23002 89
imp 23003 89
imp 22754 23004
imp 23005 89
imp 23006 89
all 23007
imp 23008 89
imp 752 23009
imp 2998 23010
all 23011
all 23012
imp 752 1121
imp 2998 23014
all 23015
all 23016
imp 1117 22515
imp 8906 23018
all 23019
all 23020
all 23021
imp 23022 89
imp 23017 23023
imp 23024 89
imp 23013 23025
imp 23000 23026
imp 22985 23027
imp 22970 23028
imp 22978 2118
all 23030
all 23031
= 670 4367
imp 23033 89
all 23034
imp 23035 89
= 174 4367
imp 23037 89
all 23038
imp 23039 89
imp 23040 2146
imp 23036 23041
all 23042
all 23043
all 23044
* 919 517
s 23046
= 7 23047
imp 23048 89
all 23049
imp 23050 89
* 1 23047
+ 23052 5
= 524 23053
imp 23054 89
all 23055
imp 23056 89
imp 23057 89
imp 23051 23058
imp 23059 89
imp 3547 2179
imp 1117 23061
all 23062
all 23063
imp 3547 1269
imp 1117 23065
all 23066
all 23067
imp 4208 22661
imp 9042 23069
all 23070
all 23071
all 23072
imp 23073 89
imp 23068 23074
imp 23075 89
imp 23064 23076
imp 23060 23077
imp 23045 23078
imp 23032 23079
all 23080
imp 2144 2117
imp 2113 23082
all 23083
all 23084
* 173 1113
s 23086
= 7 23087
imp 23088 89
all 23089
imp 23090 89
* 1 23087
+ 23092 5
= 1125 23093
imp 23094 89
all 23095
imp 23096 89
imp 23097 89
imp 23091 23098
imp 23099 89
imp 23100 37
imp 22816 23101
imp 2129 23102
imp 2125 23103
all 23104
all 23105
all 23106
imp 22816 2174
imp 23108 89
imp 23109 89
all 23110
imp 23111 89
imp 533 23112
imp 516 23113
all 23114
all 23115
imp 23116 2197
imp 1976 23117
imp 23107 23118
imp 23085 23119
all 23120
all 23121
imp 23100 2117
imp 2113 23123
all 23124
all 23125
* 288 1125
s 23127
= 7 23128
imp 23129 89
all 23130
imp 23131 89
* 1 23128
+ 23133 5
= 1560 23134
imp 23135 89
all 23136
imp 23137 89
imp 23138 89
imp 23132 23139
imp 23140 89
* 173 1125
s 23142
= 7 23143
imp 23144 89
all 23145
imp 23146 89
* 1 23143
+ 23148 5
= 1560 23149
imp 23150 89
all 23151
imp 23152 89
imp 23153 89
imp 23147 23154
imp 23155 89
imp 23156 37
imp 23141 23157
imp 2129 23158
imp 2125 23159
all 23160
all 23161
all 23162
= 695 526
imp 23164 89
all 23165
imp 23166 89
imp 23167 89
imp 523 23168
imp 23169 89
imp 23141 2174
imp 23171 89
imp 23172 89
all 23173
imp 23174 89
imp 23170 23175
imp 516 23176
all 23177
all 23178
imp 23170 1269
imp 516 23180
all 23181
all 23182
= 728 1969
imp 23184 89
all 23185
imp 23186 89
imp 23187 89
imp 1967 23188
imp 23189 89
= 728 697
imp 23191 89
all 23192
imp 23193 89
imp 23194 89
imp 694 23195
imp 23196 89
imp 23197 37
imp 23190 23198
imp 688 23199
imp 1796 23200
all 23201
all 23202
all 23203
imp 23204 89
imp 23183 23205
imp 23206 89
imp 23179 23207
imp 22754 23208
imp 23163 23209
imp 23126 23210
all 23211
all 23212
all 23213
imp 23156 2117
imp 2113 23215
all 23216
all 23217
* 288 1560
s 23219
= 7 23220
imp 23221 89
all 23222
imp 23223 89
* 1 23220
+ 23225 5
= 796 23226
imp 23227 89
all 23228
imp 23229 89
imp 23230 89
imp 23224 23231
imp 23232 89
* 173 1560
s 23234
= 7 23235
imp 23236 89
all 23237
imp 23238 89
* 1 23235
+ 23240 5
= 796 23241
imp 23242 89
all 23243
imp 23244 89
imp 23245 89
imp 23239 23246
imp 23247 89
imp 23248 37
imp 23233 23249
imp 2129 23250
imp 2125 23251
all 23252
all 23253
all 23254
imp 23233 2174
imp 23256 89
imp 23257 89
all 23258
imp 23259 89
imp 533 23260
imp 516 23261
all 23262
all 23263
imp 23264 2197
imp 2010 23265
imp 23255 23266
imp 23218 23267
all 23268
all 23269
all 23270
all 23271
= 796 730
imp 23273 89
all 23274
imp 23275 89
imp 23276 89
imp 727 23277
imp 23278 89
imp 23279 2117
imp 2113 23280
all 23281
all 23282
= 1394 2003
imp 23284 89
all 23285
imp 23286 89
imp 23287 89
imp 2001 23288
imp 23289 89
= 1394 2137
imp 23291 89
all 23292
imp 23293 89
imp 23294 89
imp 2135 23295
imp 23296 89
imp 23297 37
imp 23290 23298
imp 2129 23299
imp 2125 23300
all 23301
all 23302
all 23303
= 1125 2159
imp 23305 89
all 23306
imp 23307 89
imp 23308 89
imp 2157 23309
imp 23310 89
imp 23290 2174
imp 23312 89
imp 23313 89
all 23314
imp 23315 89
imp 533 23316
imp 516 23317
all 23318
all 23319
imp 23320 2197
imp 23311 23321
imp 23304 23322
imp 23283 23323
all 23324
all 23325
all 23326
all 23327
all 23328
spec 2207 132 3027
spec 23329 117 23330
spec 23272 5 23331
spec 23214 1 23332
spec 23122 369 23333
spec 23081 517 23334
spec 23029 17 23335
mp 22966 23336 3027
mp 22962 23337 3027
mp 22953 23338 3027
mp 22734 23339 3027
mp 22882 22938 23340
mp 22871 3027 23341
intro 23342
gen 23343
mp 22736 3027 23344
intro 23345
dne 23346
mp 22867 3027 23347
intro 23348
gen 23349
mp 22739 22863 23350
intro 23351
dne 23352
mp 572 3027 23353
intro 23354
gen 23355
mp 22715 22716 23356
intro 23357
dne 23358
intro 23359
intro 23360
intro 23361
gen 23362
gen 23363
gen 23364
gen 23365
mp 2256 22698 23366
intro 23367
* 566 1113
s 23369
= 7 23370
imp 23371 89
all 23372
imp 23373 89
* 1 23370
+ 23375 5
= 1125 23376
imp 23377 89
all 23378
imp 23379 89
imp 23380 89
imp 23374 23381
imp 23382 89
imp 23383 1985
imp 23384 89
imp 23385 89
all 23386
imp 23387 89
imp 1976 23388
imp 1796 23389
imp 4598 22718
imp 4598 89
imp 23392 109
imp 23393 89
imp 23391 23394
imp 23395 89
imp 23396 89
imp 23141 23397
imp 23398 89
imp 23399 89
all 23400
imp 23401 89
imp 737 23402
imp 2443 23403
all 23404
spec 23405 5 3027
spec 23390 1 23406
mp 516 23407 3027
mp 533 23408 3027
imp 1202 89
= 8 369
imp 23411 89
all 23412
imp 23413 89
= 133 369
imp 23415 89
all 23416
imp 23417 89
= 3470 517
imp 23419 89
all 23420
imp 23421 89
= 25 517
imp 23423 89
all 23424
imp 23425 89
imp 22718 2167
imp 22718 89
imp 23428 2044
imp 23429 89
imp 23427 23430
imp 23431 89
imp 23432 977
imp 2096 23433
imp 23426 23434
imp 23422 23435
= 25 524
imp 23437 89
all 23438
imp 23439 89
imp 2012 1977
imp 2012 89
imp 23442 2044
imp 23443 89
imp 23441 23444
imp 23445 89
imp 23446 2447
imp 23428 23447
imp 23440 23448
imp 4577 23449
all 23450
= 25 695
imp 23452 89
all 23453
imp 23454 89
= 5 524
imp 23456 1222
imp 23456 89
imp 23458 2044
imp 23459 89
imp 23457 23460
imp 23461 89
imp 23462 1077
imp 2070 23463
imp 23455 23464
imp 22532 23465
all 23466
all 23467
spec 2084 132 3027
spec 23468 117 23469
spec 23451 1 23470
spec 23436 5 23471
= 795 6
imp 23473 89
all 23474
imp 23475 89
imp 23476 21214
spec 257 117 3027
spec 23477 132 23478
* 917 728
s 23480
= 567 23481
imp 23482 89
all 23483
imp 23484 89
* 1 23481
+ 23486 132
= 1113 23487
imp 23488 89
all 23489
imp 23490 89
imp 23491 89
imp 23485 23492
imp 23493 89
= 918 917
imp 23495 89
all 23496
imp 23497 89
= 1423 1422
imp 23499 89
all 23500
imp 23501 89
* 1422 1113
s 23503
= 7 23504
imp 23505 89
all 23506
imp 23507 89
* 1 23504
+ 23509 5
= 1125 23510
imp 23511 89
all 23512
imp 23513 89
imp 23514 89
imp 23508 23515
imp 23516 89
imp 23517 2236
imp 23502 23518
imp 23156 6877
imp 6881 23520
all 23521
spec 23522 369 3027
spec 23519 117 23523
spec 97 568 3027
mp 23498 23524 23525
mp 23494 23526 3027
mp 572 23479 23527
mp 23418 23472 23528
= 7 568
imp 23530 89
all 23531
imp 23532 89
spec 257 1 3027
spec 256 132 23534
= 567 1422
imp 23536 89
all 23537
imp 23538 89
imp 23383 2236
imp 23539 23540
spec 23522 17 3027
spec 23541 1 23542
imp 4556 21008
imp 2432 23544
= 795 17
imp 23546 89
all 23547
imp 23548 89
= 795 5
imp 23550 89
all 23551
imp 23552 89
imp 113 23553
imp 23549 23554
all 23555
spec 130 173 3027
spec 23556 369 23557
spec 23545 568 23558
mp 1796 23559 3027
mp 4543 23560 4573
mp 2125 23543 23561
mp 2010 23562 3027
mp 23533 23535 23563
mp 23414 23529 23564
= 17 369
spec 21341 369 21342
mp 1796 23567 3027
= 567 1997
imp 23569 89
all 23570
imp 23571 89
+ 2002 132
= 1113 23573
imp 23574 89
all 23575
imp 23576 89
imp 23577 89
imp 23572 23578
imp 23579 89
= 117 517
imp 23517 23581
imp 23383 23582
imp 23502 23583
imp 23539 23584
= 795 919
imp 23586 89
all 23587
imp 23588 89
* 568 1125
s 23590
= 7 23591
imp 23592 89
all 23593
imp 23594 89
* 1 23591
+ 23596 5
= 1560 23597
imp 23598 89
all 23599
imp 23600 89
imp 23601 89
imp 23595 23602
imp 23603 89
imp 23156 8481
imp 23604 23605
imp 6881 23606
imp 23589 23607
all 23608
imp 4789 23250
imp 22957 23610
all 23611
all 23612
spec 23613 17 3027
spec 23609 369 23614
spec 23585 117 23615
mp 2125 23616 23561
mp 23498 23617 23525
subst 23383 1 117 3027 3027
mp 23580 23618 23619
mp 23494 23620 3027
mp 23566 23568 23621
intro 23622
mp 23410 23565 23623
mp 2173 23624 3027
intro 23625
mp 2173 3027 3027
intro 23627
intro 23628
mp 2175 3027 23629
intro 23630
dne 23631
mp 2173 23626 23632
intro 23633
mp 2010 3027 3027
intro 23635
intro 23636
mp 2175 3027 23637
intro 23638
dne 23639
mp 2010 23634 23640
intro 23641
mp 2176 23642 3027
mp 516 3027 23643
intro 23644
gen 23645
mp 2178 23409 23646
intro 23647
dne 23648
intro 23649
intro 23650
gen 23651
gen 23652
mp 2187 3027 23653
* 566 695
s 23655
= 7 23656
imp 23657 89
all 23658
imp 23659 89
* 1 23656
+ 23661 5
= 728 23662
imp 23663 89
all 23664
imp 23665 89
imp 23666 89
imp 23660 23667
imp 23668 89
imp 23604 23397
imp 23670 89
imp 23671 89
all 23672
imp 23673 89
imp 23669 23674
imp 2432 23675
imp 23233 2019
imp 23677 89
imp 23678 89
all 23679
imp 23680 89
imp 2144 23681
imp 1073 23682
all 23683
spec 23684 17 3027
spec 23676 1 23685
mp 1796 23686 3027
mp 1976 23687 3027
* 566 1125
s 23689
= 7 23690
imp 23691 89
all 23692
imp 23693 89
* 1 23690
+ 23695 5
= 1560 23696
imp 23697 89
all 23698
imp 23699 89
imp 23700 89
imp 23694 23701
imp 23702 89
imp 4598 23566
imp 23392 1317
imp 23705 89
imp 23704 23706
imp 23707 89
imp 23708 89
imp 23703 23709
imp 23710 89
imp 23711 89
all 23712
= 174 22741
imp 23714 89
all 23715
imp 23716 89
+ 22746 17
= 728 23718
imp 23719 89
all 23720
imp 23721 89
imp 23722 89
imp 23717 23723
imp 23724 89
* 566 728
s 23726
= 7 23727
imp 23728 89
all 23729
imp 23730 89
* 1 23727
+ 23732 5
= 1113 23733
imp 23734 89
all 23735
imp 23736 89
imp 23737 89
imp 23731 23738
imp 23739 89
* 568 1560
s 23741
= 7 23742
imp 23743 89
all 23744
imp 23745 89
* 1 23742
+ 23747 5
= 796 23748
imp 23749 89
all 23750
imp 23751 89
imp 23752 89
imp 23746 23753
imp 23754 89
imp 23755 2019
imp 23756 89
imp 23757 89
all 23758
imp 23759 89
imp 23740 23760
imp 4295 23761
* 288 796
s 23763
= 7 23764
imp 23765 89
all 23766
imp 23767 89
* 1 23764
+ 23769 5
= 1394 23770
imp 23771 89
all 23772
imp 23773 89
imp 23774 89
imp 23768 23775
imp 23776 89
imp 6643 23456
imp 6643 89
imp 23779 109
imp 23780 89
imp 23778 23781
imp 23782 89
imp 23783 89
imp 23777 23784
imp 23785 89
imp 23786 89
all 23787
imp 23788 89
imp 23100 23789
imp 2998 23790
all 23791
spec 23792 17 3027
spec 23762 5 23793
mp 2436 23794 3027
mp 23725 23795 3027
= 567 919
imp 23797 89
all 23798
imp 23799 89
= 918 1406
imp 23801 89
all 23802
imp 23803 89
= 795 1406
imp 23805 89
all 23806
imp 23807 89
* 917 1560
s 23809
= 7 23810
imp 23811 89
all 23812
imp 23813 89
* 1 23810
+ 23815 5
= 796 23816
imp 23817 89
all 23818
imp 23819 89
imp 23820 89
imp 23814 23821
imp 23822 89
imp 23755 4528
imp 23823 23824
imp 23808 23825
imp 23804 23826
= 1423 2816
imp 23828 89
all 23829
imp 23830 89
* 1422 796
s 23832
= 7 23833
imp 23834 89
all 23835
imp 23836 89
* 1 23833
+ 23838 5
= 1394 23839
imp 23840 89
all 23841
imp 23842 89
imp 23843 89
imp 23837 23844
imp 23845 89
* 173 796
s 23847
= 7 23848
imp 23849 89
all 23850
imp 23851 89
* 1 23848
+ 23853 5
= 1394 23854
imp 23855 89
all 23856
imp 23857 89
imp 23858 89
imp 23852 23859
imp 23860 89
imp 23861 6583
imp 23846 23862
imp 22978 23863
imp 23831 23864
all 23865
* 288 1394
s 23867
= 7 23868
imp 23869 89
all 23870
imp 23871 89
* 1 23868
+ 23873 5
= 862 23874
imp 23875 89
all 23876
imp 23877 89
imp 23878 89
imp 23872 23879
imp 23880 89
* 173 1394
s 23882
= 7 23883
imp 23884 89
all 23885
imp 23886 89
* 1 23883
+ 23888 5
= 862 23889
imp 23890 89
all 23891
imp 23892 89
imp 23893 89
imp 23887 23894
imp 23895 89
imp 23896 37
imp 23881 23897
imp 23040 23898
imp 23036 23899
all 23900
all 23901
spec 23902 132 3027
spec 23866 117 23903
spec 23827 1 23904
= 918 5
imp 23906 89
all 23907
imp 23908 89
imp 6838 23909
imp 8772 23910
= 1423 17
imp 23912 89
all 23913
imp 23914 89
imp 113 4552
imp 23915 23916
all 23917
spec 130 566 3027
spec 23918 524 23919
spec 23911 1422 23920
mp 19152 23921 3027
spec 107 524 3027
mp 6828 23922 23923
mp 23589 23905 23924
imp 6838 23553
imp 4299 23926
= 918 17
imp 23928 89
all 23929
imp 23930 89
imp 113 23909
imp 23931 23932
all 23933
spec 130 288 3027
spec 23934 524 23935
spec 23927 1422 23936
mp 4295 23937 3027
mp 6828 23938 23923
mp 23800 23925 23939
imp 2012 23566
imp 23442 37
imp 23942 89
imp 23941 23943
imp 23944 89
= 17 517
imp 23946 89
= 17 524
imp 23948 4598
imp 23948 89
imp 23950 1222
imp 23951 89
imp 23949 23952
imp 23953 89
imp 23456 4598
imp 23955 23460
imp 23956 89
imp 23957 37
imp 23954 23958
imp 23442 23959
imp 23947 23960
= 117 524
imp 23962 89
= 117 695
imp 23964 2011
imp 23964 89
imp 23966 1202
imp 23967 89
imp 23965 23968
imp 23969 89
= 5 695
imp 23971 2011
imp 23971 89
imp 23973 2044
imp 23974 89
imp 23972 23975
imp 23976 89
imp 23977 1316
imp 23970 23978
imp 23458 23979
imp 23963 23980
all 23981
= 17 695
imp 23983 89
= 17 728
imp 23985 6643
imp 23985 89
imp 23987 1222
imp 23988 89
imp 23986 23989
imp 23990 89
= 5 728
imp 23992 6643
imp 23992 89
imp 23994 2044
imp 23995 89
imp 23993 23996
imp 23997 89
imp 23998 37
imp 23991 23999
imp 23973 24000
imp 23984 24001
all 24002
all 24003
= 17 1113
imp 24005 1202
imp 24005 89
imp 24007 1222
imp 24008 89
imp 24006 24009
imp 24010 89
= 5 1113
imp 24012 1202
imp 24012 89
imp 24014 2044
imp 24015 89
imp 24013 24016
imp 24017 89
imp 24018 37
imp 24011 24019
imp 2073 24020
imp 2087 24021
all 24022
all 24023
all 24024
spec 2108 517 3027
spec 24025 369 24026
spec 24004 5 24027
spec 23982 1 24028
spec 23961 17 24029
= 132 524
imp 23909 6542
spec 194 132 3027
spec 24032 524 24033
mp 19152 24034 3027
* 919 1125
s 24036
= 918 24037
imp 24038 89
all 24039
imp 24040 89
* 1 24037
+ 24042 517
= 1560 24043
imp 24044 89
all 24045
imp 24046 89
imp 24047 89
imp 24041 24048
imp 24049 89
= 918 23591
imp 24051 89
all 24052
imp 24053 89
+ 23596 517
= 1560 24055
imp 24056 89
all 24057
imp 24058 89
imp 24059 89
imp 24054 24060
imp 24061 89
= 1405 919
imp 24063 89
all 24064
imp 24065 89
= 4732 1406
imp 24067 89
all 24068
imp 24069 89
* 1406 1560
s 24071
= 7 24072
imp 24073 89
all 24074
imp 24075 89
* 1 24072
+ 24077 5
= 796 24078
imp 24079 89
all 24080
imp 24081 89
imp 24082 89
imp 24076 24083
imp 24084 89
= 369 695
imp 24085 24086
imp 23823 24087
imp 24070 24088
imp 23804 24089
spec 23866 524 23903
spec 24090 369 24091
mp 23589 24092 23924
spec 97 1422 3027
mp 24066 24093 24094
subst 23823 5 369 3027 3027
mp 24062 24095 24096
mp 24050 24097 3027
mp 24031 24035 24098
intro 24099
mp 23428 24030 24100
imp 23553 20171
spec 194 117 3027
spec 24102 524 24103
mp 4295 24104 3027
= 918 23690
imp 24106 89
all 24107
imp 24108 89
+ 23695 517
= 1560 24110
imp 24111 89
all 24112
imp 24113 89
imp 24114 89
imp 24109 24115
imp 24116 89
= 132 695
imp 24085 24118
imp 23755 24119
imp 24070 24120
imp 23808 24121
= 918 2816
imp 24123 89
all 24124
imp 24125 89
* 917 796
s 24127
= 7 24128
imp 24129 89
all 24130
imp 24131 89
* 1 24128
+ 24133 5
= 1394 24134
imp 24135 89
all 24136
imp 24137 89
imp 24138 89
imp 24132 24139
imp 24140 89
imp 23861 6562
imp 24141 24142
imp 22978 24143
imp 24126 24144
all 24145
spec 23902 117 3027
spec 24146 524 24147
spec 24122 369 24148
mp 23800 24149 23939
mp 24066 24150 24094
subst 23755 1 369 3027 3027
mp 24117 24151 24152
mp 24050 24153 3027
mp 23962 24105 24154
intro 24155
mp 1980 24101 24156
mp 23945 24157 3027
mp 23708 24158 3027
subst 23823 5 1 24159 3027
mp 23604 23940 24160
mp 23703 24161 3027
intro 24162
mp 23708 3027 3027
intro 24164
intro 24165
mp 23710 3027 24166
intro 24167
dne 24168
mp 23708 24163 24169
intro 24170
mp 23703 3027 3027
intro 24172
intro 24173
mp 23710 3027 24174
intro 24175
dne 24176
mp 23703 24171 24177
intro 24178
mp 23711 24179 3027
mp 2041 3027 24180
intro 24181
gen 24182
mp 23713 23796 24183
intro 24184
dne 24185
intro 24186
mp 1984 3027 3027
intro 24188
intro 24189
mp 23384 3027 24190
intro 24191
dne 24192
mp 1984 24187 24193
intro 24194
mp 23383 3027 3027
intro 24196
intro 24197
mp 23384 3027 24198
intro 24199
dne 24200
mp 23383 24195 24201
intro 24202
mp 23385 24203 3027
mp 4238 3027 24204
intro 24205
gen 24206
mp 23387 23688 24207
intro 24208
dne 24209
intro 24210
intro 24211
intro 24212
intro 24213
gen 24214
gen 24215
gen 24216
mp 2194 23654 24217
intro 24218
intro 24219
intro 24220
intro 24221
intro 24222
gen 24223
gen 24224
gen 24225
gen 24226
gen 24227
gen 24228
gen 24229
mp 2208 23368 24230
intro 24231
mp 2097 3027 3027
intro 24233
intro 24234
mp 2099 3027 24235
intro 24236
dne 24237
mp 2096 24238 3027
mp 2091 3027 3027
intro 24240
intro 24241
mp 2093 3027 24242
intro 24243
dne 24244
mp 2090 24245 3027
subst 2044 1 17 24246 4757
subst 19131 1 5 24239 24247
mp 37 3027 24248
intro 24249
mp 2095 3027 3027
intro 24251
intro 24252
mp 2099 3027 24253
intro 24254
dne 24255
mp 1978 24256 3027
subst 19131 1 117 24257 24247
mp 2086 3027 24258
intro 24259
dne 24260
mp 37 3027 24261
intro 24262
mp 2096 24250 24263
intro 24264
dne 24265
mp 37 3027 24266
intro 24267
mp 2089 3027 3027
intro 24269
intro 24270
mp 2093 3027 24271
intro 24272
dne 24273
mp 2088 24274 3027
subst 2044 1 5 24239 4757
subst 1317 1 117 24275 24276
mp 2071 3027 24277
intro 24278
dne 24279
mp 37 3027 24280
intro 24281
subst 1222 5 132 3027 19100
subst 19131 132 5 24283 3027
mp 37 3027 24284
intro 24285
mp 2096 24282 24286
intro 24287
dne 24288
mp 37 3027 24289
intro 24290
mp 2090 24268 24291
intro 24292
dne 24293
intro 24294
intro 24295
intro 24296
intro 24297
gen 24298
gen 24299
gen 24300
gen 24301
gen 24302
mp 2109 24232 24303
intro 24304
mp 2074 3027 3027
intro 24306
intro 24307
mp 2076 3027 24308
intro 24309
dne 24310
mp 2073 24311 3027
subst 2044 1 5 24312 4757
imp 1318 4799
imp 126 24314
spec 215 5 3027
spec 24315 117 24316
mp 2068 24317 3027
mp 2073 24318 3027
subst 1310 5 1 24313 24319
mp 1269 3027 24320
intro 24321
mp 2072 3027 3027
intro 24323
intro 24324
mp 2076 3027 24325
intro 24326
dne 24327
mp 2071 24328 3027
subst 2044 1 17 24329 4757
imp 20146 21008
imp 640 24331
spec 215 17 3027
spec 24332 117 24333
mp 2064 24334 3027
subst 1202 17 117 3027 3647
subst 1317 117 17 24336 3027
mp 2069 3027 24337
intro 24338
mp 2087 24335 24339
subst 1310 17 1 24330 24340
mp 1269 3027 24341
intro 24342
mp 2073 24322 24343
intro 24344
dne 24345
intro 24346
intro 24347
intro 24348
intro 24349
gen 24350
gen 24351
gen 24352
gen 24353
mp 2085 24305 24354
intro 24355
imp 22754 23397
imp 24357 89
imp 24358 89
all 24359
imp 24360 89
imp 24361 89
all 24362
imp 24363 89
imp 384 24364
all 24365
imp 22816 23784
imp 24367 89
imp 24368 89
all 24369
imp 24370 89
imp 330 24371
imp 516 24372
all 24373
all 24374
imp 24375 89
all 24376
imp 24377 89
imp 24378 89
all 24379
imp 24380 89
imp 24366 24381
imp 2011 1978
imp 24383 2016
imp 24384 89
imp 24385 89
imp 2010 24386
imp 24387 89
imp 24388 89
all 24389
imp 24390 89
imp 24391 89
all 24392
imp 24393 89
imp 384 24394
all 24395
imp 22717 2012
imp 24397 22722
imp 24398 89
imp 24399 89
imp 23141 24400
imp 24401 89
imp 24402 89
all 24403
imp 24404 89
imp 330 24405
imp 516 24406
all 24407
all 24408
imp 24409 89
all 24410
imp 24411 89
imp 24412 89
all 24413
imp 24414 89
imp 24396 24415
all 24416
imp 22816 1985
imp 24418 89
imp 24419 89
all 24420
imp 24421 89
imp 24422 89
all 24423
imp 24424 89
imp 384 24425
all 24426
imp 330 23681
imp 516 24428
all 24429
all 24430
imp 24431 89
all 24432
imp 24433 89
imp 24434 89
all 24435
imp 24436 89
imp 24427 24437
all 24438
all 24439
= 1560 1969
imp 24441 89
all 24442
imp 24443 89
imp 24444 89
imp 1967 24445
imp 24446 89
imp 24447 1985
imp 24448 89
imp 24449 89
all 24450
imp 24451 89
imp 24452 89
all 24453
imp 24454 89
imp 384 24455
all 24456
imp 23290 2019
imp 24458 89
imp 24459 89
all 24460
imp 24461 89
imp 330 24462
imp 516 24463
all 24464
all 24465
imp 24466 89
all 24467
imp 24468 89
imp 24469 89
all 24470
imp 24471 89
imp 24457 24472
all 24473
all 24474
all 24475
spec 2039 132 3027
spec 24476 117 24477
spec 24440 17 24478
spec 24417 5 24479
spec 24382 1 24480
imp 533 89
all 24482
imp 704 89
all 24484
imp 24485 89
= 728 323
imp 24487 89
all 24488
imp 24489 89
imp 24490 89
imp 312 24491
imp 24492 89
imp 24493 89
all 24494
imp 24495 89
all 24496
spec 340 369 3027
spec 24497 132 24498
spec 24486 1 24499
imp 23669 23397
imp 24501 89
imp 24502 89
all 24503
imp 24504 89
imp 24505 89
all 24506
imp 24507 89
imp 23432 89
all 24509
imp 23946 1977
imp 23947 2044
imp 24512 89
imp 24511 24513
imp 24514 89
imp 24515 89
all 24516
imp 24517 89
imp 23962 1222
imp 23963 2044
imp 24520 89
imp 24519 24521
imp 24522 89
imp 24523 89
all 24524
imp 24525 89
all 24526
spec 2054 1 3027
spec 2053 132 24528
spec 24527 117 24529
spec 24518 1 24530
* 568 728
s 24532
= 7 24533
imp 24534 89
all 24535
imp 24536 89
* 1 24533
+ 24538 5
= 1113 24539
imp 24540 89
all 24541
imp 24542 89
imp 24543 89
imp 24537 24544
imp 24545 89
imp 24546 2019
imp 24547 89
imp 24548 89
all 24549
imp 24550 89
imp 24551 89
all 24552
imp 24553 89
spec 24552 1 3027
= 174 1963
imp 24556 89
all 24557
imp 24558 89
+ 1968 17
= 695 24560
imp 24561 89
all 24562
imp 24563 89
imp 24564 89
imp 24559 24565
imp 24566 89
imp 24567 24509
imp 24568 89
spec 24503 5 3027
mp 24567 3027 3027
mp 23432 24571 3027
intro 24572
mp 24569 24570 24573
intro 24574
mp 24505 24555 24575
intro 24576
mp 24554 3027 24577
intro 24578
gen 24579
mp 24510 24531 24580
intro 24581
dne 24582
mp 24508 3027 24583
intro 24584
gen 24585
mp 24483 24500 24586
intro 24587
dne 24588
intro 24589
gen 24590
mp 1995 24481 24591
gen 24592
gen 24593
gen 24594
gen 24595
gen 24596
mp 2060 24356 24597
intro 24598
imp 4238 89
imp 4238 2044
= 1 1
imp 24600 24602
imp 24603 89
imp 24601 24604
imp 24605 89
spec 2049 1 3027
mp 4238 3027 3027
intro 24608
dne 24609
intro 24610
mp 24601 3027 24611
intro 4757
mp 24603 24612 24613
intro 24614
mp 24606 24607 24615
intro 24616
mp 2051 3027 24617
intro 24618
= 5 5
imp 4238 24620
imp 24600 109
imp 24622 89
imp 24621 24623
imp 24624 89
spec 2049 5 3027
intro 19100
mp 24621 3027 24627
mp 24622 24628 24611
intro 24629
mp 24625 24626 24630
intro 24631
mp 2051 3027 24632
intro 24633
mp 24600 24619 24634
intro 24635
dne 24636
gen 24637
gen 24638
gen 24639
gen 24640
mp 2055 24599 24641
intro 24642
= 7 173
imp 24644 89
all 24645
imp 24646 89
imp 24647 1993
all 24648
imp 2113 2025
all 24650
all 24651
imp 24652 89
all 24653
imp 24654 89
imp 24655 89
all 24656
imp 24657 89
imp 24649 24658
imp 2035 24659
all 24660
imp 2166 2174
imp 24662 89
imp 24663 89
all 24664
imp 24665 89
imp 24666 89
all 24667
imp 24668 89
imp 22376 24669
all 24670
imp 330 24361
imp 22414 24672
all 24673
all 24674
imp 24675 89
all 24676
imp 24677 89
imp 24678 89
all 24679
imp 24680 89
imp 24671 24681
ind 2035
= 0 323
imp 24684 89
all 24685
imp 24686 89
imp 24687 89
imp 312 24688
imp 24689 89
imp 24690 1990
imp 22414 24691
all 24692
all 24693
imp 24694 89
all 24695
imp 24696 89
spec 24679 0 3027
* 173 0
s 24699
= 7 24700
imp 24701 89
all 24702
imp 24703 89
* 1 24700
+ 24705 5
= 0 24706
imp 24707 89
all 24708
imp 24709 89
imp 24710 89
imp 24704 24711
imp 24712 89
imp 24713 24666
imp 22414 24714
all 24715
all 24716
spec 24695 0 3027
= 2 17
imp 24719 89
all 24720
imp 24721 89
= 670 0
imp 24723 89
all 24724
imp 24725 89
imp 102 4799
imp 24726 24727
spec 21011 0 21012
spec 24728 5 24729
mp 22414 24730 3027
spec 102 5 3027
mp 24722 24731 24732
mp 21088 21089 24733
intro 24734
dne 24735
intro 24736
intro 24737
gen 24738
gen 24739
mp 24717 24718 24740
intro 24741
mp 24697 24698 24742
intro 24743
intro 24744
mp 24682 24683 24745
imp 292 24364
spec 24747 1 3027
imp 126 191
imp 745 24749
spec 4802 5 4803
spec 24750 6 24751
mp 384 24752 3027
mp 21142 24753 21159
mp 24647 24748 24754
intro 24755
gen 24756
mp 1995 3027 24757
imp 2129 24372
all 24759
all 24760
imp 24761 89
all 24762
imp 24763 89
imp 24764 89
all 24765
imp 24766 89
= 174 1422
imp 24768 89
all 24769
imp 24770 89
imp 22717 23971
imp 24772 22722
imp 24773 89
imp 24774 89
imp 23141 24775
imp 24776 89
imp 24777 89
all 24778
imp 24779 89
imp 330 24780
imp 24771 24781
all 24782
all 24783
imp 24784 89
all 24785
imp 24786 89
imp 24787 89
all 24788
imp 24789 89
= 7 802
imp 24791 89
all 24792
imp 24793 89
+ 807 5
= 728 24795
imp 24796 89
all 24797
imp 24798 89
imp 24799 89
imp 24794 24800
imp 24801 89
imp 24802 23397
imp 24803 89
imp 24804 89
all 24805
imp 24806 89
imp 24807 89
all 24808
= 670 288
imp 24810 89
all 24811
imp 24812 89
imp 2024 89
all 24814
imp 24815 89
imp 2117 24816
spec 24817 17 3027
spec 97 173 3027
mp 24813 24818 24819
imp 22755 23992
imp 24821 22759
imp 24822 89
imp 24823 89
imp 23233 24824
imp 24825 89
imp 24826 89
all 24827
imp 24828 89
imp 330 24829
imp 6881 24830
all 24831
all 24832
imp 24833 89
all 24834
imp 24835 89
imp 24836 89
all 24837
imp 24838 89
= 670 5016
imp 24840 89
all 24841
imp 24842 89
+ 5021 117
= 17 24844
imp 24845 89
all 24846
imp 24847 89
imp 24848 89
imp 24843 24849
imp 24850 89
imp 533 330
imp 1073 24852
all 24853
all 24854
imp 24855 89
imp 24851 24856
imp 24857 89
imp 24858 89
all 24859
imp 24860 89
imp 24861 89
all 24862
= 670 1628
imp 24864 89
all 24865
imp 24866 89
+ 1633 117
= 17 24868
imp 24869 89
all 24870
imp 24871 89
imp 24872 89
imp 24867 24873
imp 24874 89
imp 2998 705
all 24876
all 24877
imp 24878 89
imp 24875 24879
imp 24880 89
imp 24881 89
all 24882
imp 24883 89
imp 24884 89
all 24885
imp 24886 89
imp 737 330
imp 688 24888
all 24889
all 24890
imp 24891 89
imp 684 24892
imp 24893 89
imp 24894 89
all 24895
imp 24896 89
imp 24897 89
all 24898
imp 24899 89
all 24900
= 1113 697
imp 24902 89
all 24903
imp 24904 89
imp 24905 89
imp 694 24906
imp 24907 89
imp 24908 330
imp 688 24909
all 24910
all 24911
imp 24912 89
imp 684 24913
imp 24914 89
imp 24915 89
all 24916
imp 24917 89
imp 24918 89
all 24919
imp 24920 89
all 24921
all 24922
spec 720 17 3027
spec 24923 5 24924
spec 24901 117 24925
spec 24887 1 24926
imp 22778 24012
imp 24928 22782
imp 24929 89
imp 24930 89
imp 23777 24931
imp 24932 89
imp 24933 89
all 24934
imp 24935 89
imp 330 24936
imp 4789 24937
all 24938
all 24939
imp 24940 89
all 24941
imp 24942 89
imp 24943 89
all 24944
imp 24945 89
= 1 1560
= 5 1125
imp 24947 24948
imp 24947 89
imp 24950 109
imp 24951 89
imp 24949 24952
imp 24953 89
imp 24954 89
imp 23881 24955
imp 24956 89
imp 24957 89
all 24958
imp 24959 89
imp 330 24960
imp 22978 24961
all 24962
all 24963
imp 24964 89
all 24965
imp 24966 89
imp 24967 89
all 24968
imp 24969 89
imp 3414 24936
imp 4789 24971
all 24972
all 24973
imp 24974 89
all 24975
imp 24976 89
spec 24968 5 3027
spec 24975 1 3027
* 566 796
s 24980
= 7 24981
imp 24982 89
all 24983
imp 24984 89
* 1 24981
+ 24986 5
= 1394 24987
imp 24988 89
all 24989
imp 24990 89
imp 24991 89
imp 24985 24992
imp 24993 89
imp 24994 24931
imp 24995 89
imp 24996 89
all 24997
imp 24998 89
imp 1976 24999
imp 3768 25000
imp 737 24960
imp 1117 25002
all 25003
spec 25004 5 3027
spec 25001 1 25005
mp 1073 25006 3027
imp 737 3547
imp 1117 25008
all 25009
all 25010
imp 2144 533
imp 4208 25012
all 25013
all 25014
imp 629 1976
imp 3768 25016
imp 25015 25017
imp 23100 704
imp 1846 25019
all 25020
all 25021
imp 3547 737
imp 1117 25023
imp 25022 25024
all 25025
imp 23156 737
imp 516 25027
all 25028
all 25029
imp 533 2144
imp 745 25031
imp 25030 25032
all 25033
all 25034
= 1113 526
imp 25036 89
all 25037
imp 25038 89
imp 25039 89
imp 523 25040
imp 25041 89
imp 23248 25042
imp 516 25043
all 25044
all 25045
= 695 648
imp 25047 89
all 25048
imp 25049 89
imp 25050 89
imp 646 25051
imp 25052 89
imp 25053 23100
imp 745 25054
imp 25046 25055
all 25056
all 25057
all 25058
imp 23861 533
imp 516 25060
all 25061
all 25062
imp 752 23156
imp 745 25064
imp 25063 25065
all 25066
all 25067
all 25068
all 25069
= 862 730
imp 25071 89
all 25072
imp 25073 89
imp 25074 89
imp 727 25075
imp 25076 89
imp 25077 533
imp 516 25078
all 25079
all 25080
= 796 526
imp 25082 89
all 25083
imp 25084 89
imp 25085 89
imp 523 25086
imp 25087 89
imp 752 25088
imp 745 25089
imp 25081 25090
all 25091
all 25092
all 25093
all 25094
all 25095
spec 761 517 3027
spec 25096 369 25097
spec 25070 117 25098
spec 25059 17 25099
spec 25035 524 25100
spec 25026 5 25101
spec 25018 1 25102
mp 25011 25103 3027
mp 1073 25104 3027
mp 330 25105 3027
mp 533 25007 25106
intro 25107
spec 24315 524 24316
= 670 6
imp 25110 89
all 25111
imp 25112 89
imp 25113 126
spec 257 5 3027
spec 25114 524 25115
mp 6881 25116 3027
mp 23455 25109 25117
mp 23458 25118 3027
mp 1073 25108 25119
mp 24829 3027 25120
intro 25121
imp 22778 24005
imp 22780 1317
imp 25124 89
imp 25123 25125
imp 25126 89
imp 25127 89
imp 23861 25128
imp 25129 89
imp 25130 89
all 25131
imp 25132 89
subst 1222 5 524 3027 19100
* 2816 796
s 25135
= 7 25136
imp 25137 89
all 25138
imp 25139 89
* 1 25136
+ 25141 5
= 1394 25142
imp 25143 89
all 25144
imp 25145 89
imp 25146 89
imp 25140 25147
imp 25148 89
imp 25149 24931
imp 25150 89
imp 25151 89
all 25152
imp 25153 89
= 7 921
imp 25155 89
all 25156
imp 25157 89
+ 926 5
= 132 25159
imp 25160 89
all 25161
imp 25162 89
imp 25163 89
imp 25158 25164
imp 25165 89
* 1406 132
s 25167
= 918 25168
imp 25169 89
all 25170
imp 25171 89
* 1 25168
+ 25173 517
= 369 25174
imp 25175 89
all 25176
imp 25177 89
imp 25178 89
imp 25172 25179
imp 25180 89
= 7 25168
imp 25182 89
all 25183
imp 25184 89
+ 25173 5
= 369 25186
imp 25187 89
all 25188
imp 25189 89
imp 25190 89
imp 25185 25191
imp 25192 89
imp 25193 6541
imp 25181 25194
* 2816 369
s 25196
= 174 25197
imp 25198 89
all 25199
imp 25200 89
* 1 25197
+ 25202 17
= 517 25203
imp 25204 89
all 25205
imp 25206 89
imp 25207 89
imp 25201 25208
imp 25209 89
= 7 25197
imp 25211 89
all 25212
imp 25213 89
+ 25202 5
= 517 25215
imp 25216 89
all 25217
imp 25218 89
imp 25219 89
imp 25214 25220
imp 25221 89
imp 25222 109
imp 25210 25223
all 25224
= 174 2153
imp 25226 89
all 25227
imp 25228 89
+ 2158 17
= 524 25230
imp 25231 89
all 25232
imp 25233 89
imp 25234 89
imp 25229 25235
imp 25236 89
imp 2166 109
imp 25237 25238
all 25239
all 25240
= 695 467
imp 25242 89
all 25243
imp 25244 89
imp 25245 89
imp 465 25246
imp 25247 89
= 695 622
imp 25249 89
all 25250
imp 25251 89
imp 25252 89
imp 621 25253
imp 25254 89
imp 25255 109
imp 25248 25256
all 25257
all 25258
all 25259
spec 635 117 3027
spec 25260 17 25261
spec 25241 524 25262
spec 25225 132 25263
spec 25195 1 25264
mp 5154 25265 3027
= 174 430
imp 25267 89
all 25268
imp 25269 89
* 1 430
+ 25271 17
= 369 25272
imp 25273 89
all 25274
imp 25275 89
imp 25276 89
imp 25270 25277
imp 25278 89
subst 25279 5 524 3027 3027
mp 25166 25266 25280
subst 25154 132 1 25281 3027
subst 25133 524 5 25134 25282
mp 24829 3027 25283
intro 25284
mp 23458 25122 25285
intro 25286
dne 25287
intro 25288
intro 25289
gen 25290
gen 25291
mp 24833 24979 25292
intro 25293
mp 24977 24978 25294
intro 25295
intro 25296
mp 24855 3027 3027
intro 25298
intro 25299
mp 24857 3027 25300
intro 25301
dne 25302
mp 24855 25297 25303
intro 25304
mp 24851 3027 3027
intro 25306
intro 25307
mp 24857 3027 25308
intro 25309
dne 25310
mp 24851 25305 25311
intro 25312
mp 24858 25313 3027
mp 24970 3027 25314
intro 25315
gen 25316
mp 24860 3027 25317
intro 25318
dne 25319
mp 24946 3027 25320
intro 25321
gen 25322
mp 24863 24927 25323
intro 25324
dne 25325
mp 24839 3027 25326
intro 25327
gen 25328
mp 24809 24820 25329
intro 25330
dne 25331
mp 24790 3027 25332
intro 25333
gen 25334
mp 2030 3027 25335
intro 25336
dne 25337
mp 24767 3027 25338
intro 25339
gen 25340
mp 2033 24758 25341
intro 25342
dne 25343
intro 25344
intro 25345
gen 25346
mp 24661 24746 25347
gen 25348
gen 25349
gen 25350
gen 25351
mp 2040 24643 25352
intro 25353
spec 342 17 3027
= 0 17
imp 25356 89
= 2 117
imp 25358 89
all 25359
imp 25360 89
spec 4703 17 4704
spec 102 17 3027
mp 25361 25362 25363
subst 196 0 17 3027 4772
mp 1201 3027 25365
intro 25366
mp 25357 25364 25367
mp 498 25355 25368
imp 516 89
imp 1300 25370
imp 25371 89
imp 1564 2712
all 25373
all 25374
all 25375
all 25376
all 25377
imp 25378 1645
imp 25379 89
imp 25380 89
imp 794 25381
imp 25382 89
imp 25383 89
imp 779 25384
imp 25385 89
imp 25386 89
all 25387
imp 25388 89
imp 25389 89
all 25390
imp 25391 89
imp 25392 89
all 25393
imp 25394 89
imp 25395 89
all 25396
imp 25397 89
imp 2432 89
imp 2629 25399
imp 25400 89
+ 1802 2454
+ 517 2456
= 25402 25403
imp 25404 89
all 25405
imp 25406 89
imp 25407 89
all 25408
imp 25409 89
+ 1813 2454
= 25411 2457
imp 25412 89
all 25413
imp 25414 89
imp 25415 89
all 25416
imp 25417 89
imp 25418 89
imp 25410 25419
imp 25420 89
imp 25421 89
imp 25401 25422
imp 25423 89
imp 25424 89
imp 25398 25425
imp 25426 89
imp 25427 89
all 25428
imp 25429 89
imp 25430 89
all 25431
= 795 2816
imp 25433 89
all 25434
imp 25435 89
imp 25436 3070
all 25437
all 25438
all 25439
all 25440
all 25441
* 831 117
s 25443
= 1423 25444
imp 25445 89
all 25446
imp 25447 89
* 1 25444
+ 25449 524
= 132 25450
imp 25451 89
all 25452
imp 25453 89
imp 25454 89
imp 25448 25455
imp 25456 89
* 831 5
s 25458
= 918 25459
imp 25460 89
all 25461
imp 25462 89
* 1 25459
+ 25464 517
= 17 25465
imp 25466 89
all 25467
imp 25468 89
imp 25469 89
imp 25463 25470
imp 25471 89
imp 25472 89
imp 25457 25473
imp 25474 89
imp 25475 89
imp 25442 25476
imp 25477 89
imp 25478 89
imp 794 25479
imp 25480 89
imp 25481 89
imp 779 25482
imp 25483 89
imp 25484 89
all 25485
imp 25486 89
imp 25487 89
all 25488
imp 25489 89
imp 25490 89
all 25491
imp 25492 89
imp 25493 89
all 25494
imp 25495 89
= 795 4367
imp 25497 89
all 25498
imp 25499 89
imp 25500 910
all 25501
all 25502
all 25503
all 25504
all 25505
s 917
* 25507 117
s 25508
= 1405 25509
imp 25510 89
all 25511
imp 25512 89
* 1 25509
+ 25514 695
= 132 25515
imp 25516 89
all 25517
imp 25518 89
imp 25519 89
imp 25513 25520
imp 25521 89
* 25507 5
s 25523
= 795 25524
imp 25525 89
all 25526
imp 25527 89
* 1 25524
+ 25529 369
= 17 25530
imp 25531 89
all 25532
imp 25533 89
imp 25534 89
imp 25528 25535
imp 25536 89
imp 25537 89
imp 25522 25538
imp 25539 89
imp 25540 89
imp 25506 25541
imp 25542 89
imp 25543 89
imp 794 25544
imp 25545 89
imp 25546 89
imp 779 25547
imp 25548 89
imp 25549 89
all 25550
imp 25551 89
imp 25552 89
all 25553
imp 25554 89
imp 25555 89
all 25556
imp 25557 89
imp 25558 89
all 25559
imp 25560 89
imp 3464 89
imp 16697 25562
imp 25563 89
= 19165 16368
imp 25565 89
all 25566
imp 25567 89
imp 25568 89
all 25569
imp 25570 89
imp 25571 89
imp 19164 25572
imp 25573 89
imp 25574 89
imp 25564 25575
imp 25576 89
imp 25577 89
imp 1069 25578
imp 25579 89
imp 25580 89
all 25581
imp 25582 89
imp 25583 89
all 25584
imp 25585 89
imp 25561 25586
imp 1679 2712
all 25588
all 25589
all 25590
all 25591
all 25592
imp 25593 1720
imp 25594 89
imp 25595 89
imp 794 25596
imp 25597 89
imp 25598 89
imp 779 25599
imp 25600 89
imp 25601 89
all 25602
imp 25603 89
imp 25604 89
all 25605
imp 25606 89
imp 25607 89
all 25608
imp 25609 89
imp 25610 89
all 25611
imp 25612 89
= 567 728
imp 25614 89
all 25615
imp 25616 89
imp 25617 19217
imp 25618 89
+ 369 4216
= 8776 25620
imp 25621 89
all 25622
imp 25623 89
imp 25624 89
all 25625
imp 25626 89
imp 25627 19236
imp 25628 89
imp 25629 89
imp 25619 25630
imp 25631 89
imp 25632 89
imp 3524 25633
imp 25634 89
imp 25635 89
all 25636
imp 25637 89
imp 25638 89
all 25639
imp 25640 89
imp 25613 25641
all 25642
imp 1679 1043
all 25644
all 25645
all 25646
all 25647
all 25648
imp 25649 1720
imp 25650 89
imp 25651 89
imp 794 25652
imp 25653 89
imp 25654 89
imp 779 25655
imp 25656 89
imp 25657 89
all 25658
imp 25659 89
imp 25660 89
all 25661
imp 25662 89
imp 25663 89
all 25664
imp 25665 89
imp 25666 89
all 25667
imp 25668 89
imp 1398 3589
all 25670
all 25671
all 25672
all 25673
all 25674
imp 25675 1768
imp 25676 89
imp 25677 89
imp 794 25678
imp 25679 89
imp 25680 89
imp 779 25681
imp 25682 89
imp 25683 89
all 25684
imp 25685 89
imp 25686 89
all 25687
imp 25688 89
imp 25689 89
all 25690
imp 25691 89
imp 25692 89
all 25693
imp 25694 89
imp 25695 19293
imp 25696 89
imp 25697 89
all 25698
imp 25699 89
imp 25700 89
all 25701
imp 25702 89
imp 25669 25703
all 25704
all 25705
spec 1841 132 3027
spec 25706 1 25707
spec 25643 17 25708
spec 25587 5 25709
imp 4609 910
all 25711
all 25712
all 25713
all 25714
all 25715
= 1405 4617
imp 25717 89
all 25718
imp 25719 89
+ 4622 695
= 132 25721
imp 25722 89
all 25723
imp 25724 89
imp 25725 89
imp 25720 25726
imp 25727 89
= 1423 4632
imp 25729 89
all 25730
imp 25731 89
+ 4637 524
= 17 25733
imp 25734 89
all 25735
imp 25736 89
imp 25737 89
imp 25732 25738
imp 25739 89
imp 25740 89
imp 25728 25741
imp 25742 89
imp 25743 89
imp 25716 25744
imp 25745 89
imp 25746 89
imp 794 25747
imp 25748 89
imp 25749 89
imp 779 25750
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
subst 25764 117 198 3027 3027
mp 25496 25710 25765
mp 25424 3027 3027
intro 25767
intro 25768
mp 25426 3027 25769
intro 25770
dne 25771
mp 25401 3027 3027
intro 25773
intro 25774
mp 25423 25772 25775
intro 25776
dne 25777
mp 25401 3027 25778
intro 25779
gen 25780
mp 25429 3027 25781
intro 25782
dne 25783
mp 1799 3027 25784
intro 25785
gen 25786
mp 25432 25766 25787
intro 25788
dne 25789
mp 25372 3027 25790
intro 25791
gen 25792
mp 22485 25369 25793
intro 25794
dne 25795
mp 1955 3027 25796
intro 25797
imp 1300 1355
imp 25799 89
imp 1112 1605
all 25801
all 25802
all 25803
all 25804
all 25805
imp 25806 1917
imp 25807 89
imp 25808 89
imp 794 25809
imp 25810 89
imp 25811 89
imp 779 25812
imp 25813 89
imp 25814 89
all 25815
imp 25816 89
imp 25817 89
all 25818
imp 25819 89
imp 25820 89
all 25821
imp 25822 89
imp 25823 89
all 25824
imp 25825 89
imp 18985 19048
imp 25827 89
imp 25828 89
imp 794 25829
imp 25830 89
imp 25831 89
imp 779 25832
imp 25833 89
imp 25834 89
all 25835
imp 25836 89
imp 25837 89
all 25838
imp 25839 89
imp 25840 89
all 25841
imp 25842 89
imp 25843 89
all 25844
imp 25845 89
imp 25846 5496
imp 8031 1917
imp 25848 89
imp 25849 89
imp 794 25850
imp 25851 89
imp 25852 89
imp 779 25853
imp 25854 89
imp 25855 89
all 25856
imp 25857 89
imp 25858 89
all 25859
imp 25860 89
imp 25861 89
all 25862
imp 25863 89
imp 25864 89
all 25865
imp 25866 89
imp 25867 1940
all 25868
spec 1943 117 3027
spec 25869 5 25870
spec 25847 1 25871
imp 4609 3070
all 25873
all 25874
all 25875
all 25876
all 25877
= 1423 4617
imp 25879 89
all 25880
imp 25881 89
+ 4622 524
= 132 25883
imp 25884 89
all 25885
imp 25886 89
imp 25887 89
imp 25882 25888
imp 25889 89
= 918 4632
imp 25891 89
all 25892
imp 25893 89
+ 4637 517
= 17 25895
imp 25896 89
all 25897
imp 25898 89
imp 25899 89
imp 25894 25900
imp 25901 89
imp 25902 89
imp 25890 25903
imp 25904 89
imp 25905 89
imp 25878 25906
imp 25907 89
imp 25908 89
imp 794 25909
imp 25910 89
imp 25911 89
imp 779 25912
imp 25913 89
imp 25914 89
all 25915
imp 25916 89
imp 25917 89
all 25918
imp 25919 89
imp 25920 89
all 25921
imp 25922 89
imp 25923 89
all 25924
imp 25925 89
subst 25926 17 0 3027 3027
mp 25826 25872 25927
mp 1939 25928 5196
intro 25929
dne 25930
subst 2044 1 0 25931 4757
imp 22422 89
imp 1310 25933
imp 25934 89
mp 1939 25928 5204
intro 25936
dne 25937
subst 1222 5 51 25938 19100
mp 1948 3027 3027
spec 3148 117 3153
mp 3142 25941 3155
mp 1948 25942 3027
mp 364 25940 25943
intro 25944
subst 25935 51 5 25939 25945
subst 25800 0 1 25932 25946
mp 1955 3027 25947
intro 25948
mp 8156 25798 25949
intro 25950
dne 25951
intro 25952
intro 25953
gen 25954
gen 25955
gen 25956
gen 25957
mp 1961 25354 25958
intro 25959
s 13422
= 1423 25961
imp 25962 89
all 25963
imp 25964 89
* 1 25961
+ 25966 524
= 369 25967
imp 25968 89
all 25969
imp 25970 89
imp 25971 89
imp 25965 25972
imp 25973 89
= 7 25961
imp 25975 89
all 25976
imp 25977 89
+ 25966 5
= 369 25979
imp 25980 89
all 25981
imp 25982 89
imp 25983 89
imp 25978 25984
imp 25985 89
imp 25986 4578
imp 25974 25987
s 13425
= 174 25989
imp 25990 89
all 25991
imp 25992 89
* 1 25989
+ 25994 17
= 517 25995
imp 25996 89
all 25997
imp 25998 89
imp 25999 89
imp 25993 26000
imp 26001 89
= 7 25989
imp 26003 89
all 26004
imp 26005 89
+ 25994 5
= 517 26007
imp 26008 89
all 26009
imp 26010 89
imp 26011 89
imp 26006 26012
imp 26013 89
imp 26014 109
imp 26002 26015
all 26016
spec 25241 0 25262
spec 26017 369 26018
spec 25988 51 26019
mp 1901 26020 3027
mp 779 26021 3027
mp 9962 3027 26022
= 918 22387
imp 26024 89
all 26025
imp 26026 89
+ 22392 517
= 117 26028
imp 26029 89
all 26030
imp 26031 89
imp 26032 89
imp 26027 26033
imp 26034 89
imp 22400 6541
imp 26035 26036
= 174 766
imp 26038 89
all 26039
imp 26040 89
+ 771 17
= 132 26042
imp 26043 89
all 26044
imp 26045 89
imp 26046 89
imp 26041 26047
imp 26048 89
imp 22434 109
imp 26049 26050
all 26051
= 517 467
imp 26053 89
all 26054
imp 26055 89
imp 26056 89
imp 465 26057
imp 26058 89
imp 3430 109
imp 26059 26060
all 26061
all 26062
all 26063
spec 635 5 3027
spec 26064 1 26065
spec 633 0 26066
spec 26052 132 26067
spec 26037 0 26068
mp 1913 26069 3027
mp 794 26070 3027
mp 9963 26023 26071
intro 26072
intro 26073
mp 1913 3027 3027
intro 26075
intro 26076
mp 1915 3027 26077
intro 26078
dne 26079
mp 1913 26074 26080
intro 26081
mp 1901 3027 3027
intro 26083
intro 26084
mp 1915 3027 26085
intro 26086
dne 26087
mp 1901 26082 26088
intro 26089
mp 1916 3027 3027
intro 26091
intro 26092
mp 1918 3027 26093
intro 26094
dne 26095
mp 1916 26090 26096
intro 26097
mp 1889 3027 3027
intro 26099
intro 26100
mp 1918 3027 26101
intro 26102
dne 26103
mp 1889 26098 26104
intro 26105
mp 1919 3027 3027
intro 26107
intro 26108
mp 1921 3027 26109
intro 26110
dne 26111
mp 1919 26106 26112
intro 26113
mp 794 3027 3027
intro 26115
intro 26116
mp 1921 3027 26117
intro 26118
dne 26119
mp 794 26114 26120
intro 26121
mp 1922 3027 3027
intro 26123
intro 26124
mp 1924 3027 26125
intro 26126
dne 26127
mp 1922 26122 26128
intro 26129
mp 779 3027 3027
intro 26131
intro 26132
mp 1924 3027 26133
intro 26134
dne 26135
mp 779 26130 26136
intro 26137
mp 1925 26138 3027
mp 9966 3027 26139
intro 26140
gen 26141
mp 1927 3027 26142
intro 26143
dne 26144
mp 9961 3027 26145
intro 26146
gen 26147
mp 1930 3027 26148
intro 26149
dne 26150
mp 9189 3027 26151
intro 26152
gen 26153
mp 1933 3027 26154
intro 26155
dne 26156
mp 9188 3027 26157
intro 26158
gen 26159
mp 1936 3027 26160
intro 26161
dne 26162
intro 26163
gen 26164
gen 26165
gen 26166
mp 1944 25960 26167
intro 26168
imp 2870 25425
imp 26170 89
imp 26171 89
all 26172
imp 26173 89
imp 26174 89
all 26175
imp 26176 89
imp 19186 89
imp 8772 89
imp 19216 26179
imp 26180 89
= 8785 8777
imp 26182 89
all 26183
imp 26184 89
imp 26185 89
all 26186
imp 26187 89
imp 26188 89
imp 19227 26189
imp 26190 89
imp 26191 89
imp 26181 26192
imp 26193 89
imp 26194 89
imp 8480 26195
imp 26196 89
imp 26197 89
all 26198
imp 26199 89
imp 26200 89
all 26201
imp 26202 89
= 8910 19741
imp 26204 89
all 26205
imp 26206 89
imp 26207 89
all 26208
imp 26209 89
= 8919 8911
imp 26211 89
all 26212
imp 26213 89
imp 26214 89
all 26215
imp 26216 89
imp 26217 89
imp 26210 26218
imp 26219 89
imp 26220 89
imp 19765 26221
imp 26222 89
imp 26223 89
imp 8589 26224
imp 26225 89
imp 26226 89
all 26227
imp 26228 89
imp 26229 89
all 26230
imp 26231 89
* 919 132
s 26233
= 7 26234
imp 26235 89
all 26236
imp 26237 89
* 1 26234
+ 26239 5
= 369 26240
imp 26241 89
all 26242
imp 26243 89
imp 26244 89
imp 26238 26245
imp 26246 89
imp 26247 89
all 26248
imp 3547 89
all 26250
imp 26251 89
= 524 323
imp 26253 89
all 26254
imp 26255 89
imp 26256 89
imp 312 26257
imp 26258 89
imp 26259 89
all 26260
imp 26261 89
all 26262
spec 340 117 3027
spec 26263 17 26264
spec 26252 517 26265
= 9047 19776
imp 26267 89
all 26268
imp 26269 89
imp 26270 89
all 26271
imp 26272 89
= 9056 9260
imp 26274 89
all 26275
imp 26276 89
imp 26277 89
all 26278
imp 26279 89
imp 26280 89
imp 26273 26281
imp 26282 89
imp 26283 89
imp 19772 26284
imp 26285 89
imp 26286 89
imp 19530 26287
imp 26288 89
imp 26289 89
all 26290
imp 26291 89
imp 26292 89
all 26293
imp 26294 89
= 7 1408
imp 26296 89
all 26297
imp 26298 89
+ 1413 5
= 132 26300
imp 26301 89
all 26302
imp 26303 89
imp 26304 89
imp 26299 26305
imp 26306 89
imp 26307 89
all 26308
imp 752 89
all 26310
imp 26311 89
imp 22557 89
all 26313
imp 26314 89
all 26315
spec 340 17 3027
spec 26316 5 26317
spec 26312 524 26318
= 9145 19827
imp 26320 89
all 26321
imp 26322 89
imp 26323 89
all 26324
imp 26325 89
= 9154 9500
imp 26327 89
all 26328
imp 26329 89
imp 26330 89
all 26331
imp 26332 89
imp 26333 89
imp 26326 26334
imp 26335 89
imp 26336 89
imp 19825 26337
imp 26338 89
imp 26339 89
imp 19639 26340
imp 26341 89
imp 26342 89
all 26343
imp 26344 89
imp 26345 89
all 26346
imp 26347 89
= 20237 19776
imp 26349 89
all 26350
imp 26351 89
imp 26352 89
all 26353
imp 26354 89
= 20246 9260
imp 26356 89
all 26357
imp 26358 89
imp 26359 89
all 26360
imp 26361 89
imp 26362 89
imp 26355 26363
imp 26364 89
imp 26365 89
imp 19772 26366
imp 26367 89
imp 26368 89
imp 20145 26369
imp 26370 89
imp 26371 89
all 26372
imp 26373 89
spec 26346 5 3027
spec 26372 1 3027
= 728 772
imp 26377 89
all 26378
imp 26379 89
imp 26380 89
imp 770 26381
imp 26382 89
= 1394 808
imp 26384 89
all 26385
imp 26386 89
imp 26387 89
imp 806 26388
imp 26389 89
= 1394 839
imp 26391 89
all 26392
imp 26393 89
imp 26394 89
imp 837 26395
imp 26396 89
imp 26397 2965
imp 830 26398
imp 26390 26399
imp 6255 26400
all 26401
all 26402
all 26403
all 26404
all 26405
= 795 6263
imp 26407 89
all 26408
imp 26409 89
+ 6268 369
= 728 26411
imp 26412 89
all 26413
imp 26414 89
imp 26415 89
imp 26410 26416
imp 26417 89
= 567 6278
imp 26419 89
all 26420
imp 26421 89
+ 6283 132
= 17 26423
imp 26424 89
all 26425
imp 26426 89
imp 26427 89
imp 26422 26428
imp 26429 89
imp 26430 89
imp 26418 26431
imp 26432 89
imp 26433 89
imp 26406 26434
imp 26435 89
imp 26436 89
imp 794 26437
imp 26438 89
imp 26439 89
imp 26383 26440
imp 26441 89
imp 26442 89
all 26443
imp 26444 89
imp 26445 89
all 26446
imp 26447 89
imp 26448 89
all 26449
imp 26450 89
spec 8587 369 3027
* 51 524
s 26453
= 764 26454
imp 26455 89
all 26456
imp 26457 89
* 1 26454
+ 26459 51
= 695 26460
imp 26461 89
all 26462
imp 26463 89
imp 26464 89
imp 26458 26465
imp 26466 89
= 567 23742
imp 26468 89
all 26469
imp 26470 89
+ 23747 132
= 796 26472
imp 26473 89
all 26474
imp 26475 89
imp 26476 89
imp 26471 26477
imp 26478 89
* 831 1560
s 26480
= 174 26481
imp 26482 89
all 26483
imp 26484 89
* 1 26481
+ 26486 17
= 796 26487
imp 26488 89
all 26489
imp 26490 89
imp 26491 89
imp 26485 26492
imp 26493 89
imp 26494 1040
imp 830 26495
imp 26479 26496
imp 4318 26497
all 26498
all 26499
all 26500
all 26501
all 26502
* 4367 524
s 26504
= 567 26505
imp 26506 89
all 26507
imp 26508 89
* 1 26505
+ 26510 132
= 695 26511
imp 26512 89
all 26513
imp 26514 89
imp 26515 89
imp 26509 26516
imp 26517 89
= 670 4384
imp 26519 89
all 26520
imp 26521 89
+ 4389 117
= 17 26523
imp 26524 89
all 26525
imp 26526 89
imp 26527 89
imp 26522 26528
imp 26529 89
imp 26530 89
imp 26518 26531
imp 26532 89
imp 26533 89
imp 26503 26534
imp 26535 89
imp 26536 89
imp 794 26537
imp 26538 89
imp 26539 89
imp 26467 26540
imp 26541 89
imp 26542 89
all 26543
imp 26544 89
imp 26545 89
all 26546
imp 26547 89
spec 26449 132 3027
s 13672
= 764 26550
imp 26551 89
all 26552
imp 26553 89
* 1 26550
+ 26555 51
= 524 26556
imp 26557 89
all 26558
imp 26559 89
imp 26560 89
imp 26554 26561
imp 26562 89
= 369 787
imp 26564 89
all 26565
imp 26566 89
imp 26567 89
imp 785 26568
imp 26569 89
= 567 23591
imp 26571 89
all 26572
imp 26573 89
+ 23596 132
= 1560 26575
imp 26576 89
all 26577
imp 26578 89
imp 26579 89
imp 26574 26580
imp 26581 89
= 1113 823
imp 26583 89
all 26584
imp 26585 89
imp 26586 89
imp 821 26587
imp 26588 89
* 831 1125
s 26590
= 174 26591
imp 26592 89
all 26593
imp 26594 89
* 1 26591
+ 26596 17
= 1560 26597
imp 26598 89
all 26599
imp 26600 89
imp 26601 89
imp 26595 26602
imp 26603 89
= 1113 854
imp 26605 89
all 26606
imp 26607 89
imp 26608 89
imp 852 26609
imp 26610 89
imp 26611 2708
imp 26604 26612
imp 26589 26613
imp 26582 26614
imp 2809 26615
all 26616
all 26617
all 26618
all 26619
all 26620
* 2816 517
s 26622
= 670 26623
imp 26624 89
all 26625
imp 26626 89
* 1 26623
+ 26628 117
= 524 26629
imp 26630 89
all 26631
imp 26632 89
imp 26633 89
imp 26627 26634
imp 26635 89
= 174 2833
imp 26637 89
all 26638
imp 26639 89
+ 2838 17
= 369 26641
imp 26642 89
all 26643
imp 26644 89
imp 26645 89
imp 26640 26646
imp 26647 89
imp 26648 89
imp 26636 26649
imp 26650 89
imp 26651 89
imp 26621 26652
imp 26653 89
imp 26654 89
imp 26570 26655
imp 26656 89
imp 26657 89
imp 26563 26658
imp 26659 89
imp 26660 89
all 26661
imp 26662 89
spec 26546 117 3027
= 764 25989
imp 26665 89
all 26666
imp 26667 89
+ 25994 51
= 517 26669
imp 26670 89
all 26671
imp 26672 89
imp 26673 89
imp 26668 26674
imp 26675 89
= 221 766
imp 26677 89
all 26678
imp 26679 89
+ 771 0
= 132 26681
imp 26682 89
all 26683
imp 26684 89
imp 26685 89
imp 26680 26686
imp 26687 89
* 568 1113
s 26689
= 567 26690
imp 26691 89
all 26692
imp 26693 89
* 1 26690
+ 26695 132
= 1125 26696
imp 26697 89
all 26698
imp 26699 89
imp 26700 89
imp 26694 26701
imp 26702 89
= 670 802
imp 26704 89
all 26705
imp 26706 89
+ 807 117
= 728 26708
imp 26709 89
all 26710
imp 26711 89
imp 26712 89
imp 26707 26713
imp 26714 89
* 831 1113
s 26716
= 174 26717
imp 26718 89
all 26719
imp 26720 89
* 1 26717
+ 26722 17
= 1125 26723
imp 26724 89
all 26725
imp 26726 89
imp 26727 89
imp 26721 26728
imp 26729 89
= 7 833
imp 26731 89
all 26732
imp 26733 89
+ 838 5
= 728 26735
imp 26736 89
all 26737
imp 26738 89
imp 26739 89
imp 26734 26740
imp 26741 89
imp 26742 906
imp 26730 26743
imp 26715 26744
imp 26703 26745
imp 1398 26746
all 26747
all 26748
all 26749
all 26750
all 26751
* 1406 369
s 26753
= 174 26754
imp 26755 89
all 26756
imp 26757 89
* 1 26754
+ 26759 17
= 517 26760
imp 26761 89
all 26762
imp 26763 89
imp 26764 89
imp 26758 26765
imp 26766 89
imp 26767 26308
imp 26768 89
imp 26769 89
imp 26752 26770
imp 26771 89
imp 26772 89
imp 26688 26773
imp 26774 89
imp 26775 89
imp 26676 26776
imp 26777 89
spec 26661 17 3027
mp 26676 3027 3027
mp 26688 3027 3027
= 918 5553
imp 26782 89
all 26783
imp 26784 89
* 917 1125
s 26786
= 795 26787
imp 26788 89
all 26789
imp 26790 89
* 1 26787
+ 26792 369
= 1560 26793
imp 26794 89
all 26795
imp 26796 89
imp 26797 89
imp 26791 26798
imp 26799 89
* 25507 1125
s 26801
= 670 26802
imp 26803 89
all 26804
imp 26805 89
* 1 26802
+ 26807 117
= 1560 26808
imp 26809 89
all 26810
imp 26811 89
imp 26812 89
imp 26806 26813
imp 26814 89
* 25507 728
s 26816
= 7 26817
imp 26818 89
all 26819
imp 26820 89
* 1 26817
+ 26822 5
= 1113 26823
imp 26824 89
all 26825
imp 26826 89
imp 26827 89
imp 26821 26828
imp 26829 89
imp 10942 2680
imp 26831 89
+ 10741 2683
= 26833 20022
imp 26834 89
all 26835
imp 26836 89
imp 26837 89
all 26838
imp 26839 89
+ 10750 2683
= 26841 2695
imp 26842 89
all 26843
imp 26844 89
imp 26845 89
all 26846
imp 26847 89
imp 26848 89
imp 26840 26849
imp 26850 89
imp 26851 89
imp 26832 26852
imp 26853 89
imp 26830 26854
imp 26815 26855
imp 23494 26856
imp 26800 26857
imp 26785 26858
= 1423 5758
imp 26860 89
all 26861
imp 26862 89
* 1422 1560
s 26864
= 918 26865
imp 26866 89
all 26867
imp 26868 89
* 1 26865
+ 26870 517
= 796 26871
imp 26872 89
all 26873
imp 26874 89
imp 26875 89
imp 26869 26876
imp 26877 89
= 795 23504
imp 26879 89
all 26880
imp 26881 89
+ 23509 369
= 1125 26883
imp 26884 89
all 26885
imp 26886 89
imp 26887 89
imp 26882 26888
imp 26889 89
* 1686 1560
s 26891
= 174 26892
imp 26893 89
all 26894
imp 26895 89
* 1 26892
+ 26897 17
= 796 26898
imp 26899 89
all 26900
imp 26901 89
imp 26902 89
imp 26896 26903
imp 26904 89
* 1686 1113
s 26906
= 7 26907
imp 26908 89
all 26909
imp 26910 89
* 1 26907
+ 26912 5
= 1125 26913
imp 26914 89
all 26915
imp 26916 89
imp 26917 89
imp 26911 26918
imp 26919 89
imp 11011 89
imp 1012 26921
imp 26922 89
imp 26920 26923
imp 26905 26924
imp 26890 26925
imp 26878 26926
imp 26863 26927
all 26928
= 1405 5963
imp 26930 89
all 26931
imp 26932 89
* 919 796
s 26934
= 1423 26935
imp 26936 89
all 26937
imp 26938 89
* 1 26935
+ 26940 524
= 1394 26941
imp 26942 89
all 26943
imp 26944 89
imp 26945 89
imp 26939 26946
imp 26947 89
= 670 24037
imp 26949 89
all 26950
imp 26951 89
+ 24042 117
= 1560 26953
imp 26954 89
all 26955
imp 26956 89
imp 26957 89
imp 26952 26958
imp 26959 89
s 919
* 26961 796
s 26962
= 174 26963
imp 26964 89
all 26965
imp 26966 89
* 1 26963
+ 26968 17
= 1394 26969
imp 26970 89
all 26971
imp 26972 89
imp 26973 89
imp 26967 26974
imp 26975 89
* 26961 1125
s 26977
= 7 26978
imp 26979 89
all 26980
imp 26981 89
* 1 26978
+ 26983 5
= 1560 26984
imp 26985 89
all 26986
imp 26987 89
imp 26988 89
imp 26982 26989
imp 26990 89
+ 10825 876
+ 26992 2939
= 26993 2942
imp 26994 89
all 26995
imp 26996 89
imp 26997 89
all 26998
imp 26999 89
+ 695 890
+ 27001 2939
= 27002 2951
imp 27003 89
all 27004
imp 27005 89
imp 27006 89
all 27007
imp 27008 89
imp 27009 89
imp 27000 27010
imp 27011 89
imp 27012 89
imp 2937 27013
imp 27014 89
imp 26991 27015
imp 26976 27016
imp 26960 27017
imp 26948 27018
imp 26933 27019
all 27020
all 27021
= 4732 7400
imp 27023 89
all 27024
imp 27025 89
* 1406 1394
s 27027
= 567 27028
imp 27029 89
all 27030
imp 27031 89
* 1 27028
+ 27033 132
= 862 27034
imp 27035 89
all 27036
imp 27037 89
imp 27038 89
imp 27032 27039
imp 27040 89
= 670 24072
imp 27042 89
all 27043
imp 27044 89
+ 24077 117
= 796 27046
imp 27047 89
all 27048
imp 27049 89
imp 27050 89
imp 27045 27051
imp 27052 89
* 1496 1394
s 27054
= 174 27055
imp 27056 89
all 27057
imp 27058 89
* 1 27055
+ 27060 17
= 862 27061
imp 27062 89
all 27063
imp 27064 89
imp 27065 89
imp 27059 27066
imp 27067 89
* 1496 1560
s 27069
= 7 27070
imp 27071 89
all 27072
imp 27073 89
* 1 27070
+ 27075 5
= 796 27076
imp 27077 89
all 27078
imp 27079 89
imp 27080 89
imp 27074 27081
imp 27082 89
imp 27083 3585
imp 27068 27084
imp 27053 27085
imp 27041 27086
imp 27026 27087
all 27088
all 27089
all 27090
s 2938
= 795 27092
imp 27093 89
all 27094
imp 27095 89
* 568 862
s 27097
= 567 27098
imp 27099 89
all 27100
imp 27101 89
* 1 27098
+ 27103 132
= 878 27104
imp 27105 89
all 27106
imp 27107 89
imp 27108 89
imp 27102 27109
imp 27110 89
* 568 796
s 27112
= 670 27113
imp 27114 89
all 27115
imp 27116 89
* 1 27113
+ 27118 117
= 1394 27119
imp 27120 89
all 27121
imp 27122 89
imp 27123 89
imp 27117 27124
imp 27125 89
* 831 862
s 27127
= 174 27128
imp 27129 89
all 27130
imp 27131 89
* 1 27128
+ 27133 17
= 878 27134
imp 27135 89
all 27136
imp 27137 89
imp 27138 89
imp 27132 27139
imp 27140 89
* 831 796
s 27142
= 7 27143
imp 27144 89
all 27145
imp 27146 89
* 1 27143
+ 27148 5
= 1394 27149
imp 27150 89
all 27151
imp 27152 89
imp 27153 89
imp 27147 27154
imp 27155 89
imp 27156 4174
imp 27141 27157
imp 27126 27158
imp 27111 27159
imp 27096 27160
all 27161
all 27162
all 27163
all 27164
spec 27165 132 3027
spec 27091 117 27166
spec 27022 17 27167
spec 26929 5 27168
spec 26859 1 27169
+ 1394 1
= 27171 1485
imp 27172 89
all 27173
imp 27174 89
+ 862 1
= 27176 5
imp 27177 89
all 27178
imp 27179 89
imp 27180 23909
imp 6528 27181
spec 23918 796 23919
spec 27182 5287 27183
mp 1398 27184 3027
spec 107 796 3027
mp 27175 27185 27186
mp 1489 27170 27187
mp 26703 27188 3027
mp 26715 27189 3027
mp 26730 27190 3027
mp 26742 27191 3027
intro 27192
intro 27193
intro 27194
intro 27195
intro 27196
gen 27197
gen 27198
gen 27199
gen 27200
gen 27201
mp 26752 3027 27202
mp 26767 3027 3027
mp 26307 27204 3027
intro 27205
mp 26769 27203 27206
intro 27207
mp 26772 26781 27208
intro 27209
mp 26775 26780 27210
intro 27211
mp 26778 26779 27212
intro 27213
mp 26663 26664 27214
intro 27215
mp 26548 26549 27216
intro 27217
mp 26451 26452 27218
intro 27219
mp 8589 3027 27220
= 1423 1498
imp 27222 89
all 27223
imp 27224 89
+ 1503 524
= 132 27226
imp 27227 89
all 27228
imp 27229 89
imp 27230 89
imp 27225 27231
imp 27232 89
* 1496 369
s 27234
= 1405 27235
imp 27236 89
all 27237
imp 27238 89
* 1 27235
+ 27240 695
= 517 27241
imp 27242 89
all 27243
imp 27244 89
imp 27245 89
imp 27239 27246
imp 27247 89
= 5352 2816
imp 27249 89
all 27250
imp 27251 89
* 2816 132
s 27253
= 174 27254
imp 27255 89
all 27256
imp 27257 89
* 1 27254
+ 27259 17
= 369 27260
imp 27261 89
all 27262
imp 27263 89
imp 27264 89
imp 27258 27265
imp 27266 89
* 8818 517
s 27268
= 4732 27269
imp 27270 89
all 27271
imp 27272 89
* 1 27269
+ 27274 728
= 524 27275
imp 27276 89
all 27277
imp 27278 89
imp 27279 89
imp 27273 27280
imp 27281 89
* 8818 132
s 27283
= 7 27284
imp 27285 89
all 27286
imp 27287 89
* 1 27284
+ 27289 5
= 369 27290
imp 27291 89
all 27292
imp 27293 89
imp 27294 89
imp 27288 27295
imp 27296 89
imp 19769 4213
imp 27298 89
+ 10763 9046
= 27300 19776
imp 27301 89
all 27302
imp 27303 89
imp 27304 89
all 27305
imp 27306 89
+ 10772 9046
= 27308 16218
imp 27309 89
all 27310
imp 27311 89
imp 27312 89
all 27313
imp 27314 89
imp 27315 89
imp 27307 27316
imp 27317 89
imp 27318 89
imp 27299 27319
imp 27320 89
imp 27297 27321
imp 27282 27322
imp 27267 27323
imp 26636 27324
imp 27252 27325
= 5552 4367
imp 27327 89
all 27328
imp 27329 89
* 4367 369
s 27331
= 670 27332
imp 27333 89
all 27334
imp 27335 89
* 1 27332
+ 27337 117
= 517 27338
imp 27339 89
all 27340
imp 27341 89
imp 27342 89
imp 27336 27343
imp 27344 89
* 8954 524
s 27346
= 174 27347
imp 27348 89
all 27349
imp 27350 89
* 1 27347
+ 27352 17
= 695 27353
imp 27354 89
all 27355
imp 27356 89
imp 27357 89
imp 27351 27358
imp 27359 89
* 8954 369
s 27361
= 7 27362
imp 27363 89
all 27364
imp 27365 89
* 1 27362
+ 27367 5
= 517 27368
imp 27369 89
all 27370
imp 27371 89
imp 27372 89
imp 27366 27373
imp 27374 89
imp 27375 1879
imp 27360 27376
imp 27345 27377
imp 26518 27378
imp 27330 27379
all 27380
= 5757 1675
imp 27382 89
all 27383
imp 27384 89
* 1675 695
s 27386
= 795 27387
imp 27388 89
all 27389
imp 27390 89
* 1 27387
+ 27392 369
= 728 27393
imp 27394 89
all 27395
imp 27396 89
imp 27397 89
imp 27391 27398
imp 27399 89
* 1675 517
s 27401
= 670 27402
imp 27403 89
all 27404
imp 27405 89
* 1 27402
+ 27407 117
= 524 27408
imp 27409 89
all 27410
imp 27411 89
imp 27412 89
imp 27406 27413
imp 27414 89
* 19441 695
s 27416
= 174 27417
imp 27418 89
all 27419
imp 27420 89
* 1 27417
+ 27422 17
= 728 27423
imp 27424 89
all 27425
imp 27426 89
imp 27427 89
imp 27421 27428
imp 27429 89
* 19441 517
s 27431
= 7 27432
imp 27433 89
all 27434
imp 27435 89
* 1 27432
+ 27437 5
= 524 27438
imp 27439 89
all 27440
imp 27441 89
imp 27442 89
imp 27436 27443
imp 27444 89
+ 10848 1576
= 27446 1579
imp 27447 89
all 27448
imp 27449 89
imp 27450 89
all 27451
imp 27452 89
+ 10857 1576
= 27454 1588
imp 27455 89
all 27456
imp 27457 89
imp 27458 89
all 27459
imp 27460 89
imp 27461 89
imp 27453 27462
imp 27463 89
imp 27464 89
imp 1575 27465
imp 27466 89
imp 27445 27467
imp 27430 27468
imp 27415 27469
imp 27400 27470
imp 27385 27471
all 27472
all 27473
= 7158 5287
imp 27475 89
all 27476
imp 27477 89
* 5287 728
s 27479
= 567 27480
imp 27481 89
all 27482
imp 27483 89
* 1 27480
+ 27485 132
= 1113 27486
imp 27487 89
all 27488
imp 27489 89
imp 27490 89
imp 27484 27491
imp 27492 89
* 5287 524
s 27494
= 670 27495
imp 27496 89
all 27497
imp 27498 89
* 1 27495
+ 27500 117
= 695 27501
imp 27502 89
all 27503
imp 27504 89
imp 27505 89
imp 27499 27506
imp 27507 89
* 19565 728
s 27509
= 174 27510
imp 27511 89
all 27512
imp 27513 89
* 1 27510
+ 27515 17
= 1113 27516
imp 27517 89
all 27518
imp 27519 89
imp 27520 89
imp 27514 27521
imp 27522 89
* 19565 524
s 27524
= 7 27525
imp 27526 89
all 27527
imp 27528 89
* 1 27525
+ 27530 5
= 695 27531
imp 27532 89
all 27533
imp 27534 89
imp 27535 89
imp 27529 27536
imp 27537 89
imp 27538 3066
imp 27523 27539
imp 27508 27540
imp 27493 27541
imp 27478 27542
all 27543
all 27544
all 27545
imp 1489 26746
all 27547
all 27548
all 27549
all 27550
spec 27551 695 3027
spec 27546 5 27552
spec 27474 1 27553
spec 27381 524 27554
spec 27326 517 27555
spec 97 919 3027
mp 24070 27556 27557
mp 26767 27558 3027
mp 26307 27559 3027
mp 27248 27560 3027
mp 27233 27561 3027
mp 26223 27221 27562
intro 27563
mp 26226 26376 27564
intro 27565
mp 26374 26375 27566
intro 27567
mp 26348 3027 27568
intro 27569
gen 27570
mp 26309 26319 27571
intro 27572
dne 27573
mp 26295 3027 27574
intro 27575
gen 27576
mp 26249 26266 27577
intro 27578
dne 27579
intro 27580
mp 1716 3027 3027
intro 27582
intro 27583
mp 1718 3027 27584
intro 27585
dne 27586
mp 1716 27581 27587
intro 27588
mp 1701 3027 3027
intro 27590
intro 27591
mp 1718 3027 27592
intro 27593
dne 27594
mp 1701 27589 27595
intro 27596
mp 1719 3027 3027
intro 27598
intro 27599
mp 1721 3027 27600
intro 27601
dne 27602
mp 1719 27597 27603
intro 27604
mp 1685 3027 3027
intro 27606
intro 27607
mp 1721 3027 27608
intro 27609
dne 27610
mp 1685 27605 27611
intro 27612
mp 1722 3027 3027
intro 27614
intro 27615
mp 1724 3027 27616
intro 27617
dne 27618
mp 1722 27613 27619
intro 27620
mp 1724 3027 26117
intro 27622
dne 27623
mp 794 27621 27624
intro 27625
mp 1725 3027 3027
intro 27627
intro 27628
mp 1727 3027 27629
intro 27630
dne 27631
mp 1725 27626 27632
intro 27633
mp 1727 3027 26133
intro 27635
dne 27636
mp 779 27634 27637
intro 27638
mp 1728 27639 3027
mp 26232 3027 27640
intro 27641
gen 27642
mp 1730 3027 27643
intro 27644
dne 27645
mp 26203 3027 27646
intro 27647
gen 27648
mp 1733 3027 27649
intro 27650
dne 27651
mp 26178 3027 27652
intro 27653
gen 27654
mp 1736 3027 27655
intro 27656
dne 27657
mp 26177 3027 27658
intro 27659
gen 27660
mp 1739 3027 27661
intro 27662
dne 27663
intro 27664
gen 27665
gen 27666
gen 27667
gen 27668
mp 1842 26169 27669
intro 27670
imp 1740 89
all 27672
imp 27673 89
imp 27674 89
all 27675
imp 27676 89
imp 1671 27677
all 27678
imp 1937 89
all 27680
imp 27681 89
imp 27682 89
all 27683
imp 27684 89
ind 1671
+ 117 4506
= 10715 27687
imp 27688 89
all 27689
imp 27690 89
imp 27691 89
all 27692
imp 27693 89
= 10723 16218
imp 27695 89
all 27696
imp 27697 89
imp 27698 89
all 27699
imp 27700 89
imp 27701 89
imp 27694 27702
imp 27703 89
imp 27704 89
imp 4215 27705
imp 27706 89
imp 861 27707
imp 846 27708
imp 830 27709
imp 815 27710
imp 1112 27711
all 27712
all 27713
all 27714
all 27715
all 27716
imp 779 1914
imp 27718 89
imp 27719 89
imp 27717 27720
imp 27721 89
imp 27722 89
imp 794 27723
imp 27724 89
imp 27725 89
imp 779 27726
imp 27727 89
imp 27728 89
all 27729
imp 27730 89
imp 27731 89
all 27732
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
spec 27683 51 3027
spec 27741 0 3027
spec 1185 1 3027
mp 1185 27745 27746
intro 27747
mp 27743 27744 27748
intro 27749
mp 27685 27686 27750
= 795 5287
imp 27752 89
all 27753
imp 27754 89
imp 27755 3070
all 27756
all 27757
all 27758
all 27759
all 27760
* 26961 117
s 27762
= 918 27763
imp 27764 89
all 27765
imp 27766 89
* 1 27763
+ 27768 517
= 132 27769
imp 27770 89
all 27771
imp 27772 89
imp 27773 89
imp 27767 27774
imp 27775 89
* 26961 5
s 27777
= 795 27778
imp 27779 89
all 27780
imp 27781 89
* 1 27778
+ 27783 369
= 17 27784
imp 27785 89
all 27786
imp 27787 89
imp 27788 89
imp 27782 27789
imp 27790 89
imp 27791 89
imp 27776 27792
imp 27793 89
imp 27794 89
imp 27761 27795
imp 27796 89
imp 27797 89
imp 794 27798
imp 27799 89
imp 27800 89
imp 779 27801
imp 27802 89
imp 27803 89
all 27804
imp 27805 89
imp 27806 89
all 27807
imp 27808 89
imp 27809 89
all 27810
imp 27811 89
imp 27812 89
all 27813
imp 27814 89
imp 27815 89
all 27816
imp 27817 89
imp 27818 89
all 27819
imp 27820 89
imp 1550 89
all 27822
imp 27823 89
imp 27824 89
all 27825
imp 27826 89
imp 1484 89
imp 980 27828
imp 27829 89
imp 27830 89
all 27831
imp 27832 89
imp 27833 89
all 27834
+ 10848 2454
= 27836 2479
imp 27837 89
all 27838
imp 27839 89
imp 27840 89
all 27841
imp 27842 89
+ 10857 2454
= 27844 2487
imp 27845 89
all 27846
imp 27847 89
imp 27848 89
all 27849
imp 27850 89
imp 27851 89
imp 27843 27852
imp 27853 89
imp 27854 89
imp 2450 27855
imp 27856 89
imp 27857 89
all 27858
imp 27859 89
imp 27860 89
all 27861
imp 27862 89
imp 22422 27863
= 221 517
imp 27865 89
all 27866
imp 27867 89
+ 877 3890
= 27869 16591
imp 27870 89
all 27871
imp 27872 89
imp 27873 89
all 27874
imp 27875 89
+ 891 3890
= 27877 11358
imp 27878 89
all 27879
imp 27880 89
imp 27881 89
all 27882
imp 27883 89
imp 27884 89
imp 27876 27885
imp 27886 89
imp 27887 89
imp 1080 27888
imp 27889 89
imp 27890 89
all 27891
imp 27892 89
imp 27893 89
all 27894
imp 27895 89
imp 27868 27896
all 27897
spec 1392 117 3027
spec 27898 5 27899
spec 27864 1 27900
mp 364 27901 3027
= 918 8820
imp 27903 89
all 27904
imp 27905 89
+ 8825 517
= 132 27907
imp 27908 89
all 27909
imp 27910 89
imp 27911 89
imp 27906 27912
imp 27913 89
imp 27914 8849
imp 27915 89
imp 27916 89
imp 19192 27917
imp 27918 89
imp 27919 89
imp 794 27920
imp 27921 89
imp 27922 89
imp 779 27923
imp 27924 89
imp 27925 89
all 27926
imp 27927 89
imp 27928 89
all 27929
imp 27930 89
imp 27931 89
all 27932
imp 27933 89
imp 27934 89
all 27935
imp 27936 89
imp 27937 89
all 27938
imp 27939 89
imp 27940 89
all 27941
imp 27942 89
imp 19277 89
all 27944
imp 27945 89
imp 27946 89
all 27947
imp 27948 89
= 1423 8820
imp 27950 89
all 27951
imp 27952 89
+ 8825 524
= 132 27954
imp 27955 89
all 27956
imp 27957 89
imp 27958 89
imp 27953 27959
imp 27960 89
imp 27961 8849
imp 27962 89
imp 27963 89
imp 19192 27964
imp 27965 89
imp 27966 89
imp 794 27967
imp 27968 89
imp 27969 89
imp 779 27970
imp 27971 89
imp 27972 89
all 27973
imp 27974 89
imp 27975 89
all 27976
imp 27977 89
imp 27978 89
all 27979
imp 27980 89
imp 27981 89
all 27982
imp 27983 89
imp 27984 89
all 27985
imp 27986 89
spec 27947 5 3027
spec 27985 1 3027
= 1405 2833
imp 27990 89
all 27991
imp 27992 89
+ 2838 695
= 17 27994
imp 27995 89
all 27996
imp 27997 89
imp 27998 89
imp 27993 27999
imp 28000 89
imp 28001 89
imp 8302 28002
imp 28003 89
imp 28004 89
imp 2815 28005
imp 28006 89
imp 28007 89
imp 794 28008
imp 28009 89
imp 28010 89
imp 779 28011
imp 28012 89
imp 28013 89
all 28014
imp 28015 89
imp 28016 89
all 28017
imp 28018 89
imp 28019 89
all 28020
imp 28021 89
imp 28022 89
all 28023
imp 28024 89
imp 2436 2448
imp 28026 89
+ 10741 2454
= 28028 2468
imp 28029 89
all 28030
imp 28031 89
imp 28032 89
all 28033
imp 28034 89
+ 10750 2454
= 28036 2487
imp 28037 89
all 28038
imp 28039 89
imp 28040 89
all 28041
imp 28042 89
imp 28043 89
imp 28035 28044
imp 28045 89
imp 28046 27984
imp 28027 28047
imp 28025 28048
= 5352 4369
imp 28050 89
all 28051
imp 28052 89
+ 4374 1113
= 132 28054
imp 28055 89
all 28056
imp 28057 89
imp 28058 89
imp 28053 28059
imp 28060 89
= 4732 4384
imp 28062 89
all 28063
imp 28064 89
+ 4389 728
= 17 28066
imp 28067 89
all 28068
imp 28069 89
imp 28070 89
imp 28065 28071
imp 28072 89
imp 28073 89
imp 28061 28074
imp 28075 89
imp 28076 89
imp 8335 28077
imp 28078 89
imp 28079 89
imp 794 28080
imp 28081 89
imp 28082 89
imp 779 28083
imp 28084 89
imp 28085 89
all 28086
imp 28087 89
imp 28088 89
all 28089
imp 28090 89
imp 28091 89
all 28092
imp 28093 89
imp 28094 89
all 28095
imp 28096 89
+ 2453 3890
= 28098 16591
imp 28099 89
all 28100
imp 28101 89
imp 28102 89
all 28103
imp 28104 89
+ 2466 3890
= 28106 11358
imp 28107 89
all 28108
imp 28109 89
imp 28110 89
all 28111
imp 28112 89
imp 28113 89
imp 28105 28114
imp 28115 89
imp 28116 19277
imp 1080 28117
imp 28097 28118
all 28119
= 5552 6263
imp 28121 89
all 28122
imp 28123 89
+ 6268 1125
= 132 28125
imp 28126 89
all 28127
imp 28128 89
imp 28129 89
imp 28124 28130
imp 28131 89
imp 28132 8437
imp 28133 89
imp 28134 89
imp 8412 28135
imp 28136 89
imp 28137 89
imp 794 28138
imp 28139 89
imp 28140 89
imp 779 28141
imp 28142 89
imp 28143 89
all 28144
imp 28145 89
imp 28146 89
all 28147
imp 28148 89
imp 28149 89
all 28150
imp 28151 89
imp 28152 89
all 28153
imp 28154 89
+ 26992 3986
= 28156 11439
imp 28157 89
all 28158
imp 28159 89
imp 28160 89
all 28161
imp 28162 89
+ 27001 3986
= 28164 11370
imp 28165 89
all 28166
imp 28167 89
imp 28168 89
all 28169
imp 28170 89
imp 28171 89
imp 28163 28172
imp 28173 89
= 918 19443
imp 28175 89
all 28176
imp 28177 89
+ 19448 517
= 132 28179
imp 28180 89
all 28181
imp 28182 89
imp 28183 89
imp 28178 28184
imp 28185 89
imp 28186 19472
imp 28187 89
imp 28188 89
imp 19440 28189
imp 28190 89
imp 28191 89
imp 794 28192
imp 28193 89
imp 28194 89
imp 779 28195
imp 28196 89
imp 28197 89
all 28198
imp 28199 89
imp 28200 89
all 28201
imp 28202 89
imp 28203 89
all 28204
imp 28205 89
imp 28206 89
all 28207
imp 28208 89
imp 28174 28209
imp 3001 28210
imp 28155 28211
all 28212
all 28213
imp 1148 19619
imp 1124 28215
imp 8541 28216
all 28217
all 28218
all 28219
imp 1489 4178
all 28221
all 28222
all 28223
all 28224
all 28225
imp 28226 1530
imp 28227 89
imp 28228 89
imp 794 28229
imp 28230 89
imp 28231 89
imp 779 28232
imp 28233 89
imp 28234 89
all 28235
imp 28236 89
imp 28237 89
all 28238
imp 28239 89
imp 28240 89
all 28241
imp 28242 89
imp 28243 89
all 28244
imp 28245 89
imp 27704 28246
imp 4215 28247
imp 8620 28248
all 28249
all 28250
all 28251
all 28252
spec 1558 369 3027
spec 28253 132 28254
spec 28220 117 28255
spec 28214 17 28256
spec 28120 5 28257
spec 28049 1 28258
mp 1462 28259 3027
mp 980 28260 3027
mp 1484 28261 3027
mp 1550 27989 28262
intro 28263
mp 27987 27988 28264
intro 28265
intro 28266
mp 1484 3027 3027
intro 28268
intro 28269
mp 27829 3027 28270
intro 28271
dne 28272
mp 1484 28267 28273
intro 28274
mp 980 3027 3027
intro 28276
intro 28277
mp 27829 3027 28278
intro 28279
dne 28280
mp 980 28275 28281
intro 28282
mp 27830 28283 3027
mp 27949 3027 28284
intro 28285
gen 28286
mp 27832 3027 28287
intro 28288
dne 28289
mp 27943 3027 28290
intro 28291
gen 28292
mp 27835 27902 28293
intro 28294
dne 28295
mp 27827 3027 28296
intro 28297
gen 28298
mp 1667 3027 28299
intro 28300
dne 28301
mp 27821 3027 28302
intro 28303
gen 28304
mp 1670 3027 28305
intro 28306
dne 28307
intro 28308
gen 28309
mp 27679 27751 28310
intro 28311
gen 28312
mp 1674 27671 28313
intro 28314
= 918 8835
imp 28316 89
all 28317
imp 28318 89
+ 8840 517
= 17 28320
imp 28321 89
all 28322
imp 28323 89
imp 28324 89
imp 28319 28325
imp 28326 89
imp 28327 89
imp 27961 28328
imp 28329 89
imp 28330 89
imp 19192 28331
imp 28332 89
imp 28333 89
imp 794 28334
imp 28335 89
imp 28336 89
imp 779 28337
imp 28338 89
imp 28339 89
all 28340
imp 28341 89
imp 28342 89
all 28343
imp 28344 89
imp 28345 89
all 28346
imp 28347 89
imp 28348 89
all 28349
imp 28350 89
= 1405 19458
imp 28352 89
all 28353
imp 28354 89
+ 19463 695
= 17 28356
imp 28357 89
all 28358
imp 28359 89
imp 28360 89
imp 28355 28361
imp 28362 89
imp 28363 89
imp 19456 28364
imp 28365 89
imp 28366 89
imp 19440 28367
imp 28368 89
imp 28369 89
imp 794 28370
imp 28371 89
imp 28372 89
imp 779 28373
imp 28374 89
imp 28375 89
all 28376
imp 28377 89
imp 28378 89
all 28379
imp 28380 89
imp 28381 89
all 28382
imp 28383 89
imp 28384 89
all 28385
imp 28386 89
= 5352 19567
imp 28388 89
all 28389
imp 28390 89
+ 19572 1113
= 132 28392
imp 28393 89
all 28394
imp 28395 89
imp 28396 89
imp 28391 28397
imp 28398 89
= 4732 19582
imp 28400 89
all 28401
imp 28402 89
+ 19587 728
= 17 28404
imp 28405 89
all 28406
imp 28407 89
imp 28408 89
imp 28403 28409
imp 28410 89
imp 28411 89
imp 28399 28412
imp 28413 89
imp 28414 89
imp 19564 28415
imp 28416 89
imp 28417 89
imp 794 28418
imp 28419 89
imp 28420 89
imp 779 28421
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
imp 28432 89
all 28433
imp 28434 89
= 1405 8971
imp 28436 89
all 28437
imp 28438 89
+ 8976 695
= 17 28440
imp 28441 89
all 28442
imp 28443 89
imp 28444 89
imp 28439 28445
imp 28446 89
= 174 5287
imp 28448 89
all 28449
imp 28450 89
imp 28451 705
all 28452
all 28453
imp 28454 89
imp 28447 28455
imp 28456 89
imp 28457 89
all 28458
imp 28459 89
imp 28460 89
all 28461
= 670 19458
imp 28463 89
all 28464
imp 28465 89
+ 19463 117
= 17 28467
imp 28468 89
all 28469
imp 28470 89
imp 28471 89
imp 28466 28472
imp 28473 89
= 174 1485
imp 28475 89
all 28476
imp 28477 89
imp 28478 24888
all 28479
all 28480
imp 28481 89
imp 28474 28482
imp 28483 89
imp 28484 89
all 28485
imp 28486 89
imp 28487 89
all 28488
imp 28489 89
imp 2144 330
imp 688 28491
all 28492
all 28493
imp 28494 89
imp 684 28495
imp 28496 89
imp 28497 89
all 28498
imp 28499 89
imp 28500 89
all 28501
imp 28502 89
all 28503
= 1125 697
imp 28505 89
all 28506
imp 28507 89
imp 28508 89
imp 694 28509
imp 28510 89
imp 28511 330
imp 688 28512
all 28513
all 28514
imp 28515 89
imp 684 28516
imp 28517 89
imp 28518 89
all 28519
imp 28520 89
imp 28521 89
all 28522
imp 28523 89
all 28524
all 28525
spec 720 117 3027
spec 28526 17 28527
spec 28504 919 28528
spec 28490 369 28529
imp 27096 4178
all 28531
all 28532
all 28533
all 28534
all 28535
s 1485
* 28537 117
s 28538
= 5552 28539
imp 28540 89
all 28541
imp 28542 89
* 1 28539
+ 28544 1125
= 132 28545
imp 28546 89
all 28547
imp 28548 89
imp 28549 89
imp 28543 28550
imp 28551 89
* 28537 5
s 28553
= 5352 28554
imp 28555 89
all 28556
imp 28557 89
* 1 28554
+ 28559 1113
= 17 28560
imp 28561 89
all 28562
imp 28563 89
imp 28564 89
imp 28558 28565
imp 28566 89
imp 28567 89
imp 28552 28568
imp 28569 89
imp 28570 89
imp 28536 28571
imp 28572 89
imp 28573 89
imp 794 28574
imp 28575 89
imp 28576 89
imp 779 28577
imp 28578 89
imp 28579 89
all 28580
imp 28581 89
imp 28582 89
all 28583
imp 28584 89
imp 28585 89
all 28586
imp 28587 89
imp 28588 89
all 28589
imp 28590 89
s 3559
= 795 28592
imp 28593 89
all 28594
imp 28595 89
imp 28596 4360
all 28597
all 28598
all 28599
all 28600
all 28601
s 5553
* 28603 117
s 28604
= 5757 28605
imp 28606 89
all 28607
imp 28608 89
* 1 28605
+ 28610 1560
= 132 28611
imp 28612 89
all 28613
imp 28614 89
imp 28615 89
imp 28609 28616
imp 28617 89
* 28603 5
s 28619
= 5552 28620
imp 28621 89
all 28622
imp 28623 89
* 1 28620
+ 28625 1125
= 17 28626
imp 28627 89
all 28628
imp 28629 89
imp 28630 89
imp 28624 28631
imp 28632 89
imp 28633 89
imp 28618 28634
imp 28635 89
imp 28636 89
imp 28602 28637
imp 28638 89
imp 28639 89
imp 794 28640
imp 28641 89
imp 28642 89
imp 779 28643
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
= 174 5553
imp 28658 89
all 28659
imp 28660 89
imp 28661 705
all 28662
all 28663
imp 28664 89
imp 28411 28665
imp 28666 89
imp 28667 89
all 28668
imp 28669 89
imp 28670 89
all 28671
= 670 28554
imp 28673 89
all 28674
imp 28675 89
+ 28559 117
= 17 28677
imp 28678 89
all 28679
imp 28680 89
imp 28681 89
imp 28676 28682
imp 28683 89
= 174 5758
imp 28685 89
all 28686
imp 28687 89
imp 28688 24888
all 28689
all 28690
imp 28691 89
imp 28684 28692
imp 28693 89
imp 28694 89
all 28695
imp 28696 89
imp 28697 89
all 28698
imp 28699 89
spec 28504 2816 28528
spec 28700 517 28701
s 4148
= 795 28703
imp 28704 89
all 28705
imp 28706 89
imp 28707 4479
all 28708
all 28709
all 28710
all 28711
all 28712
s 5758
* 28714 117
s 28715
= 7158 28716
imp 28717 89
all 28718
imp 28719 89
* 1 28716
+ 28721 796
= 132 28722
imp 28723 89
all 28724
imp 28725 89
imp 28726 89
imp 28720 28727
imp 28728 89
* 28714 5
s 28730
= 5757 28731
imp 28732 89
all 28733
imp 28734 89
* 1 28731
+ 28736 1560
= 17 28737
imp 28738 89
all 28739
imp 28740 89
imp 28741 89
imp 28735 28742
imp 28743 89
imp 28744 89
imp 28729 28745
imp 28746 89
imp 28747 89
imp 28713 28748
imp 28749 89
imp 28750 89
imp 794 28751
imp 28752 89
imp 28753 89
imp 779 28754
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
s 4330
= 795 28769
imp 28770 89
all 28771
imp 28772 89
imp 28773 4870
all 28774
all 28775
all 28776
all 28777
all 28778
s 5963
* 28780 117
s 28781
= 7283 28782
imp 28783 89
all 28784
imp 28785 89
* 1 28782
+ 28787 1394
= 132 28788
imp 28789 89
all 28790
imp 28791 89
imp 28792 89
imp 28786 28793
imp 28794 89
* 28780 5
s 28796
= 7158 28797
imp 28798 89
all 28799
imp 28800 89
* 1 28797
+ 28802 796
= 17 28803
imp 28804 89
all 28805
imp 28806 89
imp 28807 89
imp 28801 28808
imp 28809 89
imp 28810 89
imp 28795 28811
imp 28812 89
imp 28813 89
imp 28779 28814
imp 28815 89
imp 28816 89
imp 794 28817
imp 28818 89
imp 28819 89
imp 779 28820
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
imp 28831 89
all 28832
imp 28833 89
= 524 772
imp 28835 89
all 28836
imp 28837 89
imp 28838 89
imp 770 28839
imp 28840 89
= 1560 808
imp 28842 89
all 28843
imp 28844 89
imp 28845 89
imp 806 28846
imp 28847 89
= 1560 839
imp 28849 89
all 28850
imp 28851 89
imp 28852 89
imp 837 28853
imp 28854 89
imp 28855 4476
imp 830 28856
imp 28848 28857
imp 28707 28858
all 28859
all 28860
all 28861
all 28862
all 28863
= 524 28722
imp 28865 89
all 28866
imp 28867 89
imp 28868 89
imp 28720 28869
imp 28870 89
imp 28871 28745
imp 28872 89
imp 28873 89
imp 28864 28874
imp 28875 89
imp 28876 89
imp 794 28877
imp 28878 89
imp 28879 89
imp 28841 28880
imp 28881 89
imp 28882 89
all 28883
imp 28884 89
imp 28885 89
all 28886
imp 28887 89
imp 28888 89
all 28889
imp 28890 89
spec 28832 117 3027
imp 26730 4357
imp 830 28893
imp 26703 28894
imp 28596 28895
all 28896
all 28897
all 28898
all 28899
all 28900
* 28603 369
s 28902
= 5757 28903
imp 28904 89
all 28905
imp 28906 89
* 1 28903
+ 28908 1560
= 517 28909
imp 28910 89
all 28911
imp 28912 89
imp 28913 89
imp 28907 28914
imp 28915 89
imp 28916 28634
imp 28917 89
imp 28918 89
imp 28901 28919
imp 28920 89
imp 28921 89
imp 794 28922
imp 28923 89
imp 28924 89
imp 26676 28925
imp 28926 89
imp 28927 89
all 28928
imp 28929 89
imp 28930 89
all 28931
imp 28932 89
spec 28889 17 3027
= 764 25961
imp 28935 89
all 28936
imp 28937 89
+ 25966 51
= 369 28939
imp 28940 89
all 28941
imp 28942 89
imp 28943 89
imp 28938 28944
imp 28945 89
= 117 787
imp 28947 89
all 28948
imp 28949 89
imp 28950 89
imp 785 28951
imp 28952 89
= 567 24533
imp 28954 89
all 28955
imp 28956 89
+ 24538 132
= 1113 28958
imp 28959 89
all 28960
imp 28961 89
imp 28962 89
imp 28957 28963
imp 28964 89
= 695 823
imp 28966 89
all 28967
imp 28968 89
imp 28969 89
imp 821 28970
imp 28971 89
* 831 728
s 28973
= 174 28974
imp 28975 89
all 28976
imp 28977 89
* 1 28974
+ 28979 17
= 1113 28980
imp 28981 89
all 28982
imp 28983 89
imp 28984 89
imp 28978 28985
imp 28986 89
= 695 854
imp 28988 89
all 28989
imp 28990 89
imp 28991 89
imp 852 28992
imp 28993 89
imp 28994 4174
imp 28987 28995
imp 28972 28996
imp 28965 28997
imp 27096 28998
all 28999
all 29000
all 29001
all 29002
all 29003
* 28537 132
s 29005
= 5552 29006
imp 29007 89
all 29008
imp 29009 89
* 1 29006
+ 29011 1125
= 369 29012
imp 29013 89
all 29014
imp 29015 89
imp 29016 89
imp 29010 29017
imp 29018 89
= 117 28560
imp 29020 89
all 29021
imp 29022 89
imp 29023 89
imp 28558 29024
imp 29025 89
imp 29026 89
imp 29019 29027
imp 29028 89
imp 29029 89
imp 29004 29030
imp 29031 89
imp 29032 89
imp 28953 29033
imp 29034 89
imp 29035 89
imp 28946 29036
imp 29037 89
imp 29038 89
all 29039
imp 29040 89
spec 28931 5 3027
spec 29039 1 3027
= 221 5287
imp 29044 89
all 29045
imp 29046 89
= 221 1485
imp 29048 89
all 29049
imp 29050 89
* 51 695
s 29052
= 7 29053
imp 29054 89
all 29055
imp 29056 89
* 1 29053
+ 29058 5
= 728 29059
imp 29060 89
all 29061
imp 29062 89
imp 29063 89
imp 29057 29064
imp 29065 89
imp 29066 25986
imp 29051 29067
imp 2144 3547
imp 28661 29069
all 29070
spec 29071 0 3027
spec 29068 51 29072
spec 225 1560 3027
mp 29047 29073 29074
mp 26467 29075 3027
mp 779 3027 29076
= 221 25989
imp 29078 89
all 29079
imp 29080 89
+ 25994 0
= 517 29082
imp 29083 89
all 29084
imp 29085 89
imp 29086 89
imp 29081 29087
imp 29088 89
= 7 26550
imp 29090 89
all 29091
imp 29092 89
+ 26555 5
= 524 29094
imp 29095 89
all 29096
imp 29097 89
imp 29098 89
imp 29093 29099
imp 29100 89
imp 29101 22400
imp 29051 29102
spec 28663 0 3027
spec 29103 0 29104
mp 29047 29105 29074
mp 29089 29106 3027
mp 794 3027 29107
= 132 1001
imp 29109 89
= 7 26717
imp 29111 89
all 29112
imp 29113 89
+ 26722 5
= 1125 29115
imp 29116 89
all 29117
imp 29118 89
imp 29119 89
imp 29114 29120
imp 29121 89
= 670 26690
imp 29123 89
all 29124
imp 29125 89
+ 26695 117
= 1125 29127
imp 29128 89
all 29129
imp 29130 89
imp 29131 89
imp 29126 29132
imp 29133 89
= 918 2938
imp 29135 89
all 29136
imp 29137 89
= 795 24128
imp 29139 89
all 29140
imp 29141 89
+ 24133 369
= 1394 29143
imp 29144 89
all 29145
imp 29146 89
imp 29147 89
imp 29142 29148
imp 29149 89
= 567 26787
imp 29151 89
all 29152
imp 29153 89
+ 26792 132
= 1560 29155
imp 29156 89
all 29157
imp 29158 89
imp 29159 89
imp 29154 29160
imp 29161 89
* 25507 796
s 29163
= 670 29164
imp 29165 89
all 29166
imp 29167 89
* 1 29164
+ 29169 117
= 1394 29170
imp 29171 89
all 29172
imp 29173 89
imp 29174 89
imp 29168 29175
imp 29176 89
= 7 26802
imp 29178 89
all 29179
imp 29180 89
+ 26807 5
= 1560 29182
imp 29183 89
all 29184
imp 29185 89
imp 29186 89
imp 29181 29187
imp 29188 89
= 670 3559
imp 29190 89
all 29191
imp 29192 89
imp 29193 4145
imp 29194 89
+ 10741 4149
+ 132 4151
= 29196 29197
imp 29198 89
all 29199
imp 29200 89
imp 29201 89
all 29202
imp 29203 89
+ 10750 4149
= 29205 4161
imp 29206 89
all 29207
imp 29208 89
imp 29209 89
all 29210
imp 29211 89
imp 29212 89
imp 29204 29213
imp 29214 89
imp 29215 89
imp 29195 29216
imp 29217 89
imp 29189 29218
imp 29177 29219
imp 29162 29220
imp 29150 29221
imp 29138 29222
= 1423 3559
imp 29224 89
all 29225
imp 29226 89
* 1422 1394
s 29228
= 918 29229
imp 29230 89
all 29231
imp 29232 89
* 1 29229
+ 29234 517
= 862 29235
imp 29236 89
all 29237
imp 29238 89
imp 29239 89
imp 29233 29240
imp 29241 89
= 795 26865
imp 29243 89
all 29244
imp 29245 89
+ 26870 369
= 796 29247
imp 29248 89
all 29249
imp 29250 89
imp 29251 89
imp 29246 29252
imp 29253 89
* 1686 1394
s 29255
= 174 29256
imp 29257 89
all 29258
imp 29259 89
* 1 29256
+ 29261 17
= 862 29262
imp 29263 89
all 29264
imp 29265 89
imp 29266 89
imp 29260 29267
imp 29268 89
= 7 26892
imp 29270 89
all 29271
imp 29272 89
+ 26897 5
= 796 29274
imp 29275 89
all 29276
imp 29277 89
imp 29278 89
imp 29273 29279
imp 29280 89
+ 2453 4331
= 29282 4334
imp 29283 89
all 29284
imp 29285 89
imp 29286 89
all 29287
imp 29288 89
+ 2466 4331
= 29290 4343
imp 29291 89
all 29292
imp 29293 89
imp 29294 89
all 29295
imp 29296 89
imp 29297 89
imp 29289 29298
imp 29299 89
imp 29300 89
imp 4329 29301
imp 29302 89
imp 29281 29303
imp 29269 29304
imp 29254 29305
imp 29242 29306
imp 29227 29307
all 29308
= 1405 4148
imp 29310 89
all 29311
imp 29312 89
* 919 862
s 29314
= 1423 29315
imp 29316 89
all 29317
imp 29318 89
* 1 29315
+ 29320 524
= 878 29321
imp 29322 89
all 29323
imp 29324 89
imp 29325 89
imp 29319 29326
imp 29327 89
= 670 26935
imp 29329 89
all 29330
imp 29331 89
+ 26940 117
= 1394 29333
imp 29334 89
all 29335
imp 29336 89
imp 29337 89
imp 29332 29338
imp 29339 89
* 26961 862
s 29341
= 174 29342
imp 29343 89
all 29344
imp 29345 89
* 1 29342
+ 29347 17
= 878 29348
imp 29349 89
all 29350
imp 29351 89
imp 29352 89
imp 29346 29353
imp 29354 89
= 7 26963
imp 29356 89
all 29357
imp 29358 89
+ 26968 5
= 1394 29360
imp 29361 89
all 29362
imp 29363 89
imp 29364 89
imp 29359 29365
imp 29366 89
+ 26992 4450
= 29368 4453
imp 29369 89
all 29370
imp 29371 89
imp 29372 89
all 29373
imp 29374 89
+ 27001 4450
= 29376 4462
imp 29377 89
all 29378
imp 29379 89
imp 29380 89
all 29381
imp 29382 89
imp 29383 89
imp 29375 29384
imp 29385 89
imp 29386 89
imp 4448 29387
imp 29388 89
imp 29367 29389
imp 29355 29390
imp 29340 29391
imp 29328 29392
imp 29313 29393
all 29394
all 29395
= 4732 4330
imp 29397 89
all 29398
imp 29399 89
* 1406 878
s 29401
= 567 29402
imp 29403 89
all 29404
imp 29405 89
* 1 29402
+ 29407 132
= 1001 29408
imp 29409 89
all 29410
imp 29411 89
imp 29412 89
imp 29406 29413
imp 29414 89
= 670 27028
imp 29416 89
all 29417
imp 29418 89
+ 27033 117
= 862 29420
imp 29421 89
all 29422
imp 29423 89
imp 29424 89
imp 29419 29425
imp 29426 89
* 1496 878
s 29428
= 174 29429
imp 29430 89
all 29431
imp 29432 89
* 1 29429
+ 29434 17
= 1001 29435
imp 29436 89
all 29437
imp 29438 89
imp 29439 89
imp 29433 29440
imp 29441 89
= 7 27055
imp 29443 89
all 29444
imp 29445 89
+ 27060 5
= 862 29447
imp 29448 89
all 29449
imp 29450 89
imp 29451 89
imp 29446 29452
imp 29453 89
imp 29454 4866
imp 29442 29455
imp 29427 29456
imp 29415 29457
imp 29400 29458
all 29459
all 29460
all 29461
* 568 1001
s 29463
= 567 29464
imp 29465 89
all 29466
imp 29467 89
* 1 29464
+ 29469 132
= 1013 29470
imp 29471 89
all 29472
imp 29473 89
imp 29474 89
imp 29468 29475
imp 29476 89
= 670 27098
imp 29478 89
all 29479
imp 29480 89
+ 27103 117
= 878 29482
imp 29483 89
all 29484
imp 29485 89
imp 29486 89
imp 29481 29487
imp 29488 89
* 831 1001
s 29490
= 174 29491
imp 29492 89
all 29493
imp 29494 89
* 1 29491
+ 29496 17
= 1013 29497
imp 29498 89
all 29499
imp 29500 89
imp 29501 89
imp 29495 29502
imp 29503 89
= 7 27128
imp 29505 89
all 29506
imp 29507 89
+ 27133 5
= 878 29509
imp 29510 89
all 29511
imp 29512 89
imp 29513 89
imp 29508 29514
imp 29515 89
imp 29516 4939
imp 29504 29517
imp 29489 29518
imp 29477 29519
imp 7393 29520
all 29521
all 29522
all 29523
all 29524
spec 29525 132 3027
spec 29462 117 29526
spec 29396 17 29527
spec 29309 5 29528
spec 29223 1 29529
mp 5280 29530 3027
= 174 28592
imp 29532 89
all 29533
imp 29534 89
imp 23896 23100
imp 29535 29536
all 29537
all 29538
= 174 28703
imp 29540 89
all 29541
imp 29542 89
* 173 862
s 29544
= 7 29545
imp 29546 89
all 29547
imp 29548 89
* 1 29545
+ 29550 5
= 878 29551
imp 29552 89
all 29553
imp 29554 89
imp 29555 89
imp 29549 29556
imp 29557 89
imp 29558 23156
imp 29543 29559
all 29560
all 29561
= 918 27092
imp 29563 89
all 29564
imp 29565 89
= 7 23481
imp 29567 89
all 29568
imp 29569 89
+ 23486 5
= 1113 29571
imp 29572 89
all 29573
imp 29574 89
imp 29575 89
imp 29570 29576
imp 29577 89
imp 29578 24141
imp 29566 29579
imp 29562 29580
= 174 28769
imp 29582 89
all 29583
imp 29584 89
* 173 878
s 29586
= 7 29587
imp 29588 89
all 29589
imp 29590 89
* 1 29587
+ 29592 5
= 1001 29593
imp 29594 89
all 29595
imp 29596 89
imp 29597 89
imp 29591 29598
imp 29599 89
imp 29600 23248
imp 29585 29601
all 29602
all 29603
imp 23100 23896
imp 29535 29605
imp 29604 29606
all 29607
* 173 1001
s 29609
= 7 29610
imp 29611 89
all 29612
imp 29613 89
* 1 29610
+ 29615 5
= 1013 29616
imp 29617 89
all 29618
imp 29619 89
imp 29620 89
imp 29614 29621
imp 29622 89
imp 29623 23861
imp 516 29624
all 29625
all 29626
imp 23156 29558
imp 745 29628
imp 29627 29629
all 29630
all 29631
* 173 1013
s 29633
= 7 29634
imp 29635 89
all 29636
imp 29637 89
* 1 29634
+ 29639 5
= 2938 29640
imp 29641 89
all 29642
imp 29643 89
imp 29644 89
imp 29638 29645
imp 29646 89
= 862 526
imp 29648 89
all 29649
imp 29650 89
imp 29651 89
imp 523 29652
imp 29653 89
imp 29647 29654
imp 516 29655
all 29656
all 29657
= 796 648
imp 29659 89
all 29660
imp 29661 89
imp 29662 89
imp 646 29663
imp 29664 89
imp 29665 29600
imp 745 29666
imp 29658 29667
all 29668
all 29669
all 29670
* 173 2938
s 29672
= 7 29673
imp 29674 89
all 29675
imp 29676 89
* 1 29673
+ 29678 5
= 3559 29679
imp 29680 89
all 29681
imp 29682 89
imp 29683 89
imp 29677 29684
imp 29685 89
imp 29686 533
imp 516 29687
all 29688
all 29689
imp 752 29623
imp 745 29691
imp 29690 29692
all 29693
all 29694
all 29695
all 29696
= 4148 730
imp 29698 89
all 29699
imp 29700 89
imp 29701 89
imp 727 29702
imp 29703 89
imp 29704 533
imp 516 29705
all 29706
all 29707
= 2938 526
imp 29709 89
all 29710
imp 29711 89
imp 29712 89
imp 523 29713
imp 29714 89
imp 752 29715
imp 745 29716
imp 29708 29717
all 29718
all 29719
all 29720
all 29721
all 29722
spec 761 1560 3027
spec 29723 1125 29724
spec 29697 695 29725
spec 29671 524 29726
spec 29632 5963 29727
spec 29608 132 29728
spec 29581 117 29729
mp 29539 29730 3027
+ 1013 1
= 29732 7400
imp 29733 89
all 29734
imp 29735 89
+ 2938 1
= 29737 5
imp 29738 89
all 29739
imp 29740 89
imp 29741 23909
imp 29138 29742
spec 23918 1001 23919
spec 29743 5963 29744
mp 5280 29745 3027
spec 107 1001 3027
mp 29736 29746 29747
mp 19558 29731 29748
mp 815 29749 3027
mp 26479 29531 29750
imp 23248 737
imp 29535 29752
all 29753
all 29754
imp 23861 2144
imp 29543 29756
all 29757
all 29758
* 917 524
s 29760
= 7 29761
imp 29762 89
all 29763
imp 29764 89
* 1 29761
+ 29766 5
= 695 29767
imp 29768 89
all 29769
imp 29770 89
imp 29771 89
imp 29765 29772
imp 29773 89
= 7 26787
imp 29775 89
all 29776
imp 29777 89
+ 26792 5
= 1560 29779
imp 29780 89
all 29781
imp 29782 89
imp 29783 89
imp 29778 29784
imp 29785 89
imp 29774 29786
imp 29566 29787
imp 29759 29788
imp 29585 29536
all 29790
all 29791
imp 737 23248
imp 29535 29793
imp 29792 29794
all 29795
imp 516 29559
all 29797
all 29798
imp 2144 23861
imp 745 29800
imp 29799 29801
all 29802
all 29803
imp 29600 25088
imp 516 29805
all 29806
all 29807
= 1125 648
imp 29809 89
all 29810
imp 29811 89
imp 29812 89
imp 646 29813
imp 29814 89
imp 29815 23896
imp 745 29816
imp 29808 29817
all 29818
all 29819
all 29820
imp 29623 533
imp 516 29822
all 29823
all 29824
imp 752 29558
imp 745 29826
imp 29825 29827
all 29828
all 29829
all 29830
all 29831
= 2938 730
imp 29833 89
all 29834
imp 29835 89
imp 29836 89
imp 727 29837
imp 29838 89
imp 29839 533
imp 516 29840
all 29841
all 29842
= 1001 526
imp 29844 89
all 29845
imp 29846 89
imp 29847 89
imp 523 29848
imp 29849 89
imp 752 29850
imp 745 29851
imp 29843 29852
all 29853
all 29854
all 29855
all 29856
all 29857
spec 761 1113 3027
spec 29858 728 29859
spec 29832 517 29860
spec 29821 369 29861
spec 29804 5963 29862
spec 29796 132 29863
spec 29789 17 29864
mp 29755 29865 3027
mp 19558 29866 29748
mp 830 29867 3027
mp 29134 29751 29868
+ 831 1
= 29870 7400
imp 29871 89
all 29872
imp 29873 89
+ 25507 1
= 29875 27092
imp 29876 89
all 29877
imp 29878 89
= 7 29164
imp 29880 89
all 29881
imp 29882 89
+ 29169 5
= 1394 29884
imp 29885 89
all 29886
imp 29887 89
imp 29888 89
imp 29883 29889
imp 29890 89
imp 26830 29891
imp 29879 29892
imp 29562 29893
spec 29608 566 29728
spec 29894 5 29895
mp 29539 29896 3027
= 29875 6
imp 29898 89
all 29899
imp 29900 89
imp 23909 29901
spec 180 566 3027
spec 29902 1001 29903
mp 5280 29904 3027
mp 29874 29897 29905
mp 846 29906 3027
mp 26494 29869 29907
* 25507 524
s 29909
= 7 29910
imp 29911 89
all 29912
imp 29913 89
* 1 29910
+ 29915 5
= 695 29916
imp 29917 89
all 29918
imp 29919 89
imp 29920 89
imp 29914 29921
imp 29922 89
imp 29923 29189
imp 29879 29924
imp 29759 29925
spec 29796 566 29863
spec 29926 1 29927
mp 29755 29928 3027
mp 29874 29929 29905
mp 861 29930 3027
mp 29122 29908 29931
intro 29932
= 3470 1013
imp 29934 89
all 29935
imp 29936 89
= 4536 5
imp 29938 89
all 29939
imp 29940 89
imp 6542 23909
imp 29941 29942
spec 215 132 3027
spec 29943 1001 29944
= 918 6
imp 29946 89
all 29947
imp 29948 89
imp 29949 29941
spec 257 132 3027
spec 29950 1001 29951
mp 19558 29952 3027
mp 29937 29945 29953
mp 29110 29954 3027
mp 5280 29933 29955
mp 3585 3027 29956
intro 29957
= 7283 848
imp 29959 89
all 29960
imp 29961 89
+ 853 1394
= 524 29963
imp 29964 89
all 29965
imp 29966 89
imp 29967 89
imp 29962 29968
imp 29969 89
= 174 29910
imp 29971 89
all 29972
imp 29973 89
+ 29915 17
= 695 29975
imp 29976 89
all 29977
imp 29978 89
imp 29979 89
imp 29974 29980
imp 29981 89
imp 29923 109
imp 29982 29983
* 1686 695
s 29985
= 174 29986
imp 29987 89
all 29988
imp 29989 89
* 1 29986
+ 29991 17
= 728 29992
imp 29993 89
all 29994
imp 29995 89
imp 29996 89
imp 29990 29997
imp 29998 89
= 7 29986
imp 30000 89
all 30001
imp 30002 89
+ 29991 5
= 728 30004
imp 30005 89
all 30006
imp 30007 89
imp 30008 89
imp 30003 30009
imp 30010 89
imp 30011 109
imp 29999 30012
all 30013
= 174 1997
imp 30015 89
all 30016
imp 30017 89
+ 2002 17
= 1113 30019
imp 30020 89
all 30021
imp 30022 89
imp 30023 89
imp 30018 30024
imp 30025 89
imp 2010 109
imp 30026 30027
all 30028
all 30029
= 1125 467
imp 30031 89
all 30032
imp 30033 89
imp 30034 89
imp 465 30035
imp 30036 89
= 1125 622
imp 30038 89
all 30039
imp 30040 89
imp 30041 89
imp 621 30042
imp 30043 89
imp 30044 109
imp 30037 30045
all 30046
all 30047
all 30048
spec 635 517 3027
spec 30049 369 30050
spec 30030 566 30051
spec 30014 1 30052
spec 29984 796 30053
mp 861 30054 3027
+ 5553 1
s 6
* 30057 524
s 30058
= 30056 30059
imp 30060 89
all 30061
imp 30062 89
* 1 30059
+ 30064 862
= 695 30065
imp 30066 89
all 30067
imp 30068 89
imp 30069 89
imp 30063 30070
imp 30071 89
subst 1977 132 1001 3027 6731
subst 30072 1001 132 30073 3027
mp 29970 30055 30074
subst 2044 1 796 30075 4757
= 30056 3559
imp 30077 89
all 30078
imp 30079 89
imp 30080 89
imp 4144 30081
imp 30082 89
= 29196 4161
imp 30084 89
all 30085
imp 30086 89
imp 30087 89
all 30088
imp 30089 89
+ 878 4151
= 29205 30091
imp 30092 89
all 30093
imp 30094 89
imp 30095 89
all 30096
imp 30097 89
imp 30098 89
imp 30090 30099
imp 30100 89
imp 30101 89
imp 30083 30102
imp 30103 89
= 30056 833
imp 30105 89
all 30106
imp 30107 89
+ 838 862
= 728 30109
imp 30110 89
all 30111
imp 30112 89
imp 30113 89
imp 30108 30114
imp 30115 89
= 670 26817
imp 30117 89
all 30118
imp 30119 89
+ 26822 117
= 1113 30121
imp 30122 89
all 30123
imp 30124 89
imp 30125 89
imp 30120 30126
imp 30127 89
imp 26830 1317
imp 30128 30129
= 174 26907
imp 30131 89
all 30132
imp 30133 89
+ 26912 17
= 1125 30135
imp 30136 89
all 30137
imp 30138 89
imp 30139 89
imp 30134 30140
imp 30141 89
imp 26920 109
imp 30142 30143
all 30144
= 174 23128
imp 30146 89
all 30147
imp 30148 89
+ 23133 17
= 1560 30150
imp 30151 89
all 30152
imp 30153 89
imp 30154 89
imp 30149 30155
imp 30156 89
imp 23141 109
imp 30157 30158
all 30159
all 30160
= 796 467
imp 30162 89
all 30163
imp 30164 89
imp 30165 89
imp 465 30166
imp 30167 89
= 796 622
imp 30169 89
all 30170
imp 30171 89
imp 30172 89
imp 621 30173
imp 30174 89
imp 30175 109
imp 30168 30176
all 30177
all 30178
all 30179
spec 635 695 3027
spec 30180 524 30181
spec 30161 566 30182
spec 30145 5 30183
spec 30130 1394 30184
mp 846 30185 3027
+ 5758 1
* 30057 728
s 30188
= 30187 30189
imp 30190 89
all 30191
imp 30192 89
* 1 30189
+ 30194 878
= 1113 30195
imp 30196 89
all 30197
imp 30198 89
imp 30199 89
imp 30193 30200
imp 30201 89
subst 30202 1001 132 30073 3027
mp 30116 30186 30203
subst 1222 5 1394 30204 19100
= 30187 3559
imp 30206 89
all 30207
imp 30208 89
imp 30209 30081
imp 30210 89
+ 2465 1801
+ 30212 4149
+ 1001 4151
= 30213 30214
imp 30215 89
all 30216
imp 30217 89
imp 30218 89
all 30219
imp 30220 89
+ 517 1812
+ 30222 4149
= 30223 30091
imp 30224 89
all 30225
imp 30226 89
imp 30227 89
all 30228
imp 30229 89
imp 30230 89
imp 30221 30231
imp 30232 89
imp 30233 89
imp 30211 30234
imp 30235 89
= 30187 817
imp 30237 89
all 30238
imp 30239 89
+ 822 878
= 524 30241
imp 30242 89
all 30243
imp 30244 89
imp 30245 89
imp 30240 30246
imp 30247 89
= 567 29761
imp 30249 89
all 30250
imp 30251 89
+ 29766 132
= 695 30253
imp 30254 89
all 30255
imp 30256 89
imp 30257 89
imp 30252 30258
imp 30259 89
imp 29774 19131
imp 30260 30261
* 1422 695
s 30263
= 174 30264
imp 30265 89
all 30266
imp 30267 89
* 1 30264
+ 30269 17
= 728 30270
imp 30271 89
all 30272
imp 30273 89
imp 30274 89
imp 30268 30275
imp 30276 89
= 7 30264
imp 30278 89
all 30279
imp 30280 89
+ 30269 5
= 728 30282
imp 30283 89
all 30284
imp 30285 89
imp 30286 89
imp 30281 30287
imp 30288 89
imp 30289 109
imp 30277 30290
all 30291
spec 30030 132 30051
spec 30292 17 30293
spec 30262 862 30294
mp 830 30295 3027
+ 5963 1
* 6 524
s 30298
= 30297 30299
imp 30300 89
all 30301
imp 30302 89
* 1 30299
+ 30304 1001
= 695 30305
imp 30306 89
all 30307
imp 30308 89
imp 30309 89
imp 30303 30310
imp 30311 89
* 7400 1113
s 30313
= 30187 30314
imp 30315 89
all 30316
imp 30317 89
* 1 30314
+ 30319 878
= 1125 30320
imp 30321 89
all 30322
imp 30323 89
imp 30324 89
imp 30318 30325
imp 30326 89
+ 7400 1
= 30328 7400
imp 30329 89
all 30330
imp 30331 89
+ 27092 1
= 30333 27092
imp 30334 89
all 30335
imp 30336 89
* 27092 1125
s 30338
= 7 30339
imp 30340 89
all 30341
imp 30342 89
* 1 30339
+ 30344 5
= 1560 30345
imp 30346 89
all 30347
imp 30348 89
imp 30349 89
imp 30343 30350
imp 30351 89
* 27092 524
s 30353
= 7 30354
imp 30355 89
all 30356
imp 30357 89
* 1 30354
+ 30359 5
= 695 30360
imp 30361 89
all 30362
imp 30363 89
imp 30364 89
imp 30358 30365
imp 30366 89
imp 30352 30367
imp 30337 30368
spec 29754 1001 3027
spec 30369 862 30370
spec 97 5963 3027
mp 30332 30371 30372
mp 30327 30373 3027
subst 30312 1001 132 30073 30374
mp 30248 30296 30375
subst 1202 17 862 30376 3647
* 875 1013
+ 1812 30378
+ 30379 4149
= 30380 30214
imp 30381 89
all 30382
imp 30383 89
imp 30384 89
all 30385
imp 30386 89
* 763 1013
+ 17 30388
+ 30389 4149
= 30390 30091
imp 30391 89
all 30392
imp 30393 89
imp 30394 89
all 30395
imp 30396 89
imp 30397 89
imp 30387 30398
imp 30399 89
imp 30400 89
imp 30211 30401
imp 30402 89
= 30297 802
imp 30404 89
all 30405
imp 30406 89
+ 807 1001
= 728 30408
imp 30409 89
all 30410
imp 30411 89
imp 30412 89
imp 30407 30413
imp 30414 89
= 795 23481
imp 30416 89
all 30417
imp 30418 89
+ 23486 369
= 1113 30420
imp 30421 89
all 30422
imp 30423 89
imp 30424 89
imp 30419 30425
imp 30426 89
imp 29578 19033
imp 30427 30428
= 174 23504
imp 30430 89
all 30431
imp 30432 89
+ 23509 17
= 1125 30434
imp 30435 89
all 30436
imp 30437 89
imp 30438 89
imp 30433 30439
imp 30440 89
imp 23517 109
imp 30441 30442
all 30443
spec 30161 132 30182
spec 30444 117 30445
spec 30429 878 30446
mp 815 30447 3027
* 6 728
s 30449
= 30328 30450
imp 30451 89
all 30452
imp 30453 89
* 1 30450
+ 30455 1013
= 1113 30456
imp 30457 89
all 30458
imp 30459 89
imp 30460 89
imp 30454 30461
imp 30462 89
* 7400 1560
s 30464
= 30297 30465
imp 30466 89
all 30467
imp 30468 89
* 1 30465
+ 30470 1001
= 796 30471
imp 30472 89
all 30473
imp 30474 89
imp 30475 89
imp 30469 30476
imp 30477 89
* 27092 796
s 30479
= 7 30480
imp 30481 89
all 30482
imp 30483 89
* 1 30480
+ 30485 5
= 1394 30486
imp 30487 89
all 30488
imp 30489 89
imp 30490 89
imp 30484 30491
imp 30492 89
* 27092 728
s 30494
= 7 30495
imp 30496 89
all 30497
imp 30498 89
* 1 30495
+ 30500 5
= 1113 30501
imp 30502 89
all 30503
imp 30504 89
imp 30505 89
imp 30499 30506
imp 30507 89
imp 30493 30508
imp 30337 30509
spec 29538 1001 3027
spec 30510 878 30511
mp 30332 30512 30372
mp 30478 30513 3027
subst 30463 1001 132 30073 30514
mp 30415 30448 30515
subst 2167 117 878 30516 6674
* 875 1001
+ 30388 30518
+ 30519 3560
+ 878 3562
= 30520 30521
imp 30522 89
all 30523
imp 30524 89
imp 30525 89
all 30526
imp 30527 89
* 763 1001
+ 1013 30529
+ 30530 3560
+ 862 3562
= 30531 30532
imp 30533 89
all 30534
imp 30535 89
imp 30536 89
all 30537
imp 30538 89
imp 30539 89
imp 30528 30540
imp 30541 89
= 30056 2938
imp 30543 89
all 30544
imp 30545 89
= 7283 2938
imp 30547 89
all 30548
imp 30549 89
imp 30550 89
imp 30546 30551
imp 30552 89
mp 30553 3027 3027
mp 30542 30554 3027
intro 30555
subst 30403 878 117 30517 30556
subst 30236 862 17 30377 30557
subst 30104 1394 5 30205 30558
subst 29218 796 1 30076 30559
mp 3585 3027 30560
intro 30561
mp 29110 29958 30562
intro 30563
dne 30564
intro 30565
intro 30566
intro 30567
intro 30568
intro 30569
gen 30570
gen 30571
gen 30572
gen 30573
gen 30574
mp 19564 3027 30575
mp 28399 3027 3027
mp 28411 30577 3027
intro 30578
mp 28414 30576 30579
intro 30580
mp 28417 29108 30581
intro 30582
mp 28420 29077 30583
intro 30584
mp 28423 29043 30585
intro 30586
mp 29041 29042 30587
intro 30588
mp 28933 28934 30589
intro 30590
mp 28891 28892 30591
intro 30592
intro 30593
mp 28664 3027 3027
intro 30595
intro 30596
mp 28666 3027 30597
intro 30598
dne 30599
mp 28664 30594 30600
intro 30601
mp 28411 3027 3027
intro 30603
intro 30604
mp 28666 3027 30605
intro 30606
dne 30607
mp 28411 30602 30608
intro 30609
mp 28667 30610 3027
mp 28834 3027 30611
intro 30612
gen 30613
mp 28669 3027 30614
intro 30615
dne 30616
mp 28768 3027 30617
intro 30618
gen 30619
mp 28672 28702 30620
intro 30621
dne 30622
intro 30623
mp 28454 3027 3027
intro 30625
intro 30626
mp 28456 3027 30627
intro 30628
dne 30629
mp 28454 30624 30630
intro 30631
mp 28447 3027 3027
intro 30633
intro 30634
mp 28456 3027 30635
intro 30636
dne 30637
mp 28447 30632 30638
intro 30639
mp 28457 30640 3027
mp 28657 3027 30641
intro 30642
gen 30643
mp 28459 3027 30644
intro 30645
dne 30646
mp 28591 3027 30647
intro 30648
gen 30649
mp 28462 28530 30650
intro 30651
dne 30652
intro 30653
mp 1438 3027 3027
intro 30655
intro 30656
mp 1440 3027 30657
intro 30658
dne 30659
mp 1438 30654 30660
intro 30661
mp 1421 3027 3027
intro 30663
intro 30664
mp 1440 3027 30665
intro 30666
dne 30667
mp 1421 30662 30668
intro 30669
mp 1441 3027 3027
intro 30671
intro 30672
mp 1443 3027 30673
intro 30674
dne 30675
mp 1441 30670 30676
intro 30677
mp 1404 3027 3027
intro 30679
intro 30680
mp 1443 3027 30681
intro 30682
dne 30683
mp 1404 30678 30684
intro 30685
mp 1444 3027 3027
intro 30687
intro 30688
mp 1446 3027 30689
intro 30690
dne 30691
mp 1444 30686 30692
intro 30693
mp 1446 3027 26117
intro 30695
dne 30696
mp 794 30694 30697
intro 30698
mp 1447 3027 3027
intro 30700
intro 30701
mp 1449 3027 30702
intro 30703
dne 30704
mp 1447 30699 30705
intro 30706
mp 1449 3027 26133
intro 30708
dne 30709
mp 779 30707 30710
intro 30711
mp 1450 30712 3027
mp 28435 3027 30713
intro 30714
gen 30715
mp 1452 3027 30716
intro 30717
dne 30718
mp 28387 3027 30719
intro 30720
gen 30721
mp 1455 3027 30722
intro 30723
dne 30724
mp 19430 3027 30725
intro 30726
gen 30727
mp 1458 3027 30728
intro 30729
dne 30730
mp 28351 3027 30731
intro 30732
gen 30733
mp 1461 3027 30734
intro 30735
dne 30736
intro 30737
intro 30738
intro 30739
gen 30740
gen 30741
gen 30742
gen 30743
gen 30744
gen 30745
mp 1559 28315 30746
intro 30747
* 875 5
+ 1812 30749
= 1 30750
imp 9958 30751
= 3243 1802
imp 30753 89
all 30754
imp 30755 89
imp 30756 89
imp 1269 30757
imp 30758 89
imp 364 30759
imp 30760 89
imp 30752 30761
imp 30762 89
imp 30763 89
all 30764
= 1 1802
imp 1221 30766
= 1224 10763
imp 30768 89
all 30769
imp 30770 89
imp 30771 89
imp 384 30772
imp 30773 89
imp 230 30774
imp 30775 89
imp 30767 30776
imp 30777 89
imp 30778 89
all 30779
imp 30780 89
* 763 5
* 875 1
+ 30782 30783
spec 1239 30784 3027
spec 30781 17 30785
+ 10741 1463
= 30787 1465
imp 30788 89
all 30789
imp 30790 89
imp 30791 89
all 30792
imp 30793 89
+ 10750 1463
= 30795 1474
imp 30796 89
all 30797
imp 30798 89
imp 30799 89
all 30800
imp 30801 89
imp 30802 89
imp 30794 30803
imp 30804 89
imp 30805 89
imp 980 30806
imp 30807 89
imp 30808 89
all 30809
imp 30810 89
imp 30811 89
all 30812
imp 30813 89
= 1 1813
imp 9963 30815
= 982 10772
imp 30817 89
all 30818
imp 30819 89
imp 30820 89
imp 1310 30821
imp 30822 89
imp 22422 30823
imp 30824 89
imp 30816 30825
imp 30826 89
imp 30827 89
all 30828
= 1 10772
imp 1221 30830
= 1224 891
imp 30832 89
all 30833
imp 30834 89
imp 30835 89
imp 384 30836
imp 30837 89
imp 230 30838
imp 30839 89
imp 30831 30840
imp 30841 89
imp 30842 89
all 30843
imp 30844 89
+ 17 30782
spec 1239 30846 3027
spec 30845 117 30847
imp 2497 89
imp 2450 30849
imp 30850 89
imp 30851 89
all 30852
imp 30853 89
imp 30854 89
all 30855
imp 30856 89
= 30787 1815
imp 30858 89
all 30859
imp 30860 89
imp 30861 89
all 30862
imp 30863 89
imp 30864 30803
imp 30865 89
imp 30866 89
imp 3281 30867
imp 30868 89
imp 30869 89
all 30870
imp 30871 89
spec 30855 5 3027
spec 30870 1 3027
= 3283 10763
imp 30875 89
all 30876
imp 30877 89
imp 30878 89
imp 516 30879
= 5 1802
imp 9963 30881
imp 30880 89
imp 22422 30883
imp 30884 89
imp 30882 30885
mp 30884 3027 3027
intro 30887
intro 30888
mp 30886 3027 30889
intro 30890
dne 30891
mp 22422 30892 3027
mp 516 3027 3027
intro 30894
intro 30895
mp 30880 30893 30896
intro 30897
dne 30898
mp 516 3027 30899
mp 30824 3027 3027
intro 30901
intro 30902
mp 30826 3027 30903
intro 30904
dne 30905
mp 22422 30906 3027
mp 1310 3027 3027
intro 30908
intro 30909
mp 30822 30907 30910
intro 30911
dne 30912
mp 1310 30900 30913
intro 30914
mp 1357 3027 30915
+ 877 1360
= 2540 30917
imp 30918 89
all 30919
imp 30920 89
imp 30921 89
all 30922
imp 30923 89
= 18087 1474
imp 30925 89
all 30926
imp 30927 89
imp 30928 89
all 30929
imp 30930 89
+ 17 1463
= 30932 1815
imp 30933 89
all 30934
imp 30935 89
imp 30936 89
all 30937
imp 30938 89
imp 30931 30939
= 3707 2479
imp 30941 89
all 30942
imp 30943 89
imp 30944 89
all 30945
imp 30946 89
imp 18005 30947
all 30948
spec 1263 132 3027
spec 30949 5 30950
spec 30940 1802 30951
imp 30886 89
= 369 0
= 1 10763
imp 30954 30955
= 2908 877
imp 30957 89
all 30958
imp 30959 89
imp 30960 89
imp 977 30961
imp 30962 89
imp 27868 30963
imp 30964 89
imp 30956 30965
imp 30966 89
+ 10741 1081
= 30932 30968
imp 30969 89
all 30970
imp 30971 89
imp 30972 89
all 30973
imp 30974 89
imp 30967 30975
= 1 877
imp 1221 30977
= 1224 10741
imp 30979 89
all 30980
imp 30981 89
imp 30982 89
imp 384 30983
imp 30984 89
imp 230 30985
imp 30986 89
imp 30978 30987
imp 30988 89
+ 2453 243
= 1342 30990
imp 30991 89
all 30992
imp 30993 89
imp 30994 89
all 30995
imp 30996 89
imp 30989 30997
all 30998
spec 1353 1802 3027
spec 30999 132 31000
spec 30976 5 31001
mp 30953 31002 3027
mp 30924 30952 31003
mp 1368 3027 31004
+ 891 1360
= 21044 31006
imp 31007 89
all 31008
imp 31009 89
imp 31010 89
all 31011
imp 31012 89
= 21289 1474
imp 31014 89
all 31015
imp 31016 89
imp 31017 89
all 31018
imp 31019 89
= 30932 1465
imp 31021 89
all 31022
imp 31023 89
imp 31024 89
all 31025
imp 31026 89
imp 31020 31027
spec 30949 1 30950
spec 31028 1813 31029
imp 30954 30830
= 2908 891
imp 31032 89
all 31033
imp 31034 89
imp 31035 89
imp 977 31036
imp 31037 89
imp 27868 31038
imp 31039 89
imp 31031 31040
imp 31041 89
+ 10750 1081
= 30932 31043
imp 31044 89
all 31045
imp 31046 89
imp 31047 89
all 31048
imp 31049 89
imp 31042 31050
= 1 891
imp 1221 31052
= 1224 10750
imp 31054 89
all 31055
imp 31056 89
imp 31057 89
imp 384 31058
imp 31059 89
imp 230 31060
imp 31061 89
imp 31053 31062
imp 31063 89
+ 2466 243
= 1342 31065
imp 31066 89
all 31067
imp 31068 89
imp 31069 89
all 31070
imp 31071 89
imp 31064 31072
all 31073
spec 1353 1813 3027
spec 31074 132 31075
spec 31051 1 31076
mp 30827 31077 3027
mp 31013 31030 31078
mp 1377 31005 31079
intro 31080
mp 1380 30916 31081
intro 31082
mp 1383 30874 31083
intro 31084
mp 30872 30873 31085
intro 31086
mp 30857 3027 31087
intro 31088
gen 31089
mp 30829 30848 31090
intro 31091
dne 31092
mp 30814 3027 31093
intro 31094
gen 31095
mp 30765 30786 31096
intro 31097
dne 31098
intro 31099
gen 31100
gen 31101
gen 31102
mp 1393 30748 31103
intro 31104
imp 1201 196
= 22172 132
imp 31107 89
imp 1269 31108
imp 31109 89
imp 31110 89
all 31111
imp 31112 89
imp 498 31113
imp 31114 89
imp 31106 31115
imp 31116 89
imp 31117 89
all 31118
= 1187 369
imp 31120 89
imp 428 31121
imp 31122 89
imp 31123 89
all 31124
imp 31125 89
imp 230 31126
imp 31127 89
imp 1287 31128
imp 31129 89
imp 31130 89
all 31131
imp 31132 89
spec 1295 17 3027
spec 31133 5 31134
+ 369 1243
= 1242 31136
imp 31137 89
all 31138
imp 31139 89
imp 31140 89
all 31141
imp 31142 89
spec 31141 1 3027
+ 117 17924
= 17926 31145
spec 1345 0 3027
= 1342 1
+ 153 17
= 31149 1
+ 132 21527
= 1 31151
= 31151 1
add0 117
law 31154
= 31151 133
refl 31145
law 31157
subst 31156 17924 0 21558 31158
subst 31153 21346 117 31155 31159
subst 31152 31145 117 31160 31158
imp 1201 2071
+ 243 17
= 31163 132
imp 31164 89
all 31165
imp 31166 89
imp 31167 89
imp 745 31168
imp 31169 89
imp 498 31170
imp 31171 89
imp 31162 31172
imp 31173 89
imp 9958 1221
= 152 369
imp 31176 89
imp 1310 31177
imp 31178 89
imp 31179 89
all 31180
imp 31181 89
imp 364 31182
imp 31183 89
imp 31175 31184
imp 31185 89
imp 9958 2167
= 3243 369
imp 31188 89
all 31189
imp 31190 89
imp 31191 89
imp 1269 31192
imp 31193 89
imp 364 31194
imp 31195 89
imp 31187 31196
imp 31197 89
imp 31198 31107
imp 31186 31199
imp 9963 1221
= 21987 517
imp 31202 89
imp 977 31203
imp 31204 89
imp 31205 89
all 31206
imp 31207 89
imp 22422 31208
imp 31209 89
imp 31201 31210
imp 31211 89
imp 9963 1977
= 982 517
imp 31214 89
all 31215
imp 31216 89
imp 31217 89
imp 1310 31218
imp 31219 89
imp 22422 31220
imp 31221 89
imp 31213 31222
imp 31223 89
imp 31224 1312
imp 31212 31225
all 31226
= 1270 524
imp 31228 89
imp 1269 31229
imp 31230 89
imp 31231 89
all 31232
imp 31233 89
imp 498 31234
imp 31235 89
imp 1265 31236
imp 31237 89
imp 1201 4598
= 1204 524
imp 31240 89
all 31241
imp 31242 89
imp 31243 89
imp 428 31244
imp 31245 89
imp 498 31246
imp 31247 89
imp 31239 31248
imp 31249 89
= 1187 517
imp 31250 31251
imp 31238 31252
all 31253
all 31254
spec 1340 117 3027
spec 31255 17 31256
spec 31227 1 31257
spec 31200 5 31258
mp 31117 31259 3027
mp 31174 31260 3027
subst 31150 117 31145 31161 31261
+ 18210 5
= 1 31149
= 31149 42
refl 1224
law 31266
subst 31265 70 18210 18258 31267
subst 31264 1224 31263 31268 31267
+ 5 18210
spec 3722 18210 3723
= 1342 25
refl 17926
law 31273
subst 31272 70 18210 18258 31274
subst 31148 31270 31263 31271 31275
subst 31148 31263 1224 31269 31276
subst 31148 1224 31145 31262 31277
mp 31146 31147 31278
intro 31279
mp 1347 31144 31280
intro 31281
mp 31143 3027 31282
intro 31283
gen 31284
mp 31119 31135 31285
intro 31286
dne 31287
intro 31288
gen 31289
gen 31290
gen 31291
mp 1354 31105 31292
intro 31293
imp 9958 1201
+ 1301 1
= 31296 369
imp 31297 89
imp 1310 31298
imp 31299 89
imp 31300 89
all 31301
imp 31302 89
imp 364 31303
imp 31304 89
imp 31295 31305
imp 31306 89
imp 31198 1274
imp 31307 31308
imp 364 31309
imp 31224 1315
imp 31212 31311
imp 22422 31312
all 31313
imp 31251 89
imp 428 31315
imp 31316 89
imp 31250 31317
imp 31238 31318
imp 498 31319
all 31320
all 31321
spec 1334 117 3027
spec 31322 17 31323
spec 31314 5 31324
spec 31310 1 31325
mp 498 31326 25368
mp 1281 31327 3027
mp 1215 31328 3027
mp 1188 3027 3027
intro 31330
intro 31331
mp 1190 31329 31332
intro 31333
dne 31334
mp 1188 3027 31335
intro 31336
= 450 1
mp 1203 3027 3027
intro 31339
intro 31340
mp 1214 3027 31341
intro 31342
dne 31343
mp 1201 31344 3027
spec 3 1 3027
= 450 13
= 353 1
* 0 5
spec 49 5 3027
= 353 18210
refl 69
law 31352
subst 31351 17 0 3027 31353
subst 31348 31349 0 31350 31354
refl 1187
law 31356
subst 31347 69 0 31355 31357
subst 31338 2 1 31346 31358
subst 31338 1 117 31345 31359
mp 1188 3027 31360
intro 31361
mp 8156 31337 31362
intro 31363
dne 31364
intro 31365
intro 31366
gen 31367
gen 31368
gen 31369
gen 31370
mp 1341 31294 31371
intro 31372
mp 1278 3027 3027
intro 31374
intro 31375
mp 1280 3027 31376
intro 31377
dne 31378
mp 498 31379 3027
= 450 132
imp 31381 89
imp 1952 31382
imp 31383 89
+ 1243 17
= 31385 369
imp 31386 89
all 31387
imp 31388 89
imp 31389 89
imp 1952 31390
imp 31391 89
imp 1300 31387
imp 31393 89
+ 17964 1
= 31395 517
imp 31396 89
imp 977 31397
imp 31398 89
imp 19131 2070
+ 1301 5
= 31401 369
imp 31402 89
imp 516 31403
imp 31404 89
+ 17964 17
= 31406 517
imp 31407 89
imp 1796 31408
imp 31409 89
= 21954 517
imp 31411 89
imp 977 31412
imp 31413 89
imp 31414 8483
imp 31410 31415
* 517 369
+ 31417 117
= 31418 524
imp 31419 89
imp 2432 31420
imp 31421 89
+ 1358 1
= 31423 524
imp 31424 89
imp 2447 31425
imp 31426 89
imp 6562 20146
imp 31428 89
imp 31427 31429
imp 31422 31430
all 31431
* 524 517
+ 31433 17
= 31434 695
imp 31435 89
imp 3464 31436
imp 31437 89
+ 1463 1
= 31439 695
imp 31440 89
imp 1077 31441
imp 31442 89
imp 31443 6585
imp 31438 31444
all 31445
all 31446
+ 20575 17
= 31448 728
imp 31449 89
imp 3768 31450
imp 31451 89
= 3760 728
imp 31453 89
imp 2212 31454
imp 31455 89
imp 31456 1320
imp 31452 31457
all 31458
all 31459
all 31460
= 1302 1113
imp 31462 89
imp 1300 31463
imp 31464 89
= 1311 1113
imp 31466 89
imp 1310 31467
imp 31468 89
imp 31469 1320
imp 31465 31470
all 31471
all 31472
all 31473
all 31474
spec 1327 369 3027
spec 31475 132 31476
spec 31461 117 31477
spec 31447 5 31478
spec 31432 1 31479
spec 31416 17 31480
mp 31405 31481 3027
mp 31394 31482 3027
mp 2069 3027 3027
intro 31484
intro 31485
mp 31400 31483 31486
intro 31487
dne 31488
subst 31399 5 17 31489 3027
intro 31490
mp 1300 3027 3027
mp 31386 31492 3027
intro 31493
mp 31394 31491 31494
mp 1306 3027 31495
intro 31496
gen 31497
mp 31388 3027 31498
intro 31499
dne 31500
intro 31501
mp 31389 3027 3027
intro 31503
intro 31504
mp 31391 3027 31505
intro 31506
dne 31507
mp 31389 31502 31508
intro 31509
mp 1952 3027 3027
intro 31511
intro 31512
mp 31391 3027 31513
intro 31514
dne 31515
mp 1952 31510 31516
intro 31517
imp 9958 1978
imp 364 31392
imp 31520 89
imp 31519 31521
mp 31520 3027 3027
intro 31523
intro 31524
mp 31522 3027 31525
intro 31526
dne 31527
mp 364 31528 3027
mp 31392 31518 31529
intro 31530
mp 1271 3027 3027
intro 31532
intro 31533
mp 1273 3027 31534
intro 31535
dne 31536
mp 1271 31531 31537
intro 31538
mp 1269 3027 3027
intro 31540
intro 31541
mp 1273 3027 31542
intro 31543
dne 31544
mp 1269 31539 31545
intro 31546
mp 1274 31547 3027
mp 31384 3027 31548
intro 31549
gen 31550
mp 1276 31380 31551
intro 31552
dne 31553
intro 31554
intro 31555
intro 31556
gen 31557
gen 31558
gen 31559
gen 31560
mp 1335 31373 31561
intro 31562
= 369 198
imp 31564 89
all 31565
spec 342 132 3027
= 221 288
imp 31568 89
all 31569
imp 31570 89
= 221 566
imp 31572 89
all 31573
imp 31574 89
imp 21008 234
imp 31575 31576
spec 3151 173 3152
spec 31577 132 31578
imp 102 225
spec 180 0 3027
spec 31580 17 31581
mp 25361 31582 25363
mp 31571 31579 31583
intro 31492
intro 31585
mp 1305 3027 31586
intro 31587
dne 31588
mp 1300 31584 31589
mp 22422 31567 31590
= 567 6
imp 31592 89
all 31593
imp 31594 89
* 198 132
+ 31596 117
= 31597 517
imp 31598 89
imp 31595 31599
imp 31600 89
* 198 17
+ 31602 5
= 31603 517
imp 31604 89
imp 178 31605
imp 31606 89
= 118 369
imp 31608 89
all 31609
imp 31610 89
= 3470 117
imp 31612 89
all 31613
imp 31614 89
= 8 517
imp 31616 89
all 31617
imp 31618 89
imp 31619 6541
imp 29941 31620
spec 219 132 3027
spec 31621 17 31622
= 670 173
imp 31624 89
all 31625
imp 31626 89
* 6 117
+ 31628 17
= 31629 524
+ 58 132
= 31631 524
imp 31632 368
imp 31630 31633
imp 31627 31634
= 567 288
imp 31636 89
all 31637
imp 31638 89
* 173 5
+ 31640 117
= 31641 695
* 173 1
+ 31643 369
= 31644 695
imp 31645 209
imp 31642 31646
imp 31639 31647
all 31648
= 795 566
imp 31650 89
all 31651
imp 31652 89
* 288 5
+ 31654 132
= 31655 728
= 592 728
imp 31657 209
imp 31656 31658
imp 31653 31659
all 31660
all 31661
= 574 1113
= 577 1113
imp 31664 209
imp 31663 31665
imp 572 31666
all 31667
all 31668
all 31669
= 574 1125
= 577 1125
imp 31672 209
imp 31671 31673
imp 572 31674
all 31675
all 31676
all 31677
all 31678
spec 586 517 3027
spec 31679 1 31680
spec 31670 5 31681
spec 31662 117 31682
spec 31649 17 31683
spec 31635 132 31684
mp 178 31685 3027
mp 31604 31686 3027
mp 31598 31687 3027
mp 31615 31623 31688
= 795 173
imp 31690 89
all 31691
imp 31692 89
* 6 369
+ 31694 132
= 31695 524
+ 58 17
= 31697 524
imp 31698 31619
imp 31696 31699
imp 31693 31700
= 918 288
imp 31702 89
all 31703
imp 31704 89
+ 31640 369
= 31706 695
+ 31643 117
= 31708 695
imp 31709 209
imp 31707 31710
imp 31705 31711
all 31712
= 1423 566
imp 31714 89
all 31715
imp 31716 89
+ 31654 517
= 31718 728
imp 31719 31658
imp 31717 31720
all 31721
all 31722
spec 31670 117 31681
spec 31723 5 31724
spec 31713 132 31725
spec 31701 17 31726
mp 31595 31727 3027
mp 31598 31728 3027
mp 31604 31729 3027
mp 31611 31689 31730
mp 2653 3027 31731
+ 31596 5
= 31597 31733
= 11872 42
imp 31735 2653
= 13038 13
imp 31737 6562
all 31738
spec 46 117 3027
spec 31739 5 31740
spec 31736 31596 31741
= 31695 1
= 31629 31697
subst 1977 132 17 31731 6731
refl 31603
law 31746
subst 31744 17 132 31745 31747
= 1 31629
subst 31749 31603 517 3027 31747
subst 4713 31603 31733 31748 31750
subst 31743 517 31733 31751 3027
mp 31734 31742 31752
mp 1316 31732 31753
intro 31754
intro 31755
mp 31604 3027 3027
intro 31757
intro 31758
mp 31606 3027 31759
intro 31760
dne 31761
mp 31604 31756 31762
intro 31763
mp 178 3027 3027
intro 31765
intro 31766
mp 31606 3027 31767
intro 31768
dne 31769
mp 178 31764 31770
intro 31771
+ 13253 17
= 31773 524
imp 31774 89
imp 4799 31775
imp 31776 89
subst 31777 369 198 3027 3027
mp 31607 31772 31778
intro 31779
mp 31598 3027 3027
intro 31781
intro 31782
mp 31600 3027 31783
intro 31784
dne 31785
mp 31598 31780 31786
intro 31787
mp 31595 3027 3027
intro 31789
intro 31790
mp 31600 3027 31791
intro 31792
dne 31793
mp 31595 31788 31794
intro 31795
+ 13522 132
= 31797 524
imp 31798 89
imp 23553 31799
imp 31800 89
subst 31801 369 198 3027 3027
mp 31601 31796 31802
mp 10786 3027 31803
intro 31804
gen 31805
mp 31566 31591 31806
intro 31807
dne 31808
intro 31809
intro 31810
gen 31811
gen 31812
gen 31813
gen 31814
gen 31815
gen 31816
mp 1328 31563 31817
intro 31818
= 1187 132
imp 31820 89
imp 428 31821
imp 31822 89
imp 31823 89
all 31824
imp 31825 89
imp 31826 89
all 31827
imp 31828 89
imp 234 31829
spec 1199 5 3027
spec 31830 1 31831
mp 234 31832 22206
imp 31119 89
imp 9958 196
imp 1315 89
all 31836
imp 31837 89
imp 364 31838
imp 31839 89
imp 31835 31840
imp 31841 89
imp 31842 89
all 31843
imp 31844 89
spec 31843 5 3027
imp 1274 31307
imp 1315 31212
all 31848
imp 31317 31238
all 31850
all 31851
spec 1285 117 3027
spec 31852 17 31853
spec 31849 5 31854
spec 31847 1 31855
mp 1191 31856 3027
mp 1281 31846 31857
intro 31858
mp 31845 3027 31859
intro 31860
gen 31861
mp 1193 3027 31862
intro 31863
dne 31864
mp 31834 3027 31865
intro 31866
gen 31867
mp 1196 31833 31868
intro 31869
dne 31870
mp 1294 3027 31871
intro 31872
= 0 0
imp 196 31874
+ 17932 1
= 31876 17
imp 31877 89
imp 384 31878
imp 31879 89
imp 31880 89
all 31881
imp 31882 89
imp 234 31883
imp 31884 89
imp 31875 31885
imp 31886 89
spec 1292 0 3027
intro 4772
mp 31875 3027 31889
imp 234 4701
spec 194 0 3027
spec 31891 1 31892
mp 234 31893 3027
mp 4700 31894 4758
intro 31895
dne 31896
intro 31897
mp 31884 31890 31898
intro 31899
mp 31887 31888 31900
intro 31901
mp 1294 3027 31902
intro 31903
mp 197 31873 31904
intro 31905
dne 31906
gen 31907
gen 31908
mp 1296 31819 31909
intro 31910
spec 31891 17 31892
= 221 173
imp 31913 89
all 31914
imp 31915 89
imp 191 234
imp 31916 31917
spec 3151 198 3152
spec 31918 17 31919
spec 31580 1 31581
mp 102 31921 4706
mp 225 31920 31922
mp 428 3027 3027
intro 31924
intro 31925
mp 1190 3027 31926
intro 31927
dne 31928
mp 428 31923 31929
mp 498 31912 31930
mp 25356 31931 21843
intro 31932
dne 31933
intro 31934
mp 1265 3027 31935
spec 1275 1 3027
mp 1191 31937 3027
intro 31938
intro 31939
mp 1278 31936 31940
intro 31941
intro 31942
gen 31943
gen 31944
gen 31945
gen 31946
mp 1286 31911 31947
intro 31948
= 2407 21035
imp 31950 89
all 31951
imp 31952 89
imp 31953 89
all 31954
imp 31955 89
+ 369 1360
= 18193 31957
imp 31958 89
all 31959
imp 31960 89
imp 31961 89
all 31962
imp 31963 89
spec 31962 1 3027
= 1244 1242
spec 31951 5 3027
+ 132 18040
= 1 31968
refl 1242
law 31970
subst 31969 1242 1244 3027 31971
mp 31966 31967 31972
intro 31973
mp 31953 31965 31974
intro 31975
mp 31964 3027 31976
intro 31977
gen 31978
mp 1247 3027 31979
intro 31980
dne 31981
mp 31956 3027 31982
intro 31983
gen 31984
mp 1250 3027 31985
intro 31986
dne 31987
intro 31988
gen 31989
gen 31990
gen 31991
mp 1264 31949 31992
intro 31993
imp 1215 89
all 31995
imp 31996 89
imp 31198 89
all 31998
imp 31999 89
spec 31998 1 3027
imp 1274 31198
imp 1315 31224
all 32003
imp 31317 31250
all 32005
all 32006
spec 1219 117 3027
spec 32007 17 32008
spec 32004 5 32009
spec 32002 1 32010
mp 1191 32011 3027
mp 1215 32001 32012
intro 32013
mp 32000 3027 32014
intro 32015
gen 32016
mp 1193 3027 32017
intro 32018
dne 32019
mp 31997 3027 32020
intro 32021
gen 32022
mp 1196 31833 32023
intro 32024
dne 32025
mp 1238 3027 32026
intro 32027
imp 196 24620
+ 59 17
= 32030 17
imp 32031 89
all 32032
imp 32033 89
imp 32034 89
imp 191 32035
imp 32036 89
imp 234 32037
imp 32038 89
imp 32029 32039
imp 32040 89
spec 1236 5 3027
mp 32029 3027 24627
mp 32038 32043 31898
intro 32044
mp 32041 32042 32045
intro 32046
mp 1238 3027 32047
intro 32048
mp 197 32028 32049
intro 32050
dne 32051
gen 32052
gen 32053
mp 1240 31994 32054
intro 32055
mp 1203 3027 31935
mp 428 3027 31929
spec 1206 5 3027
mp 1190 3027 31332
intro 32060
dne 32061
mp 1188 32059 32062
intro 32063
mp 1208 32058 32064
intro 32065
intro 32066
mp 1212 32057 32067
intro 32068
intro 32069
gen 32070
gen 32071
gen 32072
gen 32073
mp 1220 32056 32074
intro 32075
spec 342 1 3027
mp 234 32077 3027
imp 31113 89
all 32079
imp 32080 89
imp 31126 89
all 32082
imp 32083 89
subst 1222 5 198 3027 19100
+ 31643 5
= 32086 132
imp 32087 89
all 32088
imp 32089 89
imp 32090 89
imp 24647 32091
imp 32092 89
imp 32093 89
all 32094
spec 305 1 3027
spec 304 17 32096
+ 31654 1
= 32098 369
imp 32099 89
imp 2117 32100
imp 32101 89
imp 32102 89
all 32103
imp 32104 89
imp 32105 89
all 32106
imp 32107 89
+ 573 1
= 32109 517
imp 32110 89
imp 23533 32111
imp 32112 89
imp 32113 89
all 32114
imp 32115 89
imp 32116 89
all 32117
imp 32118 89
spec 32117 1 3027
imp 591 32088
imp 32121 89
spec 32103 5 3027
mp 591 3027 3027
mp 32087 32124 3027
intro 32125
mp 32122 32123 32126
intro 32127
mp 32105 32120 32128
intro 32129
mp 32119 3027 32130
intro 32131
gen 32132
mp 32089 3027 32133
intro 32134
dne 32135
intro 32136
mp 32090 3027 3027
intro 32138
intro 32139
mp 32092 3027 32140
intro 32141
dne 32142
mp 32090 32137 32143
intro 32144
mp 24647 3027 3027
intro 32146
intro 32147
mp 32092 3027 32148
intro 32149
dne 32150
mp 24647 32145 32151
intro 32152
mp 32093 32153 3027
mp 32108 3027 32154
intro 32155
gen 32156
mp 32095 32097 32157
intro 32158
dne 32159
subst 32084 198 5 32085 32160
mp 32081 3027 32161
intro 32162
gen 32163
mp 201 32078 32164
intro 32165
dne 32166
intro 32167
gen 32168
gen 32169
mp 1200 32076 32170
intro 32171
= 51 772
imp 32173 89
all 32174
imp 32175 89
imp 32176 89
imp 770 32177
imp 32178 89
= 51 808
imp 32180 89
all 32181
imp 32182 89
imp 32183 89
imp 806 32184
imp 32185 89
= 51 839
imp 32187 89
all 32188
imp 32189 89
imp 32190 89
imp 837 32191
imp 32192 89
+ 877 3986
= 32194 11439
imp 32195 89
all 32196
imp 32197 89
imp 32198 89
all 32199
imp 32200 89
+ 891 3986
= 32202 11370
imp 32203 89
all 32204
imp 32205 89
imp 32206 89
all 32207
imp 32208 89
imp 32209 89
imp 32201 32210
imp 32211 89
imp 32212 89
imp 3001 32213
imp 32214 89
imp 861 32215
imp 32193 32216
imp 830 32217
imp 32186 32218
imp 1112 32219
all 32220
all 32221
all 32222
all 32223
all 32224
imp 32179 1162
imp 32226 89
imp 32227 89
imp 32225 32228
imp 32229 89
imp 32230 89
imp 794 32231
imp 32232 89
imp 32233 89
imp 32179 32234
imp 32235 89
imp 32236 89
all 32237
imp 32238 89
imp 32239 89
all 32240
imp 32241 89
imp 32242 89
all 32243
imp 32244 89
spec 1183 51 3027
* 51 51
s 32247
= 764 32248
imp 32249 89
all 32250
imp 32251 89
* 1 32248
+ 32253 51
= 51 32254
imp 32255 89
all 32256
imp 32257 89
imp 32258 89
imp 32252 32259
imp 32260 89
* 568 51
s 32262
= 567 32263
imp 32264 89
all 32265
imp 32266 89
* 1 32263
+ 32268 132
= 51 32269
imp 32270 89
all 32271
imp 32272 89
imp 32273 89
imp 32267 32274
imp 32275 89
* 831 51
s 32277
= 174 32278
imp 32279 89
all 32280
imp 32281 89
* 1 32278
+ 32283 17
= 51 32284
imp 32285 89
all 32286
imp 32287 89
imp 32288 89
imp 32282 32289
imp 32290 89
imp 861 27890
imp 32291 32292
imp 830 32293
imp 32276 32294
imp 1112 32295
all 32296
all 32297
all 32298
all 32299
all 32300
imp 32261 1162
imp 32302 89
imp 32303 89
imp 32301 32304
imp 32305 89
imp 32306 89
imp 794 32307
imp 32308 89
imp 32309 89
imp 32261 32310
imp 32311 89
imp 32312 89
all 32313
imp 32314 89
imp 32315 89
all 32316
imp 32317 89
spec 32243 51 3027
= 0 787
imp 32320 89
all 32321
imp 32322 89
imp 32323 89
imp 785 32324
imp 32325 89
= 0 823
imp 32327 89
all 32328
imp 32329 89
imp 32330 89
imp 821 32331
imp 32332 89
= 0 854
imp 32334 89
all 32335
imp 32336 89
imp 32337 89
imp 852 32338
imp 32339 89
imp 2651 89
imp 2450 32341
imp 32342 89
imp 32340 32343
imp 32291 32344
imp 32333 32345
imp 32276 32346
imp 1112 32347
all 32348
all 32349
all 32350
all 32351
all 32352
imp 32326 89
imp 32261 32354
imp 32355 89
imp 32356 89
imp 32353 32357
imp 32358 89
imp 32359 89
imp 32326 32360
imp 32361 89
imp 32362 89
imp 32261 32363
imp 32364 89
imp 32365 89
all 32366
imp 32367 89
spec 32316 0 3027
= 221 32248
imp 32370 89
all 32371
imp 32372 89
+ 32253 0
= 0 32374
imp 32375 89
all 32376
imp 32377 89
imp 32378 89
imp 32373 32379
imp 32380 89
= 670 32263
imp 32382 89
all 32383
imp 32384 89
+ 32268 117
= 0 32386
imp 32387 89
all 32388
imp 32389 89
imp 32390 89
imp 32385 32391
imp 32392 89
= 7 32278
imp 32394 89
all 32395
imp 32396 89
+ 32283 5
= 0 32398
imp 32399 89
all 32400
imp 32401 89
imp 32402 89
imp 32397 32403
imp 32404 89
imp 32405 27830
imp 32291 32406
imp 32393 32407
imp 32276 32408
imp 1112 32409
all 32410
all 32411
all 32412
all 32413
all 32414
imp 32381 89
imp 32261 32416
imp 32417 89
imp 32418 89
imp 32415 32419
imp 32420 89
imp 32421 89
imp 32381 32422
imp 32423 89
imp 32424 89
imp 32261 32425
imp 32426 89
spec 32366 51 3027
+ 763 0
= 32429 32248
spec 32250 0 3027
= 32429 1
= 1 32248
= 32248 1
= 32248 198
spec 56 51 3027
refl 32248
law 32437
subst 32435 32247 51 32436 32438
subst 32434 763 13121 13388 32439
subst 32433 32248 13121 32440 32438
= 32429 3907
refl 32429
law 32443
subst 32442 763 13121 13388 32444
subst 32432 13358 13121 13362 32445
subst 32432 13121 32248 32441 32446
mp 32430 32431 32447
intro 32448
mp 32252 3027 32449
* 0 32248
+ 32451 51
= 51 32452
spec 32256 0 3027
= 1 32452
= 32452 1
+ 0 51
spec 3 51 3027
= 32452 3901
= 32451 1
* 0 13121
spec 49 13121 3027
= 32451 48
refl 32451
law 32464
subst 32463 32248 13121 32440 32465
subst 32460 32461 0 32462 32466
refl 32452
law 32468
subst 32459 32451 0 32467 32469
subst 32456 32457 51 32458 32470
subst 32455 32452 51 32471 32469
mp 32453 32454 32472
intro 32473
mp 32258 32450 32474
intro 32475
mp 32261 3027 32476
= 13121 32248
spec 32371 51 3027
mp 32478 32479 32441
intro 32480
mp 32373 3027 32481
+ 32451 0
= 0 32483
spec 32376 0 3027
= 1 32483
= 32483 1
+ 0 0
add0 0
law 32489
= 32483 3907
refl 32483
law 32492
subst 32491 32451 0 32467 32493
subst 32487 32488 0 32490 32494
subst 32486 32483 0 32495 32493
mp 32484 32485 32496
intro 32497
mp 32378 32482 32498
intro 32499
mp 32381 3027 32500
= 795 369
imp 32502 89
all 32503
imp 32504 89
spec 186 132 3027
= 2 369
imp 32507 89
all 32508
imp 32509 89
= 918 0
imp 32511 89
all 32512
imp 32513 89
imp 102 23909
imp 32514 32515
spec 23918 0 23919
spec 32516 132 32517
mp 1112 32518 3027
spec 102 132 3027
mp 32510 32519 32520
mp 32505 32506 32521
intro 32522
dne 32523
intro 32524
intro 32525
intro 32526
intro 32527
intro 32528
gen 32529
gen 32530
gen 32531
gen 32532
gen 32533
mp 32415 3027 32534
mp 32381 32477 32500
intro 32536
mp 32418 32535 32537
intro 32538
mp 32421 32501 32539
intro 32540
mp 32424 32477 32541
intro 32542
mp 32427 32428 32543
intro 32544
mp 32368 32369 32545
intro 32546
mp 32318 32319 32547
intro 32548
mp 32245 32246 32549
intro 32550
gen 32551
mp 1186 32172 32552
intro 32553
imp 24647 998
all 32555
imp 2113 1096
all 32557
all 32558
imp 32559 89
all 32560
imp 32561 89
imp 32562 89
all 32563
imp 32564 89
imp 32556 32565
imp 1106 32566
all 32567
imp 800 3070
all 32569
all 32570
all 32571
all 32572
all 32573
imp 32574 953
imp 32575 89
imp 32576 89
imp 794 32577
imp 32578 89
imp 32579 89
imp 779 32580
imp 32581 89
imp 32582 89
all 32583
imp 32584 89
imp 32585 89
all 32586
imp 32587 89
imp 32588 89
all 32589
imp 32590 89
imp 32591 89
all 32592
imp 32593 89
= 17 3243
imp 32595 89
imp 1357 32596
imp 32597 89
imp 32598 89
imp 32594 32599
imp 32600 89
imp 32601 89
all 32602
imp 32603 89
imp 32604 89
all 32605
imp 32606 89
imp 32607 89
all 32608
imp 32609 89
imp 22376 32610
all 32611
imp 330 2921
imp 22414 32613
all 32614
all 32615
imp 32616 89
all 32617
imp 32618 89
imp 32619 89
all 32620
imp 32621 89
imp 32612 32622
ind 1106
imp 24690 995
imp 22414 32625
all 32626
all 32627
imp 32628 89
all 32629
imp 32630 89
spec 32620 0 3027
imp 24713 32607
imp 22414 32633
all 32634
all 32635
spec 32629 0 3027
mp 32636 32637 24740
intro 32638
mp 32631 32632 32639
intro 32640
intro 32641
mp 32623 32624 32642
imp 292 2924
spec 32644 1 3027
mp 24647 32645 24754
intro 32646
gen 32647
mp 1000 3027 32648
imp 2129 3016
all 32650
all 32651
imp 32652 89
all 32653
imp 32654 89
imp 32655 89
all 32656
imp 32657 89
imp 330 3630
imp 24771 32659
all 32660
all 32661
imp 32662 89
all 32663
imp 32664 89
imp 32665 89
all 32666
imp 32667 89
imp 2870 2913
imp 32669 89
imp 32670 89
all 32671
imp 32672 89
imp 32673 89
all 32674
imp 32675 89
imp 32676 89
all 32677
imp 1095 89
all 32679
imp 32680 89
imp 2117 32681
spec 32682 17 3027
mp 24813 32683 24819
imp 330 4230
imp 6881 32685
all 32686
all 32687
imp 32688 89
all 32689
imp 32690 89
imp 32691 89
all 32692
imp 32693 89
imp 800 4360
all 32695
all 32696
all 32697
all 32698
all 32699
imp 32700 953
imp 32701 89
imp 32702 89
imp 794 32703
imp 32704 89
imp 32705 89
imp 779 32706
imp 32707 89
imp 32708 89
all 32709
imp 32710 89
imp 32711 89
all 32712
imp 32713 89
imp 32714 89
all 32715
imp 32716 89
imp 32717 89
all 32718
imp 32719 89
imp 32720 4427
imp 32721 89
imp 32722 89
all 32723
imp 32724 89
imp 32725 89
all 32726
imp 32727 89
imp 330 32728
imp 4789 32729
all 32730
all 32731
imp 32732 89
all 32733
imp 32734 89
imp 32735 89
all 32736
imp 32737 89
imp 330 4520
imp 22978 32739
all 32740
all 32741
imp 32742 89
all 32743
imp 32744 89
imp 32745 89
all 32746
imp 32747 89
imp 3414 32728
imp 4789 32749
all 32750
all 32751
imp 32752 89
all 32753
imp 32754 89
spec 32746 5 3027
spec 32753 1 3027
imp 9133 4427
imp 32758 89
imp 32759 89
all 32760
imp 32761 89
imp 32762 89
all 32763
imp 32764 89
imp 1976 32765
imp 3768 32766
spec 4523 5 3027
spec 32767 1 32768
mp 1073 32769 3027
mp 533 32770 25106
intro 32771
mp 1073 32772 25119
mp 4230 3027 32773
intro 32774
imp 1564 4360
all 32776
all 32777
all 32778
all 32779
all 32780
imp 32781 1645
imp 32782 89
imp 32783 89
imp 794 32784
imp 32785 89
imp 32786 89
imp 779 32787
imp 32788 89
imp 32789 89
all 32790
imp 32791 89
imp 32792 89
all 32793
imp 32794 89
imp 32795 89
all 32796
imp 32797 89
imp 32798 89
all 32799
imp 32800 89
= 117 4422
imp 32802 89
imp 1853 32803
imp 32804 89
imp 32805 89
imp 32801 32806
imp 32807 89
imp 32808 89
all 32809
imp 32810 89
imp 32811 89
all 32812
imp 32813 89
imp 19639 4427
imp 32815 89
imp 32816 89
all 32817
imp 32818 89
imp 32819 89
all 32820
imp 32821 89
subst 32822 132 1 25281 3027
subst 32814 524 5 25134 32823
mp 4230 3027 32824
intro 32825
mp 23458 32775 32826
intro 32827
dne 32828
intro 32829
intro 32830
gen 32831
gen 32832
mp 32688 32757 32833
intro 32834
mp 32755 32756 32835
intro 32836
intro 32837
mp 24855 32838 25303
intro 32839
mp 24851 32840 25311
intro 32841
mp 24858 32842 3027
mp 32748 3027 32843
intro 32844
gen 32845
mp 24860 3027 32846
intro 32847
dne 32848
mp 32738 3027 32849
intro 32850
gen 32851
mp 24863 24927 32852
intro 32853
dne 32854
mp 32694 3027 32855
intro 32856
gen 32857
mp 32678 32684 32858
intro 32859
dne 32860
mp 32668 3027 32861
intro 32862
gen 32863
mp 1101 3027 32864
intro 32865
dne 32866
mp 32658 3027 32867
intro 32868
gen 32869
mp 1104 32649 32870
intro 32871
dne 32872
intro 32873
intro 32874
gen 32875
mp 32568 32643 32876
gen 32877
mp 1108 32554 32878
intro 32879
imp 1976 89
all 32881
imp 737 89
all 32883
imp 32884 89
= 1113 323
imp 32886 89
all 32887
imp 32888 89
imp 32889 89
imp 312 32890
imp 32891 89
imp 32892 89
all 32893
imp 32894 89
all 32895
spec 340 517 3027
spec 32896 369 32897
spec 32885 5 32898
= 174 389
imp 32900 89
all 32901
imp 32902 89
+ 22505 17
= 517 32904
imp 32905 89
all 32906
imp 32907 89
imp 32908 89
imp 32903 32909
imp 32910 89
= 174 4278
imp 32912 89
all 32913
imp 32914 89
+ 4283 17
= 524 32916
imp 32917 89
all 32918
imp 32919 89
imp 32920 89
imp 32915 32921
imp 32922 89
= 7 4278
imp 32924 89
all 32925
imp 32926 89
+ 4283 5
= 524 32928
imp 32929 89
all 32930
imp 32931 89
imp 32932 89
imp 32927 32933
imp 32934 89
imp 32935 109
imp 32923 32936
= 174 4301
imp 32938 89
all 32939
imp 32940 89
+ 4306 17
= 695 32942
imp 32943 89
all 32944
imp 32945 89
imp 32946 89
imp 32941 32947
imp 32948 89
imp 4314 109
imp 32949 32950
all 32951
imp 22754 109
imp 23725 32953
all 32954
all 32955
= 1113 467
imp 32957 89
all 32958
imp 32959 89
imp 32960 89
imp 465 32961
imp 32962 89
= 1113 622
imp 32964 89
all 32965
imp 32966 89
imp 32967 89
imp 621 32968
imp 32969 89
imp 32970 109
imp 32963 32971
all 32972
all 32973
all 32974
spec 635 369 3027
spec 32975 132 32976
spec 32956 17 32977
spec 32952 1 32978
spec 32937 5 32979
= 567 369
imp 32981 89
all 32982
imp 32983 89
imp 23669 32935
imp 32984 32985
imp 2144 704
imp 688 32987
all 32988
spec 32989 17 3027
spec 32986 1 32990
mp 20998 32991 3027
mp 1976 32992 3027
mp 22513 32980 32993
mp 32911 32994 3027
subst 23669 1 5 32995 3027
mp 24567 3027 32996
intro 32997
gen 32998
mp 32882 32899 32999
intro 33000
dne 33001
intro 33002
intro 33003
intro 33004
gen 33005
gen 33006
gen 33007
gen 33008
gen 33009
gen 33010
gen 33011
mp 762 32880 33012
intro 33013
imp 368 273
imp 234 33015
all 33016
= 21225 5
imp 33018 89
all 33019
imp 33020 89
imp 33021 89
imp 33017 33022
imp 33023 89
imp 33024 89
imp 234 33025
imp 33026 89
imp 33027 89
all 33028
+ 16862 1
= 33030 5
imp 33031 89
all 33032
imp 33033 89
imp 33034 89
imp 276 33035
imp 33036 89
imp 33037 89
imp 234 33038
imp 33039 89
imp 33040 89
all 33041
imp 33042 89
spec 286 118 3027
spec 33043 5 33044
= 567 4632
imp 33046 89
all 33047
imp 33048 89
+ 4637 132
= 17 33050
imp 33051 89
all 33052
imp 33053 89
imp 33054 89
imp 33049 33055
imp 33056 89
imp 2443 24888
all 33058
all 33059
imp 33060 89
imp 33057 33061
imp 33062 89
imp 33063 89
all 33064
imp 33065 89
imp 33066 89
all 33067
imp 33068 89
imp 704 655
imp 688 33070
all 33071
all 33072
imp 33073 89
all 33074
imp 23414 273
imp 234 33076
all 33077
imp 737 655
imp 2443 33079
all 33080
all 33081
imp 33082 89
all 33083
imp 33084 89
imp 29941 33085
imp 33078 33086
imp 234 33087
imp 2144 655
imp 516 33089
all 33090
all 33091
imp 33092 89
all 33093
imp 33094 89
imp 4556 33095
imp 276 33096
imp 234 33097
all 33098
= 1125 526
imp 33100 89
all 33101
imp 33102 89
imp 33103 89
imp 523 33104
imp 33105 89
imp 33106 655
imp 516 33107
all 33108
all 33109
imp 33110 89
all 33111
imp 33112 89
imp 4566 33113
imp 276 33114
imp 234 33115
all 33116
all 33117
spec 668 132 3027
spec 33118 117 33119
spec 33099 17 33120
spec 33088 1 33121
mp 234 33122 3027
mp 33017 33123 3027
= 3470 3797
imp 33125 89
all 33126
imp 33127 89
= 4536 16862
imp 33129 89
all 33130
imp 33131 89
imp 33034 29941
imp 33132 33133
= 4544 17
imp 33135 89
all 33136
imp 33137 89
imp 113 4556
imp 33138 33139
all 33140
spec 130 132 3027
spec 33141 11818 33142
spec 33134 1 33143
= 11818 11818
spec 33126 5 3027
refl 11818
law 33147
mp 33145 33146 33148
intro 33149
mp 33128 33144 33150
mp 33021 33151 3027
mp 21214 33124 33152
= 795 5016
imp 33154 89
all 33155
imp 33156 89
+ 5021 369
= 17 33158
imp 33159 89
all 33160
imp 33161 89
imp 33162 89
imp 33157 33163
imp 33164 89
imp 1073 28491
all 33166
all 33167
imp 33168 89
imp 33165 33169
imp 33170 89
imp 33171 89
all 33172
imp 33173 89
imp 33174 89
all 33175
imp 33176 89
= 567 4617
imp 33178 89
all 33179
imp 33180 89
+ 4622 132
= 5 33182
imp 33183 89
all 33184
imp 33185 89
imp 33186 89
imp 33181 33187
imp 33188 89
= 132 3540
imp 33190 89
all 33191
imp 33192 89
imp 33193 89
imp 3538 33194
imp 33195 89
= 117 3540
imp 33197 89
all 33198
imp 33199 89
imp 33200 89
imp 3538 33201
imp 33202 89
imp 33196 33203
imp 2443 33204
all 33205
all 33206
imp 33207 89
imp 33189 33208
imp 33209 89
imp 33210 89
all 33211
imp 23414 421
imp 234 33213
all 33214
imp 31619 502
imp 234 33216
all 33217
= 174 22940
imp 33219 89
all 33220
imp 33221 89
+ 22945 17
= 5 33223
imp 33224 89
all 33225
imp 33226 89
imp 33227 89
imp 33222 33228
imp 33229 89
= 369 526
imp 33231 89
all 33232
imp 33233 89
imp 33234 89
imp 523 33235
imp 33236 89
imp 33237 540
imp 1073 33238
all 33239
all 33240
imp 33241 89
imp 33230 33242
imp 33243 89
imp 33244 89
all 33245
imp 33246 89
imp 269 33247
imp 33218 33248
imp 498 33249
imp 269 373
imp 234 33251
all 33252
= 5 32904
imp 33254 89
all 33255
imp 33256 89
imp 33257 89
imp 32903 33258
imp 33259 89
= 517 697
imp 33261 89
all 33262
imp 33263 89
imp 33264 89
imp 694 33265
imp 33266 89
= 117 697
imp 33268 89
all 33269
imp 33270 89
imp 33271 89
imp 694 33272
imp 33273 89
imp 33267 33274
imp 516 33275
all 33276
all 33277
imp 33278 89
imp 33260 33279
imp 33280 89
imp 33281 89
all 33282
imp 33283 89
imp 368 33284
imp 33253 33285
imp 364 33286
all 33287
spec 556 1 3027
spec 555 5 33289
spec 33288 117 33290
spec 33250 17 33291
mp 230 33292 3027
mp 33215 33293 3027
= 33030 17
imp 33295 89
all 33296
imp 33297 89
= 118 16862
imp 33299 89
all 33300
imp 33301 89
+ 524 132
= 133 33303
imp 33304 89
all 33305
imp 33306 89
+ 33303 1
= 33308 5
imp 33309 89
all 33310
imp 33311 89
imp 33312 640
imp 33307 33313
spec 22193 3797 22194
spec 33314 5 33315
= 16718 3797
spec 33300 369 3027
spec 20643 369 20644
mp 33317 33318 33319
intro 33320
mp 33302 33316 33321
mp 33298 33322 3027
mp 122 33294 33323
= 918 1628
imp 33325 89
all 33326
imp 33327 89
+ 1633 517
= 17 33329
imp 33330 89
all 33331
imp 33332 89
imp 33333 89
imp 33328 33334
imp 33335 89
imp 23100 330
imp 2998 33337
all 33338
all 33339
imp 33340 89
imp 33336 33341
imp 33342 89
imp 33343 89
all 33344
imp 33345 89
imp 33346 89
all 33347
imp 33348 89
spec 33347 1 3027
imp 737 33203
imp 2443 33351
all 33352
all 33353
imp 33354 89
imp 33189 33355
imp 33356 89
spec 33172 17 3027
mp 33189 3027 3027
= 369 2159
imp 33360 89
all 33361
imp 33362 89
imp 33363 89
imp 2157 33364
imp 33365 89
= 132 2159
imp 33367 89
all 33368
imp 33369 89
imp 33370 89
imp 2157 33371
imp 33372 89
imp 33366 33373
imp 3464 33374
= 369 697
imp 33376 89
all 33377
imp 33378 89
imp 33379 89
imp 694 33380
imp 33381 89
imp 33267 33382
imp 2998 33383
all 33384
spec 33385 5 3027
spec 33375 1 33386
mp 2443 33387 3027
imp 2010 33366
imp 3464 33389
imp 23100 33267
imp 2998 33391
all 33392
spec 33393 5 3027
spec 33390 1 33394
mp 2443 33395 3027
mp 737 33396 3027
mp 33196 33388 33397
intro 33398
intro 33399
gen 33400
gen 33401
mp 33354 33359 33402
intro 33403
mp 33357 33358 33404
intro 33405
mp 33174 33350 33406
intro 33407
intro 33408
mp 33207 3027 3027
intro 33410
intro 33411
mp 33209 3027 33412
intro 33413
dne 33414
mp 33207 33409 33415
intro 33416
intro 33359
intro 33418
mp 33209 3027 33419
intro 33420
dne 33421
mp 33189 33417 33422
intro 33423
mp 33210 33424 3027
mp 33349 3027 33425
intro 33426
gen 33427
mp 33212 33324 33428
intro 33429
dne 33430
mp 33177 3027 33431
intro 33432
gen 33433
mp 33075 33153 33434
intro 33435
dne 33436
intro 33437
mp 33021 3027 3027
intro 33439
intro 33440
mp 33023 3027 33441
intro 33442
dne 33443
mp 33021 33438 33444
intro 33445
mp 33017 3027 3027
intro 33447
intro 33448
mp 33023 3027 33449
intro 33450
dne 33451
mp 33017 33446 33452
intro 33453
mp 33024 3027 3027
intro 33455
intro 33456
mp 33026 3027 33457
intro 33458
dne 33459
mp 33024 33454 33460
intro 33461
mp 234 3027 3027
intro 33463
intro 33464
mp 33026 3027 33465
intro 33466
dne 33467
mp 234 33462 33468
intro 33469
mp 33027 33470 3027
mp 33069 3027 33471
intro 33472
gen 33473
mp 33029 33045 33474
intro 33475
dne 33476
gen 33477
gen 33478
gen 33479
gen 33480
mp 721 33014 33481
intro 33482
imp 704 33203
imp 1952 33484
all 33485
all 33486
imp 33487 89
all 33488
imp 33489 89
imp 269 33490
all 33491
= 25 17
imp 33493 89
all 33494
imp 33495 89
spec 33491 5 3027
spec 97 5 3027
mp 33496 33497 33498
intro 33499
imp 22500 33484
all 33501
all 33502
imp 33503 89
all 33504
imp 33505 89
imp 428 33506
imp 33491 33507
all 33508
imp 22414 656
all 33510
all 33511
imp 33512 89
all 33513
imp 33514 89
imp 24722 33515
ind 33491
imp 3547 24690
imp 22414 33518
all 33519
all 33520
spec 33513 0 3027
mp 33521 33522 24740
intro 33523
intro 33524
mp 33516 33517 33525
mp 269 3027 3027
imp 737 540
imp 2113 33528
all 33529
all 33530
imp 33531 89
all 33532
imp 33533 89
imp 2166 89
all 33535
spec 24486 5 24499
imp 2144 33274
imp 2129 33538
all 33539
all 33540
imp 33541 89
all 33542
imp 33543 89
= 174 4087
imp 33545 89
all 33546
imp 33547 89
+ 4092 17
= 5 33549
imp 33550 89
all 33551
imp 33552 89
imp 33553 89
imp 33548 33554
imp 33555 89
imp 33382 33274
imp 688 33557
all 33558
all 33559
imp 33560 89
imp 33556 33561
imp 33562 89
imp 33563 89
all 33564
= 59 517
imp 33566 89
all 33567
imp 33568 89
imp 23414 33569
imp 234 33570
all 33571
= 174 817
imp 33573 89
all 33574
imp 33575 89
+ 822 17
= 5 33577
imp 33578 89
all 33579
imp 33580 89
imp 33581 89
imp 33576 33582
imp 33583 89
= 517 730
imp 33585 89
all 33586
imp 33587 89
imp 33588 89
imp 727 33589
imp 33590 89
= 117 730
imp 33592 89
all 33593
imp 33594 89
imp 33595 89
imp 727 33596
imp 33597 89
imp 33591 33598
imp 2443 33599
all 33600
all 33601
imp 33602 89
imp 33584 33603
imp 33604 89
imp 33605 89
all 33606
imp 33607 89
imp 23414 33608
imp 33572 33609
imp 22422 33610
= 59 524
imp 33612 89
all 33613
imp 33614 89
imp 269 33615
imp 234 33616
all 33617
= 5 24560
imp 33619 89
all 33620
imp 33621 89
imp 33622 89
imp 24559 33623
imp 33624 89
= 524 2137
imp 33626 89
all 33627
imp 33628 89
imp 33629 89
imp 2135 33630
imp 33631 89
= 117 2137
imp 33633 89
all 33634
imp 33635 89
imp 33636 89
imp 2135 33637
imp 33638 89
imp 33632 33639
imp 516 33640
all 33641
all 33642
imp 33643 89
imp 33625 33644
imp 33645 89
imp 33646 89
all 33647
imp 33648 89
imp 31619 33649
imp 33618 33650
imp 27868 33651
all 33652
imp 23170 540
imp 516 33654
all 33655
all 33656
imp 33657 89
imp 512 33658
imp 33659 89
imp 33660 89
all 33661
imp 33662 89
imp 269 33663
imp 505 33664
imp 498 33665
all 33666
all 33667
spec 556 5 3027
spec 33668 117 33669
spec 33653 17 33670
spec 33611 1 33671
mp 364 33672 3027
imp 6889 33569
imp 234 33674
spec 33675 1 3027
mp 234 33676 3027
= 133 517
imp 33678 89
all 33679
imp 33680 89
= 25 369
imp 33682 89
all 33683
imp 33684 89
imp 21214 113
imp 33685 33686
spec 130 1 3027
spec 129 117 33688
spec 33687 369 33689
mp 368 33690 3027
mp 33681 33691 3027
mp 31619 33677 33692
intro 33693
intro 33694
gen 33695
mp 376 33673 33696
= 4544 132
imp 33698 89
all 33699
imp 33700 89
imp 4566 113
imp 23455 33702
spec 129 517 33688
spec 33703 117 33704
* 566 524
s 33706
= 7 33707
imp 33708 89
all 33709
imp 33710 89
* 1 33707
+ 33712 5
= 695 33713
imp 33714 89
all 33715
imp 33716 89
imp 33717 89
imp 33711 33718
imp 33719 89
imp 33720 4592
imp 737 4741
all 33722
= 8 1113
imp 33724 89
all 33725
imp 33726 89
imp 32892 33727
all 33728
all 33729
spec 561 517 3027
spec 33730 369 33731
spec 33723 17 33732
spec 33721 1 33733
mp 2166 33734 3027
mp 6889 33705 33735
mp 33701 33736 3027
mp 368 33697 33737
imp 23100 33598
imp 24771 33739
all 33740
all 33741
imp 33742 89
all 33743
imp 33744 89
spec 33743 1 3027
= 517 22747
imp 33747 89
all 33748
imp 33749 89
imp 33750 89
imp 22745 33751
imp 33752 89
= 132 22747
imp 33754 89
all 33755
imp 33756 89
imp 33757 89
imp 22745 33758
imp 33759 89
imp 33753 33760
imp 2436 33761
= 369 2137
imp 33763 89
all 33764
imp 33765 89
imp 33766 89
imp 2135 33767
imp 33768 89
imp 33632 33769
imp 1073 33770
all 33771
spec 33772 5 3027
spec 33762 1 33773
mp 688 33774 3027
imp 22816 33753
imp 2436 33776
imp 23156 33632
imp 1073 33778
all 33779
spec 33780 5 3027
spec 33777 1 33781
mp 688 33782 3027
mp 2144 33783 3027
mp 33382 33775 33784
intro 33785
spec 24315 369 24316
spec 25114 369 25115
mp 2129 33788 3027
mp 23426 33787 33789
mp 23428 33790 3027
mp 688 33786 33791
mp 33274 3027 33792
intro 33793
* 6 695
s 33795
= 174 33796
imp 33797 89
all 33798
imp 33799 89
* 1 33796
+ 33801 17
= 132 33802
imp 33803 89
all 33804
imp 33805 89
imp 33806 89
imp 33800 33807
imp 33808 89
subst 1222 5 369 3027 19100
= 132 30282
imp 33811 89
all 33812
imp 33813 89
imp 33814 89
imp 30281 33815
imp 33816 89
imp 23517 19033
imp 26890 33818
= 174 24037
imp 33820 89
all 33821
imp 33822 89
+ 24042 17
= 1560 33824
imp 33825 89
all 33826
imp 33827 89
imp 33828 89
imp 33823 33829
imp 33830 89
= 7 24037
imp 33832 89
all 33833
imp 33834 89
+ 24042 5
= 1560 33836
imp 33837 89
all 33838
imp 33839 89
imp 33840 89
imp 33835 33841
imp 33842 89
imp 33843 109
imp 33831 33844
all 33845
= 174 23220
imp 33847 89
all 33848
imp 33849 89
+ 23225 17
= 796 33851
imp 33852 89
all 33853
imp 33854 89
imp 33855 89
imp 33850 33856
imp 33857 89
imp 23233 109
imp 33858 33859
all 33860
all 33861
= 1394 467
imp 33863 89
all 33864
imp 33865 89
imp 33866 89
imp 465 33867
imp 33868 89
= 1394 622
imp 33870 89
all 33871
imp 33872 89
imp 33873 89
imp 621 33874
imp 33875 89
imp 33876 109
imp 33869 33877
all 33878
all 33879
all 33880
spec 635 728 3027
spec 33881 695 33882
spec 33862 369 33883
spec 33846 117 33884
spec 33819 1 33885
mp 23494 33886 3027
mp 29578 33887 3027
subst 33817 117 1 33888 3027
intro 33889
* 6 1113
s 33891
= 174 33892
imp 33893 89
all 33894
imp 33895 89
* 1 33892
+ 33897 17
= 1125 33898
imp 33899 89
all 33900
imp 33901 89
imp 33902 89
imp 33896 33903
imp 33904 89
subst 4598 369 5 33810 4600
subst 33905 5 369 33906 3027
mp 29578 33890 33907
subst 33809 369 5 33810 33908
mp 33274 3027 33909
intro 33910
mp 23428 33794 33911
intro 33912
dne 33913
intro 33914
intro 33915
gen 33916
gen 33917
mp 33541 33746 33918
intro 33919
intro 33920
mp 33560 3027 3027
intro 33922
intro 33923
mp 33562 3027 33924
intro 33925
dne 33926
mp 33560 33921 33927
intro 33928
mp 33556 3027 3027
intro 33930
intro 33931
mp 33562 3027 33932
intro 33933
dne 33934
mp 33556 33929 33935
intro 33936
mp 33563 33937 3027
mp 33745 3027 33938
intro 33939
gen 33940
mp 33565 33738 33941
intro 33942
dne 33943
mp 33544 3027 33944
intro 33945
gen 33946
mp 33536 33537 33947
intro 33948
dne 33949
mp 33534 3027 33950
intro 33951
gen 33952
mp 33489 33527 33953
intro 33954
dne 33955
intro 33956
imp 191 113
imp 21142 33958
spec 129 198 33688
spec 33959 17 33960
spec 107 1 3027
mp 107 33961 33962
mp 428 33963 3027
mp 269 33957 33964
intro 33965
intro 33966
gen 33967
mp 33509 33526 33968
mp 33492 33500 33969
intro 33970
intro 33971
intro 33972
gen 33973
gen 33974
gen 33975
gen 33976
mp 669 33483 33977
intro 33978
+ 475 5
= 33980 369
imp 33981 89
all 33982
imp 33983 89
imp 33984 89
imp 621 33985
imp 33986 89
+ 475 17
= 33988 369
imp 33989 89
all 33990
imp 33991 89
imp 33992 89
imp 465 33993
imp 33994 89
= 670 4087
imp 33996 89
all 33997
imp 33998 89
* 4087 1
+ 34000 117
= 34001 517
imp 34002 89
all 34003
imp 34004 89
imp 34005 89
imp 33999 34006
imp 34007 89
+ 34000 5
= 34009 517
imp 34010 89
all 34011
imp 34012 89
imp 34013 89
imp 4091 34014
imp 34015 89
imp 34016 1317
imp 34008 34017
* 817 1
+ 34019 17
= 34020 524
imp 34021 89
all 34022
imp 34023 89
imp 34024 89
imp 33576 34025
imp 34026 89
= 7 817
imp 34028 89
all 34029
imp 34030 89
+ 34019 5
= 34032 524
imp 34033 89
all 34034
imp 34035 89
imp 34036 89
imp 34031 34037
imp 34038 89
imp 34039 109
imp 34027 34040
all 34041
= 592 695
imp 34043 89
all 34044
imp 34045 89
imp 34046 89
imp 591 34047
imp 34048 89
= 294 695
imp 34050 89
all 34051
imp 34052 89
imp 34053 89
imp 292 34054
imp 34055 89
imp 34056 109
imp 34049 34057
all 34058
all 34059
spec 611 132 3027
spec 34060 307 34061
spec 34042 5 34062
spec 34018 1 34063
imp 4100 34016
* 519 1
+ 34066 5
= 34067 524
imp 34068 89
all 34069
imp 34070 89
imp 34071 89
imp 523 34072
imp 34073 89
imp 533 34074
all 34075
= 695 323
imp 34077 89
all 34078
imp 34079 89
imp 34080 89
imp 312 34081
imp 34082 89
= 314 695
imp 34084 89
all 34085
imp 34086 89
imp 34087 89
imp 312 34088
imp 34089 89
imp 34083 34090
all 34091
all 34092
spec 616 132 3027
spec 34093 117 34094
spec 34076 17 34095
spec 34065 5 34096
mp 474 34097 3027
mp 33995 34064 34098
spec 34065 1 34096
mp 629 34100 3027
mp 33987 34099 34101
intro 34102
intro 34103
gen 34104
gen 34105
gen 34106
gen 34107
gen 34108
mp 636 33979 34109
intro 34110
mp 312 3027 3027
intro 34112
intro 34113
mp 329 3027 34114
intro 34115
dne 34116
mp 312 3027 34117
mp 327 3027 3027
intro 34119
intro 34120
mp 329 3027 34121
intro 34122
dne 34123
spec 33990 1 3027
* 433 5
+ 34126 17
= 34127 1
subst 1977 132 323 3027 6731
= 34127 42
= 475 466
spec 66 308 3027
spec 34131 1 34132
refl 314
law 34134
subst 34130 313 322 34133 34135
subst 34128 323 132 34129 34136
mp 315 34125 34137
intro 34138
mp 33992 3027 34139
intro 34140
gen 34141
mp 326 34124 34142
intro 34143
dne 34144
mp 318 34118 34145
intro 34146
intro 34147
gen 34148
gen 34149
gen 34150
gen 34151
mp 617 34111 34152
intro 34153
imp 578 89
all 34155
+ 573 17
= 574 34157
= 11872 16937
imp 34159 2041
spec 31739 17 31740
spec 34160 573 34161
* 568 17
+ 34163 132
= 34164 1
* 568 1
+ 34166 117
+ 34163 117
= 34167 34168
= 567 917
imp 34170 89
all 34171
imp 34172 89
+ 4631 117
= 34174 517
+ 34166 132
= 34176 517
imp 34177 209
imp 34175 34178
imp 34173 34179
= 795 1422
imp 34181 89
all 34182
imp 34183 89
+ 5015 132
= 34185 524
* 917 1
+ 34187 369
= 34188 524
imp 34189 209
imp 34186 34190
imp 34184 34191
all 34192
= 918 919
imp 34194 89
all 34195
imp 34196 89
+ 1627 369
= 34198 695
* 1422 1
+ 34200 17
= 34201 695
imp 34202 209
imp 34199 34203
imp 34197 34204
all 34205
all 34206
= 567 1406
imp 34208 89
all 34209
imp 34210 89
+ 935 117
= 34212 728
* 919 1
+ 34214 17
= 34215 728
imp 34216 209
imp 34213 34217
imp 34211 34218
all 34219
all 34220
all 34221
all 31670
spec 586 369 3027
spec 34223 132 34224
spec 34222 17 34225
spec 34207 117 34226
spec 34193 1 34227
spec 34180 5 34228
mp 22565 34229 3027
mp 578 34230 3027
mp 575 34231 3027
mp 113 20971 34232
= 34164 517
= 34167 517
imp 34235 269
imp 34234 34236
imp 22867 34237
+ 5015 369
= 34239 524
+ 34187 132
= 34241 524
imp 34242 209
imp 34240 34243
imp 22871 34244
all 34245
= 1423 919
imp 34247 89
all 34248
imp 34249 89
+ 1627 517
= 34251 695
imp 34252 34203
imp 34250 34253
all 34254
all 34255
spec 34222 117 34225
spec 34256 17 34257
spec 34246 5 34258
spec 34238 1 34259
mp 572 34260 3027
mp 575 34261 3027
mp 578 34262 3027
mp 209 34233 34263
subst 1222 5 1 34264 19100
subst 2044 1 5 34265 4757
refl 34157
law 34267
subst 34169 5 1 34266 34268
= 1 34174
refl 577
law 34271
subst 34270 577 369 3027 34272
subst 4578 577 34157 34269 34273
subst 34165 369 34157 34274 3027
mp 34158 34162 34275
mp 4238 3027 34276
intro 34277
gen 34278
mp 34156 3027 34279
intro 34280
dne 34281
mp 37 3027 34282
intro 34283
gen 34284
mp 595 3027 34285
intro 34286
dne 34287
intro 34288
mp 603 3027 3027
intro 34290
intro 34291
mp 605 3027 34292
intro 34293
dne 34294
mp 603 34289 34295
intro 34296
mp 292 3027 3027
intro 34298
intro 34299
mp 605 3027 34300
intro 34301
dne 34302
mp 292 34297 34303
intro 34304
mp 606 34305 3027
intro 34306
mp 596 3027 3027
intro 34308
intro 34309
mp 598 3027 34310
intro 34311
dne 34312
mp 596 34307 34313
intro 34314
intro 32124
intro 34316
mp 598 3027 34317
intro 34318
dne 34319
mp 591 34315 34320
intro 34321
mp 599 34322 3027
intro 34323
intro 34324
gen 34325
gen 34326
gen 34327
gen 34328
mp 612 34154 34329
intro 34330
s 34164
+ 34332 1
= 34333 34164
imp 34334 89
all 34335
imp 34336 89
spec 186 574 3027
+ 34174 1
= 34339 34164
imp 34340 89
all 34341
imp 34342 89
= 34333 34174
imp 34344 89
all 34345
imp 34346 89
+ 5000 369
s 34348
+ 34349 1
* 917 17
+ 34351 132
= 34350 34352
imp 34353 89
all 34354
imp 34355 89
+ 34352 1
= 34357 5
imp 34358 89
all 34359
imp 34360 89
= 34350 5
imp 34362 89
all 34363
imp 34364 89
imp 34361 34365
imp 34356 34366
* 1422 132
+ 34368 517
s 34369
+ 34370 1
= 34371 17
imp 34372 89
all 34373
imp 34374 89
= 34371 5
imp 34376 89
all 34377
imp 34378 89
imp 113 34379
imp 34375 34380
all 34381
s 574
spec 130 34383 3027
spec 34382 577 34384
spec 34367 574 34385
+ 34163 568
+ 34387 1
= 34388 34174
imp 34389 89
all 34390
imp 34391 89
= 34333 34387
imp 34393 89
all 34394
imp 34395 89
+ 5000 917
= 34350 34397
imp 34398 89
all 34399
imp 34400 89
+ 34397 1
= 34402 5
imp 34403 89
all 34404
imp 34405 89
imp 34406 34365
imp 34401 34407
+ 573 566
spec 34382 34409 34384
spec 34408 577 34410
+ 34163 566
+ 34412 1
= 34413 34387
imp 34414 89
all 34415
imp 34416 89
= 34333 34412
imp 34418 89
all 34419
imp 34420 89
+ 5000 568
= 34350 34422
imp 34423 89
all 34424
imp 34425 89
+ 34422 1
= 34427 5
imp 34428 89
all 34429
imp 34430 89
imp 34431 34365
imp 34426 34432
+ 573 288
spec 34382 34434 34384
spec 34433 34409 34435
= 34383 34434
= 34332 1
imp 34438 34365
spec 115 34383 3027
spec 34439 34434 34440
= 1 34412
addS 573 117
law 34443
refl 34434
law 34445
subst 34442 34434 34383 34444 34446
mp 34437 34441 34447
mp 34421 34436 34448
+ 34163 1
= 34450 34163
imp 34451 89
all 34452
imp 34453 89
+ 5000 1
= 34455 5000
imp 34456 89
all 34457
imp 34458 89
+ 5000 5
= 34427 34460
imp 34461 89
all 34462
imp 34463 89
imp 23553 34464
imp 34459 34465
+ 34368 1
= 34467 34368
imp 34468 89
all 34469
imp 34470 89
+ 34368 17
+ 34472 1
+ 34368 5
= 34473 34474
imp 34475 89
all 34476
imp 34477 89
imp 113 34478
imp 34471 34479
all 34480
* 919 369
+ 34482 1
= 34483 117
imp 34484 89
all 34485
imp 34486 89
+ 34482 17
+ 34488 1
= 34489 140
imp 34490 89
all 34491
imp 34492 89
imp 113 34493
imp 34487 34494
all 34495
all 34496
spec 149 573 3027
spec 34497 573 34498
spec 34481 288 34499
spec 34466 566 34500
spec 97 573 3027
mp 34454 34501 34502
mp 572 34503 3027
mp 34417 34449 34504
mp 34396 34411 34505
+ 4631 1
= 34507 34174
imp 34508 89
all 34509
imp 34510 89
= 34388 4631
imp 34512 89
all 34513
imp 34514 89
= 34402 34351
imp 34516 89
all 34517
imp 34518 89
+ 34351 1
= 34520 5
imp 34521 89
all 34522
imp 34523 89
imp 34524 34406
imp 34519 34525
+ 34368 1422
+ 34527 1
= 34528 17
imp 34529 89
all 34530
imp 34531 89
= 34528 5
imp 34533 89
all 34534
imp 34535 89
imp 113 34536
imp 34532 34537
all 34538
spec 130 34409 3027
spec 34539 576 34540
spec 34526 577 34541
* 568 173
+ 34543 1
= 34544 4631
imp 34545 89
all 34546
imp 34547 89
= 34388 34543
imp 34549 89
all 34550
imp 34551 89
* 917 288
= 34402 34553
imp 34554 89
all 34555
imp 34556 89
+ 34553 1
= 34558 5
imp 34559 89
all 34560
imp 34561 89
imp 34562 34406
imp 34557 34563
* 566 6
spec 34539 34565 34540
spec 34564 576 34566
= 34409 34565
= 34387 1
imp 34569 34406
spec 115 34409 3027
spec 34570 34565 34571
= 1 34543
mulS 566 5
law 34574
refl 34565
law 34576
subst 34573 34565 34409 34575 34577
mp 34568 34572 34578
mp 34552 34567 34579
= 795 568
imp 34581 89
all 34582
imp 34583 89
= 34558 5015
imp 34585 89
all 34586
imp 34587 89
imp 4799 34588
imp 23498 34589
* 1422 17
+ 34591 1
= 34592 1627
imp 34593 89
all 34594
imp 34595 89
imp 113 34596
imp 23502 34597
all 34598
= 1405 117
imp 34600 89
all 34601
imp 34602 89
* 919 17
+ 34604 1
= 34605 153
imp 34606 89
all 34607
imp 34608 89
imp 113 34609
imp 34603 34610
all 34611
all 34612
spec 162 566 3027
spec 34613 566 34614
spec 34599 6 34615
spec 34590 1 34616
spec 97 566 3027
mp 34584 34617 34618
mp 191 34619 3027
mp 34548 34580 34620
mp 34515 34542 34621
= 577 577
spec 34509 17 3027
mp 34623 34624 34272
intro 34625
mp 34511 34622 34626
mp 34392 34506 34627
mp 34347 34386 34628
= 577 574
= 34174 1
imp 34631 34361
spec 115 577 3027
spec 34632 574 34633
= 1 34164
refl 574
law 34636
subst 34635 574 369 3027 34637
subst 34631 369 574 34638 3027
mp 34630 34634 34639
mp 34343 34629 34640
mp 34337 34338 34641
intro 34642
mp 191 34643 22237
intro 34644
dne 34645
intro 34646
intro 34647
intro 34648
gen 34649
gen 34650
gen 34651
gen 34652
gen 34653
gen 34654
mp 587 34331 34655
intro 34656
imp 2044 89
spec 215 1 3027
spec 214 5 34659
mp 209 34660 22066
imp 1317 126
spec 115 5 3027
spec 34662 1 34663
subst 2044 1 5 3027 4757
mp 109 34664 34665
mp 113 3027 34666
intro 34667
mp 34658 34661 34668
intro 34669
gen 34670
gen 34671
mp 565 34657 34672
intro 34673
+ 5 322
= 34675 132
spec 33683 322 3027
* 5 433
+ 17 34678
= 34679 1
spec 3722 322 3723
subst 34680 323 132 34129 34681
mp 34676 34677 34682
intro 34683
mp 33685 3027 34684
intro 34685
gen 34686
mp 326 34124 34687
intro 34688
dne 34689
intro 34690
gen 34691
gen 34692
gen 34693
gen 34694
mp 562 34674 34695
intro 34696
s 31694
* 34698 1
* 4087 17
s 34700
= 34699 34701
imp 34702 89
all 34703
imp 34704 89
imp 1269 34705
all 34706
imp 34707 89
all 34708
imp 209 373
imp 234 34710
all 34711
* 6 517
s 34713
* 34714 1
* 2153 17
s 34716
= 34715 34717
imp 34718 89
all 34719
imp 34720 89
imp 428 34721
all 34722
imp 34723 89
all 34724
imp 34725 89
imp 34712 34726
imp 364 34727
spec 447 17 3027
spec 34728 5 34729
mp 498 34730 3027
mp 505 34731 3027
+ 4092 117
= 5 34733
imp 34734 89
all 34735
imp 34736 89
imp 34737 89
imp 33999 34738
imp 34739 89
imp 704 33274
imp 688 34741
all 34742
all 34743
imp 34744 89
imp 34740 34745
imp 34746 89
imp 34747 89
all 34748
imp 34749 89
s 34126
* 432 369
+ 34752 17
* 34751 34753
+ 369 34754
= 34755 467
imp 34756 89
all 34757
imp 34758 89
imp 34759 89
imp 465 34760
imp 34761 89
* 817 117
s 34763
* 816 524
+ 34765 132
* 34764 34766
+ 524 34767
= 34768 526
imp 34769 89
all 34770
imp 34771 89
imp 34772 89
imp 523 34773
imp 34774 89
imp 533 34775
imp 516 34776
all 34777
all 34778
imp 34779 89
imp 34762 34780
imp 34781 89
s 313
* 307 132
+ 34784 5
* 34783 34785
+ 132 34786
spec 34748 34787 3027
= 25 432
imp 34789 89
all 34790
imp 34791 89
imp 126 25113
spec 180 5 3027
spec 34793 307 34794
= 133 432
imp 34796 89
all 34797
imp 34798 89
imp 21214 126
imp 31611 34800
spec 21155 117 21156
spec 34801 307 34802
mp 2068 34803 3027
+ 13422 1
= 34805 432
imp 34806 89
all 34807
imp 34808 89
= 133 13422
imp 34810 89
all 34811
imp 34812 89
= 3470 13425
imp 34814 89
all 34815
imp 34816 89
+ 13425 1
= 34818 5
imp 34819 89
all 34820
imp 34821 89
imp 34822 21214
imp 34817 34823
= 4536 17
imp 34825 89
all 34826
imp 34827 89
imp 113 29941
imp 34828 34829
all 34830
spec 130 117 3027
spec 34831 765 34832
spec 34824 307 34833
= 117 765
spec 21939 765 21940
= 1 13422
refl 765
law 34838
subst 34837 765 117 13635 34839
mp 34835 34836 34840
mp 34813 34834 34841
= 34818 573
imp 34843 89
all 34844
imp 34845 89
imp 21214 34846
imp 31575 34847
= 221 568
imp 34849 89
all 34850
imp 34851 89
+ 13129 1
= 34853 4631
imp 34854 89
all 34855
imp 34856 89
imp 113 34857
imp 34852 34858
all 34859
= 34853 153
imp 34861 89
all 34862
imp 34863 89
imp 113 34864
imp 498 34865
all 34866
all 34867
spec 162 51 3027
spec 34868 173 34869
spec 34860 117 34870
spec 34848 117 34871
spec 225 17 3027
mp 31571 34872 34873
spec 97 117 3027
mp 21210 34874 34875
mp 34809 34842 34876
mp 34799 34804 34877
mp 34792 34795 34878
mp 465 3027 34879
* 1 34785
+ 34881 132
* 34882 308
+ 34883 5
= 34787 34884
spec 34757 34882 3027
s 475
* 34887 34753
+ 369 34888
* 1 34753
+ 34890 369
* 34891 433
+ 34892 17
= 34889 34893
s 34000
* 4086 517
+ 34896 5
* 34895 34897
+ 517 34898
* 1 34897
+ 34900 517
* 34901 4087
+ 34902 5
= 34899 34903
all 34904
s 34019
* 816 17
+ 34907 5
* 34906 34908
+ 17 34909
* 1 34908
+ 34911 17
* 34912 817
+ 34913 5
= 34910 34914
all 34915
all 34916
spec 460 307 3027
spec 34917 132 34918
spec 34905 5 34919
spec 34894 1 34920
mp 34885 34886 34921
intro 34922
mp 34759 34880 34923
intro 34924
mp 34762 3027 34925
= 34066 34767
imp 34927 89
all 34928
imp 34929 89
* 1963 1
= 34931 5
imp 34932 89
all 34933
imp 34934 89
= 6895 24560
imp 34936 89
all 34937
imp 34938 89
imp 34939 89
imp 24559 34940
imp 34941 89
imp 34935 34942
imp 24567 34943
+ 34896 117
* 34701 34945
= 174 23656
imp 34947 89
all 34948
imp 34949 89
+ 23661 17
= 728 34951
imp 34952 89
all 34953
imp 34954 89
imp 34955 89
imp 34950 34956
imp 34957 89
* 23656 1
= 34959 5
imp 34960 89
all 34961
imp 34962 89
= 3774 34951
imp 34964 89
all 34965
imp 34966 89
imp 34967 89
imp 34950 34968
imp 34969 89
imp 34963 34970
imp 34958 34971
all 34972
* 1997 1
= 34974 5
imp 34975 89
all 34976
imp 34977 89
= 3785 30019
imp 34979 89
all 34980
imp 34981 89
imp 34982 89
imp 30018 34983
imp 34984 89
imp 34978 34985
imp 30026 34986
all 34987
all 34988
+ 1125 5
= 34990 467
imp 34991 89
all 34992
imp 34993 89
imp 34994 89
imp 465 34995
imp 34996 89
imp 479 34997
imp 30037 34998
all 34999
all 35000
all 35001
spec 493 517 3027
spec 35002 369 35003
spec 34989 5 35004
spec 34973 1 35005
spec 34944 34946 35006
mp 533 35007 3027
= 34066 34764
imp 35009 89
all 35010
imp 35011 89
* 29761 132
s 35013
= 34931 35014
imp 35015 89
all 35016
imp 35017 89
* 35014 5
= 34931 35019
imp 35020 89
all 35021
imp 35022 89
imp 35018 35023
= 34959 17
imp 35025 89
all 35026
imp 35027 89
= 34959 69
imp 35029 89
all 35030
imp 35031 89
imp 35028 35032
all 35033
spec 254 34698 3027
spec 35034 34701 35035
spec 35024 34945 35036
* 30299 1
= 35038 35014
imp 35039 89
all 35040
imp 35041 89
imp 977 35042
spec 35043 5 3027
mp 516 35044 3027
mp 35012 35037 35045
mp 34930 35008 35046
intro 35047
intro 35048
gen 35049
gen 35050
mp 34779 34926 35051
intro 35052
mp 34782 34788 35053
intro 35054
mp 34750 3027 35055
intro 35056
gen 35057
mp 34709 34732 35058
intro 35059
dne 35060
intro 35061
intro 35062
intro 35063
gen 35064
gen 35065
gen 35066
gen 35067
mp 557 34697 35068
intro 35069
mp 465 3027 3027
intro 35071
intro 35072
mp 473 3027 35073
intro 35074
dne 35075
mp 465 3027 35076
mp 471 3027 3027
intro 35078
intro 35079
mp 473 3027 35080
intro 35081
dne 35082
= 18695 34733
imp 35084 89
all 35085
imp 35086 89
= 34000 17
imp 35088 89
all 35089
+ 524 117
+ 822 132
= 35091 35092
imp 35093 89
all 35094
imp 35095 89
* 8 4087
+ 35097 117
= 18695 35098
spec 35094 8 3027
* 18 817
+ 35101 132
= 16937 35102
* 5 4087
+ 35104 117
subst 2011 517 35105 3027 4749
* 17 817
+ 35107 132
+ 35108 1
= 35109 35102
* 817 5
= 1 35111
refl 34000
law 35113
subst 35112 34000 17 3027 35114
subst 1202 17 34000 35115 3647
+ 35108 35111
= 35117 1
* 1 18165
* 5 18165
+ 18342 117
+ 35120 35121
+ 5 35122
+ 13522 35123
+ 35119 35124
+ 1 35125
= 1 35102
= 35102 1
+ 35120 18342
+ 5 35129
+ 13522 35130
+ 35119 35131
+ 1 35132
+ 35133 117
* 369 517
* 5 35135
* 17 35135
+ 35137 18345
+ 17 35138
+ 18226 35139
+ 35136 35140
+ 5 35141
+ 35142 132
= 35143 1
+ 35132 117
+ 1 35145
+ 35141 132
+ 5 35147
= 35148 8
= 35147 1
+ 35131 117
+ 35119 35151
+ 35140 132
+ 35136 35153
+ 35136 1
= 35154 35155
= 35153 1
+ 35130 117
+ 13522 35158
+ 35139 132
+ 18226 35160
= 35161 18308
= 35160 1
+ 35129 117
+ 5 35164
+ 35138 132
+ 17 35166
= 35167 25
+ 35138 1
+ 35137 18384
= 35169 35170
* 517 524
* 117 35172
+ 35173 5
+ 35174 1
+ 35173 8
= 35175 35176
all 35177
spec 23 35120 3027
spec 35178 18342 35179
spec 35171 117 35180
refl 35165
law 35182
subst 35168 35164 35122 35181 35183
+ 35139 1
+ 17 35169
= 35185 35186
+ 117 8
= 164 35188
all 35189
spec 23 5 3027
spec 35190 35129 35191
spec 35187 117 35192
subst 35163 35165 35123 35184 35193
refl 35159
law 35195
subst 35162 35158 35123 35194 35196
+ 35140 1
+ 18226 35185
= 35198 35199
spec 18852 35130 18853
spec 35200 117 35201
subst 35157 35159 35124 35197 35202
refl 35152
law 35204
subst 35156 35151 35124 35203 35205
+ 35141 1
+ 35136 35198
= 35207 35208
* 17 35172
+ 35210 5
+ 35211 1
+ 35210 8
= 35212 35213
all 35214
spec 23 35119 3027
spec 35215 35131 35216
spec 35209 117 35217
subst 35150 35152 35125 35206 35218
refl 35146
law 35220
subst 35149 35145 35125 35219 35221
+ 35142 1
+ 5 35207
= 35223 35224
spec 23 1 3027
spec 22 35132 35226
spec 35225 117 35227
subst 35144 35146 35126 35222 35228
= 35102 11872
= 35101 1
+ 18165 369
+ 51 35232
* 13 35233
+ 35135 517
+ 51 35235
* 21065 35236
= 35237 1
+ 35119 13522
+ 1 35239
+ 35240 35130
+ 35136 18226
+ 5 35242
+ 35243 35139
= 35244 1
+ 35239 35130
+ 1 35246
+ 35242 35139
+ 5 35248
= 35249 8
+ 35242 1
+ 35136 18308
= 35251 35252
spec 35215 13522 35216
spec 35253 35130 35254
refl 35247
law 35256
subst 35250 35246 35132 35255 35257
+ 35243 1
+ 5 35251
= 35259 35260
spec 22 35239 35226
spec 35261 35130 35262
subst 35245 35247 35133 35258 35263
* 1 35233
* 5 35233
+ 35265 35266
* 5 35236
* 17 35236
+ 35268 35269
= 35270 1
+ 35240 35266
+ 35243 35269
= 35273 35259
= 35269 1
* 5 51
* 5 35232
+ 35276 35277
* 17 51
* 17 35235
+ 35279 35280
= 35281 1
+ 5 35277
+ 17 35280
= 35284 25
+ 35135 1
* 17 35286
+ 35137 70
= 35287 35288
* 117 8
+ 153 243
= 35290 35291
all 35292
spec 74 5 3027
spec 35293 18165 35294
spec 35289 369 35295
refl 35283
law 35297
subst 35285 35277 35129 35296 35298
+ 1 35280
= 35281 35300
spec 53 5 3027
refl 35278
law 35303
subst 35301 35276 5 35302 35304
subst 35282 35283 35130 35299 35305
* 17 221
+ 35279 70
= 35307 35308
spec 35293 51 35294
spec 35309 35232 35310
subst 35275 35278 35130 35306 35311
refl 35272
law 35313
subst 35274 35266 35130 35312 35314
+ 1 35269
= 35270 35316
= 35268 1
* 1 35232
+ 52 35319
* 5 35235
+ 35276 35321
= 35322 1
+ 1 35319
+ 5 35321
= 35325 8
* 5 35286
+ 35136 59
= 35327 35328
spec 74 1 3027
spec 73 18165 35330
spec 35329 369 35331
refl 35324
law 35333
subst 35326 35319 35239 35332 35334
+ 1 35321
= 35322 35336
spec 53 1 3027
refl 35320
law 35339
subst 35337 52 1 35338 35340
subst 35323 35324 35240 35335 35341
* 5 221
+ 35276 59
= 35343 35344
spec 73 51 35330
spec 35345 35232 35346
subst 35318 35320 35240 35342 35347
refl 35267
law 35349
subst 35317 35265 35240 35348 35350
subst 35271 35272 35241 35315 35351
* 21065 1
+ 59 70
= 35353 35354
spec 80 1 3027
spec 79 5 35356
spec 35355 35233 35357
subst 35238 35267 35241 35352 35358
subst 35238 35241 35133 35264 35359
* 13 4087
* 21065 817
= 35362 35353
= 817 1
+ 35232 51
+ 35235 51
= 35366 1
+ 51 369
+ 18165 35368
+ 35135 221
+ 51 35286
= 35370 35371
+ 35172 8
+ 35172 1
+ 5 35374
= 35373 35375
all 35376
spec 34 18165 3027
spec 35377 51 35378
spec 35372 369 35379
+ 369 51
+ 18165 35381
+ 35135 9934
= 35383 35286
spec 11688 51 11689
refl 35382
law 35386
subst 35384 35381 35368 35385 35387
+ 35235 1
+ 35135 4536
= 35389 35390
+ 35172 5
+ 35392 1
= 35393 35373
all 35394
spec 23 18165 3027
spec 35395 369 35396
spec 35391 51 35397
subst 35367 35382 35369 35388 35398
subst 35367 35369 35233 35380 35399
s 35232
= 1 35366
+ 35232 0
s 35403
+ 35235 0
s 35405
= 35406 198
add0 35232
law 35408
refl 35404
law 35410
subst 35407 35403 35232 35409 35411
addS 35232 0
law 35413
subst 35367 35404 35401 35412 35414
refl 35365
law 35416
subst 35402 35365 35401 35415 35417
= 817 198
= 816 1
+ 51 132
* 35421 369
* 35368 517
= 35423 1
+ 369 18165
spec 11688 18165 11689
+ 13425 18165
+ 13672 35135
+ 1 35135
= 35428 35429
refl 35427
law 35431
subst 35430 13425 369 13683 35432
* 35368 1
+ 55 981
= 35434 35435
spec 13188 132 13189
spec 35436 369 35437
subst 35424 35427 35425 35433 35438
subst 35424 35425 35232 35426 35439
= 816 13706
= 568 1
+ 132 51
spec 13039 51 13040
= 1 35381
= 35381 1
s 21486
+ 369 0
s 35448
= 35449 198
add0 132
law 35451
refl 35447
law 35453
subst 35450 21486 132 35452 35454
addS 132 0
law 35456
subst 35446 35447 566 35455 35457
refl 35443
law 35459
subst 35445 35443 566 35458 35460
subst 35442 35443 35421 35444 35461
refl 4086
law 35463
subst 35441 566 35421 35462 35464
subst 35420 35422 35232 35440 35465
refl 4087
law 35467
subst 35419 4086 35232 35466 35468
subst 35364 35401 35365 35418 35469
subst 35364 35365 35233 35400 35470
refl 35361
law 35472
subst 35363 4087 35233 35471 35473
= 35101 822
refl 35097
law 35476
subst 35475 8 13 21821 35477
subst 35231 35361 35234 35474 35478
subst 35231 35234 35133 35360 35479
refl 35098
law 35481
subst 35230 35097 35133 35480 35482
subst 35128 35134 35126 35229 35483
subst 35127 35098 35126 35484 35482
+ 35123 35240
+ 18345 132
+ 35137 35487
+ 17 35488
+ 35489 35243
= 35490 1
+ 13522 35122
+ 35119 35492
+ 1 35493
+ 5 35494
+ 18226 35488
+ 35136 35496
+ 5 35497
+ 17 35498
= 35499 1
+ 5 35493
+ 1 35501
+ 17 35497
+ 5 35503
= 35504 8
= 35503 1
+ 5 35492
+ 35119 35507
+ 17 35496
+ 35136 35509
= 35510 35155
+ 17 18308
+ 18226 25
= 35512 35513
+ 5 118
= 35188 35515
all 35516
spec 34 5 3027
spec 35517 13522 35518
spec 35514 35122 35519
refl 35508
law 35521
subst 35511 35507 35124 35520 35522
+ 17 35155
+ 35136 25
= 35524 35525
spec 35517 35119 35518
spec 35526 35492 35527
subst 35506 35508 35125 35523 35528
refl 35502
law 35530
subst 35505 35501 35125 35529 35531
spec 35517 1 35518
spec 32 35493 35533
subst 35500 35502 35126 35532 35534
+ 35122 35240
+ 5 35536
+ 35488 35243
+ 17 35538
= 35539 25
= 35538 1
+ 13522 35121
+ 35119 35542
+ 1 35543
+ 35120 35544
+ 18226 35487
+ 35136 35546
+ 5 35547
+ 35137 35548
= 35549 1
+ 35120 35543
+ 1 35551
+ 35137 35547
+ 5 35553
= 35554 8
= 35553 1
+ 35120 35542
+ 35119 35557
+ 35137 35546
+ 35136 35559
= 35560 35155
+ 35137 18308
+ 35137 1
+ 18226 35563
= 35562 35564
+ 35173 1
+ 5 35566
= 35176 35567
all 35568
spec 34 35120 3027
spec 35569 13522 35570
spec 35565 35121 35571
refl 35558
law 35573
subst 35561 35557 35492 35572 35574
+ 35137 35155
+ 35136 35563
= 35576 35577
spec 35569 35119 35570
spec 35578 35542 35579
subst 35556 35558 35493 35575 35580
refl 35552
law 35582
subst 35555 35551 35493 35581 35583
+ 35137 8
+ 5 35563
= 35585 35586
spec 35569 1 35570
spec 35587 35543 35588
subst 35550 35552 35494 35584 35589
+ 35121 35240
+ 35120 35591
+ 35487 35243
+ 35137 35593
= 35594 35563
= 35593 1
+ 35119 18268
+ 1 35597
+ 18342 35598
+ 35136 18270
+ 5 35600
+ 18345 35601
= 35602 1
+ 18342 35597
+ 1 35604
+ 18345 35600
+ 5 35606
= 35607 8
= 35606 1
+ 18342 18268
+ 35119 35610
+ 18345 18270
+ 35136 35612
= 35613 35155
+ 18345 18308
+ 18226 18384
= 35615 35616
+ 18585 1
+ 5 35618
= 18883 35619
all 35620
spec 34 18342 3027
spec 35621 13522 35622
spec 35617 117 35623
refl 35611
law 35625
subst 35614 35610 35542 35624 35626
+ 18345 35155
+ 35136 18384
= 35628 35629
spec 35621 35119 35622
spec 35630 18268 35631
subst 35609 35611 35543 35627 35632
refl 35605
law 35634
subst 35608 35604 35543 35633 35635
+ 18345 8
+ 5 18384
= 35637 35638
spec 35621 1 35622
spec 35639 35597 35640
subst 35603 35605 35544 35636 35641
+ 117 35240
+ 18342 35643
+ 132 35243
+ 18345 35645
= 35646 18384
= 35645 1
+ 117 35239
+ 1 35649
+ 132 35242
+ 5 35651
= 35652 8
= 35651 1
+ 35119 18322
+ 35136 18815
= 35656 35155
refl 35655
law 35658
subst 35657 18322 18268 18323 35659
+ 132 35155
+ 35136 133
= 35661 35662
spec 11952 35119 11953
spec 35663 13522 35664
subst 35654 35655 35597 35660 35665
refl 35650
law 35667
subst 35653 35649 35597 35666 35668
spec 11952 1 11953
spec 18809 35239 35670
subst 35648 35650 35598 35669 35671
refl 35644
law 35673
subst 35647 35643 35598 35672 35674
+ 35487 1
+ 18345 133
= 35676 35677
spec 18885 117 18886
spec 35678 35240 35679
subst 35596 35644 35599 35675 35680
subst 35596 35599 35544 35642 35681
refl 35592
law 35683
subst 35595 35591 35544 35682 35684
+ 35488 1
+ 35137 35676
= 35686 35687
spec 35178 35121 35179
spec 35688 35240 35689
subst 35541 35592 35545 35685 35690
subst 35541 35545 35494 35590 35691
refl 35537
law 35693
subst 35540 35536 35494 35692 35694
+ 35489 1
+ 17 35686
= 35696 35697
spec 35190 35122 35191
spec 35698 35240 35699
subst 35491 35537 35495 35695 35700
subst 35491 35495 35126 35535 35701
+ 35123 34000
+ 35489 35111
= 35704 35696
= 35111 1
* 35233 1
* 35236 5
= 35708 1
* 35232 1
+ 55 35710
* 35235 5
+ 780 35712
= 35713 1
+ 1 35710
+ 5 35712
= 35716 8
= 35712 1
* 18165 1
+ 35719 981
* 35135 5
+ 35721 1358
= 35722 1
+ 35119 981
+ 35136 1358
= 35725 35155
refl 35724
law 35727
subst 35726 981 13522 18236 35728
= 35722 18829
= 35721 1
* 132 13522
* 369 18226
= 35733 1
* 13658 369
* 18342 1
* 5 981
= 35736 35737
spec 85 132 18230
spec 35738 369 35739
* 1243 369
* 2331 517
= 35742 13706
spec 18568 1 18569
refl 35741
law 35745
subst 35743 1243 13658 35744 35746
= 1 35742
* 2331 1
* 369 59
= 35749 35750
all 18243
spec 86 132 3027
spec 35752 1 35753
spec 35751 369 35754
subst 35748 35741 35732 35755 35746
subst 35734 35741 35735 35747 35756
subst 35734 35735 35119 35740 35757
* 132 981
* 369 1358
= 35760 981
refl 35759
law 35762
subst 35761 981 13522 18236 35763
* 35135 1
* 369 1360
= 35765 35766
spec 35752 369 35753
spec 35767 1 35768
subst 35731 35759 35732 35764 35769
subst 35731 35732 35119 35758 35770
refl 35720
law 35772
subst 35730 35719 35119 35771 35773
subst 35723 35724 35239 35729 35774
* 35235 1
+ 35765 1360
= 35776 35777
* 35392 1
* 35172 1
+ 35780 59
= 35779 35781
all 35782
spec 80 18165 3027
spec 35783 369 35784
spec 35778 1 35785
subst 35718 35720 35239 35775 35786
refl 35715
law 35788
subst 35717 35710 35239 35787 35789
+ 1 35712
= 35713 35791
spec 56 1 3027
refl 35711
law 35794
subst 35792 55 1 35793 35795
subst 35714 35715 35240 35790 35796
* 35236 1
+ 55 35776
= 35798 35799
spec 13188 35232 13189
spec 35800 1 35801
subst 35709 35711 35240 35797 35802
= 35111 64
subst 35804 4087 35233 35471 35114
subst 35706 35707 35240 35803 35805
refl 35703
law 35807
subst 35705 34000 35240 35806 35808
+ 1 35111
= 35117 35810
= 35108 1
= 35108 11872
= 35107 1
= 35107 70
refl 35104
law 35816
subst 35815 4087 35233 35471 35817
subst 35814 35266 35130 35312 35818
refl 35105
law 35820
subst 35813 35104 35130 35819 35821
subst 35812 35158 35123 35194 35822
+ 35105 34000
refl 35824
law 35825
subst 35811 35105 35123 35823 35826
subst 35118 35703 35486 35809 35827
subst 35118 35486 35126 35702 35828
subst 35118 35126 35098 35485 35829
subst 35110 34000 17 35116 35830
subst 35103 35105 517 35106 35831
mp 35099 35100 35832
intro 35833
mp 35096 3027 35834
intro 35835
gen 35836
mp 35090 3027 35837
intro 35838
dne 35839
mp 35087 3027 35840
intro 35841
gen 35842
mp 470 35083 35843
intro 35844
dne 35845
mp 484 35077 35846
intro 35847
intro 35848
intro 35849
gen 35850
gen 35851
gen 35852
gen 35853
gen 35854
mp 494 35070 35855
intro 35856
* 671 1302
+ 117 35858
= 35859 1
* 1 18212
* 1 2581
* 17 3389
* 1 35863
+ 17 2581
+ 5 35865
+ 35864 35866
+ 35862 35867
+ 35861 35868
+ 64 35869
* 5 1302
+ 35871 117
* 35872 566
+ 35873 17
= 1 35874
= 35874 1
+ 35864 35865
+ 35862 35877
+ 35861 35878
+ 64 35879
+ 35880 5
* 5 2579
* 5 18154
* 117 3394
* 5 35884
+ 117 18154
+ 35885 35886
+ 35883 35887
+ 35882 35888
+ 18356 35889
+ 35890 17
= 35891 1
+ 35879 5
+ 64 35893
+ 35889 17
+ 18356 35895
+ 18356 1
= 35896 35897
= 35895 1
+ 35878 5
+ 35861 35900
+ 35888 17
+ 35882 35902
+ 35882 1
= 35903 35904
= 35902 1
+ 35877 5
+ 35862 35907
+ 35887 17
+ 35883 35909
+ 35883 1
= 35910 35911
= 35909 1
+ 35865 5
+ 35864 35914
+ 35886 17
+ 35885 35916
+ 35885 1
= 35917 35918
= 35916 1
+ 5 2581
+ 17 35921
+ 117 25
+ 17 118
= 35923 35924
spec 18810 5 18811
spec 35925 2581 35926
+ 2581 5
+ 17 35928
+ 18154 17
+ 117 35930
= 35931 118
spec 18205 5 18206
refl 35929
law 35934
subst 35932 35928 35921 35933 35935
+ 35886 1
+ 117 18203
= 35937 35938
spec 11822 2581 11823
spec 35939 5 35940
subst 35920 35929 35922 35936 35941
subst 35920 35922 35866 35927 35942
refl 35915
law 35944
subst 35919 35914 35866 35943 35945
+ 35887 1
+ 35885 35937
= 35947 35948
* 132 3445
* 17 35950
+ 35951 5
+ 35952 1
+ 35951 8
= 35953 35954
all 35955
spec 23 35864 3027
spec 35956 35865 35957
spec 35949 5 35958
subst 35913 35915 35867 35946 35959
refl 35908
law 35961
subst 35912 35907 35867 35960 35962
+ 35888 1
+ 35883 35947
= 35964 35965
* 17 18165
+ 35967 5
+ 35968 1
+ 35967 8
= 35969 35970
all 35971
spec 23 35862 3027
spec 35972 35877 35973
spec 35966 5 35974
subst 35906 35908 35868 35963 35975
refl 35901
law 35977
subst 35905 35900 35868 35976 35978
+ 35889 1
+ 35882 35964
= 35980 35981
* 17 18152
+ 35983 5
+ 35984 1
+ 35983 8
= 35985 35986
all 35987
spec 23 35861 3027
spec 35988 35878 35989
spec 35982 5 35990
subst 35899 35901 35869 35979 35991
refl 35894
law 35993
subst 35898 35893 35869 35992 35994
+ 35890 1
+ 18356 35980
= 35996 35997
+ 35928 1
+ 2581 8
= 35999 36000
all 36001
spec 23 64 3027
spec 36002 35879 36003
spec 35998 5 36004
subst 35892 35894 35870 35995 36005
= 35874 42
= 35873 1
+ 35862 17
+ 64 36009
+ 51 117
* 36010 36011
+ 35883 117
+ 18356 36013
* 36014 35421
= 36015 1
+ 64 35861
+ 36017 35878
+ 18356 35882
+ 36019 1
+ 18356 35904
= 36020 36021
spec 36002 35861 36003
spec 36022 35878 36023
* 64 36011
* 36009 36011
+ 36025 36026
* 18356 35421
* 36013 35421
+ 36028 36029
= 36030 1
+ 36017 36026
+ 36019 36029
= 36033 36020
= 36029 1
+ 35862 35864
+ 36036 35865
+ 35883 35885
+ 36038 1
+ 35883 35918
= 36039 36040
spec 35972 35864 35973
spec 36041 35865 36042
* 35862 36011
* 17 36011
+ 36044 36045
* 35883 35421
* 117 35421
+ 36047 36048
= 36049 1
+ 36036 36045
+ 36038 36048
= 36052 36039
= 36048 1
+ 35279 2581
* 117 51
+ 36056 18154
= 36057 18204
spec 53 17 3027
refl 36055
law 36060
subst 36058 35279 17 36059 36061
* 117 221
+ 36056 243
= 36063 36064
spec 18315 51 18316
spec 36065 117 36066
subst 36054 36055 35865 36062 36067
refl 36051
law 36069
subst 36053 36045 35865 36068 36070
+ 1 36048
= 36049 36072
= 36047 1
* 35862 51
* 35862 117
+ 36075 36076
* 35883 51
* 35883 132
+ 36078 36079
= 36080 1
+ 35862 36076
+ 35883 36079
= 36083 35911
= 36079 1
* 2581 117
* 1 36086
* 18154 132
* 5 36088
= 36089 59
* 18154 1
* 117 1243
= 36091 36092
spec 18298 117 18299
spec 36093 117 36094
refl 36087
law 36096
subst 36090 36086 35863 36095 36097
* 35883 1
* 5 36091
= 36099 36100
spec 85 2581 18230
spec 36101 117 36102
subst 36085 36087 35864 36098 36103
refl 36082
law 36105
subst 36084 36076 35864 36104 36106
+ 1 36079
= 36080 36108
spec 53 35862 3027
refl 36077
law 36111
subst 36109 36075 35862 36110 36112
subst 36081 36082 36036 36107 36113
* 35883 221
+ 36078 36099
= 36115 36116
* 35967 8
* 35967 5
* 35967 1
+ 36119 36120
= 36118 36121
all 36122
spec 74 35862 3027
spec 36123 51 36124
spec 36117 117 36125
subst 36074 36077 36036 36114 36126
refl 36046
law 36128
subst 36073 36044 36036 36127 36129
subst 36050 36051 36037 36071 36130
* 36013 1
+ 36099 243
= 36132 36133
* 35968 1
+ 36120 59
= 36135 36136
all 36137
spec 80 35862 3027
spec 36138 17 36139
spec 36134 36011 36140
subst 36035 36046 36037 36131 36141
subst 36035 36037 35878 36043 36142
refl 36032
law 36144
subst 36034 36026 35878 36143 36145
+ 1 36029
= 36030 36147
= 36028 1
* 64 51
* 64 117
+ 36150 36151
* 18356 51
* 18356 132
+ 36153 36154
= 36155 1
+ 64 36151
+ 18356 36154
= 36158 35897
* 18356 1
* 5 70
= 36160 36161
spec 85 5 18230
spec 36162 117 36163
refl 36157
law 36165
subst 36159 36151 35861 36164 36166
+ 1 36154
= 36155 36168
spec 53 64 3027
refl 36152
law 36171
subst 36169 36150 64 36170 36172
subst 36156 36157 36017 36167 36173
* 18356 221
+ 36153 36160
= 36175 36176
* 2581 8
* 2581 5
+ 36179 18358
= 36178 36180
all 36181
spec 74 64 3027
spec 36182 51 36183
spec 36177 117 36184
subst 36149 36152 36017 36174 36185
refl 36027
law 36187
subst 36148 36025 36017 36186 36188
subst 36031 36032 36018 36146 36189
* 36014 1
+ 36160 36132
= 36191 36192
* 35928 1
+ 18358 59
= 36194 36195
all 36196
spec 80 64 3027
spec 36197 36009 36198
spec 36193 36011 36199
subst 36016 36027 36018 36190 36200
subst 36016 36018 35880 36024 36201
* 36010 288
* 36014 566
= 36204 36191
= 566 1
+ 117 51
spec 14296 51 14297
= 1 35443
= 35443 1
s 21346
= 35447 198
refl 36211
law 36213
subst 36212 21346 117 31155 36214
addS 117 0
law 36216
subst 36210 36211 288 36215 36217
refl 36207
law 36219
subst 36209 36207 288 36218 36220
subst 36206 36207 36011 36208 36221
refl 36203
law 36223
subst 36205 288 36011 36222 36224
* 1 566
= 35873 36226
= 35872 1
+ 64 35862
+ 36229 17
+ 18356 35883
+ 36231 1
+ 18356 35911
= 36232 36233
spec 36002 35862 36003
spec 36234 17 36235
= 35872 16937
= 35871 1
* 1 35921
* 5 25
+ 18356 59
= 36240 36241
spec 73 5 35330
spec 36242 2581 36243
= 35871 59
= 1302 1
= 1302 42
refl 450
law 36248
subst 36247 353 2581 18499 36249
subst 36246 35928 35921 35933 36250
refl 453
law 36252
subst 36245 450 35921 36251 36253
subst 36238 36239 36229 36244 36254
refl 454
law 36256
subst 36237 453 36229 36255 36257
subst 36228 36230 36010 36236 36258
refl 455
law 36260
subst 36227 454 36010 36259 36261
subst 36008 36203 36012 36225 36262
subst 36008 36012 35880 36202 36263
refl 456
law 36265
subst 36007 455 35880 36264 36266
subst 35876 35881 35870 36006 36267
subst 35875 456 35870 36268 36266
+ 35864 35921
+ 35862 36270
+ 35861 36271
+ 64 36272
+ 17 36273
+ 17 18154
+ 35885 36275
+ 35883 36276
+ 35882 36277
+ 18356 36278
+ 117 36279
= 36280 1
+ 17 36272
+ 64 36282
+ 117 36278
+ 18356 36284
= 36285 35897
= 36284 1
+ 17 36271
+ 35861 36288
+ 117 36277
+ 35882 36290
= 36291 35904
= 36290 1
+ 17 36270
+ 35862 36294
+ 117 36276
+ 35883 36296
= 36297 35911
= 36296 1
+ 35864 35922
+ 117 36275
+ 35885 36301
= 36302 35918
refl 36300
law 36304
subst 36303 35922 35866 35927 36305
+ 117 35918
+ 35885 118
= 36307 36308
spec 18810 35864 18811
spec 36309 35921 36310
subst 36299 36300 35867 36306 36311
refl 36295
law 36313
subst 36298 36294 35867 36312 36314
+ 117 35911
+ 35883 118
= 36316 36317
spec 18810 35862 18811
spec 36318 36270 36319
subst 36293 36295 35868 36315 36320
refl 36289
law 36322
subst 36292 36288 35868 36321 36323
+ 117 35904
+ 35882 118
= 36325 36326
spec 18810 35861 18811
spec 36327 36271 36328
subst 36287 36289 35869 36324 36329
refl 36283
law 36331
subst 36286 36282 35869 36330 36332
+ 117 35897
+ 18356 118
= 36334 36335
spec 18810 64 18811
spec 36336 36272 36337
subst 36281 36283 35870 36333 36338
= 35859 118
= 35858 1
+ 1 13253
+ 51 36342
* 36343 35921
* 5 132
+ 5 36345
+ 51 36346
* 36347 36275
= 36348 1
+ 35861 36036
+ 64 36350
+ 35921 36351
+ 35882 36038
+ 18356 36353
+ 36275 36354
= 36355 1
+ 35864 2581
+ 35862 36357
+ 35861 36358
+ 64 36359
+ 5 36360
+ 35885 18154
+ 35883 36362
+ 35882 36363
+ 18356 36364
+ 17 36365
= 36366 1
+ 5 36359
+ 64 36368
+ 17 36364
+ 18356 36370
= 36371 35897
= 36370 1
+ 5 36358
+ 35861 36374
+ 17 36363
+ 35882 36376
= 36377 35904
= 36376 1
+ 5 36357
+ 35862 36380
+ 17 36362
+ 35883 36382
= 36383 35911
+ 17 35918
+ 35885 25
= 36385 36386
spec 35517 35864 35518
spec 36387 2581 36388
refl 36381
law 36390
subst 36384 36380 36270 36389 36391
+ 17 35911
+ 35883 25
= 36393 36394
spec 35517 35862 35518
spec 36395 36357 36396
subst 36379 36381 36271 36392 36397
refl 36375
law 36399
subst 36378 36374 36271 36398 36400
+ 17 35904
+ 35882 25
= 36402 36403
spec 35517 35861 35518
spec 36404 36358 36405
subst 36373 36375 36272 36401 36406
refl 36369
law 36408
subst 36372 36368 36272 36407 36409
+ 17 35897
+ 18356 25
= 36411 36412
spec 35517 64 35518
spec 36413 36359 36414
subst 36367 36369 36273 36410 36415
+ 2581 36351
+ 5 36417
+ 18154 36354
+ 17 36419
= 36420 25
= 36419 1
+ 2581 36350
+ 64 36423
+ 18154 36353
+ 18356 36425
= 36426 35897
= 36425 1
+ 2581 36036
+ 35861 36429
+ 18154 36038
+ 35882 36431
= 36432 35904
= 36431 1
+ 2581 35864
+ 35862 36435
+ 18154 35885
+ 35883 36437
= 36438 35911
spec 18205 35864 18206
refl 36436
law 36441
subst 36439 36435 36357 36440 36442
+ 18154 35911
+ 35883 18203
= 36444 36445
+ 18165 8
+ 18165 1
+ 5 36448
= 36447 36449
all 36450
spec 34 2581 3027
spec 36451 35862 36452
spec 36446 35864 36453
subst 36434 36436 36358 36443 36454
refl 36430
law 36456
subst 36433 36429 36358 36455 36457
+ 18154 35904
+ 35882 18203
= 36459 36460
spec 36451 35861 36452
spec 36461 36036 36462
subst 36428 36430 36359 36458 36463
refl 36424
law 36465
subst 36427 36423 36359 36464 36466
+ 18154 35897
+ 18356 18203
= 36468 36469
spec 36451 64 36452
spec 36470 36350 36471
subst 36422 36424 36360 36467 36472
refl 36418
law 36474
subst 36421 36417 36360 36473 36475
+ 36275 1
+ 17 18203
= 36477 36478
spec 35190 2581 35191
spec 36479 36351 36480
subst 36356 36418 36361 36476 36481
subst 36356 36361 36273 36416 36482
* 51 35921
* 36342 35921
+ 36484 36485
* 51 36275
* 36346 36275
+ 36487 36488
= 36489 1
+ 35921 36485
+ 36275 36488
= 36492 36477
= 36488 1
+ 35861 35864
+ 36229 36495
+ 35882 35885
+ 36231 36497
= 36498 1
+ 35862 36495
+ 64 36500
+ 35883 36497
+ 18356 36502
= 36503 35897
+ 35883 35904
+ 35882 35911
= 36505 36506
+ 35967 1
+ 5 36508
= 35970 36509
all 36510
spec 34 35862 3027
spec 36511 35861 36512
spec 36507 35864 36513
refl 36501
law 36515
subst 36504 36500 36350 36514 36516
spec 36234 36495 36235
subst 36499 36501 36351 36517 36518
* 13253 35921
+ 36239 36520
* 5 36275
* 36345 36275
+ 36522 36523
= 36524 1
+ 36229 36520
+ 36231 36523
= 36527 36232
= 36523 1
* 13253 5
* 13253 2581
+ 36530 36531
* 36345 17
* 36345 18154
+ 36533 36534
= 36535 1
+ 35861 36531
+ 35882 36534
= 36538 35904
= 36534 1
* 117 2581
* 1 36541
* 132 18154
* 5 36543
= 36544 59
= 36543 1
* 353 117
* 1301 132
= 36548 13658
refl 36547
law 36550
subst 36549 353 2581 18499 36551
= 1 36548
* 1301 1
* 132 243
= 36554 36555
all 35751
spec 86 117 3027
spec 36557 17 36558
spec 36556 117 36559
subst 36553 36547 36541 36560 36551
subst 36546 36547 36086 36552 36561
subst 36546 36086 35863 36095 36562
refl 36542
law 36564
subst 36545 36541 35863 36563 36565
* 36345 1
* 5 1243
= 36567 36568
spec 85 117 18230
spec 36569 2581 36570
subst 36540 36542 35864 36566 36571
refl 36537
law 36573
subst 36539 36531 35864 36572 36574
+ 1 36534
= 36535 36576
= 36533 1
* 1 153
* 5 151
= 36580 59
spec 18497 5 18498
refl 36579
law 36583
subst 36581 153 18212 36582 36584
spec 36569 5 36570
subst 36578 36579 35861 36585 36586
refl 36532
law 36588
subst 36577 36530 35861 36587 36589
subst 36536 36537 36495 36575 36590
* 36345 25
+ 36533 36567
= 36592 36593
* 18113 8
* 18113 5
* 18113 1
+ 36596 36597
= 36595 36598
all 36599
spec 74 13253 3027
spec 36600 5 36601
spec 36594 2581 36602
subst 36529 36532 36495 36591 36603
refl 36526
law 36605
subst 36528 36520 36495 36604 36606
+ 1 36523
= 36524 36608
refl 36521
law 36610
subst 36609 36239 36229 36244 36611
subst 36525 36526 36496 36607 36612
* 36346 1
+ 59 36567
= 36614 36615
spec 79 13253 35356
spec 36616 35921 36617
subst 36494 36521 36496 36613 36618
subst 36494 36496 36351 36519 36619
refl 36491
law 36621
subst 36493 36485 36351 36620 36622
+ 1 36488
= 36489 36624
= 36487 1
* 51 2581
+ 780 36627
* 51 18154
+ 13129 36629
= 36630 1
+ 5 36627
+ 17 36629
= 36633 25
spec 56 2581 3027
refl 36632
law 36636
subst 36634 36627 2581 36635 36637
+ 1 36629
= 36630 36639
spec 56 5 3027
refl 36628
law 36642
subst 36640 780 5 36641 36643
subst 36631 36632 35921 36638 36644
* 51 25
+ 13129 55
= 36646 36647
spec 13959 5 13960
spec 36648 2581 36649
subst 36626 36628 35921 36645 36650
refl 36486
law 36652
subst 36625 36484 35921 36651 36653
subst 36490 36491 36352 36623 36654
* 36347 1
+ 55 36614
= 36656 36657
spec 13188 36342 13189
spec 36658 35921 36659
subst 36349 36486 36352 36655 36660
subst 36349 36352 36273 36483 36661
* 36343 450
* 36347 1302
= 36664 36656
refl 36663
law 36666
subst 36665 450 35921 36251 36667
* 1 1302
= 35858 36669
= 671 1
+ 36342 51
+ 36346 51
= 36673 1
+ 51 13253
+ 1 36675
+ 5 221
= 36677 9926
spec 34 1 3027
spec 33 51 36679
spec 36678 13253 36680
+ 13253 51
+ 1 36682
+ 36345 51
+ 5 36684
= 36685 8
+ 36345 1
+ 1 36345
= 36687 36688
spec 15 13253 3027
spec 36689 51 36690
refl 36683
law 36692
subst 36686 36682 36675 36691 36693
+ 36346 1
+ 5 36687
= 36695 36696
spec 22 13253 35226
spec 36697 51 36698
subst 36674 36683 36676 36694 36699
subst 36674 36676 36343 36681 36700
s 36342
= 1 36673
+ 36342 0
s 36704
+ 36346 0
s 36706
= 36707 198
add0 36342
law 36709
refl 36705
law 36711
subst 36708 36704 36342 36710 36712
addS 36342 0
law 36714
subst 36674 36705 36702 36713 36715
refl 36672
law 36717
subst 36703 36672 36702 36716 36718
= 671 198
= 573 1
* 36011 1
* 35421 5
= 36723 1
+ 55 243
+ 780 1241
= 36726 1
+ 1 243
+ 5 1241
= 36729 8
refl 36728
law 36731
subst 36730 243 13253 21764 36732
+ 1 1241
= 36726 36734
refl 36725
law 36736
subst 36735 55 1 35793 36737
subst 36727 36728 36342 36733 36738
* 35421 1
+ 55 1243
= 36740 36741
spec 13188 117 13189
spec 36742 1 36743
subst 36724 36725 36342 36739 36744
= 573 64
refl 293
law 36747
subst 36746 288 36011 36222 36748
subst 36721 36722 36342 36745 36749
refl 449
law 36751
subst 36720 293 36342 36750 36752
subst 36671 36702 36672 36719 36753
subst 36671 36672 36343 36701 36754
refl 451
law 36756
subst 36670 449 36343 36755 36757
subst 36341 36663 36344 36668 36758
subst 36341 36344 36273 36662 36759
refl 452
law 36761
subst 36340 451 36273 36760 36762
subst 35860 36274 35870 36339 36763
subst 35860 35870 456 36269 36764
gen 36765
gen 36766
gen 36767
gen 36768
mp 461 35857 36769
intro 36770
imp 428 34705
all 36772
imp 36773 89
all 36774
imp 36775 89
imp 209 36776
all 36777
spec 36777 1 3027
spec 97 1 3027
mp 97 36779 36780
intro 36781
imp 292 34705
all 36783
imp 36784 89
all 36785
imp 36786 89
imp 384 36787
imp 36777 36788
all 36789
imp 22376 439
all 36791
imp 36792 89
all 36793
imp 36794 89
imp 102 36795
ind 36777
s 31628
* 36798 1
* 308 0
s 36800
= 36799 36801
imp 36802 89
all 36803
imp 36804 89
imp 22376 36805
all 36806
spec 36793 0 3027
mp 22376 22418 3027
mp 102 36809 4706
mp 185 22410 36810
intro 36811
dne 36812
intro 36813
gen 36814
mp 36807 36808 36815
intro 36816
intro 36817
mp 36796 36797 36818
spec 33959 5 33960
mp 107 36820 33962
mp 384 36821 3027
mp 209 3027 36822
* 817 17
s 36824
= 34715 36825
imp 36826 89
all 36827
imp 36828 89
imp 2117 36829
all 36830
imp 36831 89
all 36832
imp 36833 89
* 389 5
= 36835 34895
imp 36836 89
all 36837
imp 36838 89
imp 36839 89
all 36840
* 519 5
= 36842 34906
imp 36843 89
all 36844
imp 36845 89
imp 36846 89
all 36847
imp 36848 89
imp 1269 36849
imp 21210 36850
imp 33572 36851
imp 22422 36852
imp 31619 33615
imp 234 36854
all 36855
* 690 5
s 34931
= 36857 36858
imp 36859 89
all 36860
imp 36861 89
imp 36862 89
all 36863
imp 36864 89
imp 384 36865
imp 33685 36866
imp 36856 36867
imp 27868 36868
all 36869
= 221 524
imp 36871 89
all 36872
imp 36873 89
= 59 695
imp 36875 89
all 36876
imp 36877 89
imp 368 36878
imp 234 36879
all 36880
* 723 5
* 22741 1
s 36883
= 36882 36884
imp 36885 89
all 36886
imp 36887 89
imp 36888 89
all 36889
imp 36890 89
imp 384 36891
imp 380 36892
imp 36881 36893
imp 36874 36894
all 36895
all 36896
spec 405 117 3027
spec 36897 17 36898
spec 36870 17 36899
spec 36853 5 36900
mp 364 36901 3027
mp 376 36902 3027
mp 21206 36903 21250
mp 745 36904 3027
* 29761 17
s 36906
= 35038 36907
imp 36908 89
all 36909
imp 36910 89
imp 23533 36911
all 36912
imp 36913 89
all 36914
imp 36915 89
* 33796 1
* 30264 17
s 36918
= 36917 36919
imp 36920 89
all 36921
imp 36922 89
imp 2236 36923
all 36924
imp 36925 89
all 36926
imp 36927 89
* 132 36907
+ 36929 17
* 29761 36930
s 36931
= 35038 36932
imp 36933 89
all 36934
imp 36935 89
imp 23533 36936
all 36937
* 17 34895
+ 36939 1
spec 36926 36940 3027
* 723 1
= 36942 5
imp 36943 89
all 36944
imp 36945 89
s 35111
* 34764 36947
* 117 36947
+ 36949 5
* 817 36950
s 36951
= 1 36932
* 29761 1
s 36954
* 132 36955
+ 36956 1
* 29761 36957
s 36958
* 35014 36955
= 36959 36960
* 30264 1
s 36962
* 5 36963
+ 36964 1
* 30264 36965
s 36966
* 30264 5
s 36968
* 36969 36963
= 36967 36970
all 36971
spec 416 817 3027
spec 36972 117 36973
spec 36961 5 36974
refl 36952
law 36976
subst 36953 36952 36948 36975 36977
* 35014 36907
= 35038 36979
imp 36980 89
all 36981
imp 36982 89
* 30264 369
s 36984
= 36942 36985
imp 36986 89
all 36987
imp 36988 89
* 36985 5
= 36942 36990
imp 36991 89
all 36992
imp 36993 89
imp 36989 36994
= 34974 17
imp 36996 89
all 36997
imp 36998 89
= 34974 69
imp 37000 89
all 37001
imp 37002 89
imp 36999 37003
all 37004
* 198 517
s 37006
spec 254 37007 3027
spec 37005 34764 37008
spec 36995 36947 37009
= 36917 36985
imp 37011 89
all 37012
imp 37013 89
imp 977 37014
spec 37015 1 3027
spec 214 132 34659
mp 23533 23535 3027
mp 23414 37017 37018
mp 2169 37019 3027
mp 1310 37016 37020
mp 35042 37010 37021
mp 36983 3027 37022
intro 37023
* 30264 117
s 37025
* 36985 37026
= 36917 37027
imp 37028 89
all 37029
imp 37030 89
subst 2044 1 132 3027 4757
* 917 695
s 37033
* 37034 1
= 37035 5
imp 37036 89
all 37037
imp 37038 89
* 36947 34764
= 1 36979
* 35014 1
* 1 35014
= 37042 37043
spec 66 34764 3027
spec 37044 36947 37045
refl 36948
law 37047
subst 37041 36948 37040 37046 37048
* 4301 1
= 37050 36907
imp 37051 89
all 37052
imp 37053 89
= 37035 37026
imp 37055 89
all 37056
imp 37057 89
* 37026 5
= 37035 37059
imp 37060 89
all 37061
imp 37062 89
imp 37058 37063
* 1422 728
s 37065
* 37066 1
= 37067 17
imp 37068 89
all 37069
imp 37070 89
= 37067 69
imp 37072 89
all 37073
imp 37074 89
imp 37071 37075
all 37076
spec 254 4278 3027
spec 37077 36947 37078
spec 37064 34764 37079
* 4278 17
= 37081 36947
spec 37052 17 3027
mp 37082 37083 3027
intro 37084
mp 37054 37080 37085
subst 37039 37040 36948 37049 37086
subst 37031 132 1 37032 37087
mp 36983 3027 37088
intro 37089
mp 2169 37024 37090
intro 37091
dne 37092
subst 36946 36948 36952 36978 37093
intro 37094
gen 37095
mp 36938 36941 37096
intro 37097
mp 36928 3027 37098
intro 37099
gen 37100
mp 36838 3027 37101
intro 37102
dne 37103
mp 36916 3027 37104
intro 37105
gen 37106
mp 36841 36905 37107
intro 37108
dne 37109
mp 36834 3027 37110
intro 37111
gen 37112
mp 36775 36823 37113
intro 37114
dne 37115
intro 37116
intro 37117
gen 37118
mp 36790 36819 37119
mp 36778 36782 37120
intro 37121
intro 37122
gen 37123
gen 37124
mp 448 36771 37125
intro 37126
s 153
* 17 37128
+ 37129 5
* 117 37130
s 37131
= 37132 1
* 17 17
* 5 37134
* 1 37135
+ 18210 18356
+ 37136 37137
+ 51 37138
s 353
* 37140 37128
= 1 37141
= 37141 1
+ 51 18356
+ 51 18210
* 37144 37145
+ 51 2581
+ 51 18212
* 37147 37148
= 37149 1
+ 37136 18356
+ 37145 37151
* 5 35863
+ 37153 2581
+ 37148 37154
= 37155 1
+ 18210 37151
+ 51 37157
+ 18212 37154
+ 51 37159
= 37160 221
+ 37153 1
+ 18212 37162
+ 18212 1
+ 37153 37164
= 37163 37165
+ 2579 8
+ 2579 1
+ 5 37168
= 37167 37169
all 37170
spec 34 18210 3027
spec 37171 37136 37172
spec 37166 18356 37173
refl 37158
law 37175
subst 37161 37157 37138 37174 37176
+ 37148 1
+ 51 37164
= 37178 37179
spec 9928 18210 9929
spec 37180 37151 37181
subst 37156 37158 37139 37177 37182
* 51 37145
* 18356 37145
+ 37184 37185
* 51 37148
* 2581 37148
+ 37187 37188
= 37189 1
+ 37145 37185
+ 37148 37188
= 37192 37178
= 37188 1
+ 18356 37136
+ 2581 1
+ 1 2581
= 37196 37197
spec 15 18356 3027
spec 37198 37136 37199
* 18356 18210
+ 36153 37201
* 2581 51
* 2581 18212
+ 37203 37204
= 37205 1
+ 18356 37201
+ 2581 37204
= 37208 37196
= 37204 1
* 1 37134
* 5 37211
* 5 3389
* 17 37213
= 37214 1
* 64 37134
spec 36162 37134 36163
* 59 37134
* 69 3389
* 1 3389
= 37219 37220
= 70 18210
spec 66 5 3027
spec 37222 1 37223
refl 37218
law 37225
subst 37221 59 64 37224 37226
= 1 37219
spec 18361 1 18362
spec 84 37134 37229
subst 37228 37218 37212 37230 37226
subst 37215 37218 37216 37227 37231
subst 37215 37216 37136 37217 37232
* 17 18210
* 5 37234
* 117 18212
* 17 37236
= 37237 70
= 37236 1
* 18210 17
spec 18282 17 18283
* 70 17
* 153 117
= 37243 13253
refl 37242
law 37245
subst 37244 70 18210 18258 37246
= 1 37243
spec 18294 17 18300
subst 37248 37242 37234 37249 37246
subst 37239 37242 37240 37247 37250
subst 37239 37240 37211 37241 37251
refl 37235
law 37253
subst 37238 37234 37211 37252 37254
spec 18360 18210 18363
subst 37210 37235 37212 37255 37256
subst 37210 37212 37136 37233 37257
refl 37207
law 37259
subst 37209 37201 37136 37258 37260
+ 1 37204
= 37205 37262
spec 53 18356 3027
refl 37202
law 37265
subst 37263 36153 18356 37264 37266
subst 37206 37207 37195 37261 37267
* 2581 221
+ 37203 18358
= 37269 37270
* 18154 8
* 18154 5
+ 37273 36091
= 37272 37274
all 37275
spec 74 18356 3027
spec 37276 51 37277
spec 37271 18210 37278
subst 37194 37202 37195 37268 37279
subst 37194 37195 37151 37200 37280
refl 37191
law 37282
subst 37193 37185 37151 37281 37283
+ 1 37188
= 37189 37285
= 37187 1
* 51 18210
+ 32247 37288
* 51 18212
+ 32247 37290
= 37291 1
+ 51 37288
+ 51 37290
= 37294 221
spec 56 18210 3027
refl 37293
law 37297
subst 37295 37288 18210 37296 37298
+ 1 37290
= 37291 37300
refl 37289
law 37302
subst 37301 32247 51 32436 37303
subst 37292 37293 37145 37299 37304
* 51 221
+ 32247 55
= 37306 37307
spec 13959 51 13960
spec 37308 18210 37309
subst 37287 37289 37145 37305 37310
refl 37186
law 37312
subst 37286 37184 37145 37311 37313
subst 37190 37191 37152 37284 37314
* 37147 1
+ 55 18358
= 37316 37317
spec 13188 18356 13189
spec 37318 37145 37319
subst 37150 37186 37152 37315 37320
subst 37150 37152 37139 37183 37321
* 37144 407
* 37147 37128
= 37324 37316
= 37128 1
+ 18210 51
+ 1 18212
= 37164 37328
spec 15 18210 3027
spec 37329 51 37330
s 18210
+ 18212 51
= 1 37333
= 37333 1
+ 18210 0
s 37336
+ 18212 0
s 37338
= 37339 198
add0 18210
law 37341
refl 37337
law 37343
subst 37340 37336 18210 37342 37344
addS 18210 0
law 37346
subst 37335 37337 37332 37345 37347
refl 37327
law 37349
subst 37334 37327 37332 37348 37350
= 37128 198
refl 407
law 37353
subst 37352 70 18210 18258 37354
subst 37326 37332 37327 37351 37355
subst 37326 37327 37145 37331 37356
refl 37323
law 37358
subst 37325 407 37145 37357 37359
* 1 37128
= 37141 37361
= 37140 1
+ 18356 51
spec 37198 51 37199
s 18356
+ 2581 51
= 1 37367
= 37367 1
+ 18356 0
s 37370
+ 2581 0
s 37372
= 37373 198
add0 18356
law 37375
refl 37371
law 37377
subst 37374 37370 18356 37376 37378
addS 18356 0
law 37380
subst 37369 37371 37366 37379 37381
refl 37364
law 37383
subst 37368 37364 37366 37382 37384
= 37140 198
refl 412
law 37387
subst 37386 69 18356 18368 37388
subst 37363 37366 37364 37385 37389
subst 37363 37364 37144 37365 37390
refl 413
law 37392
subst 37362 412 37144 37391 37393
subst 37143 37323 37146 37360 37394
subst 37143 37146 37139 37322 37395
subst 37142 413 37139 37396 37393
+ 37138 51
+ 18212 2581
+ 37153 37399
+ 37400 51
= 37401 1
+ 51 37137
+ 37136 37403
+ 37153 221
+ 51 37162
= 37405 37406
* 17 35884
+ 37408 8
+ 37408 1
+ 5 37410
= 37409 37411
all 37412
spec 34 37136 3027
spec 37413 51 37414
spec 37407 37137 37415
+ 37137 51
+ 37136 37417
+ 37399 51
+ 37153 37419
= 37420 37162
= 37419 1
+ 18210 37144
+ 18212 221
= 37424 37179
spec 37171 51 37172
spec 37425 18356 37426
+ 18210 37364
+ 18212 37367
= 37429 37164
refl 37428
law 37431
subst 37430 37364 37144 37365 37432
+ 37399 1
+ 18212 37196
= 37434 37435
+ 2579 5
+ 37437 1
= 37438 37167
all 37439
spec 23 18210 3027
spec 37440 18356 37441
spec 37436 51 37442
subst 37422 37428 37423 37433 37443
subst 37422 37423 37403 37427 37444
refl 37418
law 37446
subst 37421 37417 37403 37445 37447
+ 37400 1
+ 37153 37434
= 37449 37450
+ 37408 5
+ 37452 1
= 37453 37409
all 37454
spec 23 37136 3027
spec 37455 37137 37456
spec 37451 51 37457
subst 37402 37418 37404 37448 37458
subst 37402 37404 37139 37416 37459
s 37138
= 1 37401
+ 37138 0
s 37463
+ 37400 0
s 37465
= 37466 198
add0 37138
law 37468
refl 37464
law 37470
subst 37467 37463 37138 37469 37471
addS 37138 0
law 37473
subst 37402 37464 37461 37472 37474
refl 37398
law 37476
subst 37462 37398 37461 37475 37477
= 37132 198
= 37131 1
* 1 18356
+ 37481 5
+ 1 37482
* 17 37483
* 5 2581
+ 37485 17
+ 5 37486
* 117 37487
= 37488 1
* 17 37482
+ 70 37490
* 117 37486
+ 153 37492
= 37493 1
+ 18210 37490
+ 18212 37492
= 37496 37164
= 37492 1
* 17 37481
+ 37499 69
* 117 37485
+ 37501 353
= 37502 1
+ 37136 69
+ 37153 353
= 37505 37162
refl 37504
law 37507
subst 37506 69 18356 18368 37508
+ 1 353
= 37502 37510
= 37501 1
* 17 18356
* 1 37513
* 5 36541
= 37515 59
= 36541 1
* 18356 17
spec 18360 17 18363
* 69 17
= 36547 13253
refl 37520
law 37522
subst 37521 69 18356 18368 37523
= 1 36547
spec 18375 17 18376
subst 37525 37520 37513 37526 37523
subst 37517 37520 37518 37524 37527
subst 37517 37518 37135 37519 37528
refl 37514
law 37530
subst 37516 37513 37135 37529 37531
* 18210 18356
spec 18282 18356 18283
* 70 18356
* 153 2581
= 37536 35862
refl 37535
law 37538
subst 37537 70 18210 18258 37539
= 1 37536
spec 18294 18356 18300
subst 37541 37535 37499 37542 37539
subst 37512 37535 37533 37540 37543
subst 37512 37533 37514 37534 37544
subst 37512 37514 37136 37532 37545
refl 37500
law 37547
subst 37511 37499 37136 37546 37548
subst 37503 37504 37151 37509 37549
+ 37485 1
* 117 37551
+ 37501 243
= 37552 37553
spec 18315 37481 18316
spec 37554 5 37555
subst 37498 37500 37151 37550 37556
refl 37495
law 37558
subst 37497 37490 37151 37557 37559
+ 1 37492
= 37493 37561
refl 37491
law 37563
subst 37562 70 18210 18258 37564
subst 37494 37495 37157 37560 37565
spec 18315 1 18316
spec 35292 37482 37567
subst 37489 37491 37157 37566 37568
subst 37489 37157 37138 37174 37569
= 37131 243
= 37130 1
+ 37482 1
+ 37486 5
= 37574 1
+ 37481 13
+ 37485 8
+ 5 37551
= 37577 37578
* 17 18154
+ 37580 8
+ 37580 1
+ 5 37582
= 37581 37583
all 37584
spec 34 37481 3027
spec 37585 1 37586
spec 37579 5 37587
+ 37481 8
+ 37485 18
= 37590 37551
refl 37589
law 37592
subst 37591 8 13 21821 37593
+ 37486 1
+ 37485 25
= 37595 37596
+ 37580 5
+ 37598 1
= 37599 37581
all 37600
spec 23 37481 3027
spec 37601 5 37602
spec 37597 1 37603
subst 37575 37589 37576 37594 37604
subst 37575 37576 37483 37588 37605
= 37130 13
= 37129 1
* 5 37145
* 17 37148
= 37610 1
+ 5 37481
spec 3722 37481 3723
* 5 18210
+ 35276 37614
* 17 18212
+ 35279 37616
= 37617 1
+ 5 37614
+ 17 37616
= 37620 25
= 37616 1
* 64 17
spec 36162 17 36163
* 59 17
* 69 117
= 37626 13253
refl 37625
law 37628
subst 37627 59 64 37224 37629
= 1 37626
spec 84 17 37229
subst 37631 37625 37614 37632 37629
subst 37622 37625 37623 37630 37633
subst 37622 37623 37481 37624 37634
refl 37619
law 37636
subst 37621 37614 37481 37635 37637
+ 1 37616
= 37617 37639
refl 37615
law 37641
subst 37640 35276 5 35302 37642
subst 37618 37619 37612 37638 37643
spec 35309 18210 35310
subst 37611 37615 37612 37644 37645
subst 37611 37612 37482 37613 37646
= 37129 70
refl 408
law 37649
subst 37648 407 37145 37357 37650
subst 37608 37609 37482 37647 37651
refl 409
law 37653
subst 37607 408 37482 37652 37654
subst 37572 37573 37483 37606 37655
refl 410
law 37657
subst 37571 409 37483 37656 37658
subst 37480 37484 37138 37570 37659
refl 411
law 37661
subst 37479 410 37138 37660 37662
subst 37133 37461 37398 37478 37663
subst 37133 37398 37139 37460 37664
subst 37133 37139 413 37397 37665
gen 37666
gen 37667
gen 37668
mp 417 37127 37669
intro 37670
* 2153 5
* 4278 1
s 37673
= 37672 37674
imp 37675 89
all 37676
imp 37677 89
imp 37678 89
all 37679
imp 37680 89
= 58 369
imp 37682 89
all 37683
spec 33571 198 3027
spec 225 1 3027
mp 225 37685 37686
spec 21064 117 21066
+ 198 5
= 37689 17
spec 426 5 3027
+ 6 17
= 37692 1
+ 51 13
+ 173 5
= 1 37695
= 37695 1
+ 51 17
+ 37698 5
= 37699 1
+ 51 18
= 37701 221
refl 9926
law 37703
subst 37702 8 13 21821 37704
+ 37698 1
+ 51 25
= 37706 37707
spec 9928 5 9929
spec 37708 1 37709
subst 37700 9926 37694 37705 37710
= 37695 13
= 173 1
spec 3722 51 3723
+ 17 51
= 1 37715
= 37715 1
s 21345
= 37718 198
refl 3910
law 37720
subst 37719 3909 5 21454 37721
addS 5 0
law 37723
subst 37717 3910 6 37722 37724
refl 3904
law 37726
subst 37716 3904 6 37725 37727
subst 37713 3904 3871 37714 37728
refl 7
law 37730
subst 37712 6 3871 37729 37731
subst 37697 9925 37694 37711 37732
subst 37696 7 37694 37733 37731
+ 221 5
spec 9928 1 9929
spec 9927 5 37736
= 37692 42
refl 37689
law 37739
subst 37738 198 221 3923 37740
subst 37693 37735 37694 37737 37741
subst 37693 37694 7 37734 37742
subst 37693 7 17 3027 37743
mp 37690 37691 37744
intro 37745
mp 428 37688 37746
mp 2064 37747 3027
mp 1269 37687 37748
* 33707 5
s 37050
= 37750 37751
imp 37752 89
all 37753
imp 37754 89
imp 37755 89
all 37756
imp 37757 89
* 2153 1
* 2152 2152
* 2152 37760
s 37761
= 37759 37762
imp 37763 89
all 37764
= 221 2152
imp 37766 89
all 37767
imp 37768 89
spec 351 385 3027
= 221 573
imp 37771 89
all 37772
imp 37773 89
imp 234 37774
imp 31575 37775
spec 241 173 3027
spec 37776 369 37777
mp 31571 37778 34873
mp 27868 37779 3027
mp 37769 37770 37780
* 802 5
s 37035
= 37782 37783
imp 37784 89
all 37785
imp 37786 89
imp 37787 89
all 37788
imp 37789 89
* 566 33706
* 22699 37791
+ 37792 5
* 33707 37793
= 37794 37751
imp 37795 89
all 37796
imp 37797 89
* 288 2152
* 31654 37799
+ 37800 1
spec 37788 37801 3027
* 2153 37801
* 4278 37800
s 37804
= 37803 37805
spec 37796 37800 3027
= 37794 1
* 2153 37800
+ 37809 37759
* 33707 37792
+ 37811 37750
= 37812 1
+ 37809 37762
* 33706 33706
* 33706 37815
s 37816
+ 37811 37817
= 37818 1
* 518 37800
s 37820
+ 37809 37821
* 1962 37792
s 37823
+ 37811 37824
= 37825 1
+ 2153 518
* 37827 37800
s 37828
+ 33707 1962
* 37830 37792
s 37831
* 1 37792
s 37833
= 37832 37834
= 1 4301
= 4301 1
+ 288 173
* 37838 517
s 37839
+ 566 288
* 37841 524
s 37842
= 37843 1
+ 2152 518
s 37845
= 1 37830
+ 33707 1
+ 33706 1
s 37849
= 37848 37850
spec 11 2152 3027
spec 37851 518 37852
refl 37827
law 37854
subst 37847 37827 37846 37853 37855
= 37843 198
* 37841 1
+ 576 293
= 37858 37859
+ 568 5
* 37861 1
+ 34166 59
= 37862 37863
all 37864
spec 80 288 3027
spec 37865 173 37866
spec 37860 517 37867
refl 37840
law 37869
subst 37857 37839 37845 37868 37870
subst 37844 37846 37827 37856 37871
s 3709
= 4301 37873
+ 288 17
s 37875
= 1 37841
addS 288 17
law 37878
refl 37838
law 37880
subst 37877 37838 37876 37879 37881
= 568 198
+ 566 117
= 1 37884
refl 37875
law 37886
subst 37885 37875 132 3027 37887
refl 566
law 37889
subst 37883 132 37875 37888 37890
subst 35442 37876 37838 37882 37891
refl 4278
law 37893
subst 37874 566 37838 37892 37894
subst 37837 37840 37827 37872 37895
subst 37836 4278 37827 37896 37894
refl 37829
law 37898
subst 37835 37827 4278 37897 37899
+ 37809 37820
s 37901
+ 37811 37823
s 37903
= 37904 198
= 1 37831
* 37830 1
* 33707 1
* 1962 1
+ 37908 37909
= 37907 37910
+ 802 5
* 37912 1
* 802 1
+ 37914 59
= 37913 37915
all 37916
spec 80 2153 3027
spec 37917 518 37918
spec 37911 37800 37919
refl 37828
law 37921
subst 37906 37828 37901 37920 37922
refl 37902
law 37924
subst 37905 37901 37828 37923 37925
addS 37809 37820
law 37927
subst 37826 37902 37829 37926 37928
subst 37826 37829 37805 37900 37929
+ 37811 198
= 37818 37931
= 1 37823
= 37823 1
* 173 31654
* 517 37799
* 37935 37936
* 524 37791
* 1 37938
= 37939 37816
* 288 22699
= 1 37941
= 37941 1
* 288 31640
* 288 17
* 566 37945
= 37946 576
refl 37944
law 37948
subst 37947 31640 517 3027 37949
+ 37485 18212
+ 18356 37951
+ 5 37952
= 1 37946
= 37946 1
+ 5 18356
* 36011 37956
* 35421 35865
= 37958 1
+ 37956 37951
+ 35865 1
+ 17 37196
= 37961 37962
spec 35190 18356 35191
spec 37963 37951 37964
* 51 37956
* 117 37956
+ 37966 37967
* 51 35865
* 132 35865
+ 37969 37970
= 37971 1
+ 37956 37967
+ 35865 37970
= 37974 37961
= 37970 1
+ 18212 37485
+ 1 2579
= 37168 37978
spec 15 18212 3027
spec 37979 37485 37980
* 117 18356
+ 153 37982
* 132 2581
+ 151 37984
= 37985 1
+ 18212 37982
+ 2579 37984
= 37988 37168
= 37984 1
* 5 353
* 17 1301
= 37992 70
refl 37991
law 37994
subst 37993 353 2581 18499 37995
* 18212 17
* 2579 1
* 17 1243
= 37998 37999
spec 18361 117 18362
spec 38000 17 38001
* 153 17
* 151 117
= 38004 13253
refl 38003
law 38006
subst 38005 153 18212 36582 38007
= 1 38004
* 151 1
* 132 70
= 38010 38011
spec 36557 5 36558
spec 38012 17 38013
subst 38009 38003 37982 38014 38007
subst 37990 38003 37997 38008 38015
subst 37990 37997 37991 38002 38016
subst 37990 37991 37485 37996 38017
refl 37987
law 38019
subst 37989 37982 37485 38018 38020
+ 1 37984
= 37985 38022
refl 37983
law 38024
subst 38023 153 18212 36582 38025
subst 37986 37987 37977 38021 38026
* 132 25
+ 151 1243
= 38028 38029
* 369 8
+ 2331 981
= 38031 38032
all 38033
spec 74 117 3027
spec 38034 5 38035
spec 38030 18356 38036
subst 37976 37983 37977 38027 38037
subst 37976 37977 37951 37981 38038
refl 37973
law 38040
subst 37975 37967 37951 38039 38041
+ 1 37970
= 37971 38043
= 37969 1
* 51 18356
+ 780 38046
+ 13129 36627
= 38048 1
+ 5 38046
+ 17 36627
= 38051 25
spec 56 18356 3027
refl 38050
law 38054
subst 38052 38046 18356 38053 38055
+ 1 36627
= 38048 38057
refl 38047
law 38059
subst 38058 780 5 36641 38060
subst 38049 38050 37956 38056 38061
spec 36648 18356 36649
subst 38045 38047 37956 38062 38063
refl 37968
law 38065
subst 38044 37966 37956 38064 38066
subst 37972 37973 37960 38042 38067
spec 36742 37956 36743
subst 37959 37968 37960 38068 38069
subst 37959 37960 37953 37965 38070
* 36011 31640
* 35421 37945
= 38073 36740
= 37945 1
* 37698 5
* 36011 17
= 38077 1
+ 780 69
+ 13129 353
= 38080 1
+ 5 69
+ 17 353
= 38083 25
refl 38082
law 38085
subst 38084 69 18356 18368 38086
= 38080 37510
refl 38079
law 38089
subst 38088 780 5 36641 38090
subst 38081 38082 37956 38087 38091
= 36722 36725
spec 13188 17 13189
spec 38093 5 38094
subst 38078 38079 37956 38092 38095
= 37945 18210
= 288 1
spec 20643 51 20644
= 1 36207
= 36207 1
= 36211 198
refl 37718
law 38103
subst 38102 21345 17 21355 38104
addS 17 0
law 38106
subst 38101 37718 173 38105 38107
refl 37715
law 38109
subst 38100 37715 173 38108 38110
subst 38098 37715 37698 38099 38111
refl 31640
law 38113
subst 38097 173 37698 38112 38114
subst 38075 38076 37956 38096 38115
refl 38072
law 38117
subst 38074 31640 37956 38116 38118
* 1 37945
= 37946 38120
subst 38121 288 36011 36222 37949
subst 37955 38072 37957 38119 38122
subst 37955 37957 37953 38071 38123
subst 37954 37944 37953 38124 37949
+ 5 18212
* 37698 38126
+ 17 2579
* 36011 38128
= 38129 1
+ 18356 37485
+ 38126 38131
+ 2581 37580
+ 38128 38133
= 38134 1
+ 18212 38131
+ 5 38136
+ 2579 38133
+ 17 38138
= 38139 25
= 38138 1
+ 18356 37977
+ 2579 37580
+ 2581 38143
= 38144 37196
refl 38142
law 38146
subst 38145 37977 37951 37981 38147
+ 2579 37196
+ 2581 37168
= 38149 38150
+ 18152 8
+ 5 18404
= 38152 38153
all 38154
spec 34 18212 3027
spec 38155 18356 38156
spec 38151 37485 38157
subst 38141 38142 37952 38148 38158
refl 38137
law 38160
subst 38140 38136 37952 38159 38161
+ 38128 1
+ 17 37168
= 38163 38164
spec 35190 18212 35191
spec 38165 38131 38166
subst 38135 38137 37953 38162 38167
* 51 38126
* 17 38126
+ 38169 38170
* 51 38128
* 117 38128
+ 38172 38173
= 38174 1
+ 38126 38170
+ 38128 38173
= 38177 38163
= 38173 1
+ 69 37616
* 117 2579
+ 353 38181
= 38182 1
+ 18356 37616
+ 2581 38181
= 38185 37196
= 38181 1
* 18356 117
spec 18360 117 18363
* 353 132
= 38190 13658
refl 37626
law 38192
subst 38191 69 18356 18368 38193
= 1 38190
spec 18375 117 18376
subst 38195 37626 37616 38196 38193
subst 38187 37626 38188 38194 38197
subst 38187 38188 37485 38189 38198
refl 38184
law 38200
subst 38186 37616 37485 38199 38201
+ 1 38181
= 38182 38203
refl 38180
law 38205
subst 38204 69 18356 18368 38206
subst 38183 38184 38131 38202 38207
* 117 25
+ 353 243
= 38209 38210
spec 18315 5 18316
spec 38211 18212 38212
subst 38179 38180 38131 38208 38213
refl 38176
law 38215
subst 38178 38170 38131 38214 38216
+ 1 38173
= 38174 38218
= 38172 1
+ 780 37290
* 51 2579
+ 13129 38222
= 38223 1
+ 5 37290
+ 17 38222
= 38226 25
spec 56 18212 3027
refl 38225
law 38229
subst 38227 37290 18212 38228 38230
+ 1 38222
= 38223 38232
refl 38221
law 38234
subst 38233 780 5 36641 38235
subst 38224 38225 38126 38231 38236
spec 36648 18212 36649
subst 38220 38221 38126 38237 38238
refl 38171
law 38240
subst 38219 38169 38126 38239 38241
subst 38175 38176 38132 38217 38242
spec 38093 38126 38094
subst 38130 38171 38132 38243 38244
subst 38130 38132 37953 38168 38245
* 37698 31654
* 36011 22699
= 38248 36722
= 22699 1
* 36011 5
* 35421 17
= 38252 1
+ 780 153
+ 13129 151
= 38255 1
+ 5 153
+ 17 151
= 38258 25
refl 38257
law 38260
subst 38259 153 18212 36582 38261
+ 1 151
= 38255 38263
refl 38254
law 38265
subst 38264 780 5 36641 38266
subst 38256 38257 38126 38262 38267
spec 36742 5 36743
subst 38253 38254 38126 38268 38269
= 22699 18210
refl 31654
law 38272
subst 38271 288 36011 36222 38273
subst 38250 38251 38126 38270 38274
refl 38247
law 38276
subst 38249 31654 38126 38275 38277
* 1 22699
= 37941 38279
refl 37935
law 38281
subst 38280 173 37698 38112 38282
subst 37943 38247 38127 38278 38283
subst 37943 38127 37953 38246 38284
subst 37943 37953 37944 38125 38285
subst 37943 37944 2152 37950 38286
subst 37942 37935 2152 38287 38282
* 33706 1
= 38289 37816
= 1 37938
= 37938 1
* 517 288
* 38293 2152
* 524 566
* 38295 33706
* 1 33706
= 38296 38297
= 1081 3709
spec 66 517 3027
spec 38299 288 38300
refl 38294
law 38302
subst 38298 38293 2152 38301 38303
= 1 38296
* 38295 1
* 524 576
= 38306 38307
* 2454 1
* 695 59
= 38309 38310
all 38311
spec 86 517 3027
spec 38312 288 38313
spec 38308 2152 38314
subst 38305 38294 37936 38315 38303
subst 38292 38294 37760 38304 38316
refl 37936
law 38318
subst 38291 37936 37760 38317 38319
refl 37761
law 38321
subst 38290 37760 37936 38320 38322
subst 37940 2152 37935 38288 38323
* 22699 1
* 1962 38325
* 37941 1081
= 38326 38327
* 23655 59
* 573 2456
= 38329 38330
all 38331
* 34163 59
* 4631 70
= 38333 38334
all 38335
all 38336
spec 359 173 3027
spec 38337 517 38338
spec 38332 31654 38339
spec 38328 37799 38340
subst 37934 37937 37761 38324 38341
refl 37820
law 38343
subst 37933 37820 37761 38342 38344
refl 37814
law 38346
subst 37932 37761 37820 38345 38347
subst 37819 37822 37805 37930 38348
+ 37811 1
= 37812 38350
refl 37810
law 38352
subst 38351 37759 37762 3027 38353
subst 37813 37814 37805 38349 38354
+ 37792 1
* 33707 38356
+ 37811 37908
= 38357 38358
* 802 8
+ 37782 37914
= 38360 38361
all 38362
spec 74 2153 3027
spec 38363 37800 38364
spec 38359 1 38365
subst 37808 37810 37805 38355 38366
mp 37806 37807 38367
intro 38368
mp 37798 37802 38369
intro 38370
mp 37790 3027 38371
intro 38372
gen 38373
mp 37765 37781 38374
intro 38375
dne 38376
mp 37758 3027 38377
intro 38378
gen 38379
mp 37684 37749 38380
intro 38381
dne 38382
mp 37681 3027 38383
intro 38384
gen 38385
mp 383 3027 38386
intro 38387
dne 38388
intro 38389
intro 38390
intro 38391
intro 38392
gen 38393
gen 38394
gen 38395
gen 38396
mp 406 37671 38397
intro 38398
* 1301 69
= 38400 1
* 117 83
* 117 69
* 132 38403
= 38404 1
* 117 36161
* 151 153
= 1 38407
spec 38012 70 38013
refl 355
law 38410
subst 38408 355 38406 38409 38411
= 38404 1243
= 38403 1
* 17 153
= 1 38415
= 38415 1
= 38415 70
refl 36161
law 38419
subst 38418 70 18210 18258 38420
subst 38417 37614 37481 37635 38421
subst 38416 36161 37481 38422 38420
* 17 64
= 37982 1
* 1 69
= 37991 59
refl 38426
law 38428
subst 38427 69 18356 18368 38429
* 18210 5
spec 18282 5 18283
* 70 5
= 38003 18210
refl 38433
law 38435
subst 38434 70 18210 18258 38436
= 1 38003
spec 18294 5 18300
subst 38438 38433 38424 38439 38436
subst 38425 38433 38431 38437 38440
subst 38425 38431 38426 38432 38441
subst 38425 38426 37481 38430 38442
= 38403 243
refl 83
law 38445
subst 38444 59 64 37224 38446
subst 38414 38424 37481 38443 38447
subst 38414 37481 36161 38423 38448
refl 38402
law 38450
subst 38413 83 36161 38449 38451
subst 38405 38406 355 38412 38452
spec 36556 59 36559
subst 38401 38402 355 38453 38454
gen 38455
gen 38456
gen 38457
gen 38458
mp 360 38399 38459
intro 38460
* 17 37134
s 38462
= 31643 38463
imp 38464 89
all 38465
imp 38466 89
s 59
* 6 38468
= 38469 346
spec 38465 38468 3027
s 64
* 198 38472
* 1 1
* 1 38474
s 38475
= 38473 38476
* 6 5
s 38478
* 30057 38479
= 38480 1
+ 38474 38475
+ 38474 38482
+ 38474 38483
+ 1 38484
+ 1 38485
+ 1 38486
+ 51 38487
+ 51 38488
* 198 198
* 198 38490
s 38491
* 6 6
* 6 38493
s 38494
= 1 38495
= 38495 1
+ 38488 51
+ 344 345
+ 344 38499
+ 344 38500
+ 5 38501
+ 5 38502
+ 5 38503
+ 51 38504
+ 38505 51
= 38506 1
+ 38487 51
+ 51 38508
+ 38504 51
+ 51 38510
= 38511 221
= 38510 1
+ 51 38486
+ 1 38514
spec 36678 38486 36680
+ 38486 51
+ 1 38517
+ 38503 51
+ 5 38519
= 38520 8
= 38519 1
+ 51 38485
+ 1 38523
spec 36678 38485 36680
+ 38485 51
+ 1 38526
+ 38502 51
+ 5 38528
= 38529 8
= 38528 1
+ 51 38484
+ 1 38532
spec 36678 38484 36680
+ 38484 51
+ 1 38535
+ 38501 51
+ 5 38537
= 38538 8
= 38537 1
+ 51 38483
+ 38474 38541
+ 344 221
+ 344 1
+ 51 38544
= 38543 38545
+ 37134 8
+ 37134 1
+ 5 38548
= 38547 38549
all 38550
spec 34 38474 3027
spec 38551 51 38552
spec 38546 38483 38553
+ 38483 51
+ 38474 38555
+ 38500 51
+ 344 38557
= 38558 38544
= 38557 1
+ 51 38482
+ 38474 38561
spec 38546 38482 38553
+ 38482 51
+ 38474 38564
+ 38499 51
+ 344 38566
= 38567 38544
= 38566 1
+ 51 38475
+ 38474 38570
spec 38546 38475 38553
+ 38475 51
+ 38474 38573
+ 345 51
+ 344 38575
= 38576 38544
+ 345 1
+ 1 345
= 38578 38579
spec 15 38475 3027
spec 38580 51 38581
refl 38574
law 38583
subst 38577 38573 38570 38582 38584
+ 38499 1
+ 344 38578
= 38586 38587
+ 37134 5
+ 38589 1
= 38590 38547
all 38591
spec 23 38474 3027
spec 38592 38475 38593
spec 38588 51 38594
subst 38569 38574 38571 38585 38595
subst 38569 38571 38561 38572 38596
refl 38565
law 38598
subst 38568 38564 38561 38597 38599
+ 38500 1
+ 344 38586
= 38601 38602
spec 38592 38482 38593
spec 38603 51 38604
subst 38560 38565 38562 38600 38605
subst 38560 38562 38541 38563 38606
refl 38556
law 38608
subst 38559 38555 38541 38607 38609
+ 38501 1
+ 344 38601
= 38611 38612
spec 38592 38483 38593
spec 38613 51 38614
subst 38540 38556 38542 38610 38615
subst 38540 38542 38532 38554 38616
refl 38536
law 38618
subst 38539 38535 38532 38617 38619
+ 38502 1
+ 5 38611
= 38621 38622
spec 22 38484 35226
spec 38623 51 38624
subst 38531 38536 38533 38620 38625
subst 38531 38533 38523 38534 38626
refl 38527
law 38628
subst 38530 38526 38523 38627 38629
+ 38503 1
+ 5 38621
= 38631 38632
spec 22 38485 35226
spec 38633 51 38634
subst 38522 38527 38524 38630 38635
subst 38522 38524 38514 38525 38636
refl 38518
law 38638
subst 38521 38517 38514 38637 38639
+ 38504 1
+ 5 38631
= 38641 38642
spec 22 38486 35226
spec 38643 51 38644
subst 38513 38518 38515 38640 38645
subst 38513 38515 38488 38516 38646
refl 38509
law 38648
subst 38512 38508 38488 38647 38649
+ 38505 1
+ 51 38641
= 38651 38652
spec 9928 38487 9929
spec 38653 51 38654
subst 38507 38509 38489 38650 38655
s 38488
= 1 38506
+ 38488 0
s 38659
+ 38505 0
s 38661
= 38662 198
add0 38488
law 38664
refl 38660
law 38666
subst 38663 38659 38488 38665 38667
addS 38488 0
law 38669
subst 38507 38660 38657 38668 38670
refl 38498
law 38672
subst 38658 38498 38657 38671 38673
= 38495 198
= 38494 1
+ 1 38474
+ 1 38677
+ 51 38678
* 221 38679
+ 5 344
+ 5 38681
+ 51 38682
* 3871 38683
= 38684 1
+ 1 38483
+ 38679 38686
+ 5 38500
+ 38683 38688
= 38689 1
+ 38678 38686
+ 51 38691
+ 38682 38688
+ 51 38693
= 38694 221
= 38693 1
+ 38677 38686
+ 1 38697
+ 38681 38688
+ 5 38699
= 38700 8
= 38699 1
+ 38474 38686
+ 1 38703
+ 344 38688
+ 5 38705
= 38706 8
+ 344 8
+ 5 38544
= 38708 38709
spec 38551 1 38552
spec 38710 38483 38711
refl 38704
law 38713
subst 38707 38703 38485 38712 38714
+ 38681 1
= 38716 38709
spec 22 38474 35226
spec 38717 38686 38718
subst 38702 38704 38486 38715 38719
refl 38698
law 38721
subst 38701 38697 38486 38720 38722
+ 38682 1
+ 5 38716
= 38724 38725
spec 22 38677 35226
spec 38726 38686 38727
subst 38696 38698 38487 38723 38728
refl 38692
law 38730
subst 38695 38691 38487 38729 38731
+ 38683 1
+ 51 38724
= 38733 38734
spec 9928 38678 9929
spec 38735 38686 38736
subst 38690 38692 38488 38732 38737
* 51 38679
* 1 38679
+ 38739 38740
* 51 38683
* 5 38683
+ 38742 38743
= 38744 1
+ 38679 38740
+ 38683 38743
= 38747 38733
= 38743 1
* 1 38678
+ 52 38750
* 5 38682
+ 35276 38752
= 38753 1
+ 1 38750
+ 5 38752
= 38756 8
= 38752 1
* 1 38677
+ 38474 38759
* 5 38681
+ 344 38761
= 38762 38544
* 5 8
+ 344 59
= 38764 38765
spec 73 1 35330
spec 38766 38474 38767
refl 38760
law 38769
subst 38763 38759 38482 38768 38770
spec 38766 38677 38767
subst 38758 38760 38483 38771 38772
refl 38755
law 38774
subst 38757 38750 38483 38773 38775
+ 1 38752
= 38753 38777
refl 38751
law 38779
subst 38778 52 1 35338 38780
subst 38754 38755 38686 38776 38781
spec 35345 38678 35346
subst 38749 38751 38686 38782 38783
refl 38746
law 38785
subst 38748 38740 38686 38784 38786
+ 1 38743
= 38744 38788
= 38742 1
* 51 38678
+ 32247 38791
* 51 38682
+ 32247 38793
= 38794 1
+ 51 38791
+ 51 38793
= 38797 221
= 38793 1
* 51 38677
+ 55 38800
* 51 38681
+ 780 38802
= 38803 1
+ 1 38800
+ 5 38802
= 38806 8
= 38802 1
* 51 38474
+ 55 38809
* 51 344
+ 780 38811
= 38812 1
+ 1 38809
+ 5 38811
= 38815 8
spec 56 38474 3027
refl 38814
law 38818
subst 38816 38809 38474 38817 38819
+ 1 38811
= 38812 38821
refl 38810
law 38823
subst 38822 55 1 35793 38824
subst 38813 38814 38677 38820 38825
spec 13959 1 13960
spec 13958 38474 38827
subst 38808 38810 38677 38826 38828
refl 38805
law 38830
subst 38807 38800 38677 38829 38831
+ 1 38802
= 38803 38833
refl 38801
law 38835
subst 38834 55 1 35793 38836
subst 38804 38805 38678 38832 38837
spec 13958 38677 38827
subst 38799 38801 38678 38838 38839
refl 38796
law 38841
subst 38798 38791 38678 38840 38842
+ 1 38793
= 38794 38844
refl 38792
law 38846
subst 38845 32247 51 32436 38847
subst 38795 38796 38679 38843 38848
spec 37308 38678 37309
subst 38790 38792 38679 38849 38850
refl 38741
law 38852
subst 38789 38739 38679 38851 38853
subst 38745 38746 38687 38787 38854
spec 13188 1 13189
spec 13187 38679 38856
subst 38685 38741 38687 38855 38857
subst 38685 38687 38488 38738 38858
* 221 38490
* 3871 38493
= 38861 13185
= 38493 1
* 221 221
* 3871 3871
= 38865 1
+ 221 38677
spec 9927 38677 37736
* 1 221
+ 37306 38869
* 51 3871
* 5 3871
+ 38871 38872
= 38873 1
+ 221 38869
+ 3871 38872
= 38876 9925
= 38872 1
+ 52 38474
+ 35276 344
+ 1 344
= 38880 38881
refl 38879
law 38883
subst 38882 52 1 35338 38884
spec 35345 1 35346
subst 38878 38879 38677 38885 38886
refl 38875
law 38888
subst 38877 38869 38677 38887 38889
+ 1 38872
= 38873 38891
= 38871 1
+ 32247 780
= 38894 1
+ 51 55
+ 51 780
= 38897 221
refl 38896
law 38899
subst 38898 55 1 35793 38900
+ 1 780
= 38894 38902
refl 37307
law 38904
subst 38903 32247 51 32436 38905
subst 38895 38896 221 38901 38906
spec 37308 1 37309
subst 38893 37307 221 38907 38908
refl 38870
law 38910
subst 38892 37306 221 38909 38911
subst 38874 38875 38867 38890 38912
spec 13187 221 38856
subst 38866 38870 38867 38913 38914
subst 38866 38867 38679 38868 38915
* 221 198
* 3871 6
= 38918 13185
refl 38917
law 38920
subst 38919 198 221 3923 38921
* 1 6
= 38493 38923
refl 38490
law 38925
subst 38924 198 221 3923 38926
subst 38863 38917 38864 38922 38927
subst 38863 38864 38679 38916 38928
refl 38860
law 38930
subst 38862 38490 38679 38929 38931
* 1 38493
= 38494 38933
refl 38491
law 38935
subst 38934 198 221 3923 38936
subst 38676 38860 38680 38932 38937
subst 38676 38680 38488 38859 38938
refl 38492
law 38940
subst 38675 38491 38488 38939 38941
subst 38497 38657 38498 38674 38942
subst 38497 38498 38489 38656 38943
subst 38496 38492 38489 38944 38941
+ 51 38677
* 13270 38946
+ 51 3871
+ 51 38681
* 38948 38949
= 38950 1
+ 1 38686
+ 51 38952
+ 38946 38953
+ 5 38688
+ 51 38955
+ 38949 38956
= 38957 1
+ 38677 38953
+ 51 38959
+ 38681 38956
+ 51 38961
= 38962 221
= 38961 1
+ 38474 38953
+ 1 38965
+ 344 38956
+ 5 38967
= 38968 8
= 38967 1
+ 38474 38952
+ 51 38971
+ 344 38955
+ 51 38973
= 38974 221
= 38973 1
spec 38710 38686 38711
subst 38976 38704 38486 38715 38977
refl 38972
law 38979
subst 38975 38971 38486 38978 38980
spec 38546 38952 38553
subst 38970 38972 38514 38981 38982
refl 38966
law 38984
subst 38969 38965 38514 38983 38985
spec 38717 38953 38718
subst 38964 38966 38515 38986 38987
subst 38964 38515 38488 38516 38988
refl 38960
law 38990
subst 38963 38959 38488 38989 38991
+ 38949 1
+ 51 38716
= 38993 38994
spec 9928 38677 9929
spec 38995 38953 38996
subst 38958 38960 38489 38992 38997
* 51 38946
* 221 38946
+ 38999 39000
* 51 38949
* 3871 38949
+ 39002 39003
= 39004 1
+ 38946 39000
+ 38949 39003
= 39007 38993
= 39003 1
+ 1 38482
+ 38946 39010
+ 5 38499
+ 38949 39012
= 39013 1
+ 38677 39010
+ 51 39015
+ 38681 39012
+ 51 39017
= 39018 221
= 39017 1
+ 38474 39010
+ 1 39021
+ 344 39012
+ 5 39023
= 39024 8
spec 38710 38482 38711
refl 39022
law 39027
subst 39025 39021 38686 39026 39028
spec 38717 39010 38718
subst 39020 39022 38952 39029 39030
refl 39016
law 39032
subst 39019 39015 38952 39031 39033
spec 38995 39010 38996
subst 39014 39016 38953 39034 39035
* 1 38946
+ 38999 39037
* 5 38949
+ 39002 39039
= 39040 1
+ 38946 39037
+ 38949 39039
= 39043 38993
= 39039 1
+ 52 38759
+ 35276 38761
= 39047 1
+ 1 38759
+ 5 38761
= 39050 8
refl 39049
law 39052
subst 39051 38759 38482 38768 39053
+ 1 38761
= 39047 39055
refl 39046
law 39057
subst 39056 52 1 35338 39058
subst 39048 39049 39010 39054 39059
spec 35345 38677 35346
subst 39045 39046 39010 39060 39061
refl 39042
law 39063
subst 39044 39037 39010 39062 39064
+ 1 39039
= 39040 39066
= 39002 1
+ 32247 38800
+ 32247 38802
= 39070 1
+ 51 38800
+ 51 38802
= 39073 221
refl 39072
law 39075
subst 39074 38800 38677 38829 39076
= 39070 38833
refl 39069
law 39079
subst 39078 32247 51 32436 39080
subst 39071 39072 38946 39077 39081
spec 37308 38677 37309
subst 39068 39069 38946 39082 39083
refl 39038
law 39085
subst 39067 38999 38946 39084 39086
subst 39041 39042 39011 39065 39087
spec 13187 38946 38856
subst 39009 39038 39011 39088 39089
subst 39009 39011 38953 39036 39090
refl 39006
law 39092
subst 39008 39000 38953 39091 39093
+ 1 39003
= 39004 39095
refl 39001
law 39097
subst 39096 38999 38946 39084 39098
subst 39005 39006 38954 39094 39099
* 38948 1
+ 55 13185
= 39101 39102
spec 13188 221 13189
spec 39103 38946 39104
subst 38951 39001 38954 39100 39105
subst 38951 38954 38489 38998 39106
* 198 1
s 39108
* 13270 39109
* 38948 38479
= 39111 39101
= 38479 1
+ 38677 51
+ 38681 51
= 39115 1
+ 51 38474
+ 1 39117
spec 36678 38474 36680
+ 38474 51
+ 1 39120
+ 344 51
+ 5 39122
= 39123 8
= 38544 38881
spec 15 38474 3027
spec 39125 51 39126
refl 39121
law 39128
subst 39124 39120 39117 39127 39129
spec 38717 51 38718
subst 39116 39121 39118 39130 39131
subst 39116 39118 38946 39119 39132
s 38677
= 1 39115
+ 38677 0
s 39136
+ 38681 0
s 39138
= 39139 198
add0 38677
law 39141
refl 39137
law 39143
subst 39140 39136 38677 39142 39144
addS 38677 0
law 39146
subst 39116 39137 39134 39145 39147
refl 39114
law 39149
subst 39135 39114 39134 39148 39150
= 38479 198
= 38478 1
* 221 1
* 3871 5
= 39155 1
+ 55 38474
+ 780 344
= 39158 38881
refl 39157
law 39160
subst 39159 55 1 35793 39161
spec 13187 1 38856
subst 39156 39157 38677 39162 39163
= 38478 64
refl 39108
law 39166
subst 39165 198 221 3923 39167
subst 39153 39154 38677 39164 39168
refl 39109
law 39170
subst 39152 39108 38677 39169 39171
subst 39113 39134 39114 39151 39172
subst 39113 39114 38946 39133 39173
refl 39110
law 39175
subst 39112 39109 38946 39174 39176
* 1 38479
= 38480 39178
s 198
= 30057 1
+ 221 51
+ 3871 51
= 39183 1
+ 51 3901
+ 51 3904
= 39186 221
refl 39185
law 39188
subst 39187 3901 221 3903 39189
spec 9927 51 37736
subst 39184 39185 13270 39190 39191
s 221
= 1 39183
+ 221 0
s 39195
+ 3871 0
s 39197
= 39198 198
add0 221
law 39200
refl 39196
law 39202
subst 39199 39195 221 39201 39203
addS 221 0
law 39205
subst 39184 39196 39193 39204 39206
refl 39182
law 39208
subst 39194 39182 39193 39207 39209
= 30057 198
refl 39180
law 39212
subst 39211 198 221 3923 39213
subst 39181 39193 39182 39210 39214
subst 39181 39182 13270 39192 39215
* 39180 39109
refl 39217
law 39218
subst 39179 39180 13270 39216 39219
subst 38481 39110 38947 39177 39220
subst 38481 38947 38489 39107 39221
subst 38481 38489 38492 38945 39222
subst 38477 198 5 32085 39223
mp 38470 38471 39224
intro 39225
mp 38467 3027 39226
intro 39227
gen 39228
mp 201 32078 39229
intro 39230
dne 39231
intro 39232
gen 39233
mp 352 38461 39234
intro 39235
spec 203 1 3027
mp 197 39237 31896
intro 39238
gen 39239
mp 343 39236 39240
intro 39241
imp 321 89
all 39243
= 33980 17
imp 39245 89
all 39246
imp 39247 89
imp 39248 89
imp 621 39249
imp 39250 89
imp 39251 89
all 39252
imp 39253 89
* 198 5
spec 305 39255 3027
spec 39254 17 39256
imp 629 89
all 39258
imp 39259 89
spec 39258 1 3027
imp 33987 629
* 386 1
+ 39263 5
= 39264 517
imp 39265 89
all 39266
imp 39267 89
imp 39268 89
imp 3538 39269
imp 39270 89
imp 39271 3547
all 39272
= 314 524
imp 39274 89
all 39275
imp 39276 89
imp 39277 89
imp 312 39278
imp 39279 89
imp 39280 26259
all 39281
all 39282
spec 334 117 3027
spec 39283 17 39284
spec 39273 5 39285
spec 39262 1 39286
mp 321 39287 3027
mp 330 39261 39288
intro 39289
mp 39260 3027 39290
intro 39291
gen 39292
mp 39244 39257 39293
intro 39294
dne 39295
gen 39296
gen 39297
gen 39298
mp 341 39242 39299
intro 39300
mp 320 3027 34114
intro 39302
dne 39303
mp 312 3027 39304
mp 318 3027 3027
intro 39306
intro 39307
mp 320 3027 39308
intro 39309
dne 39310
spec 469 1 3027
= 1 34127
subst 39313 314 132 3027 34135
subst 6541 314 323 34136 39314
mp 324 39312 39315
intro 39316
mp 471 3027 39317
intro 39318
gen 39319
mp 317 39311 39320
intro 39321
dne 39322
mp 327 39305 39323
intro 39324
intro 39325
gen 39326
gen 39327
gen 39328
gen 39329
mp 335 39301 39330
intro 39331
= 294 173
imp 39333 89
all 39334
imp 39335 89
imp 39336 89
imp 292 39337
imp 39338 89
imp 39339 89
all 39340
imp 39341 89
imp 304 39342
all 39343
= 32086 0
imp 39345 89
all 39346
imp 39347 89
imp 39348 89
imp 24647 39349
imp 39350 89
imp 39351 89
all 39352
imp 39353 89
ind 304
+ 58 0
= 39356 0
imp 39357 89
all 39358
imp 39359 89
imp 39360 89
imp 225 39361
imp 39362 89
spec 39352 0 3027
mp 225 3027 37686
* 198 0
+ 39366 0
= 39367 0
spec 39358 0 3027
* 6 0
+ 39370 0
= 39371 1
mul0 198
law 39373
add0 39366
law 39375
subst 39372 39366 0 39374 39376
mp 39368 39369 39377
intro 39378
mp 39360 39365 39379
intro 39380
mp 39363 39364 39381
intro 39382
mp 39354 39355 39383
+ 576 5
= 39385 288
imp 39386 89
all 39387
imp 39388 89
imp 39389 89
imp 2117 39390
imp 39391 89
imp 39392 89
all 39393
imp 39394 89
mp 298 3027 3027
intro 39396
intro 39397
mp 300 3027 39398
intro 39399
dne 39400
+ 34166 5
= 39402 566
imp 39403 89
all 39404
imp 39405 89
imp 39406 89
imp 23533 39407
imp 39408 89
imp 39409 89
all 39410
imp 39411 89
= 6 288
imp 39413 89
s 173
+ 39415 1
= 39416 566
imp 39417 89
all 39418
imp 39419 89
+ 576 173
= 39421 288
imp 39422 89
all 39423
imp 39424 89
imp 39425 89
imp 39420 39426
imp 39427 89
spec 39410 6 3027
imp 37713 89
s 288
+ 39431 1
= 39432 5
imp 39433 89
all 39434
imp 39435 89
imp 39430 39436
imp 4799 39437
spec 215 6 3027
spec 39438 288 39439
mp 22500 39440 3027
mp 39414 39441 3027
mp 39420 3027 39442
+ 293 6
= 39444 173
spec 39423 1 3027
+ 573 173
= 39447 1
s 294
s 34157
= 39450 198
refl 39449
law 39452
subst 39451 294 17 3027 39453
addS 293 5
law 39455
subst 39448 39449 173 39454 39456
mp 39445 39446 39457
intro 39458
mp 39425 39443 39459
intro 39460
mp 39428 39429 39461
intro 39462
mp 39412 3027 39463
intro 39464
+ 576 0
= 39466 288
imp 39467 89
all 39468
imp 39469 89
imp 39470 89
imp 31575 39471
imp 39472 89
spec 39410 0 3027
spec 225 117 3027
mp 31575 3027 39475
* 288 198
+ 39477 0
= 39478 173
spec 39468 198 3027
+ 34565 0
= 39481 1
+ 293 288
= 34409 1
+ 64 1
+ 64 173
= 39485 39486
= 1 566
= 1 173
refl 6
law 39490
subst 39489 6 288 3027 39491
refl 288
law 39493
subst 39488 288 6 39492 39494
+ 58 6
refl 39496
law 39497
subst 39487 6 288 39495 39498
subst 39484 39444 173 39457 39499
mulS 288 1
law 39501
add0 39477
law 39503
subst 39482 39477 39483 39502 39504
subst 39482 39483 173 39500 39505
mp 39479 39480 39506
intro 39507
mp 39470 39476 39508
intro 39509
mp 39473 39474 39510
intro 39511
mp 39412 3027 39512
intro 39513
mp 39414 39465 39514
intro 39515
dne 39516
mp 39412 3027 39517
intro 39518
gen 39519
mp 297 39401 39520
intro 39521
dne 39522
intro 39523
mp 300 3027 34300
intro 39525
dne 39526
mp 292 39524 39527
mp 39395 3027 39528
intro 39529
gen 39530
mp 303 3027 39531
intro 39532
dne 39533
intro 39534
gen 39535
mp 39344 39384 39536
gen 39537
mp 306 39332 39538
intro 39539
= 8 288
imp 39541 89
all 39542
imp 39543 89
imp 39544 273
imp 234 39545
all 39546
imp 39547 277
imp 39548 89
imp 39549 89
imp 234 39550
imp 39551 89
imp 39552 89
all 39553
imp 39554 89
imp 285 39555
all 39556
imp 2298 273
imp 234 39558
all 39559
imp 39560 205
imp 39561 89
imp 39562 89
imp 234 39563
imp 39564 89
imp 39565 89
all 39566
imp 39567 89
ind 285
= 59 173
imp 39570 89
all 39571
imp 39572 89
imp 2298 39573
imp 234 39574
all 39575
imp 107 89
imp 39576 39577
imp 39578 89
imp 39579 89
imp 225 39580
imp 39581 89
spec 39566 198 3027
= 221 0
imp 39584 89
all 39585
imp 39586 89
spec 186 0 3027
spec 3151 1 3152
spec 3150 0 39589
mp 234 39590 3027
mp 2298 39591 3027
mp 39587 39588 39592
intro 39593
dne 39594
intro 39595
intro 39596
gen 39597
mp 39576 3027 39598
mp 107 39599 33962
intro 39600
mp 39579 39365 39601
intro 39602
mp 39582 39583 39603
intro 39604
mp 39568 39569 39605
= 8 566
imp 39607 89
all 39608
imp 39609 89
imp 39610 273
imp 234 39611
all 39612
imp 640 89
imp 39613 39614
imp 39615 89
imp 39616 89
imp 234 39617
imp 39618 89
imp 39619 89
all 39620
imp 39621 89
* 5 173
= 221 39623
imp 39624 89
all 39625
imp 39626 89
* 17 288
= 59 39628
imp 39629 89
all 39630
imp 39631 89
imp 39544 39632
imp 234 39633
all 39634
= 118 39623
imp 39636 89
all 39637
imp 39638 89
imp 39639 89
imp 39635 39640
imp 39641 89
imp 39642 89
imp 39627 39643
imp 39644 89
spec 39620 38923 3027
spec 241 1 3027
spec 240 6 39647
mp 234 39648 3027
spec 225 5 3027
mp 31916 39649 39650
mp 39627 3027 39651
imp 39489 89
= 70 117
imp 39654 89
all 39655
imp 39656 89
= 70 153
imp 39658 89
all 39659
imp 39660 89
imp 39657 39661
spec 254 1 3027
spec 253 5 39663
spec 39662 173 39664
imp 368 421
imp 234 39666
spec 39667 1 3027
mp 234 39668 3027
spec 256 17 23534
spec 214 173 34659
mp 39544 39671 3027
mp 39653 39672 3027
mp 292 39670 39673
mp 269 39669 39674
mp 273 39665 39675
mp 39632 3027 39676
intro 39677
= 64 39623
spec 39630 5 3027
= 18210 39628
subst 2044 1 173 3027 4757
* 1 288
= 293 39683
spec 66 173 3027
spec 39684 5 39685
subst 39681 173 1 39682 39686
mp 39679 39680 39687
intro 39688
mp 39632 3027 39689
intro 39690
mp 39653 39678 39691
intro 39692
dne 39693
intro 39694
intro 39695
gen 39696
mp 39635 3027 39697
= 8 39623
imp 39699 89
all 39700
imp 39701 89
spec 22193 1 22194
spec 21154 38923 39703
mp 126 39704 3027
spec 264 1 3027
spec 263 6 39706
mp 31916 39707 39650
mp 39702 39705 39708
mp 39639 39698 39709
intro 39710
mp 39642 39652 39711
intro 39712
mp 39645 39646 39713
intro 39714
intro 39715
mp 126 3027 3027
intro 39717
intro 39718
mp 278 3027 39719
intro 39720
dne 39721
mp 126 39716 39722
intro 39723
mp 276 3027 3027
intro 39725
intro 39726
mp 278 3027 39727
intro 39728
dne 39729
mp 276 39724 39730
intro 39731
mp 279 3027 3027
intro 39733
intro 39734
mp 281 3027 39735
intro 39736
dne 39737
mp 279 39732 39738
intro 39739
mp 281 3027 33465
intro 39741
dne 39742
mp 234 39740 39743
intro 39744
mp 282 39745 3027
mp 39622 3027 39746
intro 39747
gen 39748
mp 284 3027 39749
intro 39750
dne 39751
intro 39752
gen 39753
mp 39557 39606 39754
gen 39755
mp 287 39540 39756
intro 39757
+ 35279 1
= 39759 69
imp 39760 89
all 39761
imp 39762 89
= 25 35279
imp 39764 89
all 39765
imp 39766 89
= 118 36056
imp 39768 89
all 39769
imp 39770 89
+ 36056 1
= 39772 5
imp 39773 89
all 39774
imp 39775 89
imp 39776 126
imp 39771 39777
spec 21155 35276 21156
spec 39778 59 39779
= 5 35276
spec 34662 35276 34663
= 1 35279
refl 35276
law 39784
subst 39783 35276 5 35302 39785
mp 39781 39782 39786
mp 39767 39780 39787
= 39772 153
imp 39789 89
all 39790
imp 39791 89
imp 234 39792
imp 21206 39793
= 152 1241
imp 39795 89
all 39796
imp 39797 89
imp 113 39798
imp 21210 39799
all 39800
= 21987 153
imp 39802 89
all 39803
imp 39804 89
imp 113 39805
imp 31615 39806
all 39807
all 39808
spec 162 5 3027
spec 39809 5 39810
spec 39801 51 39811
spec 39794 1 39812
mp 33496 39813 33498
mp 234 39814 3027
mp 39763 39788 39815
intro 39816
gen 39817
gen 39818
mp 265 39758 39819
intro 39820
+ 37715 1
= 39822 3904
imp 39823 89
all 39824
imp 39825 89
= 11819 18
imp 39827 89
all 39828
imp 39829 89
imp 39830 21152
all 39831
spec 171 5 3027
spec 39832 1 39833
spec 169 51 39834
= 174 3904
imp 39836 89
all 39837
imp 39838 89
= 39822 173
imp 39840 89
all 39841
imp 39842 89
+ 36207 1
= 39844 288
imp 39845 89
all 39846
imp 39847 89
= 39844 5
imp 39849 89
all 39850
imp 39851 89
imp 4799 39852
imp 39848 39853
+ 35443 1
= 39855 17
imp 39856 89
all 39857
imp 39858 89
= 39855 5
imp 39860 89
all 39861
imp 39862 89
imp 113 39863
imp 39859 39864
all 39865
spec 130 3904 3027
spec 39866 6 39867
spec 39854 3901 39868
= 3904 6
imp 37717 39852
spec 115 3904 3027
spec 39871 6 39872
subst 39489 6 3871 37729 39491
subst 37717 3871 6 39874 37714
mp 39870 39873 39875
mp 39843 39869 39876
= 7 3904
imp 39878 89
all 39879
imp 39880 89
imp 191 4799
imp 31627 39882
spec 21011 198 21012
spec 39883 3901 39884
mp 178 39885 3027
= 198 3901
imp 3900 191
spec 115 198 3027
spec 39888 3901 39889
subst 3905 3901 221 3903 3921
subst 3900 221 3901 39891 3923
mp 39887 39890 39892
mp 39881 39886 39893
mp 39839 39877 39894
mp 39826 39835 39895
intro 39896
gen 39897
gen 39898
mp 258 39821 39899
intro 39900
= 1243 353
imp 39902 89
all 39903
imp 39904 89
* 117 64
= 39906 69
spec 39903 64 3027
* 132 18356
= 39909 1
* 243 5
* 1241 17
= 39912 18210
refl 39911
law 39914
subst 39913 243 17 3027 39915
= 1 39912
spec 36557 1 36558
spec 18297 5 39918
subst 39917 39911 39906 39919 39915
subst 39910 39911 69 39916 39920
mp 39907 39908 39921
intro 39922
mp 39905 3027 39923
intro 39924
gen 39925
mp 246 3027 39926
intro 39927
dne 39928
intro 39929
gen 39930
gen 39931
gen 39932
mp 255 39901 39933
intro 39934
+ 32247 1
= 39936 69
imp 39937 89
all 39938
imp 39939 89
= 221 32247
imp 39941 89
all 39942
imp 39943 89
= 39936 5
imp 39945 89
all 39946
imp 39947 89
imp 39948 234
imp 39944 39949
spec 3151 32247 3152
spec 39950 59 39951
= 51 32247
= 51 1
imp 39954 234
spec 115 51 3027
spec 39955 32247 39956
= 1 32247
refl 32247
law 39959
subst 39958 32247 51 32436 39960
mp 39953 39957 39961
mp 39944 39952 39962
= 39936 153
imp 39964 89
all 39965
imp 39966 89
imp 234 39967
imp 498 39968
= 34853 1241
imp 39970 89
all 39971
imp 39972 89
imp 113 39973
imp 364 39974
all 39975
spec 34868 5 34869
spec 39976 51 39977
spec 39969 1 39978
mp 230 39979 3027
mp 234 39980 3027
mp 39940 39963 39981
intro 39982
intro 39983
gen 39984
gen 39985
mp 242 39935 39986
intro 39987
gen 31922
mp 226 39988 39989
intro 39990
spec 21011 1 21012
spec 4801 5 39992
spec 24315 1 24316
mp 113 39994 3027
mp 192 39995 3027
mp 191 39993 39996
mp 209 39997 3027
mp 21088 21089 39998
intro 39999
dne 40000
intro 40001
intro 40002
gen 40003
gen 40004
mp 220 39991 40005
intro 40006
mp 197 39237 3027
spec 2268 1 3027
+ 566 5
= 40010 1
= 1 138
refl 140
law 40013
subst 40012 140 17 3027 40014
subst 1202 17 140 40015 3647
= 40010 133
+ 51 16937
+ 117 198
+ 132 6
= 1 40020
= 40020 1
+ 117 221
+ 132 3871
= 40024 1
+ 51 118
+ 51 11818
= 40027 221
spec 14296 1 14297
refl 40026
law 40030
subst 40028 118 16937 40029 40031
+ 132 221
+ 51 133
= 40033 40034
spec 11952 51 11953
spec 40035 1 40036
subst 40025 40026 40018 40032 40037
= 40020 133
refl 40019
law 40040
subst 40039 198 221 3923 40041
subst 40022 40023 40018 40038 40042
subst 40021 40019 40018 40043 40041
+ 36011 1
+ 35421 5
= 40046 1
+ 35421 1
= 40048 40034
spec 9928 117 9929
spec 40049 1 40050
subst 40047 40026 40018 40032 40051
= 40010 13
refl 670
law 40054
subst 40053 288 36011 36222 40055
subst 40011 40045 40018 40052 40056
subst 40011 40018 40019 40044 40057
subst 40017 198 5 32085 40058
subst 40011 140 17 40016 40059
mp 4792 40009 40060
intro 40061
mp 2270 3027 40062
intro 40063
gen 40064
mp 201 40008 40065
intro 40066
dne 40067
mp 4795 3027 40068
intro 40069
= 117 118
subst 40071 0 1 4758 21356
subst 19131 25 5 3027 40072
mp 37 3027 40073
intro 40074
dne 40075
mp 4795 3027 40076
intro 40077
mp 197 40070 40078
intro 40079
dne 40080
mp 4795 3027 40081
intro 40082
gen 40083
mp 112 3027 40084
intro 40085
dne 40086
intro 40087
intro 40088
gen 40089
gen 40090
mp 216 40007 40091
intro 40092
= 8 173
imp 40094 89
all 40095
imp 40096 89
imp 2283 40097
all 40098
imp 211 40099
all 40100
imp 102 89
imp 40102 2298
all 40103
ind 211
mp 102 3027 4706
intro 40106
dne 40107
intro 40108
gen 40109
mp 40104 40105 40110
= 25 288
imp 40112 89
all 40113
imp 40114 89
spec 179 17 4806
imp 39614 368
spec 40117 1 3027
imp 640 31595
spec 180 17 3027
spec 40119 1 40120
mp 126 40121 3027
subst 21008 198 5 32085 40122
mp 4795 3027 40123
intro 40124
mp 277 40118 40125
mp 269 40116 40126
subst 39610 198 5 32085 40127
mp 40115 3027 40128
intro 40129
gen 40130
mp 201 40008 40131
intro 40132
dne 40133
mp 40097 3027 40134
intro 40135
spec 102 6 3027
subst 39544 0 1 4758 40137
mp 40097 3027 40138
intro 40139
mp 197 40136 40140
intro 40141
dne 40142
intro 40143
gen 40144
intro 40145
gen 40146
mp 40101 40111 40147
mp 212 40093 40148
intro 40149
= 198 0
imp 40151 89
= 6 198
imp 40153 89
all 40154
imp 40155 89
imp 40152 40156
imp 203 40157
all 40158
imp 31874 89
= 0 198
imp 40161 89
all 40162
imp 40163 89
imp 40160 40164
ind 203
mp 31874 3027 4772
intro 40167
dne 40168
intro 40169
mp 40165 40166 40170
= 198 198
spec 40154 1 3027
refl 198
law 40174
mp 40172 40173 40175
intro 40176
intro 40177
intro 40178
gen 40179
mp 40159 40171 40180
mp 204 40150 40181
intro 40182
mp 191 39993 3027
spec 115 1 3027
spec 114 5 40185
subst 1222 5 1 3027 19100
mp 2044 40186 40187
mp 209 40184 40188
mp 21088 21089 40189
intro 40190
intro 40191
gen 40192
gen 40193
mp 195 40183 40194
intro 40195
nz 1
law 40197
+ 5 198
= 40199 3909
+ 1 6
= 40201 3907
= 6 0
imp 40202 40203
+ 1 173
= 40205 13
= 173 5
imp 40206 40207
all 40208
spec 46 198 3027
spec 40209 0 40210
spec 40204 5 40211
+ 17 6
= 40213 1
subst 37697 5 3909 21457 3027
+ 17 3871
= 40216 1
+ 17 221
= 40218 37707
spec 35517 51 35518
spec 40219 1 40220
subst 40217 9926 37694 37705 40221
= 40213 25
refl 40199
law 40224
subst 40223 198 221 3923 40225
subst 40214 36677 37694 40222 40226
subst 40214 37694 7 37734 40227
subst 40214 7 3909 40215 40228
mp 40200 40212 40229
mp 40151 40198 40230
mp 89 3027 40231
intro 40232
gen 40233
mp 184 3027 40234
intro 40235
dne 40236
intro 40237
gen 40238
mp 187 40196 40239
intro 40240
spec 31625 1 3027
= 22287 198
subst 1222 5 25 21327 19100
= 22287 1
+ 51 42
s 25
= 1 22288
= 22288 1
+ 42 51
+ 2391 51
= 40251 1
+ 1 37698
spec 36678 17 36680
+ 1 37715
+ 5 36207
= 40256 8
refl 40255
law 40258
subst 40257 37715 37698 38099 40259
= 21090 35515
spec 22 17 35226
spec 40261 51 40262
subst 40252 40255 40253 40260 40263
subst 40252 40253 40246 40254 40264
s 42
= 1 40251
+ 42 0
s 40268
+ 2391 0
s 40270
= 40271 198
add0 42
law 40273
refl 40269
law 40275
subst 40272 40268 42 40274 40276
addS 42 0
law 40278
subst 40252 40269 40266 40277 40279
refl 40250
law 40281
subst 40267 40250 40266 40280 40282
= 22288 198
refl 40247
law 40285
subst 40284 25 42 20645 40286
subst 40249 40266 40250 40283 40287
subst 40249 40250 40246 40265 40288
subst 40248 40247 40246 40289 40286
+ 36011 5
= 40291 1
+ 51 140
= 40293 221
refl 37707
law 40295
subst 40294 25 42 20645 40296
= 40045 40026
spec 9928 17 9929
spec 40298 1 40299
subst 40292 37707 40246 40297 40300
= 22287 13
refl 174
law 40303
subst 40302 173 37698 38112 40304
subst 40245 37706 40246 40301 40305
subst 40245 40246 40247 40290 40306
subst 40243 25 5 40244 40307
mp 175 40242 40308
intro 40309
mp 31627 3027 40310
intro 40311
gen 40312
mp 112 3027 40313
intro 40314
dne 40315
intro 40316
gen 40317
gen 40318
mp 181 40241 40319
intro 40320
spec 135 1 3027
+ 118 5
= 40323 18
= 11819 118
= 11818 117
imp 40325 40326
= 21225 8
= 3797 5
imp 40328 40329
all 40330
spec 40 118 3027
spec 40331 17 40332
spec 40327 5 40333
+ 11818 17
= 40335 1
+ 1 2391
+ 138 5
= 1 40338
= 40338 1
+ 2330 5
= 40341 1
+ 5 16937
spec 32 117 35533
+ 17 11818
= 40345 25
refl 35515
law 40347
subst 40346 118 16937 40029 40348
+ 17 133
= 21099 40350
spec 35190 117 35191
spec 40351 1 40352
subst 40342 35515 40343 40349 40353
subst 40342 40343 40337 40344 40354
= 40338 13
refl 164
law 40357
subst 40356 140 2391 20921 40358
subst 40340 21090 40337 40355 40359
subst 40339 164 40337 40360 40358
+ 16937 5
+ 20972 17
= 40363 1
+ 1 140
+ 5 138
= 40366 8
refl 40365
law 40368
subst 40367 140 2391 20921 40369
+ 20972 1
= 40371 18808
spec 22 117 35226
spec 40372 5 40373
subst 40364 40365 40337 40370 40374
= 40335 42
refl 40323
law 40377
subst 40376 118 16937 40029 40378
subst 40336 40362 40337 40375 40379
subst 40336 40337 164 40361 40380
subst 40336 164 18 3027 40381
mp 40324 40334 40382
mp 119 40322 40383
intro 40384
mp 137 3027 40385
intro 40386
gen 40387
mp 167 3027 40388
intro 40389
dne 40390
intro 40391
gen 40392
gen 40393
gen 40394
mp 172 40321 40395
intro 40396
+ 2595 1
= 40398 151
imp 40399 89
all 40400
imp 40401 89
+ 17962 1
= 40403 2595
imp 40404 89
all 40405
imp 40406 89
+ 18212 1243
+ 2595 40408
= 40409 151
spec 40405 40408 3027
+ 2579 64
+ 17962 40412
= 40413 13253
= 1 18695
refl 480
law 40416
subst 40415 480 132 3027 40417
subst 1977 132 480 40418 6731
* 18695 5
+ 2579 40420
+ 17962 40421
* 18695 1
= 40422 40423
= 1 11818
refl 118
law 40426
subst 40425 118 17 3027 40427
subst 1202 17 118 40428 3647
= 40422 1
+ 18212 18152
+ 13522 40431
+ 64 40432
* 480 118
* 18695 11818
= 1 40435
= 40435 1
* 20979 16937
* 11406 20972
= 40439 1
+ 64 18212
+ 13522 18152
+ 40441 40442
+ 18356 2579
+ 18226 18163
+ 40444 40445
= 40446 1
+ 18212 40442
+ 64 40448
+ 2579 40445
+ 18356 40450
= 40451 35897
+ 2579 18308
+ 18226 37168
= 40453 40454
spec 38155 13522 38156
spec 40455 18152 40456
refl 40449
law 40458
subst 40452 40448 40432 40457 40459
+ 40444 1
+ 18356 37168
= 40461 40462
spec 36002 18212 36003
spec 40463 40442 40464
subst 40447 40449 40433 40460 40465
* 5 16937
* 369 16937
+ 40467 40468
* 17 20972
* 517 20972
+ 40470 40471
= 40472 1
+ 40441 40468
+ 40444 40471
= 40475 40461
= 40471 1
+ 981 2595
+ 1358 17962
= 40479 1
+ 13522 2595
+ 18226 17962
= 40482 18308
spec 18219 117 18220
refl 40481
law 40485
subst 40483 2595 18152 40484 40486
+ 1 17962
= 40479 40488
refl 40478
law 40490
subst 40489 981 13522 18236 40491
subst 40480 40481 40442 40487 40492
* 517 8
+ 1358 1360
= 40494 40495
spec 22116 1 22117
spec 40496 117 40497
subst 40477 40478 40442 40493 40498
refl 40474
law 40500
subst 40476 40468 40442 40499 40501
+ 1 40471
= 40472 40503
= 40470 1
+ 59 18212
+ 69 2579
= 40507 37978
refl 40506
law 40509
subst 40508 59 64 37224 40510
spec 35293 1 35294
spec 72 117 40512
subst 40505 40506 40441 40511 40513
refl 40469
law 40515
subst 40504 40467 40441 40514 40516
subst 40473 40474 40443 40502 40517
* 11406 1
+ 70 1360
= 40519 40520
* 140 1
+ 243 59
= 40522 40523
all 40524
spec 80 5 3027
spec 40525 369 40526
spec 40521 16937 40527
subst 40440 40469 40443 40518 40528
subst 40440 40443 40433 40466 40529
* 20979 118
* 11406 11818
= 40532 40519
refl 40531
law 40534
subst 40533 118 16937 40029 40535
* 1 11818
= 40435 40537
spec 11688 5 11689
refl 40434
law 40540
subst 40538 480 20979 40539 40541
subst 40437 40531 40438 40536 40542
subst 40437 40438 40433 40530 40543
subst 40436 40434 40433 40544 40541
+ 13522 18212
+ 64 40546
+ 18152 40547
+ 18226 2579
+ 18356 40549
+ 18163 40550
= 40551 1
+ 18152 40546
+ 64 40553
+ 18163 40549
+ 18356 40555
= 40556 35897
= 40555 1
+ 18152 18212
+ 13522 40559
+ 18163 2579
+ 18226 40561
= 40562 18308
+ 18163 1
+ 1 18163
= 40564 40565
spec 15 18152 3027
spec 40566 18212 40567
refl 40560
law 40569
subst 40563 40559 40431 40568 40570
+ 18163 18308
+ 18226 40564
= 40572 40573
* 369 524
+ 40575 8
+ 40575 1
+ 5 40577
= 40576 40578
all 40579
spec 34 18152 3027
spec 40580 13522 40581
spec 40574 18212 40582
subst 40558 40560 40432 40571 40583
refl 40554
law 40585
subst 40557 40553 40432 40584 40586
+ 18163 35897
+ 18356 40564
= 40588 40589
spec 40580 64 40581
spec 40590 40546 40591
subst 40552 40554 40433 40587 40592
* 480 1
+ 18212 40594
+ 18152 40595
+ 18163 40421
= 40597 40564
= 40421 1
+ 64 13522
+ 18212 40600
+ 18356 18226
+ 2579 40602
= 40603 1
+ 18212 13522
+ 64 40605
+ 2579 18226
+ 18356 40607
= 40608 35897
spec 37979 13522 37980
refl 40606
law 40611
subst 40609 40605 40546 40610 40612
+ 2579 35897
= 40614 40462
spec 38155 64 38156
spec 40615 13522 40616
subst 40604 40606 40547 40613 40617
= 40421 37168
= 40420 1
* 20979 1
* 11406 5
= 40622 1
+ 59 981
+ 69 1358
= 40625 1
+ 64 981
+ 18356 1358
= 40628 35897
refl 40627
law 40630
subst 40629 981 13522 18236 40631
= 40625 18829
refl 40624
law 40634
subst 40633 59 64 37224 40635
subst 40626 40627 40600 40632 40636
spec 40521 1 40527
subst 40623 40624 40600 40637 40638
= 40420 64
refl 40594
law 40641
subst 40640 480 20979 40539 40642
subst 40620 40621 40600 40639 40643
refl 40595
law 40645
subst 40619 40594 40600 40644 40646
subst 40599 40601 40547 40618 40647
refl 40596
law 40649
subst 40598 40595 40547 40648 40650
+ 1 40421
= 40422 40652
+ 2595 40595
refl 40654
law 40655
subst 40653 2595 18152 40484 40656
subst 40430 40596 40548 40651 40657
subst 40430 40548 40433 40593 40658
subst 40430 40433 40434 40545 40659
subst 40424 118 17 40429 40660
subst 40414 480 132 40419 40661
mp 40410 40411 40662
intro 40663
mp 40407 3027 40664
intro 40665
gen 40666
mp 121 3027 40667
intro 40668
dne 40669
mp 40402 3027 40670
intro 40671
gen 40672
mp 136 3027 40673
intro 40674
dne 40675
intro 40676
intro 40677
gen 40678
gen 40679
gen 40680
gen 40681
mp 163 40397 40682
intro 40683
+ 2548 1
= 40685 138
imp 40686 89
all 40687
imp 40688 89
+ 11685 1
= 40690 2548
imp 40691 89
all 40692
imp 40693 89
+ 2548 8
= 40695 138
spec 40692 8 3027
+ 11685 18
= 40698 16937
= 40698 21237
= 40698 1
+ 5 11681
+ 1 40702
+ 480 118
+ 18695 11818
= 1 40705
= 40705 1
+ 20979 16937
+ 11406 20972
= 40709 1
+ 1 11681
+ 5 40711
spec 32 11681 35533
+ 369 16937
+ 5 40714
+ 517 20972
+ 17 40716
= 40717 25
= 40716 1
+ 1 2548
+ 5 11685
= 40721 8
refl 40720
law 40723
subst 40722 2548 11681 11690 40724
spec 11671 1 11672
spec 11607 117 40726
subst 40719 40720 40711 40725 40727
refl 40715
law 40729
subst 40718 40714 40711 40728 40730
+ 11406 1
+ 17 4536
= 40732 40733
spec 35190 369 35191
spec 40734 16937 40735
subst 40710 40715 40712 40731 40736
subst 40710 40712 40703 40713 40737
+ 20979 118
+ 11406 11818
= 40740 40732
refl 40739
law 40742
subst 40741 118 16937 40029 40743
+ 1 11818
= 40705 40745
refl 40704
law 40747
subst 40746 480 20979 40539 40748
subst 40707 40739 40708 40744 40749
subst 40707 40708 40703 40738 40750
subst 40706 40704 40703 40751 40748
+ 11681 13
+ 13570 21065
= 40754 1
+ 1 20979
+ 117 40756
+ 5 11406
+ 132 40758
= 40759 1
+ 117 20979
+ 1 40761
+ 132 11406
+ 5 40763
= 40764 8
+ 132 25
= 40766 40350
spec 11952 5 11953
spec 40767 369 40768
refl 40762
law 40770
subst 40765 40761 40702 40769 40771
spec 18809 20979 35670
subst 40760 40762 40703 40772 40773
+ 369 13
+ 117 40775
+ 517 21065
+ 132 40777
= 40778 133
= 40777 1
+ 1 480
+ 5 18695
= 40782 8
refl 40781
law 40784
subst 40783 480 20979 40539 40785
spec 11607 5 40726
subst 40780 40781 40756 40786 40787
refl 40776
law 40789
subst 40779 40775 40756 40788 40790
+ 13570 1
= 40792 11666
spec 11789 369 11790
spec 40793 13 40794
subst 40755 40776 40757 40791 40795
subst 40755 40757 40703 40774 40796
+ 11681 8
+ 13570 18
= 40799 40792
refl 40798
law 40801
subst 40800 8 13 21821 40802
+ 1 18
= 40698 40804
refl 40695
law 40806
subst 40805 2548 11681 11690 40807
subst 40701 40798 40753 40803 40808
subst 40701 40753 40703 40797 40809
subst 40701 40703 40704 40752 40810
subst 40700 118 17 40429 40811
subst 40699 480 132 40419 40812
mp 40696 40697 40813
intro 40814
mp 40694 3027 40815
intro 40816
gen 40817
mp 121 3027 40818
intro 40819
dne 40820
mp 40689 3027 40821
intro 40822
gen 40823
mp 136 3027 40824
intro 40825
dne 40826
intro 40827
intro 40828
gen 40829
gen 40830
gen 40831
gen 40832
mp 150 40684 40833
intro 40834
= 11820 17
spec 31613 8 3027
+ 369 18
= 40838 1
= 40838 13
= 1 3797
subst 40841 11818 117 3027 33148
subst 2167 117 11818 40842 6674
+ 1 20972
+ 3797 5
= 1 40845
= 40845 1
+ 16718 5
= 40848 1
+ 5 11872
spec 32 132 35533
+ 17 480
= 40852 25
spec 13039 1 13040
refl 18808
law 40855
subst 40853 133 11872 40854 40856
+ 17 3470
= 21111 40858
spec 35190 132 35191
spec 40859 1 40860
subst 40849 18808 40850 40857 40861
subst 40849 40850 40844 40851 40862
= 40845 13
spec 13039 5 13040
refl 11819
law 40866
subst 40864 11818 20972 40865 40867
subst 40847 40371 40844 40863 40868
subst 40846 11819 40844 40869 40867
+ 132 13
+ 369 21065
= 40872 1
+ 5 3797
= 40874 8
refl 40745
law 40876
subst 40875 11818 20972 40865 40877
spec 11608 1 11609
spec 11951 5 40879
subst 40873 40745 40844 40878 40880
= 40838 3470
refl 11820
law 40883
subst 40882 8 13 21821 40884
subst 40839 40871 40844 40881 40885
subst 40839 40844 11819 40870 40886
subst 40840 11818 117 40843 40887
subst 40839 118 17 40429 40888
mp 40836 40837 40889
intro 40890
mp 31615 3027 40891
intro 40892
gen 40893
mp 121 3027 40894
intro 40895
dne 40896
mp 21152 3027 40897
intro 40898
gen 40899
mp 121 3027 40900
intro 40901
dne 40902
intro 40903
intro 40904
gen 40905
gen 40906
gen 40907
mp 131 40835 40908
intro 40909
= 3909 1
spec 111 0 3027
= 21345 1
subst 40913 5 1 3027 21454
mp 40911 40912 40914
intro 40915
intro 40916
gen 40917
gen 40918
mp 116 40910 40919
intro 40920
= 3901 198
spec 105 51 3027
= 1 6
subst 40924 198 221 3923 40175
subst 3906 221 198 40925 3903
mp 40922 40923 40926
intro 40927
gen 40928
mp 108 40921 40929
intro 40930
spec 100 1 3027
mp 3 40932 31346
intro 40933
gen 40934
mp 103 40931 40935
intro 40936
= 3907 1
spec 95 0 3027
mp 40938 40939 3913
intro 40940
gen 40941
mp 98 40937 40942
intro 40943
* 1 0
= 40945 0
spec 90 0 3027
mul0 1
law 40948
mp 40946 40947 40949
intro 40950
gen 40951
mp 93 40944 40952
intro 40953
* 69 198
* 5 198
* 17 40956
= 40955 40957
imp 84 40958
all 40959
* 59 0
* 5 40945
= 40961 40962
ind 84
* 69 0
= 40965 1
= 17924 70
= 1 17932
refl 40945
law 40969
subst 40968 40945 0 40949 40970
refl 17932
law 40972
subst 40967 0 40945 40971 40973
= 1 17924
mul0 5
law 40976
subst 40975 17932 0 40977 40973
subst 4700 17932 40962 40974 40978
mul0 59
law 40980
subst 40966 0 40962 40979 40981
mp 40963 40964 40982
* 353 6
= 40984 1
+ 82 69
* 353 5
+ 40987 353
= 40988 1
+ 83 69
+ 38403 353
= 40991 1
+ 59 5
* 17 40993
+ 69 17
* 117 40995
= 40996 243
* 17 6
= 1 40998
mulS 5 1
law 41000
refl 40956
law 41002
subst 40999 40956 40993 41001 41003
refl 40994
law 41005
subst 40997 40993 40956 41004 41006
= 1 40996
* 117 1187
+ 38403 243
= 41009 41010
spec 18315 59 18316
spec 41011 5 41012
subst 41008 40994 40990 41013 41006
subst 40992 40994 40957 41007 41014
= 40988 37510
refl 40986
law 41017
subst 41016 82 83 3027 41018
subst 40989 40990 40957 41015 41019
mulS 69 1
law 41021
subst 40985 40986 40957 41020 41022
intro 41023
gen 41024
mp 40960 40983 41025
gen 41026
gen 41027
mp 87 40954 41028
intro 41029
* 2364 5
= 41031 1
* 1 18
* 5 2364
= 41034 1
+ 18210 64
+ 18212 18356
= 41037 1
+ 70 64
+ 153 18356
= 41040 22172
spec 66 1 3027
spec 65 5 41042
refl 41039
law 41044
subst 41041 64 59 41043 41045
+ 1 18356
= 41037 41047
spec 65 17 41042
refl 41036
law 41050
subst 41048 18210 70 41049 41051
subst 41038 41039 77 41046 41052
* 5 118
+ 18212 59
= 41054 41055
spec 73 17 35330
spec 41056 5 41057
subst 41035 41036 77 41053 41058
* 2364 1
* 1 2364
= 41060 41061
spec 66 18 3027
spec 41062 1 41063
subst 41032 41033 77 41059 41064
gen 41065
gen 41066
gen 41067
mp 81 41030 41068
intro 41069
* 17 40199
* 17 198
+ 69 41072
= 41071 41073
imp 72 41074
all 41075
* 5 3907
+ 59 17932
= 41077 41078
ind 72
* 17 3909
= 41081 1
= 69 1
+ 59 0
+ 69 0
= 41085 1187
refl 41084
law 41087
subst 41086 0 17932 40978 41088
= 1 41085
add0 59
law 41091
subst 41090 41084 59 41092 41088
subst 41083 41084 41078 41089 41093
= 41081 70
refl 41077
law 41096
subst 41095 3907 1 3913 41097
subst 41082 59 41078 41094 41098
mp 41079 41080 41099
* 117 40213
= 41101 1
* 17 9
s 18
* 117 41104
= 41105 1
+ 68 17
* 117 18
+ 41108 117
= 41109 1
+ 71 17
+ 353 153
+ 41112 117
= 41113 1
+ 70 17
+ 69 41115
+ 153 117
+ 353 41117
= 41118 1270
* 117 6
= 1 41120
mulS 17 1
law 41122
refl 41072
law 41124
subst 41121 41072 41115 41123 41125
refl 41116
law 41127
subst 41119 41115 41072 41126 41128
+ 41112 1
+ 353 22172
= 41130 41131
+ 31401 1
+ 1301 8
= 41133 41134
all 41135
spec 23 69 3027
spec 41136 70 41137
spec 41132 17 41138
subst 41114 41116 41073 41129 41139
= 41109 16937
refl 41107
law 41142
subst 41141 68 71 3027 41143
subst 41110 41111 41073 41140 41144
mulS 17 8
law 41146
subst 41106 41107 41073 41145 41147
= 41101 243
addS 5 1
law 41150
refl 41071
law 41152
subst 41149 40199 9 41151 41153
subst 41102 41103 41073 41148 41154
intro 41155
gen 41156
mp 41076 41100 41157
gen 41158
gen 41159
mp 75 41070 41160
intro 41161
= 40956 39255
imp 65 41163
all 41164
= 40945 48
ind 65
= 17932 1
= 1 31349
spec 49 1 3027
refl 48
law 41171
subst 41169 48 0 41170 41172
subst 41168 0 48 41173 40949
mp 41166 41167 41174
= 40998 1
= 40995 1
+ 64 5
* 6 17
= 1 41179
spec 62 1 3027
spec 61 5 41181
refl 39255
law 41183
subst 41180 39255 41178 41182 41184
= 40995 42
refl 40993
law 41187
subst 41186 59 64 3027 41188
subst 41177 41178 39255 41185 41189
subst 41176 40993 39255 41190 41001
intro 41191
gen 41192
mp 41165 41175 41193
gen 41194
mp 67 41162 41195
intro 41196
* 6 198
+ 40956 198
= 41198 41199
imp 61 41200
all 41201
+ 40945 0
= 39366 41203
ind 61
= 39370 1
+ 17932 0
= 1 41207
add0 40945
law 41209
refl 41203
law 41211
subst 41208 41203 40945 41210 41212
subst 4700 40945 41203 41213 40971
subst 41206 0 41203 41214 39374
mp 41204 41205 41215
* 173 6
= 41217 1
+ 31640 173
= 41219 1
+ 60 6
+ 69 5
+ 41222 173
= 41223 1
+ 60 5
s 41225
+ 41222 17
s 41227
= 41228 1
+ 40993 1
s 41230
+ 40995 5
s 41232
= 41233 1
+ 40993 198
+ 40995 6
= 41236 40201
refl 41235
law 41238
subst 41237 40993 40956 41004 41239
= 1 41236
addS 40993 1
law 41242
subst 41241 41235 41231 41243 41239
subst 41234 41235 41199 41240 41244
= 41228 198
+ 41222 1
+ 1187 5
= 41247 41248
+ 450 1
+ 1270 5
= 41250 41251
all 41252
spec 29 59 3027
spec 41253 1 41254
spec 41249 5 41255
refl 41226
law 41257
subst 41246 41225 41230 41256 41258
subst 41229 41231 41199 41245 41259
addS 60 5
law 41261
subst 41224 41226 41199 41260 41262
= 41219 40205
subst 41264 58 60 3027 39498
subst 41220 41221 41199 41263 41265
mulS 6 1
law 41267
subst 41218 39496 41199 41266 41268
intro 41269
gen 41270
mp 41202 41216 41271
gen 41272
mp 63 41197 41273
intro 41274
* 51 198
= 41276 198
imp 56 41277
all 41278
* 51 0
= 41280 0
ind 56
mul0 51
law 41283
mp 41281 41282 41284
* 51 6
= 41286 1
+ 55 51
+ 780 51
= 41289 1
+ 55 0
s 41291
+ 780 0
s 41293
= 41294 1
s 55
= 781 198
refl 41296
law 41298
subst 41297 55 1 3027 41299
= 41294 198
add0 55
law 41302
refl 41292
law 41304
subst 41301 41291 55 41303 41305
subst 41295 41296 198 41300 41306
addS 55 0
law 41308
subst 41290 41292 198 41307 41309
mulS 51 1
law 41311
subst 41287 41288 198 41310 41312
intro 41313
gen 41314
mp 41279 41285 41315
mp 57 41275 41316
intro 41317
= 35276 1
+ 40945 1
+ 17932 5
= 41321 1
= 41321 13
refl 41320
law 41324
subst 41323 40945 0 40949 41325
subst 41322 2 1 31346 41326
mulS 1 0
law 41328
subst 41319 41320 1 41327 41329
gen 41330
mp 54 41318 41331
intro 41332
* 0 198
= 41334 0
imp 49 41335
all 41336
* 0 0
= 41338 0
ind 49
mul0 0
law 41341
mp 41339 41340 41342
* 0 6
= 41344 1
+ 48 0
+ 31349 0
= 41347 1
add0 48
law 41349
subst 41348 48 0 3027 41350
mulS 0 1
law 41352
subst 41345 41346 0 41351 41353
intro 41354
gen 41355
mp 41337 41343 41356
mp 50 41333 41357
intro 41358
= 118 25
imp 41360 4238
= 133 8
imp 41362 8481
all 41363
spec 40 17 3027
spec 41364 5 41365
spec 41361 1 41366
= 2391 1
spec 14 5 3902
subst 41368 13 8 41369 3027
subst 21334 42 8 41370 20645
mp 36 41367 41371
intro 41372
gen 41373
gen 41374
gen 41375
mp 47 41359 41376
intro 41377
+ 17 198
= 41379 40199
imp 41380 37
imp 38 41381
all 41382
= 3909 3907
imp 41384 109
ind 38
subst 40913 3907 1 3913 3027
subst 1317 3909 1 41387 21457
intro 41388
mp 41385 41386 41389
= 40247 9
inj 25 8
law 41392
+ 117 6
= 41394 1
subst 41395 40199 9 41151 3027
= 1 41394
addS 17 1
law 41398
refl 41379
law 41400
subst 41397 41379 40247 41399 41401
subst 40249 41379 9 41396 41402
mp 41391 41393 41403
mp 36 3027 41404
intro 41405
intro 41406
gen 41407
mp 41383 41390 41408
gen 41409
gen 41410
mp 41 41378 41411
intro 41412
+ 117 18
= 41414 1
+ 2364 5
= 41416 1
+ 21065 1
= 2381 35924
spec 35190 17 35191
spec 41419 1 41420
= 41416 13
refl 19
law 41423
subst 41422 18 21065 21071 41424
subst 41417 41418 31 41421 41425
= 1 41416
+ 2364 1
= 41428 35923
spec 11822 5 11823
spec 41429 1 41430
subst 41427 19 20 41431 41424
subst 41415 19 31 41426 41432
gen 41433
gen 41434
gen 41435
mp 35 41413 41436
intro 41437
+ 17 13
+ 140 17
= 1 41440
spec 11822 1 11823
spec 35189 5 41442
refl 26
law 41444
subst 41441 26 41439 41443 41445
= 41414 118
refl 20
law 41448
subst 41447 8 13 21821 41449
subst 41415 41439 26 41446 41450
subst 41417 20 26 41451 41431
gen 41452
gen 41453
gen 41454
mp 30 41438 41455
intro 41456
+ 18 198
+ 17 40199
= 41458 41459
imp 21 41460
all 41461
+ 8 0
+ 5 3907
= 41463 41464
ind 21
+ 18 0
= 41467 1
= 18 25
= 1 3909
refl 3907
law 41471
subst 41470 3907 1 3913 41472
subst 41469 1 3907 41473 21459
add0 8
law 41475
subst 41468 8 41464 41474 41476
mp 41465 41466 41477
+ 2364 6
= 41479 1
s 19
s 41416
= 41482 1
s 20
s 41414
= 41485 1
+ 17 9
+ 117 41104
= 41488 118
= 1 40213
subst 41490 40199 9 41151 40225
refl 41487
law 41492
subst 41489 9 40199 41491 41493
= 1 41488
addS 17 8
law 41496
subst 41495 41487 41484 41497 41493
subst 41486 41487 41459 41494 41498
= 41482 198
refl 41481
law 41501
subst 41500 19 20 3027 41502
subst 41483 41484 41459 41499 41503
addS 18 1
law 41505
subst 41480 41481 41459 41504 41506
intro 41507
gen 41508
mp 41462 41478 41509
gen 41510
gen 41511
mp 24 41457 41512
intro 41513
= 40199 37689
imp 14 41515
all 41516
= 3907 2
ind 14
= 1 21856
refl 2
law 41521
subst 41520 2 1 31346 41522
subst 40911 1 2 41523 3913
mp 41518 41519 41524
= 41104 1
s 13
= 1 37692
spec 11 1 3027
spec 10 5 41529
subst 41528 37689 41527 41530 37740
= 41104 198
refl 9
law 41533
subst 41532 8 13 3027 41534
subst 41526 41527 37689 41531 41535
subst 40214 9 37689 41536 41151
intro 41537
gen 41538
mp 41517 41525 41539
gen 41540
mp 16 41514 41541
intro 41542
+ 6 198
s 40199
= 41544 41545
imp 10 41546
all 41547
+ 198 0
= 41549 3908
ind 10
+ 6 0
= 41552 1
subst 40153 1 3907 41473 40175
add0 198
law 41555
subst 41553 198 3908 41554 41556
mp 41550 41551 41557
+ 173 6
= 41559 1
s 7
s 37695
= 41562 1
s 9
s 41104
= 41565 198
refl 41564
law 41567
subst 41566 9 40199 41491 41568
= 41562 198
refl 41561
law 41571
subst 41570 7 9 3027 41572
subst 41563 41564 41545 41569 41573
addS 6 1
law 41575
subst 41560 41561 41545 41574 41576
intro 41577
gen 41578
mp 41548 41558 41579
gen 41580
mp 12 41543 41581
intro 41582
+ 0 198
= 41584 198
imp 3 41585
all 41586
= 32488 0
ind 3
mp 41588 41589 32490
+ 0 6
= 41591 1
s 2
s 21856
= 41594 198
refl 41593
law 41596
subst 41595 2 1 3027 41597
addS 0 1
law 41599
subst 41592 41593 198 41598 41600
intro 41601
gen 41602
mp 41587 41590 41603
mp 4 41583 41604"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 2
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 5
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 7
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 13
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 4
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 5
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 1
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 1
theorem result17 : part17.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part17.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 2 result10
    (link Peanis.Theory.pa target part10.rest 5 result11
    (link Peanis.Theory.pa target part11.rest 7 result12
    (link Peanis.Theory.pa target part12.rest 13 result13
    (link Peanis.Theory.pa target part13.rest 4 result14
    (link Peanis.Theory.pa target part14.rest 5 result15
    (link Peanis.Theory.pa target part15.rest 1 result16
    (link Peanis.Theory.pa target part16.rest 1 result17 bodyOk))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n7) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n7) * n4))) → False)) → False) → (((∀ n12 : Nat, ((n3 = ((n12 * (Nat.succ ((Nat.succ n7) * n4))) + n8)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n7) * n6))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) → False)) → False) → (((∀ n12 : Nat, ((n3 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n0) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, ((((((Nat.succ (Nat.succ 0)) * n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9)) + (n0 * n12)) = (n10 + (n0 * n13))) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, ((((n8 + ((Nat.succ (Nat.succ 0)) * n9)) + (n0 * n12)) = (n11 + (n0 * n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n2) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)))) → ((∀ n2 : Nat, (((n1 + n2) = (n0 * n0)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n7) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n7) * n4)))) ∧ (∃ n12 : Nat, (n3 = ((n12 * (Nat.succ ((Nat.succ n7) * n4))) + n8)))) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n7) * n6))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n4)))) ∧ (∃ n12 : Nat, (n3 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) ∧ (∃ n12 : Nat, (((Nat.succ n11) + n12) = n0))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((((Nat.succ (Nat.succ 0)) * n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9)) + (n0 * n12)) = (n10 + (n0 * n13))))) ∧ (∃ n12 : Nat, (∃ n13 : Nat, (((n8 + ((Nat.succ (Nat.succ 0)) * n9)) + (n0 * n12)) = (n11 + (n0 * n13))))))))))))))))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n2) * n4))) + (Nat.succ 0))))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + 0)))))))))))) → False)))) → (∃ n2 : Nat, ((n1 + n2) = (n0 * n0))))))) :=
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
