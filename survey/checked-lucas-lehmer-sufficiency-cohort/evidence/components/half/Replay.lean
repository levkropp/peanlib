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
v n5
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n6
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
s 2
+ 27 3
= 28 5
imp 29 7
all 30
imp 31 7
* 5 3
v n4
= 33 34
imp 35 7
all 36
imp 37 7
= 4 34
imp 39 7
all 40
imp 41 7
v n2
+ 2 43
v n3
= 44 45
imp 42 46
+ 34 3
= 48 2
imp 49 7
all 50
imp 51 7
= 43 0
imp 52 53
imp 54 7
imp 47 55
imp 56 7
* 1 11
s 58
= 4 59
imp 60 7
all 61
imp 62 7
* 3 59
+ 64 1
= 43 65
imp 66 7
all 67
imp 68 7
imp 69 7
imp 63 70
imp 71 7
s 43
+ 73 3
= 74 13
imp 75 7
all 76
imp 77 7
s 11
+ 79 3
* 73 45
s 81
= 80 82
imp 83 7
all 84
imp 85 7
* 3 82
+ 87 11
= 34 88
imp 89 7
all 90
imp 91 7
imp 92 7
imp 86 93
imp 94 7
* 11 2
s 96
+ 97 3
s 73
* 99 45
s 100
= 98 101
imp 102 7
all 103
imp 104 7
* 3 101
+ 106 96
= 34 107
imp 108 7
all 109
imp 110 7
imp 111 7
imp 105 112
imp 113 7
imp 95 114
imp 78 115
all 116
all 117
s 45
+ 119 3
s 34
* 121 11
s 122
= 120 123
imp 124 7
all 125
imp 126 7
* 3 123
+ 128 45
= 43 129
imp 130 7
all 131
imp 132 7
imp 133 7
imp 127 134
imp 135 7
imp 136 7
imp 118 137
imp 138 7
imp 139 7
imp 72 140
imp 141 7
imp 142 7
all 143
imp 144 7
imp 145 7
all 146
imp 147 7
= 13 0
s 27
= 43 150
imp 149 151
+ 1 3
v n7
= 153 154
imp 155 7
all 156
imp 157 7
= 120 154
imp 159 7
all 160
imp 161 7
* 154 3
+ 163 45
= 164 150
imp 165 7
all 166
imp 167 7
imp 168 7
imp 162 169
imp 170 7
imp 158 171
imp 172 7
imp 152 173
imp 174 7
= 120 59
imp 176 7
all 177
imp 178 7
+ 64 45
= 43 180
imp 181 7
all 182
imp 183 7
imp 184 7
imp 179 185
imp 186 7
= 74 154
imp 188 7
all 189
imp 190 7
v n9
= 192 0
* 11 11
v n8
+ 194 195
= 3 196
imp 193 197
v n10
= 153 199
imp 200 7
all 201
imp 202 7
= 80 199
imp 204 7
all 205
imp 206 7
* 199 3
+ 208 11
* 43 43
+ 210 192
= 209 211
imp 212 7
all 213
imp 214 7
imp 215 7
imp 207 216
imp 217 7
imp 203 218
imp 219 7
imp 198 220
imp 221 7
s 119
* 223 34
s 224
= 80 225
imp 226 7
all 227
imp 228 7
* 3 225
+ 230 11
= 5 231
imp 232 7
all 233
imp 234 7
imp 235 7
imp 229 236
imp 237 7
imp 238 7
imp 222 239
imp 240 7
imp 241 7
all 242
imp 243 7
imp 95 244
imp 191 245
all 246
all 247
s 5
* 249 11
s 250
= 153 251
imp 252 7
all 253
imp 254 7
* 3 251
+ 256 0
= 43 257
imp 258 7
all 259
imp 260 7
imp 261 7
imp 255 262
imp 263 7
imp 264 7
imp 248 265
imp 266 7
imp 267 7
imp 187 268
imp 269 7
imp 270 7
imp 175 271
imp 272 7
imp 273 7
all 274
imp 275 7
imp 276 7
all 277
imp 278 7
imp 279 7
all 280
imp 281 7
* 1 45
s 283
= 4 284
imp 285 7
all 286
imp 287 7
* 3 284
+ 289 1
= 34 290
imp 291 7
all 292
imp 293 7
imp 294 7
imp 288 295
imp 296 7
= 153 59
imp 298 7
all 299
imp 300 7
+ 64 0
= 43 302
imp 303 7
all 304
imp 305 7
imp 306 7
imp 301 307
imp 308 7
+ 249 3
* 150 199
= 310 311
imp 312 7
all 313
imp 314 7
+ 121 3
* 249 195
s 317
= 316 318
imp 319 7
all 320
imp 321 7
* 3 318
+ 323 34
= 192 324
imp 325 7
all 326
imp 327 7
imp 328 7
imp 322 329
imp 330 7
* 249 13
s 332
= 120 333
imp 334 7
all 335
imp 336 7
* 3 333
+ 338 45
= 154 339
imp 340 7
all 341
imp 342 7
imp 343 7
imp 337 344
imp 345 7
s 249
* 347 195
s 348
= 74 349
imp 350 7
all 351
imp 352 7
* 3 349
+ 354 43
= 192 355
imp 356 7
all 357
imp 358 7
imp 359 7
imp 353 360
imp 361 7
* 347 13
s 363
= 80 364
imp 365 7
all 366
imp 367 7
* 3 364
+ 369 11
= 154 370
imp 371 7
all 372
imp 373 7
imp 374 7
imp 368 375
imp 376 7
v n14
= 74 378
imp 379 7
all 380
imp 381 7
= 80 378
imp 383 7
all 384
imp 385 7
imp 386 7
imp 382 387
imp 388 7
* 2 5
* 27 34
+ 390 391
v n15
* 393 11
+ 392 394
* 393 3
+ 45 396
= 395 397
imp 398 7
all 399
imp 400 7
imp 401 7
all 402
imp 403 7
* 2 34
+ 5 405
+ 406 394
+ 43 396
= 407 408
imp 409 7
all 410
imp 411 7
imp 412 7
all 413
imp 414 7
imp 415 7
imp 404 416
imp 417 7
imp 418 7
imp 389 419
imp 420 7
imp 377 421
imp 362 422
imp 346 423
imp 331 424
imp 315 425
all 426
all 427
all 428
all 429
all 430
* 150 5
s 432
* 433 45
s 434
= 4 435
imp 436 7
all 437
imp 438 7
* 3 435
+ 440 1
= 34 441
imp 442 7
all 443
imp 444 7
imp 445 7
imp 439 446
imp 447 7
* 433 11
s 449
= 153 450
imp 451 7
all 452
imp 453 7
* 3 450
+ 455 0
= 43 456
imp 457 7
all 458
imp 459 7
imp 460 7
imp 454 461
imp 462 7
imp 463 7
imp 448 464
imp 465 7
imp 466 7
imp 431 467
imp 468 7
imp 469 7
imp 309 470
imp 471 7
imp 472 7
imp 297 473
imp 474 7
imp 475 7
all 476
imp 477 7
imp 478 7
all 479
imp 480 7
imp 481 7
all 482
imp 483 7
imp 484 7
all 485
imp 486 7
* 2 199
= 310 488
imp 489 7
all 490
imp 491 7
imp 492 425
all 493
all 494
all 495
all 496
all 497
s 390
* 499 45
s 500
= 4 501
imp 502 7
all 503
imp 504 7
* 3 501
+ 506 1
= 34 507
imp 508 7
all 509
imp 510 7
imp 511 7
imp 505 512
imp 513 7
* 499 11
s 515
= 153 516
imp 517 7
all 518
imp 519 7
* 3 516
+ 521 0
= 43 522
imp 523 7
all 524
imp 525 7
imp 526 7
imp 520 527
imp 528 7
imp 529 7
imp 514 530
imp 531 7
imp 532 7
imp 498 533
imp 534 7
imp 535 7
imp 309 536
imp 537 7
imp 538 7
imp 297 539
imp 540 7
imp 541 7
all 542
imp 543 7
imp 544 7
all 545
imp 546 7
imp 547 7
all 548
imp 549 7
imp 550 7
all 551
imp 552 7
imp 553 7
imp 554 7
imp 487 555
imp 556 7
imp 282 557
imp 148 558
imp 57 559
imp 42 560
imp 38 561
imp 32 562
imp 26 563
all 564
all 565
all 566
all 567
all 568"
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
= 246 5
imp 247 89
all 248
imp 249 89
imp 250 212
all 251
s 51
+ 253 1
* 51 127
s 255
= 254 256
imp 257 89
all 258
imp 259 89
* 1 256
+ 261 51
= 142 262
imp 263 89
all 264
imp 265 89
imp 266 89
imp 260 267
imp 268 89
* 51 5
s 270
= 246 271
imp 272 89
all 273
imp 274 89
* 1 271
+ 276 0
= 17 277
imp 278 89
all 279
imp 280 89
imp 281 89
imp 275 282
imp 283 89
v n5
s 285
+ 286 1
= 287 0
imp 288 89
all 289
imp 290 89
s 142
+ 292 1
v n8
* 286 294
s 295
= 293 296
imp 297 89
all 298
imp 299 89
v n9
* 1 296
+ 302 142
= 301 303
imp 304 89
all 305
imp 306 89
imp 307 89
imp 300 308
imp 309 89
s 127
+ 311 1
v n6
* 286 313
s 314
= 312 315
imp 316 89
all 317
imp 318 89
v n7
* 1 315
+ 321 127
= 320 322
imp 323 89
all 324
imp 325 89
imp 326 89
imp 319 327
imp 328 89
s 286
* 330 294
s 331
= 184 332
imp 333 89
all 334
imp 335 89
* 1 332
+ 337 17
= 301 338
imp 339 89
all 340
imp 341 89
imp 342 89
imp 336 343
imp 344 89
* 330 313
s 346
= 7 347
imp 348 89
all 349
imp 350 89
* 1 347
+ 352 5
= 320 353
imp 354 89
all 355
imp 356 89
imp 357 89
imp 351 358
imp 359 89
v n10
= 184 361
imp 362 89
all 363
imp 364 89
= 7 361
imp 366 89
all 367
imp 368 89
imp 369 89
imp 365 370
imp 371 89
* 253 285
s 253
* 374 142
+ 373 375
v n11
* 377 5
+ 376 378
* 377 1
+ 127 380
= 379 381
imp 382 89
all 383
imp 384 89
imp 385 89
all 386
imp 387 89
* 253 142
+ 285 389
+ 390 378
+ 17 380
= 391 392
imp 393 89
all 394
imp 395 89
imp 396 89
all 397
imp 398 89
imp 399 89
imp 388 400
imp 401 89
imp 402 89
imp 372 403
imp 404 89
imp 360 405
imp 345 406
imp 329 407
imp 310 408
imp 291 409
all 410
all 411
all 412
all 413
all 414
imp 284 89
imp 269 416
imp 417 89
imp 418 89
imp 415 419
imp 420 89
imp 421 89
imp 284 422
imp 423 89
imp 424 89
imp 269 425
imp 426 89
imp 427 89
all 428
imp 429 89
imp 430 89
all 431
imp 432 89
imp 433 89
all 434
imp 435 89
imp 436 89
all 437
imp 438 89
all 439
= 246 6
imp 441 89
all 442
imp 443 89
all 444
= 7 311
imp 446 89
all 447
imp 448 89
* 311 1
+ 450 5
= 451 17
imp 452 89
all 453
imp 454 89
imp 455 89
imp 449 456
imp 457 89
imp 458 89
all 459
imp 460 89
all 461
all 462
= 7 127
imp 464 89
all 465
imp 466 89
+ 69 1
= 468 127
imp 469 89
imp 467 470
imp 471 89
imp 472 89
all 473
imp 474 89
imp 475 89
all 476
imp 477 89
imp 250 478
all 479
all 480
= 17 0
= 1 127
imp 482 483
= 246 127
imp 485 89
all 486
imp 487 89
* 127 1
+ 489 5
= 490 142
imp 491 89
all 492
imp 493 89
imp 494 89
imp 467 495
imp 496 89
imp 488 497
imp 498 89
imp 484 499
imp 500 89
imp 472 501
all 502
all 503
all 504
all 505
= 5 0
= 1 17
imp 507 508
= 246 17
imp 510 89
all 511
imp 512 89
= 7 17
imp 514 89
all 515
imp 516 89
+ 70 5
= 518 127
imp 519 89
all 520
imp 521 89
imp 522 89
imp 517 523
imp 524 89
imp 513 525
imp 526 89
imp 509 527
imp 528 89
imp 529 89
all 530
imp 531 89
all 532
all 533
* 142 5
+ 127 535
* 142 1
+ 17 537
= 536 538
imp 539 89
all 540
imp 541 89
imp 542 89
all 543
imp 544 89
+ 17 535
+ 127 537
= 546 547
imp 548 89
all 549
imp 550 89
imp 551 89
all 552
imp 553 89
imp 545 554
all 555
all 556
all 557
imp 482 507
= 7 142
imp 560 89
all 561
imp 562 89
* 127 17
+ 564 1
= 565 142
imp 566 89
imp 563 567
imp 568 89
imp 569 89
all 570
imp 571 89
imp 488 572
imp 573 89
imp 559 574
imp 575 89
imp 472 576
all 577
all 578
all 579
all 580
imp 507 206
imp 513 475
imp 583 89
imp 582 584
imp 585 89
imp 586 89
all 587
imp 588 89
all 589
all 590
imp 215 517
all 592
all 593
= 293 286
imp 595 89
all 596
imp 597 89
* 292 5
+ 599 127
= 600 285
* 292 1
+ 602 17
= 603 285
imp 604 219
imp 601 605
imp 598 606
all 607
all 608
all 609
all 610
all 611
all 612
= 312 285
imp 614 89
all 615
imp 616 89
* 142 127
+ 618 17
= 619 285
imp 620 89
imp 617 621
imp 622 89
= 7 285
imp 624 89
all 625
imp 626 89
+ 535 1
= 628 285
imp 629 89
imp 627 630
imp 631 89
= 127 5
= 17 1
imp 634 89
imp 633 635
imp 636 89
imp 632 637
imp 623 638
all 639
all 640
all 641
all 642
all 643
all 644
imp 501 472
imp 576 646
imp 488 647
all 648
all 649
all 650
all 651
imp 501 469
imp 576 653
all 654
all 655
all 656
all 657
+ 17 163
+ 142 489
= 659 660
imp 661 89
all 662
imp 663 89
imp 664 89
all 665
imp 666 89
imp 529 667
all 668
all 669
all 670
= 184 285
imp 672 89
all 673
imp 674 89
imp 627 89
imp 675 676
imp 677 89
* 313 5
+ 376 679
* 313 1
+ 127 681
= 680 682
imp 683 89
all 684
imp 685 89
imp 686 89
all 687
imp 688 89
+ 390 679
+ 17 681
= 690 691
imp 692 89
all 693
imp 694 89
imp 695 89
all 696
imp 697 89
imp 698 89
imp 689 699
imp 700 89
imp 701 89
imp 678 702
imp 703 89
imp 704 89
all 705
imp 706 89
imp 707 89
all 708
imp 709 89
imp 488 710
all 711
all 712
all 713
= 246 69
imp 715 89
all 716
imp 717 89
imp 250 718
imp 513 719
all 720
all 721
= 489 17
imp 723 89
all 724
imp 725 89
= 489 69
imp 727 89
all 728
imp 729 89
imp 726 730
all 731
all 732
all 733
imp 188 123
all 735
all 736
= 25 69
imp 738 89
all 739
imp 740 89
imp 250 741
all 742
all 743
= 8 127
imp 745 89
all 746
imp 747 89
= 59 17
imp 749 89
all 750
imp 751 89
imp 748 752
imp 250 753
all 754
imp 136 89
imp 755 756
imp 757 89
imp 758 89
imp 250 759
imp 760 89
imp 761 89
all 762
imp 763 89
all 764
all 765
* 183 127
s 767
= 7 768
imp 769 89
all 770
imp 771 89
* 768 1
+ 773 5
= 774 142
imp 775 89
all 776
imp 777 89
imp 778 89
imp 772 779
imp 780 89
* 1 768
+ 782 5
= 142 783
imp 784 89
all 785
imp 786 89
imp 787 89
imp 772 788
imp 789 89
imp 781 790
all 791
all 792
all 793
all 794
imp 790 89
all 796
imp 797 89
all 798
all 799
all 800
* 5 5
* 5 802
s 803
= 58 804
imp 805 89
all 806
imp 807 89
imp 250 808
all 809
* 564 59
* 163 70
= 811 812
all 813
all 814
all 815
all 816
= 246 142
imp 818 89
all 819
imp 820 89
= 8 142
imp 822 89
all 823
imp 824 89
= 59 285
imp 826 89
all 827
imp 828 89
imp 825 829
imp 250 830
all 831
= 25 127
imp 833 89
all 834
imp 835 89
* 183 285
s 837
* 838 5
* 311 285
s 840
* 841 1
s 842
= 839 843
imp 844 89
all 845
imp 846 89
imp 847 89
all 848
imp 849 89
imp 517 850
imp 836 851
imp 832 852
imp 821 853
all 854
all 855
all 856
all 857
s 70
* 5 859
+ 860 1
* 17 861
s 862
s 69
* 864 859
= 863 865
all 866
all 867
all 868
= 59 127
imp 870 89
all 871
imp 872 89
imp 219 873
imp 250 874
all 875
* 6 142
s 877
* 878 1
* 311 142
s 880
* 881 17
s 882
= 879 883
imp 884 89
all 885
imp 886 89
imp 467 887
all 888
imp 889 89
all 890
imp 891 89
imp 876 892
imp 513 893
all 894
all 895
s 450
+ 564 5
* 897 898
+ 17 899
* 1 898
+ 901 17
* 902 311
+ 903 5
= 900 904
all 905
all 906
all 907
all 908
= 184 881
imp 910 89
all 911
imp 912 89
* 1 881
+ 914 17
= 285 915
imp 916 89
all 917
imp 918 89
imp 919 89
imp 913 920
imp 921 89
* 881 1
= 923 5
imp 924 89
all 925
imp 926 89
+ 285 5
= 928 915
imp 929 89
all 930
imp 931 89
imp 932 89
imp 913 933
imp 934 89
imp 927 935
imp 922 936
all 937
all 938
all 939
all 940
all 941
= 59 142
imp 943 89
all 944
imp 945 89
imp 748 946
imp 250 947
all 948
= 5 915
imp 950 89
all 951
imp 952 89
imp 953 89
imp 913 954
imp 955 89
* 183 313
s 957
= 7 958
imp 959 89
all 960
imp 961 89
* 1 958
+ 963 5
= 320 964
imp 965 89
all 966
imp 967 89
imp 968 89
imp 962 969
imp 970 89
= 127 964
imp 972 89
all 973
imp 974 89
imp 975 89
imp 962 976
imp 977 89
imp 971 978
imp 675 979
all 980
all 981
imp 982 89
imp 956 983
imp 984 89
imp 985 89
all 986
imp 987 89
imp 748 988
imp 949 989
imp 488 990
all 991
all 992
all 993
all 994
imp 790 825
all 996
all 997
all 998
all 999
= 184 311
imp 1001 89
all 1002
imp 1003 89
+ 450 17
= 1005 142
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
imp 1004 1010
imp 1011 89
= 451 142
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
imp 449 1017
imp 1018 89
imp 1019 119
imp 1012 1020
all 1021
all 1022
all 1023
all 1024
imp 790 781
all 1026
all 1027
all 1028
all 1029
= 7 881
imp 1031 89
all 1032
imp 1033 89
+ 914 5
= 285 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
imp 1034 1040
imp 1041 89
imp 1042 119
imp 922 1043
all 1044
all 1045
all 1046
all 1047
all 1048
= 143 5
imp 1050 89
all 1051
imp 1052 89
* 183 142
s 1054
= 7 1055
imp 1056 89
all 1057
imp 1058 89
* 1 1055
+ 1060 5
= 127 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1059 1066
imp 1067 89
imp 971 1068
imp 675 1069
all 1070
all 1071
imp 1072 89
all 1073
imp 1074 89
imp 1053 1075
imp 755 1076
imp 250 1077
all 1078
all 1079
all 1080
all 1081
s 599
= 312 1083
imp 1084 89
all 1085
imp 1086 89
* 1 1083
+ 1088 127
= 17 1089
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
imp 1087 1094
imp 1095 89
= 184 313
imp 1097 89
all 1098
imp 1099 89
* 183 320
s 1101
= 7 1102
imp 1103 89
all 1104
imp 1105 89
* 1 1102
+ 1107 5
= 294 1108
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
imp 1106 1113
imp 1114 89
imp 1115 790
imp 1100 1116
all 1117
all 1118
imp 1119 89
imp 1096 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
all 1126
imp 1127 89
all 1128
all 1129
all 1130
all 1131
* 183 294
s 1133
= 7 1134
imp 1135 89
all 1136
imp 1137 89
* 1 1134
+ 1139 5
= 301 1140
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
imp 1138 1145
imp 1146 89
imp 1147 971
imp 675 1148
all 1149
all 1150
= 184 127
imp 1152 89
all 1153
imp 1154 89
= 285 1061
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
imp 1059 1160
imp 1161 89
imp 1162 971
imp 1155 1163
imp 1151 1164
all 1165
all 1166
all 1167
all 1168
all 1169
all 1170
all 1171
v n14
= 287 1173
imp 1174 89
all 1175
imp 1176 89
v n15
= 184 1178
imp 1179 89
all 1180
imp 1181 89
= 7 1178
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
imp 1182 1187
imp 1188 89
v n16
* 1190 5
+ 376 1191
* 1190 1
+ 127 1193
= 1192 1194
imp 1195 89
all 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
+ 390 1191
+ 17 1193
= 1202 1203
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
imp 1201 1211
imp 1212 89
imp 1213 89
imp 1189 1214
imp 1215 89
imp 360 1216
imp 345 1217
imp 329 1218
imp 310 1219
imp 1177 1220
all 1221
all 1222
all 1223
all 1224
all 1225
s 294
+ 1227 1
s 301
* 1229 127
s 1230
= 1228 1231
imp 1232 89
all 1233
imp 1234 89
* 1 1231
+ 1236 294
= 142 1237
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
imp 1235 1242
imp 1243 89
s 320
+ 1245 1
* 1229 5
s 1247
= 1246 1248
imp 1249 89
all 1250
imp 1251 89
* 1 1248
+ 1253 320
= 17 1254
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
imp 1252 1259
imp 1260 89
imp 1261 89
imp 1244 1262
imp 1263 89
imp 1264 89
imp 1226 1265
imp 1266 89
imp 1267 89
imp 284 1268
imp 1269 89
imp 1270 89
imp 269 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
all 1283
imp 1284 89
= 7 313
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
imp 1100 1290
imp 1291 89
* 320 5
+ 376 1293
* 320 1
+ 127 1295
= 1294 1296
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
+ 390 1293
+ 17 1295
= 1304 1305
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
imp 1303 1313
imp 1314 89
s 1173
= 287 1316
imp 1317 89
all 1318
imp 1319 89
imp 1320 1220
all 1321
all 1322
all 1323
all 1324
all 1325
s 313
+ 1327 1
s 1229
* 1329 127
s 1330
= 1328 1331
imp 1332 89
all 1333
imp 1334 89
* 1 1331
+ 1336 313
= 142 1337
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 1335 1342
imp 1343 89
* 1329 5
s 1345
= 287 1346
imp 1347 89
all 1348
imp 1349 89
* 1 1346
+ 1351 285
= 17 1352
imp 1353 89
all 1354
imp 1355 89
imp 1356 89
imp 1350 1357
imp 1358 89
imp 1359 89
imp 1344 1360
imp 1361 89
imp 1362 89
imp 1326 1363
imp 1364 89
imp 1365 89
imp 284 1366
imp 1367 89
imp 1368 89
imp 269 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
all 1381
imp 1382 89
imp 1315 1383
imp 1292 1384
imp 1285 1385
all 1386
all 1387
all 1388
all 1389
all 1390
all 1391
v n12
= 287 1393
imp 1394 89
all 1395
imp 1396 89
v n13
= 184 1398
imp 1399 89
all 1400
imp 1401 89
= 7 1398
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
imp 1402 1407
imp 1408 89
* 1173 5
+ 376 1410
* 1173 1
+ 127 1412
= 1411 1413
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
+ 390 1410
+ 17 1412
= 1421 1422
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
imp 1420 1430
imp 1431 89
imp 1432 89
imp 1409 1433
imp 1434 89
imp 360 1435
imp 345 1436
imp 329 1437
imp 310 1438
imp 1397 1439
all 1440
all 1441
all 1442
all 1443
all 1444
* 1245 127
s 1446
= 1328 1447
imp 1448 89
all 1449
imp 1450 89
* 1 1447
+ 1452 313
= 142 1453
imp 1454 89
all 1455
imp 1456 89
imp 1457 89
imp 1451 1458
imp 1459 89
* 1245 5
s 1461
= 287 1462
imp 1463 89
all 1464
imp 1465 89
* 1 1462
+ 1467 285
= 17 1468
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
imp 1466 1473
imp 1474 89
imp 1475 89
imp 1460 1476
imp 1477 89
imp 1478 89
imp 1445 1479
imp 1480 89
imp 1481 89
imp 284 1482
imp 1483 89
imp 1484 89
imp 269 1485
imp 1486 89
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
all 1505
imp 250 1506
all 1507
= 70 5
imp 1509 89
all 1510
imp 1511 89
imp 207 123
imp 1512 1513
all 1514
all 1515
imp 231 89
all 1517
imp 1518 89
imp 1519 206
all 1520
= 489 18
imp 1522 89
all 1523
imp 1524 89
= 489 5
imp 1526 89
all 1527
imp 1528 89
imp 1525 1529
imp 726 1530
all 1531
all 1532
all 1533
imp 1525 726
imp 1529 1535
all 1536
all 1537
all 1538
+ 0 489
= 659 1540
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
imp 1547 1512
all 1548
all 1549
+ 17 142
* 285 5
+ 1551 1552
+ 17 127
* 285 1
+ 1554 1555
= 1553 1556
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
+ 142 1552
+ 127 1555
= 1564 1565
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 1563 1572
all 1573
all 1574
all 1575
all 1576
imp 1572 1563
all 1578
all 1579
all 1580
all 1581
imp 1512 1547
all 1583
all 1584
+ 127 17
+ 1586 537
= 536 1587
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 1594 1529
imp 1529 1594
imp 1596 89
imp 1595 1597
imp 1598 89
all 1599
all 1600
all 1601
+ 1554 1
= 1603 5
imp 1604 89
all 1605
imp 1606 89
imp 201 1607
imp 545 1608
all 1609
all 1610
all 1611
+ 5 127
= 184 1613
imp 1614 89
all 1615
imp 1616 89
imp 1617 123
imp 545 1618
all 1619
all 1620
all 1621
imp 467 119
imp 1155 1623
imp 545 1624
all 1625
all 1626
all 1627
imp 752 752
imp 102 1629
all 1630
imp 1631 89
imp 92 1632
imp 1633 89
imp 1634 89
imp 102 1635
imp 1636 89
all 1637
imp 873 752
imp 946 1639
all 1640
imp 1641 89
imp 752 1642
imp 1643 89
imp 1644 89
imp 873 1645
imp 1646 89
imp 946 752
imp 873 1648
all 1649
imp 1650 89
imp 873 1651
imp 1652 89
imp 1653 89
imp 752 1654
imp 1655 89
imp 1647 1656
all 1657
all 1658
all 1659
+ 127 1552
+ 17 1555
= 1661 1662
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
= 1564 1662
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
imp 1669 1676
imp 1572 1677
all 1678
all 1679
all 1680
all 1681
= 537 127
imp 1683 89
all 1684
imp 1685 89
imp 545 1669
imp 1686 1687
all 1688
all 1689
all 1690
all 1691
imp 829 752
imp 946 1693
all 1694
imp 1695 89
imp 946 1696
imp 1697 89
imp 1698 89
imp 873 1699
imp 1700 89
imp 873 1693
all 1702
imp 1703 89
imp 946 1704
imp 1705 89
imp 1706 89
imp 752 1707
imp 1708 89
imp 1701 1709
imp 1572 1710
all 1711
all 1712
all 1713
all 1714
= 127 0
= 5 17
imp 1716 1717
= 184 142
imp 1719 89
all 1720
imp 1721 89
+ 537 17
= 1723 127
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
imp 1722 1728
imp 1729 89
imp 821 1730
imp 1731 89
imp 1718 1732
imp 1733 89
imp 829 1648
all 1735
imp 1736 89
imp 873 1737
imp 1738 89
imp 1739 89
imp 946 1740
imp 1741 89
imp 1709 1742
imp 1734 1743
all 1744
all 1745
all 1746
all 1747
imp 1647 89
all 1749
imp 1750 89
imp 836 1751
all 1752
all 1753
all 1754
all 1751
all 1756
imp 1512 1529
imp 726 1758
all 1759
all 1760
all 1761
* 564 1
= 1763 163
imp 1764 89
all 1765
imp 1766 89
imp 1512 1767
all 1768
all 1769
all 1770
imp 482 89
imp 1767 1512
imp 1772 1773
all 1774
all 1775
all 1776
= 489 285
imp 1778 89
all 1779
imp 1780 89
= 489 142
imp 1782 89
all 1783
imp 1784 89
= 59 313
imp 1786 89
all 1787
imp 1788 89
imp 829 946
imp 1789 1790
all 1791
imp 1792 89
imp 1785 1793
imp 1794 89
imp 1795 89
imp 1781 1796
imp 1797 89
* 17 285
= 59 1799
imp 1800 89
all 1801
imp 1802 89
* 17 142
= 59 1804
imp 1805 89
all 1806
imp 1807 89
* 17 127
= 59 1809
imp 1810 89
all 1811
imp 1812 89
imp 1808 1813
imp 1803 1814
imp 1798 1815
all 1816
all 1817
all 1818
all 1819
all 1820
imp 119 1512
all 1822
all 1823
= 1 51
imp 752 1825
imp 873 1826
all 1827
= 55 17
imp 1829 89
all 1830
imp 1831 89
= 59 51
imp 1833 89
all 1834
imp 1835 89
imp 752 1836
imp 873 1837
all 1838
imp 1839 89
imp 97 1840
imp 1841 89
imp 1842 89
imp 1832 1843
imp 1844 89
imp 1828 1845
all 1846
all 1847
imp 873 1825
imp 752 1849
all 1850
= 59 564
imp 1852 89
all 1853
imp 1854 89
imp 1855 873
imp 873 1855
imp 1857 89
imp 1856 1858
imp 1859 89
imp 1851 1860
all 1861
all 1862
all 1863
= 254 17
imp 1865 89
all 1866
imp 1867 89
imp 1825 89
imp 1869 508
imp 873 1870
all 1871
imp 1872 89
imp 1868 1873
imp 1874 89
imp 1512 89
imp 1828 1876
imp 1876 1828
imp 1878 89
imp 1877 1879
imp 1880 89
imp 1875 1881
all 1882
all 1883
= 285 0
s 374
= 17 1886
imp 1885 1887
= 246 313
imp 1889 89
all 1890
imp 1891 89
= 312 313
imp 1893 89
all 1894
imp 1895 89
+ 681 127
= 1897 1886
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
imp 1896 1902
imp 1903 89
imp 1892 1904
imp 1905 89
imp 1888 1906
imp 1907 89
= 312 271
imp 1909 89
all 1910
imp 1911 89
+ 276 127
= 17 1913
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
imp 1912 1918
imp 1919 89
= 184 0
imp 1921 89
all 1922
imp 1923 89
= 294 0
+ 802 320
= 1 1926
imp 1925 1927
= 246 301
imp 1929 89
all 1930
imp 1931 89
= 7 301
imp 1933 89
all 1934
imp 1935 89
* 301 1
+ 1937 5
* 17 17
+ 1939 294
= 1938 1940
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
imp 1936 1945
imp 1946 89
imp 1932 1947
imp 1948 89
imp 1928 1949
imp 1950 89
s 311
* 1952 142
s 1953
= 7 1954
imp 1955 89
all 1956
imp 1957 89
* 1 1954
+ 1959 5
= 285 1960
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
imp 1958 1965
imp 1966 89
imp 1967 89
imp 1951 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
imp 790 1973
imp 1924 1974
all 1975
all 1976
= 293 271
imp 1978 89
all 1979
imp 1980 89
+ 276 142
= 17 1982
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
imp 1981 1987
imp 1988 89
imp 1989 89
imp 1977 1990
imp 1991 89
imp 1992 89
imp 1920 1993
imp 1994 89
imp 1995 89
imp 1908 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
= 1 1886
imp 482 2008
= 490 1886
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
imp 467 2014
imp 2015 89
imp 488 2016
imp 2017 89
imp 2009 2018
imp 2019 89
imp 2007 2020
all 2021
all 2022
all 2023
+ 161 1552
+ 564 1555
= 2025 2026
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 1572 2033
all 2034
all 2035
all 2036
all 2037
+ 1804 1552
+ 1809 1555
= 2039 2040
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 1572 2047
all 2048
all 2049
all 2050
all 2051
+ 285 679
+ 142 681
= 2053 2054
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
+ 127 679
= 2062 691
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
* 285 127
+ 2070 679
+ 161 681
= 2071 2072
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 2069 2079
imp 2061 2080
all 2081
all 2082
all 2083
all 2084
all 2085
+ 17 489
= 659 2087
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
all 2094
all 2095
s 1393
= 287 2097
imp 2098 89
all 2099
imp 2100 89
imp 2101 1439
all 2102
all 2103
all 2104
all 2105
all 2106
s 1245
* 2108 127
s 2109
= 1328 2110
imp 2111 89
all 2112
imp 2113 89
* 1 2110
+ 2115 313
= 142 2116
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
imp 2114 2121
imp 2122 89
* 2108 5
s 2124
= 287 2125
imp 2126 89
all 2127
imp 2128 89
* 1 2125
+ 2130 285
= 17 2131
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
imp 2129 2136
imp 2137 89
imp 2138 89
imp 2123 2139
imp 2140 89
imp 2141 89
imp 2107 2142
imp 2143 89
imp 2144 89
imp 284 2145
imp 2146 89
imp 2147 89
imp 269 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
= 1328 1231
imp 2163 89
all 2164
imp 2165 89
+ 1236 313
= 142 2167
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
imp 2166 2172
imp 2173 89
= 287 1248
imp 2175 89
all 2176
imp 2177 89
+ 1253 285
= 17 2179
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
imp 2178 2184
imp 2185 89
imp 2186 89
imp 2174 2187
imp 2188 89
imp 2189 89
imp 1226 2190
imp 2191 89
imp 2192 89
imp 284 2193
imp 2194 89
imp 2195 89
imp 269 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
= 293 313
imp 2211 89
all 2212
imp 2213 89
imp 1896 89
imp 2214 2215
imp 2216 89
* 253 127
* 374 17
+ 2218 2219
+ 2220 1293
+ 285 1295
= 2221 2222
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
* 253 17
+ 127 2230
+ 2231 1293
+ 142 1295
= 2232 2233
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
imp 2229 2241
imp 2242 89
imp 2243 89
imp 2217 2244
imp 2245 89
imp 2246 89
imp 2210 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2162 2255
all 2256
all 2257
all 2258
all 2259
= 184 1393
imp 2261 89
all 2262
imp 2263 89
= 7 1393
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
imp 2264 2269
imp 2270 89
* 1398 5
+ 376 2272
* 1398 1
+ 127 2274
= 2273 2275
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
+ 390 2272
+ 17 2274
= 2283 2284
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
imp 2282 2292
imp 2293 89
imp 2294 89
imp 2271 2295
imp 2296 89
imp 360 2297
imp 345 2298
imp 329 2299
imp 310 2300
imp 291 2301
all 2302
all 2303
all 2304
all 2305
all 2306
= 1328 256
imp 2308 89
all 2309
imp 2310 89
+ 261 313
= 142 2312
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
imp 2311 2317
imp 2318 89
= 287 271
imp 2320 89
all 2321
imp 2322 89
+ 276 285
= 17 2324
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
imp 2323 2329
imp 2330 89
imp 2331 89
imp 2319 2332
imp 2333 89
imp 2334 89
imp 2307 2335
imp 2336 89
imp 2337 89
imp 284 2338
imp 2339 89
imp 2340 89
imp 269 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
= 5 51
imp 2356 207
imp 2357 89
imp 2355 2358
all 2359
all 2360
all 2361
= 293 320
imp 2363 89
all 2364
imp 2365 89
= 312 320
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
imp 2366 2371
imp 2372 89
= 184 320
imp 2374 89
all 2375
imp 2376 89
= 7 320
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
imp 2377 2382
imp 2383 89
* 253 320
* 374 313
+ 2385 2386
* 294 5
+ 2387 2388
* 294 1
+ 285 2390
= 2389 2391
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
* 253 313
+ 320 2399
+ 2400 2388
+ 142 2390
= 2401 2402
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
imp 2398 2410
imp 2411 89
+ 127 2390
= 2389 2413
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
+ 17 2390
= 2401 2421
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
imp 2420 2429
imp 2430 89
imp 2431 637
imp 2412 2432
imp 2384 2433
imp 2373 2434
all 2435
all 2436
all 2437
all 2438
all 2439
all 2440
all 2441
imp 2210 637
imp 1285 2443
all 2444
all 2445
all 2446
all 2447
all 2448
all 2449
imp 1315 89
imp 1292 2451
imp 2452 89
imp 1383 2453
imp 1285 2454
all 2455
all 2456
all 2457
all 2458
all 2459
all 2460
= 254 271
imp 2462 89
all 2463
imp 2464 89
+ 276 51
= 17 2466
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
imp 2465 2471
imp 2472 89
* 5 313
s 2474
+ 2475 1
s 183
* 2477 127
s 2478
= 2476 2479
imp 2480 89
all 2481
imp 2482 89
* 1 2479
+ 2484 2474
= 142 2485
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
imp 2483 2490
imp 2491 89
imp 790 2492
imp 1924 2493
all 2494
all 2495
imp 1920 89
imp 2496 2497
imp 2498 89
imp 2499 89
imp 2473 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 2508 1825
all 2509
all 2510
= 184 1327
imp 2512 89
all 2513
imp 2514 89
* 5 320
s 2516
+ 2517 1
= 2518 2479
imp 2519 89
all 2520
imp 2521 89
+ 2484 2516
= 142 2523
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
imp 2522 2528
imp 2529 89
imp 790 2530
imp 2515 2531
all 2532
all 2533
s 292
* 2535 5
s 2536
= 312 2537
imp 2538 89
all 2539
imp 2540 89
* 1 2537
+ 2542 127
= 17 2543
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
imp 2541 2548
imp 2549 89
imp 2550 89
imp 2534 2551
imp 2552 89
imp 2553 89
imp 2473 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
* 5 294
s 2563
+ 2564 1
= 2565 2479
imp 2566 89
all 2567
imp 2568 89
+ 2484 2563
= 142 2570
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
imp 2569 2575
imp 2576 89
imp 790 2577
imp 2377 2578
all 2579
all 2580
* 286 5
s 2582
= 312 2583
imp 2584 89
all 2585
imp 2586 89
* 1 2583
+ 2588 127
= 17 2589
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
imp 2587 2594
imp 2595 89
imp 2596 89
imp 2581 2597
imp 2598 89
imp 2599 89
imp 2473 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
* 1 127
= 5 2609
imp 2610 89
imp 2608 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2562 2616
all 2617
all 2618
all 2619
= 313 0
imp 2621 1887
= 246 320
imp 2623 89
all 2624
imp 2625 89
+ 1295 127
= 2627 1886
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
imp 2370 2632
imp 2633 89
imp 2626 2634
imp 2635 89
imp 2622 2636
imp 2637 89
= 184 1245
imp 2639 89
all 2640
imp 2641 89
= 301 0
+ 802 294
= 1 2644
imp 2643 2645
= 246 361
imp 2647 89
all 2648
imp 2649 89
* 361 1
+ 2651 5
+ 1939 301
= 2652 2653
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
imp 369 2658
imp 2659 89
imp 2650 2660
imp 2661 89
imp 2646 2662
imp 2663 89
imp 2664 1968
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
imp 790 2669
imp 2642 2670
all 2671
all 2672
* 330 5
s 2674
= 293 2675
imp 2676 89
all 2677
imp 2678 89
* 1 2675
+ 2680 142
= 17 2681
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
imp 2679 2686
imp 2687 89
imp 2688 89
imp 2673 2689
imp 2690 89
imp 2691 89
imp 1920 2692
imp 2693 89
imp 2694 89
imp 2638 2695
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
= 320 0
imp 2707 1887
= 246 294
imp 2709 89
all 2710
imp 2711 89
= 312 294
imp 2713 89
all 2714
imp 2715 89
+ 2390 127
= 2717 1886
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
imp 2716 2722
imp 2723 89
imp 2712 2724
imp 2725 89
imp 2708 2726
imp 2727 89
= 184 294
imp 2729 89
all 2730
imp 2731 89
= 361 0
+ 802 301
= 1 2734
imp 2733 2735
= 246 377
imp 2737 89
all 2738
imp 2739 89
= 7 377
imp 2741 89
all 2742
imp 2743 89
+ 380 5
+ 1939 361
= 2745 2746
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
imp 2744 2751
imp 2752 89
imp 2740 2753
imp 2754 89
imp 2736 2755
imp 2756 89
imp 2757 1968
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 790 2762
imp 2732 2763
all 2764
all 2765
* 1327 5
s 2767
= 293 2768
imp 2769 89
all 2770
imp 2771 89
* 1 2768
+ 2773 142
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
imp 1920 2785
imp 2786 89
imp 2787 89
imp 2728 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
= 142 0
* 1 1
+ 2801 127
= 5 2802
imp 2800 2803
= 246 285
imp 2805 89
all 2806
imp 2807 89
+ 1555 17
+ 802 142
= 2809 2810
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
imp 675 2815
imp 2816 89
imp 2808 2817
imp 2818 89
imp 2804 2819
imp 2820 89
imp 2821 89
imp 2799 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2706 2827
all 2828
all 2829
all 2830
all 2831
imp 836 216
imp 132 206
imp 2834 89
imp 2833 2835
imp 2836 89
imp 2837 2833
all 2838
all 2839
all 2840
+ 148 1552
+ 1586 1555
= 2842 2843
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 1572 2850
all 2851
all 2852
all 2853
all 2854
+ 285 127
+ 2856 679
+ 148 681
= 2857 2858
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 2069 2865
imp 2061 2866
all 2867
all 2868
all 2869
all 2870
all 2871
= 1555 142
imp 2873 89
all 2874
imp 2875 89
= 254 142
imp 2877 89
all 2878
imp 2879 89
+ 253 17
= 2881 127
imp 2880 2882
= 143 253
imp 2884 89
all 2885
imp 2886 89
imp 2887 482
imp 2888 89
imp 2883 2889
imp 2890 89
+ 802 17
= 1 2892
imp 1716 2893
+ 537 5
+ 1939 127
= 2895 2896
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
imp 563 2901
imp 2902 89
imp 821 2903
imp 2904 89
imp 2894 2905
imp 2906 89
+ 17 253
+ 2908 679
* 127 127
+ 2910 681
= 2909 2911
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2907 2918
imp 2891 2919
imp 2880 2920
imp 2876 2921
all 2922
all 2923
all 2924
all 2925
all 2926
* 285 285
+ 2928 679
* 142 142
* 374 2930
+ 51 2931
+ 2932 681
= 2929 2933
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
+ 2928 2931
+ 2941 679
= 2942 682
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
* 285 142
* 142 285
+ 2950 2951
+ 2952 679
= 2953 691
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
imp 2949 2961
imp 2962 89
+ 2218 253
+ 2964 679
* 373 373
+ 2966 681
= 2965 2967
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2963 2974
imp 2940 2975
all 2976
all 2977
all 2978
all 2979
all 2980
+ 2910 679
* 374 1939
+ 51 2983
+ 2984 681
= 2982 2985
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
imp 701 2992
imp 2940 2993
all 2994
all 2995
all 2996
all 2997
all 2998
+ 2910 1552
+ 2984 1555
= 3000 3001
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 1499 3008
all 3009
all 3010
all 3011
all 3012
* 127 51
* 17 0
* 374 3015
+ 3014 3016
+ 3017 535
= 3018 547
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
* 127 0
* 17 51
+ 3026 3027
+ 3028 535
= 3029 538
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
imp 3025 3037
imp 3038 89
all 3039
all 3040
all 3041
* 377 301
* 361 294
* 374 3044
+ 3043 3045
* 1393 5
+ 3046 3047
* 1393 1
+ 285 3049
= 3048 3050
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
* 377 294
* 361 301
+ 3058 3059
+ 3060 3047
+ 142 3049
= 3061 3062
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
imp 3057 3070
imp 3071 89
* 253 301
* 374 294
+ 3073 3074
+ 3075 3047
+ 320 3049
= 3076 3077
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
* 253 294
+ 301 3085
+ 3086 3047
+ 313 3049
= 3087 3088
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
imp 3084 3096
imp 3097 89
+ 376 3047
+ 127 3049
= 3099 3100
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
+ 390 3047
+ 17 3049
= 3108 3109
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
imp 3107 3117
imp 3118 89
* 377 320
* 361 313
* 374 3121
+ 3120 3122
+ 3123 3047
= 3124 3100
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
* 377 313
* 361 320
+ 3132 3133
+ 3134 3047
= 3135 3109
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
imp 3131 3143
imp 3144 89
imp 3119 3145
imp 3098 3146
imp 3072 3147
all 3148
all 3149
all 3150
all 3151
all 3152
all 3153
all 3154
all 3155
all 3156
all 3157
all 3158
v n18
= 184 3160
imp 3161 89
all 3162
imp 3163 89
= 7 3160
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
imp 3164 3169
imp 3170 89
v n19
* 3172 5
+ 376 3173
* 3172 1
+ 127 3175
= 3174 3176
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
+ 390 3173
+ 17 3175
= 3184 3185
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
imp 3183 3193
imp 3194 89
imp 3195 89
imp 3171 3196
imp 3197 89
imp 360 3198
imp 345 3199
imp 329 3200
imp 310 3201
imp 1177 3202
all 3203
all 3204
all 3205
all 3206
all 3207
imp 3208 1265
imp 3209 89
imp 3210 89
imp 284 3211
imp 3212 89
imp 3213 89
imp 269 3214
imp 3215 89
imp 3216 89
all 3217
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
v n17
+ 3229 1173
= 287 3230
imp 3231 89
all 3232
imp 3233 89
imp 3234 3202
all 3235
all 3236
all 3237
all 3238
all 3239
+ 1393 301
s 3241
* 3242 127
s 3243
= 1328 3244
imp 3245 89
all 3246
imp 3247 89
* 1 3244
+ 3249 313
= 142 3250
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
imp 3248 3255
imp 3256 89
* 3242 5
s 3258
= 287 3259
imp 3260 89
all 3261
imp 3262 89
* 1 3259
+ 3264 285
= 17 3265
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
imp 3263 3270
imp 3271 89
imp 3272 89
imp 3257 3273
imp 3274 89
imp 3275 89
imp 3240 3276
imp 3277 89
imp 3278 89
imp 284 3279
imp 3280 89
imp 3281 89
imp 269 3282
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
imp 3293 89
all 3294
imp 3295 89
* 294 285
* 320 142
* 374 3298
+ 3297 3299
* 361 5
+ 3300 3301
+ 127 2651
= 3302 3303
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
* 294 142
* 320 285
+ 3311 3312
+ 3313 3301
+ 17 2651
= 3314 3315
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
imp 3310 3323
imp 3324 89
imp 3296 3325
imp 3228 3326
all 3327
all 3328
all 3329
all 3330
all 3331
imp 1499 3332
all 3333
all 3334
all 3335
all 3336
= 254 127
imp 3338 89
all 3339
imp 3340 89
= 254 5
imp 1868 3342
= 25 253
imp 3344 89
all 3345
imp 3346 89
imp 3347 206
imp 3348 89
imp 3343 3349
imp 3350 89
= 184 301
imp 3352 89
all 3353
imp 3354 89
* 5 253
s 3356
+ 3357 1
= 3358 2479
imp 3359 89
all 3360
imp 3361 89
+ 2484 3356
= 142 3363
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
imp 3362 3368
imp 3369 89
imp 790 3370
imp 3355 3371
all 3372
all 3373
= 1328 1462
imp 3375 89
all 3376
imp 3377 89
+ 1467 313
= 17 3379
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
imp 3378 3384
imp 3385 89
imp 3386 89
imp 3374 3387
imp 3388 89
imp 3389 89
imp 2473 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 2643 1887
= 312 361
imp 3400 89
all 3401
imp 3402 89
+ 2651 127
= 3404 1886
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
imp 3403 3409
imp 3410 89
imp 2650 3411
imp 3412 89
imp 3399 3413
imp 3414 89
= 1393 0
+ 802 377
= 1 3417
imp 3416 3418
= 246 1398
imp 3420 89
all 3421
imp 3422 89
+ 2274 5
+ 1939 1393
= 3424 3425
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
imp 1406 3430
imp 3431 89
imp 3423 3432
imp 3433 89
imp 3419 3434
imp 3435 89
imp 3436 1968
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 790 3441
imp 365 3442
all 3443
all 3444
* 1227 5
s 3446
= 1328 3447
imp 3448 89
all 3449
imp 3450 89
* 1 3447
+ 3452 313
= 17 3453
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
imp 3451 3458
imp 3459 89
imp 3460 89
imp 3445 3461
imp 3462 89
imp 3463 89
imp 1920 3464
imp 3465 89
imp 3466 89
imp 3415 3467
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
= 287 1398
imp 3479 89
all 3480
imp 3481 89
= 184 3229
imp 3483 89
all 3484
imp 3485 89
= 7 3229
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
imp 3486 3491
imp 3492 89
* 3160 5
+ 376 3494
* 3160 1
+ 127 3496
= 3495 3497
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
+ 390 3494
+ 17 3496
= 3505 3506
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
imp 3504 3514
imp 3515 89
imp 3516 89
imp 3493 3517
imp 3518 89
imp 360 3519
imp 345 3520
imp 329 3521
imp 310 3522
imp 3482 3523
all 3524
all 3525
all 3526
all 3527
all 3528
* 1227 127
s 3530
= 1328 3531
imp 3532 89
all 3533
imp 3534 89
* 1 3531
+ 3536 313
= 142 3537
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
imp 3535 3542
imp 3543 89
= 287 3447
imp 3545 89
all 3546
imp 3547 89
+ 3452 285
= 17 3549
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
imp 3548 3554
imp 3555 89
imp 3556 89
imp 3544 3557
imp 3558 89
imp 3559 89
imp 3529 3560
imp 3561 89
imp 3562 89
imp 284 3563
imp 3564 89
imp 3565 89
imp 269 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
* 301 5
+ 142 3581
+ 2218 1937
= 3582 3583
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3580 3590
imp 3478 3591
imp 3398 3592
all 3593
all 3594
all 3595
all 3596
all 3597
imp 3351 3598
imp 1868 3599
imp 726 3600
imp 3341 3601
all 3602
all 3603
all 3604
imp 563 89
imp 1722 3606
imp 3607 89
imp 1499 3608
imp 2880 3609
all 3610
all 3611
all 3612
all 3613
= 285 208
imp 3615 89
all 3616
hyp
spec 251 142 3618
+ 374 1
= 3620 285
imp 3621 89
all 3622
imp 3623 89
= 246 374
imp 3625 89
all 3626
imp 3627 89
= 3620 5
imp 3629 89
all 3630
imp 3631 89
imp 3632 250
imp 3628 3633
imp 123 250
imp 513 3635
all 3636
spec 140 51 3618
spec 3637 374 3638
spec 3634 142 3639
= 2 253
imp 3641 89
all 3642
imp 3643 89
imp 112 444
spec 190 0 3618
spec 3645 253 3646
spec 112 253 3618
mp 3644 3647 3648
mp 3628 3640 3649
mp 3624 3650 3618
mp 2808 3619 3651
* 1886 377
= 287 3653
imp 3654 89
all 3655
imp 3656 89
imp 3657 1220
all 3658
all 3659
all 3660
all 3661
all 3662
* 1886 313
s 3664
* 3665 127
s 3666
= 254 3667
imp 3668 89
all 3669
imp 3670 89
* 1 3667
+ 3672 51
= 142 3673
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
imp 3671 3678
imp 3679 89
* 3665 5
s 3681
= 246 3682
imp 3683 89
all 3684
imp 3685 89
* 1 3682
+ 3687 0
= 17 3688
imp 3689 89
all 3690
imp 3691 89
imp 3692 89
imp 3686 3693
imp 3694 89
imp 3695 89
imp 3680 3696
imp 3697 89
imp 3698 89
imp 3663 3699
imp 3700 89
imp 3701 89
imp 284 3702
imp 3703 89
imp 3704 89
imp 269 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
* 253 377
= 287 3720
imp 3721 89
all 3722
imp 3723 89
imp 3724 1220
all 3725
all 3726
all 3727
all 3728
all 3729
s 2399
* 3731 127
s 3732
= 254 3733
imp 3734 89
all 3735
imp 3736 89
* 1 3733
+ 3738 51
= 142 3739
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
imp 3737 3744
imp 3745 89
* 3731 5
s 3747
= 246 3748
imp 3749 89
all 3750
imp 3751 89
* 1 3748
+ 3753 0
= 17 3754
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 3752 3759
imp 3760 89
imp 3761 89
imp 3746 3762
imp 3763 89
imp 3764 89
imp 3730 3765
imp 3766 89
imp 3767 89
imp 284 3768
imp 3769 89
imp 3770 89
imp 269 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
imp 3786 89
imp 3719 3787
imp 3788 89
imp 3580 89
all 3790
imp 3791 89
imp 3792 89
all 3793
imp 1397 3202
all 3795
all 3796
all 3797
all 3798
all 3799
imp 3800 1479
imp 3801 89
imp 3802 89
imp 284 3803
imp 3804 89
imp 3805 89
imp 269 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
spec 1507 285 3618
= 3620 313
imp 3828 89
all 3829
imp 3830 89
spec 3634 285 3639
mp 3628 3832 3649
mp 3831 3833 3618
mp 1892 3827 3834
spec 3826 5 3835
* 1886 1393
= 287 3837
imp 3838 89
all 3839
imp 3840 89
= 184 1190
imp 3842 89
all 3843
imp 3844 89
= 7 1190
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
imp 3845 3850
imp 3851 89
* 3229 5
+ 376 3853
* 3229 1
+ 127 3855
= 3854 3856
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
+ 390 3853
+ 17 3855
= 3864 3865
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
imp 3863 3873
imp 3874 89
imp 3875 89
imp 3852 3876
imp 3877 89
imp 360 3878
imp 345 3879
imp 329 3880
imp 310 3881
imp 3841 3882
all 3883
all 3884
all 3885
all 3886
all 3887
* 1886 320
s 3889
* 3890 127
s 3891
= 254 3892
imp 3893 89
all 3894
imp 3895 89
* 1 3892
+ 3897 51
= 142 3898
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
imp 3896 3903
imp 3904 89
* 3890 5
s 3906
= 246 3907
imp 3908 89
all 3909
imp 3910 89
* 1 3907
+ 3912 0
= 17 3913
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
imp 3911 3918
imp 3919 89
imp 3920 89
imp 3905 3921
imp 3922 89
imp 3923 89
imp 3888 3924
imp 3925 89
imp 3926 89
imp 284 3927
imp 3928 89
imp 3929 89
imp 269 3930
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
imp 3941 89
all 3942
imp 3943 89
* 253 1393
= 287 3945
imp 3946 89
all 3947
imp 3948 89
imp 3949 3882
all 3950
all 3951
all 3952
all 3953
all 3954
s 2385
* 3956 127
s 3957
= 254 3958
imp 3959 89
all 3960
imp 3961 89
* 1 3958
+ 3963 51
= 142 3964
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
imp 3962 3969
imp 3970 89
* 3956 5
s 3972
= 246 3973
imp 3974 89
all 3975
imp 3976 89
* 1 3973
+ 3978 0
= 17 3979
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
imp 3977 3984
imp 3985 89
imp 3986 89
imp 3971 3987
imp 3988 89
imp 3989 89
imp 3955 3990
imp 3991 89
imp 3992 89
imp 284 3993
imp 3994 89
imp 3995 89
imp 269 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
imp 4011 89
imp 3944 4012
imp 4013 89
* 1886 1398
= 287 4015
imp 4016 89
all 4017
imp 4018 89
imp 4019 3523
all 4020
all 4021
all 4022
all 4023
all 4024
* 1886 294
s 4026
* 4027 127
s 4028
= 254 4029
imp 4030 89
all 4031
imp 4032 89
* 1 4029
+ 4034 51
= 142 4035
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
imp 4033 4040
imp 4041 89
* 4027 5
s 4043
= 246 4044
imp 4045 89
all 4046
imp 4047 89
* 1 4044
+ 4049 0
= 17 4050
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
imp 4048 4055
imp 4056 89
imp 4057 89
imp 4042 4058
imp 4059 89
imp 4060 89
imp 4025 4061
imp 4062 89
imp 4063 89
imp 284 4064
imp 4065 89
imp 4066 89
imp 269 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
* 253 1398
= 287 4082
imp 4083 89
all 4084
imp 4085 89
imp 4086 3523
all 4087
all 4088
all 4089
all 4090
all 4091
s 3085
* 4093 127
s 4094
= 254 4095
imp 4096 89
all 4097
imp 4098 89
* 1 4095
+ 4100 51
= 142 4101
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
imp 4099 4106
imp 4107 89
* 4093 5
s 4109
= 246 4110
imp 4111 89
all 4112
imp 4113 89
* 1 4110
+ 4115 0
= 17 4116
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
imp 4114 4121
imp 4122 89
imp 4123 89
imp 4108 4124
imp 4125 89
imp 4126 89
imp 4092 4127
imp 4128 89
imp 4129 89
imp 284 4130
imp 4131 89
imp 4132 89
imp 269 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
imp 4148 89
imp 4081 4149
imp 4150 89
* 253 1178
= 287 4152
imp 4153 89
all 4154
imp 4155 89
= 184 3172
imp 4157 89
all 4158
imp 4159 89
= 7 3172
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
imp 4160 4165
imp 4166 89
v n20
* 4168 5
+ 376 4169
* 4168 1
+ 127 4171
= 4170 4172
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
+ 390 4169
+ 17 4171
= 4180 4181
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
imp 4179 4189
imp 4190 89
imp 4191 89
imp 4167 4192
imp 4193 89
imp 360 4194
imp 345 4195
imp 329 4196
imp 310 4197
imp 4156 4198
all 4199
all 4200
all 4201
all 4202
all 4203
* 253 361
s 4205
* 4206 127
s 4207
= 1328 4208
imp 4209 89
all 4210
imp 4211 89
* 1 4208
+ 4213 313
= 142 4214
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
imp 4212 4219
imp 4220 89
* 4206 5
s 4222
= 287 4223
imp 4224 89
all 4225
imp 4226 89
* 1 4223
+ 4228 285
= 17 4229
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
imp 4227 4234
imp 4235 89
imp 4236 89
imp 4221 4237
imp 4238 89
imp 4239 89
imp 4204 4240
imp 4241 89
imp 4242 89
imp 284 4243
imp 4244 89
imp 4245 89
imp 269 4246
imp 4247 89
imp 4248 89
all 4249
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
imp 4263 89
all 4264
= 184 4168
imp 4266 89
all 4267
imp 4268 89
= 7 4168
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
imp 4269 4274
imp 4275 89
v n21
* 4277 5
+ 376 4278
* 4277 1
+ 127 4280
= 4279 4281
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
+ 390 4278
+ 17 4280
= 4289 4290
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
imp 4288 4298
imp 4299 89
imp 4300 89
imp 4276 4301
imp 4302 89
imp 360 4303
imp 345 4304
imp 329 4305
imp 310 4306
imp 1397 4307
all 4308
all 4309
all 4310
all 4311
all 4312
imp 4313 1479
imp 4314 89
imp 4315 89
imp 284 4316
imp 4317 89
imp 4318 89
imp 269 4319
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
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
spec 1507 320 3618
= 3620 294
imp 4341 89
all 4342
imp 4343 89
spec 3634 320 3639
mp 3628 4345 3649
mp 4344 4346 3618
mp 2712 4340 4347
spec 4339 2218 4348
* 1886 1173
= 287 4350
imp 4351 89
all 4352
imp 4353 89
imp 4354 3202
all 4355
all 4356
all 4357
all 4358
all 4359
* 1886 301
s 4361
* 4362 127
s 4363
= 254 4364
imp 4365 89
all 4366
imp 4367 89
* 1 4364
+ 4369 51
= 142 4370
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
imp 4368 4375
imp 4376 89
* 4362 5
s 4378
= 246 4379
imp 4380 89
all 4381
imp 4382 89
* 1 4379
+ 4384 0
= 17 4385
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
imp 4383 4390
imp 4391 89
imp 4392 89
imp 4377 4393
imp 4394 89
imp 4395 89
imp 4360 4396
imp 4397 89
imp 4398 89
imp 284 4399
imp 4400 89
imp 4401 89
imp 269 4402
imp 4403 89
imp 4404 89
all 4405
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
* 253 1173
= 287 4417
imp 4418 89
all 4419
imp 4420 89
imp 4421 3202
all 4422
all 4423
all 4424
all 4425
all 4426
s 3073
* 4428 127
s 4429
= 254 4430
imp 4431 89
all 4432
imp 4433 89
* 1 4430
+ 4435 51
= 142 4436
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
imp 4434 4441
imp 4442 89
* 4428 5
s 4444
= 246 4445
imp 4446 89
all 4447
imp 4448 89
* 1 4445
+ 4450 0
= 17 4451
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
imp 4449 4456
imp 4457 89
imp 4458 89
imp 4443 4459
imp 4460 89
imp 4461 89
imp 4427 4462
imp 4463 89
imp 4464 89
imp 284 4465
imp 4466 89
imp 4467 89
imp 269 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
imp 4483 89
imp 4416 4484
imp 4485 89
* 1886 1178
= 287 4487
imp 4488 89
all 4489
imp 4490 89
imp 4491 4198
all 4492
all 4493
all 4494
all 4495
all 4496
* 1886 361
s 4498
* 4499 127
s 4500
= 254 4501
imp 4502 89
all 4503
imp 4504 89
* 1 4501
+ 4506 51
= 142 4507
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
imp 4505 4512
imp 4513 89
* 4499 5
s 4515
= 246 4516
imp 4517 89
all 4518
imp 4519 89
* 1 4516
+ 4521 0
= 17 4522
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
imp 4520 4527
imp 4528 89
imp 4529 89
imp 4514 4530
imp 4531 89
imp 4532 89
imp 4497 4533
imp 4534 89
imp 4535 89
imp 284 4536
imp 4537 89
imp 4538 89
imp 269 4539
imp 4540 89
imp 4541 89
all 4542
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
= 254 4208
imp 4554 89
all 4555
imp 4556 89
+ 4213 51
= 142 4558
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
imp 4557 4563
imp 4564 89
= 246 4223
imp 4566 89
all 4567
imp 4568 89
+ 4228 0
= 17 4570
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
imp 4569 4575
imp 4576 89
imp 4577 89
imp 4565 4578
imp 4579 89
imp 4580 89
imp 4204 4581
imp 4582 89
imp 4583 89
imp 284 4584
imp 4585 89
imp 4586 89
imp 269 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
imp 4602 89
imp 4553 4603
imp 4604 89
+ 1229 1
= 4606 4208
imp 4607 89
all 4608
imp 4609 89
+ 4213 301
= 142 4611
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
imp 4610 4616
imp 4617 89
imp 4618 4578
imp 4619 89
imp 4620 89
imp 4204 4621
imp 4622 89
imp 4623 89
imp 284 4624
imp 4625 89
imp 4626 89
imp 269 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
* 1886 3229
= 287 4642
imp 4643 89
all 4644
imp 4645 89
= 184 4277
imp 4647 89
all 4648
imp 4649 89
= 7 4277
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
imp 4650 4655
imp 4656 89
v n22
* 4658 5
+ 376 4659
* 4658 1
+ 127 4661
= 4660 4662
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
+ 390 4659
+ 17 4661
= 4670 4671
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
imp 4669 4679
imp 4680 89
imp 4681 89
imp 4657 4682
imp 4683 89
imp 360 4684
imp 345 4685
imp 329 4686
imp 310 4687
imp 4646 4688
all 4689
all 4690
all 4691
all 4692
all 4693
s 3837
* 4695 127
s 4696
= 1328 4697
imp 4698 89
all 4699
imp 4700 89
* 1 4697
+ 4702 313
= 142 4703
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
imp 4701 4708
imp 4709 89
* 4695 5
s 4711
= 287 4712
imp 4713 89
all 4714
imp 4715 89
* 1 4712
+ 4717 285
= 17 4718
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
imp 4716 4723
imp 4724 89
imp 4725 89
imp 4710 4726
imp 4727 89
imp 4728 89
imp 4694 4729
imp 4730 89
imp 4731 89
imp 284 4732
imp 4733 89
imp 4734 89
imp 269 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
all 4753
= 184 4658
imp 4755 89
all 4756
imp 4757 89
= 7 4658
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
imp 4758 4763
imp 4764 89
v n23
* 4766 5
+ 376 4767
* 4766 1
+ 127 4769
= 4768 4770
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
+ 390 4767
+ 17 4769
= 4778 4779
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
imp 4786 89
imp 4777 4787
imp 4788 89
imp 4789 89
imp 4765 4790
imp 4791 89
imp 360 4792
imp 345 4793
imp 329 4794
imp 310 4795
imp 1397 4796
all 4797
all 4798
all 4799
all 4800
all 4801
imp 4802 1479
imp 4803 89
imp 4804 89
imp 284 4805
imp 4806 89
imp 4807 89
imp 269 4808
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
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
imp 4825 89
all 4826
imp 4827 89
* 1886 285
spec 1507 301 3618
= 3620 361
imp 4831 89
all 4832
imp 4833 89
spec 3634 301 3639
mp 3628 4835 3649
mp 4834 4836 3618
mp 2650 4830 4837
spec 4828 4829 4838
* 1886 1190
= 287 4840
imp 4841 89
all 4842
imp 4843 89
imp 4844 4307
all 4845
all 4846
all 4847
all 4848
all 4849
s 3653
* 4851 127
s 4852
= 254 4853
imp 4854 89
all 4855
imp 4856 89
* 1 4853
+ 4858 51
= 142 4859
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
imp 4857 4864
imp 4865 89
* 4851 5
s 4867
= 246 4868
imp 4869 89
all 4870
imp 4871 89
* 1 4868
+ 4873 0
= 17 4874
imp 4875 89
all 4876
imp 4877 89
imp 4878 89
imp 4872 4879
imp 4880 89
imp 4881 89
imp 4866 4882
imp 4883 89
imp 4884 89
imp 4850 4885
imp 4886 89
imp 4887 89
imp 284 4888
imp 4889 89
imp 4890 89
imp 269 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
= 254 4697
imp 4906 89
all 4907
imp 4908 89
+ 4702 51
= 142 4910
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
imp 4909 4915
imp 4916 89
= 246 4712
imp 4918 89
all 4919
imp 4920 89
+ 4717 0
= 17 4922
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
imp 4921 4927
imp 4928 89
imp 4929 89
imp 4917 4930
imp 4931 89
imp 4932 89
imp 4694 4933
imp 4934 89
imp 4935 89
imp 284 4936
imp 4937 89
imp 4938 89
imp 269 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
* 1886 3160
= 287 4954
imp 4955 89
all 4956
imp 4957 89
imp 4958 4796
all 4959
all 4960
all 4961
all 4962
all 4963
s 4015
* 4965 127
s 4966
= 254 4967
imp 4968 89
all 4969
imp 4970 89
* 1 4967
+ 4972 51
= 142 4973
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
imp 4971 4978
imp 4979 89
* 4965 5
s 4981
= 287 4982
imp 4983 89
all 4984
imp 4985 89
* 1 4982
+ 4987 285
= 17 4988
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
imp 4986 4993
imp 4994 89
imp 4995 89
imp 4980 4996
imp 4997 89
imp 4998 89
imp 4964 4999
imp 5000 89
imp 5001 89
imp 284 5002
imp 5003 89
imp 5004 89
imp 269 5005
imp 5006 89
imp 5007 89
all 5008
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
= 246 1393
imp 5020 89
all 5021
imp 5022 89
+ 17 2272
+ 0 2274
= 5024 5025
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
+ 127 1410
= 5033 1422
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
imp 1406 119
imp 1402 5041
imp 5040 5042
* 1178 5
+ 127 5044
* 1178 1
+ 17 5046
= 5045 5047
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
= 184 1173
imp 5055 89
all 5056
imp 5057 89
= 7 1173
imp 5059 89
all 5060
imp 5061 89
imp 5062 119
imp 5058 5063
imp 5054 5064
all 5065
spec 1627 377 3618
spec 5066 1 5067
spec 5043 0 5068
+ 0 2272
= 5070 2284
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
+ 0 1410
= 5078 1422
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
+ 17 1410
+ 0 1412
= 5086 5087
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
imp 5085 5094
+ 17 5044
+ 127 5046
= 5096 5097
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
imp 5054 5104
all 5105
spec 557 377 3618
spec 5106 0 5107
spec 5095 1 5108
refl 1
law 5110
= 5086 1413
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
* 313 0
* 0 313
+ 5119 5120
* 320 0
* 0 320
+ 5122 5123
= 5124 1
+ 0 0
add0 0
law 5127
+ 0 5120
+ 0 5123
= 5130 2
spec 49 313 3618
refl 5129
law 5133
subst 5131 5120 0 5132 5134
+ 1 5123
= 5124 5136
mul0 313
law 5138
refl 5121
law 5140
subst 5137 5119 0 5139 5141
subst 5125 5129 5126 5135 5142
subst 5125 5126 0 5128 5143
* 294 294
* 0 0
* 374 5146
+ 5145 5147
+ 5148 2272
= 5149 2275
imp 5150 89
all 5151
imp 5152 89
imp 5153 89
all 5154
imp 5155 89
* 294 0
* 0 294
+ 5157 5158
+ 5159 2272
= 5160 2284
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
imp 5156 5168
* 253 3229
+ 5170 5170
= 287 5171
imp 5172 89
all 5173
imp 5174 89
imp 5175 4688
all 5176
all 5177
all 5178
all 5179
all 5180
+ 3945 3945
s 5182
* 5183 127
s 5184
= 1328 5185
imp 5186 89
all 5187
imp 5188 89
* 1 5185
+ 5190 313
= 142 5191
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
imp 5189 5196
imp 5197 89
* 5183 5
s 5199
= 287 5200
imp 5201 89
all 5202
imp 5203 89
* 1 5200
+ 5205 285
= 17 5206
imp 5207 89
all 5208
imp 5209 89
imp 5210 89
imp 5204 5211
imp 5212 89
imp 5213 89
imp 5198 5214
imp 5215 89
imp 5216 89
imp 5181 5217
imp 5218 89
imp 5219 89
imp 284 5220
imp 5221 89
imp 5222 89
imp 269 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
all 5235
imp 5236 89
= 287 5170
imp 5238 89
all 5239
imp 5240 89
imp 5241 4688
all 5242
all 5243
all 5244
all 5245
all 5246
s 377
+ 5248 1
s 3945
* 5250 127
s 5251
= 5249 5252
imp 5253 89
all 5254
imp 5255 89
* 1 5252
+ 5257 377
= 142 5258
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
imp 5256 5263
imp 5264 89
* 5250 5
s 5266
= 246 5267
imp 5268 89
all 5269
imp 5270 89
* 1 5267
+ 5272 0
= 17 5273
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
imp 5271 5278
imp 5279 89
imp 5280 89
imp 5265 5281
imp 5282 89
imp 5283 89
imp 5247 5284
imp 5285 89
imp 5286 89
imp 284 5287
imp 5288 89
imp 5289 89
imp 269 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
all 5302
imp 5303 89
* 253 3160
= 287 5305
imp 5306 89
all 5307
imp 5308 89
imp 5309 4796
all 5310
all 5311
all 5312
all 5313
all 5314
+ 2097 1
s 4082
* 5317 127
s 5318
= 5316 5319
imp 5320 89
all 5321
imp 5322 89
* 1 5319
+ 5324 1393
= 142 5325
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
imp 5323 5330
imp 5331 89
* 5317 5
s 5333
= 246 5334
imp 5335 89
all 5336
imp 5337 89
* 1 5334
+ 5339 0
= 17 5340
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
imp 5338 5345
imp 5346 89
imp 5347 89
imp 5332 5348
imp 5349 89
imp 5350 89
imp 5315 5351
imp 5352 89
imp 5353 89
imp 284 5354
imp 5355 89
imp 5356 89
imp 269 5357
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
all 5369
imp 5370 89
+ 5305 5305
= 287 5372
imp 5373 89
all 5374
imp 5375 89
imp 5376 4796
all 5377
all 5378
all 5379
all 5380
all 5381
+ 4082 4082
s 5383
* 5384 127
s 5385
= 1246 5386
imp 5387 89
all 5388
imp 5389 89
* 1 5386
+ 5391 320
= 142 5392
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
imp 5390 5397
imp 5398 89
* 5384 5
s 5400
= 287 5401
imp 5402 89
all 5403
imp 5404 89
* 1 5401
+ 5406 285
= 17 5407
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
imp 5405 5412
imp 5413 89
imp 5414 89
imp 5399 5415
imp 5416 89
imp 5417 89
imp 5382 5418
imp 5419 89
imp 5420 89
imp 284 5421
imp 5422 89
imp 5423 89
imp 269 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
* 301 301
+ 5439 5147
+ 5440 1410
+ 142 1412
= 5441 5442
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
* 301 0
* 0 301
+ 5450 5451
+ 5452 1410
= 5453 1422
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
imp 5449 5461
imp 5462 89
imp 5438 5463
imp 5371 5464
* 253 3172
= 287 5466
imp 5467 89
all 5468
imp 5469 89
= 184 4766
imp 5471 89
all 5472
imp 5473 89
= 7 4766
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
imp 5474 5479
imp 5480 89
v n24
* 5482 5
+ 376 5483
* 5482 1
+ 127 5485
= 5484 5486
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
all 5491
imp 5492 89
+ 390 5483
+ 17 5485
= 5494 5495
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
imp 5493 5503
imp 5504 89
imp 5505 89
imp 5481 5506
imp 5507 89
imp 360 5508
imp 345 5509
imp 329 5510
imp 310 5511
imp 5470 5512
all 5513
all 5514
all 5515
all 5516
all 5517
s 1398
+ 5519 1
s 4417
* 5521 127
s 5522
= 5520 5523
imp 5524 89
all 5525
imp 5526 89
* 1 5523
+ 5528 1398
= 142 5529
imp 5530 89
all 5531
imp 5532 89
imp 5533 89
imp 5527 5534
imp 5535 89
* 5521 5
s 5537
= 246 5538
imp 5539 89
all 5540
imp 5541 89
* 1 5538
+ 5543 0
= 17 5544
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
imp 5542 5549
imp 5550 89
imp 5551 89
imp 5536 5552
imp 5553 89
imp 5554 89
imp 5518 5555
imp 5556 89
imp 5557 89
imp 284 5558
imp 5559 89
imp 5560 89
imp 269 5561
imp 5562 89
imp 5563 89
all 5564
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
+ 5466 5466
= 287 5576
imp 5577 89
all 5578
imp 5579 89
imp 5580 5512
all 5581
all 5582
all 5583
all 5584
all 5585
+ 4417 4417
s 5587
* 5588 127
s 5589
= 1328 5590
imp 5591 89
all 5592
imp 5593 89
* 1 5590
+ 5595 313
= 142 5596
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
imp 5594 5601
imp 5602 89
* 5588 5
s 5604
= 287 5605
imp 5606 89
all 5607
imp 5608 89
* 1 5605
+ 5610 285
= 17 5611
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
imp 5609 5616
imp 5617 89
imp 5618 89
imp 5603 5619
imp 5620 89
imp 5621 89
imp 5586 5622
imp 5623 89
imp 5624 89
imp 284 5625
imp 5626 89
imp 5627 89
imp 269 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
* 361 361
+ 5643 5147
+ 5644 5044
= 5645 5097
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
* 361 0
* 0 361
+ 5653 5654
+ 5655 5044
= 5656 5047
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
imp 5652 5664
imp 5665 89
imp 5642 5666
imp 5575 5667
all 5668
* 253 4168
= 287 5670
imp 5671 89
all 5672
imp 5673 89
= 184 5482
imp 5675 89
all 5676
imp 5677 89
= 7 5482
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
imp 5678 5683
imp 5684 89
v n25
* 5686 5
+ 376 5687
* 5686 1
+ 127 5689
= 5688 5690
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
+ 390 5687
+ 17 5689
= 5698 5699
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
imp 5697 5707
imp 5708 89
imp 5709 89
imp 5685 5710
imp 5711 89
imp 360 5712
imp 345 5713
imp 329 5714
imp 310 5715
imp 5674 5716
all 5717
all 5718
all 5719
all 5720
all 5721
+ 1316 1
s 4152
* 5724 127
s 5725
= 5723 5726
imp 5727 89
all 5728
imp 5729 89
* 1 5726
+ 5731 1173
= 142 5732
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
imp 5730 5737
imp 5738 89
* 5724 5
s 5740
= 1246 5741
imp 5742 89
all 5743
imp 5744 89
* 1 5741
+ 5746 320
= 17 5747
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
imp 5745 5752
imp 5753 89
imp 5754 89
imp 5739 5755
imp 5756 89
imp 5757 89
imp 5722 5758
imp 5759 89
imp 5760 89
imp 284 5761
imp 5762 89
imp 5763 89
imp 269 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
imp 5775 89
all 5776
imp 5777 89
+ 5670 5670
= 287 5779
imp 5780 89
all 5781
imp 5782 89
imp 5783 5716
all 5784
all 5785
all 5786
all 5787
all 5788
+ 4152 4152
s 5790
* 5791 127
s 5792
= 1328 5793
imp 5794 89
all 5795
imp 5796 89
* 1 5793
+ 5798 313
= 142 5799
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
imp 5797 5804
imp 5805 89
* 5791 5
s 5807
= 287 5808
imp 5809 89
all 5810
imp 5811 89
* 1 5808
+ 5813 285
= 17 5814
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
imp 5812 5819
imp 5820 89
imp 5821 89
imp 5806 5822
imp 5823 89
imp 5824 89
imp 5789 5825
imp 5826 89
imp 5827 89
imp 284 5828
imp 5829 89
imp 5830 89
imp 269 5831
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
imp 5842 89
all 5843
imp 5844 89
* 377 377
* 0 142
* 374 5847
+ 5846 5848
+ 5849 1191
= 5850 1194
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
* 377 142
* 0 377
+ 5858 5859
+ 5860 1191
= 5861 1203
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
imp 5857 5869
imp 5870 89
imp 5845 5871
imp 5778 5872
all 5873
all 5874
* 253 4277
= 287 5876
imp 5877 89
all 5878
imp 5879 89
= 184 5686
imp 5881 89
all 5882
imp 5883 89
= 7 5686
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
imp 5884 5889
imp 5890 89
v n26
* 5892 5
+ 376 5893
* 5892 1
+ 127 5895
= 5894 5896
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
+ 390 5893
+ 17 5895
= 5904 5905
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
imp 5903 5913
imp 5914 89
imp 5915 89
imp 5891 5916
imp 5917 89
imp 360 5918
imp 345 5919
imp 329 5920
imp 310 5921
imp 5880 5922
all 5923
all 5924
all 5925
all 5926
all 5927
* 253 1190
s 5929
* 5930 127
s 5931
= 1228 5932
imp 5933 89
all 5934
imp 5935 89
* 1 5932
+ 5937 294
= 142 5938
imp 5939 89
all 5940
imp 5941 89
imp 5942 89
imp 5936 5943
imp 5944 89
* 5930 5
s 5946
= 1246 5947
imp 5948 89
all 5949
imp 5950 89
* 1 5947
+ 5952 320
= 17 5953
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
imp 5951 5958
imp 5959 89
imp 5960 89
imp 5945 5961
imp 5962 89
imp 5963 89
imp 5928 5964
imp 5965 89
imp 5966 89
imp 284 5967
imp 5968 89
imp 5969 89
imp 269 5970
imp 5971 89
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
all 5976
imp 5977 89
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
all 5982
imp 5983 89
+ 5876 5876
= 287 5985
imp 5986 89
all 5987
imp 5988 89
imp 5989 5922
all 5990
all 5991
all 5992
all 5993
all 5994
+ 5929 5929
s 5996
* 5997 127
s 5998
= 1328 5999
imp 6000 89
all 6001
imp 6002 89
* 1 5999
+ 6004 313
= 142 6005
imp 6006 89
all 6007
imp 6008 89
imp 6009 89
imp 6003 6010
imp 6011 89
* 5997 5
s 6013
= 287 6014
imp 6015 89
all 6016
imp 6017 89
* 1 6014
+ 6019 285
= 17 6020
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
imp 6018 6025
imp 6026 89
imp 6027 89
imp 6012 6028
imp 6029 89
imp 6030 89
imp 5995 6031
imp 6032 89
imp 6033 89
imp 284 6034
imp 6035 89
imp 6036 89
imp 269 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
* 1393 285
+ 6052 5848
+ 6053 3853
= 6054 3856
imp 6055 89
all 6056
imp 6057 89
imp 6058 89
all 6059
imp 6060 89
* 1393 142
* 0 285
+ 6062 6063
+ 6064 3853
= 6065 3865
imp 6066 89
all 6067
imp 6068 89
imp 6069 89
all 6070
imp 6071 89
imp 6072 89
imp 6061 6073
imp 6074 89
imp 6051 6075
imp 5984 6076
all 6077
all 6078
all 6079
= 184 5892
imp 6081 89
all 6082
imp 6083 89
= 7 5892
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
imp 6084 6089
imp 6090 89
v n27
* 6092 5
+ 376 6093
* 6092 1
+ 127 6095
= 6094 6096
imp 6097 89
all 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
+ 390 6093
+ 17 6095
= 6104 6105
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
imp 6103 6113
imp 6114 89
imp 6115 89
imp 6091 6116
imp 6117 89
imp 360 6118
imp 345 6119
imp 329 6120
imp 310 6121
imp 1177 6122
all 6123
all 6124
all 6125
all 6126
all 6127
imp 6128 1265
imp 6129 89
imp 6130 89
imp 284 6131
imp 6132 89
imp 6133 89
imp 269 6134
imp 6135 89
imp 6136 89
all 6137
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
* 253 4658
+ 6149 1173
= 287 6150
imp 6151 89
all 6152
imp 6153 89
imp 6154 6122
all 6155
all 6156
all 6157
all 6158
all 6159
+ 5170 301
s 6161
* 6162 127
s 6163
= 1328 6164
imp 6165 89
all 6166
imp 6167 89
* 1 6164
+ 6169 313
= 142 6170
imp 6171 89
all 6172
imp 6173 89
imp 6174 89
imp 6168 6175
imp 6176 89
* 6162 5
s 6178
= 287 6179
imp 6180 89
all 6181
imp 6182 89
* 1 6179
+ 6184 285
= 17 6185
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
imp 6183 6190
imp 6191 89
imp 6192 89
imp 6177 6193
imp 6194 89
imp 6195 89
imp 6160 6196
imp 6197 89
imp 6198 89
imp 284 6199
imp 6200 89
imp 6201 89
imp 269 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
imp 6210 89
all 6211
imp 6212 89
imp 6213 89
all 6214
imp 6215 89
* 1398 285
+ 6217 5848
+ 6218 3494
= 6219 3497
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
* 1398 142
+ 6227 6063
+ 6228 3494
= 6229 3506
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
imp 6226 6237
imp 6238 89
imp 6216 6239
imp 6148 6240
all 6241
all 6242
all 6243
all 6244
= 287 5334
imp 6246 89
all 6247
imp 6248 89
+ 5339 285
= 17 6250
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
imp 6249 6255
imp 6256 89
imp 6257 89
imp 5332 6258
imp 6259 89
imp 6260 89
imp 5315 6261
imp 6262 89
imp 6263 89
imp 284 6264
imp 6265 89
imp 6266 89
imp 269 6267
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
= 184 6092
imp 6282 89
all 6283
imp 6284 89
= 7 6092
imp 6286 89
all 6287
imp 6288 89
imp 6289 89
imp 6285 6290
imp 6291 89
v n28
* 6293 5
+ 376 6294
* 6293 1
+ 127 6296
= 6295 6297
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
+ 390 6294
+ 17 6296
= 6305 6306
imp 6307 89
all 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
imp 6313 89
imp 6304 6314
imp 6315 89
imp 6316 89
imp 6292 6317
imp 6318 89
imp 360 6319
imp 345 6320
imp 329 6321
imp 310 6322
imp 1177 6323
all 6324
all 6325
all 6326
all 6327
all 6328
imp 6329 1265
imp 6330 89
imp 6331 89
imp 284 6332
imp 6333 89
imp 6334 89
imp 269 6335
imp 6336 89
imp 6337 89
all 6338
imp 6339 89
imp 6340 89
all 6341
imp 6342 89
imp 6343 89
all 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
* 253 4766
+ 6350 1173
= 287 6351
imp 6352 89
all 6353
imp 6354 89
imp 6355 6323
all 6356
all 6357
all 6358
all 6359
all 6360
+ 5305 301
s 6362
* 6363 127
s 6364
= 1328 6365
imp 6366 89
all 6367
imp 6368 89
* 1 6365
+ 6370 313
= 142 6371
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
imp 6369 6376
imp 6377 89
* 6363 5
s 6379
= 287 6380
imp 6381 89
all 6382
imp 6383 89
* 1 6380
+ 6385 285
= 17 6386
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
imp 6384 6391
imp 6392 89
imp 6393 89
imp 6378 6394
imp 6395 89
imp 6396 89
imp 6361 6397
imp 6398 89
imp 6399 89
imp 284 6400
imp 6401 89
imp 6402 89
imp 269 6403
imp 6404 89
imp 6405 89
all 6406
imp 6407 89
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
* 1173 285
+ 6418 3299
+ 6419 3173
= 6420 3176
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
* 1173 142
+ 6428 3312
+ 6429 3173
= 6430 3185
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
imp 6427 6438
imp 6439 89
imp 6417 6440
imp 6349 6441
all 6442
all 6443
all 6444
all 6445
all 6446
imp 6281 6447
= 1328 5523
imp 6449 89
all 6450
imp 6451 89
+ 5528 313
= 142 6453
imp 6454 89
all 6455
imp 6456 89
imp 6457 89
imp 6452 6458
imp 6459 89
= 287 5538
imp 6461 89
all 6462
imp 6463 89
+ 5543 285
= 17 6465
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
imp 6464 6470
imp 6471 89
imp 6472 89
imp 6460 6473
imp 6474 89
imp 6475 89
imp 5518 6476
imp 6477 89
imp 6478 89
imp 284 6479
imp 6480 89
imp 6481 89
imp 269 6482
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
all 6494
imp 6495 89
= 184 6293
imp 6497 89
all 6498
imp 6499 89
= 7 6293
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
imp 6500 6505
imp 6506 89
v n29
* 6508 5
+ 376 6509
* 6508 1
+ 127 6511
= 6510 6512
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
+ 390 6509
+ 17 6511
= 6520 6521
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
imp 6519 6529
imp 6530 89
imp 6531 89
imp 6507 6532
imp 6533 89
imp 360 6534
imp 345 6535
imp 329 6536
imp 310 6537
imp 1177 6538
all 6539
all 6540
all 6541
all 6542
all 6543
imp 6544 1265
imp 6545 89
imp 6546 89
imp 284 6547
imp 6548 89
imp 6549 89
imp 269 6550
imp 6551 89
imp 6552 89
all 6553
imp 6554 89
imp 6555 89
all 6556
imp 6557 89
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
all 6562
imp 6563 89
* 253 5482
+ 6565 1173
= 287 6566
imp 6567 89
all 6568
imp 6569 89
imp 6570 6538
all 6571
all 6572
all 6573
all 6574
all 6575
+ 5466 301
s 6577
* 6578 127
s 6579
= 1328 6580
imp 6581 89
all 6582
imp 6583 89
* 1 6580
+ 6585 313
= 142 6586
imp 6587 89
all 6588
imp 6589 89
imp 6590 89
imp 6584 6591
imp 6592 89
* 6578 5
s 6594
= 287 6595
imp 6596 89
all 6597
imp 6598 89
* 1 6595
+ 6600 285
= 17 6601
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
imp 6599 6606
imp 6607 89
imp 6608 89
imp 6593 6609
imp 6610 89
imp 6611 89
imp 6576 6612
imp 6613 89
imp 6614 89
imp 284 6615
imp 6616 89
imp 6617 89
imp 269 6618
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
all 6627
imp 6628 89
imp 6629 89
all 6630
imp 6631 89
+ 3300 4169
= 6633 4172
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
all 6638
imp 6639 89
+ 3313 4169
= 6641 4181
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
imp 6640 6649
imp 6650 89
imp 6632 6651
imp 6564 6652
all 6653
all 6654
all 6655
all 6656
all 6657
imp 6496 6658
all 6659
imp 1397 5716
all 6661
all 6662
all 6663
all 6664
all 6665
imp 6666 1479
imp 6667 89
imp 6668 89
imp 284 6669
imp 6670 89
imp 6671 89
imp 269 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
all 6684
imp 6685 89
= 184 6508
imp 6687 89
all 6688
imp 6689 89
= 7 6508
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
imp 6690 6695
imp 6696 89
v n30
* 6698 5
+ 376 6699
* 6698 1
+ 127 6701
= 6700 6702
imp 6703 89
all 6704
imp 6705 89
imp 6706 89
all 6707
imp 6708 89
+ 390 6699
+ 17 6701
= 6710 6711
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
all 6716
imp 6717 89
imp 6718 89
imp 6709 6719
imp 6720 89
imp 6721 89
imp 6697 6722
imp 6723 89
imp 360 6724
imp 345 6725
imp 329 6726
imp 310 6727
imp 1177 6728
all 6729
all 6730
all 6731
all 6732
all 6733
imp 6734 1265
imp 6735 89
imp 6736 89
imp 284 6737
imp 6738 89
imp 6739 89
imp 269 6740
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
imp 3234 6728
all 6755
all 6756
all 6757
all 6758
all 6759
imp 6760 3276
imp 6761 89
imp 6762 89
imp 284 6763
imp 6764 89
imp 6765 89
imp 269 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
all 6778
imp 6779 89
+ 3300 4278
= 6781 4281
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
all 6786
imp 6787 89
+ 3313 4278
= 6789 4290
imp 6790 89
all 6791
imp 6792 89
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
imp 6788 6797
imp 6798 89
imp 6780 6799
imp 6754 6800
all 6801
all 6802
all 6803
all 6804
all 6805
imp 6686 6806
all 6807
all 6808
spec 3336 377 3618
spec 6809 2385 6810
spec 6660 313 6811
spec 6448 0 6812
mp 5304 6813 3618
spec 6245 2385 6814
spec 6080 313 6815
spec 5875 0 6816
spec 5669 5 6817
spec 5465 1 6818
mp 5304 6819 3618
= 287 361
imp 6821 89
all 6822
imp 6823 89
imp 6824 4796
all 6825
all 6826
all 6827
all 6828
all 6829
* 286 127
s 6831
= 1246 6832
imp 6833 89
all 6834
imp 6835 89
* 1 6832
+ 6837 320
= 142 6838
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
imp 6836 6843
imp 6844 89
= 1328 2583
imp 6846 89
all 6847
imp 6848 89
+ 2588 313
= 17 6850
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
imp 6849 6855
imp 6856 89
imp 6857 89
imp 6845 6858
imp 6859 89
imp 6860 89
imp 6830 6861
imp 6862 89
imp 6863 89
imp 284 6864
imp 6865 89
imp 6866 89
imp 269 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
+ 2385 2385
= 4026 1
+ 320 320
+ 320 6884
+ 320 6885
+ 3085 3085
= 1 6887
= 6887 1
+ 6884 6884
+ 294 294
+ 6891 1
+ 294 1
+ 294 6893
= 6892 6894
+ 301 5
+ 6896 1
+ 301 8
= 6897 6898
all 6899
spec 23 320 3618
spec 6900 320 6901
spec 6895 6884 6902
+ 6884 2385
+ 6891 3085
= 6905 6892
= 3085 1
+ 51 51
* 6908 320
* 6908 294
= 6910 1
* 51 320
+ 6912 6912
* 51 294
+ 6914 6914
= 6915 1
+ 320 6912
+ 294 6914
= 6918 6893
spec 56 320 3618
refl 6917
law 6921
subst 6919 6912 320 6920 6922
+ 1 6914
= 6915 6924
refl 6913
law 6926
subst 6925 6912 320 6920 6927
subst 6916 6917 6884 6923 6928
* 6908 1
+ 55 55
= 6930 6931
+ 51 5
* 6933 1
+ 55 59
= 6934 6935
all 6936
spec 80 51 3618
spec 6937 51 6938
spec 6932 320 6939
subst 6911 6913 6884 6929 6940
* 1 294
= 3085 6942
= 1 6908
= 6908 1
+ 51 0
s 6946
= 6947 208
add0 51
law 6949
refl 6947
law 6951
subst 6948 6946 51 6950 6952
addS 51 0
law 6954
subst 6945 6947 253 6953 6955
refl 6908
law 6957
subst 6944 6908 253 6956 6958
refl 2385
law 6960
subst 6943 253 6908 6959 6961
subst 6907 6909 6884 6941 6962
refl 6904
law 6964
subst 6906 2385 6884 6963 6965
+ 1 3085
= 6887 6967
refl 6882
law 6969
subst 6968 2385 6884 6963 6970
subst 6889 6904 6890 6966 6971
subst 6889 6890 6886 6903 6972
subst 6888 6882 6886 6973 6970
+ 51 6908
+ 51 6975
* 6976 320
* 6976 294
= 6978 1
* 6975 320
+ 6912 6980
* 6975 294
+ 6914 6982
= 6983 1
+ 320 6980
+ 294 6982
= 6986 6893
= 6982 1
+ 6912 6909
+ 6914 6910
= 6990 1
+ 320 6909
+ 294 6910
= 6993 6893
refl 6992
law 6995
subst 6994 6909 6884 6941 6996
+ 1 6910
= 6990 6998
refl 6989
law 7000
subst 6999 6912 320 6920 7001
subst 6991 6992 6885 6997 7002
* 6975 1
+ 55 6930
= 7004 7005
spec 6937 6908 6938
spec 7006 320 7007
subst 6988 6989 6885 7003 7008
refl 6985
law 7010
subst 6987 6980 6885 7009 7011
+ 1 6982
= 6983 7013
refl 6981
law 7015
subst 7014 6912 320 6920 7016
subst 6984 6985 6886 7012 7017
* 6976 1
+ 55 7004
= 7019 7020
spec 6937 6975 6938
spec 7021 320 7022
subst 6979 6981 6886 7018 7023
= 4026 6942
= 1886 1
+ 6975 51
= 7027 1
+ 6908 51
+ 51 7029
= 7030 246
+ 6908 1
+ 51 246
= 7032 7033
+ 6933 1
+ 51 8
= 7035 7036
all 7037
spec 23 51 3618
spec 7038 51 7039
spec 7034 51 7040
refl 7030
law 7042
subst 7031 7029 6975 7041 7043
+ 6975 1
+ 51 7032
= 7045 7046
spec 7038 6908 7039
spec 7047 51 7048
subst 7028 7030 6976 7044 7049
s 6975
= 1 7027
+ 6975 0
s 7053
= 7054 208
add0 6975
law 7056
refl 7054
law 7058
subst 7055 7053 6975 7057 7059
addS 6975 0
law 7061
subst 7028 7054 7051 7060 7062
refl 7027
law 7064
subst 7052 7027 7051 7063 7065
= 1886 208
= 374 1
s 6908
= 1 7029
= 7029 1
+ 6908 0
s 7072
= 7073 208
add0 6908
law 7075
refl 7073
law 7077
subst 7074 7072 6908 7076 7078
addS 6908 0
law 7080
subst 7071 7073 7069 7079 7081
refl 7029
law 7083
subst 7070 7029 7069 7082 7084
= 374 208
refl 374
law 7087
subst 7086 253 6908 6959 7088
subst 7068 7069 7029 7085 7089
subst 7068 7029 6975 7041 7090
refl 1886
law 7092
subst 7067 374 6975 7091 7093
subst 7026 7051 7027 7066 7094
subst 7026 7027 6976 7050 7095
refl 3889
law 7097
subst 7025 1886 6976 7096 7098
subst 6883 6977 6886 7024 7099
subst 6883 6886 6882 6974 7100
subst 6881 3889 6882 7101 3618
mp 5237 6820 7102
mp 5167 3618 3618
intro 7104
intro 7105
mp 5169 7103 7106
intro 7107
dne 7108
subst 5118 5121 0 5144 7109
subst 5085 1 1 5111 7110
mp 5077 5109 7111
mp 5032 5069 7112
= 254 1393
imp 7114 89
all 7115
imp 7116 89
= 254 1398
imp 7118 89
all 7119
imp 7120 89
= 1246 4967
imp 7122 89
all 7123
imp 7124 89
+ 4972 320
= 142 7126
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
imp 7125 7131
imp 7132 89
imp 7133 4996
imp 7134 89
imp 7135 89
imp 4964 7136
imp 7137 89
imp 7138 89
imp 284 7139
imp 7140 89
imp 7141 89
imp 269 7142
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
imp 7153 89
all 7154
imp 7155 89
= 312 1398
imp 7157 89
all 7158
imp 7159 89
imp 7160 1407
imp 7161 89
imp 7156 7162
imp 7121 7163
= 254 1173
imp 7165 89
all 7166
imp 7167 89
* 1886 3172
= 287 7169
imp 7170 89
all 7171
imp 7172 89
imp 7173 5512
all 7174
all 7175
all 7176
all 7177
all 7178
s 4350
* 7180 127
s 7181
= 1328 7182
imp 7183 89
all 7184
imp 7185 89
* 1 7182
+ 7187 313
= 142 7188
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
imp 7186 7193
imp 7194 89
* 7180 5
s 7196
= 287 7197
imp 7198 89
all 7199
imp 7200 89
* 1 7197
+ 7202 285
= 17 7203
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
imp 7201 7208
imp 7209 89
imp 7210 89
imp 7195 7211
imp 7212 89
imp 7213 89
imp 7179 7214
imp 7215 89
imp 7216 89
imp 284 7217
imp 7218 89
imp 7219 89
imp 269 7220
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
imp 5062 89
imp 5058 7235
imp 7236 89
imp 7234 7237
imp 7168 7238
all 7239
= 254 1178
imp 7241 89
all 7242
imp 7243 89
imp 6686 1189
imp 7244 7245
all 7246
all 7247
spec 3613 377 3618
spec 7248 3889 7249
spec 7240 5 7250
spec 7164 1 7251
= 254 253
imp 7253 89
all 7254
imp 7255 89
imp 3342 89
all 7257
imp 7258 89
imp 7259 7259
imp 7256 7260
imp 123 7259
imp 1868 7262
all 7263
spec 140 253 3618
spec 7264 253 7265
spec 7261 377 7266
spec 107 253 3618
mp 7256 7267 7268
= 3620 1393
imp 7270 89
all 7271
imp 7272 89
= 254 374
imp 7274 89
all 7275
imp 7276 89
imp 3632 7259
imp 7277 7278
spec 7264 374 7265
spec 7279 377 7280
spec 117 253 3618
mp 7277 7281 7282
mp 7273 7283 3618
mp 7117 7269 7284
mp 7117 7252 7285
mp 4749 7286 3618
mp 2268 3618 3618
intro 7288
intro 7289
mp 2270 7287 7290
intro 7291
dne 7292
mp 2268 7113 7293
spec 3634 377 3639
mp 3628 7295 3649
mp 7273 7296 3618
mp 5023 7294 7297
= 287 4967
imp 7299 89
all 7300
imp 7301 89
+ 4972 285
= 142 7303
imp 7304 89
all 7305
imp 7306 89
imp 7307 89
imp 7302 7308
imp 7309 89
= 1328 4982
imp 7311 89
all 7312
imp 7313 89
+ 4987 313
= 17 7315
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
imp 7314 7320
imp 7321 89
imp 7322 89
imp 7310 7323
imp 7324 89
imp 7325 89
imp 4964 7326
imp 7327 89
imp 7328 89
imp 284 7329
imp 7330 89
imp 7331 89
imp 269 7332
imp 7333 89
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
all 7338
imp 7339 89
imp 7340 89
all 7341
imp 7342 89
imp 7343 89
all 7344
imp 7345 89
+ 127 2272
+ 51 2274
= 7347 7348
imp 7349 89
all 7350
imp 7351 89
imp 7352 89
all 7353
imp 7354 89
+ 142 1410
= 7356 1422
imp 7357 89
all 7358
imp 7359 89
imp 7360 89
all 7361
imp 7362 89
imp 1406 634
imp 7160 7364
imp 7363 7365
spec 5066 5 5067
spec 7366 51 7367
+ 5145 2272
= 7369 7348
imp 7370 89
all 7371
imp 7372 89
imp 7373 89
all 7374
imp 7375 89
+ 5145 2274
= 7347 7377
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
all 7382
imp 7383 89
+ 5439 1412
= 7356 7385
imp 7386 89
all 7387
imp 7388 89
imp 7389 89
all 7390
imp 7391 89
+ 5439 1410
= 7393 1422
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
all 7398
imp 7399 89
imp 7400 7363
imp 7392 7401
+ 285 5044
= 7403 5097
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
all 7408
imp 7409 89
= 7403 5047
imp 7411 89
all 7412
imp 7413 89
imp 7414 89
all 7415
imp 7416 89
imp 5054 7417
imp 7410 7418
all 7419
* 313 313
+ 142 1191
= 7422 1194
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
all 7427
imp 7428 89
+ 127 1191
= 7430 1203
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
all 7435
imp 7436 89
= 7422 1203
imp 7438 89
all 7439
imp 7440 89
imp 7441 89
all 7442
imp 7443 89
imp 7437 7444
imp 7429 7445
all 7446
all 7447
spec 1681 377 3618
spec 7448 5 7449
spec 7420 7421 7450
spec 7402 51 7451
= 7369 2275
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
= 5086 7385
imp 7460 89
all 7461
imp 7462 89
imp 7463 89
all 7464
imp 7465 89
imp 7400 7466
spec 5106 7421 5107
spec 7467 5 7468
refl 5
law 7470
= 5086 5442
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
+ 7421 5147
* 320 320
+ 7480 5147
= 7481 1
+ 7421 0
add0 7421
law 7484
+ 7480 1
= 7481 7486
= 5147 1
* 6975 0
mul0 6975
law 7490
* 6975 5146
= 7492 7004
mul0 0
law 7494
refl 7492
law 7496
subst 7493 5146 0 7495 7497
* 1 5146
= 5147 7499
refl 5147
law 7501
subst 7500 374 6975 7091 7502
subst 7488 7492 7489 7498 7503
subst 7488 7489 0 7491 7504
refl 7479
law 7506
subst 7487 5147 0 7505 7507
subst 7482 7483 7421 7485 7508
mp 5156 3618 3618
intro 7510
intro 7511
mp 5169 7103 7512
intro 7513
dne 7514
subst 7478 7479 7421 7509 7515
subst 7400 5 5 7471 7516
mp 7459 7469 7517
mp 7384 7452 7518
+ 294 5145
+ 7520 2272
+ 294 51
+ 7522 2274
= 7521 7523
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
+ 17 5439
+ 7531 1410
+ 17 51
+ 7533 1412
= 7532 7534
imp 7535 89
all 7536
imp 7537 89
imp 7538 89
all 7539
imp 7540 89
+ 51 1412
= 7393 7542
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
all 7547
imp 7548 89
imp 7541 7549
+ 17 5643
+ 7551 5044
+ 1554 5046
= 7552 7553
imp 7554 89
all 7555
imp 7556 89
imp 7557 89
all 7558
imp 7559 89
+ 5643 5044
= 7561 5097
imp 7562 89
all 7563
imp 7564 89
imp 7565 89
all 7566
imp 7567 89
imp 7560 7568
all 7569
+ 1551 1191
+ 1554 1193
= 7571 7572
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
all 7577
imp 7578 89
imp 7579 7429
all 7580
all 7581
spec 1576 377 3618
spec 7582 7421 7583
spec 7570 51 7584
spec 7550 313 7585
= 5070 7523
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
all 7591
imp 7592 89
= 7521 5025
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
+ 301 5439
+ 7601 1410
= 7602 5087
imp 7603 89
all 7604
imp 7605 89
imp 7606 89
all 7607
imp 7608 89
= 7602 1422
imp 7610 89
all 7611
imp 7612 89
imp 7613 89
all 7614
imp 7615 89
imp 5085 7616
imp 7609 7617
+ 313 51
+ 361 5643
+ 7620 5044
= 7621 5097
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
all 7626
imp 7627 89
= 7621 5047
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
all 7633
imp 7634 89
imp 5054 7635
imp 7628 7636
all 7637
+ 313 7421
spec 7448 7639 7449
spec 7638 0 7640
spec 7618 7619 7641
+ 5450 1412
= 5086 7643
imp 7644 89
all 7645
imp 7646 89
imp 7647 89
all 7648
imp 7649 89
+ 51 313
* 313 7651
+ 51 320
* 320 7653
= 7654 1
* 313 51
+ 7656 7421
* 320 51
+ 7658 7480
+ 1 7480
= 7659 7660
spec 53 313 3618
refl 7657
law 7663
subst 7661 7656 313 7662 7664
* 320 246
+ 7658 1295
= 7666 7667
* 294 8
+ 2388 2390
= 7669 7670
all 7671
spec 74 313 3618
spec 7672 51 7673
spec 7668 313 7674
subst 7655 7657 7639 7665 7675
+ 51 294
+ 7677 2272
= 7678 5025
imp 7679 89
all 7680
imp 7681 89
imp 7682 89
all 7683
imp 7684 89
+ 294 2272
+ 294 2274
= 7686 7687
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
all 7692
imp 7693 89
+ 301 1410
+ 301 1412
= 7695 7696
imp 7697 89
all 7698
imp 7699 89
imp 7700 89
all 7701
imp 7702 89
+ 51 301
+ 7704 1410
= 7705 1422
imp 7706 89
all 7707
imp 7708 89
imp 7709 89
all 7710
imp 7711 89
* 301 7704
+ 7713 1410
* 301 17
+ 7715 1412
= 7714 7716
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
all 7721
imp 7722 89
imp 7712 7723
imp 7703 7724
+ 361 5044
+ 361 5046
= 7726 7727
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
all 7732
imp 7733 89
* 361 127
+ 7735 5044
* 361 17
+ 7737 5046
= 7736 7738
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
all 7743
imp 7744 89
imp 5054 7745
imp 7734 7746
all 7747
+ 377 1191
+ 142 1193
= 7749 7750
imp 7751 89
all 7752
imp 7753 89
imp 7754 89
all 7755
imp 7756 89
* 377 127
+ 7758 1191
+ 161 1193
= 7759 7760
imp 7761 89
all 7762
imp 7763 89
imp 7764 89
all 7765
imp 7766 89
imp 7437 7767
imp 7757 7768
all 7769
all 7770
+ 285 3853
+ 142 3855
= 7772 7773
imp 7774 89
all 7775
imp 7776 89
imp 7777 89
all 7778
imp 7779 89
+ 127 3853
= 7781 3865
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
+ 2070 3853
+ 161 3855
= 7789 7790
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
all 7795
imp 7796 89
imp 7788 7797
imp 7780 7798
all 7799
all 7800
all 7801
spec 2085 377 3618
spec 7802 313 7803
spec 7771 313 7804
spec 7748 7651 7805
spec 7725 0 7806
= 5086 1422
imp 7808 89
all 7809
imp 7810 89
imp 7811 89
all 7812
imp 7813 89
spec 2095 377 3618
spec 7814 313 7815
mp 7694 7807 7816
refl 0
law 7818
= 1393 1
= 1245 1
+ 320 1
+ 1 320
= 7822 7823
spec 15 313 3618
spec 7824 51 7825
+ 320 51
= 1 7827
= 7827 1
+ 313 0
s 7830
+ 320 0
s 7832
= 7833 208
add0 313
law 7835
refl 7831
law 7837
subst 7834 7830 313 7836 7838
addS 313 0
law 7840
subst 7829 7831 1327 7839 7841
refl 7619
law 7843
subst 7828 7619 1327 7842 7844
subst 7821 7619 7651 7826 7845
subst 7820 1327 7651 7846 3618
* 1393 0
+ 1393 7848
+ 0 3049
= 7849 7850
imp 7851 89
all 7852
imp 7853 89
+ 1398 2272
= 7855 5025
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
spec 7860 0 3618
* 377 0
+ 377 7862
* 377 51
+ 0 7864
= 7863 7865
spec 7852 51 3618
= 7849 1
* 1393 51
+ 0 7869
= 1 7870
= 7870 1
+ 0 377
spec 3 377 3618
= 7870 2
spec 53 377 3618
refl 7865
law 7877
subst 7875 7864 377 7876 7878
subst 7872 7873 377 7874 7879
subst 7871 7865 377 7880 7878
+ 377 0
add0 377
law 7883
+ 1393 1
= 7849 7885
mul0 377
law 7887
refl 7863
law 7889
subst 7886 7862 0 7888 7890
subst 7868 7882 377 7884 7891
subst 7868 377 7865 7881 7892
mp 7866 7867 7893
intro 7894
mp 7854 7861 7895
intro 7896
subst 5094 377 7651 7847 7897
subst 7712 0 0 7819 7898
mp 7685 7817 7899
subst 7650 7652 7639 7676 7900
subst 7616 5119 0 5139 7901
mp 7600 7642 7902
subst 7828 7619 7651 7826 7844
+ 7704 1412
= 5086 7905
imp 7906 89
all 7907
imp 7908 89
imp 7909 89
all 7910
imp 7911 89
imp 7712 7912
spec 5106 7651 5107
spec 7913 0 7914
mp 7685 7915 7899
subst 7912 0 0 7819 7916
subst 5085 7651 7619 7904 7917
mp 7593 7903 7918
mp 7530 7586 7919
mp 7376 7519 7920
mp 7355 7368 7921
mp 2264 3618 3618
intro 7923
intro 7924
mp 2270 7287 7925
intro 7926
dne 7927
mp 2264 7922 7928
mp 7117 7929 7285
subst 7346 5 51 7930 3618
subst 5019 1 0 7298 7931
mp 4953 3618 7932
intro 7933
gen 7934
mp 4751 3618 7935
intro 7936
dne 7937
mp 4905 3618 7938
intro 7939
gen 7940
mp 4754 4839 7941
intro 7942
dne 7943
mp 4553 3618 7944
= 142 51
= 3620 253
imp 7947 89
all 7948
imp 7949 89
spec 196 253 3618
+ 361 1
= 7952 253
imp 7953 89
all 7954
imp 7955 89
= 3620 377
imp 7957 89
all 7958
imp 7959 89
+ 377 1
= 7961 5
imp 7962 89
all 7963
imp 7964 89
imp 7965 3632
imp 7960 7966
= 3620 17
imp 7968 89
all 7969
imp 7970 89
imp 123 3632
imp 7971 7972
all 7973
spec 140 374 3618
spec 7974 301 7975
spec 7967 253 7976
mp 4834 7977 3618
= 301 253
= 361 1
imp 7980 7965
spec 125 301 3618
spec 7981 253 7982
= 208 253
= 1 285
refl 142
law 7986
subst 7985 142 51 3618 7987
refl 253
law 7989
subst 7984 51 142 7988 7990
subst 7980 292 253 7991 3618
mp 7979 7983 7992
mp 7956 7978 7993
mp 7950 7951 7994
intro 7995
= 0 0
imp 7997 89
imp 7946 7998
= 287 5929
imp 8000 89
all 8001
imp 8002 89
imp 8003 4307
all 8004
all 8005
all 8006
all 8007
all 8008
s 361
+ 8010 1
s 3720
* 8012 127
s 8013
= 8011 8014
imp 8015 89
all 8016
imp 8017 89
* 1 8014
+ 8019 361
= 142 8020
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
imp 8018 8025
imp 8026 89
* 8012 5
s 8028
= 246 8029
imp 8030 89
all 8031
imp 8032 89
* 1 8029
+ 8034 0
= 17 8035
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
imp 8033 8040
imp 8041 89
imp 8042 89
imp 8027 8043
imp 8044 89
imp 8045 89
imp 8009 8046
imp 8047 89
imp 8048 89
imp 284 8049
imp 8050 89
imp 8051 89
imp 269 8052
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
imp 8063 89
all 8064
imp 8065 89
= 254 8014
imp 8067 89
all 8068
imp 8069 89
+ 8019 51
= 142 8071
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
imp 8070 8076
imp 8077 89
= 287 8029
imp 8079 89
all 8080
imp 8081 89
+ 8034 285
= 17 8083
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
imp 8082 8088
imp 8089 89
imp 8090 89
imp 8078 8091
imp 8092 89
imp 8093 89
imp 8009 8094
imp 8095 89
imp 8096 89
imp 284 8097
imp 8098 89
imp 8099 89
imp 269 8100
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
imp 8111 89
all 8112
imp 8113 89
= 285 51
= 0 1
imp 8116 89
imp 8115 8117
imp 8118 89
imp 8114 8119
imp 8066 8120
= 1328 5252
imp 8122 89
all 8123
imp 8124 89
+ 5257 313
= 142 8126
imp 8127 89
all 8128
imp 8129 89
imp 8130 89
imp 8125 8131
imp 8132 89
= 287 5267
imp 8134 89
all 8135
imp 8136 89
+ 5272 285
= 17 8138
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
imp 8137 8143
imp 8144 89
imp 8145 89
imp 8133 8146
imp 8147 89
imp 8148 89
imp 5247 8149
imp 8150 89
imp 8151 89
imp 284 8152
imp 8153 89
imp 8154 89
imp 269 8155
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
imp 8160 89
all 8161
imp 8162 89
imp 8163 89
all 8164
imp 8165 89
imp 8166 89
all 8167
imp 8168 89
= 313 5
imp 8170 8117
imp 8171 89
imp 8169 8172
imp 5304 8173
all 8174
= 1246 5334
imp 8176 89
all 8177
imp 8178 89
+ 5339 320
= 17 8180
imp 8181 89
all 8182
imp 8183 89
imp 8184 89
imp 8179 8185
imp 8186 89
imp 8187 89
imp 5332 8188
imp 8189 89
imp 8190 89
imp 5315 8191
imp 8192 89
imp 8193 89
imp 284 8194
imp 8195 89
imp 8196 89
imp 269 8197
imp 8198 89
imp 8199 89
all 8200
imp 8201 89
imp 8202 89
all 8203
imp 8204 89
imp 8205 89
all 8206
imp 8207 89
imp 8208 89
all 8209
imp 8210 89
= 1328 5319
imp 8212 89
all 8213
imp 8214 89
+ 5324 313
= 142 8216
imp 8217 89
all 8218
imp 8219 89
imp 8220 89
imp 8215 8221
imp 8222 89
imp 8223 6258
imp 8224 89
imp 8225 89
imp 5315 8226
imp 8227 89
imp 8228 89
imp 284 8229
imp 8230 89
imp 8231 89
imp 269 8232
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
= 320 5
imp 8247 635
imp 8248 89
imp 8246 8249
imp 8211 8250
all 8251
all 8252
= 1228 5523
imp 8254 89
all 8255
imp 8256 89
+ 5528 294
= 142 8258
imp 8259 89
all 8260
imp 8261 89
imp 8262 89
imp 8257 8263
imp 8264 89
= 1246 5538
imp 8266 89
all 8267
imp 8268 89
+ 5543 320
= 17 8270
imp 8271 89
all 8272
imp 8273 89
imp 8274 89
imp 8269 8275
imp 8276 89
imp 8277 89
imp 8265 8278
imp 8279 89
imp 8280 89
imp 5518 8281
imp 8282 89
imp 8283 89
imp 284 8284
imp 8285 89
imp 8286 89
imp 269 8287
imp 8288 89
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
all 8293
imp 8294 89
imp 8295 89
all 8296
imp 8297 89
imp 8298 89
all 8299
imp 8300 89
imp 6496 637
imp 8301 8302
all 8303
all 8304
all 8305
imp 1177 5716
all 8307
all 8308
all 8309
all 8310
all 8311
imp 8312 1265
imp 8313 89
imp 8314 89
imp 284 8315
imp 8316 89
imp 8317 89
imp 269 8318
imp 8319 89
imp 8320 89
all 8321
imp 8322 89
imp 8323 89
all 8324
imp 8325 89
imp 8326 89
all 8327
imp 8328 89
imp 8329 89
all 8330
imp 8331 89
imp 8312 2190
imp 8333 89
imp 8334 89
imp 284 8335
imp 8336 89
imp 8337 89
imp 269 8338
imp 8339 89
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
all 8344
imp 8345 89
imp 8346 89
all 8347
imp 8348 89
imp 8349 89
all 8350
imp 8351 89
imp 8352 637
imp 8332 8353
all 8354
all 8355
all 8356
all 8357
spec 2449 301 3618
spec 8358 373 8359
spec 8306 142 8360
spec 8253 0 8361
spec 8175 51 8362
spec 8121 0 8363
mp 4641 8364 3618
mp 4601 8365 3618
mp 7946 3618 3618
intro 8367
intro 8368
mp 7999 8366 8369
intro 8370
dne 8371
mp 7946 7996 8372
intro 8373
mp 4602 7945 8374
intro 8375
intro 8376
imp 8027 8091
imp 8378 89
imp 8379 89
imp 8009 8380
imp 8381 89
imp 8382 89
imp 284 8383
imp 8384 89
imp 8385 89
imp 269 8386
imp 8387 89
imp 8388 89
all 8389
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
+ 17 378
+ 0 380
= 8401 8402
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
all 8407
imp 8408 89
+ 127 3047
= 8410 3109
imp 8411 89
all 8412
imp 8413 89
imp 8414 89
all 8415
imp 8416 89
= 184 377
imp 8418 89
all 8419
imp 8420 89
imp 2744 119
imp 8421 8422
imp 8417 8423
= 7347 2284
imp 8425 89
all 8426
imp 8427 89
imp 8428 89
all 8429
imp 8430 89
imp 2268 119
imp 2264 8432
imp 8431 8433
all 8434
spec 1627 301 3618
spec 8435 1 8436
spec 8424 0 8437
+ 0 378
= 8439 392
imp 8440 89
all 8441
imp 8442 89
imp 8443 89
all 8444
imp 8445 89
+ 0 3047
= 8447 3109
imp 8448 89
all 8449
imp 8450 89
imp 8451 89
all 8452
imp 8453 89
+ 17 3047
= 8455 7850
imp 8456 89
all 8457
imp 8458 89
imp 8459 89
all 8460
imp 8461 89
imp 8454 8462
= 5024 2275
imp 8464 89
all 8465
imp 8466 89
imp 8467 89
all 8468
imp 8469 89
imp 8431 8470
all 8471
spec 557 301 3618
spec 8472 0 8473
spec 8463 1 8474
= 8455 3100
imp 8476 89
all 8477
imp 8478 89
imp 8479 89
all 8480
imp 8481 89
* 0 17
+ 8483 3015
* 0 127
+ 8485 3026
= 8486 1
+ 0 3015
+ 0 3026
= 8489 2
mul0 17
law 8491
refl 8488
law 8493
subst 8490 3015 0 8492 8494
+ 1 3026
= 8486 8496
spec 49 17 3618
refl 8484
law 8499
subst 8497 8483 0 8498 8500
subst 8487 8488 5126 8495 8501
subst 8487 5126 0 5128 8502
+ 5146 2931
+ 8504 378
= 8505 381
imp 8506 89
all 8507
imp 8508 89
imp 8509 89
all 8510
imp 8511 89
* 142 0
+ 5847 8513
+ 8514 378
= 8515 392
imp 8516 89
all 8517
imp 8518 89
imp 8519 89
all 8520
imp 8521 89
imp 8522 89
imp 8512 8523
* 374 2928
+ 1939 8525
+ 8526 3047
= 8527 3062
imp 8528 89
all 8529
imp 8530 89
imp 8531 89
all 8532
imp 8533 89
* 285 17
+ 1799 8535
+ 8536 3047
= 8537 3100
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
imp 8534 8545
imp 8546 89
+ 1178 1178
= 287 8548
imp 8549 89
all 8550
imp 8551 89
imp 8552 4198
all 8553
all 8554
all 8555
all 8556
all 8557
+ 361 361
s 8559
* 8560 127
s 8561
= 1328 8562
imp 8563 89
all 8564
imp 8565 89
* 1 8562
+ 8567 313
= 142 8568
imp 8569 89
all 8570
imp 8571 89
imp 8572 89
imp 8566 8573
imp 8574 89
* 8560 5
s 8576
= 287 8577
imp 8578 89
all 8579
imp 8580 89
* 1 8577
+ 8582 285
= 17 8583
imp 8584 89
all 8585
imp 8586 89
imp 8587 89
imp 8581 8588
imp 8589 89
imp 8590 89
imp 8575 8591
imp 8592 89
imp 8593 89
imp 8558 8594
imp 8595 89
imp 8596 89
imp 284 8597
imp 8598 89
imp 8599 89
imp 269 8600
imp 8601 89
imp 8602 89
all 8603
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
= 287 1178
imp 8615 89
all 8616
imp 8617 89
imp 8618 4198
all 8619
all 8620
all 8621
all 8622
all 8623
* 8010 127
s 8625
= 1228 8626
imp 8627 89
all 8628
imp 8629 89
* 1 8626
+ 8631 294
= 142 8632
imp 8633 89
all 8634
imp 8635 89
imp 8636 89
imp 8630 8637
imp 8638 89
* 8010 5
s 8640
= 1246 8641
imp 8642 89
all 8643
imp 8644 89
* 1 8641
+ 8646 320
= 17 8647
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
imp 8645 8652
imp 8653 89
imp 8654 89
imp 8639 8655
imp 8656 89
imp 8657 89
imp 8624 8658
imp 8659 89
imp 8660 89
imp 284 8661
imp 8662 89
imp 8663 89
imp 269 8664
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
imp 8675 89
all 8676
imp 8677 89
= 287 1190
imp 8679 89
all 8680
imp 8681 89
imp 8682 4307
all 8683
all 8684
all 8685
all 8686
all 8687
* 5248 127
s 8689
= 4606 8690
imp 8691 89
all 8692
imp 8693 89
* 1 8690
+ 8695 301
= 142 8696
imp 8697 89
all 8698
imp 8699 89
imp 8700 89
imp 8694 8701
imp 8702 89
* 5248 5
s 8704
= 1228 8705
imp 8706 89
all 8707
imp 8708 89
* 1 8705
+ 8710 294
= 17 8711
imp 8712 89
all 8713
imp 8714 89
imp 8715 89
imp 8709 8716
imp 8717 89
imp 8718 89
imp 8703 8719
imp 8720 89
imp 8721 89
imp 8688 8722
imp 8723 89
imp 8724 89
imp 284 8725
imp 8726 89
imp 8727 89
imp 269 8728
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
+ 1190 1190
= 287 8743
imp 8744 89
all 8745
imp 8746 89
imp 8747 4307
all 8748
all 8749
all 8750
all 8751
all 8752
+ 377 377
s 8754
* 8755 127
s 8756
= 1246 8757
imp 8758 89
all 8759
imp 8760 89
* 1 8757
+ 8762 320
= 142 8763
imp 8764 89
all 8765
imp 8766 89
imp 8767 89
imp 8761 8768
imp 8769 89
* 8755 5
s 8771
= 287 8772
imp 8773 89
all 8774
imp 8775 89
* 1 8772
+ 8777 285
= 17 8778
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
imp 8776 8783
imp 8784 89
imp 8785 89
imp 8770 8786
imp 8787 89
imp 8788 89
imp 8753 8789
imp 8790 89
imp 8791 89
imp 284 8792
imp 8793 89
imp 8794 89
imp 269 8795
imp 8796 89
imp 8797 89
all 8798
imp 8799 89
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
all 8804
imp 8805 89
imp 8806 89
all 8807
imp 8808 89
+ 7421 8525
+ 8810 3047
= 8811 3062
imp 8812 89
all 8813
imp 8814 89
imp 8815 89
all 8816
imp 8817 89
* 313 285
* 285 313
+ 8819 8820
+ 8821 3047
= 8822 3109
imp 8823 89
all 8824
imp 8825 89
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
imp 8818 8830
imp 8831 89
imp 8809 8832
imp 8742 8833
= 287 3229
imp 8835 89
all 8836
imp 8837 89
imp 8838 4688
all 8839
all 8840
all 8841
all 8842
all 8843
* 2097 127
s 8845
= 8011 8846
imp 8847 89
all 8848
imp 8849 89
* 1 8846
+ 8851 361
= 142 8852
imp 8853 89
all 8854
imp 8855 89
imp 8856 89
imp 8850 8857
imp 8858 89
* 2097 5
s 8860
= 4606 8861
imp 8862 89
all 8863
imp 8864 89
* 1 8861
+ 8866 301
= 17 8867
imp 8868 89
all 8869
imp 8870 89
imp 8871 89
imp 8865 8872
imp 8873 89
imp 8874 89
imp 8859 8875
imp 8876 89
imp 8877 89
imp 8844 8878
imp 8879 89
imp 8880 89
imp 284 8881
imp 8882 89
imp 8883 89
imp 269 8884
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
+ 3229 3229
= 287 8899
imp 8900 89
all 8901
imp 8902 89
imp 8903 4688
all 8904
all 8905
all 8906
all 8907
all 8908
+ 1393 1393
s 8910
* 8911 127
s 8912
= 1328 8913
imp 8914 89
all 8915
imp 8916 89
* 1 8913
+ 8918 313
= 142 8919
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
imp 8917 8924
imp 8925 89
* 8911 5
s 8927
= 287 8928
imp 8929 89
all 8930
imp 8931 89
* 1 8928
+ 8933 285
= 17 8934
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
imp 8932 8939
imp 8940 89
imp 8941 89
imp 8926 8942
imp 8943 89
imp 8944 89
imp 8909 8945
imp 8946 89
imp 8947 89
imp 284 8948
imp 8949 89
imp 8950 89
imp 269 8951
imp 8952 89
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
all 8957
imp 8958 89
imp 8959 89
all 8960
imp 8961 89
imp 8962 89
all 8963
imp 8964 89
* 374 7421
+ 7480 8966
+ 8967 2272
= 8968 2275
imp 8969 89
all 8970
imp 8971 89
imp 8972 89
all 8973
imp 8974 89
* 320 313
* 313 320
+ 8976 8977
+ 8978 2272
= 8979 2284
imp 8980 89
all 8981
imp 8982 89
imp 8983 89
all 8984
imp 8985 89
imp 8986 89
imp 8975 8987
imp 8988 89
imp 8965 8989
imp 8898 8990
all 8991
= 287 3160
imp 8993 89
all 8994
imp 8995 89
imp 8996 4796
all 8997
all 8998
all 8999
all 9000
all 9001
* 5519 127
s 9003
= 5249 9004
imp 9005 89
all 9006
imp 9007 89
* 1 9004
+ 9009 377
= 142 9010
imp 9011 89
all 9012
imp 9013 89
imp 9014 89
imp 9008 9015
imp 9016 89
* 5519 5
s 9018
= 1246 9019
imp 9020 89
all 9021
imp 9022 89
* 1 9019
+ 9024 320
= 17 9025
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
imp 9023 9030
imp 9031 89
imp 9032 89
imp 9017 9033
imp 9034 89
imp 9035 89
imp 9002 9036
imp 9037 89
imp 9038 89
imp 284 9039
imp 9040 89
imp 9041 89
imp 269 9042
imp 9043 89
imp 9044 89
all 9045
imp 9046 89
imp 9047 89
all 9048
imp 9049 89
imp 9050 89
all 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
+ 3160 3160
= 287 9057
imp 9058 89
all 9059
imp 9060 89
imp 9061 4796
all 9062
all 9063
all 9064
all 9065
all 9066
+ 1398 1398
s 9068
* 9069 127
s 9070
= 1328 9071
imp 9072 89
all 9073
imp 9074 89
* 1 9071
+ 9076 313
= 142 9077
imp 9078 89
all 9079
imp 9080 89
imp 9081 89
imp 9075 9082
imp 9083 89
* 9069 5
s 9085
= 287 9086
imp 9087 89
all 9088
imp 9089 89
* 1 9086
+ 9091 285
= 17 9092
imp 9093 89
all 9094
imp 9095 89
imp 9096 89
imp 9090 9097
imp 9098 89
imp 9099 89
imp 9084 9100
imp 9101 89
imp 9102 89
imp 9067 9103
imp 9104 89
imp 9105 89
imp 284 9106
imp 9107 89
imp 9108 89
imp 269 9109
imp 9110 89
imp 9111 89
all 9112
imp 9113 89
imp 9114 89
all 9115
imp 9116 89
imp 9117 89
all 9118
imp 9119 89
imp 9120 89
all 9121
imp 9122 89
+ 5145 3299
+ 9124 1410
= 9125 1413
imp 9126 89
all 9127
imp 9128 89
imp 9129 89
all 9130
imp 9131 89
* 320 294
+ 3311 9133
+ 9134 1410
= 9135 1422
imp 9136 89
all 9137
imp 9138 89
imp 9139 89
all 9140
imp 9141 89
imp 9142 89
imp 9132 9143
imp 9144 89
imp 9123 9145
imp 9056 9146
all 9147
all 9148
= 287 3172
imp 9150 89
all 9151
imp 9152 89
imp 9153 5512
all 9154
all 9155
all 9156
all 9157
all 9158
* 1316 127
s 9160
= 1228 9161
imp 9162 89
all 9163
imp 9164 89
* 1 9161
+ 9166 294
= 142 9167
imp 9168 89
all 9169
imp 9170 89
imp 9171 89
imp 9165 9172
imp 9173 89
* 1316 5
s 9175
= 1246 9176
imp 9177 89
all 9178
imp 9179 89
* 1 9176
+ 9181 320
= 17 9182
imp 9183 89
all 9184
imp 9185 89
imp 9186 89
imp 9180 9187
imp 9188 89
imp 9189 89
imp 9174 9190
imp 9191 89
imp 9192 89
imp 9159 9193
imp 9194 89
imp 9195 89
imp 284 9196
imp 9197 89
imp 9198 89
imp 269 9199
imp 9200 89
imp 9201 89
all 9202
imp 9203 89
imp 9204 89
all 9205
imp 9206 89
imp 9207 89
all 9208
imp 9209 89
imp 9210 89
all 9211
imp 9212 89
+ 3172 3172
= 287 9214
imp 9215 89
all 9216
imp 9217 89
imp 9218 5512
all 9219
all 9220
all 9221
all 9222
all 9223
+ 1173 1173
s 9225
* 9226 127
s 9227
= 1328 9228
imp 9229 89
all 9230
imp 9231 89
* 1 9228
+ 9233 313
= 142 9234
imp 9235 89
all 9236
imp 9237 89
imp 9238 89
imp 9232 9239
imp 9240 89
* 9226 5
s 9242
= 287 9243
imp 9244 89
all 9245
imp 9246 89
* 1 9243
+ 9248 285
= 17 9249
imp 9250 89
all 9251
imp 9252 89
imp 9253 89
imp 9247 9254
imp 9255 89
imp 9256 89
imp 9241 9257
imp 9258 89
imp 9259 89
imp 9224 9260
imp 9261 89
imp 9262 89
imp 284 9263
imp 9264 89
imp 9265 89
imp 269 9266
imp 9267 89
imp 9268 89
all 9269
imp 9270 89
imp 9271 89
all 9272
imp 9273 89
imp 9274 89
all 9275
imp 9276 89
imp 9277 89
all 9278
imp 9279 89
* 301 285
* 374 3311
+ 9281 9282
+ 9283 5044
= 9284 5097
imp 9285 89
all 9286
imp 9287 89
imp 9288 89
all 9289
imp 9290 89
* 301 142
+ 9292 3297
+ 9293 5044
= 9294 5047
imp 9295 89
all 9296
imp 9297 89
imp 9298 89
all 9299
imp 9300 89
imp 9301 89
imp 9291 9302
imp 9303 89
imp 9280 9304
imp 9213 9305
all 9306
all 9307
all 9308
+ 4168 1173
= 287 9310
imp 9311 89
all 9312
imp 9313 89
imp 9314 5716
all 9315
all 9316
all 9317
all 9318
all 9319
+ 1178 301
s 9321
* 9322 127
s 9323
= 1328 9324
imp 9325 89
all 9326
imp 9327 89
* 1 9324
+ 9329 313
= 142 9330
imp 9331 89
all 9332
imp 9333 89
imp 9334 89
imp 9328 9335
imp 9336 89
* 9322 5
s 9338
= 287 9339
imp 9340 89
all 9341
imp 9342 89
* 1 9339
+ 9344 285
= 17 9345
imp 9346 89
all 9347
imp 9348 89
imp 9349 89
imp 9343 9350
imp 9351 89
imp 9352 89
imp 9337 9353
imp 9354 89
imp 9355 89
imp 9320 9356
imp 9357 89
imp 9358 89
imp 284 9359
imp 9360 89
imp 9361 89
imp 269 9362
imp 9363 89
imp 9364 89
all 9365
imp 9366 89
imp 9367 89
all 9368
imp 9369 89
imp 9370 89
all 9371
imp 9372 89
imp 9373 89
all 9374
imp 9375 89
* 361 285
* 374 9292
+ 9377 9378
+ 9379 1191
= 9380 1194
imp 9381 89
all 9382
imp 9383 89
imp 9384 89
all 9385
imp 9386 89
* 361 142
+ 9388 9281
+ 9389 1191
= 9390 1203
imp 9391 89
all 9392
imp 9393 89
imp 9394 89
all 9395
imp 9396 89
imp 9397 89
imp 9387 9398
imp 9399 89
imp 9376 9400
imp 8332 9401
all 9402
all 9403
all 9404
all 9405
= 287 8705
imp 9407 89
all 9408
imp 9409 89
+ 8710 285
= 17 9411
imp 9412 89
all 9413
imp 9414 89
imp 9415 89
imp 9410 9416
imp 9417 89
imp 9418 89
imp 8703 9419
imp 9420 89
imp 9421 89
imp 8688 9422
imp 9423 89
imp 9424 89
imp 284 9425
imp 9426 89
imp 9427 89
imp 269 9428
imp 9429 89
imp 9430 89
all 9431
imp 9432 89
imp 9433 89
all 9434
imp 9435 89
imp 9436 89
all 9437
imp 9438 89
imp 9439 89
all 9440
imp 9441 89
imp 1177 5922
all 9443
all 9444
all 9445
all 9446
all 9447
imp 9448 1265
imp 9449 89
imp 9450 89
imp 284 9451
imp 9452 89
imp 9453 89
imp 269 9454
imp 9455 89
imp 9456 89
all 9457
imp 9458 89
imp 9459 89
all 9460
imp 9461 89
imp 9462 89
all 9463
imp 9464 89
imp 9465 89
all 9466
imp 9467 89
+ 4277 1173
= 287 9469
imp 9470 89
all 9471
imp 9472 89
imp 9473 5922
all 9474
all 9475
all 9476
all 9477
all 9478
+ 1190 301
s 9480
* 9481 127
s 9482
= 1328 9483
imp 9484 89
all 9485
imp 9486 89
* 1 9483
+ 9488 313
= 142 9489
imp 9490 89
all 9491
imp 9492 89
imp 9493 89
imp 9487 9494
imp 9495 89
* 9481 5
s 9497
= 287 9498
imp 9499 89
all 9500
imp 9501 89
* 1 9498
+ 9503 285
= 17 9504
imp 9505 89
all 9506
imp 9507 89
imp 9508 89
imp 9502 9509
imp 9510 89
imp 9511 89
imp 9496 9512
imp 9513 89
imp 9514 89
imp 9479 9515
imp 9516 89
imp 9517 89
imp 284 9518
imp 9519 89
imp 9520 89
imp 269 9521
imp 9522 89
imp 9523 89
all 9524
imp 9525 89
imp 9526 89
all 9527
imp 9528 89
imp 9529 89
all 9530
imp 9531 89
imp 9532 89
all 9533
imp 9534 89
* 377 285
+ 9536 3299
+ 9537 3853
= 9538 3856
imp 9539 89
all 9540
imp 9541 89
imp 9542 89
all 9543
imp 9544 89
+ 5858 3312
+ 9546 3853
= 9547 3865
imp 9548 89
all 9549
imp 9550 89
imp 9551 89
all 9552
imp 9553 89
imp 9554 89
imp 9545 9555
imp 9556 89
imp 9535 9557
imp 9468 9558
all 9559
all 9560
all 9561
all 9562
all 9563
imp 9442 9564
= 1328 8846
imp 9566 89
all 9567
imp 9568 89
+ 8851 313
= 142 9570
imp 9571 89
all 9572
imp 9573 89
imp 9574 89
imp 9569 9575
imp 9576 89
= 287 8861
imp 9578 89
all 9579
imp 9580 89
+ 8866 285
= 17 9582
imp 9583 89
all 9584
imp 9585 89
imp 9586 89
imp 9581 9587
imp 9588 89
imp 9589 89
imp 9577 9590
imp 9591 89
imp 9592 89
imp 8844 9593
imp 9594 89
imp 9595 89
imp 284 9596
imp 9597 89
imp 9598 89
imp 269 9599
imp 9600 89
imp 9601 89
all 9602
imp 9603 89
imp 9604 89
all 9605
imp 9606 89
imp 9607 89
all 9608
imp 9609 89
imp 9610 89
all 9611
imp 9612 89
+ 4658 1173
= 287 9614
imp 9615 89
all 9616
imp 9617 89
imp 9618 6122
all 9619
all 9620
all 9621
all 9622
all 9623
+ 3229 301
s 9625
* 9626 127
s 9627
= 1328 9628
imp 9629 89
all 9630
imp 9631 89
* 1 9628
+ 9633 313
= 142 9634
imp 9635 89
all 9636
imp 9637 89
imp 9638 89
imp 9632 9639
imp 9640 89
* 9626 5
s 9642
= 287 9643
imp 9644 89
all 9645
imp 9646 89
* 1 9643
+ 9648 285
= 17 9649
imp 9650 89
all 9651
imp 9652 89
imp 9653 89
imp 9647 9654
imp 9655 89
imp 9656 89
imp 9641 9657
imp 9658 89
imp 9659 89
imp 9624 9660
imp 9661 89
imp 9662 89
imp 284 9663
imp 9664 89
imp 9665 89
imp 269 9666
imp 9667 89
imp 9668 89
all 9669
imp 9670 89
imp 9671 89
all 9672
imp 9673 89
imp 9674 89
all 9675
imp 9676 89
imp 9677 89
all 9678
imp 9679 89
+ 3300 3494
= 9681 3497
imp 9682 89
all 9683
imp 9684 89
imp 9685 89
all 9686
imp 9687 89
+ 3313 3494
= 9689 3506
imp 9690 89
all 9691
imp 9692 89
imp 9693 89
all 9694
imp 9695 89
imp 9696 89
imp 9688 9697
imp 9698 89
imp 9680 9699
imp 6148 9700
all 9701
all 9702
all 9703
all 9704
all 9705
imp 9613 9706
all 9707
imp 3234 6323
all 9709
all 9710
all 9711
all 9712
all 9713
imp 9714 3276
imp 9715 89
imp 9716 89
imp 284 9717
imp 9718 89
imp 9719 89
imp 269 9720
imp 9721 89
imp 9722 89
all 9723
imp 9724 89
imp 9725 89
all 9726
imp 9727 89
imp 9728 89
all 9729
imp 9730 89
imp 9731 89
all 9732
imp 9733 89
+ 3300 3173
= 9735 3176
imp 9736 89
all 9737
imp 9738 89
imp 9739 89
all 9740
imp 9741 89
+ 3313 3173
= 9743 3185
imp 9744 89
all 9745
imp 9746 89
imp 9747 89
all 9748
imp 9749 89
imp 9750 89
imp 9742 9751
imp 9752 89
imp 9734 9753
imp 6349 9754
all 9755
all 9756
all 9757
all 9758
all 9759
imp 4822 9760
all 9761
all 9762
spec 3336 301 3618
spec 9763 285 9764
spec 9708 127 9765
spec 9565 17 9766
mp 8678 9767 3618
spec 9406 285 9768
spec 9309 127 9769
spec 9149 17 9770
spec 8992 5 9771
spec 8834 1 9772
mp 8678 9773 3618
imp 6824 4307
all 9775
all 9776
all 9777
all 9778
all 9779
imp 9780 6861
imp 9781 89
imp 9782 89
imp 284 9783
imp 9784 89
imp 9785 89
imp 269 9786
imp 9787 89
imp 9788 89
all 9789
imp 9790 89
imp 9791 89
all 9792
imp 9793 89
imp 9794 89
all 9795
imp 9796 89
imp 9797 89
all 9798
imp 9799 89
+ 285 285
= 2399 1
* 6908 285
* 6908 313
= 9804 1
* 51 285
+ 9806 9806
* 51 313
+ 9808 9808
= 9809 1
+ 285 9806
+ 313 9808
+ 313 1
= 9812 9813
spec 56 285 3618
refl 9811
law 9816
subst 9814 9806 285 9815 9817
+ 1 9808
= 9809 9819
refl 9807
law 9821
subst 9820 9806 285 9815 9822
subst 9810 9811 9801 9818 9823
spec 6932 285 6939
subst 9805 9807 9801 9824 9825
* 1 313
= 2399 9827
refl 373
law 9829
subst 9828 253 6908 6959 9830
subst 9802 9803 9801 9826 9831
subst 9800 373 9801 9832 3618
mp 8614 9774 9833
subst 8547 127 0 3618 9834
mp 8522 3618 3618
intro 9836
intro 9837
mp 8524 9835 9838
intro 9839
dne 9840
subst 8482 8484 0 8503 9841
subst 8454 1 1 5111 9842
mp 8446 8475 9843
mp 8409 8438 9844
= 254 361
imp 9846 89
all 9847
imp 9848 89
= 254 377
imp 9850 89
all 9851
imp 9852 89
= 1246 8014
imp 9854 89
all 9855
imp 9856 89
+ 8019 320
= 142 9858
imp 9859 89
all 9860
imp 9861 89
imp 9862 89
imp 9857 9863
imp 9864 89
imp 9865 8091
imp 9866 89
imp 9867 89
imp 8009 9868
imp 9869 89
imp 9870 89
imp 284 9871
imp 9872 89
imp 9873 89
imp 269 9874
imp 9875 89
imp 9876 89
all 9877
imp 9878 89
imp 9879 89
all 9880
imp 9881 89
imp 9882 89
all 9883
imp 9884 89
imp 9885 89
all 9886
imp 9887 89
= 312 377
imp 9889 89
all 9890
imp 9891 89
imp 2744 89
imp 9892 9893
imp 9894 89
imp 9888 9895
imp 9853 9896
imp 8169 2271
imp 7117 9898
all 9899
imp 4822 1409
imp 7121 9901
all 9902
all 9903
spec 3613 301 3618
spec 9904 373 9905
spec 9900 5 9906
spec 9897 1 9907
spec 7261 301 7266
mp 7256 9909 7268
spec 7279 301 7280
mp 7277 9911 7282
mp 4834 9912 3618
mp 9849 9910 9913
mp 9849 9908 9914
mp 4260 9915 3618
mp 369 3618 3618
intro 9917
intro 9918
mp 371 9916 9919
intro 9920
dne 9921
mp 369 9845 9922
mp 2650 9923 4837
= 287 8014
imp 9925 89
all 9926
imp 9927 89
+ 8019 285
= 142 9929
imp 9930 89
all 9931
imp 9932 89
imp 9933 89
imp 9928 9934
imp 9935 89
= 1328 8029
imp 9937 89
all 9938
imp 9939 89
+ 8034 313
= 17 9941
imp 9942 89
all 9943
imp 9944 89
imp 9945 89
imp 9940 9946
imp 9947 89
imp 9948 89
imp 9936 9949
imp 9950 89
imp 9951 89
imp 8009 9952
imp 9953 89
imp 9954 89
imp 284 9955
imp 9956 89
imp 9957 89
imp 269 9958
imp 9959 89
imp 9960 89
all 9961
imp 9962 89
imp 9963 89
all 9964
imp 9965 89
imp 9966 89
all 9967
imp 9968 89
imp 9969 89
all 9970
imp 9971 89
+ 127 378
+ 313 380
= 9973 9974
imp 9975 89
all 9976
imp 9977 89
imp 9978 89
all 9979
imp 9980 89
+ 142 3047
= 9982 3109
imp 9983 89
all 9984
imp 9985 89
imp 9986 89
all 9987
imp 9988 89
imp 2744 634
imp 9892 9990
imp 9989 9991
spec 8435 5 8436
spec 9992 142 9993
+ 2931 378
= 9995 9974
imp 9996 89
all 9997
imp 9998 89
imp 9999 89
all 10000
imp 10001 89
+ 2931 380
= 9973 10003
imp 10004 89
all 10005
imp 10006 89
imp 10007 89
all 10008
imp 10009 89
+ 8525 3049
= 9982 10011
imp 10012 89
all 10013
imp 10014 89
imp 10015 89
all 10016
imp 10017 89
+ 8525 3047
= 10019 3109
imp 10020 89
all 10021
imp 10022 89
imp 10023 89
all 10024
imp 10025 89
imp 10026 9989
imp 10018 10027
+ 285 2272
= 10029 2275
imp 10030 89
all 10031
imp 10032 89
imp 10033 89
all 10034
imp 10035 89
= 10029 2284
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
all 10041
imp 10042 89
imp 8431 10043
imp 10036 10044
all 10045
= 7356 1413
imp 10047 89
all 10048
imp 10049 89
imp 10050 89
all 10051
imp 10052 89
imp 5040 7363
imp 10053 10054
all 10055
all 10056
spec 1681 301 3618
spec 10057 5 10058
spec 10046 2983 10059
spec 10028 142 10060
= 9995 381
imp 10062 89
all 10063
imp 10064 89
imp 10065 89
all 10066
imp 10067 89
= 8455 10011
imp 10069 89
all 10070
imp 10071 89
imp 10072 89
all 10073
imp 10074 89
imp 10026 10075
spec 8472 2983 8473
spec 10076 5 10077
= 8455 3062
imp 10079 89
all 10080
imp 10081 89
imp 10082 89
all 10083
imp 10084 89
+ 5146 2983
* 374 2910
+ 5146 10087
= 10088 1
+ 1939 1939
+ 1939 10090
= 1 10087
= 10087 1
* 6975 1939
* 6975 2910
= 10095 1
* 51 1939
* 6908 1939
+ 10097 10098
* 51 2910
* 6908 2910
+ 10100 10101
= 10102 1
+ 1939 10098
+ 2910 10101
+ 2910 1
= 10105 10106
= 10101 1
+ 10097 10097
+ 10100 10100
= 10110 1
+ 1939 10097
+ 2910 10100
= 10113 10106
spec 56 1939 3618
refl 10112
law 10116
subst 10114 10097 1939 10115 10117
+ 1 10100
= 10110 10119
refl 10109
law 10121
subst 10120 10097 1939 10115 10122
subst 10111 10112 10090 10118 10123
spec 6932 1939 6939
subst 10108 10109 10090 10124 10125
refl 10104
law 10127
subst 10107 10098 10090 10126 10128
+ 1 10101
= 10102 10130
refl 10099
law 10132
subst 10131 10097 1939 10115 10133
subst 10103 10104 10091 10129 10134
spec 7006 1939 7007
subst 10096 10099 10091 10135 10136
* 1 2910
= 10087 10138
refl 2983
law 10140
subst 10139 374 6975 7091 10141
subst 10093 10094 10091 10137 10142
subst 10092 2983 10091 10143 10141
+ 0 10091
spec 3 10091 3618
+ 0 2983
+ 0 10087
= 10148 2
refl 10147
law 10150
subst 10149 2983 10091 10143 10151
+ 1 10087
= 10088 10153
refl 10086
law 10155
subst 10154 5146 0 7495 10156
subst 10089 10147 10145 10152 10157
subst 10089 10145 10091 10146 10158
subst 10089 10091 2983 10144 10159
mp 8512 3618 3618
intro 10161
intro 10162
mp 8524 9835 10163
intro 10164
dne 10165
subst 10085 10086 2983 10160 10166
subst 10026 5 5 7471 10167
mp 10068 10078 10168
mp 10010 10061 10169
+ 2932 378
+ 7651 380
= 10171 10172
imp 10173 89
all 10174
imp 10175 89
imp 10176 89
all 10177
imp 10178 89
+ 17 8525
+ 10180 3047
+ 17 320
+ 10182 3049
= 10181 10183
imp 10184 89
all 10185
imp 10186 89
imp 10187 89
all 10188
imp 10189 89
= 10019 3077
imp 10191 89
all 10192
imp 10193 89
imp 10194 89
all 10195
imp 10196 89
imp 10190 10197
+ 17 8966
+ 10199 2272
+ 1554 2274
= 10200 10201
imp 10202 89
all 10203
imp 10204 89
imp 10205 89
all 10206
imp 10207 89
+ 8966 2272
= 10209 2275
imp 10210 89
all 10211
imp 10212 89
imp 10213 89
all 10214
imp 10215 89
imp 10208 10216
all 10217
+ 1551 1410
+ 1554 1412
= 10219 10220
imp 10221 89
all 10222
imp 10223 89
imp 10224 89
all 10225
imp 10226 89
imp 10227 10053
all 10228
all 10229
spec 1576 301 3618
spec 10230 2983 10231
spec 10218 142 10232
spec 10198 51 10233
= 8439 10172
imp 10235 89
all 10236
imp 10237 89
imp 10238 89
all 10239
imp 10240 89
= 10171 8402
imp 10242 89
all 10243
imp 10244 89
imp 10245 89
all 10246
imp 10247 89
+ 51 8525
+ 10249 3047
= 10250 7850
imp 10251 89
all 10252
imp 10253 89
imp 10254 89
all 10255
imp 10256 89
= 10250 3109
imp 10258 89
all 10259
imp 10260 89
imp 10261 89
all 10262
imp 10263 89
imp 8454 10264
imp 10257 10265
+ 51 142
+ 51 8966
+ 10268 2272
= 10269 2275
imp 10270 89
all 10271
imp 10272 89
imp 10273 89
all 10274
imp 10275 89
= 10269 2284
imp 10277 89
all 10278
imp 10279 89
imp 10280 89
all 10281
imp 10282 89
imp 8431 10283
imp 10276 10284
all 10285
spec 10057 2984 10058
spec 10286 0 10287
spec 10266 10267 10288
+ 5146 3049
= 8455 10290
imp 10291 89
all 10292
imp 10293 89
imp 10294 89
all 10295
imp 10296 89
refl 2984
law 10298
+ 5146 378
+ 2932 380
= 10300 10301
imp 10302 89
all 10303
imp 10304 89
imp 10305 89
all 10306
imp 10307 89
+ 5146 3047
= 10309 3109
imp 10310 89
all 10311
imp 10312 89
imp 10313 89
all 10314
imp 10315 89
imp 10316 10297
spec 8472 5146 8473
spec 10317 2984 10318
+ 1939 3047
+ 10249 3049
= 10320 10321
imp 10322 89
all 10323
imp 10324 89
imp 10325 89
all 10326
imp 10327 89
+ 7421 3047
+ 2984 3049
= 10329 10330
imp 10331 89
all 10332
imp 10333 89
imp 10334 89
all 10335
imp 10336 89
imp 9442 10337
+ 2910 2272
+ 2984 2274
= 10339 10340
imp 10341 89
all 10342
imp 10343 89
imp 10344 89
all 10345
imp 10346 89
imp 9613 10347
all 10348
+ 2910 1410
+ 2984 1412
= 10350 10351
imp 10352 89
all 10353
imp 10354 89
imp 10355 89
all 10356
imp 10357 89
imp 4822 10358
all 10359
all 10360
spec 3012 301 3618
spec 10361 285 10362
spec 10349 127 10363
spec 10338 17 10364
mp 8678 10365 3618
subst 10328 127 0 3618 10366
mp 10308 10319 10367
subst 10297 2984 2984 10299 10368
subst 10264 5146 0 7495 10369
mp 10248 10289 10370
+ 7651 378
= 10372 8402
imp 10373 89
all 10374
imp 10375 89
imp 10376 89
all 10377
imp 10378 89
+ 7653 3047
= 10380 3109
imp 10381 89
all 10382
imp 10383 89
imp 10384 89
all 10385
imp 10386 89
+ 7653 3049
= 8455 10388
imp 10389 89
all 10390
imp 10391 89
imp 10392 89
all 10393
imp 10394 89
imp 10387 10395
spec 8472 10267 8473
spec 10396 0 10397
= 286 1
+ 142 51
+ 285 1
+ 1 285
= 10401 10402
spec 15 142 3618
spec 10403 51 10404
+ 285 51
= 1 10406
= 10406 1
+ 142 0
s 10409
+ 285 0
s 10411
= 10412 208
add0 142
law 10414
refl 10410
law 10416
subst 10413 10409 142 10415 10417
addS 142 0
law 10419
subst 10408 10410 292 10418 10420
refl 10400
law 10422
subst 10407 10400 292 10421 10423
subst 10399 10400 10267 10405 10424
subst 7980 292 10267 10425 3618
+ 361 5653
+ 0 2651
= 10427 10428
imp 10429 89
all 10430
imp 10431 89
+ 377 378
= 10433 8402
imp 10434 89
all 10435
imp 10436 89
imp 10437 89
spec 10438 0 3618
+ 301 5450
* 301 51
+ 0 10441
= 10440 10442
spec 10430 51 3618
= 10427 1
* 361 51
+ 0 10446
= 1 10447
= 10447 1
+ 0 301
spec 3 301 3618
= 10447 2
spec 53 301 3618
refl 10442
law 10454
subst 10452 10441 301 10453 10455
subst 10449 10450 301 10451 10456
subst 10448 10442 301 10457 10455
+ 301 0
add0 301
law 10460
= 10427 7952
mul0 301
law 10463
refl 10440
law 10465
subst 10462 5450 0 10464 10466
subst 10445 10459 301 10461 10467
subst 10445 301 10442 10458 10468
mp 10443 10444 10469
intro 10470
mp 10432 10439 10471
intro 10472
subst 8462 301 10267 10426 10473
subst 10387 0 0 7819 10474
mp 10379 10398 10475
mp 10241 10371 10476
mp 10179 10234 10477
mp 10002 10170 10478
mp 9981 9994 10479
mp 365 3618 3618
intro 10481
intro 10482
mp 371 9916 10483
intro 10484
dne 10485
mp 365 10480 10486
= 1328 5
imp 10488 89
all 10489
imp 10490 89
= 1 361
refl 301
law 10493
subst 10492 301 292 3618 10494
spec 107 292 3618
subst 10491 292 301 10495 10496
mp 6824 10487 10497
subst 9972 5 142 10498 3618
subst 8400 1 0 9924 10499
mp 4641 8377 10500
mp 4605 3618 10501
intro 10502
gen 10503
mp 4262 3618 10504
intro 10505
dne 10506
mp 4486 3618 10507
intro 10508
gen 10509
mp 4265 4349 10510
intro 10511
dne 10512
intro 10513
+ 127 3581
+ 0 1937
= 10515 10516
imp 10517 89
all 10518
imp 10519 89
imp 10520 89
all 10521
imp 10522 89
+ 142 3301
= 10524 3315
imp 10525 89
all 10526
imp 10527 89
imp 10528 89
all 10529
imp 10530 89
= 312 301
imp 10532 89
all 10533
imp 10534 89
imp 1936 634
imp 10535 10536
imp 10531 10537
= 9973 392
imp 10539 89
all 10540
imp 10541 89
imp 10542 89
all 10543
imp 10544 89
imp 369 119
imp 365 10546
imp 10545 10547
all 10548
spec 1627 320 3618
spec 10549 5 10550
spec 10538 0 10551
= 2390 17
imp 10553 89
all 10554
imp 10555 89
= 1937 5
imp 10557 89
all 10558
imp 10559 89
+ 17 3301
= 10561 10428
imp 10562 89
all 10563
imp 10564 89
imp 10565 89
all 10566
imp 10567 89
imp 10560 10568
spec 1584 320 3618
spec 10569 5 10570
* 17 253
= 2390 10572
imp 10573 89
all 10574
imp 10575 89
imp 10576 10556
imp 10556 10576
imp 10578 89
imp 10577 10579
= 59 301
imp 10581 89
all 10582
imp 10583 89
= 59 253
imp 10585 89
all 10586
imp 10587 89
imp 10588 1825
imp 10584 10589
all 10590
imp 752 10589
all 10592
* 127 253
= 59 10594
imp 10595 89
all 10596
imp 10597 89
imp 10598 873
imp 873 10598
imp 10600 89
imp 10599 10601
imp 10602 89
imp 10593 10603
= 59 161
imp 10605 89
all 10606
imp 10607 89
imp 10608 946
imp 946 10608
imp 10610 89
imp 10609 10611
imp 10612 89
imp 1851 10613
all 10614
spec 1863 5 3618
spec 10615 253 10616
spec 10604 320 10617
= 2390 253
imp 10619 89
all 10620
imp 10621 89
imp 10622 89
imp 10591 10623
imp 10623 10591
imp 10625 89
imp 10624 10626
= 254 294
imp 10628 89
all 10629
imp 10630 89
= 1 294
imp 1869 10632
imp 10584 10633
all 10634
imp 10635 89
imp 10631 10636
imp 10637 89
= 254 301
imp 10639 89
all 10640
imp 10641 89
= 59 361
imp 10643 89
all 10644
imp 10645 89
= 1 301
imp 1869 10647
imp 10646 10648
all 10649
imp 10650 89
imp 10642 10651
imp 10652 89
imp 10646 1826
all 10654
imp 10560 89
imp 10655 10656
imp 10656 10655
imp 10658 89
imp 10657 10659
imp 10660 89
imp 10653 10661
spec 1883 320 3618
spec 10662 253 10663
mp 10638 10664 3618
mp 10625 3618 3618
intro 10666
intro 10667
mp 10627 10665 10668
intro 10669
dne 10670
= 6893 253
imp 10672 89
all 10673
imp 10674 89
= 3620 301
imp 10676 89
all 10677
imp 10678 89
+ 301 1
= 10680 5
imp 10681 89
all 10682
imp 10683 89
imp 10684 3632
imp 10679 10685
spec 7974 320 7975
spec 10686 253 10687
mp 4344 10688 3618
= 253 0
imp 10690 89
imp 207 10684
imp 10560 10692
spec 1515 320 3618
spec 10693 253 10694
mp 10622 10695 3618
= 0 253
= 246 253
imp 10698 89
all 10699
imp 10700 89
imp 250 8117
spec 204 0 3618
spec 10702 253 10703
spec 444 51 3618
mp 10701 10704 10705
= 1 253
subst 10707 253 0 3618 7990
mp 10697 10706 10708
intro 10709
mp 10691 10696 10710
mp 10675 10689 10711
mp 7950 7951 10712
intro 10713
mp 10623 10671 10714
mp 10591 10618 10715
mp 10577 3618 3618
intro 10717
intro 10718
mp 10580 10716 10719
intro 10720
dne 10721
* 253 5
= 2230 1
+ 5 5
= 1 10572
= 10572 1
* 5 6908
* 17 6908
= 10729 1
* 5 51
+ 10731 10731
+ 3027 3027
= 10733 1
+ 5 10731
+ 17 3027
= 10736 25
spec 53 5 3618
refl 10735
law 10739
subst 10737 10731 5 10738 10740
+ 1 3027
= 10733 10742
refl 10732
law 10744
subst 10743 10731 5 10738 10745
subst 10734 10735 10725 10741 10746
* 17 246
+ 3027 70
= 10748 10749
* 127 8
+ 163 489
= 10751 10752
all 10753
spec 74 5 3618
spec 10754 51 10755
spec 10750 51 10756
subst 10730 10732 10725 10747 10757
= 10572 70
refl 3356
law 10760
subst 10759 253 6908 6959 10761
subst 10727 10728 10725 10758 10762
subst 10726 3356 10725 10763 10761
* 6908 5
* 6908 17
= 10766 1
+ 270 270
* 51 17
+ 10769 10769
= 10770 1
+ 5 270
+ 17 10769
= 10773 25
spec 56 5 3618
refl 10772
law 10776
subst 10774 270 5 10775 10777
+ 1 10769
= 10770 10779
refl 10768
law 10781
subst 10780 270 5 10775 10782
subst 10771 10772 10725 10778 10783
spec 6932 5 6939
subst 10767 10768 10725 10784 10785
* 1 17
= 2230 10787
refl 10723
law 10789
subst 10788 253 6908 6959 10790
subst 10724 10765 10725 10786 10791
subst 10724 10725 3356 10764 10792
+ 2218 3581
= 10794 10516
imp 10795 89
all 10796
imp 10797 89
imp 10798 89
all 10799
imp 10800 89
imp 10568 10560
spec 1549 320 3618
spec 10802 10723 10803
+ 0 3581
= 10805 3583
imp 10806 89
all 10807
imp 10808 89
imp 10809 89
all 10810
imp 10811 89
+ 0 3301
= 10813 3315
imp 10814 89
all 10815
imp 10816 89
imp 10817 89
all 10818
imp 10819 89
imp 10820 10568
= 8401 381
imp 10822 89
all 10823
imp 10824 89
imp 10825 89
all 10826
imp 10827 89
imp 10545 10828
all 10829
spec 557 320 3618
spec 10830 0 10831
spec 10821 10723 10832
= 246 3447
imp 10834 89
all 10835
imp 10836 89
+ 3452 0
= 17 10838
imp 10839 89
all 10840
imp 10841 89
imp 10842 89
imp 10837 10843
imp 10844 89
imp 10845 89
imp 3445 10846
imp 10847 89
imp 10848 89
imp 1920 10849
imp 10850 89
imp 10851 89
imp 3415 10852
imp 10853 89
imp 10854 89
all 10855
imp 10856 89
imp 10857 89
all 10858
imp 10859 89
imp 10860 89
all 10861
imp 10862 89
imp 365 3371
all 10864
all 10865
= 1246 3447
imp 10867 89
all 10868
imp 10869 89
+ 3452 320
= 17 10871
imp 10872 89
all 10873
imp 10874 89
imp 10875 89
imp 10870 10876
imp 10877 89
imp 10878 89
imp 10866 10879
imp 10880 89
imp 10881 89
imp 2473 10882
imp 10883 89
imp 10884 89
all 10885
imp 10886 89
imp 10887 89
all 10888
imp 10889 89
imp 2733 1887
+ 380 127
= 10892 1886
imp 10893 89
all 10894
imp 10895 89
imp 10896 89
imp 9892 10897
imp 10898 89
imp 2740 10899
imp 10900 89
imp 10891 10901
imp 10902 89
= 1398 0
+ 802 1393
= 1 10905
imp 10904 10906
= 246 1173
imp 10908 89
all 10909
imp 10910 89
+ 1412 5
+ 1939 1398
= 10912 10913
imp 10914 89
all 10915
imp 10916 89
imp 10917 89
imp 5062 10918
imp 10919 89
imp 10911 10920
imp 10921 89
imp 10907 10922
imp 10923 89
imp 10924 1968
imp 10925 89
imp 10926 89
all 10927
imp 10928 89
imp 790 10929
imp 8421 10930
all 10931
all 10932
= 246 1248
imp 10934 89
all 10935
imp 10936 89
+ 1253 0
= 17 10938
imp 10939 89
all 10940
imp 10941 89
imp 10942 89
imp 10937 10943
imp 10944 89
imp 10945 89
imp 10933 10946
imp 10947 89
imp 10948 89
imp 1920 10949
imp 10950 89
imp 10951 89
imp 10903 10952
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
= 1246 1231
imp 10964 89
all 10965
imp 10966 89
+ 1236 320
= 142 10968
imp 10969 89
all 10970
imp 10971 89
imp 10972 89
imp 10967 10973
imp 10974 89
imp 10975 2187
imp 10976 89
imp 10977 89
imp 3208 10978
imp 10979 89
imp 10980 89
imp 284 10981
imp 10982 89
imp 10983 89
imp 269 10984
imp 10985 89
imp 10986 89
all 10987
imp 10988 89
imp 10989 89
all 10990
imp 10991 89
imp 10992 89
all 10993
imp 10994 89
imp 10995 89
all 10996
imp 10997 89
+ 389 2651
= 10813 10999
imp 11000 89
all 11001
imp 11002 89
imp 11003 89
all 11004
imp 11005 89
imp 10998 11006
imp 10963 11007
imp 10890 11008
imp 8421 3371
all 11010
all 11011
= 1228 1248
imp 11013 89
all 11014
imp 11015 89
+ 1253 294
= 17 11017
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
imp 11016 11022
imp 11023 89
imp 11024 89
imp 11012 11025
imp 11026 89
imp 11027 89
imp 2473 11028
imp 11029 89
imp 11030 89
all 11031
imp 11032 89
imp 11033 89
all 11034
imp 11035 89
= 377 0
imp 11037 1887
= 312 1393
imp 11039 89
all 11040
imp 11041 89
+ 3049 127
= 11043 1886
imp 11044 89
all 11045
imp 11046 89
imp 11047 89
imp 11042 11048
imp 11049 89
imp 5023 11050
imp 11051 89
imp 11038 11052
imp 11053 89
= 1173 0
+ 802 1398
= 1 11056
imp 11055 11057
= 246 1178
imp 11059 89
all 11060
imp 11061 89
+ 5046 5
+ 1939 1173
= 11063 11064
imp 11065 89
all 11066
imp 11067 89
imp 11068 89
imp 1186 11069
imp 11070 89
imp 11062 11071
imp 11072 89
imp 11058 11073
imp 11074 89
imp 11075 1968
imp 11076 89
imp 11077 89
all 11078
imp 11079 89
imp 790 11080
imp 2264 11081
all 11082
all 11083
= 246 8641
imp 11085 89
all 11086
imp 11087 89
+ 8646 0
= 17 11089
imp 11090 89
all 11091
imp 11092 89
imp 11093 89
imp 11088 11094
imp 11095 89
imp 11096 89
imp 11084 11097
imp 11098 89
imp 11099 89
imp 1920 11100
imp 11101 89
imp 11102 89
imp 11054 11103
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
= 1328 8626
imp 11115 89
all 11116
imp 11117 89
+ 8631 313
= 142 11119
imp 11120 89
all 11121
imp 11122 89
imp 11123 89
imp 11118 11124
imp 11125 89
= 287 8641
imp 11127 89
all 11128
imp 11129 89
+ 8646 285
= 17 11131
imp 11132 89
all 11133
imp 11134 89
imp 11135 89
imp 11130 11136
imp 11137 89
imp 11138 89
imp 11126 11139
imp 11140 89
imp 11141 89
imp 8624 11142
imp 11143 89
imp 11144 89
imp 284 11145
imp 11146 89
imp 11147 89
imp 269 11148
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
+ 2218 380
= 8439 11163
imp 11164 89
all 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
imp 11162 11170
imp 11114 11171
imp 11036 11172
all 11173
imp 2264 3371
all 11175
all 11176
= 4606 8641
imp 11178 89
all 11179
imp 11180 89
+ 8646 301
= 17 11182
imp 11183 89
all 11184
imp 11185 89
imp 11186 89
imp 11181 11187
imp 11188 89
imp 11189 89
imp 11177 11190
imp 11191 89
imp 11192 89
imp 2473 11193
imp 11194 89
imp 11195 89
all 11196
imp 11197 89
imp 11198 89
all 11199
imp 11200 89
imp 3416 1887
+ 2274 127
= 11203 1886
imp 11204 89
all 11205
imp 11206 89
imp 11207 89
imp 7160 11208
imp 11209 89
imp 3423 11210
imp 11211 89
imp 11202 11212
imp 11213 89
= 1178 0
+ 802 1173
= 1 11216
imp 11215 11217
= 246 1190
imp 11219 89
all 11220
imp 11221 89
+ 1193 5
+ 1939 1178
= 11223 11224
imp 11225 89
all 11226
imp 11227 89
imp 11228 89
imp 3849 11229
imp 11230 89
imp 11222 11231
imp 11232 89
imp 11218 11233
imp 11234 89
imp 11235 1968
imp 11236 89
imp 11237 89
all 11238
imp 11239 89
imp 790 11240
imp 1402 11241
all 11242
all 11243
= 1328 8705
imp 11245 89
all 11246
imp 11247 89
+ 8710 313
= 17 11249
imp 11250 89
all 11251
imp 11252 89
imp 11253 89
imp 11248 11254
imp 11255 89
imp 11256 89
imp 11244 11257
imp 11258 89
imp 11259 89
imp 1920 11260
imp 11261 89
imp 11262 89
imp 11214 11263
imp 11264 89
imp 11265 89
all 11266
imp 11267 89
imp 11268 89
all 11269
imp 11270 89
imp 11271 89
all 11272
imp 11273 89
= 1328 8690
imp 11275 89
all 11276
imp 11277 89
+ 8695 313
= 142 11279
imp 11280 89
all 11281
imp 11282 89
imp 11283 89
imp 11278 11284
imp 11285 89
imp 11286 9419
imp 11287 89
imp 11288 89
imp 8688 11289
imp 11290 89
imp 11291 89
imp 284 11292
imp 11293 89
imp 11294 89
imp 269 11295
imp 11296 89
imp 11297 89
all 11298
imp 11299 89
imp 11300 89
all 11301
imp 11302 89
imp 11303 89
all 11304
imp 11305 89
imp 11306 89
all 11307
imp 11308 89
+ 2218 3049
= 9982 11310
imp 11311 89
all 11312
imp 11313 89
imp 11314 89
all 11315
imp 11316 89
imp 11309 11317
imp 11274 11318
imp 11201 11319
all 11320
all 11321
imp 1402 3371
all 11323
all 11324
imp 11325 11257
imp 11326 89
imp 11327 89
imp 2473 11328
imp 11329 89
imp 11330 89
all 11331
imp 11332 89
imp 11333 89
all 11334
imp 11335 89
imp 10904 1887
= 312 1173
imp 11338 89
all 11339
imp 11340 89
+ 1412 127
= 11342 1886
imp 11343 89
all 11344
imp 11345 89
imp 11346 89
imp 11341 11347
imp 11348 89
imp 10911 11349
imp 11350 89
imp 11337 11351
imp 11352 89
= 1190 0
+ 802 1178
= 1 11355
imp 11354 11356
= 246 3229
imp 11358 89
all 11359
imp 11360 89
+ 3855 5
+ 1939 1190
= 11362 11363
imp 11364 89
all 11365
imp 11366 89
imp 11367 89
imp 3490 11368
imp 11369 89
imp 11361 11370
imp 11371 89
imp 11357 11372
imp 11373 89
imp 11374 1968
imp 11375 89
imp 11376 89
all 11377
imp 11378 89
imp 790 11379
imp 5058 11380
all 11381
all 11382
= 1328 8861
imp 11384 89
all 11385
imp 11386 89
+ 8866 313
= 17 11388
imp 11389 89
all 11390
imp 11391 89
imp 11392 89
imp 11387 11393
imp 11394 89
imp 11395 89
imp 11383 11396
imp 11397 89
imp 11398 89
imp 1920 11399
imp 11400 89
imp 11401 89
imp 11353 11402
imp 11403 89
imp 11404 89
all 11405
imp 11406 89
imp 11407 89
all 11408
imp 11409 89
imp 11410 89
all 11411
imp 11412 89
imp 3482 4688
all 11414
all 11415
all 11416
all 11417
all 11418
imp 11419 3560
imp 11420 89
imp 11421 89
imp 284 11422
imp 11423 89
imp 11424 89
imp 269 11425
imp 11426 89
imp 11427 89
all 11428
imp 11429 89
imp 11430 89
all 11431
imp 11432 89
imp 11433 89
all 11434
imp 11435 89
imp 11436 89
all 11437
imp 11438 89
+ 142 2272
+ 2218 2274
= 11440 11441
imp 11442 89
all 11443
imp 11444 89
imp 11445 89
all 11446
imp 11447 89
imp 11439 11448
imp 11413 11449
imp 11336 11450
all 11451
all 11452
all 11453
imp 11055 1887
= 312 1178
imp 11456 89
all 11457
imp 11458 89
+ 5046 127
= 11460 1886
imp 11461 89
all 11462
imp 11463 89
imp 11464 89
imp 11459 11465
imp 11466 89
imp 11062 11467
imp 11468 89
imp 11455 11469
imp 11470 89
= 3229 0
+ 802 1190
= 1 11473
imp 11472 11474
= 246 3160
imp 11476 89
all 11477
imp 11478 89
+ 3496 5
+ 1939 3229
= 11480 11481
imp 11482 89
all 11483
imp 11484 89
imp 11485 89
imp 3168 11486
imp 11487 89
imp 11479 11488
imp 11489 89
imp 11475 11490
imp 11491 89
imp 11492 1968
imp 11493 89
imp 11494 89
all 11495
imp 11496 89
imp 790 11497
imp 365 11498
all 11499
all 11500
imp 11501 3461
imp 11502 89
imp 11503 89
imp 1920 11504
imp 11505 89
imp 11506 89
imp 11471 11507
imp 11508 89
imp 11509 89
all 11510
imp 11511 89
imp 11512 89
all 11513
imp 11514 89
imp 11515 89
all 11516
imp 11517 89
imp 3482 4796
all 11519
all 11520
all 11521
all 11522
all 11523
imp 11524 3560
imp 11525 89
imp 11526 89
imp 284 11527
imp 11528 89
imp 11529 89
imp 269 11530
imp 11531 89
imp 11532 89
all 11533
imp 11534 89
imp 11535 89
all 11536
imp 11537 89
imp 11538 89
all 11539
imp 11540 89
imp 11541 89
all 11542
imp 11543 89
+ 2218 1412
= 7356 11545
imp 11546 89
all 11547
imp 11548 89
imp 11549 89
all 11550
imp 11551 89
imp 11544 11552
imp 11518 11553
imp 3398 11554
all 11555
all 11556
all 11557
all 11558
= 254 320
imp 11560 89
all 11561
imp 11562 89
+ 253 285
= 11564 313
imp 11563 11565
= 7822 253
imp 11567 89
all 11568
imp 11569 89
imp 11570 1885
imp 11571 89
imp 11566 11572
imp 11573 89
= 2390 320
imp 11575 89
all 11576
imp 11577 89
= 1937 294
imp 11579 89
all 11580
imp 11581 89
imp 10631 11560
imp 10675 206
imp 11584 89
imp 11583 11585
imp 11586 89
imp 11215 1887
= 312 1190
imp 11589 89
all 11590
imp 11591 89
+ 1193 127
= 11593 1886
imp 11594 89
all 11595
imp 11596 89
imp 11597 89
imp 11592 11598
imp 11599 89
imp 11222 11600
imp 11601 89
imp 11588 11602
imp 11603 89
= 3160 0
imp 11605 3418
= 246 3172
imp 11607 89
all 11608
imp 11609 89
+ 3175 5
= 11611 3425
imp 11612 89
all 11613
imp 11614 89
imp 11615 89
imp 4164 11616
imp 11617 89
imp 11610 11618
imp 11619 89
imp 11606 11620
imp 11621 89
imp 11622 1968
imp 11623 89
imp 11624 89
all 11625
imp 11626 89
imp 790 11627
imp 365 11628
all 11629
all 11630
imp 11631 3461
imp 11632 89
imp 11633 89
imp 1920 11634
imp 11635 89
imp 11636 89
imp 11604 11637
imp 11638 89
imp 11639 89
all 11640
imp 11641 89
imp 11642 89
all 11643
imp 11644 89
imp 11645 89
all 11646
imp 11647 89
imp 3482 5512
all 11649
all 11650
all 11651
all 11652
all 11653
imp 11654 3560
imp 11655 89
imp 11656 89
imp 284 11657
imp 11658 89
imp 11659 89
imp 269 11660
imp 11661 89
imp 11662 89
all 11663
imp 11664 89
imp 11665 89
all 11666
imp 11667 89
imp 11668 89
all 11669
imp 11670 89
imp 11671 89
all 11672
imp 11673 89
+ 142 5044
+ 2218 5046
= 11675 11676
imp 11677 89
all 11678
imp 11679 89
imp 11680 89
all 11681
imp 11682 89
imp 11674 11683
imp 11648 11684
imp 3398 11685
all 11686
all 11687
all 11688
all 11689
all 11690
imp 11587 11691
imp 10631 11692
imp 11582 11693
imp 10642 11694
= 2651 17
imp 11696 89
all 11697
imp 11698 89
imp 3482 5716
all 11700
all 11701
all 11702
all 11703
all 11704
imp 11705 3560
imp 11706 89
imp 11707 89
imp 284 11708
imp 11709 89
imp 11710 89
imp 269 11711
imp 11712 89
imp 11713 89
all 11714
imp 11715 89
imp 11716 89
all 11717
imp 11718 89
imp 11719 89
all 11720
imp 11721 89
imp 11722 89
all 11723
imp 11724 89
+ 2218 1193
= 7422 11726
imp 11727 89
all 11728
imp 11729 89
imp 11730 89
all 11731
imp 11732 89
imp 11725 11733
imp 3478 11734
imp 3398 11735
all 11736
all 11737
all 11738
all 11739
all 11740
imp 3351 11741
imp 1868 11742
imp 11699 11743
imp 9849 11744
all 11745
spec 3604 320 3618
spec 11746 313 11747
spec 11695 285 11748
spec 7261 320 7266
mp 7256 11750 7268
spec 7279 320 7280
mp 7277 11752 7282
mp 4344 11753 3618
mp 10631 11751 11754
mp 10631 11749 11755
mp 11578 11756 3618
mp 11563 11757 3618
mp 11574 11758 3618
spec 11559 142 11759
spec 11454 127 11760
spec 11322 0 11761
spec 11174 5 11762
spec 11009 1 11763
mp 3398 11764 3618
mp 10863 11765 3618
mp 3580 11766 3618
mp 10812 10833 11767
mp 10801 10804 11768
subst 10560 10723 3356 10793 11769
mp 10576 10722 11770
mp 10556 10571 11771
mp 10523 10552 11772
= 7 294
imp 11774 89
all 11775
imp 11776 89
imp 11777 89
imp 2732 11778
imp 1936 89
imp 10535 11780
imp 11781 89
imp 10998 11782
imp 10642 11783
imp 11162 372
imp 9849 11785
all 11786
imp 8421 9893
imp 11788 89
imp 4333 11789
imp 9853 11790
all 11791
all 11792
spec 3613 320 3618
spec 11793 127 11794
spec 11787 5 11795
spec 11784 1 11796
mp 10631 11797 11755
mp 3580 11798 3618
mp 2732 3618 3618
intro 11800
intro 11801
mp 11779 11799 11802
intro 11803
dne 11804
mp 2732 11773 11805
mp 2712 11806 4347
mp 507 10514 11807
mp 4151 3618 11808
intro 11809
gen 11810
mp 3791 3618 11811
intro 11812
dne 11813
mp 4014 3618 11814
intro 11815
gen 11816
mp 3794 3836 11817
intro 11818
dne 11819
mp 3789 3618 11820
intro 11821
gen 11822
mp 3617 3652 11823
intro 11824
dne 11825
intro 11826
intro 11827
intro 11828
intro 11829
intro 11830
intro 11831
intro 11832
gen 11833
gen 11834
gen 11835
gen 11836
gen 11837
intro 11838
= 127 208
imp 11840 89
all 11841
spec 251 17 3618
= 0 17
imp 11844 89
= 2 127
imp 11846 89
all 11847
imp 11848 89
imp 8117 250
imp 112 11850
spec 225 0 3618
spec 11851 17 11852
spec 112 17 3618
mp 11849 11853 11854
subst 206 0 17 3618 7819
mp 482 3618 11856
intro 11857
mp 11845 11855 11858
mp 488 11843 11859
imp 675 89
imp 617 11861
imp 11862 89
imp 1397 3882
all 11864
all 11865
all 11866
all 11867
all 11868
imp 11869 1479
imp 11870 89
imp 11871 89
imp 284 11872
imp 11873 89
imp 11874 89
imp 269 11875
imp 11876 89
imp 11877 89
all 11878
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
= 287 320
imp 11890 89
all 11891
imp 11892 89
imp 2366 89
imp 11893 11894
imp 11895 89
+ 2220 2388
+ 313 2390
= 11897 11898
imp 11899 89
all 11900
imp 11901 89
imp 11902 89
all 11903
imp 11904 89
+ 2231 2388
= 11906 2391
imp 11907 89
all 11908
imp 11909 89
imp 11910 89
all 11911
imp 11912 89
imp 11913 89
imp 11905 11914
imp 11915 89
imp 11916 89
imp 11896 11917
imp 11918 89
imp 11919 89
imp 11889 11920
imp 11921 89
imp 11922 89
all 11923
imp 11924 89
imp 11925 89
all 11926
= 287 8010
imp 11928 89
all 11929
imp 11930 89
+ 376 5044
= 11932 5097
imp 11933 89
all 11934
imp 11935 89
imp 11936 89
all 11937
imp 11938 89
+ 390 5044
= 11940 5047
imp 11941 89
all 11942
imp 11943 89
imp 11944 89
all 11945
imp 11946 89
imp 11947 89
imp 11939 11948
imp 11949 89
imp 11950 89
imp 7237 11951
imp 11952 89
imp 360 11953
imp 345 11954
imp 329 11955
imp 310 11956
imp 11931 11957
all 11958
all 11959
all 11960
all 11961
all 11962
* 330 127
s 11964
= 1246 11965
imp 11966 89
all 11967
imp 11968 89
* 1 11965
+ 11970 320
= 142 11971
imp 11972 89
all 11973
imp 11974 89
imp 11975 89
imp 11969 11976
imp 11977 89
= 1328 2675
imp 11979 89
all 11980
imp 11981 89
+ 2680 313
= 17 11983
imp 11984 89
all 11985
imp 11986 89
imp 11987 89
imp 11982 11988
imp 11989 89
imp 11990 89
imp 11978 11991
imp 11992 89
imp 11993 89
imp 11963 11994
imp 11995 89
imp 11996 89
imp 284 11997
imp 11998 89
imp 11999 89
imp 269 12000
imp 12001 89
imp 12002 89
all 12003
imp 12004 89
imp 12005 89
all 12006
imp 12007 89
imp 12008 89
all 12009
imp 12010 89
imp 12011 89
all 12012
imp 12013 89
= 287 5248
imp 12015 89
all 12016
imp 12017 89
imp 12018 1220
all 12019
all 12020
all 12021
all 12022
all 12023
s 1327
* 12025 127
s 12026
= 1228 12027
imp 12028 89
all 12029
imp 12030 89
* 1 12027
+ 12032 294
= 142 12033
imp 12034 89
all 12035
imp 12036 89
imp 12037 89
imp 12031 12038
imp 12039 89
* 12025 5
s 12041
= 287 12042
imp 12043 89
all 12044
imp 12045 89
* 1 12042
+ 12047 285
= 17 12048
imp 12049 89
all 12050
imp 12051 89
imp 12052 89
imp 12046 12053
imp 12054 89
imp 12055 89
imp 12040 12056
imp 12057 89
imp 12058 89
imp 12024 12059
imp 12060 89
imp 12061 89
imp 284 12062
imp 12063 89
imp 12064 89
imp 269 12065
imp 12066 89
imp 12067 89
all 12068
imp 12069 89
imp 12070 89
all 12071
imp 12072 89
imp 12073 89
all 12074
imp 12075 89
imp 12076 89
all 12077
imp 12078 89
= 1328 294
imp 12080 89
all 12081
imp 12082 89
imp 2716 89
imp 12083 12084
imp 12085 89
+ 2220 3581
+ 320 1937
= 12087 12088
imp 12089 89
all 12090
imp 12091 89
imp 12092 89
all 12093
imp 12094 89
+ 2231 3581
+ 142 1937
= 12096 12097
imp 12098 89
all 12099
imp 12100 89
imp 12101 89
all 12102
imp 12103 89
imp 12104 89
imp 12095 12105
imp 12106 89
imp 12107 89
imp 12086 12108
imp 12109 89
imp 12110 89
imp 3580 12111
imp 12112 89
imp 12113 89
all 12114
imp 12115 89
imp 12116 89
all 12117
imp 12118 89
imp 12079 12119
imp 2101 3882
all 12121
all 12122
all 12123
all 12124
all 12125
imp 12126 2142
imp 12127 89
imp 12128 89
imp 284 12129
imp 12130 89
imp 12131 89
imp 269 12132
imp 12133 89
imp 12134 89
all 12135
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
imp 12140 89
all 12141
imp 12142 89
imp 12143 89
all 12144
imp 12145 89
imp 3208 2190
imp 12147 89
imp 12148 89
imp 284 12149
imp 12150 89
imp 12151 89
imp 269 12152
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
imp 12163 89
all 12164
imp 12165 89
= 293 301
imp 12167 89
all 12168
imp 12169 89
imp 10535 89
imp 12170 12171
imp 12172 89
+ 2220 3301
+ 285 2651
= 12174 12175
imp 12176 89
all 12177
imp 12178 89
imp 12179 89
all 12180
imp 12181 89
+ 2231 3301
+ 142 2651
= 12183 12184
imp 12185 89
all 12186
imp 12187 89
imp 12188 89
all 12189
imp 12190 89
imp 12191 89
imp 12182 12192
imp 12193 89
imp 12194 89
imp 12173 12195
imp 12196 89
imp 12197 89
imp 12166 12198
imp 12199 89
imp 12200 89
all 12201
imp 12202 89
imp 12203 89
all 12204
imp 12205 89
imp 12146 12206
all 12207
imp 2101 3523
all 12209
all 12210
all 12211
all 12212
all 12213
imp 12214 2142
imp 12215 89
imp 12216 89
imp 284 12217
imp 12218 89
imp 12219 89
imp 269 12220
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
imp 12231 89
all 12232
imp 12233 89
imp 1177 4198
all 12235
all 12236
all 12237
all 12238
all 12239
imp 12240 2190
imp 12241 89
imp 12242 89
imp 284 12243
imp 12244 89
imp 12245 89
imp 269 12246
imp 12247 89
imp 12248 89
all 12249
imp 12250 89
imp 12251 89
all 12252
imp 12253 89
imp 12254 89
all 12255
imp 12256 89
imp 12257 89
all 12258
imp 12259 89
= 293 361
imp 12261 89
all 12262
imp 12263 89
imp 3403 89
imp 12264 12265
imp 12266 89
+ 2220 378
+ 285 380
= 12268 12269
imp 12270 89
all 12271
imp 12272 89
imp 12273 89
all 12274
imp 12275 89
+ 2231 378
+ 142 380
= 12277 12278
imp 12279 89
all 12280
imp 12281 89
imp 12282 89
all 12283
imp 12284 89
imp 12285 89
imp 12276 12286
imp 12287 89
imp 12288 89
imp 12267 12289
imp 12290 89
imp 12291 89
imp 12260 12292
imp 12293 89
imp 12294 89
all 12295
imp 12296 89
imp 12297 89
all 12298
imp 12299 89
imp 12234 12300
all 12301
all 12302
spec 2259 142 3618
spec 12303 1 12304
spec 12208 17 12305
spec 12120 5 12306
imp 6824 1220
all 12308
all 12309
all 12310
all 12311
all 12312
= 1228 6832
imp 12314 89
all 12315
imp 12316 89
+ 6837 294
= 142 12318
imp 12319 89
all 12320
imp 12321 89
imp 12322 89
imp 12317 12323
imp 12324 89
= 1246 2583
imp 12326 89
all 12327
imp 12328 89
+ 2588 320
= 17 12330
imp 12331 89
all 12332
imp 12333 89
imp 12334 89
imp 12329 12335
imp 12336 89
imp 12337 89
imp 12325 12338
imp 12339 89
imp 12340 89
imp 12313 12341
imp 12342 89
imp 12343 89
imp 284 12344
imp 12345 89
imp 12346 89
imp 269 12347
imp 12348 89
imp 12349 89
all 12350
imp 12351 89
imp 12352 89
all 12353
imp 12354 89
imp 12355 89
all 12356
imp 12357 89
imp 12358 89
all 12359
imp 12360 89
subst 12361 127 208 3618 3618
mp 12014 12307 12362
mp 11919 3618 3618
intro 12364
intro 12365
mp 11921 3618 12366
intro 12367
dne 12368
mp 11896 3618 3618
intro 12370
intro 12371
mp 11918 12369 12372
intro 12373
dne 12374
mp 11896 3618 12375
intro 12376
gen 12377
mp 11924 3618 12378
intro 12379
dne 12380
mp 2217 3618 12381
intro 12382
gen 12383
mp 11927 12363 12384
intro 12385
dne 12386
mp 11863 3618 12387
intro 12388
gen 12389
mp 11842 11860 12390
intro 12391
dne 12392
mp 3608 3618 12393
intro 12394
imp 617 676
imp 12396 89
= 1 5
imp 291 1439
all 12399
all 12400
all 12401
all 12402
all 12403
imp 12404 2335
imp 12405 89
imp 12406 89
imp 284 12407
imp 12408 89
imp 12409 89
imp 269 12410
imp 12411 89
imp 12412 89
all 12413
imp 12414 89
imp 12415 89
all 12416
imp 12417 89
imp 12418 89
all 12419
imp 12420 89
imp 12421 89
all 12422
imp 12423 89
imp 291 11957
all 12425
all 12426
all 12427
all 12428
all 12429
= 1246 256
imp 12431 89
all 12432
imp 12433 89
+ 261 320
= 142 12435
imp 12436 89
all 12437
imp 12438 89
imp 12439 89
imp 12434 12440
imp 12441 89
imp 12442 2332
imp 12443 89
imp 12444 89
imp 12430 12445
imp 12446 89
imp 12447 89
imp 284 12448
imp 12449 89
imp 12450 89
imp 269 12451
imp 12452 89
imp 12453 89
all 12454
imp 12455 89
imp 12456 89
all 12457
imp 12458 89
imp 12459 89
all 12460
imp 12461 89
imp 12462 89
all 12463
imp 12464 89
= 17 51
imp 12466 207
imp 12467 89
imp 12465 12468
imp 291 1220
all 12470
all 12471
all 12472
all 12473
all 12474
imp 12475 2335
imp 12476 89
imp 12477 89
imp 284 12478
imp 12479 89
imp 12480 89
imp 269 12481
imp 12482 89
imp 12483 89
all 12484
imp 12485 89
imp 12486 89
all 12487
imp 12488 89
imp 12489 89
all 12490
imp 12491 89
imp 12492 89
all 12493
imp 12494 89
imp 12495 2358
all 12496
spec 2361 127 3618
spec 12497 5 12498
spec 12469 1 12499
imp 6824 11957
all 12501
all 12502
all 12503
all 12504
all 12505
imp 12506 6861
imp 12507 89
imp 12508 89
imp 284 12509
imp 12510 89
imp 12511 89
imp 269 12512
imp 12513 89
imp 12514 89
all 12515
imp 12516 89
imp 12517 89
all 12518
imp 12519 89
imp 12520 89
all 12521
imp 12522 89
imp 12523 89
all 12524
imp 12525 89
subst 12526 17 0 3618 3618
mp 12424 12500 12527
mp 206 3618 3618
intro 12529
intro 12530
mp 2357 12528 12531
intro 12532
dne 12533
subst 12398 1 0 12534 5111
imp 2808 89
imp 627 12536
imp 12537 89
mp 2356 3618 3618
intro 12539
intro 12540
mp 2357 12528 12541
intro 12542
dne 12543
subst 508 5 51 12544 7471
mp 2880 3618 3618
imp 7259 250
imp 10701 12547
spec 3637 253 3638
spec 12548 127 12549
spec 117 51 3618
mp 10701 12550 12551
mp 2880 12552 3618
mp 821 12546 12553
intro 12554
subst 12538 51 5 12545 12555
subst 12397 0 1 12535 12556
mp 3608 3618 12557
intro 12558
mp 1772 12395 12559
intro 12560
dne 12561
intro 12562
intro 12563
gen 12564
gen 12565
gen 12566
gen 12567
mp 3614 11839 12568
intro 12569
= 184 1229
imp 12571 89
all 12572
imp 12573 89
imp 12574 3371
all 12575
all 12576
= 1328 2125
imp 12578 89
all 12579
imp 12580 89
+ 2130 313
= 17 12582
imp 12583 89
all 12584
imp 12585 89
imp 12586 89
imp 12581 12587
imp 12588 89
imp 12589 89
imp 12577 12590
imp 12591 89
imp 12592 89
imp 2473 12593
imp 12594 89
imp 12595 89
all 12596
imp 12597 89
imp 12598 89
all 12599
imp 12600 89
= 184 8010
imp 12602 89
all 12603
imp 12604 89
imp 12605 3442
all 12606
all 12607
s 1227
* 12609 5
s 12610
= 1328 12611
imp 12612 89
all 12613
imp 12614 89
* 1 12611
+ 12616 313
= 17 12617
imp 12618 89
all 12619
imp 12620 89
imp 12621 89
imp 12615 12622
imp 12623 89
imp 12624 89
imp 12608 12625
imp 12626 89
imp 12627 89
imp 1920 12628
imp 12629 89
imp 12630 89
imp 3415 12631
imp 12632 89
imp 12633 89
all 12634
imp 12635 89
imp 12636 89
all 12637
imp 12638 89
imp 12639 89
all 12640
imp 12641 89
imp 12642 3591
imp 12601 12643
all 12644
all 12645
all 12646
all 12647
imp 3597 12648
all 12649
imp 1924 3371
all 12651
all 12652
= 1328 271
imp 12654 89
all 12655
imp 12656 89
+ 276 313
= 17 12658
imp 12659 89
all 12660
imp 12661 89
imp 12662 89
imp 12657 12663
imp 12664 89
imp 12665 89
imp 12653 12666
imp 12667 89
imp 12668 89
imp 2473 12669
imp 12670 89
imp 12671 89
all 12672
imp 12673 89
imp 12674 89
all 12675
imp 12676 89
imp 1925 1887
+ 1937 127
= 12679 1886
imp 12680 89
all 12681
imp 12682 89
imp 12683 89
imp 10535 12684
imp 12685 89
imp 1932 12686
imp 12687 89
imp 12678 12688
imp 12689 89
+ 802 361
= 1 12691
imp 11037 12692
+ 3049 5
+ 1939 377
= 12694 12695
imp 12696 89
all 12697
imp 12698 89
imp 12699 89
imp 2268 12700
imp 12701 89
imp 5023 12702
imp 12703 89
imp 12693 12704
imp 12705 89
imp 12706 1968
imp 12707 89
imp 12708 89
all 12709
imp 12710 89
imp 790 12711
imp 1924 12712
all 12713
all 12714
imp 12715 12666
imp 12716 89
imp 12717 89
imp 1920 12718
imp 12719 89
imp 12720 89
imp 12690 12721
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
imp 3482 3882
all 12733
all 12734
all 12735
all 12736
all 12737
imp 12738 3560
imp 12739 89
imp 12740 89
imp 284 12741
imp 12742 89
imp 12743 89
imp 269 12744
imp 12745 89
imp 12746 89
all 12747
imp 12748 89
imp 12749 89
all 12750
imp 12751 89
imp 12752 89
all 12753
imp 12754 89
imp 12755 89
all 12756
imp 12757 89
+ 142 2388
+ 2218 2390
= 12759 12760
imp 12761 89
all 12762
imp 12763 89
imp 12764 89
all 12765
imp 12766 89
imp 12758 12767
imp 12732 12768
imp 12677 12769
all 12770
all 12771
all 12772
all 12773
ind 3597
+ 1886 2388
= 12776 12760
imp 12777 89
all 12778
imp 12779 89
imp 12780 89
all 12781
imp 12782 89
+ 1886 2390
= 12759 12784
imp 12785 89
all 12786
imp 12787 89
imp 12788 89
all 12789
imp 12790 89
+ 285 3581
+ 1886 1937
= 12792 12793
imp 12794 89
all 12795
imp 12796 89
imp 12797 89
all 12798
imp 12799 89
+ 1886 3581
+ 17 1937
= 12801 12802
imp 12803 89
all 12804
imp 12805 89
imp 12806 89
all 12807
imp 12808 89
= 12792 12802
imp 12810 89
all 12811
imp 12812 89
imp 12813 89
all 12814
imp 12815 89
imp 12809 12816
imp 12800 12817
+ 313 3301
= 12819 3303
imp 12820 89
all 12821
imp 12822 89
imp 12823 89
all 12824
imp 12825 89
+ 127 3301
= 12827 3315
imp 12828 89
all 12829
imp 12830 89
imp 12831 89
all 12832
imp 12833 89
= 12819 3315
imp 12835 89
all 12836
imp 12837 89
imp 12838 89
all 12839
imp 12840 89
imp 12834 12841
imp 12826 12842
all 12843
+ 142 378
= 12845 381
imp 12846 89
all 12847
imp 12848 89
imp 12849 89
all 12850
imp 12851 89
= 12845 392
imp 12853 89
all 12854
imp 12855 89
imp 12856 89
all 12857
imp 12858 89
imp 10545 12859
imp 12852 12860
all 12861
all 12862
spec 1681 313 3618
spec 12863 17 12864
spec 12844 1886 12865
spec 12818 10723 12866
+ 142 1293
+ 1886 1295
= 12868 12869
imp 12870 89
all 12871
imp 12872 89
imp 12873 89
all 12874
imp 12875 89
= 1295 313
imp 12877 89
all 12878
imp 12879 89
+ 285 2388
= 12881 2421
imp 12882 89
all 12883
imp 12884 89
imp 12885 89
all 12886
imp 12887 89
imp 12888 12816
imp 11578 12889
= 10515 12802
imp 12891 89
all 12892
imp 12893 89
imp 12894 89
all 12895
imp 12896 89
imp 12897 12834
imp 11582 12898
all 12899
= 2651 127
imp 12901 89
all 12902
imp 12903 89
imp 545 10545
imp 12904 12905
all 12906
all 12907
spec 1691 313 3618
spec 12908 285 12909
spec 12900 17 12910
spec 12890 1886 12911
mp 12880 12912 3618
imp 2621 2008
+ 1295 5
= 12915 1886
imp 12916 89
all 12917
imp 12918 89
imp 12919 89
imp 2381 12920
imp 12921 89
imp 2626 12922
imp 12923 89
imp 12914 12924
imp 12925 89
+ 17 2388
= 12927 12784
imp 12928 89
all 12929
imp 12930 89
imp 12931 89
all 12932
imp 12933 89
imp 12926 12934
imp 507 2008
= 518 1886
imp 12937 89
all 12938
imp 12939 89
imp 12940 89
imp 517 12941
imp 12942 89
imp 513 12943
imp 12944 89
imp 12936 12945
imp 12946 89
+ 1886 489
= 659 12948
imp 12949 89
all 12950
imp 12951 89
imp 12952 89
all 12953
imp 12954 89
imp 12947 12955
all 12956
spec 670 1886 3618
spec 12957 285 12958
spec 12935 17 12959
imp 1924 3442
all 12961
all 12962
imp 12963 1990
imp 12964 89
imp 12965 89
imp 1920 12966
imp 12967 89
imp 12968 89
imp 3415 12969
imp 12970 89
imp 12971 89
all 12972
imp 12973 89
imp 12974 89
all 12975
imp 12976 89
imp 12977 89
all 12978
imp 12979 89
imp 12980 12926
imp 10904 1927
= 10912 1940
imp 12983 89
all 12984
imp 12985 89
imp 12986 89
imp 5062 12987
imp 12988 89
imp 10911 12989
imp 12990 89
imp 12982 12991
imp 12992 89
imp 12993 1968
imp 12994 89
imp 12995 89
all 12996
imp 12997 89
imp 790 12998
imp 1924 12999
all 13000
all 13001
imp 13002 1990
imp 13003 89
imp 13004 89
imp 1920 13005
imp 13006 89
imp 13007 89
imp 10903 13008
imp 13009 89
imp 13010 89
all 13011
imp 13012 89
imp 13013 89
all 13014
imp 13015 89
imp 13016 89
all 13017
imp 13018 89
imp 2707 2008
+ 2390 5
= 13021 1886
imp 13022 89
all 13023
imp 13024 89
imp 13025 89
imp 11777 13026
imp 13027 89
imp 2712 13028
imp 13029 89
imp 13020 13030
imp 13031 89
imp 13019 13032
all 13033
spec 2023 285 3618
spec 13034 142 13035
spec 12981 17 13036
mp 12732 13037 3618
mp 1908 12960 13038
mp 12876 12913 13039
mp 12791 12867 13040
+ 17 3581
+ 389 1937
= 13042 13043
imp 13044 89
all 13045
imp 13046 89
imp 13047 89
all 13048
imp 13049 89
* 253 253
= 13051 1
subst 2008 1886 6976 7096 7093
* 6908 6908
= 13054 1
+ 6908 6908
spec 7034 6908 7040
* 51 6908
+ 13058 13058
= 13059 1
+ 6908 13058
= 13061 7032
= 13058 1
* 51 51
+ 13064 13064
= 13065 1
+ 51 13064
= 13067 246
spec 56 51 3618
refl 13067
law 13070
subst 13068 13064 51 13069 13071
+ 1 13064
= 13065 13073
refl 13065
law 13075
subst 13074 13064 51 13069 13076
subst 13066 13067 6908 13072 13077
* 51 246
+ 13064 55
= 13079 13080
* 51 8
+ 270 55
= 13082 13083
all 13084
spec 74 51 3618
spec 13085 51 13086
spec 13081 51 13087
subst 13063 13065 6908 13078 13088
refl 13061
law 13090
subst 13062 13058 6908 13089 13091
+ 1 13058
= 13059 13093
refl 13059
law 13095
subst 13094 13058 6908 13089 13096
subst 13060 13061 13056 13092 13097
spec 6932 6908 6939
subst 13055 13059 13056 13098 13099
subst 13055 13056 6976 13057 13100
* 6908 253
= 13102 6930
refl 13102
law 13104
subst 13103 253 6908 6959 13105
* 1 253
= 13051 13107
refl 13051
law 13109
subst 13108 253 6908 6959 13110
subst 13052 13102 13054 13106 13111
subst 13052 13054 6976 13101 13112
subst 13052 6976 1886 13053 13113
+ 253 2388
= 13115 2413
imp 13116 89
all 13117
imp 13118 89
imp 13119 89
all 13120
imp 13121 89
+ 253 2390
= 13115 13123
imp 13124 89
all 13125
imp 13126 89
imp 13127 89
all 13128
imp 13129 89
+ 253 3581
+ 253 1937
= 13131 13132
imp 13133 89
all 13134
imp 13135 89
imp 13136 89
all 13137
imp 13138 89
= 13131 12802
imp 13140 89
all 13141
imp 13142 89
imp 13143 89
all 13144
imp 13145 89
+ 13051 3581
+ 2230 1937
= 13147 13148
imp 13149 89
all 13150
imp 13151 89
imp 13152 89
all 13153
imp 13154 89
imp 13146 13155
imp 13139 13156
+ 253 3301
+ 253 2651
= 13158 13159
imp 13160 89
all 13161
imp 13162 89
imp 13163 89
all 13164
imp 13165 89
+ 2218 3301
+ 2230 2651
= 13167 13168
imp 13169 89
all 13170
imp 13171 89
imp 13172 89
all 13173
imp 13174 89
imp 12834 13175
imp 13166 13176
all 13177
+ 253 378
= 13179 12278
imp 13180 89
all 13181
imp 13182 89
imp 13183 89
all 13184
imp 13185 89
+ 2218 378
+ 161 380
= 13187 13188
imp 13189 89
all 13190
imp 13191 89
imp 13192 89
all 13193
imp 13194 89
imp 10545 13195
imp 13186 13196
all 13197
all 13198
+ 285 3047
= 13200 3062
imp 13201 89
all 13202
imp 13203 89
imp 13204 89
all 13205
imp 13206 89
+ 2070 3047
+ 161 3049
= 13208 13209
imp 13210 89
all 13211
imp 13212 89
imp 13213 89
all 13214
imp 13215 89
imp 8417 13216
imp 13207 13217
all 13218
all 13219
all 13220
spec 2085 313 3618
spec 13221 253 13222
spec 13199 253 13223
spec 13178 253 13224
spec 13157 5 13225
= 13042 12802
imp 13227 89
all 13228
imp 13229 89
imp 13230 89
all 13231
imp 13232 89
spec 2095 313 3618
spec 13233 253 13234
mp 13130 13226 13235
= 13042 12097
imp 13237 89
all 13238
imp 13239 89
imp 13240 89
all 13241
imp 13242 89
* 253 51
* 374 0
+ 13244 13245
= 13246 1
subst 10707 253 6908 6959 7990
+ 6908 13245
= 13249 7032
= 13245 1
* 1 0
= 13245 13252
refl 13245
law 13254
subst 13253 374 6975 7091 13255
subst 13251 7489 0 7491 13256
refl 13249
law 13258
subst 13250 13245 0 13257 13259
+ 1 13245
= 13246 13261
= 13244 1
* 6908 51
= 13264 1
spec 6932 51 6939
subst 13265 13065 6908 13078 13266
= 13244 52
refl 13244
law 13269
subst 13268 253 6908 6959 13270
subst 13263 13264 6908 13267 13271
refl 13246
law 13273
subst 13262 13244 6908 13272 13274
subst 13247 13249 7072 13260 13275
subst 13247 7072 6908 7076 13276
subst 13247 6908 253 13248 13277
+ 13246 2388
= 13279 2413
imp 13280 89
all 13281
imp 13282 89
imp 13283 89
all 13284
imp 13285 89
* 253 0
+ 51 13287
+ 13288 2388
= 13289 2421
imp 13290 89
all 13291
imp 13292 89
imp 13293 89
all 13294
imp 13295 89
imp 13296 89
imp 13286 13297
imp 13298 89
imp 13299 89
imp 2384 13300
= 287 51
imp 13302 89
all 13303
imp 13304 89
imp 13305 3882
all 13306
all 13307
all 13308
all 13309
all 13310
s 2218
= 1328 13312
imp 13313 89
all 13314
imp 13315 89
* 1 13312
+ 13317 313
= 142 13318
imp 13319 89
all 13320
imp 13321 89
imp 13322 89
imp 13316 13323
imp 13324 89
s 10723
= 287 13326
imp 13327 89
all 13328
imp 13329 89
* 1 13326
+ 13331 285
= 17 13332
imp 13333 89
all 13334
imp 13335 89
imp 13336 89
imp 13330 13337
imp 13338 89
imp 13339 89
imp 13325 13340
imp 13341 89
imp 13342 89
imp 13311 13343
imp 13344 89
imp 13345 89
imp 284 13346
imp 13347 89
imp 13348 89
imp 269 13349
imp 13350 89
imp 13351 89
all 13352
imp 13353 89
imp 13354 89
all 13355
imp 13356 89
imp 13357 89
all 13358
imp 13359 89
imp 13360 89
all 13361
imp 13362 89
imp 291 3882
all 13364
all 13365
all 13366
all 13367
all 13368
imp 13369 419
imp 13370 89
imp 13371 89
imp 284 13372
imp 13373 89
imp 13374 89
imp 269 13375
imp 13376 89
imp 13377 89
all 13378
imp 13379 89
imp 13380 89
all 13381
imp 13382 89
imp 13383 89
all 13384
imp 13385 89
imp 13386 89
all 13387
imp 13388 89
imp 291 3523
all 13390
all 13391
all 13392
all 13393
all 13394
imp 13395 419
imp 13396 89
imp 13397 89
imp 284 13398
imp 13399 89
imp 13400 89
imp 269 13401
imp 13402 89
imp 13403 89
all 13404
imp 13405 89
imp 13406 89
all 13407
imp 13408 89
imp 13409 89
all 13410
imp 13411 89
imp 13412 89
all 13413
imp 13414 89
imp 13305 3523
all 13416
all 13417
all 13418
all 13419
all 13420
= 1246 13312
imp 13422 89
all 13423
imp 13424 89
+ 13317 320
= 142 13426
imp 13427 89
all 13428
imp 13429 89
imp 13430 89
imp 13425 13431
imp 13432 89
imp 13433 13340
imp 13434 89
imp 13435 89
imp 13421 13436
imp 13437 89
imp 13438 89
imp 284 13439
imp 13440 89
imp 13441 89
imp 269 13442
imp 13443 89
imp 13444 89
all 13445
imp 13446 89
imp 13447 89
all 13448
imp 13449 89
imp 13450 89
all 13451
imp 13452 89
imp 13453 89
all 13454
imp 13455 89
imp 2716 11778
imp 13457 89
+ 13246 3581
= 13459 12097
imp 13460 89
all 13461
imp 13462 89
imp 13463 89
all 13464
imp 13465 89
+ 13288 3581
= 13467 12802
imp 13468 89
all 13469
imp 13470 89
imp 13471 89
all 13472
imp 13473 89
imp 13474 89
imp 13466 13475
imp 13476 89
imp 13477 89
imp 13458 13478
imp 13479 89
imp 13456 13480
imp 13415 13481
imp 291 3202
all 13483
all 13484
all 13485
all 13486
all 13487
imp 13488 419
imp 13489 89
imp 13490 89
imp 284 13491
imp 13492 89
imp 13493 89
imp 269 13494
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
imp 13305 3202
all 13509
all 13510
all 13511
all 13512
all 13513
imp 13514 13343
imp 13515 89
imp 13516 89
imp 284 13517
imp 13518 89
imp 13519 89
imp 269 13520
imp 13521 89
imp 13522 89
all 13523
imp 13524 89
imp 13525 89
all 13526
imp 13527 89
imp 13528 89
all 13529
imp 13530 89
imp 13531 89
all 13532
imp 13533 89
imp 3355 11780
imp 13535 89
+ 13246 3301
= 13537 3303
imp 13538 89
all 13539
imp 13540 89
imp 13541 89
all 13542
imp 13543 89
+ 13288 3301
= 13545 3315
imp 13546 89
all 13547
imp 13548 89
imp 13549 89
all 13550
imp 13551 89
imp 13552 89
imp 13544 13553
imp 13554 89
imp 13555 89
imp 13536 13556
imp 13557 89
imp 13534 13558
imp 13508 13559
all 13560
imp 291 4198
all 13562
all 13563
all 13564
all 13565
all 13566
= 1246 271
imp 13568 89
all 13569
imp 13570 89
+ 276 320
= 17 13572
imp 13573 89
all 13574
imp 13575 89
imp 13576 89
imp 13571 13577
imp 13578 89
imp 13579 89
imp 269 13580
imp 13581 89
imp 13582 89
imp 13567 13583
imp 13584 89
imp 13585 89
imp 284 13586
imp 13587 89
imp 13588 89
imp 269 13589
imp 13590 89
imp 13591 89
all 13592
imp 13593 89
imp 13594 89
all 13595
imp 13596 89
imp 13597 89
all 13598
imp 13599 89
imp 13600 89
all 13601
imp 13602 89
imp 13305 4198
all 13604
all 13605
all 13606
all 13607
all 13608
imp 13609 13343
imp 13610 89
imp 13611 89
imp 284 13612
imp 13613 89
imp 13614 89
imp 269 13615
imp 13616 89
imp 13617 89
all 13618
imp 13619 89
imp 13620 89
all 13621
imp 13622 89
imp 13623 89
all 13624
imp 13625 89
imp 13626 89
all 13627
imp 13628 89
+ 13244 375
+ 13630 378
= 13631 381
imp 13632 89
all 13633
imp 13634 89
imp 13635 89
all 13636
imp 13637 89
+ 51 389
+ 13639 378
= 13640 392
imp 13641 89
all 13642
imp 13643 89
imp 13644 89
all 13645
imp 13646 89
imp 13647 89
imp 13638 13648
imp 13649 89
imp 13650 89
imp 372 13651
imp 13652 89
imp 13629 13653
imp 13603 13654
all 13655
all 13656
imp 291 4307
all 13658
all 13659
all 13660
all 13661
all 13662
= 1228 256
imp 13664 89
all 13665
imp 13666 89
+ 261 294
= 142 13668
imp 13669 89
all 13670
imp 13671 89
imp 13672 89
imp 13667 13673
imp 13674 89
imp 13675 13580
imp 13676 89
imp 13677 89
imp 13663 13678
imp 13679 89
imp 13680 89
imp 284 13681
imp 13682 89
imp 13683 89
imp 269 13684
imp 13685 89
imp 13686 89
all 13687
imp 13688 89
imp 13689 89
all 13690
imp 13691 89
imp 13692 89
all 13693
imp 13694 89
imp 13695 89
all 13696
imp 13697 89
imp 13305 4307
all 13699
all 13700
all 13701
all 13702
all 13703
imp 13704 13343
imp 13705 89
imp 13706 89
imp 284 13707
imp 13708 89
imp 13709 89
imp 269 13710
imp 13711 89
imp 13712 89
all 13713
imp 13714 89
imp 13715 89
all 13716
imp 13717 89
imp 13718 89
all 13719
imp 13720 89
imp 13721 89
all 13722
imp 13723 89
imp 3119 89
imp 11789 13725
imp 13726 89
imp 13724 13727
imp 13698 13728
all 13729
all 13730
all 13731
imp 1177 4688
all 13733
all 13734
all 13735
all 13736
all 13737
imp 13738 1265
imp 13739 89
imp 13740 89
imp 284 13741
imp 13742 89
imp 13743 89
imp 269 13744
imp 13745 89
imp 13746 89
all 13747
imp 13748 89
imp 13749 89
all 13750
imp 13751 89
imp 13752 89
all 13753
imp 13754 89
imp 13755 89
all 13756
imp 13757 89
imp 1320 4688
all 13759
all 13760
all 13761
all 13762
all 13763
imp 13764 1363
imp 13765 89
imp 13766 89
imp 284 13767
imp 13768 89
imp 13769 89
imp 269 13770
imp 13771 89
imp 13772 89
all 13773
imp 13774 89
imp 13775 89
all 13776
imp 13777 89
imp 13778 89
all 13779
imp 13780 89
imp 13781 89
all 13782
imp 13783 89
imp 13784 2297
imp 13758 13785
all 13786
all 13787
all 13788
all 13789
spec 2460 313 3618
spec 13790 0 13791
spec 13732 51 13792
spec 13657 0 13793
spec 13561 5 13794
spec 13482 1 13795
spec 439 313 3618
mp 13389 13796 13797
imp 6824 3523
all 13799
all 13800
all 13801
all 13802
all 13803
imp 13804 6861
imp 13805 89
imp 13806 89
imp 284 13807
imp 13808 89
imp 13809 89
imp 269 13810
imp 13811 89
imp 13812 89
all 13813
imp 13814 89
imp 13815 89
all 13816
imp 13817 89
imp 13818 89
all 13819
imp 13820 89
imp 13821 89
all 13822
imp 13823 89
imp 12653 2497
imp 13825 89
imp 13826 89
imp 2473 13827
imp 13828 89
imp 13829 89
all 13830
imp 13831 89
imp 13832 89
all 13833
imp 13834 89
imp 13835 1825
spec 2510 253 3618
spec 13836 127 13837
mp 12677 13838 3618
subst 13824 127 51 13839 3618
mp 13363 13798 13840
mp 13299 3618 3618
intro 13842
intro 13843
mp 13301 13841 13844
intro 13845
dne 13846
mp 13286 3618 3618
intro 13848
intro 13849
mp 13298 13847 13850
intro 13851
dne 13852
subst 13243 13246 253 13278 13853
subst 13146 5 5 7471 13854
mp 13122 13236 13855
subst 13050 13051 1886 13114 13856
subst 12809 10723 10723 10790 13857
mp 12783 13041 13858
intro 13859
intro 13860
intro 13861
gen 13862
gen 13863
gen 13864
gen 13865
mp 12774 12775 13866
= 312 3447
imp 13868 89
all 13869
imp 13870 89
+ 3452 127
= 17 13872
imp 13873 89
all 13874
imp 13875 89
imp 13876 89
imp 13871 13877
imp 13878 89
imp 13879 89
imp 10866 13880
imp 13881 89
imp 13882 89
imp 2473 13883
imp 13884 89
imp 13885 89
all 13886
imp 13887 89
imp 13888 89
all 13889
imp 13890 89
= 142 13107
imp 13892 89
imp 13891 13893
imp 13894 89
imp 13895 89
all 13896
imp 12605 3371
all 13898
all 13899
= 312 12611
imp 13901 89
all 13902
imp 13903 89
+ 12616 127
= 17 13905
imp 13906 89
all 13907
imp 13908 89
imp 13909 89
imp 13904 13910
imp 13911 89
imp 13912 89
imp 13900 13913
imp 13914 89
imp 13915 89
imp 2473 13916
imp 13917 89
imp 13918 89
all 13919
imp 13920 89
imp 13921 89
all 13922
imp 13923 89
= 312 1248
imp 13925 89
all 13926
imp 13927 89
+ 1253 127
= 17 13929
imp 13930 89
all 13931
imp 13932 89
imp 13933 89
imp 13928 13934
imp 13935 89
imp 13936 89
imp 11012 13937
imp 13938 89
imp 13939 89
imp 2473 13940
imp 13941 89
imp 13942 89
all 13943
imp 13944 89
imp 13945 89
all 13946
imp 13947 89
= 5 13107
imp 13949 89
imp 13948 13950
imp 13951 89
imp 13952 89
all 13953
imp 13954 89
imp 13924 13955
imp 2515 3371
all 13957
all 13958
imp 13959 2551
imp 13960 89
imp 13961 89
imp 2473 13962
imp 13963 89
imp 13964 89
all 13965
imp 13966 89
imp 13967 89
all 13968
imp 13969 89
imp 2377 3371
all 13971
all 13972
imp 13973 2597
imp 13974 89
imp 13975 89
imp 2473 13976
imp 13977 89
imp 13978 89
all 13979
imp 13980 89
imp 13981 89
all 13982
imp 13983 89
imp 13984 13950
imp 13985 89
imp 13986 89
all 13987
imp 13988 89
imp 13970 13989
all 13990
spec 2619 253 3618
spec 13991 142 13992
spec 13956 127 13993
mp 12601 13994 3618
+ 285 3301
= 13996 10999
imp 13997 89
all 13998
imp 13999 89
imp 14000 89
all 14001
imp 14002 89
= 293 8641
imp 14004 89
all 14005
imp 14006 89
+ 8646 142
= 17 14008
imp 14009 89
all 14010
imp 14011 89
imp 14012 89
imp 14007 14013
imp 14014 89
imp 14015 89
imp 11084 14016
imp 14017 89
imp 14018 89
imp 1920 14019
imp 14020 89
imp 14021 89
imp 11054 14022
imp 14023 89
imp 14024 89
all 14025
imp 14026 89
imp 14027 89
all 14028
imp 14029 89
imp 14030 89
all 14031
imp 14032 89
+ 2801 320
= 142 14034
imp 1925 14035
= 287 301
imp 14037 89
all 14038
imp 14039 89
+ 1937 285
= 14041 2644
imp 14042 89
all 14043
imp 14044 89
imp 14045 89
imp 14040 14046
imp 14047 89
imp 1932 14048
imp 14049 89
imp 14036 14050
imp 14051 89
imp 14052 89
imp 14033 14053
imp 14054 89
imp 14055 89
all 14056
= 184 5248
imp 14058 89
all 14059
imp 14060 89
imp 14061 10930
all 14062
all 14063
= 1246 1346
imp 14065 89
all 14066
imp 14067 89
+ 1351 320
= 17 14069
imp 14070 89
all 14071
imp 14072 89
imp 14073 89
imp 14068 14074
imp 14075 89
imp 14076 89
imp 14064 14077
imp 14078 89
imp 14079 89
imp 1920 14080
imp 14081 89
imp 14082 89
imp 10903 14083
imp 14084 89
imp 14085 89
all 14086
imp 14087 89
imp 14088 89
all 14089
imp 14090 89
imp 14091 89
all 14092
imp 14093 89
= 184 2097
imp 14095 89
all 14096
imp 14097 89
imp 14098 11081
all 14099
all 14100
s 8010
* 14102 5
s 14103
= 293 14104
imp 14105 89
all 14106
imp 14107 89
* 1 14104
+ 14109 142
= 17 14110
imp 14111 89
all 14112
imp 14113 89
imp 14114 89
imp 14108 14115
imp 14116 89
imp 14117 89
imp 14101 14118
imp 14119 89
imp 14120 89
imp 1920 14121
imp 14122 89
imp 14123 89
imp 11054 14124
imp 14125 89
imp 14126 89
all 14127
imp 14128 89
imp 14129 89
all 14130
imp 14131 89
imp 14132 89
all 14133
imp 14134 89
= 293 8705
imp 14136 89
all 14137
imp 14138 89
+ 8710 142
= 17 14140
imp 14141 89
all 14142
imp 14143 89
imp 14144 89
imp 14139 14145
imp 14146 89
imp 14147 89
imp 11244 14148
imp 14149 89
imp 14150 89
imp 1920 14151
imp 14152 89
imp 14153 89
imp 11214 14154
imp 14155 89
imp 14156 89
all 14157
imp 14158 89
imp 14159 89
all 14160
imp 14161 89
imp 14162 89
all 14163
imp 14164 89
+ 2801 294
= 5 14166
imp 2643 14167
+ 2651 17
= 14169 2734
imp 14170 89
all 14171
imp 14172 89
imp 14173 89
imp 365 14174
imp 14175 89
imp 2650 14176
imp 14177 89
imp 14168 14178
imp 14179 89
imp 14180 89
imp 14165 14181
imp 14182 89
imp 14183 89
all 14184
imp 14185 89
imp 14135 14186
imp 2642 11241
all 14188
all 14189
imp 14190 2689
imp 14191 89
imp 14192 89
imp 1920 14193
imp 14194 89
imp 14195 89
imp 11214 14196
imp 14197 89
imp 14198 89
all 14199
imp 14200 89
imp 14201 89
all 14202
imp 14203 89
imp 14204 89
all 14205
imp 14206 89
imp 2732 11380
all 14208
all 14209
imp 14210 2782
imp 14211 89
imp 14212 89
imp 1920 14213
imp 14214 89
imp 14215 89
imp 11353 14216
imp 14217 89
imp 14218 89
all 14219
imp 14220 89
imp 14221 89
all 14222
imp 14223 89
imp 14224 89
all 14225
imp 14226 89
+ 2801 301
= 5 14228
imp 2733 14229
+ 380 17
= 14231 12691
imp 14232 89
all 14233
imp 14234 89
imp 14235 89
imp 8421 14236
imp 14237 89
imp 2740 14238
imp 14239 89
imp 14230 14240
imp 14241 89
imp 14242 89
imp 14227 14243
imp 14244 89
imp 14245 89
all 14246
imp 14247 89
imp 14207 14248
all 14249
imp 11354 2645
= 11362 2653
imp 14252 89
all 14253
imp 14254 89
imp 14255 89
imp 3490 14256
imp 14257 89
imp 11361 14258
imp 14259 89
imp 14251 14260
imp 14261 89
imp 14262 1968
imp 14263 89
imp 14264 89
all 14265
imp 14266 89
imp 790 14267
imp 2642 14268
all 14269
all 14270
imp 14271 2689
imp 14272 89
imp 14273 89
imp 1920 14274
imp 14275 89
imp 14276 89
imp 11353 14277
imp 14278 89
imp 14279 89
all 14280
imp 14281 89
imp 14282 89
all 14283
imp 14284 89
imp 14285 89
all 14286
imp 14287 89
imp 11472 2735
= 11480 2746
imp 14290 89
all 14291
imp 14292 89
imp 14293 89
imp 3168 14294
imp 14295 89
imp 11479 14296
imp 14297 89
imp 14289 14298
imp 14299 89
imp 14300 1968
imp 14301 89
imp 14302 89
all 14303
imp 14304 89
imp 790 14305
imp 2732 14306
all 14307
all 14308
imp 14309 2782
imp 14310 89
imp 14311 89
imp 1920 14312
imp 14313 89
imp 14314 89
imp 11471 14315
imp 14316 89
imp 14317 89
all 14318
imp 14319 89
imp 14320 89
all 14321
imp 14322 89
imp 14323 89
all 14324
imp 14325 89
imp 11037 2803
+ 3049 17
= 14328 2810
imp 14329 89
all 14330
imp 14331 89
imp 14332 89
imp 2264 14333
imp 14334 89
imp 5023 14335
imp 14336 89
imp 14327 14337
imp 14338 89
imp 14339 89
imp 14326 14340
imp 14341 89
imp 14342 89
all 14343
imp 14344 89
imp 14288 14345
all 14346
all 14347
spec 2831 320 3618
spec 14348 313 14349
spec 14250 285 14350
spec 14187 127 14351
mp 14094 14352 3618
+ 313 378
+ 373 380
= 14354 14355
imp 14356 89
all 14357
imp 14358 89
imp 14359 89
all 14360
imp 14361 89
imp 11439 89
all 14363
imp 14364 89
imp 14365 89
all 14366
spec 12548 301 12549
mp 10701 14368 12551
mp 9849 14369 3618
mp 2650 4830 14370
spec 4828 5 14371
+ 320 3047
+ 2399 3049
= 14373 14374
imp 14375 89
all 14376
imp 14377 89
imp 14378 89
all 14379
imp 14380 89
+ 2385 2274
= 7686 14382
imp 14383 89
all 14384
imp 14385 89
imp 14386 89
all 14387
imp 14388 89
+ 253 294
+ 14390 2272
+ 253 2385
+ 14392 2274
= 14391 14393
imp 14394 89
all 14395
imp 14396 89
imp 14397 89
all 14398
imp 14399 89
+ 17 301
+ 14401 1410
+ 17 3085
+ 14403 1412
= 14402 14404
imp 14405 89
all 14406
imp 14407 89
imp 14408 89
all 14409
imp 14410 89
+ 3085 1412
= 7695 14412
imp 14413 89
all 14414
imp 14415 89
imp 14416 89
all 14417
imp 14418 89
imp 14411 14419
+ 17 361
+ 14421 5044
= 14422 7553
imp 14423 89
all 14424
imp 14425 89
imp 14426 89
all 14427
imp 14428 89
= 7726 5097
imp 14430 89
all 14431
imp 14432 89
imp 14433 89
all 14434
imp 14435 89
imp 14429 14436
all 14437
spec 7582 313 7583
spec 14438 373 14439
spec 14420 253 14440
+ 253 301
+ 14442 1410
= 14443 1422
imp 14444 89
all 14445
imp 14446 89
imp 14447 89
all 14448
imp 14449 89
+ 373 253
+ 253 373
+ 2399 253
= 14453 1
+ 51 9801
+ 51 14455
+ 253 2399
= 1 14457
= 14457 1
+ 6908 9801
spec 7034 9801 7040
+ 6908 373
+ 6908 2399
= 14463 7032
refl 14462
law 14465
subst 14464 373 9801 9832 14466
+ 1 2399
= 14457 14468
refl 14452
law 14470
subst 14469 253 6908 6959 14471
subst 14459 14462 14460 14467 14472
subst 14459 14460 14456 14461 14473
subst 14458 14452 14456 14474 14471
+ 9801 6908
+ 313 313
+ 14477 6908
= 14478 1
+ 51 285
+ 51 14480
+ 285 14481
+ 51 7651
+ 313 14483
= 14484 1
+ 285 14480
+ 51 14486
+ 313 7651
+ 51 14488
= 14489 246
+ 313 246
+ 51 9813
= 14491 14492
+ 320 8
+ 5 7822
= 14494 14495
all 14496
spec 34 285 3618
spec 14497 51 14498
spec 14493 285 14499
refl 14487
law 14501
subst 14490 14486 14455 14500 14502
spec 14493 14480 14499
subst 14485 14487 14456 14503 14504
+ 285 6908
+ 285 14506
+ 313 6908
+ 313 14508
= 14509 9813
= 14508 1
+ 51 10406
+ 51 7619
= 14513 246
+ 1 313
= 9813 14515
spec 15 285 3618
spec 14516 51 14517
refl 14512
law 14519
subst 14514 10406 14480 14518 14520
spec 14493 51 14499
subst 14511 14512 14481 14521 14522
refl 14507
law 14524
subst 14510 14506 14481 14523 14525
+ 14477 1
+ 313 9813
= 14527 14528
+ 320 5
+ 14530 1
= 14531 14494
all 14532
spec 23 285 3618
spec 14533 285 14534
spec 14529 6908 14535
subst 14479 14507 14482 14526 14536
subst 14479 14482 14456 14505 14537
+ 9801 253
+ 14477 253
= 14540 14527
refl 14539
law 14542
subst 14541 253 6908 6959 14543
+ 1 253
= 14453 14545
refl 14451
law 14547
subst 14546 373 9801 9832 14548
subst 14454 14539 14476 14544 14549
subst 14454 14476 14456 14538 14550
subst 14454 14456 14452 14475 14551
+ 3085 253
+ 14553 1412
= 5086 14554
imp 14555 89
all 14556
imp 14557 89
imp 14558 89
all 14559
imp 14560 89
+ 313 253
+ 253 313
+ 320 253
= 14564 1
+ 253 320
= 1 14566
= 14566 1
+ 6908 313
spec 7034 313 7040
= 14566 7823
refl 14563
law 14572
subst 14571 253 6908 6959 14573
subst 14568 14569 14483 14570 14574
subst 14567 14563 14483 14575 14573
+ 320 6908
= 14577 1
+ 51 7827
= 14579 246
refl 14513
law 14581
subst 14580 7619 7651 7826 14582
+ 320 246
+ 51 7822
= 14584 14585
+ 294 8
+ 5 6893
= 14587 14588
all 14589
spec 34 313 3618
spec 14590 51 14591
spec 14586 51 14592
subst 14578 14513 14483 14583 14593
= 14564 7822
refl 14562
law 14596
subst 14595 253 6908 6959 14597
subst 14565 14508 14483 14594 14598
subst 14565 14483 14563 14576 14599
+ 2930 2272
+ 2385 253
+ 14602 2274
= 14601 14603
imp 14604 89
all 14605
imp 14606 89
imp 14607 89
all 14608
imp 14609 89
+ 294 253
+ 14611 2272
+ 2930 2274
= 14612 14613
imp 14614 89
all 14615
imp 14616 89
imp 14617 89
all 14618
imp 14619 89
+ 301 253
+ 14621 1410
+ 2928 1412
= 14622 14623
imp 14624 89
all 14625
imp 14626 89
imp 14627 89
all 14628
imp 14629 89
+ 2928 1410
= 14631 1422
imp 14632 89
all 14633
imp 14634 89
imp 14635 89
all 14636
imp 14637 89
= 14622 1422
imp 14639 89
all 14640
imp 14641 89
imp 14642 89
all 14643
imp 14644 89
imp 14638 14645
imp 14630 14646
+ 361 253
+ 14648 5044
= 14649 5097
imp 14650 89
all 14651
imp 14652 89
imp 14653 89
all 14654
imp 14655 89
= 14649 5047
imp 14657 89
all 14658
imp 14659 89
imp 14660 89
all 14661
imp 14662 89
imp 5054 14663
imp 14656 14664
all 14665
spec 7448 14562 7449
spec 14666 1939 14667
spec 14647 14451 14668
= 313 2653
imp 2733 14670
= 1246 377
imp 14672 89
all 14673
imp 14674 89
+ 380 320
+ 2910 361
= 14676 14677
imp 14678 89
all 14679
imp 14680 89
imp 14681 89
imp 14675 14682
imp 14683 89
imp 2740 14684
imp 14685 89
imp 14671 14686
imp 14687 89
= 14442 361
imp 9853 14689
= 7961 253
imp 14691 89
all 14692
imp 14693 89
imp 14694 2643
imp 14695 89
imp 14690 14696
imp 14697 89
= 3049 377
imp 14699 89
all 14700
imp 14701 89
= 2274 1393
imp 14703 89
all 14704
imp 14705 89
+ 253 361
= 14707 377
imp 7117 14708
= 7885 253
imp 14710 89
all 14711
imp 14712 89
imp 14713 2733
imp 14714 89
imp 14709 14715
imp 14716 89
= 1 14677
imp 11037 14718
+ 2930 377
= 12694 14720
imp 14721 89
all 14722
imp 14723 89
imp 14724 89
imp 2268 14725
imp 14726 89
imp 5023 14727
imp 14728 89
imp 14719 14729
imp 14730 89
+ 2908 1410
= 14732 14623
imp 14733 89
all 14734
imp 14735 89
imp 14736 89
all 14737
imp 14738 89
imp 14731 14739
imp 14717 14740
imp 7117 14741
imp 14706 14742
= 1412 1398
imp 14744 89
all 14745
imp 14746 89
+ 253 377
= 14748 1393
imp 7121 14749
+ 1398 1
= 14751 253
imp 14752 89
all 14753
imp 14754 89
imp 14755 11037
imp 14756 89
imp 14750 14757
imp 14758 89
+ 2908 5044
+ 2910 5046
= 14760 14761
imp 14762 89
all 14763
imp 14764 89
imp 14765 89
all 14766
imp 14767 89
imp 3436 14768
imp 14759 14769
imp 7121 14770
imp 14747 14771
all 14772
= 5046 1173
imp 14774 89
all 14775
imp 14776 89
= 2881 1398
imp 7168 14778
+ 1173 1
= 14780 253
imp 14781 89
all 14782
imp 14783 89
imp 14784 482
imp 14785 89
imp 14779 14786
imp 14787 89
imp 10904 2893
= 10912 2896
imp 14790 89
all 14791
imp 14792 89
imp 14793 89
imp 5062 14794
imp 14795 89
imp 10911 14796
imp 14797 89
imp 14789 14798
imp 14799 89
+ 2908 1191
+ 2910 1193
= 14801 14802
imp 14803 89
all 14804
imp 14805 89
imp 14806 89
all 14807
imp 14808 89
imp 14800 14809
imp 14788 14810
imp 7168 14811
imp 14777 14812
all 14813
all 14814
= 1193 142
imp 14816 89
all 14817
imp 14818 89
+ 2908 3853
+ 2910 3855
= 14820 14821
imp 14822 89
all 14823
imp 14824 89
imp 14825 89
all 14826
imp 14827 89
imp 2907 14828
imp 2891 14829
imp 2880 14830
imp 14819 14831
all 14832
all 14833
all 14834
spec 2926 377 3618
spec 14835 361 14836
spec 14815 301 14837
spec 14773 17 14838
spec 14743 313 14839
mp 14702 14840 3618
mp 9853 14841 3618
mp 14698 14842 3618
mp 14688 14843 3618
mp 14620 14669 14844
* 2218 2218
+ 14846 2272
= 14847 14603
imp 14848 89
all 14849
imp 14850 89
imp 14851 89
all 14852
imp 14853 89
+ 14846 2274
= 14601 14855
imp 14856 89
all 14857
imp 14858 89
imp 14859 89
all 14860
imp 14861 89
* 389 389
+ 14863 1412
= 14631 14864
imp 14865 89
all 14866
imp 14867 89
imp 14868 89
all 14869
imp 14870 89
+ 14863 1410
= 14872 1422
imp 14873 89
all 14874
imp 14875 89
imp 14876 89
all 14877
imp 14878 89
imp 14879 14638
imp 14871 14880
+ 7421 5044
= 14882 5097
imp 14883 89
all 14884
imp 14885 89
imp 14886 89
all 14887
imp 14888 89
= 14882 5047
imp 14890 89
all 14891
imp 14892 89
imp 14893 89
all 14894
imp 14895 89
imp 5054 14896
imp 14889 14897
all 14898
* 10723 10723
spec 7448 1939 7449
spec 14899 14900 14901
spec 14881 14451 14902
+ 285 1410
+ 389 1412
= 14904 14905
imp 14906 89
all 14907
imp 14908 89
imp 14909 89
all 14910
imp 14911 89
= 14904 1422
imp 14913 89
all 14914
imp 14915 89
imp 14916 89
all 14917
imp 14918 89
* 389 17
+ 14920 1412
= 14631 14921
imp 14922 89
all 14923
imp 14924 89
imp 14925 89
all 14926
imp 14927 89
imp 14919 14928
imp 14912 14929
+ 313 5044
+ 373 5046
= 14931 14932
imp 14933 89
all 14934
imp 14935 89
imp 14936 89
all 14937
imp 14938 89
* 313 127
+ 14940 5044
* 373 17
+ 14942 5046
= 14941 14943
imp 14944 89
all 14945
imp 14946 89
imp 14947 89
all 14948
imp 14949 89
imp 5054 14950
imp 14939 14951
all 14952
+ 320 1191
= 14954 7750
imp 14955 89
all 14956
imp 14957 89
imp 14958 89
all 14959
imp 14960 89
* 320 127
+ 14962 1191
= 14963 7760
imp 14964 89
all 14965
imp 14966 89
imp 14967 89
all 14968
imp 14969 89
imp 7437 14970
imp 14961 14971
all 14972
all 14973
spec 7802 17 7803
spec 14974 10723 14975
spec 14953 17 14976
spec 14930 10723 14977
imp 5058 3371
all 14979
all 14980
= 1246 8861
imp 14982 89
all 14983
imp 14984 89
+ 8866 320
= 17 14986
imp 14987 89
all 14988
imp 14989 89
imp 14990 89
imp 14985 14991
imp 14992 89
imp 14993 89
imp 14981 14994
imp 14995 89
imp 14996 89
imp 2473 14997
imp 14998 89
imp 14999 89
all 15000
imp 15001 89
imp 15002 89
all 15003
imp 15004 89
imp 1182 11498
all 15006
all 15007
imp 15008 9033
imp 15009 89
imp 15010 89
imp 1920 15011
imp 15012 89
imp 15013 89
imp 11471 15014
imp 15015 89
imp 15016 89
all 15017
imp 15018 89
imp 15019 89
all 15020
imp 15021 89
imp 15022 89
all 15023
imp 15024 89
imp 1177 4796
all 15026
all 15027
all 15028
all 15029
all 15030
imp 15031 10978
imp 15032 89
imp 15033 89
imp 284 15034
imp 15035 89
imp 15036 89
imp 269 15037
imp 15038 89
imp 15039 89
all 15040
imp 15041 89
imp 15042 89
all 15043
imp 15044 89
imp 15045 89
all 15046
imp 15047 89
imp 15048 89
all 15049
imp 15050 89
imp 15051 14912
imp 15025 15052
imp 15005 15053
imp 1182 3371
all 15055
all 15056
= 1228 9019
imp 15058 89
all 15059
imp 15060 89
+ 9024 294
= 17 15062
imp 15063 89
all 15064
imp 15065 89
imp 15066 89
imp 15061 15067
imp 15068 89
imp 15069 89
imp 15057 15070
imp 15071 89
imp 15072 89
imp 2473 15073
imp 15074 89
imp 15075 89
all 15076
imp 15077 89
imp 15078 89
all 15079
imp 15080 89
+ 802 3229
= 1 15082
imp 11605 15083
+ 1939 3160
= 11611 15085
imp 15086 89
all 15087
imp 15088 89
imp 15089 89
imp 4164 15090
imp 15091 89
imp 11610 15092
imp 15093 89
imp 15084 15094
imp 15095 89
imp 15096 1968
imp 15097 89
imp 15098 89
all 15099
imp 15100 89
imp 790 15101
imp 3845 15102
all 15103
all 15104
= 1228 9176
imp 15106 89
all 15107
imp 15108 89
+ 9181 294
= 17 15110
imp 15111 89
all 15112
imp 15113 89
imp 15114 89
imp 15109 15115
imp 15116 89
imp 15117 89
imp 15105 15118
imp 15119 89
imp 15120 89
imp 1920 15121
imp 15122 89
imp 15123 89
imp 11604 15124
imp 15125 89
imp 15126 89
all 15127
imp 15128 89
imp 15129 89
all 15130
imp 15131 89
imp 15132 89
all 15133
imp 15134 89
imp 8618 5512
all 15136
all 15137
all 15138
all 15139
all 15140
imp 15141 11142
imp 15142 89
imp 15143 89
imp 284 15144
imp 15145 89
imp 15146 89
imp 269 15147
imp 15148 89
imp 15149 89
all 15150
imp 15151 89
imp 15152 89
all 15153
imp 15154 89
imp 15155 89
all 15156
imp 15157 89
imp 15158 89
all 15159
imp 15160 89
= 14931 11676
imp 15162 89
all 15163
imp 15164 89
imp 15165 89
all 15166
imp 15167 89
imp 15161 15168
imp 15135 15169
imp 15081 15170
all 15171
imp 3845 3371
all 15173
all 15174
= 4606 9176
imp 15176 89
all 15177
imp 15178 89
+ 9181 301
= 17 15180
imp 15181 89
all 15182
imp 15183 89
imp 15184 89
imp 15179 15185
imp 15186 89
imp 15187 89
imp 15175 15188
imp 15189 89
imp 15190 89
imp 2473 15191
imp 15192 89
imp 15193 89
all 15194
imp 15195 89
imp 15196 89
all 15197
imp 15198 89
imp 11354 1887
= 312 3229
imp 15201 89
all 15202
imp 15203 89
+ 3855 127
= 15205 1886
imp 15206 89
all 15207
imp 15208 89
imp 15209 89
imp 15204 15210
imp 15211 89
imp 11361 15212
imp 15213 89
imp 15200 15214
imp 15215 89
= 3172 0
+ 802 3160
= 1 15218
imp 15217 15219
= 246 4168
imp 15221 89
all 15222
imp 15223 89
+ 4171 5
+ 1939 3172
= 15225 15226
imp 15227 89
all 15228
imp 15229 89
imp 15230 89
imp 4273 15231
imp 15232 89
imp 15224 15233
imp 15234 89
imp 15220 15235
imp 15236 89
imp 15237 1968
imp 15238 89
imp 15239 89
all 15240
imp 15241 89
imp 790 15242
imp 3486 15243
all 15244
all 15245
s 1178
* 15247 5
s 15248
= 1328 15249
imp 15250 89
all 15251
imp 15252 89
* 1 15249
+ 15254 313
= 17 15255
imp 15256 89
all 15257
imp 15258 89
imp 15259 89
imp 15253 15260
imp 15261 89
imp 15262 89
imp 15246 15263
imp 15264 89
imp 15265 89
imp 1920 15266
imp 15267 89
imp 15268 89
imp 15216 15269
imp 15270 89
imp 15271 89
all 15272
imp 15273 89
imp 15274 89
all 15275
imp 15276 89
imp 15277 89
all 15278
imp 15279 89
imp 8682 5716
all 15281
all 15282
all 15283
all 15284
all 15285
imp 15286 11289
imp 15287 89
imp 15288 89
imp 284 15289
imp 15290 89
imp 15291 89
imp 269 15292
imp 15293 89
imp 15294 89
all 15295
imp 15296 89
imp 15297 89
all 15298
imp 15299 89
imp 15300 89
all 15301
imp 15302 89
imp 15303 89
all 15304
imp 15305 89
imp 15306 11733
imp 15280 15307
imp 15199 15308
all 15309
all 15310
imp 3486 3371
all 15312
all 15313
imp 15314 15263
imp 15315 89
imp 15316 89
imp 2473 15317
imp 15318 89
imp 15319 89
all 15320
imp 15321 89
imp 15322 89
all 15323
imp 15324 89
imp 11472 1887
= 312 3160
imp 15327 89
all 15328
imp 15329 89
+ 3496 127
= 15331 1886
imp 15332 89
all 15333
imp 15334 89
imp 15335 89
imp 15330 15336
imp 15337 89
imp 11479 15338
imp 15339 89
imp 15326 15340
imp 15341 89
= 4168 0
+ 802 3172
= 1 15344
imp 15343 15345
= 246 4277
imp 15347 89
all 15348
imp 15349 89
+ 4280 5
+ 1939 4168
= 15351 15352
imp 15353 89
all 15354
imp 15355 89
imp 15356 89
imp 4654 15357
imp 15358 89
imp 15350 15359
imp 15360 89
imp 15346 15361
imp 15362 89
imp 15363 1968
imp 15364 89
imp 15365 89
all 15366
imp 15367 89
imp 790 15368
imp 3164 15369
all 15370
all 15371
s 1190
* 15373 5
s 15374
= 1328 15375
imp 15376 89
all 15377
imp 15378 89
* 1 15375
+ 15380 313
= 17 15381
imp 15382 89
all 15383
imp 15384 89
imp 15385 89
imp 15379 15386
imp 15387 89
imp 15388 89
imp 15372 15389
imp 15390 89
imp 15391 89
imp 1920 15392
imp 15393 89
imp 15394 89
imp 15342 15395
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
imp 3482 5922
all 15407
all 15408
all 15409
all 15410
all 15411
imp 15412 3560
imp 15413 89
imp 15414 89
imp 284 15415
imp 15416 89
imp 15417 89
imp 269 15418
imp 15419 89
imp 15420 89
all 15421
imp 15422 89
imp 15423 89
all 15424
imp 15425 89
imp 15426 89
all 15427
imp 15428 89
imp 15429 89
all 15430
imp 15431 89
+ 142 3853
+ 2218 3855
= 15433 15434
imp 15435 89
all 15436
imp 15437 89
imp 15438 89
all 15439
imp 15440 89
imp 15432 15441
imp 15406 15442
imp 15325 15443
all 15444
all 15445
all 15446
spec 15447 127 3618
spec 15311 17 15448
spec 15172 5 15449
spec 15054 1 15450
mp 11336 15451 3618
mp 11413 15452 3618
mp 11439 15453 3618
mp 11448 14978 15454
mp 11448 15455 15454
mp 14862 14903 15456
+ 14602 2272
= 15458 14855
imp 15459 89
all 15460
imp 15461 89
imp 15462 89
all 15463
imp 15464 89
+ 14553 1410
= 15466 1422
imp 15467 89
all 15468
imp 15469 89
imp 15470 89
all 15471
imp 15472 89
imp 15473 14561
spec 5106 14451 5107
spec 15474 14900 15475
+ 2910 2983
+ 15477 2272
+ 320 2274
= 15478 15479
imp 15480 89
all 15481
imp 15482 89
imp 15483 89
all 15484
imp 15485 89
+ 564 1809
+ 15487 2272
+ 313 2274
= 15488 15489
imp 15490 89
all 15491
imp 15492 89
imp 15493 89
all 15494
imp 15495 89
imp 15496 89
imp 15486 15497
imp 15498 89
+ 2930 1410
+ 51 10087
+ 15501 1412
= 15500 15502
imp 15503 89
all 15504
imp 15505 89
imp 15506 89
all 15507
imp 15508 89
+ 2930 10087
+ 15510 1410
+ 294 1412
= 15511 15512
imp 15513 89
all 15514
imp 15515 89
imp 15516 89
all 15517
imp 15518 89
* 127 142
+ 618 15520
+ 15521 1410
= 15522 1422
imp 15523 89
all 15524
imp 15525 89
imp 15526 89
all 15527
imp 15528 89
imp 15529 89
imp 15519 15530
imp 15531 89
= 15466 14864
imp 15533 89
all 15534
imp 15535 89
imp 15536 89
all 15537
imp 15538 89
imp 15532 15539
imp 15509 15540
+ 2928 5044
+ 2932 5046
= 15542 15543
imp 15544 89
all 15545
imp 15546 89
imp 15547 89
all 15548
imp 15549 89
+ 2941 5044
= 15551 5097
imp 15552 89
all 15553
imp 15554 89
imp 15555 89
all 15556
imp 15557 89
+ 2952 5044
= 15559 5047
imp 15560 89
all 15561
imp 15562 89
imp 15563 89
all 15564
imp 15565 89
imp 15566 89
imp 15558 15567
imp 15568 89
+ 2964 5044
+ 2966 5046
= 15570 15571
imp 15572 89
all 15573
imp 15574 89
imp 15575 89
all 15576
imp 15577 89
imp 15569 15578
imp 15550 15579
all 15580
+ 7421 1191
+ 2932 1193
= 15582 15583
imp 15584 89
all 15585
imp 15586 89
imp 15587 89
all 15588
imp 15589 89
+ 7421 2931
+ 15591 1191
= 15592 1194
imp 15593 89
all 15594
imp 15595 89
imp 15596 89
all 15597
imp 15598 89
* 313 142
* 142 313
+ 15600 15601
+ 15602 1191
= 15603 1203
imp 15604 89
all 15605
imp 15606 89
imp 15607 89
all 15608
imp 15609 89
imp 15610 89
imp 15599 15611
imp 15612 89
+ 2964 1191
* 2399 2399
+ 15615 1193
= 15614 15616
imp 15617 89
all 15618
imp 15619 89
imp 15620 89
all 15621
imp 15622 89
imp 15613 15623
imp 15590 15624
all 15625
all 15626
+ 2928 3853
+ 2932 3855
= 15628 15629
imp 15630 89
all 15631
imp 15632 89
imp 15633 89
all 15634
imp 15635 89
+ 2941 3853
= 15637 3856
imp 15638 89
all 15639
imp 15640 89
imp 15641 89
all 15642
imp 15643 89
+ 2952 3853
= 15645 3865
imp 15646 89
all 15647
imp 15648 89
imp 15649 89
all 15650
imp 15651 89
imp 15652 89
imp 15644 15653
imp 15654 89
+ 2964 3853
+ 2966 3855
= 15656 15657
imp 15658 89
all 15659
imp 15660 89
imp 15661 89
all 15662
imp 15663 89
imp 15655 15664
imp 15636 15665
all 15666
all 15667
all 15668
spec 2980 377 3618
spec 15669 5 15670
spec 15627 1 15671
spec 15581 285 15672
spec 15541 142 15673
= 15500 10351
imp 15675 89
all 15676
imp 15677 89
imp 15678 89
all 15679
imp 15680 89
imp 15051 15681
+ 2910 5044
+ 2984 5046
= 15683 15684
imp 15685 89
all 15686
imp 15687 89
imp 15688 89
all 15689
imp 15690 89
imp 15161 15691
all 15692
+ 2910 1191
+ 2984 1193
= 15694 15695
imp 15696 89
all 15697
imp 15698 89
imp 15699 89
all 15700
imp 15701 89
imp 6686 15702
all 15703
all 15704
spec 3012 377 3618
spec 15705 127 15706
spec 15693 5 15707
spec 15682 1 15708
mp 11439 15709 3618
mp 10347 15674 15710
= 287 9068
imp 15712 89
all 15713
imp 15714 89
imp 15715 4688
all 15716
all 15717
all 15718
all 15719
all 15720
s 6891
* 15722 127
s 15723
= 8011 15724
imp 15725 89
all 15726
imp 15727 89
* 1 15724
+ 15729 361
= 142 15730
imp 15731 89
all 15732
imp 15733 89
imp 15734 89
imp 15728 15735
imp 15736 89
* 15722 5
s 15738
= 4606 15739
imp 15740 89
all 15741
imp 15742 89
* 1 15739
+ 15744 301
= 17 15745
imp 15746 89
all 15747
imp 15748 89
imp 15749 89
imp 15743 15750
imp 15751 89
imp 15752 89
imp 15737 15753
imp 15754 89
imp 15755 89
imp 15721 15756
imp 15757 89
imp 15758 89
imp 284 15759
imp 15760 89
imp 15761 89
imp 269 15762
imp 15763 89
imp 15764 89
all 15765
imp 15766 89
imp 15767 89
all 15768
imp 15769 89
imp 15770 89
all 15771
imp 15772 89
imp 15773 89
all 15774
imp 15775 89
= 1328 1248
imp 15777 89
all 15778
imp 15779 89
+ 1253 313
= 17 15781
imp 15782 89
all 15783
imp 15784 89
imp 15785 89
imp 15780 15786
imp 15787 89
imp 15788 89
imp 10975 15789
imp 15790 89
imp 15791 89
imp 15031 15792
imp 15793 89
imp 15794 89
imp 284 15795
imp 15796 89
imp 15797 89
imp 269 15798
imp 15799 89
imp 15800 89
all 15801
imp 15802 89
imp 15803 89
all 15804
imp 15805 89
imp 15806 89
all 15807
imp 15808 89
imp 15809 89
all 15810
imp 15811 89
= 287 9225
imp 15813 89
all 15814
imp 15815 89
imp 15816 4796
all 15817
all 15818
all 15819
all 15820
all 15821
+ 301 301
s 15823
* 15824 127
s 15825
= 5249 15826
imp 15827 89
all 15828
imp 15829 89
* 1 15826
+ 15831 377
= 142 15832
imp 15833 89
all 15834
imp 15835 89
imp 15836 89
imp 15830 15837
imp 15838 89
* 15824 5
s 15840
= 287 15841
imp 15842 89
all 15843
imp 15844 89
* 1 15841
+ 15846 285
= 17 15847
imp 15848 89
all 15849
imp 15850 89
imp 15851 89
imp 15845 15852
imp 15853 89
imp 15854 89
imp 15839 15855
imp 15856 89
imp 15857 89
imp 15822 15858
imp 15859 89
imp 15860 89
imp 284 15861
imp 15862 89
imp 15863 89
imp 269 15864
imp 15865 89
imp 15866 89
all 15867
imp 15868 89
imp 15869 89
all 15870
imp 15871 89
imp 15872 89
all 15873
imp 15874 89
imp 15875 89
all 15876
imp 15877 89
imp 15878 15532
imp 15812 15879
imp 15141 8658
imp 15881 89
imp 15882 89
imp 284 15883
imp 15884 89
imp 15885 89
imp 269 15886
imp 15887 89
imp 15888 89
all 15889
imp 15890 89
imp 15891 89
all 15892
imp 15893 89
imp 15894 89
all 15895
imp 15896 89
imp 15897 89
all 15898
imp 15899 89
imp 8552 5512
all 15901
all 15902
all 15903
all 15904
all 15905
imp 15906 8594
imp 15907 89
imp 15908 89
imp 284 15909
imp 15910 89
imp 15911 89
imp 269 15912
imp 15913 89
imp 15914 89
all 15915
imp 15916 89
imp 15917 89
all 15918
imp 15919 89
imp 15920 89
all 15921
imp 15922 89
imp 15923 89
all 15924
imp 15925 89
imp 15926 15569
imp 15900 15927
all 15928
= 1246 8705
imp 15930 89
all 15931
imp 15932 89
+ 8710 320
= 17 15934
imp 15935 89
all 15936
imp 15937 89
imp 15938 89
imp 15933 15939
imp 15940 89
imp 15941 89
imp 8703 15942
imp 15943 89
imp 15944 89
imp 15286 15945
imp 15946 89
imp 15947 89
imp 284 15948
imp 15949 89
imp 15950 89
imp 269 15951
imp 15952 89
imp 15953 89
all 15954
imp 15955 89
imp 15956 89
all 15957
imp 15958 89
imp 15959 89
all 15960
imp 15961 89
imp 15962 89
all 15963
imp 15964 89
imp 8747 5716
all 15966
all 15967
all 15968
all 15969
all 15970
= 1328 8757
imp 15972 89
all 15973
imp 15974 89
+ 8762 313
= 142 15976
imp 15977 89
all 15978
imp 15979 89
imp 15980 89
imp 15975 15981
imp 15982 89
imp 15983 8786
imp 15984 89
imp 15985 89
imp 15971 15986
imp 15987 89
imp 15988 89
imp 284 15989
imp 15990 89
imp 15991 89
imp 269 15992
imp 15993 89
imp 15994 89
all 15995
imp 15996 89
imp 15997 89
all 15998
imp 15999 89
imp 16000 89
all 16001
imp 16002 89
imp 16003 89
all 16004
imp 16005 89
* 374 2950
+ 7421 16007
+ 16008 1191
= 16009 1194
imp 16010 89
all 16011
imp 16012 89
imp 16013 89
all 16014
imp 16015 89
+ 15600 8820
+ 16017 1191
= 16018 1203
imp 16019 89
all 16020
imp 16021 89
imp 16022 89
all 16023
imp 16024 89
imp 16025 89
imp 16016 16026
imp 16027 89
imp 16006 16028
imp 15965 16029
all 16030
all 16031
imp 8838 5922
all 16033
all 16034
all 16035
all 16036
all 16037
= 1228 8846
imp 16039 89
all 16040
imp 16041 89
+ 8851 294
= 142 16043
imp 16044 89
all 16045
imp 16046 89
imp 16047 89
imp 16042 16048
imp 16049 89
imp 16050 14994
imp 16051 89
imp 16052 89
imp 16038 16053
imp 16054 89
imp 16055 89
imp 284 16056
imp 16057 89
imp 16058 89
imp 269 16059
imp 16060 89
imp 16061 89
all 16062
imp 16063 89
imp 16064 89
all 16065
imp 16066 89
imp 16067 89
all 16068
imp 16069 89
imp 16070 89
all 16071
imp 16072 89
imp 8903 5922
all 16074
all 16075
all 16076
all 16077
all 16078
imp 16079 8945
imp 16080 89
imp 16081 89
imp 284 16082
imp 16083 89
imp 16084 89
imp 269 16085
imp 16086 89
imp 16087 89
all 16088
imp 16089 89
imp 16090 89
all 16091
imp 16092 89
imp 16093 89
all 16094
imp 16095 89
imp 16096 89
all 16097
imp 16098 89
* 374 15600
+ 3312 16100
+ 16101 3853
= 16102 3856
imp 16103 89
all 16104
imp 16105 89
imp 16106 89
all 16107
imp 16108 89
+ 3298 8819
+ 16110 3853
= 16111 3865
imp 16112 89
all 16113
imp 16114 89
imp 16115 89
all 16116
imp 16117 89
imp 16118 89
imp 16109 16119
imp 16120 89
imp 16099 16121
imp 16073 16122
all 16123
all 16124
all 16125
+ 3160 1173
= 287 16127
imp 16128 89
all 16129
imp 16130 89
imp 16131 6122
all 16132
all 16133
all 16134
all 16135
all 16136
+ 1398 301
s 16138
* 16139 127
s 16140
= 1328 16141
imp 16142 89
all 16143
imp 16144 89
* 1 16141
+ 16146 313
= 142 16147
imp 16148 89
all 16149
imp 16150 89
imp 16151 89
imp 16145 16152
imp 16153 89
* 16139 5
s 16155
= 287 16156
imp 16157 89
all 16158
imp 16159 89
* 1 16156
+ 16161 285
= 17 16162
imp 16163 89
all 16164
imp 16165 89
imp 16166 89
imp 16160 16167
imp 16168 89
imp 16169 89
imp 16154 16170
imp 16171 89
imp 16172 89
imp 16137 16173
imp 16174 89
imp 16175 89
imp 284 16176
imp 16177 89
imp 16178 89
imp 269 16179
imp 16180 89
imp 16181 89
all 16182
imp 16183 89
imp 16184 89
all 16185
imp 16186 89
imp 16187 89
all 16188
imp 16189 89
imp 16190 89
all 16191
imp 16192 89
imp 16193 9699
imp 6148 16194
all 16195
all 16196
all 16197
all 16198
+ 3172 1173
= 287 16200
imp 16201 89
all 16202
imp 16203 89
imp 16204 6323
all 16205
all 16206
all 16207
all 16208
all 16209
+ 1173 301
s 16211
* 16212 127
s 16213
= 1328 16214
imp 16215 89
all 16216
imp 16217 89
* 1 16214
+ 16219 313
= 142 16220
imp 16221 89
all 16222
imp 16223 89
imp 16224 89
imp 16218 16225
imp 16226 89
* 16212 5
s 16228
= 287 16229
imp 16230 89
all 16231
imp 16232 89
* 1 16229
+ 16234 285
= 17 16235
imp 16236 89
all 16237
imp 16238 89
imp 16239 89
imp 16233 16240
imp 16241 89
imp 16242 89
imp 16227 16243
imp 16244 89
imp 16245 89
imp 16210 16246
imp 16247 89
imp 16248 89
imp 284 16249
imp 16250 89
imp 16251 89
imp 269 16252
imp 16253 89
imp 16254 89
all 16255
imp 16256 89
imp 16257 89
all 16258
imp 16259 89
imp 16260 89
all 16261
imp 16262 89
imp 16263 89
all 16264
imp 16265 89
+ 9281 3299
+ 16267 3173
= 16268 3176
imp 16269 89
all 16270
imp 16271 89
imp 16272 89
all 16273
imp 16274 89
+ 9292 3312
+ 16276 3173
= 16277 3185
imp 16278 89
all 16279
imp 16280 89
imp 16281 89
all 16282
imp 16283 89
imp 16284 89
imp 16275 16285
imp 16286 89
imp 16266 16287
imp 6349 16288
all 16289
all 16290
all 16291
all 16292
all 16293
imp 15051 16294
imp 9314 6538
all 16296
all 16297
all 16298
all 16299
all 16300
imp 16301 9356
imp 16302 89
imp 16303 89
imp 284 16304
imp 16305 89
imp 16306 89
imp 269 16307
imp 16308 89
imp 16309 89
all 16310
imp 16311 89
imp 16312 89
all 16313
imp 16314 89
imp 16315 89
all 16316
imp 16317 89
imp 16318 89
all 16319
imp 16320 89
imp 16321 6651
imp 6564 16322
all 16323
all 16324
all 16325
all 16326
all 16327
imp 15161 16328
all 16329
spec 6809 127 6810
spec 16330 5 16331
spec 16295 1 16332
mp 11439 16333 3618
spec 16199 127 16334
spec 16126 5 16335
spec 16032 1 16336
spec 15929 285 16337
spec 15880 142 16338
mp 11439 16339 3618
= 5249 6832
imp 16341 89
all 16342
imp 16343 89
+ 6837 377
= 142 16345
imp 16346 89
all 16347
imp 16348 89
imp 16349 89
imp 16344 16350
imp 16351 89
= 8011 2583
imp 16353 89
all 16354
imp 16355 89
+ 2588 361
= 17 16357
imp 16358 89
all 16359
imp 16360 89
imp 16361 89
imp 16356 16362
imp 16363 89
imp 16364 89
imp 16352 16365
imp 16366 89
imp 16367 89
imp 6830 16368
imp 16369 89
imp 16370 89
imp 284 16371
imp 16372 89
imp 16373 89
imp 269 16374
imp 16375 89
imp 16376 89
all 16377
imp 16378 89
imp 16379 89
all 16380
imp 16381 89
imp 16382 89
all 16383
imp 16384 89
imp 16385 89
all 16386
imp 16387 89
+ 127 127
= 294 1
* 142 253
= 16391 1
* 127 6908
* 142 6908
= 16394 1
+ 3014 3014
* 142 51
+ 16397 16397
= 16398 1
+ 127 3014
+ 142 16397
= 16401 143
spec 53 127 3618
refl 16400
law 16404
subst 16402 3014 127 16403 16405
+ 1 16397
= 16398 16407
refl 16396
law 16409
subst 16408 3014 127 16403 16410
subst 16399 16400 16389 16406 16411
* 142 246
+ 16397 537
= 16413 16414
* 285 8
+ 1552 1555
= 16416 16417
all 16418
spec 74 127 3618
spec 16419 51 16420
spec 16415 51 16421
subst 16395 16396 16389 16412 16422
= 16391 537
refl 10594
law 16425
subst 16424 253 6908 6959 16426
subst 16392 16393 16389 16423 16427
subst 16390 10594 16389 16428 3618
subst 16388 320 16389 16429 3618
mp 15776 16340 16430
mp 15499 15711 16431
mp 15465 15476 16432
mp 14854 15457 16433
mp 14610 14845 16434
subst 14561 14562 14563 14600 16435
subst 14450 14451 14452 14552 16436
mp 14400 14441 16437
mp 14389 3618 16438
intro 16439
gen 16440
mp 14364 3618 16441
intro 16442
dne 16443
mp 14381 3618 16444
intro 16445
gen 16446
mp 14367 14372 16447
intro 16448
dne 16449
intro 16450
mp 14052 3618 3618
intro 16452
intro 16453
mp 14054 3618 16454
intro 16455
dne 16456
mp 14052 16451 16457
intro 16458
mp 14033 3618 3618
intro 16460
intro 16461
mp 14054 3618 16462
intro 16463
dne 16464
mp 14033 16459 16465
intro 16466
mp 14055 16467 3618
mp 14362 3618 16468
intro 16469
gen 16470
mp 14057 14353 16471
intro 16472
dne 16473
intro 16474
mp 13892 3618 3618
intro 16476
intro 16477
mp 13894 3618 16478
intro 16479
dne 16480
mp 13892 16475 16481
intro 16482
mp 13891 3618 3618
intro 16484
intro 16485
mp 13894 3618 16486
intro 16487
dne 16488
mp 13891 16483 16489
intro 16490
mp 13895 16491 3618
mp 14003 3618 16492
intro 16493
gen 16494
mp 13897 13995 16495
intro 16496
dne 16497
intro 16498
intro 16499
intro 16500
gen 16501
gen 16502
gen 16503
gen 16504
intro 16505
gen 16506
mp 12650 13867 16507
intro 16508
intro 16509
intro 16510
intro 16511
gen 16512
gen 16513
gen 16514
mp 3605 12570 16515
intro 16516
imp 1320 3202
all 16518
all 16519
all 16520
all 16521
all 16522
= 1228 1331
imp 16524 89
all 16525
imp 16526 89
+ 1336 294
= 142 16528
imp 16529 89
all 16530
imp 16531 89
imp 16532 89
imp 16527 16533
imp 16534 89
imp 16535 14077
imp 16536 89
imp 16537 89
imp 16523 16538
imp 16539 89
imp 16540 89
imp 284 16541
imp 16542 89
imp 16543 89
imp 269 16544
imp 16545 89
imp 16546 89
all 16547
imp 16548 89
imp 16549 89
all 16550
imp 16551 89
imp 16552 89
all 16553
imp 16554 89
imp 16555 89
all 16556
imp 16557 89
+ 3229 1316
= 287 16559
imp 16560 89
all 16561
imp 16562 89
imp 16563 3202
all 16564
all 16565
all 16566
all 16567
all 16568
+ 1393 1229
s 16570
* 16571 127
s 16572
= 1328 16573
imp 16574 89
all 16575
imp 16576 89
* 1 16573
+ 16578 313
= 142 16579
imp 16580 89
all 16581
imp 16582 89
imp 16583 89
imp 16577 16584
imp 16585 89
* 16571 5
s 16587
= 287 16588
imp 16589 89
all 16590
imp 16591 89
* 1 16588
+ 16593 285
= 17 16594
imp 16595 89
all 16596
imp 16597 89
imp 16598 89
imp 16592 16599
imp 16600 89
imp 16601 89
imp 16586 16602
imp 16603 89
imp 16604 89
imp 16569 16605
imp 16606 89
imp 16607 89
imp 284 16608
imp 16609 89
imp 16610 89
imp 269 16611
imp 16612 89
imp 16613 89
all 16614
imp 16615 89
imp 16616 89
all 16617
imp 16618 89
imp 16619 89
all 16620
imp 16621 89
imp 16622 89
all 16623
imp 16624 89
imp 16625 3325
imp 16558 16626
all 16627
all 16628
all 16629
all 16630
imp 3331 16631
all 16632
imp 13395 13678
imp 16634 89
imp 16635 89
imp 284 16636
imp 16637 89
imp 16638 89
imp 269 16639
imp 16640 89
imp 16641 89
all 16642
imp 16643 89
imp 16644 89
all 16645
imp 16646 89
imp 16647 89
all 16648
imp 16649 89
imp 16650 89
all 16651
imp 16652 89
+ 1190 0
= 287 16654
imp 16655 89
all 16656
imp 16657 89
imp 16658 3523
all 16659
all 16660
all 16661
all 16662
all 16663
s 7882
* 16665 127
s 16666
= 1328 16667
imp 16668 89
all 16669
imp 16670 89
* 1 16667
+ 16672 313
= 142 16673
imp 16674 89
all 16675
imp 16676 89
imp 16677 89
imp 16671 16678
imp 16679 89
* 16665 5
s 16681
= 287 16682
imp 16683 89
all 16684
imp 16685 89
* 1 16682
+ 16687 285
= 17 16688
imp 16689 89
all 16690
imp 16691 89
imp 16692 89
imp 16686 16693
imp 16694 89
imp 16695 89
imp 16680 16696
imp 16697 89
imp 16698 89
imp 16664 16699
imp 16700 89
imp 16701 89
imp 284 16702
imp 16703 89
imp 16704 89
imp 269 16705
imp 16706 89
imp 16707 89
all 16708
imp 16709 89
imp 16710 89
all 16711
imp 16712 89
imp 16713 89
all 16714
imp 16715 89
imp 16716 89
all 16717
imp 16718 89
+ 16101 3581
+ 127 1937
= 16720 16721
imp 16722 89
all 16723
imp 16724 89
imp 16725 89
all 16726
imp 16727 89
+ 16110 3581
= 16729 12802
imp 16730 89
all 16731
imp 16732 89
imp 16733 89
all 16734
imp 16735 89
imp 16736 89
imp 16728 16737
imp 16738 89
imp 16719 16739
imp 16653 16740
all 16741
all 16742
all 16743
all 16744
ind 3331
* 294 313
* 320 17
* 374 16748
+ 16747 16749
+ 16750 3301
= 16751 12184
imp 16752 89
all 16753
imp 16754 89
imp 16755 89
all 16756
imp 16757 89
* 294 17
+ 16759 8976
+ 16760 3301
= 16761 3303
imp 16762 89
all 16763
imp 16764 89
imp 16765 89
all 16766
imp 16767 89
imp 16768 89
imp 16758 16769
imp 16770 89
= 127 51
imp 16772 1772
= 4606 256
imp 16774 89
all 16775
imp 16776 89
+ 261 301
= 142 16778
imp 16779 89
all 16780
imp 16781 89
imp 16782 89
imp 16777 16783
imp 16784 89
imp 16785 2332
imp 16786 89
imp 16787 89
imp 13488 16788
imp 16789 89
imp 16790 89
imp 284 16791
imp 16792 89
imp 16793 89
imp 269 16794
imp 16795 89
imp 16796 89
all 16797
imp 16798 89
imp 16799 89
all 16800
imp 16801 89
imp 16802 89
all 16803
imp 16804 89
imp 16805 89
all 16806
imp 16807 89
imp 7946 207
imp 16809 89
imp 16808 16810
imp 13567 2335
imp 16812 89
imp 16813 89
imp 284 16814
imp 16815 89
imp 16816 89
imp 269 16817
imp 16818 89
imp 16819 89
all 16820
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
imp 16831 2358
all 16832
spec 2361 320 3618
spec 16833 127 16834
spec 16811 17 16835
mp 16653 16836 3618
mp 482 3618 3618
intro 16838
intro 16839
mp 16773 16837 16840
intro 16841
dne 16842
refl 17
law 16844
subst 483 17 0 16843 16845
* 374 5122
+ 16759 16847
+ 16848 3301
= 16849 12184
imp 16850 89
all 16851
imp 16852 89
imp 16853 89
all 16854
imp 16855 89
+ 5157 16748
+ 16857 3301
= 16858 3303
imp 16859 89
all 16860
imp 16861 89
imp 16862 89
all 16863
imp 16864 89
imp 16865 89
imp 16856 16866
imp 16867 89
= 1 142
mp 16772 3618 3618
intro 16870
intro 16871
mp 16773 16837 16872
intro 16873
dne 16874
refl 127
law 16876
subst 16869 127 51 16875 16877
* 294 51
+ 16879 16847
+ 16880 3301
= 16881 12184
imp 16882 89
all 16883
imp 16884 89
imp 16885 89
all 16886
imp 16887 89
+ 5157 7658
+ 16889 3301
= 16890 3315
imp 16891 89
all 16892
imp 16893 89
imp 16894 89
all 16895
imp 16896 89
imp 16897 89
imp 16888 16898
imp 16899 89
= 285 5
= 142 1
imp 16902 89
imp 16901 16903
imp 8682 3523
all 16905
all 16906
all 16907
all 16908
all 16909
imp 16910 11289
imp 16911 89
imp 16912 89
imp 284 16913
imp 16914 89
imp 16915 89
imp 269 16916
imp 16917 89
imp 16918 89
all 16919
imp 16920 89
imp 16921 89
all 16922
imp 16923 89
imp 16924 89
all 16925
imp 16926 89
imp 16927 89
all 16928
imp 16929 89
= 8011 8690
imp 16931 89
all 16932
imp 16933 89
+ 8695 361
= 142 16935
imp 16936 89
all 16937
imp 16938 89
imp 16939 89
imp 16934 16940
imp 16941 89
= 4606 8705
imp 16943 89
all 16944
imp 16945 89
+ 8710 301
= 17 16947
imp 16948 89
all 16949
imp 16950 89
imp 16951 89
imp 16946 16952
imp 16953 89
imp 16954 89
imp 16942 16955
imp 16956 89
imp 16957 89
imp 16910 16958
imp 16959 89
imp 16960 89
imp 284 16961
imp 16962 89
imp 16963 89
imp 269 16964
imp 16965 89
imp 16966 89
all 16967
imp 16968 89
imp 16969 89
all 16970
imp 16971 89
imp 16972 89
all 16973
imp 16974 89
imp 16975 89
all 16976
imp 16977 89
imp 8838 3202
all 16979
all 16980
all 16981
all 16982
all 16983
= 5249 8846
imp 16985 89
all 16986
imp 16987 89
+ 8851 377
= 142 16989
imp 16990 89
all 16991
imp 16992 89
imp 16993 89
imp 16988 16994
imp 16995 89
= 8011 8861
imp 16997 89
all 16998
imp 16999 89
+ 8866 361
= 17 17001
imp 17002 89
all 17003
imp 17004 89
imp 17005 89
imp 17000 17006
imp 17007 89
imp 17008 89
imp 16996 17009
imp 17010 89
imp 17011 89
imp 16984 17012
imp 17013 89
imp 17014 89
imp 284 17015
imp 17016 89
imp 17017 89
imp 269 17018
imp 17019 89
imp 17020 89
all 17021
imp 17022 89
imp 17023 89
all 17024
imp 17025 89
imp 17026 89
all 17027
imp 17028 89
imp 17029 89
all 17030
imp 17031 89
= 1246 8846
imp 17033 89
all 17034
imp 17035 89
+ 8851 320
= 142 17037
imp 17038 89
all 17039
imp 17040 89
imp 17041 89
imp 17036 17042
imp 17043 89
imp 17044 9590
imp 17045 89
imp 17046 89
imp 16984 17047
imp 17048 89
imp 17049 89
imp 284 17050
imp 17051 89
imp 17052 89
imp 269 17053
imp 17054 89
imp 17055 89
all 17056
imp 17057 89
imp 17058 89
all 17059
imp 17060 89
imp 17061 89
all 17062
imp 17063 89
imp 17064 89
all 17065
imp 17066 89
= 313 17
= 285 1
imp 17069 89
imp 17068 17070
imp 17071 89
imp 17067 17072
imp 17032 17073
imp 8996 4198
all 17075
all 17076
all 17077
all 17078
all 17079
= 5316 9004
imp 17081 89
all 17082
imp 17083 89
+ 9009 1393
= 142 17085
imp 17086 89
all 17087
imp 17088 89
imp 17089 89
imp 17084 17090
imp 17091 89
= 5249 9019
imp 17093 89
all 17094
imp 17095 89
+ 9024 377
= 17 17097
imp 17098 89
all 17099
imp 17100 89
imp 17101 89
imp 17096 17102
imp 17103 89
imp 17104 89
imp 17092 17105
imp 17106 89
imp 17107 89
imp 17080 17108
imp 17109 89
imp 17110 89
imp 284 17111
imp 17112 89
imp 17113 89
imp 269 17114
imp 17115 89
imp 17116 89
all 17117
imp 17118 89
imp 17119 89
all 17120
imp 17121 89
imp 17122 89
all 17123
imp 17124 89
imp 17125 89
all 17126
imp 17127 89
= 1328 9004
imp 17129 89
all 17130
imp 17131 89
+ 9009 313
= 142 17133
imp 17134 89
all 17135
imp 17136 89
imp 17137 89
imp 17132 17138
imp 17139 89
= 287 9019
imp 17141 89
all 17142
imp 17143 89
+ 9024 285
= 17 17145
imp 17146 89
all 17147
imp 17148 89
imp 17149 89
imp 17144 17150
imp 17151 89
imp 17152 89
imp 17140 17153
imp 17154 89
imp 17155 89
imp 17080 17156
imp 17157 89
imp 17158 89
imp 284 17159
imp 17160 89
imp 17161 89
imp 269 17162
imp 17163 89
imp 17164 89
all 17165
imp 17166 89
imp 17167 89
all 17168
imp 17169 89
imp 17170 89
all 17171
imp 17172 89
imp 17173 89
all 17174
imp 17175 89
= 313 1
imp 17177 89
imp 8247 17178
imp 17179 89
imp 17176 17180
imp 17128 17181
all 17182
imp 9153 4307
all 17184
all 17185
all 17186
all 17187
all 17188
= 5520 9161
imp 17190 89
all 17191
imp 17192 89
+ 9166 1398
= 142 17194
imp 17195 89
all 17196
imp 17197 89
imp 17198 89
imp 17193 17199
imp 17200 89
imp 17201 9190
imp 17202 89
imp 17203 89
imp 17189 17204
imp 17205 89
imp 17206 89
imp 284 17207
imp 17208 89
imp 17209 89
imp 269 17210
imp 17211 89
imp 17212 89
all 17213
imp 17214 89
imp 17215 89
all 17216
imp 17217 89
imp 17218 89
all 17219
imp 17220 89
imp 17221 89
all 17222
imp 17223 89
= 1328 9161
imp 17225 89
all 17226
imp 17227 89
+ 9166 313
= 142 17229
imp 17230 89
all 17231
imp 17232 89
imp 17233 89
imp 17228 17234
imp 17235 89
= 287 9176
imp 17237 89
all 17238
imp 17239 89
+ 9181 285
= 17 17241
imp 17242 89
all 17243
imp 17244 89
imp 17245 89
imp 17240 17246
imp 17247 89
imp 17248 89
imp 17236 17249
imp 17250 89
imp 17251 89
imp 17189 17252
imp 17253 89
imp 17254 89
imp 284 17255
imp 17256 89
imp 17257 89
imp 269 17258
imp 17259 89
imp 17260 89
all 17261
imp 17262 89
imp 17263 89
all 17264
imp 17265 89
imp 17266 89
all 17267
imp 17268 89
imp 17269 89
all 17270
imp 17271 89
= 294 5
imp 17273 635
imp 17274 89
imp 17272 17275
imp 17224 17276
all 17277
all 17278
= 287 4168
imp 17280 89
all 17281
imp 17282 89
imp 17283 4688
all 17284
all 17285
all 17286
all 17287
all 17288
* 15247 127
s 17290
= 1228 17291
imp 17292 89
all 17293
imp 17294 89
* 1 17291
+ 17296 294
= 142 17297
imp 17298 89
all 17299
imp 17300 89
imp 17301 89
imp 17295 17302
imp 17303 89
= 1246 15249
imp 17305 89
all 17306
imp 17307 89
+ 15254 320
= 17 17309
imp 17310 89
all 17311
imp 17312 89
imp 17313 89
imp 17308 17314
imp 17315 89
imp 17316 89
imp 17304 17317
imp 17318 89
imp 17319 89
imp 17289 17320
imp 17321 89
imp 17322 89
imp 284 17323
imp 17324 89
imp 17325 89
imp 269 17326
imp 17327 89
imp 17328 89
all 17329
imp 17330 89
imp 17331 89
all 17332
imp 17333 89
imp 17334 89
all 17335
imp 17336 89
imp 17337 89
all 17338
imp 17339 89
= 1328 17291
imp 17341 89
all 17342
imp 17343 89
+ 17296 313
= 142 17345
imp 17346 89
all 17347
imp 17348 89
imp 17349 89
imp 17344 17350
imp 17351 89
= 287 15249
imp 17353 89
all 17354
imp 17355 89
+ 15254 285
= 17 17357
imp 17358 89
all 17359
imp 17360 89
imp 17361 89
imp 17356 17362
imp 17363 89
imp 17364 89
imp 17352 17365
imp 17366 89
imp 17367 89
imp 17289 17368
imp 17369 89
imp 17370 89
imp 284 17371
imp 17372 89
imp 17373 89
imp 269 17374
imp 17375 89
imp 17376 89
all 17377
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
imp 17388 637
imp 17340 17389
all 17390
all 17391
all 17392
imp 15031 1265
imp 17394 89
imp 17395 89
imp 284 17396
imp 17397 89
imp 17398 89
imp 269 17399
imp 17400 89
imp 17401 89
all 17402
imp 17403 89
imp 17404 89
all 17405
imp 17406 89
imp 17407 89
all 17408
imp 17409 89
imp 17410 89
all 17411
imp 17412 89
imp 15031 2190
imp 17414 89
imp 17415 89
imp 284 17416
imp 17417 89
imp 17418 89
imp 269 17419
imp 17420 89
imp 17421 89
all 17422
imp 17423 89
imp 17424 89
all 17425
imp 17426 89
imp 17427 89
all 17428
imp 17429 89
imp 17430 89
all 17431
imp 17432 89
imp 17433 637
imp 17413 17434
all 17435
all 17436
all 17437
all 17438
spec 2449 320 3618
spec 17439 313 17440
spec 17393 285 17441
spec 17279 142 17442
spec 17183 5 17443
spec 17074 1 17444
mp 16978 17445 3618
imp 6824 3202
all 17447
all 17448
all 17449
all 17450
all 17451
imp 17452 6861
imp 17453 89
imp 17454 89
imp 284 17455
imp 17456 89
imp 17457 89
imp 269 17458
imp 17459 89
imp 17460 89
all 17461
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
subst 17472 7830 313 7836 3618
mp 16930 17446 17473
mp 16902 3618 3618
intro 17475
intro 17476
mp 16904 17474 17477
intro 17478
dne 17479
= 16881 3315
imp 17481 89
all 17482
imp 17483 89
imp 17484 89
all 17485
imp 17486 89
+ 320 2651
= 16890 17488
imp 17489 89
all 17490
imp 17491 89
imp 17492 89
all 17493
imp 17494 89
imp 17495 89
imp 17487 17496
imp 17497 89
mp 16901 3618 3618
intro 17499
intro 17500
mp 16904 17474 17501
intro 17502
dne 17503
+ 16879 3016
+ 17505 3301
+ 294 2651
= 17506 17507
imp 17508 89
all 17509
imp 17510 89
imp 17511 89
all 17512
imp 17513 89
+ 5157 3027
+ 17515 3301
= 17516 3315
imp 17517 89
all 17518
imp 17519 89
imp 17520 89
all 17521
imp 17522 89
imp 17523 89
imp 17514 17524
imp 17525 89
+ 3017 378
= 17527 381
imp 17528 89
all 17529
imp 17530 89
imp 17531 89
all 17532
imp 17533 89
+ 3028 378
= 17535 392
imp 17536 89
all 17537
imp 17538 89
imp 17539 89
all 17540
imp 17541 89
imp 17542 89
imp 17534 17543
imp 17544 89
all 17545
spec 3041 320 3618
spec 17546 285 17547
spec 17526 142 17548
subst 17498 285 5 17504 17549
subst 16900 142 1 17480 17550
subst 16868 51 127 16878 17551
subst 16771 0 17 16846 17552
intro 17553
intro 17554
gen 17555
gen 17556
gen 17557
gen 17558
mp 16745 16746 17559
= 1328 377
imp 17561 89
all 17562
imp 17563 89
= 287 377
imp 17565 89
all 17566
imp 17567 89
imp 17568 89
imp 17564 17569
imp 17570 89
+ 2220 3047
= 17572 3077
imp 17573 89
all 17574
imp 17575 89
imp 17576 89
all 17577
imp 17578 89
+ 2231 3047
= 17580 3088
imp 17581 89
all 17582
imp 17583 89
imp 17584 89
all 17585
imp 17586 89
imp 17587 89
imp 17579 17588
imp 17589 89
imp 17590 89
imp 17571 17591
imp 17592 89
imp 17593 89
imp 11309 17594
imp 17595 89
imp 17596 89
all 17597
imp 17598 89
imp 17599 89
all 17600
= 287 15247
imp 17602 89
all 17603
imp 17604 89
imp 17605 4198
all 17606
all 17607
all 17608
all 17609
all 17610
* 14102 127
s 17612
= 4606 17613
imp 17614 89
all 17615
imp 17616 89
* 1 17613
+ 17618 301
= 142 17619
imp 17620 89
all 17621
imp 17622 89
imp 17623 89
imp 17617 17624
imp 17625 89
= 287 14104
imp 17627 89
all 17628
imp 17629 89
+ 14109 285
= 17 17631
imp 17632 89
all 17633
imp 17634 89
imp 17635 89
imp 17630 17636
imp 17637 89
imp 17638 89
imp 17626 17639
imp 17640 89
imp 17641 89
imp 17611 17642
imp 17643 89
imp 17644 89
imp 284 17645
imp 17646 89
imp 17647 89
imp 269 17648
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
imp 17659 89
all 17660
imp 17661 89
= 1246 1393
imp 17663 89
all 17664
imp 17665 89
imp 11042 89
imp 17666 17667
imp 17668 89
+ 2220 2272
= 17670 7687
imp 17671 89
all 17672
imp 17673 89
imp 17674 89
all 17675
imp 17676 89
+ 2231 2272
+ 142 2274
= 17678 17679
imp 17680 89
all 17681
imp 17682 89
imp 17683 89
all 17684
imp 17685 89
imp 17686 89
imp 17677 17687
imp 17688 89
imp 17689 89
imp 17669 17690
imp 17691 89
imp 17692 89
imp 9613 17693
imp 17694 89
imp 17695 89
all 17696
imp 17697 89
imp 17698 89
all 17699
imp 17700 89
imp 17662 17701
= 287 15373
imp 17703 89
all 17704
imp 17705 89
imp 17706 4307
all 17707
all 17708
all 17709
all 17710
all 17711
s 5248
* 17713 127
s 17714
= 1328 17715
imp 17716 89
all 17717
imp 17718 89
* 1 17715
+ 17720 313
= 142 17721
imp 17722 89
all 17723
imp 17724 89
imp 17725 89
imp 17719 17726
imp 17727 89
* 17713 5
s 17729
= 287 17730
imp 17731 89
all 17732
imp 17733 89
* 1 17730
+ 17735 285
= 17 17736
imp 17737 89
all 17738
imp 17739 89
imp 17740 89
imp 17734 17741
imp 17742 89
imp 17743 89
imp 17728 17744
imp 17745 89
imp 17746 89
imp 17712 17747
imp 17748 89
imp 17749 89
imp 284 17750
imp 17751 89
imp 17752 89
imp 269 17753
imp 17754 89
imp 17755 89
all 17756
imp 17757 89
imp 17758 89
all 17759
imp 17760 89
imp 17761 89
all 17762
imp 17763 89
imp 17764 89
all 17765
imp 17766 89
imp 9002 17156
imp 17768 89
imp 17769 89
imp 284 17770
imp 17771 89
imp 17772 89
imp 269 17773
imp 17774 89
imp 17775 89
all 17776
imp 17777 89
imp 17778 89
all 17779
imp 17780 89
imp 17781 89
all 17782
imp 17783 89
imp 17784 89
all 17785
imp 17786 89
= 293 1398
imp 17788 89
all 17789
imp 17790 89
imp 7160 89
imp 17791 17792
imp 17793 89
+ 2220 1410
+ 285 1412
= 17795 17796
imp 17797 89
all 17798
imp 17799 89
imp 17800 89
all 17801
imp 17802 89
+ 2231 1410
= 17804 5442
imp 17805 89
all 17806
imp 17807 89
imp 17808 89
all 17809
imp 17810 89
imp 17811 89
imp 17803 17812
imp 17813 89
imp 17814 89
imp 17794 17815
imp 17816 89
imp 17817 89
imp 17787 17818
imp 17819 89
imp 17820 89
all 17821
imp 17822 89
imp 17823 89
all 17824
imp 17825 89
imp 17767 17826
all 17827
imp 2101 4688
all 17829
all 17830
all 17831
all 17832
all 17833
imp 17834 2142
imp 17835 89
imp 17836 89
imp 284 17837
imp 17838 89
imp 17839 89
imp 269 17840
imp 17841 89
imp 17842 89
all 17843
imp 17844 89
imp 17845 89
all 17846
imp 17847 89
imp 17848 89
all 17849
imp 17850 89
imp 17851 89
all 17852
imp 17853 89
imp 1177 5512
all 17855
all 17856
all 17857
all 17858
all 17859
imp 17860 2190
imp 17861 89
imp 17862 89
imp 284 17863
imp 17864 89
imp 17865 89
imp 269 17866
imp 17867 89
imp 17868 89
all 17869
imp 17870 89
imp 17871 89
all 17872
imp 17873 89
imp 17874 89
all 17875
imp 17876 89
imp 17877 89
all 17878
imp 17879 89
= 293 1173
imp 17881 89
all 17882
imp 17883 89
imp 11341 89
imp 17884 17885
imp 17886 89
+ 2220 5044
+ 285 5046
= 17888 17889
imp 17890 89
all 17891
imp 17892 89
imp 17893 89
all 17894
imp 17895 89
+ 2231 5044
+ 142 5046
= 17897 17898
imp 17899 89
all 17900
imp 17901 89
imp 17902 89
all 17903
imp 17904 89
imp 17905 89
imp 17896 17906
imp 17907 89
imp 17908 89
imp 17887 17909
imp 17910 89
imp 17911 89
imp 17880 17912
imp 17913 89
imp 17914 89
all 17915
imp 17916 89
imp 17917 89
all 17918
imp 17919 89
imp 17854 17920
all 17921
all 17922
spec 2259 294 3618
spec 17923 142 17924
spec 17828 127 17925
spec 17702 17 17926
mp 16558 17927 3618
* 301 313
* 374 3297
+ 17929 17930
+ 17931 378
= 17932 12278
imp 17933 89
all 17934
imp 17935 89
imp 17936 89
all 17937
imp 17938 89
+ 9281 16747
+ 17940 378
= 17941 381
imp 17942 89
all 17943
imp 17944 89
imp 17945 89
all 17946
imp 17947 89
imp 17948 89
imp 17939 17949
imp 17950 89
* 374 17929
+ 3133 17952
+ 17953 3047
= 17954 3050
imp 17955 89
all 17956
imp 17957 89
imp 17958 89
all 17959
imp 17960 89
* 301 320
+ 3121 17962
+ 17963 3047
= 17964 3062
imp 17965 89
all 17966
imp 17967 89
imp 17968 89
all 17969
imp 17970 89
imp 17971 89
imp 17961 17972
imp 17973 89
+ 4277 3160
= 287 17975
imp 17976 89
all 17977
imp 17978 89
imp 17979 4796
all 17980
all 17981
all 17982
all 17983
all 17984
+ 1190 1398
s 17986
* 17987 127
s 17988
= 1328 17989
imp 17990 89
all 17991
imp 17992 89
* 1 17989
+ 17994 313
= 142 17995
imp 17996 89
all 17997
imp 17998 89
imp 17999 89
imp 17993 18000
imp 18001 89
* 17987 5
s 18003
= 287 18004
imp 18005 89
all 18006
imp 18007 89
* 1 18004
+ 18009 285
= 17 18010
imp 18011 89
all 18012
imp 18013 89
imp 18014 89
imp 18008 18015
imp 18016 89
imp 18017 89
imp 18002 18018
imp 18019 89
imp 18020 89
imp 17985 18021
imp 18022 89
imp 18023 89
imp 284 18024
imp 18025 89
imp 18026 89
imp 269 18027
imp 18028 89
imp 18029 89
all 18030
imp 18031 89
imp 18032 89
all 18033
imp 18034 89
imp 18035 89
all 18036
imp 18037 89
imp 18038 89
all 18039
imp 18040 89
= 1328 1398
imp 18042 89
all 18043
imp 18044 89
imp 3482 89
imp 18045 18046
imp 18047 89
+ 320 1412
= 17795 18049
imp 18050 89
all 18051
imp 18052 89
imp 18053 89
all 18054
imp 18055 89
+ 313 1412
= 17804 18057
imp 18058 89
all 18059
imp 18060 89
imp 18061 89
all 18062
imp 18063 89
imp 18064 89
imp 18056 18065
imp 18066 89
imp 18067 89
imp 18048 18068
imp 18069 89
imp 18070 89
imp 18041 18071
imp 18072 89
imp 18073 89
all 18074
imp 18075 89
imp 18076 89
all 18077
+ 3172 1190
s 18079
= 287 18080
imp 18081 89
all 18082
imp 18083 89
imp 18084 4307
all 18085
all 18086
all 18087
all 18088
all 18089
+ 1173 377
s 18091
s 18092
* 18093 127
s 18094
= 1228 18095
imp 18096 89
all 18097
imp 18098 89
* 1 18095
+ 18100 294
= 142 18101
imp 18102 89
all 18103
imp 18104 89
imp 18105 89
imp 18099 18106
imp 18107 89
* 18093 5
s 18109
= 1246 18110
imp 18111 89
all 18112
imp 18113 89
* 1 18110
+ 18115 320
= 17 18116
imp 18117 89
all 18118
imp 18119 89
imp 18120 89
imp 18114 18121
imp 18122 89
imp 18123 89
imp 18108 18124
imp 18125 89
imp 18126 89
imp 18090 18127
imp 18128 89
imp 18129 89
imp 284 18130
imp 18131 89
imp 18132 89
imp 269 18133
imp 18134 89
imp 18135 89
all 18136
imp 18137 89
imp 18138 89
all 18139
imp 18140 89
imp 18141 89
all 18142
imp 18143 89
imp 18144 89
all 18145
imp 18146 89
+ 4168 3229
s 18148
= 287 18149
imp 18150 89
all 18151
imp 18152 89
imp 18153 4688
all 18154
all 18155
all 18156
all 18157
all 18158
+ 1178 1393
s 18160
s 18161
* 18162 127
s 18163
= 4606 18164
imp 18165 89
all 18166
imp 18167 89
* 1 18164
+ 18169 301
= 142 18170
imp 18171 89
all 18172
imp 18173 89
imp 18174 89
imp 18168 18175
imp 18176 89
* 18162 5
s 18178
= 287 18179
imp 18180 89
all 18181
imp 18182 89
* 1 18179
+ 18184 285
= 17 18185
imp 18186 89
all 18187
imp 18188 89
imp 18189 89
imp 18183 18190
imp 18191 89
imp 18192 89
imp 18177 18193
imp 18194 89
imp 18195 89
imp 18159 18196
imp 18197 89
imp 18198 89
imp 284 18199
imp 18200 89
imp 18201 89
imp 269 18202
imp 18203 89
imp 18204 89
all 18205
imp 18206 89
imp 18207 89
all 18208
imp 18209 89
imp 18210 89
all 18211
imp 18212 89
imp 18213 89
all 18214
imp 18215 89
+ 4658 3172
= 287 18217
imp 18218 89
all 18219
imp 18220 89
imp 18221 5512
all 18222
all 18223
all 18224
all 18225
all 18226
s 3230
* 18228 127
s 18229
= 1328 18230
imp 18231 89
all 18232
imp 18233 89
* 1 18230
+ 18235 313
= 142 18236
imp 18237 89
all 18238
imp 18239 89
imp 18240 89
imp 18234 18241
imp 18242 89
* 18228 5
s 18244
= 287 18245
imp 18246 89
all 18247
imp 18248 89
* 1 18245
+ 18250 285
= 17 18251
imp 18252 89
all 18253
imp 18254 89
imp 18255 89
imp 18249 18256
imp 18257 89
imp 18258 89
imp 18243 18259
imp 18260 89
imp 18261 89
imp 18227 18262
imp 18263 89
imp 18264 89
imp 284 18265
imp 18266 89
imp 18267 89
imp 269 18268
imp 18269 89
imp 18270 89
all 18271
imp 18272 89
imp 18273 89
all 18274
imp 18275 89
imp 18276 89
all 18277
imp 18278 89
imp 18279 89
all 18280
imp 18281 89
= 1246 1173
imp 18283 89
all 18284
imp 18285 89
imp 18286 17885
imp 18287 89
+ 294 5046
= 17888 18289
imp 18290 89
all 18291
imp 18292 89
imp 18293 89
all 18294
imp 18295 89
imp 18296 17906
imp 18297 89
imp 18298 89
imp 18288 18299
imp 18300 89
imp 18301 89
imp 18282 18302
imp 18303 89
imp 18304 89
all 18305
imp 18306 89
imp 18307 89
all 18308
imp 18309 89
imp 18216 18310
s 17975
= 287 18312
imp 18313 89
all 18314
imp 18315 89
imp 18316 4796
all 18317
all 18318
all 18319
all 18320
all 18321
s 17987
* 18323 127
s 18324
= 1328 18325
imp 18326 89
all 18327
imp 18328 89
* 1 18325
+ 18330 313
= 142 18331
imp 18332 89
all 18333
imp 18334 89
imp 18335 89
imp 18329 18336
imp 18337 89
* 18323 5
s 18339
= 287 18340
imp 18341 89
all 18342
imp 18343 89
* 1 18340
+ 18345 285
= 17 18346
imp 18347 89
all 18348
imp 18349 89
imp 18350 89
imp 18344 18351
imp 18352 89
imp 18353 89
imp 18338 18354
imp 18355 89
imp 18356 89
imp 18322 18357
imp 18358 89
imp 18359 89
imp 284 18360
imp 18361 89
imp 18362 89
imp 269 18363
imp 18364 89
imp 18365 89
all 18366
imp 18367 89
imp 18368 89
all 18369
imp 18370 89
imp 18371 89
all 18372
imp 18373 89
imp 18374 89
all 18375
imp 18376 89
+ 4766 4168
= 287 18378
imp 18379 89
all 18380
imp 18381 89
imp 18382 5716
all 18383
all 18384
all 18385
all 18386
all 18387
+ 3160 1178
s 18389
* 18390 127
s 18391
= 1328 18392
imp 18393 89
all 18394
imp 18395 89
* 1 18392
+ 18397 313
= 142 18398
imp 18399 89
all 18400
imp 18401 89
imp 18402 89
imp 18396 18403
imp 18404 89
* 18390 5
s 18406
= 287 18407
imp 18408 89
all 18409
imp 18410 89
* 1 18407
+ 18412 285
= 17 18413
imp 18414 89
all 18415
imp 18416 89
imp 18417 89
imp 18411 18418
imp 18419 89
imp 18420 89
imp 18405 18421
imp 18422 89
imp 18423 89
imp 18388 18424
imp 18425 89
imp 18426 89
imp 284 18427
imp 18428 89
imp 18429 89
imp 269 18430
imp 18431 89
imp 18432 89
all 18433
imp 18434 89
imp 18435 89
all 18436
imp 18437 89
imp 18438 89
all 18439
imp 18440 89
imp 18441 89
all 18442
imp 18443 89
= 293 1178
imp 18445 89
all 18446
imp 18447 89
imp 11459 89
imp 18448 18449
imp 18450 89
+ 2220 1191
+ 285 1193
= 18452 18453
imp 18454 89
all 18455
imp 18456 89
imp 18457 89
all 18458
imp 18459 89
+ 2231 1191
= 18461 7750
imp 18462 89
all 18463
imp 18464 89
imp 18465 89
all 18466
imp 18467 89
imp 18468 89
imp 18460 18469
imp 18470 89
imp 18471 89
imp 18451 18472
imp 18473 89
imp 18474 89
imp 18444 18475
imp 18476 89
imp 18477 89
all 18478
imp 18479 89
imp 18480 89
all 18481
imp 18482 89
imp 18377 18483
all 18484
imp 2101 5512
all 18486
all 18487
all 18488
all 18489
all 18490
imp 18491 2142
imp 18492 89
imp 18493 89
imp 284 18494
imp 18495 89
imp 18496 89
imp 269 18497
imp 18498 89
imp 18499 89
all 18500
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
imp 9448 2190
imp 18512 89
imp 18513 89
imp 284 18514
imp 18515 89
imp 18516 89
imp 269 18517
imp 18518 89
imp 18519 89
all 18520
imp 18521 89
imp 18522 89
all 18523
imp 18524 89
imp 18525 89
all 18526
imp 18527 89
imp 18528 89
all 18529
imp 18530 89
= 293 1190
imp 18532 89
all 18533
imp 18534 89
imp 11592 89
imp 18535 18536
imp 18537 89
+ 2220 3853
+ 285 3855
= 18539 18540
imp 18541 89
all 18542
imp 18543 89
imp 18544 89
all 18545
imp 18546 89
+ 2231 3853
= 18548 7773
imp 18549 89
all 18550
imp 18551 89
imp 18552 89
all 18553
imp 18554 89
imp 18555 89
imp 18547 18556
imp 18557 89
imp 18558 89
imp 18538 18559
imp 18560 89
imp 18561 89
imp 18531 18562
imp 18563 89
imp 18564 89
all 18565
imp 18566 89
imp 18567 89
all 18568
imp 18569 89
imp 18511 18570
all 18571
all 18572
+ 301 313
spec 2259 361 3618
spec 18573 18574 18575
spec 18485 127 18576
spec 18311 17 18577
imp 6824 4688
all 18579
all 18580
all 18581
all 18582
all 18583
= 4606 6832
imp 18585 89
all 18586
imp 18587 89
+ 6837 301
= 142 18589
imp 18590 89
all 18591
imp 18592 89
imp 18593 89
imp 18588 18594
imp 18595 89
= 1228 2583
imp 18597 89
all 18598
imp 18599 89
+ 2588 294
= 17 18601
imp 18602 89
all 18603
imp 18604 89
imp 18605 89
imp 18600 18606
imp 18607 89
imp 18608 89
imp 18596 18609
imp 18610 89
imp 18611 89
imp 18584 18612
imp 18613 89
imp 18614 89
imp 284 18615
imp 18616 89
imp 18617 89
imp 269 18618
imp 18619 89
imp 18620 89
all 18621
imp 18622 89
imp 18623 89
all 18624
imp 18625 89
imp 18626 89
all 18627
imp 18628 89
imp 18629 89
all 18630
imp 18631 89
+ 301 1327
s 18574
+ 361 1245
= 18635 1
+ 313 301
+ 51 18637
+ 361 320
s 18639
= 1 18640
= 18640 1
+ 18637 51
+ 320 361
+ 18644 51
= 18645 1
+ 313 7704
spec 14586 301 14592
+ 301 51
+ 313 18649
+ 361 51
+ 320 18651
= 18652 7822
+ 1 361
= 7952 18654
spec 15 301 3618
spec 18655 51 18656
refl 18650
law 18658
subst 18653 18649 7704 18657 18659
+ 18644 1
+ 320 7952
= 18661 18662
+ 294 5
+ 18664 1
= 18665 14587
all 18666
spec 23 313 3618
spec 18667 301 18668
spec 18663 51 18669
subst 18646 18650 18647 18660 18670
subst 18646 18647 18638 18648 18671
s 18637
= 1 18645
+ 18637 0
s 18675
+ 18644 0
s 18677
= 18678 208
add0 18637
law 18680
refl 18676
law 18682
subst 18679 18675 18637 18681 18683
addS 18637 0
law 18685
subst 18646 18676 18673 18684 18686
refl 18643
law 18688
subst 18674 18643 18673 18687 18689
= 18640 208
spec 18655 313 18656
refl 18634
law 18693
subst 18691 18574 18637 18692 18694
subst 18642 18673 18643 18690 18695
subst 18642 18643 18638 18672 18696
subst 18641 18634 18638 18697 18694
+ 301 7651
+ 361 7653
= 18700 1
+ 51 18574
+ 51 18639
= 18703 246
refl 18702
law 18705
subst 18704 18574 18637 18692 18706
+ 361 246
+ 51 7952
= 18708 18709
+ 377 8
+ 5 7961
= 18711 18712
all 18713
spec 34 301 3618
spec 18714 51 18715
spec 18710 313 18716
subst 18701 18702 18638 18707 18717
= 18635 7952
refl 18633
law 18720
subst 18719 1327 7651 7846 18721
subst 18636 18699 18638 18718 18722
subst 18636 18638 18634 18698 18723
subst 18632 18633 18634 18724 3618
mp 18147 18578 18725
* 374 3133
+ 3058 18727
+ 18728 2272
= 18729 15489
imp 18730 89
all 18731
imp 18732 89
imp 18733 89
all 18734
imp 18735 89
+ 3120 3044
+ 18737 2272
+ 285 2274
= 18738 18739
imp 18740 89
all 18741
imp 18742 89
imp 18743 89
all 18744
imp 18745 89
imp 18746 89
imp 18736 18747
imp 18748 89
* 1393 301
* 374 3058
+ 18750 18751
+ 18752 1410
= 18753 18049
imp 18754 89
all 18755
imp 18756 89
imp 18757 89
all 18758
imp 18759 89
* 1393 294
+ 18761 3043
+ 18762 1410
= 18763 18057
imp 18764 89
all 18765
imp 18766 89
imp 18767 89
all 18768
imp 18769 89
imp 18770 89
imp 18760 18771
imp 18772 89
= 1411 7696
imp 18774 89
all 18775
imp 18776 89
imp 18777 89
all 18778
imp 18779 89
= 1421 15512
imp 18781 89
all 18782
imp 18783 89
imp 18784 89
all 18785
imp 18786 89
imp 18787 89
imp 18780 18788
imp 18789 89
* 374 5858
+ 6052 18791
+ 18792 1410
= 18793 1413
imp 18794 89
all 18795
imp 18796 89
imp 18797 89
all 18798
imp 18799 89
+ 6062 9536
+ 18801 1410
= 18802 1422
imp 18803 89
all 18804
imp 18805 89
imp 18806 89
all 18807
imp 18808 89
imp 18809 89
imp 18800 18810
imp 18811 89
* 1398 313
* 374 6052
+ 18813 18814
+ 18815 5044
= 18816 17898
imp 18817 89
all 18818
imp 18819 89
imp 18820 89
all 18821
imp 18822 89
* 1393 313
+ 6217 18824
+ 18825 5044
= 18826 5097
imp 18827 89
all 18828
imp 18829 89
imp 18830 89
all 18831
imp 18832 89
imp 18833 89
imp 18823 18834
imp 18835 89
* 374 285
+ 2399 18837
+ 18838 5044
= 18839 7727
imp 18840 89
all 18841
imp 18842 89
imp 18843 89
all 18844
imp 18845 89
+ 313 373
+ 18847 5044
+ 301 5046
= 18848 18849
imp 18850 89
all 18851
imp 18852 89
imp 18853 89
all 18854
imp 18855 89
imp 18856 89
imp 18846 18857
imp 18858 89
* 374 127
+ 389 18860
+ 18861 5044
= 18862 18289
imp 18863 89
all 18864
imp 18865 89
imp 18866 89
all 18867
imp 18868 89
+ 142 2218
+ 18870 5044
= 18871 5047
imp 18872 89
all 18873
imp 18874 89
imp 18875 89
all 18876
imp 18877 89
imp 18878 89
imp 18869 18879
imp 18880 89
* 1398 361
* 374 18750
+ 18882 18883
+ 18884 5044
= 18885 18289
imp 18886 89
all 18887
imp 18888 89
imp 18889 89
all 18890
imp 18891 89
* 1398 301
* 1393 361
+ 18893 18894
+ 18895 5044
= 18896 5047
imp 18897 89
all 18898
imp 18899 89
imp 18900 89
all 18901
imp 18902 89
imp 18903 89
imp 18892 18904
imp 18905 89
imp 18881 18906
imp 18859 18907
imp 18836 18908
* 1173 320
* 374 18813
+ 18910 18911
+ 18912 1191
= 18913 18453
imp 18914 89
all 18915
imp 18916 89
imp 18917 89
all 18918
imp 18919 89
* 1173 313
* 1398 320
+ 18921 18922
+ 18923 1191
= 18924 7750
imp 18925 89
all 18926
imp 18927 89
imp 18928 89
all 18929
imp 18930 89
imp 18931 89
imp 18920 18932
imp 18933 89
+ 2387 1191
+ 377 1193
= 18935 18936
imp 18937 89
all 18938
imp 18939 89
imp 18940 89
all 18941
imp 18942 89
+ 2400 1191
+ 361 1193
= 18944 18945
imp 18946 89
all 18947
imp 18948 89
imp 18949 89
all 18950
imp 18951 89
imp 18952 89
imp 18943 18953
imp 18954 89
* 1173 377
* 374 18882
+ 18956 18957
+ 18958 1191
= 18959 1194
imp 18960 89
all 18961
imp 18962 89
imp 18963 89
all 18964
imp 18965 89
* 1173 361
* 1398 377
+ 18967 18968
+ 18969 1191
= 18970 1203
imp 18971 89
all 18972
imp 18973 89
imp 18974 89
all 18975
imp 18976 89
imp 18977 89
imp 18966 18978
imp 18979 89
imp 1213 18980
imp 18955 18981
imp 18934 18982
all 18983
* 1178 294
* 374 18910
+ 18985 18986
+ 18987 3853
+ 313 3855
= 18988 18989
imp 18990 89
all 18991
imp 18992 89
imp 18993 89
all 18994
imp 18995 89
* 1178 320
* 1173 294
+ 18997 18998
+ 18999 3853
= 19000 7773
imp 19001 89
all 19002
imp 19003 89
imp 19004 89
all 19005
imp 19006 89
imp 19007 89
imp 18996 19008
imp 19009 89
* 374 320
+ 3085 19011
+ 19012 3853
+ 1393 3855
= 19013 19014
imp 19015 89
all 19016
imp 19017 89
imp 19018 89
all 19019
imp 19020 89
+ 294 2385
+ 19022 3853
+ 377 3855
= 19023 19024
imp 19025 89
all 19026
imp 19027 89
imp 19028 89
all 19029
imp 19030 89
imp 19031 89
imp 19021 19032
imp 19033 89
+ 2399 375
+ 19035 3853
= 19036 3856
imp 19037 89
all 19038
imp 19039 89
imp 19040 89
all 19041
imp 19042 89
+ 313 389
+ 19044 3853
= 19045 3865
imp 19046 89
all 19047
imp 19048 89
imp 19049 89
all 19050
imp 19051 89
imp 19052 89
imp 19043 19053
imp 19054 89
* 1178 1393
* 374 18956
+ 19056 19057
+ 19058 3853
= 19059 3856
imp 19060 89
all 19061
imp 19062 89
imp 19063 89
all 19064
imp 19065 89
* 1178 377
* 1173 1393
+ 19067 19068
+ 19069 3853
= 19070 3865
imp 19071 89
all 19072
imp 19073 89
imp 19074 89
all 19075
imp 19076 89
imp 19077 89
imp 19066 19078
imp 19079 89
imp 19055 19080
imp 19034 19081
imp 19010 19082
all 19083
all 19084
* 1190 301
* 374 18985
+ 19086 19087
+ 19088 3494
+ 285 3496
= 19089 19090
imp 19091 89
all 19092
imp 19093 89
imp 19094 89
all 19095
imp 19096 89
* 1190 294
* 1178 301
+ 19098 19099
+ 19100 3494
+ 142 3496
= 19101 19102
imp 19103 89
all 19104
imp 19105 89
imp 19106 89
all 19107
imp 19108 89
imp 19109 89
imp 19097 19110
imp 19111 89
+ 3075 3494
+ 1398 3496
= 19113 19114
imp 19115 89
all 19116
imp 19117 89
imp 19118 89
all 19119
imp 19120 89
+ 3086 3494
+ 1393 3496
= 19122 19123
imp 19124 89
all 19125
imp 19126 89
imp 19127 89
all 19128
imp 19129 89
imp 19130 89
imp 19121 19131
imp 19132 89
* 1190 1398
* 374 19056
+ 19134 19135
+ 19136 3494
= 19137 3497
imp 19138 89
all 19139
imp 19140 89
imp 19141 89
all 19142
imp 19143 89
* 1190 1393
* 1178 1398
+ 19145 19146
+ 19147 3494
= 19148 3506
imp 19149 89
all 19150
imp 19151 89
imp 19152 89
all 19153
imp 19154 89
imp 19155 89
imp 19144 19156
imp 19157 89
imp 3516 19158
imp 19133 19159
imp 19112 19160
all 19161
all 19162
all 19163
* 3229 361
* 374 19086
+ 19165 19166
+ 19167 3173
+ 285 3175
= 19168 19169
imp 19170 89
all 19171
imp 19172 89
imp 19173 89
all 19174
imp 19175 89
* 3229 301
* 1190 361
+ 19177 19178
+ 19179 3173
+ 142 3175
= 19180 19181
imp 19182 89
all 19183
imp 19184 89
imp 19185 89
all 19186
imp 19187 89
imp 19188 89
imp 19176 19189
imp 19190 89
* 374 301
+ 4205 19192
+ 19193 3173
+ 1173 3175
= 19194 19195
imp 19196 89
all 19197
imp 19198 89
imp 19199 89
all 19200
imp 19201 89
+ 361 3073
+ 19203 3173
+ 313 3175
= 19204 19205
imp 19206 89
all 19207
imp 19208 89
imp 19209 89
all 19210
imp 19211 89
imp 19212 89
imp 19202 19213
imp 19214 89
* 3229 1173
* 1190 313
* 374 19217
+ 19216 19218
+ 19219 3173
= 19220 3176
imp 19221 89
all 19222
imp 19223 89
imp 19224 89
all 19225
imp 19226 89
* 3229 313
* 1190 1173
+ 19228 19229
+ 19230 3173
= 19231 3185
imp 19232 89
all 19233
imp 19234 89
imp 19235 89
all 19236
imp 19237 89
imp 19238 89
imp 19227 19239
imp 19240 89
imp 3195 19241
imp 19215 19242
imp 19191 19243
all 19244
all 19245
all 19246
all 19247
* 3160 377
* 374 19165
+ 19249 19250
+ 19251 4169
+ 285 4171
= 19252 19253
imp 19254 89
all 19255
imp 19256 89
imp 19257 89
all 19258
imp 19259 89
* 3160 361
* 3229 377
+ 19261 19262
+ 19263 4169
+ 142 4171
= 19264 19265
imp 19266 89
all 19267
imp 19268 89
imp 19269 89
all 19270
imp 19271 89
imp 19272 89
imp 19260 19273
imp 19274 89
* 374 361
+ 3720 19276
+ 19277 4169
+ 320 4171
= 19278 19279
imp 19280 89
all 19281
imp 19282 89
imp 19283 89
all 19284
imp 19285 89
+ 377 4205
+ 19287 4169
+ 313 4171
= 19288 19289
imp 19290 89
all 19291
imp 19292 89
imp 19293 89
all 19294
imp 19295 89
imp 19296 89
imp 19286 19297
imp 19298 89
* 3160 320
* 374 19228
+ 19300 19301
+ 19302 4169
= 19303 4172
imp 19304 89
all 19305
imp 19306 89
imp 19307 89
all 19308
imp 19309 89
* 3160 313
* 3229 320
+ 19311 19312
+ 19313 4169
= 19314 4181
imp 19315 89
all 19316
imp 19317 89
imp 19318 89
all 19319
imp 19320 89
imp 19321 89
imp 19310 19322
imp 19323 89
imp 4191 19324
imp 19299 19325
imp 19275 19326
all 19327
all 19328
all 19329
all 19330
all 19331
* 3172 1393
* 3160 294
* 374 19334
+ 19333 19335
+ 19336 4278
+ 285 4280
= 19337 19338
imp 19339 89
all 19340
imp 19341 89
imp 19342 89
all 19343
imp 19344 89
* 3172 294
* 3160 1393
+ 19346 19347
+ 19348 4278
+ 142 4280
= 19349 19350
imp 19351 89
all 19352
imp 19353 89
imp 19354 89
all 19355
imp 19356 89
imp 19357 89
imp 19345 19358
imp 19359 89
+ 3945 3074
+ 19361 4278
+ 320 4280
= 19362 19363
imp 19364 89
all 19365
imp 19366 89
imp 19367 89
all 19368
imp 19369 89
+ 1393 3085
+ 19371 4278
+ 313 4280
= 19372 19373
imp 19374 89
all 19375
imp 19376 89
imp 19377 89
all 19378
imp 19379 89
imp 19380 89
imp 19370 19381
imp 19382 89
* 3172 320
* 374 19311
+ 19384 19385
+ 19386 4278
= 19387 4281
imp 19388 89
all 19389
imp 19390 89
imp 19391 89
all 19392
imp 19393 89
* 3172 313
+ 19395 19300
+ 19396 4278
= 19397 4290
imp 19398 89
all 19399
imp 19400 89
imp 19401 89
all 19402
imp 19403 89
imp 19404 89
imp 19394 19405
imp 19406 89
imp 4300 19407
imp 19383 19408
imp 19360 19409
all 19410
all 19411
all 19412
all 19413
all 19414
all 19415
* 4168 301
* 374 19346
+ 19417 19418
+ 19419 4659
+ 285 4661
= 19420 19421
imp 19422 89
all 19423
imp 19424 89
imp 19425 89
all 19426
imp 19427 89
* 4168 294
* 3172 301
+ 19429 19430
+ 19431 4659
+ 142 4661
= 19432 19433
imp 19434 89
all 19435
imp 19436 89
imp 19437 89
all 19438
imp 19439 89
imp 19440 89
imp 19428 19441
imp 19442 89
+ 3075 4659
+ 320 4661
= 19444 19445
imp 19446 89
all 19447
imp 19448 89
imp 19449 89
all 19450
imp 19451 89
+ 3086 4659
+ 313 4661
= 19453 19454
imp 19455 89
all 19456
imp 19457 89
imp 19458 89
all 19459
imp 19460 89
imp 19461 89
imp 19452 19462
imp 19463 89
* 4168 320
* 374 19395
+ 19465 19466
+ 19467 4659
= 19468 4662
imp 19469 89
all 19470
imp 19471 89
imp 19472 89
all 19473
imp 19474 89
* 4168 313
+ 19476 19384
+ 19477 4659
= 19478 4671
imp 19479 89
all 19480
imp 19481 89
imp 19482 89
all 19483
imp 19484 89
imp 19485 89
imp 19475 19486
imp 19487 89
imp 4681 19488
imp 19464 19489
imp 19443 19490
all 19491
all 19492
all 19493
all 19494
all 19495
all 19496
all 19497
* 4277 301
+ 19499 3045
+ 19500 4767
+ 285 4769
= 19501 19502
imp 19503 89
all 19504
imp 19505 89
imp 19506 89
all 19507
imp 19508 89
* 4277 294
+ 19510 3059
+ 19511 4767
+ 142 4769
= 19512 19513
imp 19514 89
all 19515
imp 19516 89
imp 19517 89
all 19518
imp 19519 89
imp 19520 89
imp 19509 19521
imp 19522 89
+ 3075 4767
+ 320 4769
= 19524 19525
imp 19526 89
all 19527
imp 19528 89
imp 19529 89
all 19530
imp 19531 89
+ 3086 4767
+ 313 4769
= 19533 19534
imp 19535 89
all 19536
imp 19537 89
imp 19538 89
all 19539
imp 19540 89
imp 19541 89
imp 19532 19542
imp 19543 89
* 4277 320
+ 19545 3122
+ 19546 4767
= 19547 4770
imp 19548 89
all 19549
imp 19550 89
imp 19551 89
all 19552
imp 19553 89
* 4277 313
+ 19555 3133
+ 19556 4767
= 19557 4779
imp 19558 89
all 19559
imp 19560 89
imp 19561 89
all 19562
imp 19563 89
imp 19564 89
imp 19554 19565
imp 19566 89
imp 4789 19567
imp 19544 19568
imp 19523 19569
all 19570
all 19571
all 19572
all 19573
all 19574
all 19575
all 19576
all 19577
+ 3046 5483
+ 285 5485
= 19579 19580
imp 19581 89
all 19582
imp 19583 89
imp 19584 89
all 19585
imp 19586 89
+ 3060 5483
+ 142 5485
= 19588 19589
imp 19590 89
all 19591
imp 19592 89
imp 19593 89
all 19594
imp 19595 89
imp 19596 89
imp 19587 19597
imp 19598 89
+ 3075 5483
+ 320 5485
= 19600 19601
imp 19602 89
all 19603
imp 19604 89
imp 19605 89
all 19606
imp 19607 89
+ 3086 5483
+ 313 5485
= 19609 19610
imp 19611 89
all 19612
imp 19613 89
imp 19614 89
all 19615
imp 19616 89
imp 19617 89
imp 19608 19618
imp 19619 89
+ 3123 5483
= 19621 5486
imp 19622 89
all 19623
imp 19624 89
imp 19625 89
all 19626
imp 19627 89
+ 3134 5483
= 19629 5495
imp 19630 89
all 19631
imp 19632 89
imp 19633 89
all 19634
imp 19635 89
imp 19636 89
imp 19628 19637
imp 19638 89
imp 5505 19639
imp 19620 19640
imp 19599 19641
all 19642
all 19643
all 19644
all 19645
all 19646
all 19647
all 19648
all 19649
all 19650
spec 3158 1393 3618
spec 19651 361 19652
spec 19578 301 19653
spec 19498 127 19654
spec 19416 17 19655
spec 19332 320 19656
spec 19248 313 19657
spec 19164 5 19658
spec 19085 1 19659
spec 18984 285 19660
spec 18909 142 19661
= 1228 9004
imp 19663 89
all 19664
imp 19665 89
+ 9009 294
= 142 19667
imp 19668 89
all 19669
imp 19670 89
imp 19671 89
imp 19666 19672
imp 19673 89
imp 19674 9033
imp 19675 89
imp 19676 89
imp 9002 19677
imp 19678 89
imp 19679 89
imp 284 19680
imp 19681 89
imp 19682 89
imp 269 19683
imp 19684 89
imp 19685 89
all 19686
imp 19687 89
imp 19688 89
all 19689
imp 19690 89
imp 19691 89
all 19692
imp 19693 89
imp 19694 89
all 19695
imp 19696 89
= 4606 9161
imp 19698 89
all 19699
imp 19700 89
+ 9166 301
= 142 19702
imp 19703 89
all 19704
imp 19705 89
imp 19706 89
imp 19701 19707
imp 19708 89
imp 19709 15118
imp 19710 89
imp 19711 89
imp 9159 19712
imp 19713 89
imp 19714 89
imp 284 19715
imp 19716 89
imp 19717 89
imp 269 19718
imp 19719 89
imp 19720 89
all 19721
imp 19722 89
imp 19723 89
all 19724
imp 19725 89
imp 19726 89
all 19727
imp 19728 89
imp 19729 89
all 19730
imp 19731 89
= 1246 18230
imp 19733 89
all 19734
imp 19735 89
+ 18235 320
= 142 19737
imp 19738 89
all 19739
imp 19740 89
imp 19741 89
imp 19736 19742
imp 19743 89
imp 19744 18259
imp 19745 89
imp 19746 89
imp 18227 19747
imp 19748 89
imp 19749 89
imp 284 19750
imp 19751 89
imp 19752 89
imp 269 19753
imp 19754 89
imp 19755 89
all 19756
imp 19757 89
imp 19758 89
all 19759
imp 19760 89
imp 19761 89
all 19762
imp 19763 89
imp 19764 89
all 19765
imp 19766 89
= 18826 5047
imp 19768 89
all 19769
imp 19770 89
imp 19771 89
all 19772
imp 19773 89
imp 19774 89
imp 18823 19775
imp 19776 89
imp 19767 19777
imp 19732 19778
imp 17283 5716
all 19780
all 19781
all 19782
all 19783
all 19784
= 8011 17291
imp 19786 89
all 19787
imp 19788 89
+ 17296 361
= 142 19790
imp 19791 89
all 19792
imp 19793 89
imp 19794 89
imp 19789 19795
imp 19796 89
= 4606 15249
imp 19798 89
all 19799
imp 19800 89
+ 15254 301
= 17 19802
imp 19803 89
all 19804
imp 19805 89
imp 19806 89
imp 19801 19807
imp 19808 89
imp 19809 89
imp 19797 19810
imp 19811 89
imp 19812 89
imp 19785 19813
imp 19814 89
imp 19815 89
imp 284 19816
imp 19817 89
imp 19818 89
imp 269 19819
imp 19820 89
imp 19821 89
all 19822
imp 19823 89
imp 19824 89
all 19825
imp 19826 89
imp 19827 89
all 19828
imp 19829 89
imp 19830 89
all 19831
imp 19832 89
= 18913 1194
imp 19834 89
all 19835
imp 19836 89
imp 19837 89
all 19838
imp 19839 89
= 18924 1203
imp 19841 89
all 19842
imp 19843 89
imp 19844 89
all 19845
imp 19846 89
imp 19847 89
imp 19840 19848
imp 19849 89
imp 18444 19850
imp 19833 19851
all 19852
= 287 4277
imp 19854 89
all 19855
imp 19856 89
imp 19857 5922
all 19858
all 19859
all 19860
all 19861
all 19862
* 15373 127
s 19864
= 5249 19865
imp 19866 89
all 19867
imp 19868 89
* 1 19865
+ 19870 377
= 142 19871
imp 19872 89
all 19873
imp 19874 89
imp 19875 89
imp 19869 19876
imp 19877 89
= 1246 15375
imp 19879 89
all 19880
imp 19881 89
+ 15380 320
= 17 19883
imp 19884 89
all 19885
imp 19886 89
imp 19887 89
imp 19882 19888
imp 19889 89
imp 19890 89
imp 19878 19891
imp 19892 89
imp 19893 89
imp 19863 19894
imp 19895 89
imp 19896 89
imp 284 19897
imp 19898 89
imp 19899 89
imp 269 19900
imp 19901 89
imp 19902 89
all 19903
imp 19904 89
imp 19905 89
all 19906
imp 19907 89
imp 19908 89
all 19909
imp 19910 89
imp 19911 89
all 19912
imp 19913 89
+ 5482 4277
= 287 19915
imp 19916 89
all 19917
imp 19918 89
imp 19919 5922
all 19920
all 19921
all 19922
all 19923
all 19924
* 18080 127
s 19926
= 1328 19927
imp 19928 89
all 19929
imp 19930 89
* 1 19927
+ 19932 313
= 142 19933
imp 19934 89
all 19935
imp 19936 89
imp 19937 89
imp 19931 19938
imp 19939 89
* 18080 5
s 19941
= 287 19942
imp 19943 89
all 19944
imp 19945 89
* 1 19942
+ 19947 285
= 17 19948
imp 19949 89
all 19950
imp 19951 89
imp 19952 89
imp 19946 19953
imp 19954 89
imp 19955 89
imp 19940 19956
imp 19957 89
imp 19958 89
imp 19925 19959
imp 19960 89
imp 19961 89
imp 284 19962
imp 19963 89
imp 19964 89
imp 269 19965
imp 19966 89
imp 19967 89
all 19968
imp 19969 89
imp 19970 89
all 19971
imp 19972 89
imp 19973 89
all 19974
imp 19975 89
imp 19976 89
all 19977
imp 19978 89
* 374 6428
+ 18985 19980
+ 19981 3853
= 19982 3856
imp 19983 89
all 19984
imp 19985 89
imp 19986 89
all 19987
imp 19988 89
* 1178 142
+ 19990 18998
+ 19991 3853
= 19992 3865
imp 19993 89
all 19994
imp 19995 89
imp 19996 89
all 19997
imp 19998 89
imp 19999 89
imp 19989 20000
imp 20001 89
imp 19979 20002
imp 19914 20003
all 20004
all 20005
= 287 4658
imp 20007 89
all 20008
imp 20009 89
imp 20010 6122
all 20011
all 20012
all 20013
all 20014
all 20015
s 3229
* 20017 127
s 20018
= 1228 20019
imp 20020 89
all 20021
imp 20022 89
* 1 20019
+ 20024 294
= 142 20025
imp 20026 89
all 20027
imp 20028 89
imp 20029 89
imp 20023 20030
imp 20031 89
* 20017 5
s 20033
= 1246 20034
imp 20035 89
all 20036
imp 20037 89
* 1 20034
+ 20039 320
= 17 20040
imp 20041 89
all 20042
imp 20043 89
imp 20044 89
imp 20038 20045
imp 20046 89
imp 20047 89
imp 20032 20048
imp 20049 89
imp 20050 89
imp 20016 20051
imp 20052 89
imp 20053 89
imp 284 20054
imp 20055 89
imp 20056 89
imp 269 20057
imp 20058 89
imp 20059 89
all 20060
imp 20061 89
imp 20062 89
all 20063
imp 20064 89
imp 20065 89
all 20066
imp 20067 89
imp 20068 89
all 20069
imp 20070 89
+ 5686 4658
= 287 20072
imp 20073 89
all 20074
imp 20075 89
imp 20076 6122
all 20077
all 20078
all 20079
all 20080
all 20081
* 18149 127
s 20083
= 1328 20084
imp 20085 89
all 20086
imp 20087 89
* 1 20084
+ 20089 313
= 142 20090
imp 20091 89
all 20092
imp 20093 89
imp 20094 89
imp 20088 20095
imp 20096 89
* 18149 5
s 20098
= 287 20099
imp 20100 89
all 20101
imp 20102 89
* 1 20099
+ 20104 285
= 17 20105
imp 20106 89
all 20107
imp 20108 89
imp 20109 89
imp 20103 20110
imp 20111 89
imp 20112 89
imp 20097 20113
imp 20114 89
imp 20115 89
imp 20082 20116
imp 20117 89
imp 20118 89
imp 284 20119
imp 20120 89
imp 20121 89
imp 269 20122
imp 20123 89
imp 20124 89
all 20125
imp 20126 89
imp 20127 89
all 20128
imp 20129 89
imp 20130 89
all 20131
imp 20132 89
imp 20133 89
all 20134
imp 20135 89
* 1190 285
* 374 19990
+ 20137 20138
+ 20139 3494
= 20140 3497
imp 20141 89
all 20142
imp 20143 89
imp 20144 89
all 20145
imp 20146 89
* 1190 142
* 1178 285
+ 20148 20149
+ 20150 3494
= 20151 3506
imp 20152 89
all 20153
imp 20154 89
imp 20155 89
all 20156
imp 20157 89
imp 20158 89
imp 20147 20159
imp 20160 89
imp 20136 20161
imp 20071 20162
all 20163
all 20164
all 20165
spec 20166 127 3618
spec 20006 17 20167
spec 19853 5 20168
spec 19779 1 20169
mp 19697 20170 3618
mp 18041 20171 3618
mp 18812 19662 20172
mp 18790 20173 3618
mp 18067 20174 3618
intro 20175
mp 18067 3618 3618
intro 20177
intro 20178
mp 18069 3618 20179
intro 20180
dne 20181
mp 18067 20176 20182
intro 20183
mp 18048 3618 3618
intro 20185
intro 20186
mp 18069 3618 20187
intro 20188
dne 20189
mp 18048 20184 20190
intro 20191
mp 18070 3618 3618
intro 20193
intro 20194
mp 18072 3618 20195
intro 20196
dne 20197
mp 18070 20192 20198
intro 20199
mp 18041 3618 3618
intro 20201
intro 20202
mp 18072 3618 20203
intro 20204
dne 20205
mp 18041 20200 20206
intro 20207
mp 18073 20208 3618
mp 18773 3618 20209
intro 20210
gen 20211
mp 18075 3618 20212
intro 20213
dne 20214
mp 18749 3618 20215
intro 20216
gen 20217
mp 18078 18726 20218
intro 20219
dne 20220
intro 20221
mp 17590 3618 3618
intro 20223
intro 20224
mp 17592 3618 20225
intro 20226
dne 20227
mp 17590 20222 20228
intro 20229
mp 17571 3618 3618
intro 20231
intro 20232
mp 17592 3618 20233
intro 20234
dne 20235
mp 17571 20230 20236
intro 20237
mp 17593 3618 3618
intro 20239
intro 20240
mp 17595 3618 20241
intro 20242
dne 20243
mp 17593 20238 20244
intro 20245
mp 11309 3618 3618
intro 20247
intro 20248
mp 17595 3618 20249
intro 20250
dne 20251
mp 11309 20246 20252
intro 20253
mp 17596 20254 3618
mp 17974 3618 20255
intro 20256
gen 20257
mp 17598 3618 20258
intro 20259
dne 20260
mp 17951 3618 20261
intro 20262
gen 20263
mp 17601 17928 20264
intro 20265
dne 20266
intro 20267
intro 20268
gen 20269
gen 20270
gen 20271
gen 20272
intro 20273
gen 20274
mp 16633 17560 20275
intro 20276
gen 20277
gen 20278
gen 20279
gen 20280
mp 3337 16517 20281
intro 20282
+ 376 3049
= 3124 20284
imp 20285 89
all 20286
imp 20287 89
imp 20288 89
all 20289
imp 20290 89
* 374 3120
+ 18761 20292
+ 20293 2272
+ 18838 2274
= 20294 20295
imp 20296 89
all 20297
imp 20298 89
imp 20299 89
all 20300
imp 20301 89
+ 18838 2272
= 20303 2284
imp 20304 89
all 20305
imp 20306 89
imp 20307 89
all 20308
imp 20309 89
= 20294 2284
imp 20311 89
all 20312
imp 20313 89
imp 20314 89
all 20315
imp 20316 89
imp 20310 20317
imp 20302 20318
* 374 18761
+ 18893 20320
+ 20321 1410
= 20322 1413
imp 20323 89
all 20324
imp 20325 89
imp 20326 89
all 20327
imp 20328 89
= 20322 1422
imp 20330 89
all 20331
imp 20332 89
imp 20333 89
all 20334
imp 20335 89
imp 5040 20336
imp 20329 20337
all 20338
= 11675 5097
imp 20340 89
all 20341
imp 20342 89
imp 20343 89
all 20344
imp 20345 89
= 11675 5047
imp 20347 89
all 20348
imp 20349 89
imp 20350 89
all 20351
imp 20352 89
imp 5054 20353
imp 20346 20354
all 20355
all 20356
spec 1681 361 3618
spec 20357 9283 20358
spec 20339 2220 20359
spec 20319 5 20360
* 253 3046
* 374 3060
+ 20362 20363
+ 20364 3047
= 20365 20284
imp 20366 89
all 20367
imp 20368 89
imp 20369 89
all 20370
imp 20371 89
+ 20364 3049
= 3124 20373
imp 20374 89
all 20375
imp 20376 89
imp 20377 89
all 20378
imp 20379 89
* 374 3043
+ 18894 20381
* 253 20382
* 377 361
+ 18750 20384
* 374 20385
+ 20383 20386
+ 20387 2274
= 20294 20388
imp 20389 89
all 20390
imp 20391 89
imp 20392 89
all 20393
imp 20394 89
+ 20387 2272
= 20396 2284
imp 20397 89
all 20398
imp 20399 89
imp 20400 89
all 20401
imp 20402 89
imp 20403 20317
imp 20395 20404
* 374 16747
+ 17962 20406
* 253 20407
* 294 320
+ 17929 20409
* 374 20410
+ 20408 20411
spec 20339 20412 20359
spec 20405 2220 20413
* 301 2387
* 3074 2400
+ 20415 20416
* 361 19012
* 19192 19022
+ 20418 20419
= 20420 1
* 313 294
* 313 301
* 320 301
+ 20424 20424
+ 9133 20425
+ 9133 20426
+ 9133 20427
+ 20423 20428
+ 20423 20429
+ 20423 20430
+ 20422 20431
+ 20422 20432
+ 20422 20433
+ 20422 20434
+ 20422 20435
+ 20422 20436
* 374 17962
+ 3044 20438
* 253 20439
* 301 294
+ 3133 20441
* 374 20442
+ 20440 20443
= 1 20444
= 20444 1
+ 20422 20425
+ 20422 20447
+ 20422 20448
+ 20422 20449
+ 20422 20450
+ 20422 20451
+ 9133 9133
+ 9133 20453
+ 20423 20454
+ 20423 20455
+ 20423 20456
+ 20452 20457
* 294 361
+ 20459 20459
+ 20424 20460
+ 20424 20461
+ 20424 20462
+ 20424 20463
+ 20424 20464
+ 20424 20465
* 320 361
* 294 301
+ 20468 20468
+ 20468 20469
+ 20467 20470
+ 20467 20471
+ 20467 20472
+ 20466 20473
= 20474 1
+ 20451 20457
+ 20422 20476
+ 20465 20473
+ 20424 20478
+ 20424 1
= 20479 20480
= 20478 1
+ 20450 20457
+ 20422 20483
+ 20464 20473
+ 20424 20485
= 20486 20480
= 20485 1
+ 20449 20457
+ 20422 20489
+ 20463 20473
+ 20424 20491
= 20492 20480
= 20491 1
+ 20448 20457
+ 20422 20495
+ 20462 20473
+ 20424 20497
= 20498 20480
= 20497 1
+ 20447 20457
+ 20422 20501
+ 20461 20473
+ 20424 20503
= 20504 20480
= 20503 1
+ 20425 20457
+ 20422 20507
+ 20460 20473
+ 20424 20509
= 20510 20480
= 20509 1
+ 9133 20424
+ 9133 20513
+ 9133 20514
+ 20423 20515
+ 20423 20516
+ 20423 20517
+ 20424 20518
+ 20468 20459
+ 20468 20520
+ 20468 20521
+ 20467 20522
+ 20467 20523
+ 20467 20524
+ 20459 20525
= 20526 1
+ 20424 20517
+ 20423 20528
+ 20459 20524
+ 20467 20530
+ 20467 1
= 20531 20532
= 20530 1
+ 20424 20516
+ 20423 20535
+ 20459 20523
+ 20467 20537
= 20538 20532
= 20537 1
+ 20424 20515
+ 20423 20541
+ 20459 20522
+ 20467 20543
= 20544 20532
= 20543 1
+ 20424 20514
+ 9133 20547
+ 20459 20521
+ 20468 20549
+ 20468 1
= 20550 20551
= 20549 1
+ 20424 20513
+ 9133 20554
+ 20459 20520
+ 20468 20556
= 20557 20551
+ 20459 20551
+ 20459 1
+ 20468 20560
= 20559 20561
* 301 377
+ 20563 8
+ 20563 1
+ 5 20565
= 20564 20566
all 20567
spec 34 20424 3618
spec 20568 9133 20569
spec 20562 20424 20570
refl 20555
law 20572
subst 20558 20554 20426 20571 20573
spec 20562 20513 20570
subst 20553 20555 20427 20574 20575
refl 20548
law 20577
subst 20552 20547 20427 20576 20578
spec 20562 20514 20570
subst 20546 20548 20428 20579 20580
refl 20542
law 20582
subst 20545 20541 20428 20581 20583
+ 20459 20532
+ 20467 20560
= 20585 20586
spec 20568 20423 20569
spec 20587 20515 20588
subst 20540 20542 20429 20584 20589
refl 20536
law 20591
subst 20539 20535 20429 20590 20592
spec 20587 20516 20588
subst 20534 20536 20430 20593 20594
refl 20529
law 20596
subst 20533 20528 20430 20595 20597
spec 20587 20517 20588
subst 20527 20529 20431 20598 20599
+ 20424 20457
+ 20424 20601
+ 20459 20473
+ 20459 20603
= 20604 20560
= 20603 1
+ 20424 20456
+ 20423 20607
+ 20459 20472
+ 20467 20609
= 20610 20532
= 20609 1
+ 20424 20455
+ 20423 20613
+ 20459 20471
+ 20467 20615
= 20616 20532
= 20615 1
+ 20424 20454
+ 20423 20619
+ 20459 20470
+ 20467 20621
= 20622 20532
= 20621 1
+ 20424 20453
+ 9133 20625
+ 20459 20469
+ 20468 20627
= 20628 20551
= 20627 1
+ 20424 9133
+ 9133 20631
+ 20459 20468
+ 20468 20633
= 20634 20551
+ 1 20459
= 20560 20636
spec 15 20424 3618
spec 20637 9133 20638
refl 20632
law 20640
subst 20635 20631 20513 20639 20641
spec 20562 9133 20570
subst 20630 20632 20514 20642 20643
refl 20626
law 20645
subst 20629 20625 20514 20644 20646
spec 20562 20453 20570
subst 20624 20626 20515 20647 20648
refl 20620
law 20650
subst 20623 20619 20515 20649 20651
spec 20587 20454 20588
subst 20618 20620 20516 20652 20653
refl 20614
law 20655
subst 20617 20613 20516 20654 20656
spec 20587 20455 20588
subst 20612 20614 20517 20657 20658
refl 20608
law 20660
subst 20611 20607 20517 20659 20661
spec 20587 20456 20588
subst 20606 20608 20518 20662 20663
refl 20602
law 20665
subst 20605 20601 20518 20664 20666
+ 20460 1
+ 20459 20560
= 20668 20669
+ 20563 5
+ 20671 1
= 20672 20564
all 20673
spec 23 20424 3618
spec 20674 20424 20675
spec 20670 20457 20676
subst 20512 20602 20519 20667 20677
subst 20512 20519 20431 20600 20678
refl 20508
law 20680
subst 20511 20507 20431 20679 20681
+ 20461 1
+ 20424 20668
= 20683 20684
+ 20459 5
+ 20686 1
+ 20459 8
= 20687 20688
all 20689
spec 23 20422 3618
spec 20690 20425 20691
spec 20685 20457 20692
subst 20506 20508 20432 20682 20693
refl 20502
law 20695
subst 20505 20501 20432 20694 20696
+ 20462 1
+ 20424 20683
= 20698 20699
spec 20690 20447 20691
spec 20700 20457 20701
subst 20500 20502 20433 20697 20702
refl 20496
law 20704
subst 20499 20495 20433 20703 20705
+ 20463 1
+ 20424 20698
= 20707 20708
spec 20690 20448 20691
spec 20709 20457 20710
subst 20494 20496 20434 20706 20711
refl 20490
law 20713
subst 20493 20489 20434 20712 20714
+ 20464 1
+ 20424 20707
= 20716 20717
spec 20690 20449 20691
spec 20718 20457 20719
subst 20488 20490 20435 20715 20720
refl 20484
law 20722
subst 20487 20483 20435 20721 20723
+ 20465 1
+ 20424 20716
= 20725 20726
spec 20690 20450 20691
spec 20727 20457 20728
subst 20482 20484 20436 20724 20729
refl 20477
law 20731
subst 20481 20476 20436 20730 20732
+ 20466 1
+ 20424 20725
= 20734 20735
spec 20690 20451 20691
spec 20736 20457 20737
subst 20475 20477 20437 20733 20738
+ 20452 20411
+ 20466 20443
= 20741 20734
= 20443 1
+ 20423 9133
* 6975 20744
+ 20467 20468
* 6975 20746
= 20747 1
+ 20423 20453
+ 20423 20749
+ 20744 20750
+ 20467 20469
+ 20467 20752
+ 20746 20753
= 20754 1
+ 9133 20750
+ 20423 20756
+ 20468 20753
+ 20467 20758
= 20759 20532
= 20758 1
+ 9133 20749
+ 20423 20762
+ 20468 20752
+ 20467 20764
= 20765 20532
+ 20468 20532
+ 20467 20551
= 20767 20768
* 301 361
+ 20770 8
+ 20770 1
+ 5 20772
= 20771 20773
all 20774
spec 34 9133 3618
spec 20775 20423 20776
spec 20769 20453 20777
refl 20763
law 20779
subst 20766 20762 20455 20778 20780
spec 20769 20749 20777
subst 20761 20763 20456 20781 20782
refl 20757
law 20784
subst 20760 20756 20456 20783 20785
+ 20746 1
= 20787 20768
* 294 377
+ 20789 5
+ 20790 1
+ 20789 8
= 20791 20792
all 20793
spec 23 20423 3618
spec 20794 9133 20795
spec 20788 20750 20796
subst 20755 20757 20457 20786 20797
* 51 20744
* 6908 20744
+ 20799 20800
* 51 20746
* 6908 20746
+ 20802 20803
= 20804 1
+ 20744 20800
+ 20746 20803
= 20807 20787
= 20803 1
+ 20744 20744
+ 20746 20746
= 20811 1
+ 9133 20744
+ 20423 20813
+ 20468 20746
+ 20467 20815
= 20816 20532
spec 20769 9133 20777
refl 20814
law 20819
subst 20817 20813 20749 20818 20820
spec 20788 20744 20796
subst 20812 20814 20750 20821 20822
+ 20799 20799
+ 20802 20802
= 20825 1
+ 20744 20799
+ 20746 20802
= 20828 20787
= 20802 1
* 51 20423
* 51 9133
+ 20831 20832
* 51 20467
* 51 20468
+ 20834 20835
= 20836 1
+ 20423 20832
+ 20467 20835
= 20839 20532
spec 56 9133 3618
refl 20838
law 20842
subst 20840 20832 9133 20841 20843
+ 1 20835
= 20836 20845
spec 56 20423 3618
refl 20833
law 20848
subst 20846 20831 20423 20847 20849
subst 20837 20838 20744 20844 20850
* 51 20532
+ 20834 55
= 20852 20853
spec 13085 20423 13086
spec 20854 9133 20855
subst 20830 20833 20744 20851 20856
refl 20827
law 20858
subst 20829 20799 20744 20857 20859
+ 1 20802
= 20825 20861
refl 20824
law 20863
subst 20862 20799 20744 20857 20864
subst 20826 20827 20810 20860 20865
spec 6932 20744 6939
subst 20809 20824 20810 20866 20867
subst 20809 20810 20750 20823 20868
refl 20806
law 20870
subst 20808 20800 20750 20869 20871
+ 1 20803
= 20804 20873
refl 20801
law 20875
subst 20874 20799 20744 20857 20876
subst 20805 20806 20751 20872 20877
spec 7006 20744 7007
subst 20748 20801 20751 20878 20879
subst 20748 20751 20457 20798 20880
* 6975 20410
* 6975 20442
= 20883 7004
= 20442 1
+ 20423 20409
+ 20467 20441
= 20887 20532
* 1 301
= 1937 20889
spec 66 294 3618
spec 20890 320 20891
refl 20886
law 20893
subst 20888 20409 9133 20892 20894
+ 1 20441
= 20442 20896
* 1 361
= 2651 20898
spec 66 301 3618
spec 20899 313 20900
refl 20410
law 20902
subst 20897 17929 20423 20901 20903
subst 20885 20886 20744 20895 20904
refl 20882
law 20906
subst 20884 20410 20744 20905 20907
* 1 20442
= 20443 20909
refl 20411
law 20911
subst 20910 374 6975 7091 20912
subst 20743 20882 20745 20908 20913
subst 20743 20745 20457 20881 20914
refl 20740
law 20916
subst 20742 20411 20457 20915 20917
+ 1 20443
= 20444 20919
= 20440 1
+ 20422 20424
+ 20422 20922
+ 20422 20923
* 6908 20924
+ 20424 20459
+ 20424 20926
+ 20424 20927
* 6908 20928
= 20929 1
+ 20924 20924
+ 20928 20928
= 20932 1
+ 20923 20924
+ 20422 20934
+ 20927 20928
+ 20424 20936
= 20937 20480
= 20936 1
+ 20922 20924
+ 20422 20940
+ 20926 20928
+ 20424 20942
= 20943 20480
= 20942 1
+ 20424 20924
+ 20422 20946
+ 20459 20928
+ 20424 20948
= 20949 20480
= 20948 1
+ 20424 20923
+ 20422 20952
+ 20459 20927
+ 20424 20954
= 20955 20480
= 20954 1
+ 20424 20922
+ 20422 20958
+ 20459 20926
+ 20424 20960
= 20961 20480
+ 20459 20480
+ 20424 20560
= 20963 20964
spec 20568 20422 20569
spec 20965 20424 20966
refl 20959
law 20968
subst 20962 20958 20447 20967 20969
spec 20965 20922 20966
subst 20957 20959 20448 20970 20971
refl 20953
law 20973
subst 20956 20952 20448 20972 20974
spec 20965 20923 20966
subst 20951 20953 20449 20975 20976
refl 20947
law 20978
subst 20950 20946 20449 20977 20979
+ 20926 1
= 20981 20964
spec 20690 20424 20691
spec 20982 20924 20983
subst 20945 20947 20450 20980 20984
refl 20941
law 20986
subst 20944 20940 20450 20985 20987
+ 20927 1
+ 20424 20981
= 20989 20990
spec 20690 20922 20691
spec 20991 20924 20992
subst 20939 20941 20451 20988 20993
refl 20935
law 20995
subst 20938 20934 20451 20994 20996
+ 20928 1
+ 20424 20989
= 20998 20999
spec 20690 20923 20691
spec 21000 20924 21001
subst 20933 20935 20452 20997 21002
* 51 20924
+ 21004 21004
* 51 20928
+ 21006 21006
= 21007 1
+ 20924 21004
+ 20928 21006
= 21010 20998
= 21006 1
* 51 20422
* 51 20923
+ 21013 21014
* 51 20424
* 51 20927
+ 21016 21017
= 21018 1
+ 20422 21014
+ 20424 21017
= 21021 20480
= 21017 1
* 51 20922
+ 21013 21024
* 51 20926
+ 21016 21026
= 21027 1
+ 20422 21024
+ 20424 21026
= 21030 20480
= 21026 1
+ 21013 21016
* 51 20459
+ 21016 21034
= 21035 1
+ 20422 21016
+ 20424 21034
= 21038 20480
spec 56 20424 3618
refl 21037
law 21041
subst 21039 21016 20424 21040 21042
+ 1 21034
= 21035 21044
spec 56 20422 3618
refl 21033
law 21047
subst 21045 21013 20422 21046 21048
subst 21036 21037 20922 21043 21049
* 51 20480
+ 21016 55
= 21051 21052
spec 13085 20422 13086
spec 21053 20424 21054
subst 21032 21033 20922 21050 21055
refl 21029
law 21057
subst 21031 21024 20922 21056 21058
+ 1 21026
= 21027 21060
refl 21025
law 21062
subst 21061 21013 20422 21046 21063
subst 21028 21029 20923 21059 21064
spec 21053 20922 21054
subst 21023 21025 20923 21065 21066
refl 21020
law 21068
subst 21022 21014 20923 21067 21069
+ 1 21017
= 21018 21071
refl 21015
law 21073
subst 21072 21013 20422 21046 21074
subst 21019 21020 20924 21070 21075
spec 21053 20923 21054
subst 21012 21015 20924 21076 21077
refl 21009
law 21079
subst 21011 21004 20924 21078 21080
+ 1 21006
= 21007 21082
refl 21005
law 21084
subst 21083 21004 20924 21078 21085
subst 21008 21009 20931 21081 21086
spec 6932 20924 6939
subst 20930 21005 20931 21087 21088
subst 20930 20931 20452 21003 21089
* 6908 20407
* 6908 20439
= 21092 6930
= 20439 1
+ 20422 20422
+ 20422 21095
+ 20424 21096
+ 20424 20425
+ 20459 21098
= 21099 1
+ 20424 21095
+ 20422 21101
+ 20459 20425
+ 20424 21103
= 21104 20480
= 21103 1
+ 20424 20422
+ 20422 21107
+ 20459 20424
+ 20424 21109
= 21110 20480
spec 20637 20422 20638
refl 21108
law 21113
subst 21111 21107 20922 21112 21114
spec 20965 20422 20966
subst 21106 21108 20923 21115 21116
refl 21102
law 21118
subst 21105 21101 20923 21117 21119
spec 20965 21095 20966
subst 21100 21102 20924 21120 21121
+ 20424 20406
+ 20459 20438
= 21124 20560
= 20438 1
* 6975 20422
* 6975 20424
= 21128 1
* 6908 20422
+ 21013 21130
* 6908 20424
+ 21016 21132
= 21133 1
+ 20422 21130
+ 20424 21132
= 21136 20480
= 21132 1
+ 21013 21013
+ 21016 21016
= 21140 1
+ 20422 21013
+ 20424 21016
= 21143 20480
refl 21142
law 21145
subst 21144 21013 20422 21046 21146
+ 1 21016
= 21140 21148
refl 21139
law 21150
subst 21149 21013 20422 21046 21151
subst 21141 21142 21095 21147 21152
spec 6932 20422 6939
subst 21138 21139 21095 21153 21154
refl 21135
law 21156
subst 21137 21130 21095 21155 21157
+ 1 21132
= 21133 21159
refl 21131
law 21161
subst 21160 21013 20422 21046 21162
subst 21134 21135 21096 21158 21163
spec 7006 20422 7007
subst 21129 21131 21096 21164 21165
* 6975 16747
* 6975 17962
= 21168 7004
spec 20890 313 20891
refl 21167
law 21171
subst 21169 16747 20422 21170 21172
* 1 17962
= 20438 21174
refl 20406
law 21176
subst 21175 374 6975 7091 21177
subst 21126 21167 21127 21173 21178
subst 21126 21127 21096 21166 21179
refl 21123
law 21181
subst 21125 20406 21096 21180 21182
+ 1 20438
= 20439 21184
spec 20899 320 20900
refl 20407
law 21187
subst 21185 17962 20424 21186 21188
subst 21094 21123 21097 21183 21189
subst 21094 21097 20924 21122 21190
refl 21091
law 21192
subst 21093 20407 20924 21191 21193
* 1 20439
= 20440 21195
refl 20408
law 21197
subst 21196 253 6908 6959 21198
subst 20921 21091 20925 21194 21199
subst 20921 20925 20452 21090 21200
refl 20412
law 21202
subst 20920 20408 20452 21201 21203
subst 20446 20740 20458 20918 21204
subst 20446 20458 20437 20739 21205
subst 20445 20412 20437 21206 21203
+ 20423 20425
+ 20423 21208
+ 20423 21209
+ 20422 20454
+ 20422 21211
+ 20422 21212
+ 20422 21213
+ 20422 21214
+ 20422 21215
+ 21210 21216
+ 20467 20460
+ 20467 21218
+ 20467 21219
+ 20424 20470
+ 20424 21221
+ 20424 21222
+ 20424 21223
+ 20424 21224
+ 20424 21225
+ 21220 21226
= 21227 1
+ 20422 20430
+ 20422 21229
+ 20422 21230
+ 20422 21231
+ 20422 21232
+ 20422 21233
+ 20423 21234
+ 20468 20460
+ 20468 21236
+ 20468 21237
+ 20467 21238
+ 20467 21239
+ 20424 21240
+ 20424 21241
+ 20424 21242
+ 20424 21243
+ 20424 21244
+ 20424 21245
+ 20467 21246
= 21247 1
+ 20423 21233
+ 20422 21249
+ 20467 21245
+ 20424 21251
= 21252 20480
= 21251 1
+ 20423 21232
+ 20422 21255
+ 20467 21244
+ 20424 21257
= 21258 20480
= 21257 1
+ 20423 21231
+ 20422 21261
+ 20467 21243
+ 20424 21263
= 21264 20480
= 21263 1
+ 20423 21230
+ 20422 21267
+ 20467 21242
+ 20424 21269
= 21270 20480
= 21269 1
+ 20423 21229
+ 20422 21273
+ 20467 21241
+ 20424 21275
= 21276 20480
+ 20467 20480
+ 20424 20532
= 21278 21279
+ 20789 1
+ 5 21281
= 20792 21282
all 21283
spec 34 20423 3618
spec 21284 20422 21285
spec 21280 20430 21286
refl 21274
law 21288
subst 21277 21273 20432 21287 21289
spec 21280 21229 21286
subst 21272 21274 20433 21290 21291
refl 21268
law 21293
subst 21271 21267 20433 21292 21294
spec 21280 21230 21286
subst 21266 21268 20434 21295 21296
refl 21262
law 21298
subst 21265 21261 20434 21297 21299
spec 21280 21231 21286
subst 21260 21262 20435 21300 21301
refl 21256
law 21303
subst 21259 21255 20435 21302 21304
spec 21280 21232 21286
subst 21254 21256 20436 21305 21306
refl 21250
law 21308
subst 21253 21249 20436 21307 21309
spec 21280 21233 21286
subst 21248 21250 20437 21310 21311
+ 21209 21216
+ 20423 21313
+ 21219 21226
+ 20467 21315
= 21316 20532
= 21315 1
+ 20422 20429
+ 20422 21319
+ 20422 21320
+ 20422 21321
+ 20422 21322
+ 20422 21323
+ 20423 21324
+ 20424 21239
+ 20424 21326
+ 20424 21327
+ 20424 21328
+ 20424 21329
+ 20424 21330
+ 20467 21331
= 21332 1
+ 20423 21323
+ 20422 21334
+ 20467 21330
+ 20424 21336
= 21337 20480
= 21336 1
+ 20423 21322
+ 20422 21340
+ 20467 21329
+ 20424 21342
= 21343 20480
= 21342 1
+ 20423 21321
+ 20422 21346
+ 20467 21328
+ 20424 21348
= 21349 20480
= 21348 1
+ 20423 21320
+ 20422 21352
+ 20467 21327
+ 20424 21354
= 21355 20480
= 21354 1
+ 20423 21319
+ 20422 21358
+ 20467 21326
+ 20424 21360
= 21361 20480
spec 21280 20429 21286
refl 21359
law 21364
subst 21362 21358 21229 21363 21365
spec 21280 21319 21286
subst 21357 21359 21230 21366 21367
refl 21353
law 21369
subst 21356 21352 21230 21368 21370
spec 21280 21320 21286
subst 21351 21353 21231 21371 21372
refl 21347
law 21374
subst 21350 21346 21231 21373 21375
spec 21280 21321 21286
subst 21345 21347 21232 21376 21377
refl 21341
law 21379
subst 21344 21340 21232 21378 21380
spec 21280 21322 21286
subst 21339 21341 21233 21381 21382
refl 21335
law 21384
subst 21338 21334 21233 21383 21385
spec 21280 21323 21286
subst 21333 21335 21234 21386 21387
+ 21208 21216
+ 20423 21389
+ 21218 21226
+ 20467 21391
= 21392 20532
= 21391 1
+ 20422 20428
+ 20422 21395
+ 20422 21396
+ 20422 21397
+ 20422 21398
+ 20422 21399
+ 20423 21400
+ 20424 21238
+ 20424 21402
+ 20424 21403
+ 20424 21404
+ 20424 21405
+ 20424 21406
+ 20467 21407
= 21408 1
+ 20423 21399
+ 20422 21410
+ 20467 21406
+ 20424 21412
= 21413 20480
= 21412 1
+ 20423 21398
+ 20422 21416
+ 20467 21405
+ 20424 21418
= 21419 20480
= 21418 1
+ 20423 21397
+ 20422 21422
+ 20467 21404
+ 20424 21424
= 21425 20480
= 21424 1
+ 20423 21396
+ 20422 21428
+ 20467 21403
+ 20424 21430
= 21431 20480
= 21430 1
+ 20423 21395
+ 20422 21434
+ 20467 21402
+ 20424 21436
= 21437 20480
spec 21280 20428 21286
refl 21435
law 21440
subst 21438 21434 21319 21439 21441
spec 21280 21395 21286
subst 21433 21435 21320 21442 21443
refl 21429
law 21445
subst 21432 21428 21320 21444 21446
spec 21280 21396 21286
subst 21427 21429 21321 21447 21448
refl 21423
law 21450
subst 21426 21422 21321 21449 21451
spec 21280 21397 21286
subst 21421 21423 21322 21452 21453
refl 21417
law 21455
subst 21420 21416 21322 21454 21456
spec 21280 21398 21286
subst 21415 21417 21323 21457 21458
refl 21411
law 21460
subst 21414 21410 21323 21459 21461
spec 21280 21399 21286
subst 21409 21411 21324 21462 21463
+ 20425 21216
+ 20423 21465
+ 20460 21226
+ 20467 21467
= 21468 20532
= 21467 1
+ 20422 20515
+ 20422 21471
+ 20422 21472
+ 20422 21473
+ 20422 21474
+ 20422 21475
+ 20424 21476
+ 20424 20522
+ 20424 21478
+ 20424 21479
+ 20424 21480
+ 20424 21481
+ 20424 21482
+ 20459 21483
= 21484 1
+ 20424 21475
+ 20422 21486
+ 20459 21482
+ 20424 21488
= 21489 20480
= 21488 1
+ 20424 21474
+ 20422 21492
+ 20459 21481
+ 20424 21494
= 21495 20480
= 21494 1
+ 20424 21473
+ 20422 21498
+ 20459 21480
+ 20424 21500
= 21501 20480
= 21500 1
+ 20424 21472
+ 20422 21504
+ 20459 21479
+ 20424 21506
= 21507 20480
= 21506 1
+ 20424 21471
+ 20422 21510
+ 20459 21478
+ 20424 21512
= 21513 20480
= 21512 1
+ 20422 20541
+ 20424 20543
= 21517 20480
refl 21516
law 21519
subst 21518 20541 20428 20581 21520
spec 20965 20515 20966
subst 21515 21516 21395 21521 21522
refl 21511
law 21524
subst 21514 21510 21395 21523 21525
spec 20965 21471 20966
subst 21509 21511 21396 21526 21527
refl 21505
law 21529
subst 21508 21504 21396 21528 21530
spec 20965 21472 20966
subst 21503 21505 21397 21531 21532
refl 21499
law 21534
subst 21502 21498 21397 21533 21535
spec 20965 21473 20966
subst 21497 21499 21398 21536 21537
refl 21493
law 21539
subst 21496 21492 21398 21538 21540
spec 20965 21474 20966
subst 21491 21493 21399 21541 21542
refl 21487
law 21544
subst 21490 21486 21399 21543 21545
spec 20965 21475 20966
subst 21485 21487 21400 21546 21547
+ 20424 21216
+ 20424 21549
+ 20459 21226
+ 20459 21551
= 21552 20560
= 21551 1
+ 20424 21215
+ 20422 21555
+ 20459 21225
+ 20424 21557
= 21558 20480
= 21557 1
+ 20424 21214
+ 20422 21561
+ 20459 21224
+ 20424 21563
= 21564 20480
= 21563 1
+ 20424 21213
+ 20422 21567
+ 20459 21223
+ 20424 21569
= 21570 20480
= 21569 1
+ 20424 21212
+ 20422 21573
+ 20459 21222
+ 20424 21575
= 21576 20480
= 21575 1
+ 20424 21211
+ 20422 21579
+ 20459 21221
+ 20424 21581
= 21582 20480
= 21581 1
+ 20422 20619
+ 20424 20621
= 21586 20480
refl 21585
law 21588
subst 21587 20619 20515 20649 21589
spec 20965 20454 20966
subst 21584 21585 21471 21590 21591
refl 21580
law 21593
subst 21583 21579 21471 21592 21594
spec 20965 21211 20966
subst 21578 21580 21472 21595 21596
refl 21574
law 21598
subst 21577 21573 21472 21597 21599
spec 20965 21212 20966
subst 21572 21574 21473 21600 21601
refl 21568
law 21603
subst 21571 21567 21473 21602 21604
spec 20965 21213 20966
subst 21566 21568 21474 21605 21606
refl 21562
law 21608
subst 21565 21561 21474 21607 21609
spec 20965 21214 20966
subst 21560 21562 21475 21610 21611
refl 21556
law 21613
subst 21559 21555 21475 21612 21614
spec 20965 21215 20966
subst 21554 21556 21476 21615 21616
refl 21550
law 21618
subst 21553 21549 21476 21617 21619
spec 20670 21216 20676
subst 21470 21550 21477 21620 21621
subst 21470 21477 21400 21548 21622
refl 21466
law 21624
subst 21469 21465 21400 21623 21625
+ 21218 1
+ 20467 20668
= 21627 21628
spec 20794 20425 20795
spec 21629 21216 21630
subst 21394 21466 21401 21626 21631
subst 21394 21401 21324 21464 21632
refl 21390
law 21634
subst 21393 21389 21324 21633 21635
+ 21219 1
+ 20467 21627
= 21637 21638
spec 20794 21208 20795
spec 21639 21216 21640
subst 21318 21390 21325 21636 21641
subst 21318 21325 21234 21388 21642
refl 21314
law 21644
subst 21317 21313 21234 21643 21645
+ 21220 1
+ 20467 21637
= 21647 21648
spec 20794 21209 20795
spec 21649 21216 21650
subst 21228 21314 21235 21646 21651
subst 21228 21235 20437 21312 21652
+ 21210 20416
+ 21220 20419
= 21655 21647
= 20419 1
+ 294 6891
+ 313 320
+ 313 21659
* 21658 21660
+ 301 15823
+ 320 294
+ 320 21663
* 21662 21664
= 21665 1
+ 20422 9133
+ 20422 21667
+ 20422 20453
+ 20422 21669
+ 20422 21670
+ 20422 21671
+ 21668 21672
+ 20424 20468
+ 20424 21674
+ 20424 20469
+ 20424 21676
+ 20424 21677
+ 20424 21678
+ 21675 21679
= 21680 1
+ 21667 21672
+ 20422 21682
+ 21674 21679
+ 20424 21684
= 21685 20480
= 21684 1
+ 9133 21672
+ 20422 21688
+ 20468 21679
+ 20424 21690
= 21691 20480
= 21690 1
+ 9133 21671
+ 20422 21694
+ 20468 21678
+ 20424 21696
= 21697 20480
= 21696 1
+ 9133 21670
+ 20422 21700
+ 20468 21677
+ 20424 21702
= 21703 20480
= 21702 1
+ 9133 21669
+ 20422 21706
+ 20468 21676
+ 20424 21708
= 21709 20480
+ 20468 20480
+ 20424 20551
= 21711 21712
spec 20775 20422 20776
spec 21713 20453 21714
refl 21707
law 21716
subst 21710 21706 21211 21715 21717
spec 21713 21669 21714
subst 21705 21707 21212 21718 21719
refl 21701
law 21721
subst 21704 21700 21212 21720 21722
spec 21713 21670 21714
subst 21699 21701 21213 21723 21724
refl 21695
law 21726
subst 21698 21694 21213 21725 21727
spec 21713 21671 21714
subst 21693 21695 21214 21728 21729
refl 21689
law 21731
subst 21692 21688 21214 21730 21732
+ 21674 1
= 21734 21712
spec 20690 9133 20691
spec 21735 21672 21736
subst 21687 21689 21215 21733 21737
refl 21683
law 21739
subst 21686 21682 21215 21738 21740
+ 21675 1
+ 20424 21734
= 21742 21743
spec 20690 21667 20691
spec 21744 21672 21745
subst 21681 21683 21216 21741 21746
* 294 21660
* 6891 21660
+ 21748 21749
* 301 21664
* 15823 21664
+ 21751 21752
= 21753 1
+ 21668 21749
+ 21675 21752
= 21756 21742
= 21752 1
+ 21668 21668
+ 21675 21675
= 21760 1
+ 21667 21668
+ 20422 21762
+ 21674 21675
+ 20424 21764
= 21765 20480
= 21764 1
+ 9133 21668
+ 20422 21768
+ 20468 21675
+ 20424 21770
= 21771 20480
= 21770 1
+ 9133 21667
+ 20422 21774
+ 20468 21674
+ 20424 21776
= 21777 20480
spec 21713 9133 21714
refl 21775
law 21780
subst 21778 21774 21669 21779 21781
spec 21713 21667 21714
subst 21773 21775 21670 21782 21783
refl 21769
law 21785
subst 21772 21768 21670 21784 21786
spec 21735 21668 21736
subst 21767 21769 21671 21787 21788
refl 21763
law 21790
subst 21766 21762 21671 21789 21791
spec 21744 21668 21745
subst 21761 21763 21672 21792 21793
+ 21748 21748
+ 21751 21751
= 21796 1
+ 21668 21748
+ 21675 21751
= 21799 21742
= 21751 1
* 294 21659
+ 16747 21802
* 301 21663
+ 17962 21804
= 21805 1
+ 20422 21802
+ 20424 21804
= 21808 20480
= 21804 1
+ 16747 20409
+ 17962 20441
= 21812 1
+ 20422 20409
+ 20424 20441
= 21815 20480
refl 21814
law 21817
subst 21816 20409 9133 20892 21818
= 21812 20896
refl 21811
law 21821
subst 21820 16747 20422 21170 21822
subst 21813 21814 21667 21819 21823
* 301 7822
+ 17962 1937
= 21825 21826
* 361 8
+ 3301 2651
= 21828 21829
all 21830
spec 74 294 3618
spec 21831 313 21832
spec 21827 320 21833
subst 21810 21811 21667 21824 21834
refl 21807
law 21836
subst 21809 21802 21667 21835 21837
+ 1 21804
= 21805 21839
refl 21803
law 21841
subst 21840 16747 20422 21170 21842
subst 21806 21807 21668 21838 21843
spec 21827 21659 21833
subst 21801 21803 21668 21844 21845
refl 21798
law 21847
subst 21800 21748 21668 21846 21848
+ 1 21751
= 21796 21850
refl 21795
law 21852
subst 21851 21748 21668 21846 21853
subst 21797 21798 21759 21849 21854
* 15823 1
+ 1937 1937
= 21856 21857
+ 361 5
* 21859 1
+ 2651 59
= 21860 21861
all 21862
spec 80 294 3618
spec 21863 294 21864
spec 21858 21660 21865
subst 21758 21795 21759 21855 21866
subst 21758 21759 21672 21794 21867
refl 21755
law 21869
subst 21757 21749 21672 21868 21870
+ 1 21752
= 21753 21872
refl 21750
law 21874
subst 21873 21748 21668 21846 21875
subst 21754 21755 21673 21871 21876
* 21662 1
+ 1937 21856
= 21878 21879
spec 21863 6891 21864
spec 21880 21660 21881
subst 21666 21750 21673 21877 21882
subst 21666 21673 21216 21747 21883
* 21658 2400
* 21662 19022
= 21886 21878
= 19022 1
+ 320 14477
+ 294 6884
= 21890 1
+ 320 313
+ 313 21892
+ 294 320
+ 320 21894
= 21895 7822
+ 1 294
= 6893 21897
spec 15 320 3618
spec 21898 313 21899
refl 21893
law 21901
subst 21896 21892 21659 21900 21902
+ 294 7822
+ 320 6893
= 21904 21905
+ 5 10680
= 6898 21907
all 21908
spec 34 320 3618
spec 21909 313 21910
spec 21906 313 21911
subst 21891 21893 21660 21903 21912
= 19022 6893
= 2385 1
= 6909 1
= 6913 1
= 6917 7822
spec 56 313 3618
refl 9812
law 21920
subst 21918 9808 313 21919 21921
+ 1 6912
= 6913 21923
refl 9809
law 21925
subst 21924 9808 313 21919 21926
subst 21917 9812 14477 21922 21927
spec 6932 313 6939
subst 21916 9809 14477 21928 21929
* 1 320
= 2385 21931
refl 2399
law 21933
subst 21932 253 6908 6959 21934
subst 21915 9804 14477 21930 21935
refl 2400
law 21937
subst 21914 2399 14477 21936 21938
subst 21888 21889 21660 21913 21939
refl 21885
law 21941
subst 21887 2400 21660 21940 21942
* 1 19022
= 20419 21944
= 19192 1
* 6975 301
= 21947 1
* 51 301
* 6908 301
+ 21949 21950
= 21951 1
+ 301 21950
= 21953 10680
= 21950 1
+ 21949 21949
= 21956 1
+ 301 21949
= 21958 10680
spec 56 294 3618
refl 6918
law 21961
subst 21959 6914 294 21960 21962
+ 1 21949
= 21956 21964
refl 6915
law 21966
subst 21965 6914 294 21960 21967
subst 21957 6918 6891 21963 21968
spec 6932 294 6939
subst 21955 6915 6891 21969 21970
refl 6993
law 21972
subst 21954 6910 6891 21971 21973
+ 1 21950
= 21951 21975
refl 6990
law 21977
subst 21976 6914 294 21960 21978
subst 21952 6993 21658 21974 21979
spec 7006 294 7007
subst 21948 6990 21658 21980 21981
= 19192 20889
refl 3074
law 21984
subst 21983 374 6975 7091 21985
subst 21946 6982 21658 21982 21986
refl 20416
law 21988
subst 21945 3074 21658 21987 21989
subst 21657 21885 21661 21943 21990
subst 21657 21661 21216 21884 21991
refl 21654
law 21993
subst 21656 20416 21216 21992 21994
+ 1 20419
= 20420 21996
= 20418 1
+ 313 6884
+ 313 21999
+ 313 22000
* 301 22001
+ 320 6891
+ 320 22003
+ 320 22004
* 361 22005
= 22006 1
* 301 22000
+ 17929 22008
* 361 22004
+ 3133 22010
= 22011 1
+ 20423 22008
+ 20467 22010
= 22014 20532
= 22010 1
* 301 21999
+ 17929 22017
* 361 22003
+ 3133 22019
= 22020 1
+ 20423 22017
+ 20467 22019
= 22023 20532
= 22019 1
* 301 6884
+ 17929 22026
* 361 6891
+ 3133 22028
= 22029 1
+ 20423 22026
+ 20467 22028
= 22032 20532
= 22028 1
+ 17962 17962
+ 3044 3044
= 22036 1
+ 20424 17962
+ 20459 3044
= 22039 20560
refl 22038
law 22041
subst 22040 17962 20424 21186 22042
+ 1 3044
= 22036 22044
refl 22035
law 22046
subst 22045 17962 20424 21186 22047
subst 22037 22038 20425 22043 22048
* 361 6893
+ 3044 2651
= 22050 22051
* 377 8
+ 378 380
= 22053 22054
all 22055
spec 74 301 3618
spec 22056 320 22057
spec 22052 320 22058
subst 22034 22035 20425 22049 22059
refl 22031
law 22061
subst 22033 22026 20425 22060 22062
+ 1 22028
= 22029 22064
refl 22027
law 22066
subst 22065 17929 20423 20901 22067
subst 22030 22031 21208 22063 22068
* 361 7822
+ 3133 2651
= 22070 22071
spec 22056 313 22057
spec 22072 6884 22073
subst 22025 22027 21208 22069 22074
refl 22022
law 22076
subst 22024 22017 21208 22075 22077
+ 1 22019
= 22020 22079
refl 22018
law 22081
subst 22080 17929 20423 20901 22082
subst 22021 22022 21209 22078 22083
spec 22072 21999 22073
subst 22016 22018 21209 22084 22085
refl 22013
law 22087
subst 22015 22008 21209 22086 22088
+ 1 22010
= 22011 22090
refl 22009
law 22092
subst 22091 17929 20423 20901 22093
subst 22012 22013 21210 22089 22094
spec 22072 22000 22073
subst 22007 22009 21210 22095 22096
= 20418 2651
= 19012 1
+ 313 14477
+ 6884 22100
+ 6891 6885
= 22102 1
+ 313 21660
+ 320 22104
+ 320 21664
+ 294 22106
= 22107 1
+ 320 21660
+ 313 22109
+ 294 21664
+ 320 22111
= 22112 7822
= 22111 1
+ 320 21659
+ 313 22115
+ 294 21663
+ 320 22117
= 22118 7822
spec 21906 320 21911
refl 22116
law 22121
subst 22119 22115 21999 22120 22122
spec 21906 21659 21911
subst 22114 22116 22000 22123 22124
refl 22110
law 22126
subst 22113 22109 22000 22125 22127
spec 21906 21660 21911
subst 22108 22110 22001 22128 22129
+ 320 22100
+ 320 22131
+ 294 6885
+ 294 22133
= 22134 6893
= 22133 1
+ 313 21889
+ 320 21890
= 22138 7822
refl 22137
law 22140
subst 22139 21889 21660 21913 22141
spec 21906 14477 21911
subst 22136 22137 22104 22142 22143
refl 22132
law 22145
subst 22135 22131 22104 22144 22146
spec 6895 22100 6902
subst 22103 22132 22105 22147 22148
subst 22103 22105 22001 22130 22149
+ 6884 2386
+ 6891 19011
= 22152 6892
= 19011 1
* 6975 313
= 6980 1
+ 9808 9804
= 6989 1
+ 313 9804
= 6992 7822
refl 22159
law 22161
subst 22160 9804 14477 21930 22162
+ 1 6909
= 6989 22164
refl 22157
law 22166
subst 22165 9808 313 21919 22167
subst 22158 22159 22100 22163 22168
spec 7006 313 7007
subst 22156 22157 22100 22169 22170
= 19011 21931
refl 2386
law 22173
subst 22172 374 6975 7091 22174
subst 22154 22155 22100 22171 22175
refl 22151
law 22177
subst 22153 2386 22100 22176 22178
+ 1 19011
= 19012 22180
refl 2387
law 22182
subst 22181 2385 6884 6963 22183
subst 22099 22151 22101 22179 22184
subst 22099 22101 22001 22150 22185
refl 20415
law 22187
subst 22098 2387 22001 22186 22188
subst 21998 22002 21210 22097 22189
refl 20417
law 22191
subst 21997 20415 21210 22190 22192
subst 20421 21654 21217 21995 22193
subst 20421 21217 20437 21653 22194
subst 20421 20437 20412 21207 22195
* 1393 19193
* 374 377
* 22198 19203
+ 22197 22199
+ 22200 2274
= 5024 22201
imp 22202 89
all 22203
imp 22204 89
imp 22205 89
all 22206
imp 22207 89
* 3074 142
+ 9281 22209
* 19192 285
+ 3121 22211
= 22212 1
* 142 294
* 285 301
+ 22214 22215
+ 22214 22216
+ 22214 22217
* 374 9281
+ 3121 22219
= 1 22220
= 22220 1
+ 22214 22214
+ 22214 22223
+ 22215 22224
* 313 361
+ 22215 22215
+ 22215 22227
+ 22226 22228
= 22229 1
+ 22215 22223
+ 22214 22231
+ 22226 22227
+ 22215 22233
+ 22215 1
= 22234 22235
= 22233 1
+ 22215 22214
+ 22214 22238
+ 22226 22215
+ 22215 22240
= 22241 22235
+ 22226 1
+ 1 22226
= 22243 22244
spec 15 22215 3618
spec 22245 22214 22246
refl 22239
law 22248
subst 22242 22238 22216 22247 22249
+ 22226 22235
+ 22215 22243
= 22251 22252
* 320 377
+ 22254 8
+ 22254 1
+ 5 22256
= 22255 22257
all 22258
spec 34 22215 3618
spec 22259 22214 22260
spec 22253 22214 22261
subst 22237 22239 22217 22250 22262
refl 22232
law 22264
subst 22236 22231 22217 22263 22265
spec 22253 22223 22261
subst 22230 22232 22218 22266 22267
+ 22215 9282
+ 22226 22219
= 22270 22243
= 22219 1
* 6975 22214
* 6975 22215
= 22274 1
* 51 22214
* 6908 22214
+ 22276 22277
* 51 22215
* 6908 22215
+ 22279 22280
= 22281 1
+ 22214 22277
+ 22215 22280
= 22284 22235
= 22280 1
+ 22276 22276
+ 22279 22279
= 22288 1
+ 22214 22276
+ 22215 22279
= 22291 22235
spec 56 22214 3618
refl 22290
law 22294
subst 22292 22276 22214 22293 22295
+ 1 22279
= 22288 22297
refl 22287
law 22299
subst 22298 22276 22214 22293 22300
subst 22289 22290 22223 22296 22301
spec 6932 22214 6939
subst 22286 22287 22223 22302 22303
refl 22283
law 22305
subst 22285 22277 22223 22304 22306
+ 1 22280
= 22281 22308
refl 22278
law 22310
subst 22309 22276 22214 22293 22311
subst 22282 22283 22224 22307 22312
spec 7006 22214 7007
subst 22275 22278 22224 22313 22314
* 6975 3311
* 6975 9281
= 22317 7004
spec 20890 142 20891
refl 22316
law 22320
subst 22318 3311 22214 22319 22321
* 1 9281
= 22219 22323
refl 9282
law 22325
subst 22324 374 6975 7091 22326
subst 22272 22316 22273 22322 22327
subst 22272 22273 22224 22315 22328
refl 22269
law 22330
subst 22271 9282 22224 22329 22331
+ 1 22219
= 22220 22333
spec 20899 285 20900
refl 9283
law 22336
subst 22334 9281 22215 22335 22337
subst 22222 22269 22225 22332 22338
subst 22222 22225 22218 22268 22339
subst 22221 9283 22218 22340 22337
+ 22215 22209
+ 22226 22211
= 22343 22243
= 22211 1
* 21658 142
* 21662 285
= 22347 1
* 6891 142
+ 3311 22349
* 15823 285
+ 9281 22351
= 22352 1
+ 22214 22349
+ 22215 22351
= 22355 22235
= 22351 1
+ 3311 3311
+ 9281 9281
= 22359 1
+ 22214 3311
+ 22215 9281
= 22362 22235
refl 22361
law 22364
subst 22363 3311 22214 22319 22365
+ 1 9281
= 22359 22367
refl 22358
law 22369
subst 22368 3311 22214 22319 22370
subst 22360 22361 22223 22366 22371
spec 21858 142 21865
subst 22357 22358 22223 22372 22373
refl 22354
law 22375
subst 22356 22349 22223 22374 22376
+ 1 22351
= 22352 22378
refl 22350
law 22380
subst 22379 3311 22214 22319 22381
subst 22353 22354 22224 22377 22382
spec 21880 142 21881
subst 22348 22350 22224 22383 22384
* 1 285
= 22211 22386
refl 22209
law 22388
subst 22387 3074 21658 21987 22389
subst 22345 22346 22224 22385 22390
refl 22342
law 22392
subst 22344 22209 22224 22391 22393
+ 1 22211
= 22212 22395
refl 22210
law 22397
subst 22396 9281 22215 22335 22398
subst 22213 22342 22225 22394 22399
subst 22213 22225 22218 22268 22400
subst 22213 22218 9283 22341 22401
* 19276 313
+ 22403 3047
* 19276 3086
+ 22405 3049
= 22404 22406
imp 22407 89
all 22408
imp 22409 89
imp 22410 89
all 22411
imp 22412 89
+ 3120 3047
* 377 3075
+ 22415 3049
= 22414 22416
imp 22417 89
all 22418
imp 22419 89
imp 22420 89
all 22421
imp 22422 89
+ 18761 2272
+ 22197 2274
= 22424 22425
imp 22426 89
all 22427
imp 22428 89
imp 22429 89
all 22430
imp 22431 89
* 22198 320
+ 22433 2272
= 22434 2284
imp 22435 89
all 22436
imp 22437 89
imp 22438 89
all 22439
imp 22440 89
+ 18761 22433
+ 22442 2272
+ 22197 17
+ 22444 2274
= 22443 22445
imp 22446 89
all 22447
imp 22448 89
imp 22449 89
all 22450
imp 22451 89
imp 22441 22452
imp 22432 22453
+ 18893 1410
* 1398 19277
+ 22456 1412
= 22455 22457
imp 22458 89
all 22459
imp 22460 89
imp 22461 89
all 22462
imp 22463 89
+ 18893 127
+ 22465 1410
+ 22456 17
+ 22467 1412
= 22466 22468
imp 22469 89
all 22470
imp 22471 89
imp 22472 89
all 22473
imp 22474 89
imp 5040 22475
imp 22464 22476
all 22477
+ 18967 5044
= 22479 17898
imp 22480 89
all 22481
imp 22482 89
imp 22483 89
all 22484
imp 22485 89
+ 18967 127
+ 22487 5044
+ 148 5046
= 22488 22489
imp 22490 89
all 22491
imp 22492 89
imp 22493 89
all 22494
imp 22495 89
imp 5054 22496
imp 22486 22497
all 22498
all 22499
+ 285 1191
= 22501 7750
imp 22502 89
all 22503
imp 22504 89
imp 22505 89
all 22506
imp 22507 89
+ 2856 1191
+ 148 1193
= 22509 22510
imp 22511 89
all 22512
imp 22513 89
imp 22514 89
all 22515
imp 22516 89
imp 7437 22517
imp 22508 22518
all 22519
all 22520
all 22521
spec 2871 361 3618
spec 22522 9281 22523
spec 22500 20415 22524
spec 22478 22209 22525
spec 22454 20416 22526
+ 3075 3049
= 14373 22528
imp 22529 89
all 22530
imp 22531 89
imp 22532 89
all 22533
imp 22534 89
+ 377 3047
+ 377 3049
= 22536 22537
imp 22538 89
all 22539
imp 22540 89
imp 22541 89
all 22542
imp 22543 89
+ 1393 2272
+ 1393 2274
= 22545 22546
imp 22547 89
all 22548
imp 22549 89
imp 22550 89
all 22551
imp 22552 89
= 7686 2284
imp 22554 89
all 22555
imp 22556 89
imp 22557 89
all 22558
imp 22559 89
* 1393 17
+ 22561 2274
= 22424 22562
imp 22563 89
all 22564
imp 22565 89
imp 22566 89
all 22567
imp 22568 89
imp 22560 22569
imp 22553 22570
+ 1398 1410
+ 1398 1412
= 22572 22573
imp 22574 89
all 22575
imp 22576 89
imp 22577 89
all 22578
imp 22579 89
* 1398 127
+ 22581 1410
* 1398 17
+ 22583 1412
= 22582 22584
imp 22585 89
all 22586
imp 22587 89
imp 22588 89
all 22589
imp 22590 89
imp 5040 22591
imp 22580 22592
all 22593
+ 1173 5044
= 22595 17898
imp 22596 89
all 22597
imp 22598 89
imp 22599 89
all 22600
imp 22601 89
* 1173 127
+ 22603 5044
+ 161 5046
= 22604 22605
imp 22606 89
all 22607
imp 22608 89
imp 22609 89
all 22610
imp 22611 89
imp 5054 22612
imp 22602 22613
all 22614
all 22615
+ 2070 1191
= 22617 7760
imp 22618 89
all 22619
imp 22620 89
imp 22621 89
all 22622
imp 22623 89
imp 7437 22624
imp 22508 22625
all 22626
all 22627
all 22628
spec 2085 361 3618
spec 22629 301 22630
spec 22616 301 22631
spec 22594 285 22632
spec 22571 2387 22633
= 5024 2284
imp 22635 89
all 22636
imp 22637 89
imp 22638 89
all 22639
imp 22640 89
spec 2095 361 3618
spec 22641 301 22642
mp 22544 22634 22643
+ 19193 2272
= 22645 2284
imp 22646 89
all 22647
imp 22648 89
imp 22649 89
all 22650
imp 22651 89
+ 19193 2274
= 5024 22653
imp 22654 89
all 22655
imp 22656 89
imp 22657 89
all 22658
imp 22659 89
imp 22652 22660
imp 5040 5118
all 22662
spec 557 361 3618
spec 22663 2387 22664
spec 22661 285 22665
mp 3084 3618 3618
intro 22667
intro 22668
mp 3097 3618 22669
intro 22670
dne 22671
mp 3084 22666 22672
mp 22535 22644 22673
mp 22423 22527 22674
+ 313 3047
+ 3086 3049
= 22676 22677
imp 22678 89
all 22679
imp 22680 89
imp 22681 89
all 22682
imp 22683 89
+ 19276 3047
+ 19276 3049
= 22685 22686
imp 22687 89
all 22688
imp 22689 89
imp 22690 89
all 22691
imp 22692 89
+ 22198 2272
+ 22198 2274
= 22694 22695
imp 22696 89
all 22697
imp 22698 89
imp 22699 89
all 22700
imp 22701 89
+ 320 2272
= 22703 2284
imp 22704 89
all 22705
imp 22706 89
imp 22707 89
all 22708
imp 22709 89
* 22198 17
+ 22711 2274
= 22434 22712
imp 22713 89
all 22714
imp 22715 89
imp 22716 89
all 22717
imp 22718 89
imp 22710 22719
imp 22702 22720
* 374 1393
+ 22722 1410
+ 22722 1412
= 22723 22724
imp 22725 89
all 22726
imp 22727 89
imp 22728 89
all 22729
imp 22730 89
* 22722 127
+ 22732 1410
* 22722 17
+ 22734 1412
= 22733 22735
imp 22736 89
all 22737
imp 22738 89
imp 22739 89
all 22740
imp 22741 89
imp 5040 22742
imp 22731 22743
all 22744
* 374 1398
+ 22746 5044
= 22747 17898
imp 22748 89
all 22749
imp 22750 89
imp 22751 89
all 22752
imp 22753 89
* 22746 127
+ 22755 5044
= 22756 22605
imp 22757 89
all 22758
imp 22759 89
imp 22760 89
all 22761
imp 22762 89
imp 5054 22763
imp 22754 22764
all 22765
all 22766
spec 22629 3074 22630
spec 22767 3074 22768
spec 22745 142 22769
spec 22721 2400 22770
spec 22641 3074 22642
mp 22693 22771 22772
+ 19203 2272
= 22774 2284
imp 22775 89
all 22776
imp 22777 89
imp 22778 89
all 22779
imp 22780 89
+ 19203 2274
= 5024 22782
imp 22783 89
all 22784
imp 22785 89
imp 22786 89
all 22787
imp 22788 89
imp 22781 22789
spec 22663 2400 22664
spec 22790 142 22791
mp 3095 3618 3618
intro 22793
intro 22794
mp 3097 3618 22795
intro 22796
dne 22797
mp 3095 22792 22798
mp 22684 22773 22799
mp 22413 22675 22800
subst 22208 22210 9283 22402 22801
subst 20317 20417 20412 22196 22802
mp 20380 20414 22803
+ 20363 3047
+ 375 3049
= 22805 22806
imp 22807 89
all 22808
imp 22809 89
imp 22810 89
all 22811
imp 22812 89
+ 20362 3047
+ 373 3049
= 22814 22815
imp 22816 89
all 22817
imp 22818 89
imp 22819 89
all 22820
imp 22821 89
+ 20383 2272
+ 2399 2274
= 22823 22824
imp 22825 89
all 22826
imp 22827 89
imp 22828 89
all 22829
imp 22830 89
+ 20386 2272
= 22832 2284
imp 22833 89
all 22834
imp 22835 89
imp 22836 89
all 22837
imp 22838 89
+ 2399 17
+ 22840 2274
= 20396 22841
imp 22842 89
all 22843
imp 22844 89
imp 22845 89
all 22846
imp 22847 89
imp 22839 22848
imp 22831 22849
* 374 18894
+ 18968 22851
* 253 22852
+ 22853 1410
+ 2385 1412
= 22854 22855
imp 22856 89
all 22857
imp 22858 89
imp 22859 89
all 22860
imp 22861 89
+ 22853 127
+ 22863 1410
+ 2385 17
+ 22865 1412
= 22864 22866
imp 22867 89
all 22868
imp 22869 89
imp 22870 89
all 22871
imp 22872 89
imp 5040 22873
imp 22862 22874
all 22875
* 374 18968
+ 19068 22877
* 253 22878
+ 22879 5044
= 22880 17898
imp 22881 89
all 22882
imp 22883 89
imp 22884 89
all 22885
imp 22886 89
+ 22879 127
+ 22888 5044
= 22889 22489
imp 22890 89
all 22891
imp 22892 89
imp 22893 89
all 22894
imp 22895 89
imp 5054 22896
imp 22887 22897
all 22898
all 22899
spec 22522 20408 22523
spec 22900 2218 22901
spec 22876 20411 22902
spec 22850 2219 22903
+ 253 3047
+ 253 3049
= 22905 22906
imp 22907 89
all 22908
imp 22909 89
imp 22910 89
all 22911
imp 22912 89
+ 253 2272
+ 253 2274
= 22914 22915
imp 22916 89
all 22917
imp 22918 89
imp 22919 89
all 22920
imp 22921 89
+ 20382 2272
= 22923 2284
imp 22924 89
all 22925
imp 22926 89
imp 22927 89
all 22928
imp 22929 89
+ 2230 2274
= 22823 22931
imp 22932 89
all 22933
imp 22934 89
imp 22935 89
all 22936
imp 22937 89
imp 22930 22938
imp 22922 22939
+ 253 1410
+ 253 1412
= 22941 22942
imp 22943 89
all 22944
imp 22945 89
imp 22946 89
all 22947
imp 22948 89
+ 2218 1410
+ 2230 1412
= 22950 22951
imp 22952 89
all 22953
imp 22954 89
imp 22955 89
all 22956
imp 22957 89
imp 5040 22958
imp 22949 22959
all 22960
+ 253 5044
= 22962 17898
imp 22963 89
all 22964
imp 22965 89
imp 22966 89
all 22967
imp 22968 89
+ 2218 5044
= 22970 22605
imp 22971 89
all 22972
imp 22973 89
imp 22974 89
all 22975
imp 22976 89
imp 5054 22977
imp 22969 22978
all 22979
all 22980
spec 22629 253 22630
spec 22981 253 22982
spec 22961 20407 22983
spec 22940 127 22984
spec 22641 253 22642
mp 22913 22985 22986
mp 3057 3618 3618
intro 22988
intro 22989
mp 3071 3618 22990
intro 22991
dne 22992
mp 3057 22987 22993
mp 22822 22904 22994
+ 374 3047
+ 374 3049
= 22996 22997
imp 22998 89
all 22999
imp 23000 89
imp 23001 89
all 23002
imp 23003 89
+ 374 2272
+ 374 2274
= 23005 23006
imp 23007 89
all 23008
imp 23009 89
imp 23010 89
all 23011
imp 23012 89
+ 20385 2272
= 23014 2284
imp 23015 89
all 23016
imp 23017 89
imp 23018 89
all 23019
imp 23020 89
+ 2219 2274
= 22832 23022
imp 23023 89
all 23024
imp 23025 89
imp 23026 89
all 23027
imp 23028 89
imp 23021 23029
imp 23013 23030
+ 374 1410
+ 374 1412
= 23032 23033
imp 23034 89
all 23035
imp 23036 89
imp 23037 89
all 23038
imp 23039 89
+ 18860 1410
+ 2219 1412
= 23041 23042
imp 23043 89
all 23044
imp 23045 89
imp 23046 89
all 23047
imp 23048 89
imp 5040 23049
imp 23040 23050
all 23051
+ 374 5044
= 23053 17898
imp 23054 89
all 23055
imp 23056 89
imp 23057 89
all 23058
imp 23059 89
+ 18860 5044
= 23061 22605
imp 23062 89
all 23063
imp 23064 89
imp 23065 89
all 23066
imp 23067 89
imp 5054 23068
imp 23060 23069
all 23070
all 23071
spec 22629 374 22630
spec 23072 374 23073
spec 23052 20410 23074
spec 23031 17 23075
spec 22641 374 22642
mp 23004 23076 23077
mp 3069 3618 3618
intro 23079
intro 23080
mp 3071 3618 23081
intro 23082
dne 23083
mp 3069 23078 23084
mp 22813 22995 23085
mp 20372 22804 23086
mp 20291 20361 23087
mp 3107 3618 3618
intro 23089
intro 23090
mp 3118 3618 23091
intro 23092
dne 23093
mp 3107 23088 23094
mp 3131 3618 23095
+ 390 3049
= 3135 23097
imp 23098 89
all 23099
imp 23100 89
imp 23101 89
all 23102
imp 23103 89
* 1393 320
+ 23105 3058
+ 23106 2272
+ 18847 2274
= 23107 23108
imp 23109 89
all 23110
imp 23111 89
imp 23112 89
all 23113
imp 23114 89
+ 18847 2272
= 23116 2284
imp 23117 89
all 23118
imp 23119 89
imp 23120 89
all 23121
imp 23122 89
= 23107 2284
imp 23124 89
all 23125
imp 23126 89
imp 23127 89
all 23128
imp 23129 89
imp 23123 23130
imp 23115 23131
* 1398 294
+ 23133 18750
+ 23134 1410
= 23135 1413
imp 23136 89
all 23137
imp 23138 89
imp 23139 89
all 23140
imp 23141 89
= 23135 1422
imp 23143 89
all 23144
imp 23145 89
imp 23146 89
all 23147
imp 23148 89
imp 5040 23149
imp 23142 23150
all 23151
spec 20357 9293 20358
spec 23152 2231 23153
spec 23132 1 23154
* 253 3060
+ 3046 23156
+ 23157 3047
= 23158 23097
imp 23159 89
all 23160
imp 23161 89
imp 23162 89
all 23163
imp 23164 89
+ 23157 3049
= 3135 23166
imp 23167 89
all 23168
imp 23169 89
imp 23170 89
all 23171
imp 23172 89
* 253 20385
+ 20382 23174
+ 23175 2274
= 23107 23176
imp 23177 89
all 23178
imp 23179 89
imp 23180 89
all 23181
imp 23182 89
+ 23175 2272
= 23184 2284
imp 23185 89
all 23186
imp 23187 89
imp 23188 89
all 23189
imp 23190 89
imp 23191 23130
imp 23183 23192
* 253 20410
+ 20407 23194
spec 23152 23195 23153
spec 23193 2231 23196
* 301 2400
* 294 2387
+ 23198 23199
* 361 19022
* 301 19012
+ 23201 23202
= 23203 1
+ 20423 20514
+ 20423 23205
+ 20422 23206
+ 20422 23207
+ 20422 23208
* 253 20442
+ 20439 23210
= 1 23211
= 23211 1
+ 20924 20750
+ 20928 20753
= 23215 1
+ 20923 20750
+ 20422 23217
+ 20927 20753
+ 20424 23219
= 23220 20480
= 23219 1
+ 20922 20750
+ 20422 23223
+ 20926 20753
+ 20424 23225
= 23226 20480
= 23225 1
+ 20424 20750
+ 20422 23229
+ 20459 20753
+ 20424 23231
= 23232 20480
= 23231 1
+ 20424 20749
+ 20423 23235
+ 20459 20752
+ 20467 23237
= 23238 20532
= 23237 1
+ 20423 20625
+ 20467 20627
= 23242 20532
refl 23241
law 23244
subst 23243 20625 20514 20644 23245
spec 20587 20453 20588
subst 23240 23241 23205 23246 23247
refl 23236
law 23249
subst 23239 23235 23205 23248 23250
spec 20587 20749 20588
subst 23234 23236 23206 23251 23252
refl 23230
law 23254
subst 23233 23229 23206 23253 23255
spec 20982 20750 20983
subst 23228 23230 23207 23256 23257
refl 23224
law 23259
subst 23227 23223 23207 23258 23260
spec 20991 20750 20992
subst 23222 23224 23208 23261 23262
refl 23218
law 23264
subst 23221 23217 23208 23263 23265
spec 21000 20750 21001
subst 23216 23218 23209 23266 23267
+ 20924 23194
+ 20928 23210
= 23270 20998
= 23210 1
* 6908 20410
* 6908 20442
= 23274 6930
refl 23273
law 23276
subst 23275 20410 20744 20905 23277
= 23210 20909
refl 23194
law 23280
subst 23279 253 6908 6959 23281
subst 23272 23273 20800 23278 23282
subst 23272 20800 20750 20869 23283
refl 23269
law 23285
subst 23271 23194 20750 23284 23286
+ 1 23210
= 23211 23288
refl 23195
law 23290
subst 23289 20407 20924 21191 23291
subst 23213 23269 23214 23287 23292
subst 23213 23214 23209 23268 23293
subst 23212 23195 23209 23294 23291
+ 20423 20424
+ 20423 23296
+ 23297 21671
+ 20467 20459
+ 20467 23299
+ 23300 21678
= 23301 1
+ 20422 23205
+ 20422 23303
+ 20422 23304
+ 20423 23305
+ 20467 20521
+ 20424 23307
+ 20424 23308
+ 20424 23309
+ 20467 23310
= 23311 1
+ 20423 23304
+ 20422 23313
+ 20467 23309
+ 20424 23315
= 23316 20480
= 23315 1
+ 20423 23303
+ 20422 23319
+ 20467 23308
+ 20424 23321
= 23322 20480
spec 21280 23205 21286
refl 23320
law 23325
subst 23323 23319 23207 23324 23326
spec 21280 23303 21286
subst 23318 23320 23208 23327 23328
refl 23314
law 23330
subst 23317 23313 23208 23329 23331
spec 21280 23304 21286
subst 23312 23314 23209 23332 23333
+ 23296 21671
+ 20423 23335
+ 23299 21678
+ 20467 23337
= 23338 20532
= 23337 1
+ 20422 20514
+ 20422 23341
+ 20422 23342
+ 20423 23343
+ 20424 20521
+ 20424 23345
+ 20424 23346
+ 20467 23347
= 23348 1
+ 20423 23342
+ 20422 23350
+ 20467 23346
+ 20424 23352
= 23353 20480
= 23352 1
+ 20423 23341
+ 20422 23356
+ 20467 23345
+ 20424 23358
= 23359 20480
spec 21280 20514 21286
refl 23357
law 23362
subst 23360 23356 23303 23361 23363
spec 21280 23341 21286
subst 23355 23357 23304 23364 23365
refl 23351
law 23367
subst 23354 23350 23304 23366 23368
spec 21280 23342 21286
subst 23349 23351 23305 23369 23370
+ 20424 21671
+ 20423 23372
+ 20459 21678
+ 20467 23374
= 23375 20532
= 23374 1
+ 20424 21670
+ 20422 23378
+ 20459 21677
+ 20424 23380
= 23381 20480
= 23380 1
+ 20424 21669
+ 20422 23384
+ 20459 21676
+ 20424 23386
= 23387 20480
= 23386 1
+ 20422 20625
+ 20424 20627
= 23391 20480
refl 23390
law 23393
subst 23392 20625 20514 20644 23394
spec 20965 20453 20966
subst 23389 23390 23341 23395 23396
refl 23385
law 23398
subst 23388 23384 23341 23397 23399
spec 20965 21669 20966
subst 23383 23385 23342 23400 23401
refl 23379
law 23403
subst 23382 23378 23342 23402 23404
spec 20965 21670 20966
subst 23377 23379 23343 23405 23406
refl 23373
law 23408
subst 23376 23372 23343 23407 23409
+ 23299 1
= 23411 20586
spec 20794 20424 20795
spec 23412 21671 23413
subst 23340 23373 23344 23410 23414
subst 23340 23344 23305 23371 23415
refl 23336
law 23417
subst 23339 23335 23305 23416 23418
+ 23300 1
+ 20467 23411
= 23420 23421
spec 20794 23296 20795
spec 23422 21671 23423
subst 23302 23336 23306 23419 23424
subst 23302 23306 23209 23334 23425
+ 23297 23199
+ 23300 23202
= 23428 23420
= 23202 1
* 294 22001
* 301 22005
= 23432 1
* 294 22000
+ 16747 23434
* 301 22004
+ 17962 23436
= 23437 1
+ 20422 23434
+ 20424 23436
= 23440 20480
= 23436 1
* 294 21999
+ 16747 23443
* 301 22003
+ 17962 23445
= 23446 1
+ 20422 23443
+ 20424 23445
= 23449 20480
= 23445 1
* 294 6884
+ 16747 23452
* 301 6891
+ 17962 23454
= 23455 1
+ 20422 23452
+ 20424 23454
= 23458 20480
= 23454 1
+ 20409 20409
+ 20441 20441
= 23462 1
+ 9133 20409
+ 20468 20441
= 23465 20551
refl 23464
law 23467
subst 23466 20409 9133 20892 23468
= 23462 20896
refl 23461
law 23471
subst 23470 20409 9133 20892 23472
subst 23463 23464 20453 23469 23473
* 301 6893
+ 20441 1937
= 23475 23476
spec 21831 320 21832
spec 23477 320 23478
subst 23460 23461 20453 23474 23479
refl 23457
law 23481
subst 23459 23452 20453 23480 23482
+ 1 23454
= 23455 23484
refl 23453
law 23486
subst 23485 16747 20422 21170 23487
subst 23456 23457 21669 23483 23488
spec 21827 6884 21833
subst 23451 23453 21669 23489 23490
refl 23448
law 23492
subst 23450 23443 21669 23491 23493
+ 1 23445
= 23446 23495
refl 23444
law 23497
subst 23496 16747 20422 21170 23498
subst 23447 23448 21670 23494 23499
spec 21827 21999 21833
subst 23442 23444 21670 23500 23501
refl 23439
law 23503
subst 23441 23434 21670 23502 23504
+ 1 23436
= 23437 23506
refl 23435
law 23508
subst 23507 16747 20422 21170 23509
subst 23438 23439 21671 23505 23510
spec 21827 22000 21833
subst 23433 23435 21671 23511 23512
= 23202 1937
refl 23199
law 23515
subst 23514 2387 22001 22186 23516
subst 23430 23431 21671 23513 23517
refl 23427
law 23519
subst 23429 23199 21671 23518 23520
+ 1 23202
= 23203 23522
= 23201 1
* 301 21660
* 361 21664
= 23526 1
* 301 21659
+ 17929 23528
* 361 21663
+ 3133 23530
= 23531 1
+ 20423 23528
+ 20467 23530
= 23534 20532
= 23530 1
+ 17929 17962
+ 3133 3044
= 23538 1
+ 20423 17962
+ 20467 3044
= 23541 20532
refl 23540
law 23543
subst 23542 17962 20424 21186 23544
= 23538 22044
refl 23537
law 23547
subst 23546 17929 20423 20901 23548
subst 23539 23540 23296 23545 23549
spec 22072 320 22073
subst 23536 23537 23296 23550 23551
refl 23533
law 23553
subst 23535 23528 23296 23552 23554
+ 1 23530
= 23531 23556
refl 23529
law 23558
subst 23557 17929 20423 20901 23559
subst 23532 23533 23297 23555 23560
spec 22072 21659 22073
subst 23527 23529 23297 23561 23562
= 23201 2651
refl 23198
law 23565
subst 23564 2400 21660 21940 23566
subst 23524 23525 23297 23563 23567
refl 23200
law 23569
subst 23523 23198 23297 23568 23570
subst 23204 23427 23298 23521 23571
subst 23204 23298 23209 23426 23572
subst 23204 23209 23195 23295 23573
* 1393 19203
* 377 19193
+ 23575 23576
+ 23577 2274
= 5024 23578
imp 23579 89
all 23580
imp 23581 89
imp 23582 89
all 23583
imp 23584 89
refl 9293
law 23586
+ 3133 3047
* 361 3075
+ 23589 3049
= 23588 23590
imp 23591 89
all 23592
imp 23593 89
imp 23594 89
all 23595
imp 23596 89
+ 3132 3047
* 377 3086
+ 23599 3049
= 23598 23600
imp 23601 89
all 23602
imp 23603 89
imp 23604 89
all 23605
imp 23606 89
+ 23105 2272
+ 23575 2274
= 23608 23609
imp 23610 89
all 23611
imp 23612 89
imp 23613 89
all 23614
imp 23615 89
+ 3058 2272
= 23617 2284
imp 23618 89
all 23619
imp 23620 89
imp 23621 89
all 23622
imp 23623 89
+ 23575 17
+ 23625 2274
= 23107 23626
imp 23627 89
all 23628
imp 23629 89
imp 23630 89
all 23631
imp 23632 89
imp 23624 23633
imp 23616 23634
+ 23133 1410
* 1398 19287
+ 23637 1412
= 23636 23638
imp 23639 89
all 23640
imp 23641 89
imp 23642 89
all 23643
imp 23644 89
+ 23133 127
+ 23646 1410
+ 23637 17
+ 23648 1412
= 23647 23649
imp 23650 89
all 23651
imp 23652 89
imp 23653 89
all 23654
imp 23655 89
imp 5040 23656
imp 23645 23657
all 23658
* 1173 301
+ 23660 5044
= 23661 17898
imp 23662 89
all 23663
imp 23664 89
imp 23665 89
all 23666
imp 23667 89
+ 23660 127
+ 23669 5044
= 23670 22489
imp 23671 89
all 23672
imp 23673 89
imp 23674 89
all 23675
imp 23676 89
imp 5054 23677
imp 23668 23678
all 23679
all 23680
spec 22522 9292 22523
spec 23681 23198 23682
spec 23659 3297 23683
spec 23635 23199 23684
= 23608 22562
imp 23686 89
all 23687
imp 23688 89
imp 23689 89
all 23690
imp 23691 89
imp 22710 23692
imp 22553 23693
spec 22594 142 22632
spec 23694 2400 23695
mp 22544 23696 22643
mp 22684 23697 22799
mp 23607 23685 23698
+ 361 3047
+ 361 3049
= 23700 23701
imp 23702 89
all 23703
imp 23704 89
imp 23705 89
all 23706
imp 23707 89
+ 377 2272
+ 377 2274
= 23709 23710
imp 23711 89
all 23712
imp 23713 89
imp 23714 89
all 23715
imp 23716 89
* 377 17
+ 23718 2274
= 23617 23719
imp 23720 89
all 23721
imp 23722 89
imp 23723 89
all 23724
imp 23725 89
imp 22560 23726
imp 23717 23727
+ 1393 1410
+ 1393 1412
= 23729 23730
imp 23731 89
all 23732
imp 23733 89
imp 23734 89
all 23735
imp 23736 89
* 1393 127
+ 23738 1410
+ 22561 1412
= 23739 23740
imp 23741 89
all 23742
imp 23743 89
imp 23744 89
all 23745
imp 23746 89
imp 5040 23747
imp 23737 23748
all 23749
+ 1398 5044
= 23751 17898
imp 23752 89
all 23753
imp 23754 89
imp 23755 89
all 23756
imp 23757 89
+ 22581 5044
= 23759 22605
imp 23760 89
all 23761
imp 23762 89
imp 23763 89
all 23764
imp 23765 89
imp 5054 23766
imp 23758 23767
all 23768
all 23769
spec 22629 294 22630
spec 23770 294 23771
spec 23750 285 23772
spec 23728 2387 23773
spec 22641 294 22642
mp 23708 23774 23775
mp 22535 23776 22673
mp 23597 23699 23777
subst 23585 9293 9293 23587 23778
subst 23130 23200 23195 23574 23779
mp 23173 23197 23780
+ 23156 3047
+ 389 3049
= 23782 23783
imp 23784 89
all 23785
imp 23786 89
imp 23787 89
all 23788
imp 23789 89
= 22923 15489
imp 23791 89
all 23792
imp 23793 89
imp 23794 89
all 23795
imp 23796 89
+ 23174 2272
= 23798 2284
imp 23799 89
all 23800
imp 23801 89
imp 23802 89
all 23803
imp 23804 89
+ 313 17
+ 23806 2274
= 23184 23807
imp 23808 89
all 23809
imp 23810 89
imp 23811 89
all 23812
imp 23813 89
imp 23805 23814
imp 23797 23815
+ 22852 1410
= 23817 18049
imp 23818 89
all 23819
imp 23820 89
imp 23821 89
all 23822
imp 23823 89
+ 22852 127
+ 23825 1410
+ 320 17
+ 23827 1412
= 23826 23828
imp 23829 89
all 23830
imp 23831 89
imp 23832 89
all 23833
imp 23834 89
imp 5040 23835
imp 23824 23836
all 23837
+ 22878 5044
= 23839 17898
imp 23840 89
all 23841
imp 23842 89
imp 23843 89
all 23844
imp 23845 89
+ 22878 127
+ 23847 5044
= 23848 22489
imp 23849 89
all 23850
imp 23851 89
imp 23852 89
all 23853
imp 23854 89
imp 5054 23855
imp 23846 23856
all 23857
all 23858
spec 22522 20407 22523
spec 23859 127 23860
spec 23838 23194 23861
spec 23816 2230 23862
mp 3057 23863 22993
= 23798 22931
imp 23865 89
all 23866
imp 23867 89
imp 23868 89
all 23869
imp 23870 89
imp 23021 23871
imp 22922 23872
spec 22961 20410 22983
spec 23873 17 23874
mp 22913 23875 22986
mp 3069 23876 23084
mp 23790 23864 23877
mp 23165 23781 23878
mp 23104 23155 23879
mp 3116 3618 3618
intro 23881
intro 23882
mp 3118 3618 23883
intro 23884
dne 23885
mp 3116 23880 23886
mp 3142 23096 23887
intro 23888
intro 23889
intro 23890
intro 23891
gen 23892
gen 23893
gen 23894
gen 23895
gen 23896
gen 23897
gen 23898
gen 23899
gen 23900
gen 23901
gen 23902
mp 3159 20283 23903
intro 23904
* 374 3026
+ 16397 23906
+ 23907 1552
= 23908 1662
imp 23909 89
all 23910
imp 23911 89
imp 23912 89
all 23913
imp 23914 89
* 374 13252
+ 10731 23916
* 5 0
* 374 23918
+ 3027 23919
= 23920 1
+ 5 0
add0 5
law 23923
+ 5 23916
+ 17 23919
= 23926 25
= 23919 1
* 6975 13252
* 6975 23918
= 23930 7004
mul0 1
law 23932
refl 23929
law 23934
subst 23931 13252 0 23933 23935
* 1 23918
= 23919 23937
refl 23916
law 23939
subst 23938 374 6975 7091 23940
subst 23928 23929 7489 23936 23941
subst 23928 7489 0 7491 23942
refl 23925
law 23944
subst 23927 23916 0 23943 23945
+ 1 23919
= 23920 23947
refl 23917
law 23949
subst 23948 10731 5 10738 23950
subst 23921 23925 23922 23946 23951
subst 23921 23922 5 23924 23952
+ 17 1552
+ 23907 1555
= 23954 23955
imp 23956 89
all 23957
imp 23958 89
imp 23959 89
all 23960
imp 23961 89
= 23954 1662
imp 23963 89
all 23964
imp 23965 89
imp 23966 89
all 23967
imp 23968 89
spec 2095 17 3618
spec 23969 23917 23970
subst 23962 23917 23917 23950 23971
subst 23915 23917 5 23953 23972
mp 3025 3618 23973
+ 8513 3014
+ 23975 1552
= 23976 1662
imp 23977 89
all 23978
imp 23979 89
imp 23980 89
all 23981
imp 23982 89
+ 23918 52
+ 3015 10731
= 23985 1
spec 3 1 3618
+ 0 52
+ 0 10731
= 23989 2
spec 53 1 3618
refl 23988
law 23992
subst 23990 52 1 23991 23993
+ 1 10731
= 23985 23995
mul0 5
law 23997
refl 23984
law 23999
subst 23996 23918 0 23998 24000
subst 23986 23988 2 23994 24001
subst 23986 2 1 23987 24002
+ 23975 1555
= 23954 24004
imp 24005 89
all 24006
imp 24007 89
imp 24008 89
all 24009
imp 24010 89
spec 23969 23984 23970
subst 24011 23984 23984 24000 24012
subst 23983 23984 1 24003 24013
mp 3036 23974 24014
intro 24015
gen 24016
gen 24017
gen 24018
mp 3042 23905 24019
intro 24020
imp 2162 3008
all 24022
all 24023
imp 3011 24024
all 24025
+ 2910 535
+ 2984 537
= 24027 24028
imp 24029 89
all 24030
imp 24031 89
imp 24032 89
all 24033
imp 24034 89
imp 2355 24035
all 24036
all 24037
ind 3011
+ 2930 1552
= 24040 3001
imp 24041 89
all 24042
imp 24043 89
imp 24044 89
all 24045
imp 24046 89
mp 2357 3618 12531
intro 24048
dne 24049
subst 12398 1 0 24050 5111
+ 1939 1552
+ 51 5147
+ 24053 1555
= 24052 24054
imp 24055 89
all 24056
imp 24057 89
imp 24058 89
all 24059
imp 24060 89
mp 2357 3618 12541
intro 24062
dne 24063
subst 508 5 51 24064 7471
+ 13064 1552
= 24066 1662
imp 24067 89
all 24068
imp 24069 89
imp 24070 89
all 24071
imp 24072 89
= 13064 1
= 1 24053
= 24053 1
= 24053 246
refl 24053
law 24078
subst 24077 5147 0 7505 24079
subst 24076 6946 51 6950 24080
subst 24075 24053 51 24081 24079
subst 24074 51 24053 24082 13069
+ 13064 1555
= 23954 24084
imp 24085 89
all 24086
imp 24087 89
imp 24088 89
all 24089
imp 24090 89
refl 13064
law 24092
spec 23969 13064 23970
subst 24091 13064 13064 24093 24094
subst 24073 13064 24053 24083 24095
subst 24061 51 5 24065 24096
subst 24047 0 1 24051 24097
intro 24098
imp 12404 12445
imp 24100 89
imp 24101 89
imp 284 24102
imp 24103 89
imp 24104 89
imp 269 24105
imp 24106 89
imp 24107 89
all 24108
imp 24109 89
imp 24110 89
all 24111
imp 24112 89
imp 24113 89
all 24114
imp 24115 89
imp 24116 89
all 24117
imp 24118 89
imp 24119 12468
imp 12430 2335
imp 24121 89
imp 24122 89
imp 284 24123
imp 24124 89
imp 24125 89
imp 269 24126
imp 24127 89
imp 24128 89
all 24129
imp 24130 89
imp 24131 89
all 24132
imp 24133 89
imp 24134 89
all 24135
imp 24136 89
imp 24137 89
all 24138
imp 24139 89
imp 24140 2358
all 24141
spec 2361 17 3618
spec 24142 5 24143
spec 24120 1 24144
mp 2355 24145 3618
mp 2358 24099 24146
intro 24147
gen 24148
gen 24149
mp 24038 24039 24150
= 287 5519
imp 24152 89
all 24153
imp 24154 89
imp 24155 11957
all 24156
all 24157
all 24158
all 24159
all 24160
* 12609 127
s 24162
= 1246 24163
imp 24164 89
all 24165
imp 24166 89
* 1 24163
+ 24168 320
= 142 24169
imp 24170 89
all 24171
imp 24172 89
imp 24173 89
imp 24167 24174
imp 24175 89
= 287 12611
imp 24177 89
all 24178
imp 24179 89
+ 12616 285
= 17 24181
imp 24182 89
all 24183
imp 24184 89
imp 24185 89
imp 24180 24186
imp 24187 89
imp 24188 89
imp 24176 24189
imp 24190 89
imp 24191 89
imp 24161 24192
imp 24193 89
imp 24194 89
imp 284 24195
imp 24196 89
imp 24197 89
imp 269 24198
imp 24199 89
imp 24200 89
all 24201
imp 24202 89
imp 24203 89
all 24204
imp 24205 89
imp 24206 89
all 24207
imp 24208 89
imp 24209 89
all 24210
imp 24211 89
imp 8618 3882
all 24213
all 24214
all 24215
all 24216
all 24217
imp 24218 11142
imp 24219 89
imp 24220 89
imp 284 24221
imp 24222 89
imp 24223 89
imp 269 24224
imp 24225 89
imp 24226 89
all 24227
imp 24228 89
imp 24229 89
all 24230
imp 24231 89
imp 24232 89
all 24233
imp 24234 89
imp 24235 89
all 24236
imp 24237 89
imp 11893 2371
imp 24239 89
= 11906 2402
imp 24241 89
all 24242
imp 24243 89
imp 24244 89
all 24245
imp 24246 89
imp 24247 89
imp 11905 24248
imp 24249 89
imp 24250 89
imp 24240 24251
imp 24252 89
imp 24253 89
imp 24238 24254
imp 24255 89
imp 24256 89
all 24257
imp 24258 89
imp 24259 89
all 24260
imp 24261 89
imp 24212 24262
= 293 294
imp 24264 89
all 24265
imp 24266 89
imp 24267 12084
imp 24268 89
+ 285 1937
= 12087 24270
imp 24271 89
all 24272
imp 24273 89
imp 24274 89
all 24275
imp 24276 89
imp 24277 12105
imp 24278 89
imp 24279 89
imp 24269 24280
imp 24281 89
imp 24282 89
imp 16930 24283
imp 24284 89
imp 24285 89
all 24286
imp 24287 89
imp 24288 89
all 24289
imp 24290 89
imp 1383 24291
all 24292
all 12208
spec 2259 127 3618
spec 24294 17 24295
spec 24293 5 24296
spec 24263 1 24297
mp 2162 24298 3618
+ 2930 679
+ 15501 681
= 24300 24301
imp 24302 89
all 24303
imp 24304 89
imp 24305 89
all 24306
imp 24307 89
+ 2928 1293
+ 2932 1295
= 24309 24310
imp 24311 89
all 24312
imp 24313 89
imp 24314 89
all 24315
imp 24316 89
+ 2910 1293
+ 2984 1295
= 24318 24319
imp 24320 89
all 24321
imp 24322 89
imp 24323 89
all 24324
imp 24325 89
+ 2930 2388
+ 15501 2390
= 24327 24328
imp 24329 89
all 24330
imp 24331 89
imp 24332 89
all 24333
imp 24334 89
+ 18861 2388
= 24336 11898
imp 24337 89
all 24338
imp 24339 89
imp 24340 89
all 24341
imp 24342 89
+ 18870 2388
= 24344 2421
imp 24345 89
all 24346
imp 24347 89
imp 24348 89
all 24349
imp 24350 89
imp 24351 89
imp 24343 24352
imp 24353 89
+ 7421 2388
+ 2984 2390
= 24355 24356
imp 24357 89
all 24358
imp 24359 89
imp 24360 89
all 24361
imp 24362 89
imp 24354 24363
imp 24335 24364
+ 2928 3581
+ 2932 1937
= 24366 24367
imp 24368 89
all 24369
imp 24370 89
imp 24371 89
all 24372
imp 24373 89
+ 376 3581
= 24375 16721
imp 24376 89
all 24377
imp 24378 89
imp 24379 89
all 24380
imp 24381 89
+ 390 3581
= 24383 12802
imp 24384 89
all 24385
imp 24386 89
imp 24387 89
all 24388
imp 24389 89
imp 24390 89
imp 24382 24391
imp 24392 89
+ 2910 3581
+ 2984 1937
= 24394 24395
imp 24396 89
all 24397
imp 24398 89
imp 24399 89
all 24400
imp 24401 89
imp 24393 24402
imp 24374 24403
all 24404
+ 7421 3301
+ 2932 2651
= 24406 24407
imp 24408 89
all 24409
imp 24410 89
imp 24411 89
all 24412
imp 24413 89
+ 19035 3301
= 24415 3303
imp 24416 89
all 24417
imp 24418 89
imp 24419 89
all 24420
imp 24421 89
+ 19044 3301
= 24423 3315
imp 24424 89
all 24425
imp 24426 89
imp 24427 89
all 24428
imp 24429 89
imp 24430 89
imp 24422 24431
imp 24432 89
+ 2910 3301
+ 2984 2651
= 24434 24435
imp 24436 89
all 24437
imp 24438 89
imp 24439 89
all 24440
imp 24441 89
imp 24433 24442
imp 24414 24443
all 24444
all 24445
+ 2928 378
= 24447 10301
imp 24448 89
all 24449
imp 24450 89
imp 24451 89
all 24452
imp 24453 89
+ 2910 378
+ 2984 380
= 24455 24456
imp 24457 89
all 24458
imp 24459 89
imp 24460 89
all 24461
imp 24462 89
imp 402 24463
imp 24454 24464
all 24465
all 24466
all 24467
spec 2998 285 3618
spec 24468 5 24469
spec 24446 1 24470
spec 24405 127 24471
spec 24365 17 24472
= 1246 8626
imp 24474 89
all 24475
imp 24476 89
+ 8631 320
= 142 24478
imp 24479 89
all 24480
imp 24481 89
imp 24482 89
imp 24477 24483
imp 24484 89
imp 24485 11139
imp 24486 89
imp 24487 89
imp 24218 24488
imp 24489 89
imp 24490 89
imp 284 24491
imp 24492 89
imp 24493 89
imp 269 24494
imp 24495 89
imp 24496 89
all 24497
imp 24498 89
imp 24499 89
all 24500
imp 24501 89
imp 24502 89
all 24503
imp 24504 89
imp 24505 89
all 24506
imp 24507 89
= 24327 24356
imp 24509 89
all 24510
imp 24511 89
imp 24512 89
all 24513
imp 24514 89
imp 24508 24515
imp 16930 24402
all 24517
spec 24518 5 3618
spec 24516 1 24519
mp 2210 24520 3618
mp 24326 24473 24521
mp 2243 24522 3618
intro 24523
mp 2243 3618 3618
intro 24525
intro 24526
mp 2245 3618 24527
intro 24528
dne 24529
mp 2243 24524 24530
intro 24531
mp 2217 3618 3618
intro 24533
intro 24534
mp 2245 3618 24535
intro 24536
dne 24537
mp 2217 24532 24538
intro 24539
mp 2246 3618 3618
intro 24541
intro 24542
mp 2248 3618 24543
intro 24544
dne 24545
mp 2246 24540 24546
intro 24547
mp 2210 3618 3618
intro 24549
intro 24550
mp 2248 3618 24551
intro 24552
dne 24553
mp 2210 24548 24554
intro 24555
mp 2249 24556 3618
mp 24317 3618 24557
intro 24558
gen 24559
mp 2251 3618 24560
intro 24561
dne 24562
mp 24308 3618 24563
intro 24564
gen 24565
mp 2254 24299 24566
intro 24567
dne 24568
intro 24569
gen 24570
gen 24571
intro 24572
gen 24573
mp 24026 24151 24574
gen 24575
mp 3013 24021 24576
intro 24577
* 376 376
+ 24579 679
= 24580 2985
imp 24581 89
all 24582
imp 24583 89
imp 24584 89
all 24585
imp 24586 89
+ 24579 681
= 2982 24588
imp 24589 89
all 24590
imp 24591 89
imp 24592 89
all 24593
imp 24594 89
+ 2930 1293
* 18838 18838
+ 24597 1295
= 24596 24598
imp 24599 89
all 24600
imp 24601 89
imp 24602 89
all 24603
imp 24604 89
+ 24597 1293
= 24606 1305
imp 24607 89
all 24608
imp 24609 89
imp 24610 89
all 24611
imp 24612 89
= 24596 1305
imp 24614 89
all 24615
imp 24616 89
imp 24617 89
all 24618
imp 24619 89
imp 24613 24620
imp 24605 24621
* 374 2801
+ 51 24623
+ 2928 2388
= 24625 2413
imp 24626 89
all 24627
imp 24628 89
imp 24629 89
all 24630
imp 24631 89
+ 127 2388
= 24633 2421
imp 24634 89
all 24635
imp 24636 89
imp 24637 89
all 24638
imp 24639 89
= 24625 2421
imp 24641 89
all 24642
imp 24643 89
imp 24644 89
all 24645
imp 24646 89
imp 24640 24647
imp 24632 24648
all 24649
* 2220 2220
= 3582 16721
imp 24652 89
all 24653
imp 24654 89
imp 24655 89
all 24656
imp 24657 89
= 3582 12802
imp 24659 89
all 24660
imp 24661 89
imp 24662 89
all 24663
imp 24664 89
imp 12897 24665
imp 24658 24666
all 24667
all 24668
spec 1681 142 3618
spec 24669 802 24670
spec 24650 24651 24671
spec 24622 24624 24672
+ 376 681
= 2062 24674
imp 24675 89
all 24676
imp 24677 89
imp 24678 89
all 24679
imp 24680 89
+ 18838 1295
= 12868 24682
imp 24683 89
all 24684
imp 24685 89
imp 24686 89
all 24687
imp 24688 89
= 12868 1305
imp 24690 89
all 24691
imp 24692 89
imp 24693 89
all 24694
imp 24695 89
* 18838 17
+ 24697 1295
= 24596 24698
imp 24699 89
all 24700
imp 24701 89
imp 24702 89
all 24703
imp 24704 89
imp 24696 24705
imp 24689 24706
+ 2387 2390
= 12881 24708
imp 24709 89
all 24710
imp 24711 89
imp 24712 89
all 24713
imp 24714 89
+ 2070 2388
* 2387 17
+ 24717 2390
= 24716 24718
imp 24719 89
all 24720
imp 24721 89
imp 24722 89
all 24723
imp 24724 89
imp 24640 24725
imp 24715 24726
all 24727
+ 313 3581
= 24729 12097
imp 24730 89
all 24731
imp 24732 89
imp 24733 89
all 24734
imp 24735 89
+ 14940 3581
+ 161 1937
= 24737 24738
imp 24739 89
all 24740
imp 24741 89
imp 24742 89
all 24743
imp 24744 89
imp 12897 24745
imp 24736 24746
all 24747
all 24748
= 13996 12184
imp 24750 89
all 24751
imp 24752 89
imp 24753 89
all 24754
imp 24755 89
+ 2070 3301
+ 161 2651
= 24757 24758
imp 24759 89
all 24760
imp 24761 89
imp 24762 89
all 24763
imp 24764 89
imp 12834 24765
imp 24756 24766
all 24767
all 24768
all 24769
spec 2085 142 3618
spec 24770 5 24771
spec 24749 2220 24772
spec 24728 5 24773
spec 24707 2220 24774
+ 18838 1293
= 24776 1305
imp 24777 89
all 24778
imp 24779 89
imp 24780 89
all 24781
imp 24782 89
+ 17 1293
= 24784 24682
imp 24785 89
all 24786
imp 24787 89
imp 24788 89
all 24789
imp 24790 89
imp 24783 24791
= 12927 2413
imp 24793 89
all 24794
imp 24795 89
imp 24796 89
all 24797
imp 24798 89
imp 24640 24799
all 24800
spec 557 142 3618
spec 24801 2220 24802
spec 24792 5 24803
mp 689 3618 3618
intro 24805
intro 24806
mp 700 3618 24807
intro 24808
dne 24809
mp 689 24804 24810
mp 24681 24775 24811
mp 24681 24812 24811
mp 24595 24673 24813
* 390 390
* 374 24815
+ 51 24816
+ 24817 679
= 24818 2985
imp 24819 89
all 24820
imp 24821 89
imp 24822 89
all 24823
imp 24824 89
+ 24817 681
= 24580 24826
imp 24827 89
all 24828
imp 24829 89
imp 24830 89
all 24831
imp 24832 89
* 18847 18847
* 374 24834
+ 51 24835
+ 24836 1295
= 24606 24837
imp 24838 89
all 24839
imp 24840 89
imp 24841 89
all 24842
imp 24843 89
+ 24836 1293
= 24845 1305
imp 24846 89
all 24847
imp 24848 89
imp 24849 89
all 24850
imp 24851 89
imp 24852 24613
imp 24844 24853
* 2387 2387
+ 24855 2388
= 24856 2413
imp 24857 89
all 24858
imp 24859 89
imp 24860 89
all 24861
imp 24862 89
= 24856 2421
imp 24864 89
all 24865
imp 24866 89
imp 24867 89
all 24868
imp 24869 89
imp 24640 24870
imp 24863 24871
all 24872
* 2231 2231
* 374 24874
+ 51 24875
spec 24669 24651 24670
spec 24873 24876 24877
spec 24854 24624 24878
+ 2931 24579
+ 24880 679
+ 2931 24817
+ 24882 681
= 24881 24883
imp 24884 89
all 24885
imp 24886 89
imp 24887 89
all 24888
imp 24889 89
+ 17 24597
+ 24891 1293
+ 17 24836
+ 24893 1295
= 24892 24894
imp 24895 89
all 24896
imp 24897 89
imp 24898 89
all 24899
imp 24900 89
imp 24901 24844
+ 17 24855
+ 24903 2388
+ 1554 2390
= 24904 24905
imp 24906 89
all 24907
imp 24908 89
imp 24909 89
all 24910
imp 24911 89
imp 24912 24863
all 24913
+ 1551 3581
+ 1554 1937
= 24915 24916
imp 24917 89
all 24918
imp 24919 89
imp 24920 89
all 24921
imp 24922 89
imp 24923 24658
all 24924
all 24925
spec 1576 142 3618
spec 24926 24651 24927
spec 24914 24876 24928
spec 24902 2983 24929
+ 8525 24597
+ 24931 1293
= 24932 1305
imp 24933 89
all 24934
imp 24935 89
imp 24936 89
all 24937
imp 24938 89
+ 24875 2984
+ 2983 24876
* 18870 18870
* 374 24942
+ 24943 15501
= 24944 1
+ 2910 2910
+ 2910 24946
+ 1809 24947
+ 1809 24948
+ 1809 24949
+ 1809 24950
+ 1809 24951
+ 1809 24952
+ 1809 24953
+ 1809 24954
+ 1809 24955
+ 1809 24956
+ 1809 24957
+ 1809 24958
+ 1939 24959
+ 1939 24960
+ 1939 24961
+ 1939 24962
+ 1939 24963
+ 1939 24964
+ 1939 24965
+ 1939 24966
+ 1939 24967
+ 1939 24968
+ 1939 24969
+ 1939 24970
+ 1939 24971
+ 1939 24972
+ 1939 24973
+ 51 24974
+ 51 24943
+ 10087 24976
= 1 24977
= 24977 1
+ 51 24971
+ 10091 24980
+ 2930 2930
+ 2930 24982
+ 15520 24983
+ 15520 24984
+ 15520 24985
+ 15520 24986
+ 15520 24987
+ 15520 24988
+ 15520 24989
+ 15520 24990
+ 15520 24991
+ 15520 24992
+ 15520 24993
+ 15520 24994
+ 2910 24995
+ 2910 24996
+ 2910 24997
+ 2910 24998
+ 2910 24999
+ 2910 25000
+ 2910 25001
+ 2910 25002
+ 2910 25003
+ 2910 25004
+ 2910 25005
+ 2910 25006
+ 51 25007
+ 24947 25008
= 25009 1
+ 51 24973
+ 1939 25011
+ 2910 246
+ 51 10106
= 25013 25014
+ 2930 8
+ 2930 1
+ 5 25017
= 25016 25018
all 25019
spec 34 1939 3618
spec 25020 51 25021
spec 25015 24973 25022
+ 10090 24980
+ 1939 25024
+ 24946 25008
+ 2910 25026
= 25027 10106
= 25026 1
+ 51 24972
+ 1939 25030
spec 25015 24972 25022
+ 1939 24980
+ 1939 25033
+ 2910 25008
+ 2910 25035
= 25036 10106
spec 25015 24971 25022
refl 25034
law 25039
subst 25037 25033 25030 25038 25040
+ 24946 1
+ 2910 10106
= 25042 25043
+ 2930 5
+ 25045 1
= 25046 25016
all 25047
spec 23 1939 3618
spec 25048 1939 25049
spec 25044 24980 25050
subst 25029 25034 25031 25041 25051
subst 25029 25031 25011 25032 25052
refl 25025
law 25054
subst 25028 25024 25011 25053 25055
+ 24947 1
+ 2910 25042
= 25057 25058
spec 25048 10090 25049
spec 25059 24980 25060
subst 25010 25025 25012 25056 25061
subst 25010 25012 24975 25023 25062
+ 10091 24876
+ 24947 24976
= 25065 25057
= 24976 246
= 24943 1
+ 1809 2910
+ 1809 25069
+ 1809 25070
+ 1809 25071
+ 1939 25072
+ 1939 25073
+ 1939 25074
+ 1939 25075
* 6975 25076
+ 15520 2930
+ 15520 25078
+ 15520 25079
+ 15520 25080
+ 2910 25081
+ 2910 25082
+ 2910 25083
+ 2910 25084
* 6975 25085
= 25086 1
+ 1809 24946
+ 1809 25088
+ 1809 25089
+ 1809 25090
+ 1809 25091
+ 1809 25092
+ 1809 25093
+ 1809 25094
+ 1939 25095
+ 1939 25096
+ 1939 25097
+ 1939 25098
+ 1939 25099
+ 1939 25100
+ 1939 25101
+ 1939 25102
+ 25076 25103
+ 15520 24982
+ 15520 25105
+ 15520 25106
+ 15520 25107
+ 15520 25108
+ 15520 25109
+ 15520 25110
+ 15520 25111
+ 2910 25112
+ 2910 25113
+ 2910 25114
+ 2910 25115
+ 2910 25116
+ 2910 25117
+ 2910 25118
+ 2910 25119
+ 25085 25120
= 25121 1
+ 25075 25103
+ 1939 25123
+ 25084 25120
+ 2910 25125
= 25126 10106
= 25125 1
+ 25074 25103
+ 1939 25129
+ 25083 25120
+ 2910 25131
= 25132 10106
= 25131 1
+ 25073 25103
+ 1939 25135
+ 25082 25120
+ 2910 25137
= 25138 10106
= 25137 1
+ 25072 25103
+ 1939 25141
+ 25081 25120
+ 2910 25143
= 25144 10106
= 25143 1
+ 1939 24958
+ 1939 25147
+ 1939 25148
+ 1939 25149
+ 1939 25150
+ 1939 25151
+ 1939 25152
+ 1939 25153
+ 1809 25154
+ 2910 24994
+ 2910 25156
+ 2910 25157
+ 2910 25158
+ 2910 25159
+ 2910 25160
+ 2910 25161
+ 2910 25162
+ 15520 25163
= 25164 1
+ 1809 25153
+ 1939 25166
+ 15520 25162
+ 2910 25168
= 25169 10106
= 25168 1
+ 1809 25152
+ 1939 25172
+ 15520 25161
+ 2910 25174
= 25175 10106
= 25174 1
+ 1809 25151
+ 1939 25178
+ 15520 25160
+ 2910 25180
= 25181 10106
= 25180 1
+ 1809 25150
+ 1939 25184
+ 15520 25159
+ 2910 25186
= 25187 10106
= 25186 1
+ 1809 25149
+ 1939 25190
+ 15520 25158
+ 2910 25192
= 25193 10106
= 25192 1
+ 1809 25148
+ 1939 25196
+ 15520 25157
+ 2910 25198
= 25199 10106
= 25198 1
+ 1809 25147
+ 1939 25202
+ 15520 25156
+ 2910 25204
= 25205 10106
+ 15520 10106
+ 15520 1
+ 2910 25208
= 25207 25209
+ 2951 8
+ 2951 1
+ 5 25212
= 25211 25213
all 25214
spec 34 1809 3618
spec 25215 1939 25216
spec 25210 24958 25217
refl 25203
law 25219
subst 25206 25202 24960 25218 25220
spec 25210 25147 25217
subst 25201 25203 24961 25221 25222
refl 25197
law 25224
subst 25200 25196 24961 25223 25225
spec 25210 25148 25217
subst 25195 25197 24962 25226 25227
refl 25191
law 25229
subst 25194 25190 24962 25228 25230
spec 25210 25149 25217
subst 25189 25191 24963 25231 25232
refl 25185
law 25234
subst 25188 25184 24963 25233 25235
spec 25210 25150 25217
subst 25183 25185 24964 25236 25237
refl 25179
law 25239
subst 25182 25178 24964 25238 25240
spec 25210 25151 25217
subst 25177 25179 24965 25241 25242
refl 25173
law 25244
subst 25176 25172 24965 25243 25245
spec 25210 25152 25217
subst 25171 25173 24966 25246 25247
refl 25167
law 25249
subst 25170 25166 24966 25248 25250
spec 25210 25153 25217
subst 25165 25167 24967 25251 25252
+ 25071 25103
+ 1809 25254
+ 25080 25120
+ 15520 25256
= 25257 25208
= 25256 1
+ 1939 24957
+ 1939 25260
+ 1939 25261
+ 1939 25262
+ 1939 25263
+ 1939 25264
+ 1939 25265
+ 1939 25266
+ 1809 25267
+ 2910 24993
+ 2910 25269
+ 2910 25270
+ 2910 25271
+ 2910 25272
+ 2910 25273
+ 2910 25274
+ 2910 25275
+ 15520 25276
= 25277 1
+ 1809 25266
+ 1939 25279
+ 15520 25275
+ 2910 25281
= 25282 10106
= 25281 1
+ 1809 25265
+ 1939 25285
+ 15520 25274
+ 2910 25287
= 25288 10106
= 25287 1
+ 1809 25264
+ 1939 25291
+ 15520 25273
+ 2910 25293
= 25294 10106
= 25293 1
+ 1809 25263
+ 1939 25297
+ 15520 25272
+ 2910 25299
= 25300 10106
= 25299 1
+ 1809 25262
+ 1939 25303
+ 15520 25271
+ 2910 25305
= 25306 10106
= 25305 1
+ 1809 25261
+ 1939 25309
+ 15520 25270
+ 2910 25311
= 25312 10106
= 25311 1
+ 1809 25260
+ 1939 25315
+ 15520 25269
+ 2910 25317
= 25318 10106
spec 25210 24957 25217
refl 25316
law 25321
subst 25319 25315 25147 25320 25322
spec 25210 25260 25217
subst 25314 25316 25148 25323 25324
refl 25310
law 25326
subst 25313 25309 25148 25325 25327
spec 25210 25261 25217
subst 25308 25310 25149 25328 25329
refl 25304
law 25331
subst 25307 25303 25149 25330 25332
spec 25210 25262 25217
subst 25302 25304 25150 25333 25334
refl 25298
law 25336
subst 25301 25297 25150 25335 25337
spec 25210 25263 25217
subst 25296 25298 25151 25338 25339
refl 25292
law 25341
subst 25295 25291 25151 25340 25342
spec 25210 25264 25217
subst 25290 25292 25152 25343 25344
refl 25286
law 25346
subst 25289 25285 25152 25345 25347
spec 25210 25265 25217
subst 25284 25286 25153 25348 25349
refl 25280
law 25351
subst 25283 25279 25153 25350 25352
spec 25210 25266 25217
subst 25278 25280 25154 25353 25354
+ 25070 25103
+ 1809 25356
+ 25079 25120
+ 15520 25358
= 25359 25208
= 25358 1
+ 1939 24956
+ 1939 25362
+ 1939 25363
+ 1939 25364
+ 1939 25365
+ 1939 25366
+ 1939 25367
+ 1939 25368
+ 1809 25369
+ 2910 24992
+ 2910 25371
+ 2910 25372
+ 2910 25373
+ 2910 25374
+ 2910 25375
+ 2910 25376
+ 2910 25377
+ 15520 25378
= 25379 1
+ 1809 25368
+ 1939 25381
+ 15520 25377
+ 2910 25383
= 25384 10106
= 25383 1
+ 1809 25367
+ 1939 25387
+ 15520 25376
+ 2910 25389
= 25390 10106
= 25389 1
+ 1809 25366
+ 1939 25393
+ 15520 25375
+ 2910 25395
= 25396 10106
= 25395 1
+ 1809 25365
+ 1939 25399
+ 15520 25374
+ 2910 25401
= 25402 10106
= 25401 1
+ 1809 25364
+ 1939 25405
+ 15520 25373
+ 2910 25407
= 25408 10106
= 25407 1
+ 1809 25363
+ 1939 25411
+ 15520 25372
+ 2910 25413
= 25414 10106
= 25413 1
+ 1809 25362
+ 1939 25417
+ 15520 25371
+ 2910 25419
= 25420 10106
spec 25210 24956 25217
refl 25418
law 25423
subst 25421 25417 25260 25422 25424
spec 25210 25362 25217
subst 25416 25418 25261 25425 25426
refl 25412
law 25428
subst 25415 25411 25261 25427 25429
spec 25210 25363 25217
subst 25410 25412 25262 25430 25431
refl 25406
law 25433
subst 25409 25405 25262 25432 25434
spec 25210 25364 25217
subst 25404 25406 25263 25435 25436
refl 25400
law 25438
subst 25403 25399 25263 25437 25439
spec 25210 25365 25217
subst 25398 25400 25264 25440 25441
refl 25394
law 25443
subst 25397 25393 25264 25442 25444
spec 25210 25366 25217
subst 25392 25394 25265 25445 25446
refl 25388
law 25448
subst 25391 25387 25265 25447 25449
spec 25210 25367 25217
subst 25386 25388 25266 25450 25451
refl 25382
law 25453
subst 25385 25381 25266 25452 25454
spec 25210 25368 25217
subst 25380 25382 25267 25455 25456
+ 25069 25103
+ 1809 25458
+ 25078 25120
+ 15520 25460
= 25461 25208
= 25460 1
+ 1939 24955
+ 1939 25464
+ 1939 25465
+ 1939 25466
+ 1939 25467
+ 1939 25468
+ 1939 25469
+ 1939 25470
+ 1809 25471
+ 2910 24991
+ 2910 25473
+ 2910 25474
+ 2910 25475
+ 2910 25476
+ 2910 25477
+ 2910 25478
+ 2910 25479
+ 15520 25480
= 25481 1
+ 1809 25470
+ 1939 25483
+ 15520 25479
+ 2910 25485
= 25486 10106
= 25485 1
+ 1809 25469
+ 1939 25489
+ 15520 25478
+ 2910 25491
= 25492 10106
= 25491 1
+ 1809 25468
+ 1939 25495
+ 15520 25477
+ 2910 25497
= 25498 10106
= 25497 1
+ 1809 25467
+ 1939 25501
+ 15520 25476
+ 2910 25503
= 25504 10106
= 25503 1
+ 1809 25466
+ 1939 25507
+ 15520 25475
+ 2910 25509
= 25510 10106
= 25509 1
+ 1809 25465
+ 1939 25513
+ 15520 25474
+ 2910 25515
= 25516 10106
= 25515 1
+ 1809 25464
+ 1939 25519
+ 15520 25473
+ 2910 25521
= 25522 10106
spec 25210 24955 25217
refl 25520
law 25525
subst 25523 25519 25362 25524 25526
spec 25210 25464 25217
subst 25518 25520 25363 25527 25528
refl 25514
law 25530
subst 25517 25513 25363 25529 25531
spec 25210 25465 25217
subst 25512 25514 25364 25532 25533
refl 25508
law 25535
subst 25511 25507 25364 25534 25536
spec 25210 25466 25217
subst 25506 25508 25365 25537 25538
refl 25502
law 25540
subst 25505 25501 25365 25539 25541
spec 25210 25467 25217
subst 25500 25502 25366 25542 25543
refl 25496
law 25545
subst 25499 25495 25366 25544 25546
spec 25210 25468 25217
subst 25494 25496 25367 25547 25548
refl 25490
law 25550
subst 25493 25489 25367 25549 25551
spec 25210 25469 25217
subst 25488 25490 25368 25552 25553
refl 25484
law 25555
subst 25487 25483 25368 25554 25556
spec 25210 25470 25217
subst 25482 25484 25369 25557 25558
+ 2910 25103
+ 1809 25560
+ 2930 25120
+ 15520 25562
= 25563 25208
= 25562 1
+ 2910 25102
+ 1939 25566
+ 2930 25119
+ 2910 25568
= 25569 10106
= 25568 1
+ 2910 25101
+ 1939 25572
+ 2930 25118
+ 2910 25574
= 25575 10106
= 25574 1
+ 2910 25100
+ 1939 25578
+ 2930 25117
+ 2910 25580
= 25581 10106
= 25580 1
+ 2910 25099
+ 1939 25584
+ 2930 25116
+ 2910 25586
= 25587 10106
= 25586 1
+ 2910 25098
+ 1939 25590
+ 2930 25115
+ 2910 25592
= 25593 10106
= 25592 1
+ 2910 25097
+ 1939 25596
+ 2930 25114
+ 2910 25598
= 25599 10106
= 25598 1
+ 2910 25096
+ 1939 25602
+ 2930 25113
+ 2910 25604
= 25605 10106
= 25604 1
+ 2910 25095
+ 1939 25608
+ 2930 25112
+ 2910 25610
= 25611 10106
= 25610 1
+ 2910 25094
+ 1809 25614
+ 2930 25111
+ 15520 25616
= 25617 25208
= 25616 1
+ 2910 25093
+ 1809 25620
+ 2930 25110
+ 15520 25622
= 25623 25208
= 25622 1
+ 2910 25092
+ 1809 25626
+ 2930 25109
+ 15520 25628
= 25629 25208
= 25628 1
+ 2910 25091
+ 1809 25632
+ 2930 25108
+ 15520 25634
= 25635 25208
= 25634 1
+ 2910 25090
+ 1809 25638
+ 2930 25107
+ 15520 25640
= 25641 25208
= 25640 1
+ 2910 25089
+ 1809 25644
+ 2930 25106
+ 15520 25646
= 25647 25208
= 25646 1
+ 2910 25088
+ 1809 25650
+ 2930 25105
+ 15520 25652
= 25653 25208
+ 2930 25208
+ 15520 25017
= 25655 25656
+ 2928 8
+ 2928 1
+ 5 25659
= 25658 25660
all 25661
spec 34 2910 3618
spec 25662 1809 25663
spec 25657 24946 25664
refl 25651
law 25666
subst 25654 25650 24948 25665 25667
spec 25657 25088 25664
subst 25649 25651 24949 25668 25669
refl 25645
law 25671
subst 25648 25644 24949 25670 25672
spec 25657 25089 25664
subst 25643 25645 24950 25673 25674
refl 25639
law 25676
subst 25642 25638 24950 25675 25677
spec 25657 25090 25664
subst 25637 25639 24951 25678 25679
refl 25633
law 25681
subst 25636 25632 24951 25680 25682
spec 25657 25091 25664
subst 25631 25633 24952 25683 25684
refl 25627
law 25686
subst 25630 25626 24952 25685 25687
spec 25657 25092 25664
subst 25625 25627 24953 25688 25689
refl 25621
law 25691
subst 25624 25620 24953 25690 25692
spec 25657 25093 25664
subst 25619 25621 24954 25693 25694
refl 25615
law 25696
subst 25618 25614 24954 25695 25697
spec 25657 25094 25664
subst 25613 25615 24955 25698 25699
refl 25609
law 25701
subst 25612 25608 24955 25700 25702
+ 2930 10106
+ 2910 25017
= 25704 25705
spec 25662 1939 25663
spec 25706 25095 25707
subst 25607 25609 25464 25703 25708
refl 25603
law 25710
subst 25606 25602 25464 25709 25711
spec 25706 25096 25707
subst 25601 25603 25465 25712 25713
refl 25597
law 25715
subst 25600 25596 25465 25714 25716
spec 25706 25097 25707
subst 25595 25597 25466 25717 25718
refl 25591
law 25720
subst 25594 25590 25466 25719 25721
spec 25706 25098 25707
subst 25589 25591 25467 25722 25723
refl 25585
law 25725
subst 25588 25584 25467 25724 25726
spec 25706 25099 25707
subst 25583 25585 25468 25727 25728
refl 25579
law 25730
subst 25582 25578 25468 25729 25731
spec 25706 25100 25707
subst 25577 25579 25469 25732 25733
refl 25573
law 25735
subst 25576 25572 25469 25734 25736
spec 25706 25101 25707
subst 25571 25573 25470 25737 25738
refl 25567
law 25740
subst 25570 25566 25470 25739 25741
spec 25706 25102 25707
subst 25565 25567 25471 25742 25743
refl 25561
law 25745
subst 25564 25560 25471 25744 25746
+ 25078 1
= 25748 25656
+ 2951 5
+ 25750 1
= 25751 25211
all 25752
spec 23 1809 3618
spec 25753 2910 25754
spec 25749 25103 25755
subst 25463 25561 25472 25747 25756
subst 25463 25472 25369 25559 25757
refl 25459
law 25759
subst 25462 25458 25369 25758 25760
+ 25079 1
+ 15520 25748
= 25762 25763
spec 25753 25069 25754
spec 25764 25103 25765
subst 25361 25459 25370 25761 25766
subst 25361 25370 25267 25457 25767
refl 25357
law 25769
subst 25360 25356 25267 25768 25770
+ 25080 1
+ 15520 25762
= 25772 25773
spec 25753 25070 25754
spec 25774 25103 25775
subst 25259 25357 25268 25771 25776
subst 25259 25268 25154 25355 25777
refl 25255
law 25779
subst 25258 25254 25154 25778 25780
+ 25081 1
+ 15520 25772
= 25782 25783
spec 25753 25071 25754
spec 25784 25103 25785
subst 25146 25255 25155 25781 25786
subst 25146 25155 24967 25253 25787
refl 25142
law 25789
subst 25145 25141 24967 25788 25790
+ 25082 1
+ 2910 25782
= 25792 25793
spec 25048 25072 25049
spec 25794 25103 25795
subst 25140 25142 24968 25791 25796
refl 25136
law 25798
subst 25139 25135 24968 25797 25799
+ 25083 1
+ 2910 25792
= 25801 25802
spec 25048 25073 25049
spec 25803 25103 25804
subst 25134 25136 24969 25800 25805
refl 25130
law 25807
subst 25133 25129 24969 25806 25808
+ 25084 1
+ 2910 25801
= 25810 25811
spec 25048 25074 25049
spec 25812 25103 25813
subst 25128 25130 24970 25809 25814
refl 25124
law 25816
subst 25127 25123 24970 25815 25817
+ 25085 1
+ 2910 25810
= 25819 25820
spec 25048 25075 25049
spec 25821 25103 25822
subst 25122 25124 24971 25818 25823
* 51 25076
* 6908 25076
+ 25825 25826
* 51 25085
* 6908 25085
+ 25828 25829
= 25830 1
+ 25076 25826
+ 25085 25829
= 25833 25819
= 25829 1
+ 25076 25076
+ 25085 25085
= 25837 1
+ 25075 25076
+ 1939 25839
+ 25084 25085
+ 2910 25841
= 25842 10106
= 25841 1
+ 25074 25076
+ 1939 25845
+ 25083 25085
+ 2910 25847
= 25848 10106
= 25847 1
+ 25073 25076
+ 1939 25851
+ 25082 25085
+ 2910 25853
= 25854 10106
= 25853 1
+ 25072 25076
+ 1939 25857
+ 25081 25085
+ 2910 25859
= 25860 10106
= 25859 1
+ 1939 25094
+ 1939 25863
+ 1939 25864
+ 1939 25865
+ 1809 25866
+ 2910 25111
+ 2910 25868
+ 2910 25869
+ 2910 25870
+ 15520 25871
= 25872 1
+ 1809 25865
+ 1939 25874
+ 15520 25870
+ 2910 25876
= 25877 10106
= 25876 1
+ 1809 25864
+ 1939 25880
+ 15520 25869
+ 2910 25882
= 25883 10106
= 25882 1
+ 1809 25863
+ 1939 25886
+ 15520 25868
+ 2910 25888
= 25889 10106
spec 25210 25094 25217
refl 25887
law 25892
subst 25890 25886 25096 25891 25893
spec 25210 25863 25217
subst 25885 25887 25097 25894 25895
refl 25881
law 25897
subst 25884 25880 25097 25896 25898
spec 25210 25864 25217
subst 25879 25881 25098 25899 25900
refl 25875
law 25902
subst 25878 25874 25098 25901 25903
spec 25210 25865 25217
subst 25873 25875 25099 25904 25905
+ 25071 25076
+ 1809 25907
+ 25080 25085
+ 15520 25909
= 25910 25208
= 25909 1
+ 1939 25093
+ 1939 25913
+ 1939 25914
+ 1939 25915
+ 1809 25916
+ 2910 25110
+ 2910 25918
+ 2910 25919
+ 2910 25920
+ 15520 25921
= 25922 1
+ 1809 25915
+ 1939 25924
+ 15520 25920
+ 2910 25926
= 25927 10106
= 25926 1
+ 1809 25914
+ 1939 25930
+ 15520 25919
+ 2910 25932
= 25933 10106
= 25932 1
+ 1809 25913
+ 1939 25936
+ 15520 25918
+ 2910 25938
= 25939 10106
spec 25210 25093 25217
refl 25937
law 25942
subst 25940 25936 25863 25941 25943
spec 25210 25913 25217
subst 25935 25937 25864 25944 25945
refl 25931
law 25947
subst 25934 25930 25864 25946 25948
spec 25210 25914 25217
subst 25929 25931 25865 25949 25950
refl 25925
law 25952
subst 25928 25924 25865 25951 25953
spec 25210 25915 25217
subst 25923 25925 25866 25954 25955
+ 25070 25076
+ 1809 25957
+ 25079 25085
+ 15520 25959
= 25960 25208
= 25959 1
+ 1939 25092
+ 1939 25963
+ 1939 25964
+ 1939 25965
+ 1809 25966
+ 2910 25109
+ 2910 25968
+ 2910 25969
+ 2910 25970
+ 15520 25971
= 25972 1
+ 1809 25965
+ 1939 25974
+ 15520 25970
+ 2910 25976
= 25977 10106
= 25976 1
+ 1809 25964
+ 1939 25980
+ 15520 25969
+ 2910 25982
= 25983 10106
= 25982 1
+ 1809 25963
+ 1939 25986
+ 15520 25968
+ 2910 25988
= 25989 10106
spec 25210 25092 25217
refl 25987
law 25992
subst 25990 25986 25913 25991 25993
spec 25210 25963 25217
subst 25985 25987 25914 25994 25995
refl 25981
law 25997
subst 25984 25980 25914 25996 25998
spec 25210 25964 25217
subst 25979 25981 25915 25999 26000
refl 25975
law 26002
subst 25978 25974 25915 26001 26003
spec 25210 25965 25217
subst 25973 25975 25916 26004 26005
+ 25069 25076
+ 1809 26007
+ 25078 25085
+ 15520 26009
= 26010 25208
= 26009 1
+ 1939 25091
+ 1939 26013
+ 1939 26014
+ 1939 26015
+ 1809 26016
+ 2910 25108
+ 2910 26018
+ 2910 26019
+ 2910 26020
+ 15520 26021
= 26022 1
+ 1809 26015
+ 1939 26024
+ 15520 26020
+ 2910 26026
= 26027 10106
= 26026 1
+ 1809 26014
+ 1939 26030
+ 15520 26019
+ 2910 26032
= 26033 10106
= 26032 1
+ 1809 26013
+ 1939 26036
+ 15520 26018
+ 2910 26038
= 26039 10106
spec 25210 25091 25217
refl 26037
law 26042
subst 26040 26036 25963 26041 26043
spec 25210 26013 25217
subst 26035 26037 25964 26044 26045
refl 26031
law 26047
subst 26034 26030 25964 26046 26048
spec 25210 26014 25217
subst 26029 26031 25965 26049 26050
refl 26025
law 26052
subst 26028 26024 25965 26051 26053
spec 25210 26015 25217
subst 26023 26025 25966 26054 26055
+ 2910 25076
+ 1809 26057
+ 2930 25085
+ 15520 26059
= 26060 25208
= 26059 1
+ 2910 25075
+ 1939 26063
+ 2930 25084
+ 2910 26065
= 26066 10106
= 26065 1
+ 2910 25074
+ 1939 26069
+ 2930 25083
+ 2910 26071
= 26072 10106
= 26071 1
+ 2910 25073
+ 1939 26075
+ 2930 25082
+ 2910 26077
= 26078 10106
= 26077 1
+ 2910 25072
+ 1939 26081
+ 2930 25081
+ 2910 26083
= 26084 10106
= 26083 1
+ 2910 25071
+ 1809 26087
+ 2930 25080
+ 15520 26089
= 26090 25208
= 26089 1
+ 2910 25070
+ 1809 26093
+ 2930 25079
+ 15520 26095
= 26096 25208
= 26095 1
+ 2910 25069
+ 1809 26099
+ 2930 25078
+ 15520 26101
= 26102 25208
spec 25657 2910 25664
refl 26100
law 26105
subst 26103 26099 25088 26104 26106
spec 25657 25069 25664
subst 26098 26100 25089 26107 26108
refl 26094
law 26110
subst 26097 26093 25089 26109 26111
spec 25657 25070 25664
subst 26092 26094 25090 26112 26113
refl 26088
law 26115
subst 26091 26087 25090 26114 26116
spec 25657 25071 25664
subst 26086 26088 25091 26117 26118
refl 26082
law 26120
subst 26085 26081 25091 26119 26121
spec 25706 25072 25707
subst 26080 26082 26013 26122 26123
refl 26076
law 26125
subst 26079 26075 26013 26124 26126
spec 25706 25073 25707
subst 26074 26076 26014 26127 26128
refl 26070
law 26130
subst 26073 26069 26014 26129 26131
spec 25706 25074 25707
subst 26068 26070 26015 26132 26133
refl 26064
law 26135
subst 26067 26063 26015 26134 26136
spec 25706 25075 25707
subst 26062 26064 26016 26137 26138
refl 26058
law 26140
subst 26061 26057 26016 26139 26141
spec 25749 25076 25755
subst 26012 26058 26017 26142 26143
subst 26012 26017 25966 26056 26144
refl 26008
law 26146
subst 26011 26007 25966 26145 26147
spec 25764 25076 25765
subst 25962 26008 25967 26148 26149
subst 25962 25967 25916 26006 26150
refl 25958
law 26152
subst 25961 25957 25916 26151 26153
spec 25774 25076 25775
subst 25912 25958 25917 26154 26155
subst 25912 25917 25866 25956 26156
refl 25908
law 26158
subst 25911 25907 25866 26157 26159
spec 25784 25076 25785
subst 25862 25908 25867 26160 26161
subst 25862 25867 25099 25906 26162
refl 25858
law 26164
subst 25861 25857 25099 26163 26165
spec 25794 25076 25795
subst 25856 25858 25100 26166 26167
refl 25852
law 26169
subst 25855 25851 25100 26168 26170
spec 25803 25076 25804
subst 25850 25852 25101 26171 26172
refl 25846
law 26174
subst 25849 25845 25101 26173 26175
spec 25812 25076 25813
subst 25844 25846 25102 26176 26177
refl 25840
law 26179
subst 25843 25839 25102 26178 26180
spec 25821 25076 25822
subst 25838 25840 25103 26181 26182
+ 25825 25825
+ 25828 25828
= 26185 1
+ 25076 25825
+ 25085 25828
= 26188 25819
= 25828 1
* 51 25075
+ 10097 26191
* 51 25084
+ 10100 26193
= 26194 1
+ 1939 26191
+ 2910 26193
= 26197 10106
= 26193 1
* 51 25074
+ 10097 26200
* 51 25083
+ 10100 26202
= 26203 1
+ 1939 26200
+ 2910 26202
= 26206 10106
= 26202 1
* 51 25073
+ 10097 26209
* 51 25082
+ 10100 26211
= 26212 1
+ 1939 26209
+ 2910 26211
= 26215 10106
= 26211 1
* 51 25072
+ 10097 26218
* 51 25081
+ 10100 26220
= 26221 1
+ 1939 26218
+ 2910 26220
= 26224 10106
= 26220 1
* 51 1809
* 51 25071
+ 26227 26228
* 51 15520
* 51 25080
+ 26230 26231
= 26232 1
+ 1809 26228
+ 15520 26231
= 26235 25208
= 26231 1
* 51 25070
+ 26227 26238
* 51 25079
+ 26230 26240
= 26241 1
+ 1809 26238
+ 15520 26240
= 26244 25208
= 26240 1
* 51 25069
+ 26227 26247
* 51 25078
+ 26230 26249
= 26250 1
+ 1809 26247
+ 15520 26249
= 26253 25208
= 26249 1
+ 26227 10100
* 51 2930
+ 26230 26257
= 26258 1
+ 1809 10100
+ 15520 26257
= 26261 25208
spec 56 2910 3618
refl 26260
law 26264
subst 26262 10100 2910 26263 26265
+ 1 26257
= 26258 26267
spec 56 1809 3618
refl 26256
law 26270
subst 26268 26227 1809 26269 26271
subst 26259 26260 25069 26266 26272
* 51 25208
+ 26230 55
= 26274 26275
spec 13085 1809 13086
spec 26276 2910 26277
subst 26255 26256 25069 26273 26278
refl 26252
law 26280
subst 26254 26247 25069 26279 26281
+ 1 26249
= 26250 26283
refl 26248
law 26285
subst 26284 26227 1809 26269 26286
subst 26251 26252 25070 26282 26287
spec 26276 25069 26277
subst 26246 26248 25070 26288 26289
refl 26243
law 26291
subst 26245 26238 25070 26290 26292
+ 1 26240
= 26241 26294
refl 26239
law 26296
subst 26295 26227 1809 26269 26297
subst 26242 26243 25071 26293 26298
spec 26276 25070 26277
subst 26237 26239 25071 26299 26300
refl 26234
law 26302
subst 26236 26228 25071 26301 26303
+ 1 26231
= 26232 26305
refl 26229
law 26307
subst 26306 26227 1809 26269 26308
subst 26233 26234 25072 26304 26309
spec 26276 25071 26277
subst 26226 26229 25072 26310 26311
refl 26223
law 26313
subst 26225 26218 25072 26312 26314
+ 1 26220
= 26221 26316
refl 26219
law 26318
subst 26317 10097 1939 10115 26319
subst 26222 26223 25073 26315 26320
* 51 10106
+ 10100 55
= 26322 26323
spec 13085 1939 13086
spec 26324 25072 26325
subst 26217 26219 25073 26321 26326
refl 26214
law 26328
subst 26216 26209 25073 26327 26329
+ 1 26211
= 26212 26331
refl 26210
law 26333
subst 26332 10097 1939 10115 26334
subst 26213 26214 25074 26330 26335
spec 26324 25073 26325
subst 26208 26210 25074 26336 26337
refl 26205
law 26339
subst 26207 26200 25074 26338 26340
+ 1 26202
= 26203 26342
refl 26201
law 26344
subst 26343 10097 1939 10115 26345
subst 26204 26205 25075 26341 26346
spec 26324 25074 26325
subst 26199 26201 25075 26347 26348
refl 26196
law 26350
subst 26198 26191 25075 26349 26351
+ 1 26193
= 26194 26353
refl 26192
law 26355
subst 26354 10097 1939 10115 26356
subst 26195 26196 25076 26352 26357
spec 26324 25075 26325
subst 26190 26192 25076 26358 26359
refl 26187
law 26361
subst 26189 25825 25076 26360 26362
+ 1 25828
= 26185 26364
refl 26184
law 26366
subst 26365 25825 25076 26360 26367
subst 26186 26187 25836 26363 26368
spec 6932 25076 6939
subst 25835 26184 25836 26369 26370
subst 25835 25836 25103 26183 26371
refl 25832
law 26373
subst 25834 25826 25103 26372 26374
+ 1 25829
= 25830 26376
refl 25827
law 26378
subst 26377 25825 25076 26360 26379
subst 25831 25832 25104 26375 26380
spec 7006 25076 7007
subst 25087 25827 25104 26381 26382
subst 25087 25104 24971 25824 26383
* 6975 24874
* 6975 24942
= 26386 7004
= 24942 1
+ 17 1554
* 26389 26389
+ 127 142
+ 127 26391
* 26392 26392
= 26393 1
+ 1939 1809
+ 1939 26395
+ 1939 25071
+ 1939 26397
+ 26396 26398
+ 2910 15520
+ 2910 26400
+ 2910 25080
+ 2910 26402
+ 26401 26403
= 26404 1
+ 26395 26398
+ 1939 26406
+ 26400 26403
+ 2910 26408
= 26409 10106
= 26408 1
+ 1809 26398
+ 1939 26412
+ 15520 26403
+ 2910 26414
= 26415 10106
= 26414 1
+ 1809 26397
+ 1939 26418
+ 15520 26402
+ 2910 26420
= 26421 10106
spec 25210 25071 25217
refl 26419
law 26424
subst 26422 26418 25073 26423 26425
spec 25210 26397 25217
subst 26417 26419 25074 26426 26427
refl 26413
law 26429
subst 26416 26412 25074 26428 26430
+ 26400 1
= 26432 25209
spec 25048 1809 25049
spec 26433 26398 26434
subst 26411 26413 25075 26431 26435
refl 26407
law 26437
subst 26410 26406 25075 26436 26438
+ 26401 1
+ 2910 26432
= 26440 26441
spec 25048 26395 25049
spec 26442 26398 26443
subst 26405 26407 25076 26439 26444
* 17 26389
* 1554 26389
+ 26446 26447
* 127 26392
* 26391 26392
+ 26449 26450
= 26451 1
+ 26396 26447
+ 26401 26450
= 26454 26440
= 26450 1
+ 26396 25070
+ 26401 25079
= 26458 1
+ 26395 25070
+ 1939 26460
+ 26400 25079
+ 2910 26462
= 26463 10106
spec 26433 25070 26434
refl 26461
law 26466
subst 26464 26460 26397 26465 26467
spec 26442 25070 26443
subst 26459 26461 26398 26468 26469
* 127 26389
+ 26446 26471
* 142 26392
+ 26449 26473
= 26474 1
+ 26396 26471
+ 26401 26473
= 26477 26440
= 26473 1
* 127 1554
+ 564 26480
* 142 26391
+ 618 26482
= 26483 1
+ 1809 26480
+ 15520 26482
= 26486 25208
= 26482 1
+ 564 2910
+ 618 2930
+ 1 2930
= 26490 26491
* 1 142
= 537 26493
spec 66 127 3618
spec 26494 17 26495
refl 26489
law 26497
subst 26492 564 1809 26496 26498
* 142 128
+ 618 537
= 26500 26501
spec 16419 17 16420
spec 26502 127 26503
subst 26488 26489 25069 26499 26504
refl 26485
law 26506
subst 26487 26480 25069 26505 26507
+ 1 26482
= 26483 26509
refl 26481
law 26511
subst 26510 564 1809 26496 26512
subst 26484 26485 25070 26508 26513
spec 26502 1554 26503
subst 26479 26481 25070 26514 26515
refl 26476
law 26517
subst 26478 26471 25070 26516 26518
+ 1 26473
= 26474 26520
= 26449 1
* 17 1554
+ 1939 26523
* 127 26391
+ 2910 26525
= 26526 10106
* 127 128
+ 2910 489
= 26528 26529
* 142 8
+ 535 537
= 26531 26532
all 26533
spec 74 17 3618
spec 26534 17 26535
spec 26530 127 26536
refl 26524
law 26538
subst 26527 26523 26395 26537 26539
spec 26530 1554 26536
subst 26522 26524 26396 26540 26541
refl 26472
law 26543
subst 26521 26446 26396 26542 26544
subst 26475 26476 26457 26519 26545
* 26391 1
+ 489 537
= 26547 26548
+ 142 5
* 26550 1
+ 537 59
= 26551 26552
all 26553
spec 80 17 3618
spec 26554 127 26555
spec 26549 26389 26556
subst 26456 26472 26457 26546 26557
subst 26456 26457 26398 26470 26558
refl 26453
law 26560
subst 26455 26447 26398 26559 26561
+ 1 26450
= 26451 26563
refl 26448
law 26565
subst 26564 26446 26396 26542 26566
subst 26452 26453 26399 26562 26567
* 26392 1
+ 489 26547
= 26569 26570
spec 26554 1554 26555
spec 26571 26389 26572
subst 26394 26448 26399 26568 26573
subst 26394 26399 25076 26445 26574
* 26389 2231
* 26392 18870
= 26577 26569
= 18870 1
+ 17 17
+ 127 26580
+ 142 16389
= 26582 1
+ 17 1586
+ 142 127
+ 127 26585
= 26586 128
+ 1 142
= 143 26588
spec 15 127 3618
spec 26589 17 26590
refl 26584
law 26592
subst 26587 1586 1554 26591 26593
+ 142 128
+ 127 143
= 26595 26596
+ 285 8
+ 5 10401
= 26598 26599
all 26600
spec 34 127 3618
spec 26601 17 26602
spec 26597 17 26603
subst 26583 26584 26389 26594 26604
= 18870 143
= 2218 1
* 6908 127
= 26608 1
+ 255 255
= 26610 1
+ 127 255
= 26612 128
spec 56 17 3618
refl 10773
law 26615
subst 26613 10769 17 26614 26616
+ 1 255
= 26610 26618
refl 10770
law 26620
subst 26619 10769 17 26614 26621
subst 26611 10773 26580 26617 26622
spec 6932 17 6939
subst 26609 10770 26580 26623 26624
= 2218 2609
refl 2230
law 26627
subst 26626 253 6908 6959 26628
subst 26607 10766 26580 26625 26629
refl 2231
law 26631
subst 26606 2230 26580 26630 26632
subst 26579 26581 26389 26605 26633
refl 26576
law 26635
subst 26578 2231 26389 26634 26636
* 1 18870
= 24942 26638
refl 24874
law 26640
subst 26639 2231 26389 26634 26641
subst 26388 26576 26390 26637 26642
subst 26388 26390 25076 26575 26643
refl 26385
law 26645
subst 26387 24874 25076 26644 26646
* 1 24942
= 24943 26648
refl 24875
law 26650
subst 26649 374 6975 7091 26651
subst 25068 26385 25077 26647 26652
subst 25068 25077 24971 26384 26653
refl 24876
law 26655
subst 25067 24875 24971 26654 26656
refl 25064
law 26658
subst 25066 24876 24980 26657 26659
+ 1 24976
= 24977 26661
refl 24941
law 26663
subst 26662 2983 10091 10143 26664
subst 24979 25064 24981 26660 26665
subst 24979 24981 24975 25063 26666
subst 24978 24941 24975 26667 26664
+ 51 10091
+ 24971 26669
+ 51 24947
+ 25007 26671
= 26672 1
+ 24970 26669
+ 1939 26674
+ 25006 26671
+ 2910 26676
= 26677 10106
= 26676 1
+ 24969 26669
+ 1939 26680
+ 25005 26671
+ 2910 26682
= 26683 10106
= 26682 1
+ 24968 26669
+ 1939 26686
+ 25004 26671
+ 2910 26688
= 26689 10106
= 26688 1
+ 51 24970
+ 1939 26692
spec 25015 24970 25022
+ 24967 26669
+ 1939 26695
+ 25003 26671
+ 2910 26697
= 26698 10106
= 26697 1
+ 51 24969
+ 1939 26701
spec 25015 24969 25022
+ 24966 26669
+ 1939 26704
+ 25002 26671
+ 2910 26706
= 26707 10106
= 26706 1
+ 51 24968
+ 1939 26710
spec 25015 24968 25022
+ 24965 26669
+ 1939 26713
+ 25001 26671
+ 2910 26715
= 26716 10106
= 26715 1
+ 51 24967
+ 1939 26719
spec 25015 24967 25022
+ 24964 26669
+ 1939 26722
+ 25000 26671
+ 2910 26724
= 26725 10106
= 26724 1
+ 51 24966
+ 1939 26728
spec 25015 24966 25022
+ 24963 26669
+ 1939 26731
+ 24999 26671
+ 2910 26733
= 26734 10106
= 26733 1
+ 51 24965
+ 1939 26737
spec 25015 24965 25022
+ 24962 26669
+ 1939 26740
+ 24998 26671
+ 2910 26742
= 26743 10106
= 26742 1
+ 51 24964
+ 1939 26746
spec 25015 24964 25022
+ 24961 26669
+ 1939 26749
+ 24997 26671
+ 2910 26751
= 26752 10106
= 26751 1
+ 51 24963
+ 1939 26755
spec 25015 24963 25022
+ 24960 26669
+ 1939 26758
+ 24996 26671
+ 2910 26760
= 26761 10106
= 26760 1
+ 51 24962
+ 1939 26764
spec 25015 24962 25022
+ 24959 26669
+ 1939 26767
+ 24995 26671
+ 2910 26769
= 26770 10106
= 26769 1
+ 51 25149
+ 1809 26773
+ 51 25158
+ 15520 26775
= 26776 1
+ 51 25190
+ 51 25192
= 26779 246
refl 26778
law 26781
subst 26780 25190 24962 25228 26782
+ 15520 246
+ 51 25208
= 26784 26785
spec 25215 51 25216
spec 26786 25149 26787
subst 26777 26778 26764 26783 26788
+ 24958 26669
+ 1809 26790
+ 24994 26671
+ 15520 26792
= 26793 25208
= 26792 1
+ 51 25262
+ 1809 26796
+ 51 25271
+ 15520 26798
= 26799 1
+ 51 25303
+ 51 25305
= 26802 246
refl 26801
law 26804
subst 26803 25303 25149 25330 26805
spec 26786 25262 26787
subst 26800 26801 26773 26806 26807
+ 24957 26669
+ 1809 26809
+ 24993 26671
+ 15520 26811
= 26812 25208
= 26811 1
+ 51 25364
+ 1809 26815
+ 51 25373
+ 15520 26817
= 26818 1
+ 51 25405
+ 51 25407
= 26821 246
refl 26820
law 26823
subst 26822 25405 25262 25432 26824
spec 26786 25364 26787
subst 26819 26820 26796 26825 26826
+ 24956 26669
+ 1809 26828
+ 24992 26671
+ 15520 26830
= 26831 25208
= 26830 1
+ 51 25466
+ 1809 26834
+ 51 25475
+ 15520 26836
= 26837 1
+ 51 25507
+ 51 25509
= 26840 246
refl 26839
law 26842
subst 26841 25507 25364 25534 26843
spec 26786 25466 26787
subst 26838 26839 26815 26844 26845
+ 24955 26669
+ 1809 26847
+ 24991 26671
+ 15520 26849
= 26850 25208
= 26849 1
+ 1939 24954
+ 1939 26853
+ 1939 26854
+ 51 26855
+ 1809 26856
+ 2910 24990
+ 2910 26858
+ 2910 26859
+ 51 26860
+ 15520 26861
= 26862 1
+ 1809 26855
+ 51 26864
+ 15520 26860
+ 51 26866
= 26867 246
= 26866 1
+ 1809 26854
+ 1939 26870
+ 15520 26859
+ 2910 26872
= 26873 10106
= 26872 1
+ 1809 26853
+ 1939 26876
+ 15520 26858
+ 2910 26878
= 26879 10106
spec 25210 24954 25217
refl 26877
law 26882
subst 26880 26876 25464 26881 26883
spec 25210 26853 25217
subst 26875 26877 25465 26884 26885
refl 26871
law 26887
subst 26874 26870 25465 26886 26888
spec 25210 26854 25217
subst 26869 26871 25466 26889 26890
refl 26865
law 26892
subst 26868 26864 25466 26891 26893
spec 26786 26855 26787
subst 26863 26865 26834 26894 26895
+ 24954 26669
+ 1809 26897
+ 24990 26671
+ 15520 26899
= 26900 25208
= 26899 1
+ 1939 24953
+ 1939 26903
+ 1939 26904
+ 51 26905
+ 1809 26906
+ 2910 24989
+ 2910 26908
+ 2910 26909
+ 51 26910
+ 15520 26911
= 26912 1
+ 1809 26905
+ 51 26914
+ 15520 26910
+ 51 26916
= 26917 246
= 26916 1
+ 1809 26904
+ 1939 26920
+ 15520 26909
+ 2910 26922
= 26923 10106
= 26922 1
+ 1809 26903
+ 1939 26926
+ 15520 26908
+ 2910 26928
= 26929 10106
spec 25210 24953 25217
refl 26927
law 26932
subst 26930 26926 26853 26931 26933
spec 25210 26903 25217
subst 26925 26927 26854 26934 26935
refl 26921
law 26937
subst 26924 26920 26854 26936 26938
spec 25210 26904 25217
subst 26919 26921 26855 26939 26940
refl 26915
law 26942
subst 26918 26914 26855 26941 26943
spec 26786 26905 26787
subst 26913 26915 26856 26944 26945
+ 24953 26669
+ 1809 26947
+ 24989 26671
+ 15520 26949
= 26950 25208
= 26949 1
+ 1939 24952
+ 1939 26953
+ 1939 26954
+ 51 26955
+ 1809 26956
+ 2910 24988
+ 2910 26958
+ 2910 26959
+ 51 26960
+ 15520 26961
= 26962 1
+ 1809 26955
+ 51 26964
+ 15520 26960
+ 51 26966
= 26967 246
= 26966 1
+ 1809 26954
+ 1939 26970
+ 15520 26959
+ 2910 26972
= 26973 10106
= 26972 1
+ 1809 26953
+ 1939 26976
+ 15520 26958
+ 2910 26978
= 26979 10106
spec 25210 24952 25217
refl 26977
law 26982
subst 26980 26976 26903 26981 26983
spec 25210 26953 25217
subst 26975 26977 26904 26984 26985
refl 26971
law 26987
subst 26974 26970 26904 26986 26988
spec 25210 26954 25217
subst 26969 26971 26905 26989 26990
refl 26965
law 26992
subst 26968 26964 26905 26991 26993
spec 26786 26955 26787
subst 26963 26965 26906 26994 26995
+ 24952 26669
+ 1809 26997
+ 24988 26671
+ 15520 26999
= 27000 25208
= 26999 1
+ 1939 24951
+ 1939 27003
+ 1939 27004
+ 51 27005
+ 1809 27006
+ 2910 24987
+ 2910 27008
+ 2910 27009
+ 51 27010
+ 15520 27011
= 27012 1
+ 1809 27005
+ 51 27014
+ 15520 27010
+ 51 27016
= 27017 246
= 27016 1
+ 1809 27004
+ 1939 27020
+ 15520 27009
+ 2910 27022
= 27023 10106
= 27022 1
+ 1809 27003
+ 1939 27026
+ 15520 27008
+ 2910 27028
= 27029 10106
spec 25210 24951 25217
refl 27027
law 27032
subst 27030 27026 26953 27031 27033
spec 25210 27003 25217
subst 27025 27027 26954 27034 27035
refl 27021
law 27037
subst 27024 27020 26954 27036 27038
spec 25210 27004 25217
subst 27019 27021 26955 27039 27040
refl 27015
law 27042
subst 27018 27014 26955 27041 27043
spec 26786 27005 26787
subst 27013 27015 26956 27044 27045
+ 24951 26669
+ 1809 27047
+ 24987 26671
+ 15520 27049
= 27050 25208
= 27049 1
+ 1939 24950
+ 1939 27053
+ 1939 27054
+ 51 27055
+ 1809 27056
+ 2910 24986
+ 2910 27058
+ 2910 27059
+ 51 27060
+ 15520 27061
= 27062 1
+ 1809 27055
+ 51 27064
+ 15520 27060
+ 51 27066
= 27067 246
= 27066 1
+ 1809 27054
+ 1939 27070
+ 15520 27059
+ 2910 27072
= 27073 10106
= 27072 1
+ 1809 27053
+ 1939 27076
+ 15520 27058
+ 2910 27078
= 27079 10106
spec 25210 24950 25217
refl 27077
law 27082
subst 27080 27076 27003 27081 27083
spec 25210 27053 25217
subst 27075 27077 27004 27084 27085
refl 27071
law 27087
subst 27074 27070 27004 27086 27088
spec 25210 27054 25217
subst 27069 27071 27005 27089 27090
refl 27065
law 27092
subst 27068 27064 27005 27091 27093
spec 26786 27055 26787
subst 27063 27065 27006 27094 27095
+ 24950 26669
+ 1809 27097
+ 24986 26671
+ 15520 27099
= 27100 25208
= 27099 1
+ 1939 24949
+ 1939 27103
+ 1939 27104
+ 51 27105
+ 1809 27106
+ 2910 24985
+ 2910 27108
+ 2910 27109
+ 51 27110
+ 15520 27111
= 27112 1
+ 1809 27105
+ 51 27114
+ 15520 27110
+ 51 27116
= 27117 246
= 27116 1
+ 1809 27104
+ 1939 27120
+ 15520 27109
+ 2910 27122
= 27123 10106
= 27122 1
+ 1809 27103
+ 1939 27126
+ 15520 27108
+ 2910 27128
= 27129 10106
spec 25210 24949 25217
refl 27127
law 27132
subst 27130 27126 27053 27131 27133
spec 25210 27103 25217
subst 27125 27127 27054 27134 27135
refl 27121
law 27137
subst 27124 27120 27054 27136 27138
spec 25210 27104 25217
subst 27119 27121 27055 27139 27140
refl 27115
law 27142
subst 27118 27114 27055 27141 27143
spec 26786 27105 26787
subst 27113 27115 27056 27144 27145
+ 24949 26669
+ 1809 27147
+ 24985 26671
+ 15520 27149
= 27150 25208
= 27149 1
+ 1939 24948
+ 1939 27153
+ 1939 27154
+ 51 27155
+ 1809 27156
+ 2910 24984
+ 2910 27158
+ 2910 27159
+ 51 27160
+ 15520 27161
= 27162 1
+ 1809 27155
+ 51 27164
+ 15520 27160
+ 51 27166
= 27167 246
= 27166 1
+ 1809 27154
+ 1939 27170
+ 15520 27159
+ 2910 27172
= 27173 10106
= 27172 1
+ 1809 27153
+ 1939 27176
+ 15520 27158
+ 2910 27178
= 27179 10106
spec 25210 24948 25217
refl 27177
law 27182
subst 27180 27176 27103 27181 27183
spec 25210 27153 25217
subst 27175 27177 27104 27184 27185
refl 27171
law 27187
subst 27174 27170 27104 27186 27188
spec 25210 27154 25217
subst 27169 27171 27105 27189 27190
refl 27165
law 27192
subst 27168 27164 27105 27191 27193
spec 26786 27155 26787
subst 27163 27165 27106 27194 27195
+ 24948 26669
+ 1809 27197
+ 24984 26671
+ 15520 27199
= 27200 25208
= 27199 1
+ 1939 24947
+ 1939 27203
+ 1939 27204
+ 51 27205
+ 1809 27206
+ 2910 24983
+ 2910 27208
+ 2910 27209
+ 51 27210
+ 15520 27211
= 27212 1
+ 1809 27205
+ 51 27214
+ 15520 27210
+ 51 27216
= 27217 246
= 27216 1
+ 1809 27204
+ 1939 27220
+ 15520 27209
+ 2910 27222
= 27223 10106
= 27222 1
+ 1809 27203
+ 1939 27226
+ 15520 27208
+ 2910 27228
= 27229 10106
spec 25210 24947 25217
refl 27227
law 27232
subst 27230 27226 27153 27231 27233
spec 25210 27203 25217
subst 27225 27227 27154 27234 27235
refl 27221
law 27237
subst 27224 27220 27154 27236 27238
spec 25210 27204 25217
subst 27219 27221 27155 27239 27240
refl 27215
law 27242
subst 27218 27214 27155 27241 27243
spec 26786 27205 26787
subst 27213 27215 27156 27244 27245
+ 24947 26669
+ 1809 27247
+ 24983 26671
+ 15520 27249
= 27250 25208
= 27249 1
+ 1939 24946
+ 1939 27253
+ 1939 27254
+ 51 27255
+ 2910 27256
+ 2910 24982
+ 2910 27258
+ 2910 27259
+ 51 27260
+ 2930 27261
= 27262 1
+ 2910 27255
+ 51 27264
+ 2930 27260
+ 51 27266
= 27267 246
= 27266 1
+ 2910 27254
+ 1939 27270
+ 2930 27259
+ 2910 27272
= 27273 10106
= 27272 1
+ 2910 27253
+ 1939 27276
+ 2930 27258
+ 2910 27278
= 27279 10106
spec 25706 24946 25707
refl 27277
law 27282
subst 27280 27276 27203 27281 27283
spec 25706 27253 25707
subst 27275 27277 27204 27284 27285
refl 27271
law 27287
subst 27274 27270 27204 27286 27288
spec 25706 27254 25707
subst 27269 27271 27205 27289 27290
refl 27265
law 27292
subst 27268 27264 27205 27291 27293
+ 2930 246
+ 51 25017
= 27295 27296
spec 25662 51 25663
spec 27297 27255 27298
subst 27263 27265 27206 27294 27299
+ 24946 26669
+ 2910 27301
+ 24982 26671
+ 2930 27303
= 27304 25017
= 27303 1
+ 1939 2910
+ 1939 27307
+ 1939 27308
+ 51 27309
+ 2910 27310
+ 2910 2930
+ 2910 27312
+ 2910 27313
+ 51 27314
+ 2930 27315
= 27316 1
+ 2910 27309
+ 51 27318
+ 2930 27314
+ 51 27320
= 27321 246
= 27320 1
+ 2910 27308
+ 1939 27324
+ 2930 27313
+ 2910 27326
= 27327 10106
= 27326 1
+ 2910 27307
+ 1939 27330
+ 2930 27312
+ 2910 27332
= 27333 10106
spec 25706 2910 25707
refl 27331
law 27336
subst 27334 27330 27253 27335 27337
spec 25706 27307 25707
subst 27329 27331 27254 27338 27339
refl 27325
law 27341
subst 27328 27324 27254 27340 27342
spec 25706 27308 25707
subst 27323 27325 27255 27343 27344
refl 27319
law 27346
subst 27322 27318 27255 27345 27347
spec 27297 27309 27298
subst 27317 27319 27256 27348 27349
+ 2910 26669
+ 2910 27351
+ 2930 26671
+ 2930 27353
= 27354 25017
= 27353 1
+ 2910 10091
+ 51 27357
+ 2930 24947
+ 51 27359
= 27360 246
= 27359 1
+ 2910 10090
+ 1939 27363
+ 2930 24946
+ 2910 27365
= 27366 10106
= 27365 1
+ 2910 1939
+ 1939 27369
+ 2930 2910
+ 2910 27371
= 27372 10106
= 25017 26491
spec 15 2910 3618
spec 27374 1939 27375
refl 27370
law 27377
subst 27373 27369 27307 27376 27378
spec 25706 1939 25707
subst 27368 27370 27308 27379 27380
refl 27364
law 27382
subst 27367 27363 27308 27381 27383
spec 25706 10090 25707
subst 27362 27364 27309 27384 27385
refl 27358
law 27387
subst 27361 27357 27309 27386 27388
spec 27297 10091 27298
subst 27356 27358 27310 27389 27390
refl 27352
law 27392
subst 27355 27351 27310 27391 27393
+ 24982 1
+ 2930 25017
= 27395 27396
+ 2928 5
+ 27398 1
= 27399 25658
all 27400
spec 23 2910 3618
spec 27401 2910 27402
spec 27397 26669 27403
subst 27306 27352 27311 27394 27404
subst 27306 27311 27256 27350 27405
refl 27302
law 27407
subst 27305 27301 27256 27406 27408
+ 24983 1
+ 2930 27395
= 27410 27411
spec 27401 24946 27402
spec 27412 26669 27413
subst 27252 27302 27257 27409 27414
subst 27252 27257 27206 27300 27415
refl 27248
law 27417
subst 27251 27247 27206 27416 27418
+ 24984 1
+ 15520 27410
= 27420 27421
spec 25753 24947 25754
spec 27422 26669 27423
subst 27202 27248 27207 27419 27424
subst 27202 27207 27156 27246 27425
refl 27198
law 27427
subst 27201 27197 27156 27426 27428
+ 24985 1
+ 15520 27420
= 27430 27431
spec 25753 24948 25754
spec 27432 26669 27433
subst 27152 27198 27157 27429 27434
subst 27152 27157 27106 27196 27435
refl 27148
law 27437
subst 27151 27147 27106 27436 27438
+ 24986 1
+ 15520 27430
= 27440 27441
spec 25753 24949 25754
spec 27442 26669 27443
subst 27102 27148 27107 27439 27444
subst 27102 27107 27056 27146 27445
refl 27098
law 27447
subst 27101 27097 27056 27446 27448
+ 24987 1
+ 15520 27440
= 27450 27451
spec 25753 24950 25754
spec 27452 26669 27453
subst 27052 27098 27057 27449 27454
subst 27052 27057 27006 27096 27455
refl 27048
law 27457
subst 27051 27047 27006 27456 27458
+ 24988 1
+ 15520 27450
= 27460 27461
spec 25753 24951 25754
spec 27462 26669 27463
subst 27002 27048 27007 27459 27464
subst 27002 27007 26956 27046 27465
refl 26998
law 27467
subst 27001 26997 26956 27466 27468
+ 24989 1
+ 15520 27460
= 27470 27471
spec 25753 24952 25754
spec 27472 26669 27473
subst 26952 26998 26957 27469 27474
subst 26952 26957 26906 26996 27475
refl 26948
law 27477
subst 26951 26947 26906 27476 27478
+ 24990 1
+ 15520 27470
= 27480 27481
spec 25753 24953 25754
spec 27482 26669 27483
subst 26902 26948 26907 27479 27484
subst 26902 26907 26856 26946 27485
refl 26898
law 27487
subst 26901 26897 26856 27486 27488
+ 24991 1
+ 15520 27480
= 27490 27491
spec 25753 24954 25754
spec 27492 26669 27493
subst 26852 26898 26857 27489 27494
subst 26852 26857 26834 26896 27495
refl 26848
law 27497
subst 26851 26847 26834 27496 27498
+ 24992 1
+ 15520 27490
= 27500 27501
spec 25753 24955 25754
spec 27502 26669 27503
subst 26833 26848 26835 27499 27504
subst 26833 26835 26815 26846 27505
refl 26829
law 27507
subst 26832 26828 26815 27506 27508
+ 24993 1
+ 15520 27500
= 27510 27511
spec 25753 24956 25754
spec 27512 26669 27513
subst 26814 26829 26816 27509 27514
subst 26814 26816 26796 26827 27515
refl 26810
law 27517
subst 26813 26809 26796 27516 27518
+ 24994 1
+ 15520 27510
= 27520 27521
spec 25753 24957 25754
spec 27522 26669 27523
subst 26795 26810 26797 27519 27524
subst 26795 26797 26773 26808 27525
refl 26791
law 27527
subst 26794 26790 26773 27526 27528
+ 24995 1
+ 15520 27520
= 27530 27531
spec 25753 24958 25754
spec 27532 26669 27533
subst 26772 26791 26774 27529 27534
subst 26772 26774 26764 26789 27535
refl 26768
law 27537
subst 26771 26767 26764 27536 27538
+ 24996 1
+ 2910 27530
= 27540 27541
spec 25048 24959 25049
spec 27542 26669 27543
subst 26763 26768 26765 27539 27544
subst 26763 26765 26755 26766 27545
refl 26759
law 27547
subst 26762 26758 26755 27546 27548
+ 24997 1
+ 2910 27540
= 27550 27551
spec 25048 24960 25049
spec 27552 26669 27553
subst 26754 26759 26756 27549 27554
subst 26754 26756 26746 26757 27555
refl 26750
law 27557
subst 26753 26749 26746 27556 27558
+ 24998 1
+ 2910 27550
= 27560 27561
spec 25048 24961 25049
spec 27562 26669 27563
subst 26745 26750 26747 27559 27564
subst 26745 26747 26737 26748 27565
refl 26741
law 27567
subst 26744 26740 26737 27566 27568
+ 24999 1
+ 2910 27560
= 27570 27571
spec 25048 24962 25049
spec 27572 26669 27573
subst 26736 26741 26738 27569 27574
subst 26736 26738 26728 26739 27575
refl 26732
law 27577
subst 26735 26731 26728 27576 27578
+ 25000 1
+ 2910 27570
= 27580 27581
spec 25048 24963 25049
spec 27582 26669 27583
subst 26727 26732 26729 27579 27584
subst 26727 26729 26719 26730 27585
refl 26723
law 27587
subst 26726 26722 26719 27586 27588
+ 25001 1
+ 2910 27580
= 27590 27591
spec 25048 24964 25049
spec 27592 26669 27593
subst 26718 26723 26720 27589 27594
subst 26718 26720 26710 26721 27595
refl 26714
law 27597
subst 26717 26713 26710 27596 27598
+ 25002 1
+ 2910 27590
= 27600 27601
spec 25048 24965 25049
spec 27602 26669 27603
subst 26709 26714 26711 27599 27604
subst 26709 26711 26701 26712 27605
refl 26705
law 27607
subst 26708 26704 26701 27606 27608
+ 25003 1
+ 2910 27600
= 27610 27611
spec 25048 24966 25049
spec 27612 26669 27613
subst 26700 26705 26702 27609 27614
subst 26700 26702 26692 26703 27615
refl 26696
law 27617
subst 26699 26695 26692 27616 27618
+ 25004 1
+ 2910 27610
= 27620 27621
spec 25048 24967 25049
spec 27622 26669 27623
subst 26691 26696 26693 27619 27624
subst 26691 26693 24980 26694 27625
refl 26687
law 27627
subst 26690 26686 24980 27626 27628
+ 25005 1
+ 2910 27620
= 27630 27631
spec 25048 24968 25049
spec 27632 26669 27633
subst 26685 26687 25033 27629 27634
subst 26685 25033 25030 25038 27635
refl 26681
law 27637
subst 26684 26680 25030 27636 27638
+ 25006 1
+ 2910 27630
= 27640 27641
spec 25048 24969 25049
spec 27642 26669 27643
subst 26679 26681 25031 27639 27644
subst 26679 25031 25011 25032 27645
refl 26675
law 27647
subst 26678 26674 25011 27646 27648
+ 25007 1
+ 2910 27640
= 27650 27651
spec 25048 24970 25049
spec 27652 26669 27653
subst 26673 26675 25012 27649 27654
subst 26673 25012 24975 25023 27655
+ 24971 2984
+ 25007 15501
= 27658 27650
= 15501 246
subst 27660 2983 10091 10143 10299
refl 27657
law 27662
subst 27659 2984 26669 27661 27663
+ 1 15501
= 24944 27665
refl 24940
law 27667
subst 27666 24875 24971 26654 27668
subst 24945 27657 26670 27664 27669
subst 24945 26670 24975 27656 27670
subst 24945 24975 24941 26668 27671
+ 24835 10249
+ 27673 1295
= 24784 27674
imp 27675 89
all 27676
imp 27677 89
imp 27678 89
all 27679
imp 27680 89
+ 24875 2910
+ 2983 24651
+ 24943 2930
= 27684 1
+ 2910 24947
+ 1809 27686
+ 1809 27687
+ 1809 27688
+ 1809 27689
+ 1809 27690
+ 1809 27691
+ 1809 27692
+ 1809 27693
+ 1809 27694
+ 1809 27695
+ 1809 27696
+ 1809 27697
+ 1939 27698
+ 1939 27699
+ 1939 27700
+ 1939 27701
+ 1939 27702
+ 1939 27703
+ 1939 27704
+ 1939 27705
+ 1939 27706
+ 1939 27707
+ 1939 27708
+ 1939 27709
* 18861 18861
+ 10087 27711
= 1 27712
= 27712 1
+ 10091 27707
+ 2930 24983
+ 15520 27716
+ 15520 27717
+ 15520 27718
+ 15520 27719
+ 15520 27720
+ 15520 27721
+ 15520 27722
+ 15520 27723
+ 15520 27724
+ 15520 27725
+ 15520 27726
+ 15520 27727
+ 2910 27728
+ 2910 27729
+ 2910 27730
+ 2910 27731
+ 2910 27732
+ 2910 27733
+ 2910 27734
+ 2910 27735
+ 2910 27736
+ 24947 27737
= 27738 1
+ 10090 27707
+ 1939 27740
+ 24946 27737
+ 2910 27742
= 27743 10106
spec 25044 27707 25050
refl 27741
law 27746
subst 27744 27740 27709 27745 27747
spec 25059 27707 25060
subst 27739 27741 27710 27748 27749
+ 10091 24651
+ 24947 27711
= 27752 25057
= 27711 1
+ 17 16389
+ 17 27755
+ 17 27756
* 27757 27757
+ 142 142
+ 127 27759
+ 127 27760
+ 127 27761
* 27762 27762
= 27763 1
+ 1809 1809
+ 1939 27765
+ 1939 27766
+ 1939 27767
+ 1939 27696
+ 1939 27769
+ 1939 27770
+ 1939 27771
+ 1939 27772
+ 1939 27773
+ 27768 27774
+ 15520 15520
+ 2910 27776
+ 2910 27777
+ 2910 27778
+ 2910 27726
+ 2910 27780
+ 2910 27781
+ 2910 27782
+ 2910 27783
+ 2910 27784
+ 27779 27785
= 27786 1
+ 27767 27774
+ 1939 27788
+ 27778 27785
+ 2910 27790
= 27791 10106
= 27790 1
+ 27766 27774
+ 1939 27794
+ 27777 27785
+ 2910 27796
= 27797 10106
= 27796 1
+ 27765 27774
+ 1939 27800
+ 27776 27785
+ 2910 27802
= 27803 10106
= 27802 1
+ 1939 27697
+ 1939 27806
+ 1939 27807
+ 1939 27808
+ 1939 27809
+ 1939 27810
+ 1809 27811
+ 2910 27727
+ 2910 27813
+ 2910 27814
+ 2910 27815
+ 2910 27816
+ 2910 27817
+ 15520 27818
= 27819 1
+ 1809 27810
+ 1939 27821
+ 15520 27817
+ 2910 27823
= 27824 10106
= 27823 1
+ 1809 27809
+ 1939 27827
+ 15520 27816
+ 2910 27829
= 27830 10106
= 27829 1
+ 1809 27808
+ 1939 27833
+ 15520 27815
+ 2910 27835
= 27836 10106
= 27835 1
+ 1809 27807
+ 1939 27839
+ 15520 27814
+ 2910 27841
= 27842 10106
= 27841 1
+ 1809 27806
+ 1939 27845
+ 15520 27813
+ 2910 27847
= 27848 10106
spec 25210 27697 25217
refl 27846
law 27851
subst 27849 27845 27699 27850 27852
spec 25210 27806 25217
subst 27844 27846 27700 27853 27854
refl 27840
law 27856
subst 27843 27839 27700 27855 27857
spec 25210 27807 25217
subst 27838 27840 27701 27858 27859
refl 27834
law 27861
subst 27837 27833 27701 27860 27862
spec 25210 27808 25217
subst 27832 27834 27702 27863 27864
refl 27828
law 27866
subst 27831 27827 27702 27865 27867
spec 25210 27809 25217
subst 27826 27828 27703 27868 27869
refl 27822
law 27871
subst 27825 27821 27703 27870 27872
spec 25210 27810 25217
subst 27820 27822 27704 27873 27874
+ 1809 27774
+ 1809 27876
+ 15520 27785
+ 15520 27878
= 27879 25208
= 27878 1
+ 1809 27773
+ 1939 27882
+ 15520 27784
+ 2910 27884
= 27885 10106
= 27884 1
+ 1809 27772
+ 1939 27888
+ 15520 27783
+ 2910 27890
= 27891 10106
= 27890 1
+ 1809 27771
+ 1939 27894
+ 15520 27782
+ 2910 27896
= 27897 10106
= 27896 1
+ 1809 27770
+ 1939 27900
+ 15520 27781
+ 2910 27902
= 27903 10106
= 27902 1
+ 1809 27769
+ 1939 27906
+ 15520 27780
+ 2910 27908
= 27909 10106
spec 25210 27696 25217
refl 27907
law 27912
subst 27910 27906 27806 27911 27913
spec 25210 27769 25217
subst 27905 27907 27807 27914 27915
refl 27901
law 27917
subst 27904 27900 27807 27916 27918
spec 25210 27770 25217
subst 27899 27901 27808 27919 27920
refl 27895
law 27922
subst 27898 27894 27808 27921 27923
spec 25210 27771 25217
subst 27893 27895 27809 27924 27925
refl 27889
law 27927
subst 27892 27888 27809 27926 27928
spec 25210 27772 25217
subst 27887 27889 27810 27929 27930
refl 27883
law 27932
subst 27886 27882 27810 27931 27933
spec 25210 27773 25217
subst 27881 27883 27811 27934 27935
refl 27877
law 27937
subst 27880 27876 27811 27936 27938
+ 27776 1
+ 15520 25208
= 27940 27941
spec 25753 1809 25754
spec 27942 27774 27943
subst 27805 27877 27812 27939 27944
subst 27805 27812 27704 27875 27945
refl 27801
law 27947
subst 27804 27800 27704 27946 27948
+ 27777 1
+ 2910 27940
= 27950 27951
spec 25048 27765 25049
spec 27952 27774 27953
subst 27799 27801 27705 27949 27954
refl 27795
law 27956
subst 27798 27794 27705 27955 27957
+ 27778 1
+ 2910 27950
= 27959 27960
spec 25048 27766 25049
spec 27961 27774 27962
subst 27793 27795 27706 27958 27963
refl 27789
law 27965
subst 27792 27788 27706 27964 27966
+ 27779 1
+ 2910 27959
= 27968 27969
spec 25048 27767 25049
spec 27970 27774 27971
subst 27787 27789 27707 27967 27972
* 17 27757
* 27756 27757
+ 27974 27975
* 127 27762
* 27761 27762
+ 27977 27978
= 27979 1
+ 27768 27975
+ 27779 27978
= 27982 27968
= 27978 1
+ 1939 27694
+ 1939 27985
+ 1939 27986
+ 27768 27987
+ 2910 27724
+ 2910 27989
+ 2910 27990
+ 27779 27991
= 27992 1
+ 27767 27987
+ 1939 27994
+ 27778 27991
+ 2910 27996
= 27997 10106
= 27996 1
+ 27766 27987
+ 1939 28000
+ 27777 27991
+ 2910 28002
= 28003 10106
= 28002 1
+ 27765 27987
+ 1939 28006
+ 27776 27991
+ 2910 28008
= 28009 10106
= 28008 1
+ 1939 27695
+ 1939 28012
+ 1939 28013
+ 1809 28014
+ 2910 27725
+ 2910 28016
+ 2910 28017
+ 15520 28018
= 28019 1
+ 1809 28013
+ 1939 28021
+ 15520 28017
+ 2910 28023
= 28024 10106
= 28023 1
+ 1809 28012
+ 1939 28027
+ 15520 28016
+ 2910 28029
= 28030 10106
spec 25210 27695 25217
refl 28028
law 28033
subst 28031 28027 27769 28032 28034
spec 25210 28012 25217
subst 28026 28028 27770 28035 28036
refl 28022
law 28038
subst 28025 28021 27770 28037 28039
spec 25210 28013 25217
subst 28020 28022 27771 28040 28041
+ 1809 27987
+ 1809 28043
+ 15520 27991
+ 15520 28045
= 28046 25208
= 28045 1
+ 1809 27986
+ 1939 28049
+ 15520 27990
+ 2910 28051
= 28052 10106
= 28051 1
+ 1809 27985
+ 1939 28055
+ 15520 27989
+ 2910 28057
= 28058 10106
spec 25210 27694 25217
refl 28056
law 28061
subst 28059 28055 28012 28060 28062
spec 25210 27985 25217
subst 28054 28056 28013 28063 28064
refl 28050
law 28066
subst 28053 28049 28013 28065 28067
spec 25210 27986 25217
subst 28048 28050 28014 28068 28069
refl 28044
law 28071
subst 28047 28043 28014 28070 28072
spec 27942 27987 27943
subst 28011 28044 28015 28073 28074
subst 28011 28015 27771 28042 28075
refl 28007
law 28077
subst 28010 28006 27771 28076 28078
spec 27952 27987 27953
subst 28005 28007 27772 28079 28080
refl 28001
law 28082
subst 28004 28000 27772 28081 28083
spec 27961 27987 27962
subst 27999 28001 27773 28084 28085
refl 27995
law 28087
subst 27998 27994 27773 28086 28088
spec 27970 27987 27971
subst 27993 27995 27774 28089 28090
* 27755 27757
+ 27974 28092
* 27760 27762
+ 27977 28094
= 28095 1
+ 27768 28092
+ 27779 28094
= 28098 27968
= 28094 1
+ 27768 27692
+ 27779 27722
= 28102 1
+ 27767 27692
+ 1939 28104
+ 27778 27722
+ 2910 28106
= 28107 10106
= 28106 1
+ 27766 27692
+ 1939 28110
+ 27777 27722
+ 2910 28112
= 28113 10106
= 28112 1
+ 27765 27692
+ 1939 28116
+ 27776 27722
+ 2910 28118
= 28119 10106
spec 27942 27692 27943
refl 28117
law 28122
subst 28120 28116 27694 28121 28123
spec 27952 27692 27953
subst 28115 28117 27985 28124 28125
refl 28111
law 28127
subst 28114 28110 27985 28126 28128
spec 27961 27692 27962
subst 28109 28111 27986 28129 28130
refl 28105
law 28132
subst 28108 28104 27986 28131 28133
spec 27970 27692 27971
subst 28103 28105 27987 28134 28135
* 16389 27757
+ 27974 28137
* 27759 27762
+ 27977 28139
= 28140 1
+ 27768 28137
+ 27779 28139
= 28143 27968
= 28139 1
+ 25090 25090
+ 25107 25107
= 28147 1
+ 25089 25090
+ 1809 28149
+ 25106 25107
+ 15520 28151
= 28152 25208
= 28151 1
+ 25088 25090
+ 1809 28155
+ 25105 25107
+ 15520 28157
= 28158 25208
= 28157 1
+ 24946 25090
+ 1809 28161
+ 24982 25107
+ 15520 28163
= 28164 25208
= 28163 1
+ 2910 24950
+ 2930 24986
= 28168 1
+ 2910 24949
+ 1809 28170
+ 2930 24985
+ 15520 28172
= 28173 25208
= 28172 1
+ 2910 24948
+ 1809 28176
+ 2930 24984
+ 15520 28178
= 28179 25208
spec 25657 24947 25664
refl 28177
law 28182
subst 28180 28176 27687 28181 28183
spec 25657 24948 25664
subst 28175 28177 27688 28184 28185
refl 28171
law 28187
subst 28174 28170 27688 28186 28188
spec 25657 24949 25664
subst 28169 28171 27689 28189 28190
+ 2910 25638
+ 2930 25640
= 28193 25017
refl 28192
law 28195
subst 28194 25638 24950 25675 28196
spec 27397 25090 27403
subst 28166 28192 28167 28197 28198
subst 28166 28167 27689 28191 28199
refl 28162
law 28201
subst 28165 28161 27689 28200 28202
+ 25105 1
+ 15520 27395
= 28204 28205
spec 25753 24946 25754
spec 28206 25090 28207
subst 28160 28162 27690 28203 28208
refl 28156
law 28210
subst 28159 28155 27690 28209 28211
+ 25106 1
+ 15520 28204
= 28213 28214
spec 25753 25088 25754
spec 28215 25090 28216
subst 28154 28156 27691 28212 28217
refl 28150
law 28219
subst 28153 28149 27691 28218 28220
+ 25107 1
+ 15520 28213
= 28222 28223
spec 25753 25089 25754
spec 28224 25090 28225
subst 28148 28150 27692 28221 28226
* 127 27757
+ 28228 28228
* 142 27762
+ 28230 28230
= 28231 1
+ 25090 28228
+ 25107 28230
= 28234 28222
= 28230 1
* 127 27756
+ 564 28237
* 142 27761
+ 618 28239
= 28240 1
+ 1809 28237
+ 15520 28239
= 28243 25208
= 28239 1
* 127 27755
+ 564 28246
* 142 27760
+ 618 28248
= 28249 1
+ 1809 28246
+ 15520 28248
= 28252 25208
= 28248 1
* 127 16389
+ 564 28255
* 142 27759
+ 618 28257
= 28258 1
+ 1809 28255
+ 15520 28257
= 28261 25208
* 142 143
+ 2930 537
= 28263 28264
spec 16419 127 16420
spec 28265 127 28266
refl 28260
law 28268
subst 28262 28255 24946 28267 28269
+ 1 28257
= 28258 28271
refl 28256
law 28273
subst 28272 564 1809 26496 28274
subst 28259 28260 25088 28270 28275
spec 26502 16389 26503
subst 28254 28256 25088 28276 28277
refl 28251
law 28279
subst 28253 28246 25088 28278 28280
+ 1 28248
= 28249 28282
refl 28247
law 28284
subst 28283 564 1809 26496 28285
subst 28250 28251 25089 28281 28286
spec 26502 27755 26503
subst 28245 28247 25089 28287 28288
refl 28242
law 28290
subst 28244 28237 25089 28289 28291
+ 1 28239
= 28240 28293
refl 28238
law 28295
subst 28294 564 1809 26496 28296
subst 28241 28242 25090 28292 28297
spec 26502 27756 26503
subst 28236 28238 25090 28298 28299
refl 28233
law 28301
subst 28235 28228 25090 28300 28302
+ 1 28230
= 28231 28304
refl 28229
law 28306
subst 28305 28228 25090 28300 28307
subst 28232 28233 28146 28303 28308
* 27759 1
+ 537 537
= 28310 28311
* 928 1
+ 1555 59
= 28313 28314
all 28315
spec 80 127 3618
spec 28316 127 28317
spec 28312 27757 28318
subst 28145 28229 28146 28309 28319
subst 28145 28146 27692 28227 28320
refl 28142
law 28322
subst 28144 28137 27692 28321 28323
+ 1 28139
= 28140 28325
= 27977 1
* 17 27756
+ 1939 28328
* 127 27761
+ 2910 28330
= 28331 10106
= 28330 1
* 17 27755
+ 1939 28334
* 127 27760
+ 2910 28336
= 28337 10106
= 28336 1
* 17 16389
+ 1939 28340
* 127 27759
+ 2910 28342
= 28343 10106
* 127 143
+ 15520 489
= 28345 28346
spec 26534 127 26535
spec 28347 127 28348
refl 28341
law 28350
subst 28344 28340 27765 28349 28351
spec 26530 16389 26536
subst 28339 28341 27766 28352 28353
refl 28335
law 28355
subst 28338 28334 27766 28354 28356
spec 26530 27755 26536
subst 28333 28335 27767 28357 28358
refl 28329
law 28360
subst 28332 28328 27767 28359 28361
spec 26530 27756 26536
subst 28327 28329 27768 28362 28363
refl 28138
law 28365
subst 28326 27974 27768 28364 28366
subst 28141 28142 28101 28324 28367
* 27760 1
+ 489 28310
= 28369 28370
spec 26554 16389 26555
spec 28371 27757 28372
subst 28100 28138 28101 28368 28373
subst 28100 28101 27987 28136 28374
refl 28097
law 28376
subst 28099 28092 27987 28375 28377
+ 1 28094
= 28095 28379
refl 28093
law 28381
subst 28380 27974 27768 28364 28382
subst 28096 28097 27988 28378 28383
* 27761 1
+ 489 28369
= 28385 28386
spec 26554 27755 26555
spec 28387 27757 28388
subst 27984 28093 27988 28384 28389
subst 27984 27988 27774 28091 28390
refl 27981
law 28392
subst 27983 27975 27774 28391 28393
+ 1 27978
= 27979 28395
refl 27976
law 28397
subst 28396 27974 27768 28364 28398
subst 27980 27981 27775 28394 28399
* 27762 1
+ 489 28385
= 28401 28402
spec 26554 27756 26555
spec 28403 27757 28404
subst 27764 27976 27775 28400 28405
subst 27764 27775 27707 27973 28406
* 27757 2220
* 27762 18861
= 28409 28401
= 18861 1
+ 17 26580
+ 16389 28412
+ 127 16389
+ 27759 28414
= 28415 1
+ 17 26389
+ 127 28417
+ 127 26392
+ 142 28419
= 28420 1
+ 127 26389
+ 17 28422
+ 142 26392
+ 127 28424
= 28425 128
= 28424 1
+ 127 1554
+ 17 28428
+ 142 26391
+ 127 28430
= 28431 128
spec 26597 127 26603
refl 28429
law 28434
subst 28432 28428 27755 28433 28435
spec 26597 1554 26603
subst 28427 28429 27756 28436 28437
refl 28423
law 28439
subst 28426 28422 27756 28438 28440
spec 26597 26389 26603
subst 28421 28423 27757 28441 28442
+ 127 28412
+ 127 28444
+ 142 28414
+ 142 28446
= 28447 143
= 28446 1
+ 17 26581
+ 127 26582
= 28451 128
refl 28450
law 28453
subst 28452 26581 26389 26605 28454
spec 26597 26580 26603
subst 28449 28450 28417 28455 28456
refl 28445
law 28458
subst 28448 28444 28417 28457 28459
+ 27759 1
+ 142 143
= 28461 28462
+ 928 1
= 28464 26598
all 28465
spec 23 127 3618
spec 28466 127 28467
spec 28463 28412 28468
subst 28416 28445 28418 28460 28469
subst 28416 28418 27757 28443 28470
+ 16389 2219
+ 27759 18860
= 28473 28461
= 18860 1
* 6975 17
* 6975 127
= 28477 1
+ 10769 10766
+ 255 26608
= 28480 1
+ 17 10766
+ 127 26608
= 28483 128
refl 28482
law 28485
subst 28484 10766 26580 26625 28486
+ 1 26608
= 28480 28488
refl 28479
law 28490
subst 28489 10769 17 26614 28491
subst 28481 28482 28412 28487 28492
spec 7006 17 7007
subst 28478 28479 28412 28493 28494
= 18860 2609
refl 2219
law 28497
subst 28496 374 6975 7091 28498
subst 28475 28476 28412 28495 28499
refl 28472
law 28501
subst 28474 2219 28412 28500 28502
+ 1 18860
= 18861 28504
= 389 1
* 6908 142
= 28507 1
* 51 142
+ 28509 28509
= 28510 1
+ 142 28509
= 28512 143
spec 56 127 3618
refl 26612
law 28515
subst 28513 255 127 28514 28516
+ 1 28509
= 28510 28518
refl 26610
law 28520
subst 28519 255 127 28514 28521
subst 28511 26612 16389 28517 28522
spec 6932 127 6939
subst 28508 26610 16389 28523 28524
= 389 26493
refl 2218
law 28527
subst 28526 253 6908 6959 28528
subst 28506 26608 16389 28525 28529
refl 2220
law 28531
subst 28505 2218 16389 28530 28532
subst 28411 28472 28413 28503 28533
subst 28411 28413 27757 28471 28534
refl 28408
law 28536
subst 28410 2220 27757 28535 28537
* 1 18861
= 27711 28539
refl 24651
law 28541
subst 28540 2220 27757 28535 28542
subst 27754 28408 27758 28538 28543
subst 27754 27758 27707 28407 28544
refl 27751
law 28546
subst 27753 24651 27707 28545 28547
+ 1 27711
= 27712 28549
refl 27683
law 28551
subst 28550 2983 10091 10143 28552
subst 27714 27751 27715 28548 28553
subst 27714 27715 27710 27750 28554
subst 27713 27683 27710 28555 28552
+ 24971 2910
+ 25007 2930
= 28558 1
+ 24970 2910
+ 1939 28560
+ 25006 2930
+ 2910 28562
= 28563 10106
= 28562 1
+ 24969 2910
+ 1939 28566
+ 25005 2930
+ 2910 28568
= 28569 10106
= 28568 1
+ 24968 2910
+ 1939 28572
+ 25004 2930
+ 2910 28574
= 28575 10106
= 28574 1
+ 24967 2910
+ 1939 28578
+ 25003 2930
+ 2910 28580
= 28581 10106
= 28580 1
+ 24966 2910
+ 1939 28584
+ 25002 2930
+ 2910 28586
= 28587 10106
= 28586 1
+ 24965 2910
+ 1939 28590
+ 25001 2930
+ 2910 28592
= 28593 10106
= 28592 1
+ 24964 2910
+ 1939 28596
+ 25000 2930
+ 2910 28598
= 28599 10106
= 28598 1
+ 24963 2910
+ 1939 28602
+ 24999 2930
+ 2910 28604
= 28605 10106
= 28604 1
+ 24962 2910
+ 1939 28608
+ 24998 2930
+ 2910 28610
= 28611 10106
= 28610 1
+ 24961 2910
+ 1939 28614
+ 24997 2930
+ 2910 28616
= 28617 10106
= 28616 1
+ 24960 2910
+ 1939 28620
+ 24996 2930
+ 2910 28622
= 28623 10106
= 28622 1
+ 24959 2910
+ 1939 28626
+ 24995 2930
+ 2910 28628
= 28629 10106
= 28628 1
+ 24958 2910
+ 1809 28632
+ 24994 2930
+ 15520 28634
= 28635 25208
= 28634 1
+ 24957 2910
+ 1809 28638
+ 24993 2930
+ 15520 28640
= 28641 25208
= 28640 1
+ 24956 2910
+ 1809 28644
+ 24992 2930
+ 15520 28646
= 28647 25208
= 28646 1
+ 24955 2910
+ 1809 28650
+ 24991 2930
+ 15520 28652
= 28653 25208
= 28652 1
+ 24954 2910
+ 1809 28656
+ 24990 2930
+ 15520 28658
= 28659 25208
= 28658 1
+ 24953 2910
+ 1809 28662
+ 24989 2930
+ 15520 28664
= 28665 25208
= 28664 1
+ 24952 2910
+ 1809 28668
+ 24988 2930
+ 15520 28670
= 28671 25208
= 28670 1
+ 24951 2910
+ 1809 28674
+ 24987 2930
+ 15520 28676
= 28677 25208
= 28676 1
+ 24950 2910
+ 1809 28680
+ 24986 2930
+ 15520 28682
= 28683 25208
= 28682 1
+ 24949 2910
+ 1809 28686
+ 24985 2930
+ 15520 28688
= 28689 25208
= 28688 1
+ 24948 2910
+ 1809 28692
+ 24984 2930
+ 15520 28694
= 28695 25208
= 28694 1
+ 24947 2910
+ 1809 28698
+ 24983 2930
+ 15520 28700
= 28701 25208
= 28700 1
+ 24946 2910
+ 2910 28704
+ 24982 2930
+ 2930 28706
= 28707 25017
spec 27397 2910 27403
refl 28705
law 28710
subst 28708 28704 24947 28709 28711
spec 27412 2910 27413
subst 28703 28705 27686 28712 28713
refl 28699
law 28715
subst 28702 28698 27686 28714 28716
spec 27422 2910 27423
subst 28697 28699 27687 28717 28718
refl 28693
law 28720
subst 28696 28692 27687 28719 28721
spec 27432 2910 27433
subst 28691 28693 27688 28722 28723
refl 28687
law 28725
subst 28690 28686 27688 28724 28726
spec 27442 2910 27443
subst 28685 28687 27689 28727 28728
refl 28681
law 28730
subst 28684 28680 27689 28729 28731
spec 27452 2910 27453
subst 28679 28681 27690 28732 28733
refl 28675
law 28735
subst 28678 28674 27690 28734 28736
spec 27462 2910 27463
subst 28673 28675 27691 28737 28738
refl 28669
law 28740
subst 28672 28668 27691 28739 28741
spec 27472 2910 27473
subst 28667 28669 27692 28742 28743
refl 28663
law 28745
subst 28666 28662 27692 28744 28746
spec 27482 2910 27483
subst 28661 28663 27693 28747 28748
refl 28657
law 28750
subst 28660 28656 27693 28749 28751
spec 27492 2910 27493
subst 28655 28657 27694 28752 28753
refl 28651
law 28755
subst 28654 28650 27694 28754 28756
spec 27502 2910 27503
subst 28649 28651 27695 28757 28758
refl 28645
law 28760
subst 28648 28644 27695 28759 28761
spec 27512 2910 27513
subst 28643 28645 27696 28762 28763
refl 28639
law 28765
subst 28642 28638 27696 28764 28766
spec 27522 2910 27523
subst 28637 28639 27697 28767 28768
refl 28633
law 28770
subst 28636 28632 27697 28769 28771
spec 27532 2910 27533
subst 28631 28633 27698 28772 28773
refl 28627
law 28775
subst 28630 28626 27698 28774 28776
spec 27542 2910 27543
subst 28625 28627 27699 28777 28778
refl 28621
law 28780
subst 28624 28620 27699 28779 28781
spec 27552 2910 27553
subst 28619 28621 27700 28782 28783
refl 28615
law 28785
subst 28618 28614 27700 28784 28786
spec 27562 2910 27563
subst 28613 28615 27701 28787 28788
refl 28609
law 28790
subst 28612 28608 27701 28789 28791
spec 27572 2910 27573
subst 28607 28609 27702 28792 28793
refl 28603
law 28795
subst 28606 28602 27702 28794 28796
spec 27582 2910 27583
subst 28601 28603 27703 28797 28798
refl 28597
law 28800
subst 28600 28596 27703 28799 28801
spec 27592 2910 27593
subst 28595 28597 27704 28802 28803
refl 28591
law 28805
subst 28594 28590 27704 28804 28806
spec 27602 2910 27603
subst 28589 28591 27705 28807 28808
refl 28585
law 28810
subst 28588 28584 27705 28809 28811
spec 27612 2910 27613
subst 28583 28585 27706 28812 28813
refl 28579
law 28815
subst 28582 28578 27706 28814 28816
spec 27622 2910 27623
subst 28577 28579 27707 28817 28818
refl 28573
law 28820
subst 28576 28572 27707 28819 28821
spec 27632 2910 27633
subst 28571 28573 27708 28822 28823
refl 28567
law 28825
subst 28570 28566 27708 28824 28826
spec 27642 2910 27643
subst 28565 28567 27709 28827 28828
refl 28561
law 28830
subst 28564 28560 27709 28829 28831
spec 27652 2910 27653
subst 28559 28561 27710 28832 28833
= 27684 26491
refl 27682
law 28836
subst 28835 24875 24971 26654 28837
subst 27685 28557 27710 28834 28838
subst 27685 27710 27683 28556 28839
+ 24816 679
+ 24816 681
= 28841 28842
imp 28843 89
all 28844
imp 28845 89
imp 28846 89
all 28847
imp 28848 89
+ 24835 1293
+ 24835 1295
= 28850 28851
imp 28852 89
all 28853
imp 28854 89
imp 28855 89
all 28856
imp 28857 89
+ 7421 1293
= 28859 1305
imp 28860 89
all 28861
imp 28862 89
imp 28863 89
all 28864
imp 28865 89
+ 24835 7421
+ 28867 1293
+ 24835 17
+ 28869 1295
= 28868 28870
imp 28871 89
all 28872
imp 28873 89
imp 28874 89
all 28875
imp 28876 89
imp 28866 28877
imp 28858 28878
* 2400 2400
* 374 28880
+ 28881 2388
+ 28881 2390
= 28882 28883
imp 28884 89
all 28885
imp 28886 89
imp 28887 89
all 28888
imp 28889 89
+ 28881 127
+ 28891 2388
+ 28881 17
+ 28893 2390
= 28892 28894
imp 28895 89
all 28896
imp 28897 89
imp 28898 89
all 28899
imp 28900 89
imp 24640 28901
imp 28890 28902
all 28903
* 19022 19022
* 374 28905
+ 28906 3581
= 28907 12097
imp 28908 89
all 28909
imp 28910 89
imp 28911 89
all 28912
imp 28913 89
+ 28906 127
+ 28915 3581
+ 148 1937
= 28916 28917
imp 28918 89
all 28919
imp 28920 89
imp 28921 89
all 28922
imp 28923 89
imp 12897 28924
imp 28914 28925
all 28926
all 28927
+ 2856 3301
+ 148 2651
= 28929 28930
imp 28931 89
all 28932
imp 28933 89
imp 28934 89
all 28935
imp 28936 89
imp 12834 28937
imp 24756 28938
all 28939
all 28940
all 28941
spec 2871 142 3618
spec 28942 24875 28943
spec 28928 24875 28944
spec 28904 2910 28945
spec 28879 2984 28946
= 24784 1305
imp 28948 89
all 28949
imp 28950 89
imp 28951 89
all 28952
imp 28953 89
spec 2095 142 3618
spec 28954 24875 28955
mp 28849 28947 28956
mp 2940 28957 3618
subst 27681 27682 27683 28840 28958
subst 24939 24940 24941 27672 28959
mp 24890 24930 28960
mp 24833 24879 28961
+ 2983 681
= 28841 28963
imp 28964 89
all 28965
imp 28966 89
imp 28967 89
all 28968
imp 28969 89
+ 51 679
+ 51 681
= 28971 28972
imp 28973 89
all 28974
imp 28975 89
imp 28976 89
all 28977
imp 28978 89
+ 51 1293
+ 51 1295
= 28980 28981
imp 28982 89
all 28983
imp 28984 89
imp 28985 89
all 28986
imp 28987 89
= 28850 1305
imp 28989 89
all 28990
imp 28991 89
imp 28992 89
all 28993
imp 28994 89
+ 51 17
+ 28996 1295
= 24845 28997
imp 28998 89
all 28999
imp 29000 89
imp 29001 89
all 29002
imp 29003 89
imp 28995 29004
imp 28988 29005
+ 51 2388
+ 51 2390
= 29007 29008
imp 29009 89
all 29010
imp 29011 89
imp 29012 89
all 29013
imp 29014 89
+ 51 127
+ 29016 2388
+ 28996 2390
= 29017 29018
imp 29019 89
all 29020
imp 29021 89
imp 29022 89
all 29023
imp 29024 89
imp 24640 29025
imp 29015 29026
all 29027
+ 51 3581
= 29029 12097
imp 29030 89
all 29031
imp 29032 89
imp 29033 89
all 29034
imp 29035 89
+ 29016 3581
= 29037 28917
imp 29038 89
all 29039
imp 29040 89
imp 29041 89
all 29042
imp 29043 89
imp 12897 29044
imp 29036 29045
all 29046
all 29047
spec 28942 51 28943
spec 29048 51 29049
spec 29028 24875 29050
spec 29006 24623 29051
spec 28954 51 28955
mp 28979 29052 29053
+ 24815 679
+ 1939 681
= 29055 29056
imp 29057 89
all 29058
imp 29059 89
imp 29060 89
all 29061
imp 29062 89
+ 374 679
+ 374 681
= 29064 29065
imp 29066 89
all 29067
imp 29068 89
imp 29069 89
all 29070
imp 29071 89
+ 374 1293
+ 374 1295
= 29073 29074
imp 29075 89
all 29076
imp 29077 89
imp 29078 89
all 29079
imp 29080 89
+ 24834 1293
= 29082 1305
imp 29083 89
all 29084
imp 29085 89
imp 29086 89
all 29087
imp 29088 89
+ 2219 1295
= 28850 29090
imp 29091 89
all 29092
imp 29093 89
imp 29094 89
all 29095
imp 29096 89
imp 29089 29097
imp 29081 29098
+ 374 2388
+ 374 2390
= 29100 29101
imp 29102 89
all 29103
imp 29104 89
imp 29105 89
all 29106
imp 29107 89
+ 18860 2388
+ 2219 2390
= 29109 29110
imp 29111 89
all 29112
imp 29113 89
imp 29114 89
all 29115
imp 29116 89
imp 24640 29117
imp 29108 29118
all 29119
+ 374 3581
= 29121 12097
imp 29122 89
all 29123
imp 29124 89
imp 29125 89
all 29126
imp 29127 89
+ 18860 3581
= 29129 24738
imp 29130 89
all 29131
imp 29132 89
imp 29133 89
all 29134
imp 29135 89
imp 12897 29136
imp 29128 29137
all 29138
all 29139
spec 24770 374 24771
spec 29140 374 29141
spec 29120 24874 29142
spec 29099 2801 29143
spec 28954 374 28955
mp 29072 29144 29145
+ 18847 1293
= 29147 1296
imp 29148 89
all 29149
imp 29150 89
imp 29151 89
all 29152
imp 29153 89
= 29147 1305
imp 29155 89
all 29156
imp 29157 89
imp 29158 89
all 29159
imp 29160 89
+ 564 1295
= 29082 29162
imp 29163 89
all 29164
imp 29165 89
imp 29166 89
all 29167
imp 29168 89
imp 29161 29169
imp 29154 29170
* 2400 127
+ 29172 2388
+ 161 2390
= 29173 29174
imp 29175 89
all 29176
imp 29177 89
imp 29178 89
all 29179
imp 29180 89
imp 24640 29181
imp 2409 29182
all 29183
+ 19022 3581
= 29185 12097
imp 29186 89
all 29187
imp 29188 89
imp 29189 89
all 29190
imp 29191 89
* 19022 127
+ 29193 3581
= 29194 24738
imp 29195 89
all 29196
imp 29197 89
imp 29198 89
all 29199
imp 29200 89
imp 12897 29201
imp 29192 29202
all 29203
all 29204
spec 24770 2231 24771
spec 29205 1 29206
spec 29184 2231 29207
spec 29171 1 29208
mp 698 3618 3618
intro 29210
intro 29211
mp 700 3618 29212
intro 29213
dne 29214
mp 698 29209 29215
mp 698 29216 29215
mp 29063 29146 29217
mp 28970 29054 29218
mp 24825 28962 29219
mp 24587 24814 29220
intro 29221
intro 29222
gen 29223
gen 29224
gen 29225
gen 29226
gen 29227
mp 2999 24578 29228
intro 29229
* 253 2941
+ 29231 253
+ 29232 679
= 29233 2967
imp 29234 89
all 29235
imp 29236 89
imp 29237 89
all 29238
imp 29239 89
+ 29232 681
= 2965 29241
imp 29242 89
all 29243
imp 29244 89
imp 29245 89
all 29246
imp 29247 89
+ 389 253
+ 29249 1293
* 253 8810
+ 29251 253
+ 29252 1295
= 29250 29253
imp 29254 89
all 29255
imp 29256 89
imp 29257 89
all 29258
imp 29259 89
+ 29252 1293
= 29261 1305
imp 29262 89
all 29263
imp 29264 89
imp 29265 89
all 29266
imp 29267 89
= 29250 1305
imp 29269 89
all 29270
imp 29271 89
imp 29272 89
all 29273
imp 29274 89
imp 29268 29275
imp 29260 29276
+ 14451 2388
= 29278 2413
imp 29279 89
all 29280
imp 29281 89
imp 29282 89
all 29283
imp 29284 89
= 29278 2421
imp 29286 89
all 29287
imp 29288 89
imp 29289 89
all 29290
imp 29291 89
imp 24640 29292
imp 29285 29293
all 29294
* 253 15477
+ 29296 253
+ 10723 253
spec 24669 29298 24670
spec 29295 29297 29299
spec 29277 14846 29300
+ 253 679
+ 253 681
= 29302 29303
imp 29304 89
all 29305
imp 29306 89
imp 29307 89
all 29308
imp 29309 89
+ 2218 679
+ 29231 681
= 29311 29312
imp 29313 89
all 29314
imp 29315 89
imp 29316 89
all 29317
imp 29318 89
+ 389 1293
+ 29251 1295
= 29320 29321
imp 29322 89
all 29323
imp 29324 89
imp 29325 89
all 29326
imp 29327 89
+ 253 1293
= 29329 1305
imp 29330 89
all 29331
imp 29332 89
imp 29333 89
all 29334
imp 29335 89
+ 29251 17
+ 29337 1295
= 29250 29338
imp 29339 89
all 29340
imp 29341 89
imp 29342 89
all 29343
imp 29344 89
imp 29336 29345
imp 29328 29346
+ 373 2388
* 253 8967
+ 29349 2390
= 29348 29350
imp 29351 89
all 29352
imp 29353 89
imp 29354 89
all 29355
imp 29356 89
+ 373 127
+ 29358 2388
+ 29349 17
+ 29360 2390
= 29359 29361
imp 29362 89
all 29363
imp 29364 89
imp 29365 89
all 29366
imp 29367 89
imp 24640 29368
imp 29357 29369
all 29370
+ 2399 3581
= 29372 12097
imp 29373 89
all 29374
imp 29375 89
imp 29376 89
all 29377
imp 29378 89
+ 2399 127
+ 29380 3581
= 29381 28917
imp 29382 89
all 29383
imp 29384 89
imp 29385 89
all 29386
imp 29387 89
imp 12897 29388
imp 29379 29389
all 29390
all 29391
spec 28942 10723 28943
spec 29392 29296 29393
spec 29371 253 29394
spec 29347 253 29395
+ 2941 681
= 2062 29397
imp 29398 89
all 29399
imp 29400 89
imp 29401 89
all 29402
imp 29403 89
+ 253 1295
= 29329 29405
imp 29406 89
all 29407
imp 29408 89
imp 29409 89
all 29410
imp 29411 89
+ 2230 1295
= 29320 29413
imp 29414 89
all 29415
imp 29416 89
imp 29417 89
all 29418
imp 29419 89
imp 24696 29420
imp 29412 29421
+ 2218 2388
+ 2230 2390
= 29423 29424
imp 29425 89
all 29426
imp 29427 89
imp 29428 89
all 29429
imp 29430 89
imp 24640 29431
imp 13130 29432
all 29433
= 13131 12097
imp 29435 89
all 29436
imp 29437 89
imp 29438 89
all 29439
imp 29440 89
= 10794 24738
imp 29442 89
all 29443
imp 29444 89
imp 29445 89
all 29446
imp 29447 89
imp 12897 29448
imp 29441 29449
all 29450
all 29451
spec 24770 253 24771
spec 29452 253 29453
spec 29434 5 29454
spec 29422 15477 29455
spec 28954 253 28955
mp 29310 29456 29457
+ 8810 1293
= 29459 1305
imp 29460 89
all 29461
imp 29462 89
imp 29463 89
all 29464
imp 29465 89
+ 8810 1295
= 24784 29467
imp 29468 89
all 29469
imp 29470 89
imp 29471 89
all 29472
imp 29473 89
imp 29466 29474
spec 24801 15477 24802
spec 29475 5 29476
mp 2949 3618 3618
intro 29478
intro 29479
mp 2962 3618 29480
intro 29481
dne 29482
mp 2949 29477 29483
mp 29404 29458 29484
mp 29319 29396 29485
mp 29310 29486 29457
mp 29248 29301 29487
* 253 2910
+ 29489 29489
* 253 2930
+ 29491 29491
= 29492 1
= 1 14863
= 14863 1
* 16389 16389
* 27759 27759
= 29497 1
+ 24946 24946
spec 27397 24946 27403
+ 28255 28255
+ 28257 28257
= 29502 1
+ 24946 28255
+ 24982 28257
= 29505 27395
refl 29504
law 29507
subst 29506 28255 24946 28267 29508
= 29502 28271
refl 29501
law 29511
subst 29510 28255 24946 28267 29512
subst 29503 29504 29499 29509 29513
spec 28312 16389 28318
subst 29498 29501 29499 29514 29515
subst 29498 29499 27686 29500 29516
* 16389 2218
* 27759 389
= 29519 28310
refl 29518
law 29521
subst 29520 2218 16389 28530 29522
* 1 389
= 14863 29524
refl 14846
law 29526
subst 29525 2218 16389 28530 29527
subst 29495 29518 29496 29523 29528
subst 29495 29496 27686 29517 29529
subst 29494 14846 27686 29530 29527
+ 24946 29489
+ 24982 29491
= 29533 27395
= 29491 1
* 6908 2930
= 29536 1
+ 26257 26257
= 29538 1
+ 2930 26257
= 29540 25017
refl 10113
law 29542
subst 29541 10100 2910 26263 29543
= 29538 26267
refl 10110
law 29546
subst 29545 10100 2910 26263 29547
subst 29539 10113 24946 29544 29548
spec 6932 2910 6939
subst 29537 10110 24946 29549 29550
* 1 2930
= 29491 29552
refl 29489
law 29554
subst 29553 253 6908 6959 29555
subst 29535 10101 24946 29551 29556
refl 29532
law 29558
subst 29534 29489 24946 29557 29559
+ 1 29491
= 29492 29561
refl 29490
law 29563
subst 29562 29489 24946 29557 29564
subst 29493 29532 29499 29560 29565
subst 29493 29499 27686 29500 29566
subst 29493 27686 14846 29531 29567
* 253 7421
+ 29569 29569
+ 29570 1295
= 24784 29571
imp 29572 89
all 29573
imp 29574 89
imp 29575 89
all 29576
imp 29577 89
* 253 2984
+ 29489 29579
* 253 15501
+ 29491 29581
= 29582 1
+ 1939 27255
+ 1939 29584
+ 1939 29585
+ 51 29586
+ 51 29587
* 253 15510
+ 29589 253
= 1 29590
= 29590 1
+ 29586 6908
+ 2910 27260
+ 2910 29594
+ 2910 29595
+ 29596 6908
= 29597 1
+ 51 29585
+ 51 29599
+ 1939 29600
+ 51 29595
+ 51 29602
+ 2910 29603
= 29604 1
+ 1939 29599
+ 51 29606
+ 2910 29602
+ 51 29608
= 29609 246
spec 25015 29585 25022
refl 29607
law 29612
subst 29610 29606 29587 29611 29613
spec 25015 29599 25022
subst 29605 29607 29588 29614 29615
+ 29585 6908
+ 1939 29617
+ 29595 6908
+ 2910 29619
= 29620 10106
= 29619 1
+ 51 29584
+ 51 29623
+ 1939 29624
+ 51 29594
+ 51 29626
+ 2910 29627
= 29628 1
+ 1939 29623
+ 51 29630
+ 2910 29626
+ 51 29632
= 29633 246
spec 25015 29584 25022
refl 29631
law 29636
subst 29634 29630 29599 29635 29637
spec 25015 29623 25022
subst 29629 29631 29600 29638 29639
+ 29584 6908
+ 1939 29641
+ 29594 6908
+ 2910 29643
= 29644 10106
= 29643 1
+ 51 27256
+ 1939 29647
+ 51 27261
+ 2910 29649
= 29650 1
+ 1939 27256
+ 51 29652
+ 2910 27261
+ 51 29654
= 29655 246
spec 25015 27255 25022
refl 29653
law 29658
subst 29656 29652 29623 29657 29659
spec 25015 27256 25022
subst 29651 29653 29624 29660 29661
+ 27255 6908
+ 1939 29663
+ 27260 6908
+ 2910 29665
= 29666 10106
= 29665 1
+ 51 27254
+ 51 29669
+ 1939 29670
+ 51 27259
+ 51 29672
+ 2910 29673
= 29674 1
+ 1939 29669
+ 51 29676
+ 2910 29672
+ 51 29678
= 29679 246
spec 25015 27254 25022
refl 29677
law 29682
subst 29680 29676 27256 29681 29683
spec 25015 29669 25022
subst 29675 29677 29647 29684 29685
+ 27254 6908
+ 1939 29687
+ 27259 6908
+ 2910 29689
= 29690 10106
= 29689 1
+ 51 27253
+ 51 29693
+ 1939 29694
+ 51 27258
+ 51 29696
+ 2910 29697
= 29698 1
+ 1939 29693
+ 51 29700
+ 2910 29696
+ 51 29702
= 29703 246
spec 25015 27253 25022
refl 29701
law 29706
subst 29704 29700 29669 29705 29707
spec 25015 29693 25022
subst 29699 29701 29670 29708 29709
+ 27253 6908
+ 1939 29711
+ 27258 6908
+ 2910 29713
= 29714 10106
= 29713 1
+ 51 24946
+ 51 29717
+ 1939 29718
+ 51 24982
+ 51 29720
+ 2910 29721
= 29722 1
+ 1939 29717
+ 51 29724
+ 2910 29720
+ 51 29726
= 29727 246
spec 25015 24946 25022
refl 29725
law 29730
subst 29728 29724 29693 29729 29731
spec 25015 29717 25022
subst 29723 29725 29694 29732 29733
+ 24946 6908
+ 1939 29735
+ 24982 6908
+ 2910 29737
= 29738 10106
= 29737 1
+ 51 2910
+ 51 29741
+ 2910 29742
+ 51 2930
+ 51 29744
+ 2930 29745
= 29746 1
+ 2910 29741
+ 51 29748
+ 2930 29744
+ 51 29750
= 29751 246
spec 27297 2910 27298
refl 29749
law 29754
subst 29752 29748 29717 29753 29755
spec 27297 29741 27298
subst 29747 29749 29718 29756 29757
+ 2910 6908
+ 2910 29759
+ 2930 6908
+ 2930 29761
= 29762 25017
= 29761 1
+ 2910 51
+ 51 29765
+ 2930 51
+ 51 29767
= 29768 246
spec 27374 51 27375
refl 29766
law 29771
subst 29769 29765 29741 29770 29772
spec 27297 51 27298
subst 29764 29766 29742 29773 29774
refl 29760
law 29776
subst 29763 29759 29742 29775 29777
spec 27397 6908 27403
subst 29740 29760 29743 29778 29779
subst 29740 29743 29718 29758 29780
refl 29736
law 29782
subst 29739 29735 29718 29781 29783
+ 27258 1
+ 2910 27395
= 29785 29786
spec 25048 24946 25049
spec 29787 6908 29788
subst 29716 29736 29719 29784 29789
subst 29716 29719 29694 29734 29790
refl 29712
law 29792
subst 29715 29711 29694 29791 29793
+ 27259 1
+ 2910 29785
= 29795 29796
spec 25048 27253 25049
spec 29797 6908 29798
subst 29692 29712 29695 29794 29799
subst 29692 29695 29670 29710 29800
refl 29688
law 29802
subst 29691 29687 29670 29801 29803
+ 27260 1
+ 2910 29795
= 29805 29806
spec 25048 27254 25049
spec 29807 6908 29808
subst 29668 29688 29671 29804 29809
subst 29668 29671 29647 29686 29810
refl 29664
law 29812
subst 29667 29663 29647 29811 29813
+ 29594 1
+ 2910 29805
= 29815 29816
spec 25048 27255 25049
spec 29817 6908 29818
subst 29646 29664 29648 29814 29819
subst 29646 29648 29624 29662 29820
refl 29642
law 29822
subst 29645 29641 29624 29821 29823
+ 29595 1
+ 2910 29815
= 29825 29826
spec 25048 29584 25049
spec 29827 6908 29828
subst 29622 29642 29625 29824 29829
subst 29622 29625 29600 29640 29830
refl 29618
law 29832
subst 29621 29617 29600 29831 29833
+ 29596 1
+ 2910 29825
= 29835 29836
spec 25048 29585 25049
spec 29837 6908 29838
subst 29598 29618 29601 29834 29839
subst 29598 29601 29588 29616 29840
+ 29586 253
+ 29596 253
= 29843 29835
refl 29842
law 29845
subst 29844 253 6908 6959 29846
= 29590 14545
= 29589 1
* 6908 27309
* 6908 27314
= 29851 1
+ 27309 27309
+ 27314 27314
= 29854 1
+ 27308 27309
+ 1939 29856
+ 27313 27314
+ 2910 29858
= 29859 10106
= 29858 1
+ 27307 27309
+ 1939 29862
+ 27312 27314
+ 2910 29864
= 29865 10106
= 29864 1
+ 1939 27318
+ 2910 27320
= 29869 10106
refl 29868
law 29871
subst 29870 27318 27255 27345 29872
+ 27312 1
= 29874 25705
spec 25048 2910 25049
spec 29875 27309 29876
subst 29867 29868 29584 29873 29877
refl 29863
law 29879
subst 29866 29862 29584 29878 29880
+ 27313 1
+ 2910 29874
= 29882 29883
spec 25048 27307 25049
spec 29884 27309 29885
subst 29861 29863 29585 29881 29886
refl 29857
law 29888
subst 29860 29856 29585 29887 29889
+ 27314 1
+ 2910 29882
= 29891 29892
spec 25048 27308 25049
spec 29893 27309 29894
subst 29855 29857 29586 29890 29895
* 51 27309
+ 29897 29897
* 51 27314
+ 29899 29899
= 29900 1
+ 27309 29897
+ 27314 29899
= 29903 29891
= 29899 1
* 51 27308
+ 10097 29906
* 51 27313
+ 10100 29908
= 29909 1
+ 1939 29906
+ 2910 29908
= 29912 10106
= 29908 1
* 51 27307
+ 10097 29915
* 51 27312
+ 10100 29917
= 29918 1
+ 1939 29915
+ 2910 29917
= 29921 10106
= 29917 1
+ 10097 10100
+ 10100 26257
= 29925 1
+ 1939 10100
+ 2910 26257
= 29928 10106
refl 29927
law 29930
subst 29929 10100 2910 26263 29931
= 29925 26267
refl 29924
law 29934
subst 29933 10097 1939 10115 29935
subst 29926 29927 27307 29932 29936
spec 26324 2910 26325
subst 29923 29924 27307 29937 29938
refl 29920
law 29940
subst 29922 29915 27307 29939 29941
+ 1 29917
= 29918 29943
refl 29916
law 29945
subst 29944 10097 1939 10115 29946
subst 29919 29920 27308 29942 29947
spec 26324 27307 26325
subst 29914 29916 27308 29948 29949
refl 29911
law 29951
subst 29913 29906 27308 29950 29952
+ 1 29908
= 29909 29954
refl 29907
law 29956
subst 29955 10097 1939 10115 29957
subst 29910 29911 27309 29953 29958
spec 26324 27308 26325
subst 29905 29907 27309 29959 29960
refl 29902
law 29962
subst 29904 29897 27309 29961 29963
+ 1 29899
= 29900 29965
refl 29898
law 29967
subst 29966 29897 27309 29961 29968
subst 29901 29902 29853 29964 29969
spec 6932 27309 6939
subst 29852 29898 29853 29970 29971
subst 29852 29853 29586 29896 29972
* 6908 15477
* 6908 15510
= 29975 6930
= 15510 1
= 15510 25017
refl 15477
law 29979
subst 29978 2983 10091 10143 29980
subst 29977 27357 27309 27386 29981
refl 29974
law 29983
subst 29976 15477 27309 29982 29984
* 1 15510
= 29589 29986
refl 29296
law 29988
subst 29987 253 6908 6959 29989
subst 29849 29974 29850 29985 29990
subst 29849 29850 29586 29973 29991
refl 29297
law 29993
subst 29848 29296 29586 29992 29994
subst 29592 29842 29593 29847 29995
subst 29592 29593 29588 29841 29996
subst 29591 29297 29588 29997 29994
+ 1939 10091
+ 1939 29999
+ 1939 30000
+ 51 30001
+ 51 30002
+ 24946 30003
+ 2910 27686
+ 2910 30005
+ 51 30006
+ 51 30007
+ 24982 30008
= 30009 1
+ 1939 27309
+ 1939 30011
+ 1939 30012
+ 51 30013
+ 51 30014
+ 2910 30015
+ 2910 27314
+ 2910 30017
+ 2910 30018
+ 51 30019
+ 51 30020
+ 2930 30021
= 30022 1
+ 2910 30014
+ 51 30024
+ 2930 30020
+ 51 30026
= 30027 246
= 30026 1
+ 2910 30013
+ 51 30030
+ 2930 30019
+ 51 30032
= 30033 246
= 30032 1
+ 2910 30012
+ 1939 30036
+ 2930 30018
+ 2910 30038
= 30039 10106
= 30038 1
+ 2910 30011
+ 1939 30042
+ 2930 30017
+ 2910 30044
= 30045 10106
= 30044 1
spec 25706 27309 25707
subst 30047 29868 29584 29873 30048
refl 30043
law 30050
subst 30046 30042 29584 30049 30051
spec 25706 30011 25707
subst 30041 30043 29585 30052 30053
refl 30037
law 30055
subst 30040 30036 29585 30054 30056
spec 25706 30012 25707
subst 30035 30037 29586 30057 30058
refl 30031
law 30060
subst 30034 30030 29586 30059 30061
spec 27297 30013 27298
subst 30029 30031 29587 30062 30063
refl 30025
law 30065
subst 30028 30024 29587 30064 30066
spec 27297 30014 27298
subst 30023 30025 29588 30067 30068
+ 2910 30003
+ 2910 30070
+ 2930 30008
+ 2930 30072
= 30073 25017
= 30072 1
+ 2910 30002
+ 51 30076
+ 2930 30007
+ 51 30078
= 30079 246
= 30078 1
+ 2910 30001
+ 51 30082
+ 2930 30006
+ 51 30084
= 30085 246
= 30084 1
+ 2910 30000
+ 1939 30088
+ 2930 30005
+ 2910 30090
= 30091 10106
= 30090 1
+ 2910 29999
+ 1939 30094
+ 2930 27686
+ 2910 30096
= 30097 10106
= 30096 1
+ 1939 27357
+ 2910 27359
= 30101 10106
refl 30100
law 30103
subst 30102 27357 27309 27386 30104
spec 25706 10091 25707
subst 30099 30100 30011 30105 30106
refl 30095
law 30108
subst 30098 30094 30011 30107 30109
spec 25706 29999 25707
subst 30093 30095 30012 30110 30111
refl 30089
law 30113
subst 30092 30088 30012 30112 30114
spec 25706 30000 25707
subst 30087 30089 30013 30115 30116
refl 30083
law 30118
subst 30086 30082 30013 30117 30119
spec 27297 30001 27298
subst 30081 30083 30014 30120 30121
refl 30077
law 30123
subst 30080 30076 30014 30122 30124
spec 27297 30002 27298
subst 30075 30077 30015 30125 30126
refl 30071
law 30128
subst 30074 30070 30015 30127 30129
spec 27397 30003 27403
subst 30010 30071 30016 30130 30131
subst 30010 30016 29588 30069 30132
+ 24946 29579
+ 24982 29581
= 30135 27395
= 29581 1
* 6908 26669
* 6908 26671
= 30139 1
+ 26669 26669
+ 26671 26671
= 30142 1
+ 10091 26669
+ 51 30144
+ 24947 26671
+ 51 30146
= 30147 246
= 30146 1
+ 51 30000
+ 1939 30150
spec 25015 30000 25022
+ 10090 26669
+ 1939 30153
+ 24946 26671
+ 2910 30155
= 30156 10106
= 30155 1
+ 51 29999
+ 1939 30159
spec 25015 29999 25022
+ 1939 26669
+ 1939 30162
+ 2910 26671
+ 2910 30164
= 30165 10106
spec 25015 10091 25022
refl 30163
law 30168
subst 30166 30162 30159 30167 30169
spec 25044 26669 25050
subst 30158 30163 30160 30170 30171
subst 30158 30160 30150 30161 30172
refl 30154
law 30174
subst 30157 30153 30150 30173 30175
spec 25059 26669 25060
subst 30149 30154 30151 30176 30177
subst 30149 30151 30002 30152 30178
refl 30145
law 30180
subst 30148 30144 30002 30179 30181
+ 26671 1
+ 51 25057
= 30183 30184
spec 7038 10091 7039
spec 30185 26669 30186
subst 30143 30145 30003 30182 30187
* 51 26669
+ 30189 30189
* 51 26671
+ 30191 30191
= 30192 1
+ 26669 30189
+ 26671 30191
= 30195 30183
= 30191 1
* 51 10091
+ 13064 30198
* 51 24947
+ 13064 30200
= 30201 1
+ 51 30198
+ 51 30200
= 30204 246
= 30200 1
* 51 10090
+ 10097 30207
* 51 24946
+ 10100 30209
= 30210 1
+ 1939 30207
+ 2910 30209
= 30213 10106
= 30209 1
spec 26324 1939 26325
subst 30215 10109 10090 10124 30216
refl 30212
law 30218
subst 30214 30207 10090 30217 30219
+ 1 30209
= 30210 30221
refl 30208
law 30223
subst 30222 10097 1939 10115 30224
subst 30211 30212 10091 30220 30225
spec 26324 10090 26325
subst 30206 30208 10091 30226 30227
refl 30203
law 30229
subst 30205 30198 10091 30228 30230
+ 1 30200
= 30201 30232
refl 30199
law 30234
subst 30233 13064 51 13069 30235
subst 30202 30203 26669 30231 30236
spec 13081 10091 13087
subst 30197 30199 26669 30237 30238
refl 30194
law 30240
subst 30196 30189 26669 30239 30241
+ 1 30191
= 30192 30243
refl 30190
law 30245
subst 30244 30189 26669 30239 30246
subst 30193 30194 30141 30242 30247
spec 6932 26669 6939
subst 30140 30190 30141 30248 30249
subst 30140 30141 30003 30188 30250
* 6908 2984
* 6908 15501
= 30253 6930
refl 30252
law 30255
subst 30254 2984 26669 27661 30256
* 1 15501
= 29581 30258
refl 29579
law 30260
subst 30259 253 6908 6959 30261
subst 30137 30252 30138 30257 30262
subst 30137 30138 30003 30251 30263
refl 30134
law 30265
subst 30136 29579 30003 30264 30266
+ 1 29581
= 29582 30268
refl 29580
law 30270
subst 30269 29489 24946 29557 30271
subst 29583 30134 30004 30267 30272
subst 29583 30004 29588 30133 30273
subst 29583 29588 29297 29998 30274
* 253 2932
+ 30276 679
* 253 2928
+ 30278 681
= 30277 30279
imp 30280 89
all 30281
imp 30282 89
imp 30283 89
all 30284
imp 30285 89
+ 30278 679
= 30287 30279
imp 30288 89
all 30289
imp 30290 89
imp 30291 89
all 30292
imp 30293 89
+ 29569 1293
+ 29569 1295
= 30295 30296
imp 30297 89
all 30298
imp 30299 89
imp 30300 89
all 30301
imp 30302 89
* 253 10249
+ 30304 1293
= 30305 1305
imp 30306 89
all 30307
imp 30308 89
imp 30309 89
all 30310
imp 30311 89
+ 29569 30304
+ 30313 1293
+ 29569 17
+ 30315 1295
= 30314 30316
imp 30317 89
all 30318
imp 30319 89
imp 30320 89
all 30321
imp 30322 89
imp 30312 30323
imp 30303 30324
* 253 7480
+ 30326 2388
+ 30326 2390
= 30327 30328
imp 30329 89
all 30330
imp 30331 89
imp 30332 89
all 30333
imp 30334 89
+ 30326 127
+ 30336 2388
+ 30326 17
+ 30338 2390
= 30337 30339
imp 30340 89
all 30341
imp 30342 89
imp 30343 89
all 30344
imp 30345 89
imp 24640 30346
imp 30335 30347
all 30348
* 253 5145
+ 30350 3581
= 30351 12097
imp 30352 89
all 30353
imp 30354 89
imp 30355 89
all 30356
imp 30357 89
+ 30350 127
+ 30359 3581
= 30360 28917
imp 30361 89
all 30362
imp 30363 89
imp 30364 89
all 30365
imp 30366 89
imp 12897 30367
imp 30358 30368
all 30369
all 30370
spec 28942 29489 28943
spec 30371 29489 30372
spec 30349 29579 30373
spec 30325 29489 30374
spec 28954 29489 28955
mp 30294 30375 30376
+ 2932 679
+ 2928 681
= 30378 30379
imp 30380 89
all 30381
imp 30382 89
imp 30383 89
all 30384
imp 30385 89
+ 10249 1293
= 30387 1305
imp 30388 89
all 30389
imp 30390 89
imp 30391 89
all 30392
imp 30393 89
= 30305 29413
imp 30395 89
all 30396
imp 30397 89
imp 30398 89
all 30399
imp 30400 89
imp 30394 30401
imp 29412 30402
spec 29434 2984 29454
spec 30403 2910 30404
mp 29310 30405 29457
+ 7421 1295
= 24784 30407
imp 30408 89
all 30409
imp 30410 89
imp 30411 89
all 30412
imp 30413 89
imp 28866 30414
spec 24801 2910 24802
spec 30415 2984 30416
mp 2940 30417 3618
mp 30386 30406 30418
mp 30286 30377 30419
subst 29578 29580 29297 30275 30420
subst 29268 29490 14846 29568 30421
mp 29240 29488 30422
intro 30423
intro 30424
gen 30425
gen 30426
gen 30427
gen 30428
gen 30429
mp 2981 29230 30430
intro 30431
+ 2908 1552
+ 2910 1555
= 30433 30434
imp 30435 89
all 30436
imp 30437 89
imp 30438 89
all 30439
imp 30440 89
= 681 285
imp 30442 89
all 30443
imp 30444 89
+ 127 253
+ 30446 679
= 30447 691
imp 30448 89
all 30449
imp 30450 89
imp 30451 89
all 30452
imp 30453 89
+ 30446 1293
= 30455 1305
imp 30456 89
all 30457
imp 30458 89
imp 30459 89
all 30460
imp 30461 89
imp 30454 30462
imp 30445 30463
+ 127 1293
= 30465 1305
imp 30466 89
all 30467
imp 30468 89
imp 30469 89
all 30470
imp 30471 89
imp 30472 24640
imp 12880 30473
all 30474
= 2390 127
imp 30476 89
all 30477
imp 30478 89
imp 545 12897
imp 30479 30480
all 30481
all 30482
spec 1691 142 3618
spec 30483 127 30484
spec 30475 14545 30485
spec 30464 802 30486
mp 2876 30487 3618
+ 2910 285
+ 30489 1552
= 30490 30434
imp 30491 89
all 30492
imp 30493 89
imp 30494 89
all 30495
imp 30496 89
+ 30489 1555
= 30433 30498
imp 30499 89
all 30500
imp 30501 89
imp 30502 89
all 30503
imp 30504 89
+ 2930 313
+ 30506 681
= 30447 30507
imp 30508 89
all 30509
imp 30510 89
imp 30511 89
all 30512
imp 30513 89
+ 30506 679
= 30515 691
imp 30516 89
all 30517
imp 30518 89
imp 30519 89
all 30520
imp 30521 89
imp 30522 30454
imp 30514 30523
+ 142 253
+ 30525 1293
= 30526 1296
imp 30527 89
all 30528
imp 30529 89
imp 30530 89
all 30531
imp 30532 89
= 30526 1305
imp 30534 89
all 30535
imp 30536 89
imp 30537 89
all 30538
imp 30539 89
imp 30472 30540
imp 30533 30541
all 30542
+ 802 127
= 12759 2413
imp 30545 89
all 30546
imp 30547 89
imp 30548 89
all 30549
imp 30550 89
= 12759 2421
imp 30552 89
all 30553
imp 30554 89
imp 30555 89
all 30556
imp 30557 89
imp 24640 30558
imp 30551 30559
all 30560
all 30561
spec 1681 127 3618
spec 30562 14545 30563
spec 30543 30544 30564
spec 30524 802 30565
+ 2892 253
+ 2896 253
= 30568 1
+ 802 2881
+ 253 127
+ 1939 30571
= 30572 1
refl 30544
law 30574
+ 1939 1
= 30572 30576
= 254 285
imp 30578 89
all 30579
imp 30580 89
imp 30581 2877
= 10401 253
imp 30583 89
all 30584
imp 30585 89
imp 30586 206
imp 30587 89
imp 30582 30588
imp 30589 89
imp 30590 30582
= 25 313
imp 30592 89
all 30593
imp 30594 89
= 8 285
imp 30595 30596
= 9813 17
imp 30598 89
all 30599
imp 30600 89
imp 30601 206
imp 30602 89
imp 30597 30603
imp 30604 89
imp 30605 30597
all 30606
spec 2840 127 3618
spec 30607 253 30608
spec 30591 17 30609
mp 2891 30610 3618
mp 2880 30611 3618
refl 30570
law 30613
subst 30577 2881 127 30612 30614
subst 30573 30544 30544 30575 30615
+ 51 2892
+ 51 30617
= 1 30572
+ 51 28996
+ 802 30620
+ 51 29016
+ 1939 30622
= 30623 1
+ 802 28996
+ 51 30625
+ 1939 29016
+ 51 30627
= 30628 246
+ 1939 246
+ 51 30576
= 30630 30631
+ 2910 8
+ 5 10106
= 30633 30634
all 30635
spec 34 802 3618
spec 30636 51 30637
spec 30632 17 30638
refl 30626
law 30640
subst 30629 30625 30617 30639 30641
spec 30632 28996 30638
subst 30624 30626 30618 30642 30643
= 30571 1
+ 6908 17
spec 7034 17 7040
+ 1 127
= 30571 30648
refl 2881
law 30650
subst 30649 253 6908 6959 30651
subst 30645 30646 30620 30647 30652
subst 30577 2881 30620 30653 30614
subst 30573 30621 30618 30644 30654
subst 30619 30570 30618 30655 30614
+ 2892 6908
+ 2896 6908
= 30658 1
+ 17 6908
+ 802 30660
+ 127 6908
+ 1939 30662
= 30663 30576
= 30662 1
+ 51 7533
+ 127 51
+ 51 30667
= 30668 246
= 128 30648
spec 15 17 3618
spec 30670 51 30671
refl 30666
law 30673
subst 30669 7533 28996 30672 30674
+ 127 246
+ 51 128
= 30676 30677
+ 142 8
+ 5 143
= 30679 30680
all 30681
spec 34 17 3618
spec 30682 51 30683
spec 30678 51 30684
subst 30665 30666 30620 30675 30685
refl 30661
law 30687
subst 30664 30660 30620 30686 30688
+ 2896 1
+ 1939 128
= 30690 30691
+ 2910 5
+ 30693 1
= 30694 30633
all 30695
spec 23 802 3618
spec 30696 17 30697
spec 30692 6908 30698
subst 30659 30661 30621 30689 30699
subst 30659 30621 30618 30644 30700
= 30568 30690
refl 30567
law 30703
subst 30702 253 6908 6959 30704
subst 30569 30657 30618 30701 30705
subst 30569 30618 30570 30656 30706
subst 30569 30570 30544 30616 30707
+ 17 679
+ 2930 285
+ 30710 253
+ 30711 681
= 30709 30712
imp 30713 89
all 30714
imp 30715 89
imp 30716 89
all 30717
imp 30718 89
refl 14545
law 30720
+ 253 1552
+ 253 1555
= 30722 30723
imp 30724 89
all 30725
imp 30726 89
imp 30727 89
all 30728
imp 30729 89
+ 2910 142
+ 30731 1555
= 23954 30732
imp 30733 89
all 30734
imp 30735 89
imp 30736 89
all 30737
imp 30738 89
+ 30710 681
= 2062 30740
imp 30741 89
all 30742
imp 30743 89
imp 30744 89
all 30745
imp 30746 89
= 29302 691
imp 30748 89
all 30749
imp 30750 89
imp 30751 89
all 30752
imp 30753 89
+ 30710 17
+ 30755 681
= 30447 30756
imp 30757 89
all 30758
imp 30759 89
imp 30760 89
all 30761
imp 30762 89
imp 30754 30763
imp 30747 30764
+ 2928 313
+ 30766 1295
= 12868 30767
imp 30768 89
all 30769
imp 30770 89
imp 30771 89
all 30772
imp 30773 89
+ 26585 1293
+ 30766 17
+ 30776 1295
= 30775 30777
imp 30778 89
all 30779
imp 30780 89
imp 30781 89
all 30782
imp 30783 89
imp 30472 30784
imp 30774 30785
all 30786
= 12881 2402
imp 30788 89
all 30789
imp 30790 89
imp 30791 89
all 30792
imp 30793 89
+ 2856 2388
+ 148 2390
= 30795 30796
imp 30797 89
all 30798
imp 30799 89
imp 30800 89
all 30801
imp 30802 89
imp 24640 30803
imp 30794 30804
all 30805
all 30806
= 12792 12097
imp 30808 89
all 30809
imp 30810 89
imp 30811 89
all 30812
imp 30813 89
+ 2856 3581
= 30815 28917
imp 30816 89
all 30817
imp 30818 89
imp 30819 89
all 30820
imp 30821 89
imp 12897 30822
imp 30814 30823
all 30824
all 30825
all 30826
spec 2871 127 3618
spec 30827 1 30828
spec 30807 2892 30829
spec 30787 253 30830
spec 30765 253 30831
= 1 2896
imp 2800 30833
+ 1555 5
= 30835 30731
imp 30836 89
all 30837
imp 30838 89
imp 30839 89
imp 627 30840
imp 30841 89
imp 2808 30842
imp 30843 89
imp 30834 30844
imp 30845 89
= 30709 30740
imp 30847 89
all 30848
imp 30849 89
imp 30850 89
all 30851
imp 30852 89
imp 30846 30853
= 1 30731
imp 507 30855
= 518 30710
imp 30857 89
all 30858
imp 30859 89
imp 30860 89
imp 517 30861
imp 30862 89
imp 513 30863
imp 30864 89
imp 30856 30865
imp 30866 89
+ 30766 489
= 659 30868
imp 30869 89
all 30870
imp 30871 89
imp 30872 89
all 30873
imp 30874 89
imp 30867 30875
all 30876
spec 670 2892 3618
spec 30877 127 30878
spec 30854 1 30879
mp 2907 30880 3618
mp 30739 30832 30881
= 30709 691
imp 30883 89
all 30884
imp 30885 89
imp 30886 89
all 30887
imp 30888 89
spec 2095 127 3618
spec 30889 253 30890
mp 30730 30882 30891
subst 30719 14545 14545 30721 30892
subst 30454 30567 30544 30708 30893
mp 30505 30566 30894
+ 1939 142
+ 30896 8513
+ 1939 537
= 30897 30898
imp 30899 89
all 30900
imp 30901 89
spec 30495 0 3618
+ 30544 3026
+ 802 3014
= 30904 30905
spec 30900 51 3618
= 30897 1
+ 1939 16397
= 1 30909
= 30909 30576
refl 30905
law 30912
subst 30911 3014 127 16403 30913
subst 30910 30905 30544 30914 30913
+ 30544 0
add0 30544
law 30917
+ 30896 1
= 30897 30919
mul0 127
law 30921
refl 30904
law 30923
subst 30920 3026 0 30922 30924
subst 30908 30916 30544 30918 30925
subst 30908 30544 30905 30915 30926
mp 30906 30907 30927
intro 30928
mp 30902 30903 30929
intro 30930
mp 30497 30895 30931
mp 30441 30488 30932
intro 30933
intro 30934
intro 30935
intro 30936
gen 30937
gen 30938
gen 30939
gen 30940
gen 30941
mp 2927 30432 30942
intro 30943
+ 26585 679
= 30945 2858
imp 30946 89
all 30947
imp 30948 89
imp 30949 89
all 30950
imp 30951 89
+ 26585 681
= 2857 30953
imp 30954 89
all 30955
imp 30956 89
imp 30957 89
all 30958
imp 30959 89
+ 313 142
+ 30961 1293
+ 285 142
+ 30963 1295
= 30962 30964
imp 30965 89
all 30966
imp 30967 89
imp 30968 89
all 30969
imp 30970 89
+ 30963 1293
= 30972 1305
imp 30973 89
all 30974
imp 30975 89
imp 30976 89
all 30977
imp 30978 89
= 30962 1305
imp 30980 89
all 30981
imp 30982 89
imp 30983 89
all 30984
imp 30985 89
imp 30979 30986
imp 30971 30987
+ 320 285
+ 30989 2388
= 30990 2413
imp 30991 89
all 30992
imp 30993 89
imp 30994 89
all 30995
imp 30996 89
= 30990 2421
imp 30998 89
all 30999
imp 31000 89
imp 31001 89
all 31002
imp 31003 89
imp 24640 31004
imp 30997 31005
all 31006
spec 24669 150 24670
spec 31007 18 31008
spec 30988 25 31009
+ 313 1293
= 31011 2222
imp 31012 89
all 31013
imp 31014 89
imp 31015 89
all 31016
imp 31017 89
+ 23806 1293
+ 285 17
+ 31020 1295
= 31019 31021
imp 31022 89
all 31023
imp 31024 89
imp 31025 89
all 31026
imp 31027 89
imp 31018 31028
+ 320 2388
= 31030 2413
imp 31031 89
all 31032
imp 31033 89
imp 31034 89
all 31035
imp 31036 89
+ 23827 2388
+ 1586 2390
= 31038 31039
imp 31040 89
all 31041
imp 31042 89
imp 31043 89
all 31044
imp 31045 89
imp 31037 31046
all 31047
+ 148 3581
+ 1586 1937
= 31049 31050
imp 31051 89
all 31052
imp 31053 89
imp 31054 89
all 31055
imp 31056 89
imp 24658 31057
all 31058
all 31059
spec 2854 142 3618
spec 31060 127 31061
spec 31048 17 31062
spec 31029 5 31063
mp 2061 31064 3618
mp 30960 31010 31065
= 12868 1296
imp 31067 89
all 31068
imp 31069 89
imp 31070 89
all 31071
imp 31072 89
+ 1551 1293
+ 1554 1295
= 31074 31075
imp 31076 89
all 31077
imp 31078 89
imp 31079 89
all 31080
imp 31081 89
imp 31073 31082
= 12881 2413
imp 31084 89
all 31085
imp 31086 89
imp 31087 89
all 31088
imp 31089 89
+ 17 285
+ 31091 2388
= 31092 24905
imp 31093 89
all 31094
imp 31095 89
imp 31096 89
all 31097
imp 31098 89
imp 31090 31099
all 31100
imp 24658 24923
all 31102
all 31103
spec 1581 142 3618
spec 31104 5 31105
spec 31101 1 31106
spec 31083 17 31107
mp 2069 31108 3618
mp 30952 31066 31109
intro 31110
intro 31111
gen 31112
gen 31113
gen 31114
gen 31115
gen 31116
mp 2872 30944 31117
intro 31118
* 313 17
+ 2856 31120
= 31121 30953
imp 31122 89
all 31123
imp 31124 89
spec 30969 5 3618
spec 31123 1 3618
= 31121 1
+ 1564 17
+ 285 31120
+ 31130 127
= 31131 1
+ 1565 17
+ 142 679
+ 31134 127
= 31135 1
+ 22386 1554
= 1 30945
= 30945 1
+ 1554 22386
+ 26391 2474
= 31141 1
+ 22386 127
+ 17 31143
+ 2474 1
+ 127 31145
+ 2474 128
= 31146 31147
spec 30682 22386 30683
spec 31148 127 31149
+ 127 22386
+ 17 31151
+ 142 2474
+ 127 31153
= 31154 128
spec 26589 22386 26590
refl 31152
law 31157
subst 31155 31151 31143 31156 31158
+ 26391 1
= 31160 26596
+ 26550 1
= 31162 30679
all 31163
spec 23 17 3618
spec 31164 127 31165
spec 31161 22386 31166
subst 31142 31152 31144 31159 31167
subst 31142 31144 31137 31150 31168
+ 26391 679
= 31170 31160
= 681 9827
spec 66 285 3618
spec 31172 1 31173
refl 1556
law 31175
subst 31171 1555 22386 31174 31176
+ 1 679
= 30945 31178
refl 2843
law 31180
subst 31179 1586 1554 26591 31181
subst 31139 1556 31140 31177 31182
subst 31139 31140 31137 31169 31183
subst 31138 2843 31137 31184 31181
+ 31143 17
+ 2474 142
+ 31187 127
= 31188 1
+ 22386 1586
+ 2474 26585
= 31191 31145
refl 31190
law 31193
subst 31192 1586 1554 26591 31194
+ 31187 1
+ 2474 143
= 31196 31197
* 17 320
+ 31199 5
+ 31200 1
+ 31199 8
= 31201 31202
all 31203
spec 23 22386 3618
spec 31204 127 31205
spec 31198 17 31206
subst 31189 31190 31137 31195 31207
= 31135 30648
= 31134 1
= 31134 143
refl 1565
law 31212
subst 31211 1555 22386 31174 31213
subst 31210 31151 31143 31156 31214
refl 31133
law 31216
subst 31209 1565 31143 31215 31217
subst 31136 31186 31137 31208 31218
subst 31136 31137 2843 31185 31219
= 31131 30648
refl 31129
law 31222
subst 31221 1564 1565 3618 31223
subst 31132 31133 2843 31220 31224
* 5 285
+ 31226 1551
= 1 31131
+ 31226 142
+ 31229 17
* 17 313
+ 31231 285
+ 31232 127
= 31233 1
+ 31226 148
+ 31231 2856
+ 31231 1
= 31236 31237
spec 10403 17 10404
refl 31235
law 31240
subst 31238 148 1551 31239 31241
+ 31232 1
+ 31231 10401
= 31243 31244
* 127 320
+ 31246 5
+ 31247 1
+ 31246 8
= 31248 31249
all 31250
spec 23 31226 3618
spec 31251 142 31252
spec 31245 17 31253
subst 31234 31235 31227 31242 31254
= 31130 1
+ 142 31226
spec 10403 31226 10404
= 31130 10401
spec 31172 5 31173
refl 1564
law 31261
subst 31259 1552 31226 31260 31262
subst 31256 31257 31229 31258 31263
subst 31221 1564 31229 31264 31223
subst 31132 31230 31227 31255 31265
subst 31228 31129 31227 31266 31223
+ 1551 31226
+ 127 285
+ 31269 31231
= 31270 1
+ 17 31229
+ 127 31237
+ 31231 128
= 31273 31274
spec 30682 31226 30683
spec 31275 142 31276
+ 17 31257
+ 285 31231
+ 127 31279
= 31280 128
refl 31278
law 31282
subst 31281 31257 31229 31258 31283
+ 31269 1
+ 127 10401
= 31285 31286
spec 31164 142 31165
spec 31287 31226 31288
subst 31271 31278 31272 31284 31289
subst 31271 31272 31227 31277 31290
+ 31269 31120
= 31292 31285
refl 1553
law 31294
subst 31293 1552 31226 31260 31295
+ 1 31120
= 31121 31297
refl 2842
law 31299
subst 31298 148 1551 31239 31300
subst 31128 1553 31268 31296 31301
subst 31128 31268 31227 31291 31302
subst 31128 31227 31129 31267 31303
subst 31128 31129 2843 31225 31304
mp 2844 31127 31305
intro 31306
mp 31125 31126 31307
intro 31308
mp 30971 3618 31309
intro 31310
gen 31311
mp 1568 3618 31312
intro 31313
dne 31314
mp 30960 3618 31315
intro 31316
gen 31317
mp 1571 3618 31318
intro 31319
dne 31320
intro 31321
gen 31322
gen 31323
gen 31324
gen 31325
mp 2855 31119 31326
intro 31327
mp 2833 3618 3618
intro 31329
intro 31330
mp 2836 3618 31331
intro 31332
dne 31333
mp 836 31334 3618
intro 31335
intro 31336
gen 31337
gen 31338
gen 31339
mp 2841 31328 31340
intro 31341
imp 3355 12712
all 31343
all 31344
= 293 1462
imp 31346 89
all 31347
imp 31348 89
+ 1467 142
= 17 31350
imp 31351 89
all 31352
imp 31353 89
imp 31354 89
imp 31349 31355
imp 31356 89
imp 31357 89
imp 31345 31358
imp 31359 89
imp 31360 89
imp 1920 31361
imp 31362 89
imp 31363 89
imp 12690 31364
imp 31365 89
imp 31366 89
all 31367
imp 31368 89
imp 31369 89
all 31370
imp 31371 89
imp 31372 89
all 31373
imp 31374 89
+ 2801 142
= 17 31376
imp 1885 31377
+ 802 285
= 1897 31379
imp 31380 89
all 31381
imp 31382 89
imp 31383 89
imp 1896 31384
imp 31385 89
imp 1892 31386
imp 31387 89
imp 31378 31388
imp 31389 89
imp 31390 89
imp 31375 31391
imp 31392 89
imp 31393 89
all 31394
imp 31395 89
= 293 3447
imp 31397 89
all 31398
imp 31399 89
+ 3452 142
= 17 31401
imp 31402 89
all 31403
imp 31404 89
imp 31405 89
imp 31400 31406
imp 31407 89
imp 31408 89
imp 3445 31409
imp 31410 89
imp 31411 89
imp 1920 31412
imp 31413 89
imp 31414 89
imp 3415 31415
imp 31416 89
imp 31417 89
all 31418
imp 31419 89
imp 31420 89
all 31421
imp 31422 89
imp 31423 89
all 31424
imp 31425 89
+ 2801 285
= 127 31427
imp 2621 31428
+ 1295 142
+ 802 313
= 31430 31431
imp 31432 89
all 31433
imp 31434 89
imp 31435 89
imp 2366 31436
imp 31437 89
imp 2626 31438
imp 31439 89
imp 31429 31440
imp 31441 89
imp 31442 89
imp 31426 31443
imp 31444 89
imp 31445 89
all 31446
imp 31447 89
= 293 1248
imp 31449 89
all 31450
imp 31451 89
+ 1253 142
= 17 31453
imp 31454 89
all 31455
imp 31456 89
imp 31457 89
imp 31452 31458
imp 31459 89
imp 31460 89
imp 10933 31461
imp 31462 89
imp 31463 89
imp 1920 31464
imp 31465 89
imp 31466 89
imp 10903 31467
imp 31468 89
imp 31469 89
all 31470
imp 31471 89
imp 31472 89
all 31473
imp 31474 89
imp 31475 89
all 31476
imp 31477 89
+ 2801 313
= 142 31479
imp 2707 31480
= 287 294
imp 31482 89
all 31483
imp 31484 89
+ 2390 285
= 31486 1926
imp 31487 89
all 31488
imp 31489 89
imp 31490 89
imp 31485 31491
imp 31492 89
imp 2712 31493
imp 31494 89
imp 31481 31495
imp 31496 89
imp 31497 89
imp 31478 31498
imp 31499 89
imp 31500 89
all 31501
imp 31502 89
* 1327 17
s 31504
= 7 31505
imp 31506 89
all 31507
imp 31508 89
* 1 31505
+ 31510 5
= 127 31511
imp 31512 89
all 31513
imp 31514 89
imp 31515 89
imp 31509 31516
imp 31517 89
imp 31518 89
all 31519
= 285 783
imp 31521 89
all 31522
imp 31523 89
imp 31524 89
imp 772 31525
imp 31526 89
imp 31527 89
all 31528
imp 31529 89
all 31530
spec 800 5 3618
spec 31531 1 31532
spec 798 142 31533
= 285 14034
imp 1925 31535
= 1328 301
imp 31537 89
all 31538
imp 31539 89
+ 1937 313
= 31541 2644
imp 31542 89
all 31543
imp 31544 89
imp 31545 89
imp 31540 31546
imp 31547 89
imp 1932 31548
imp 31549 89
imp 31536 31550
imp 31551 89
imp 31552 89
imp 14033 31553
imp 31554 89
imp 31555 89
all 31556
imp 31557 89
= 7 2110
imp 31559 89
all 31560
imp 31561 89
+ 2115 5
= 142 31563
imp 31564 89
all 31565
imp 31566 89
imp 31567 89
imp 31562 31568
imp 31569 89
imp 31570 89
imp 1951 31571
imp 31572 89
imp 31573 89
all 31574
= 1328 1327
imp 31576 89
all 31577
imp 31578 89
= 1246 1245
imp 31580 89
all 31581
imp 31582 89
= 7 1447
imp 31584 89
all 31585
imp 31586 89
+ 1452 5
= 142 31588
imp 31589 89
all 31590
imp 31591 89
imp 31592 89
imp 31587 31593
imp 31594 89
* 12609 142
s 31596
= 7 31597
imp 31598 89
all 31599
imp 31600 89
* 1 31597
+ 31602 5
= 285 31603
imp 31604 89
all 31605
imp 31606 89
imp 31607 89
imp 31601 31608
imp 31609 89
imp 31610 89
imp 2664 31611
imp 31612 89
imp 31613 89
all 31614
imp 31615 89
imp 31595 31616
imp 31583 31617
= 184 1227
imp 31619 89
all 31620
imp 31621 89
* 1952 285
s 31623
= 7 31624
imp 31625 89
all 31626
imp 31627 89
* 1 31624
+ 31629 5
= 313 31630
imp 31631 89
all 31632
imp 31633 89
imp 31634 89
imp 31628 31635
imp 31636 89
imp 31637 89
imp 2757 31638
imp 31639 89
imp 31640 89
all 31641
imp 31642 89
imp 1162 31643
imp 31622 31644
all 31645
spec 31646 285 3618
spec 31618 1 31647
spec 107 286 3618
mp 31579 31648 31649
mp 31518 31650 3618
= 313 14166
imp 2643 31652
= 1246 361
imp 31654 89
all 31655
imp 31656 89
+ 2651 320
= 31658 2734
imp 31659 89
all 31660
imp 31661 89
imp 31662 89
imp 31657 31663
imp 31664 89
imp 2650 31665
imp 31666 89
imp 31653 31667
imp 31668 89
imp 31669 89
imp 14165 31670
imp 31671 89
imp 31672 89
all 31673
imp 31674 89
imp 11084 11139
imp 31676 89
imp 31677 89
imp 1920 31678
imp 31679 89
imp 31680 89
imp 11054 31681
imp 31682 89
imp 31683 89
all 31684
imp 31685 89
imp 31686 89
all 31687
imp 31688 89
imp 31689 89
all 31690
imp 31691 89
= 285 1926
imp 1925 31693
= 31541 1940
imp 31695 89
all 31696
imp 31697 89
imp 31698 89
imp 31540 31699
imp 31700 89
imp 1932 31701
imp 31702 89
imp 31694 31703
imp 31704 89
imp 31705 89
imp 31692 31706
imp 31707 89
spec 31673 5 3618
= 313 1886
imp 2733 31710
= 14676 1886
imp 31712 89
all 31713
imp 31714 89
imp 31715 89
imp 14675 31716
imp 31717 89
imp 2740 31718
imp 31719 89
imp 31711 31720
imp 31721 89
imp 13579 31464
imp 31723 89
imp 31724 89
imp 31722 31725
imp 31726 89
imp 31727 89
all 31728
imp 31729 89
imp 31730 89
all 31731
imp 31732 89
spec 31690 142 3618
= 285 1886
imp 2643 31735
= 1328 361
imp 31737 89
all 31738
imp 31739 89
+ 2651 313
= 31741 1886
imp 31742 89
all 31743
imp 31744 89
imp 31745 89
imp 31740 31746
imp 31747 89
imp 2650 31748
imp 31749 89
imp 31736 31750
imp 31751 89
= 285 12658
imp 31753 89
all 31754
imp 31755 89
imp 31756 89
imp 12657 31757
imp 31758 89
= 320 783
imp 31760 89
all 31761
imp 31762 89
imp 31763 89
imp 772 31764
imp 31765 89
= 294 1960
imp 31767 89
all 31768
imp 31769 89
imp 31770 89
imp 1958 31771
imp 31772 89
imp 31773 89
imp 3436 31774
imp 31775 89
imp 31776 89
all 31777
imp 31778 89
imp 31766 31779
imp 365 31780
all 31781
all 31782
= 285 13872
imp 31784 89
all 31785
imp 31786 89
imp 31787 89
imp 13871 31788
imp 31789 89
imp 31790 89
imp 31783 31791
imp 31792 89
imp 31793 89
imp 31759 31794
imp 31795 89
imp 31796 89
imp 31752 31797
imp 31798 89
imp 31799 89
all 31800
imp 31801 89
spec 31731 127 3618
= 142 1886
imp 1925 31804
= 14041 1886
imp 31806 89
all 31807
imp 31808 89
imp 31809 89
imp 14040 31810
imp 31811 89
imp 1932 31812
imp 31813 89
imp 31805 31814
imp 31815 89
= 287 256
imp 31817 89
all 31818
imp 31819 89
+ 261 285
= 142 31821
imp 31822 89
all 31823
imp 31824 89
imp 31825 89
imp 31820 31826
imp 31827 89
= 7 838
imp 31829 89
all 31830
imp 31831 89
* 1 838
+ 31833 5
= 313 31834
imp 31835 89
all 31836
imp 31837 89
imp 31838 89
imp 31832 31839
imp 31840 89
* 1952 313
s 31842
= 7 31843
imp 31844 89
all 31845
imp 31846 89
* 1 31843
+ 31848 5
= 320 31849
imp 31850 89
all 31851
imp 31852 89
imp 31853 89
imp 31847 31854
imp 31855 89
imp 31856 89
imp 12706 31857
imp 31858 89
imp 31859 89
all 31860
imp 31861 89
imp 31841 31862
imp 3355 31863
all 31864
all 31865
= 184 1447
imp 31867 89
all 31868
imp 31869 89
+ 1452 17
= 142 31871
imp 31872 89
all 31873
imp 31874 89
imp 31875 89
imp 31870 31876
imp 31877 89
imp 31878 89
imp 31866 31879
imp 31880 89
imp 31881 89
imp 31828 31882
imp 31883 89
imp 31884 89
imp 31816 31885
imp 31886 89
spec 31800 17 3618
mp 31816 3618 3618
mp 31828 3618 3618
= 312 8010
imp 31891 89
all 31892
imp 31893 89
* 311 313
s 31895
= 7 31896
imp 31897 89
all 31898
imp 31899 89
* 1 31896
+ 31901 5
= 320 31902
imp 31903 89
all 31904
imp 31905 89
imp 31906 89
imp 31900 31907
imp 31908 89
* 2535 320
s 31910
= 7 31911
imp 31912 89
all 31913
imp 31914 89
* 1 31911
+ 31916 5
= 294 31917
imp 31918 89
all 31919
imp 31920 89
imp 31921 89
imp 31915 31922
imp 31923 89
imp 31924 89
imp 3436 31925
imp 31926 89
imp 31927 89
all 31928
imp 31929 89
imp 31909 31930
imp 31894 31931
* 1952 294
s 31933
= 7 31934
imp 31935 89
all 31936
imp 31937 89
* 1 31934
+ 31939 5
= 301 31940
imp 31941 89
all 31942
imp 31943 89
imp 31944 89
imp 31938 31945
imp 31946 89
imp 31947 89
imp 10924 31948
imp 31949 89
imp 31950 89
all 31951
imp 31952 89
imp 1115 31953
imp 14061 31954
all 31955
spec 31956 5 3618
spec 31932 1 31957
= 10680 1229
imp 31959 89
all 31960
imp 31961 89
= 7952 5
imp 31963 89
all 31964
imp 31965 89
= 312 5
imp 31967 89
all 31968
imp 31969 89
imp 31966 31970
imp 3403 31971
= 293 17
imp 31973 89
all 31974
imp 31975 89
= 293 5
imp 31977 89
all 31978
imp 31979 89
imp 123 31980
imp 31976 31981
all 31982
spec 140 6 3618
spec 31983 294 31984
spec 31972 1227 31985
mp 3355 31986 3618
spec 117 294 3618
mp 31962 31987 31988
mp 12574 31958 31989
mp 31841 31990 3618
intro 31991
intro 31992
gen 31993
gen 31994
mp 31866 3618 31995
mp 31878 31996 3618
intro 31997
mp 31881 31890 31998
intro 31999
mp 31884 31889 32000
intro 32001
mp 31887 31888 32002
intro 32003
mp 31802 31803 32004
intro 32005
mp 31733 31734 32006
intro 32007
mp 31692 3618 32008
= 1 1940
imp 2643 32010
+ 2910 301
= 2652 32012
imp 32013 89
all 32014
imp 32015 89
imp 32016 89
imp 369 32017
imp 32018 89
imp 2650 32019
imp 32020 89
imp 32011 32021
imp 32022 89
= 184 31597
imp 32024 89
all 32025
imp 32026 89
+ 31602 17
= 285 32028
imp 32029 89
all 32030
imp 32031 89
imp 32032 89
imp 32027 32033
imp 32034 89
imp 31610 119
imp 32035 32036
* 1329 285
s 32038
= 184 32039
imp 32040 89
all 32041
imp 32042 89
* 1 32039
+ 32044 17
= 313 32045
imp 32046 89
all 32047
imp 32048 89
imp 32049 89
imp 32043 32050
imp 32051 89
= 7 32039
imp 32053 89
all 32054
imp 32055 89
+ 32044 5
= 313 32057
imp 32058 89
all 32059
imp 32060 89
imp 32061 89
imp 32056 32062
imp 32063 89
imp 32064 119
imp 32052 32065
all 32066
= 184 31896
imp 32068 89
all 32069
imp 32070 89
+ 31901 17
= 320 32072
imp 32073 89
all 32074
imp 32075 89
imp 32076 89
imp 32071 32077
imp 32078 89
imp 31909 119
imp 32079 32080
all 32081
all 32082
= 294 915
imp 32084 89
all 32085
imp 32086 89
imp 32087 89
imp 913 32088
imp 32089 89
= 294 1035
imp 32091 89
all 32092
imp 32093 89
imp 32094 89
imp 1034 32095
imp 32096 89
imp 32097 119
imp 32090 32098
all 32099
all 32100
all 32101
spec 1048 127 3618
spec 32102 17 32103
spec 32083 1327 32104
spec 32067 1 32105
spec 32037 285 32106
mp 31570 32107 3618
mp 2123 32108 3618
subst 32023 1 285 32109 3618
mp 31705 32009 32110
intro 32111
mp 31708 31709 32112
intro 32113
intro 32114
mp 31570 3618 3618
intro 32116
intro 32117
mp 31572 3618 32118
intro 32119
dne 32120
mp 31570 32115 32121
intro 32122
mp 1951 3618 3618
intro 32124
intro 32125
mp 31572 3618 32126
intro 32127
dne 32128
mp 1951 32123 32129
intro 32130
mp 31573 32131 3618
mp 31675 3618 32132
intro 32133
gen 32134
mp 31575 31651 32135
intro 32136
dne 32137
mp 31558 3618 32138
intro 32139
gen 32140
mp 31520 31534 32141
intro 32142
dne 32143
intro 32144
mp 2688 3618 3618
intro 32146
intro 32147
mp 2690 3618 32148
intro 32149
dne 32150
mp 2688 32145 32151
intro 32152
mp 2673 3618 3618
intro 32154
intro 32155
mp 2690 3618 32156
intro 32157
dne 32158
mp 2673 32153 32159
intro 32160
mp 2691 3618 3618
intro 32162
intro 32163
mp 2693 3618 32164
intro 32165
dne 32166
mp 2691 32161 32167
intro 32168
mp 1920 3618 3618
intro 32170
intro 32171
mp 2693 3618 32172
intro 32173
dne 32174
mp 1920 32169 32175
intro 32176
mp 2694 3618 3618
intro 32178
intro 32179
mp 2696 3618 32180
intro 32181
dne 32182
mp 2694 32177 32183
intro 32184
mp 2638 3618 3618
intro 32186
intro 32187
mp 2696 3618 32188
intro 32189
dne 32190
mp 2638 32185 32191
intro 32192
mp 2697 32193 3618
mp 31503 3618 32194
intro 32195
gen 32196
mp 2699 3618 32197
intro 32198
dne 32199
mp 31448 3618 32200
intro 32201
gen 32202
mp 2702 3618 32203
intro 32204
dne 32205
mp 31396 3618 32206
intro 32207
gen 32208
mp 2705 3618 32209
intro 32210
dne 32211
intro 32212
gen 32213
gen 32214
gen 32215
gen 32216
mp 2832 31342 32217
intro 32218
* 5 301
s 32220
+ 32221 1
= 32222 2479
imp 32223 89
all 32224
imp 32225 89
+ 2484 32220
= 142 32227
imp 32228 89
all 32229
imp 32230 89
imp 32231 89
imp 32226 32232
imp 32233 89
imp 790 32234
imp 2732 32235
all 32236
all 32237
= 312 2768
imp 32239 89
all 32240
imp 32241 89
+ 2773 127
= 17 32243
imp 32244 89
all 32245
imp 32246 89
imp 32247 89
imp 32242 32248
imp 32249 89
imp 32250 89
imp 32238 32251
imp 32252 89
imp 32253 89
imp 2473 32254
imp 32255 89
imp 32256 89
all 32257
imp 32258 89
imp 32259 89
all 32260
imp 32261 89
= 17 26493
imp 32263 89
imp 32262 32264
imp 32265 89
imp 32266 89
all 32267
imp 32268 89
* 5 361
s 32270
+ 32271 1
= 32272 2479
imp 32273 89
all 32274
imp 32275 89
+ 2484 32270
= 142 32277
imp 32278 89
all 32279
imp 32280 89
imp 32281 89
imp 32276 32282
imp 32283 89
imp 790 32284
imp 3355 32285
all 32286
all 32287
= 312 1462
imp 32289 89
all 32290
imp 32291 89
+ 1467 127
= 17 32293
imp 32294 89
all 32295
imp 32296 89
imp 32297 89
imp 32292 32298
imp 32299 89
imp 32300 89
imp 32288 32301
imp 32302 89
imp 32303 89
imp 2473 32304
imp 32305 89
imp 32306 89
all 32307
imp 32308 89
imp 32309 89
all 32310
imp 32311 89
= 127 22386
imp 32313 89
imp 32312 32314
imp 32315 89
imp 32316 89
all 32317
imp 32318 89
* 286 17
s 32320
= 7 32321
imp 32322 89
all 32323
imp 32324 89
* 1 32321
+ 32326 5
= 127 32327
imp 32328 89
all 32329
imp 32330 89
imp 32331 89
imp 32325 32332
imp 32333 89
imp 32334 89
all 32335
spec 798 127 31533
* 5 377
s 32338
+ 32339 1
= 32340 2479
imp 32341 89
all 32342
imp 32343 89
+ 2484 32338
= 142 32345
imp 32346 89
all 32347
imp 32348 89
imp 32349 89
imp 32344 32350
imp 32351 89
imp 790 32352
imp 365 32353
all 32354
all 32355
imp 32356 13880
imp 32357 89
imp 32358 89
imp 2473 32359
imp 32360 89
imp 32361 89
all 32362
imp 32363 89
imp 32364 89
all 32365
imp 32366 89
= 142 9827
imp 32368 89
imp 32367 32369
imp 32370 89
imp 32371 89
all 32372
imp 32373 89
spec 32372 1 3618
= 142 2466
imp 32376 89
all 32377
imp 32378 89
imp 32379 89
imp 2465 32380
imp 32381 89
= 313 783
imp 32383 89
all 32384
imp 32385 89
imp 32386 89
imp 772 32387
imp 32388 89
= 313 32227
imp 32390 89
all 32391
imp 32392 89
imp 32393 89
imp 32226 32394
imp 32395 89
imp 32389 32396
imp 2732 32397
all 32398
all 32399
= 184 2768
imp 32401 89
all 32402
imp 32403 89
+ 2773 17
= 142 32405
imp 32406 89
all 32407
imp 32408 89
imp 32409 89
imp 32404 32410
imp 32411 89
imp 32412 89
imp 32400 32413
imp 32414 89
imp 32415 89
imp 32382 32416
imp 32417 89
imp 32418 89
all 32419
imp 32420 89
spec 32310 17 3618
s 10769
= 254 32423
imp 32424 89
all 32425
imp 32426 89
* 1 32423
+ 32428 51
= 127 32429
imp 32430 89
all 32431
imp 32432 89
imp 32433 89
imp 32427 32434
imp 32435 89
* 2477 142
s 32437
= 2565 32438
imp 32439 89
all 32440
imp 32441 89
* 1 32438
+ 32443 2563
= 285 32444
imp 32445 89
all 32446
imp 32447 89
imp 32448 89
imp 32442 32449
imp 32450 89
imp 1162 32451
imp 2377 32452
all 32453
all 32454
imp 32455 32335
imp 32456 89
imp 32457 89
imp 32436 32458
imp 32459 89
spec 32419 5 3618
mp 32436 3618 3618
= 312 1227
imp 32463 89
all 32464
imp 32465 89
= 7 841
imp 32467 89
all 32468
imp 32469 89
* 1 841
+ 32471 5
= 313 32472
imp 32473 89
all 32474
imp 32475 89
imp 32476 89
imp 32470 32477
imp 32478 89
= 32222 31624
imp 32480 89
all 32481
imp 32482 89
+ 31629 32220
= 313 32484
imp 32485 89
all 32486
imp 32487 89
imp 32488 89
imp 32483 32489
imp 32490 89
imp 32479 32491
imp 32466 32492
* 2477 313
s 32494
= 32272 32495
imp 32496 89
all 32497
imp 32498 89
* 1 32495
+ 32500 32270
= 320 32501
imp 32502 89
all 32503
imp 32504 89
imp 32505 89
imp 32499 32506
imp 32507 89
imp 971 32508
imp 12574 32509
all 32510
spec 32511 5 3618
spec 32493 1 32512
= 7822 1245
imp 32514 89
all 32515
imp 32516 89
= 6893 5
imp 32518 89
all 32519
imp 32520 89
imp 32521 31970
imp 2716 32522
spec 31983 313 31984
spec 32523 1327 32524
mp 2377 32525 3618
spec 117 313 3618
mp 32517 32526 32527
mp 2642 32513 32528
mp 1162 32529 3618
intro 32530
intro 32531
gen 32532
gen 32533
mp 32455 3618 32534
mp 32334 32535 3618
intro 32536
mp 32457 32462 32537
intro 32538
mp 32460 32461 32539
intro 32540
mp 32421 32422 32541
intro 32542
mp 32312 3618 32543
* 330 17
s 32545
= 2476 32546
imp 32547 89
all 32548
imp 32549 89
* 1 32546
+ 32551 2474
= 127 32552
imp 32553 89
all 32554
imp 32555 89
imp 32556 89
imp 32550 32557
imp 32558 89
= 293 32546
imp 32560 89
all 32561
imp 32562 89
+ 32551 142
= 127 32564
imp 32565 89
all 32566
imp 32567 89
imp 32568 89
imp 32563 32569
imp 32570 89
= 287 12027
imp 32572 89
all 32573
imp 32574 89
+ 12032 285
= 142 32576
imp 32577 89
all 32578
imp 32579 89
imp 32580 89
imp 32575 32581
imp 32582 89
= 7 12027
imp 32584 89
all 32585
imp 32586 89
+ 12032 5
= 142 32588
imp 32589 89
all 32590
imp 32591 89
imp 32592 89
imp 32587 32593
imp 32594 89
imp 32595 16902
imp 32583 32596
* 2108 142
s 32598
= 184 32599
imp 32600 89
all 32601
imp 32602 89
* 1 32599
+ 32604 17
= 285 32605
imp 32606 89
all 32607
imp 32608 89
imp 32609 89
imp 32603 32610
imp 32611 89
= 7 32599
imp 32613 89
all 32614
imp 32615 89
+ 32604 5
= 285 32617
imp 32618 89
all 32619
imp 32620 89
imp 32621 89
imp 32616 32622
imp 32623 89
imp 32624 119
imp 32612 32625
all 32626
= 184 841
imp 32628 89
all 32629
imp 32630 89
+ 32471 17
= 313 32632
imp 32633 89
all 32634
imp 32635 89
imp 32636 89
imp 32631 32637
imp 32638 89
imp 32479 119
imp 32639 32640
all 32641
all 32642
= 320 915
imp 32644 89
all 32645
imp 32646 89
imp 32647 89
imp 913 32648
imp 32649 89
= 320 1035
imp 32651 89
all 32652
imp 32653 89
imp 32654 89
imp 1034 32655
imp 32656 89
imp 32657 119
imp 32650 32658
all 32659
all 32660
all 32661
spec 1048 17 3618
spec 32662 5 32663
spec 32643 292 32664
spec 32627 127 32665
spec 32597 22386 32666
mp 32571 32667 3618
= 287 286
imp 32669 89
all 32670
imp 32671 89
* 1327 127
s 32673
= 7 32674
imp 32675 89
all 32676
imp 32677 89
* 1 32674
+ 32679 5
= 142 32680
imp 32681 89
all 32682
imp 32683 89
imp 32684 89
imp 32678 32685
imp 32686 89
= 2518 12027
imp 32688 89
all 32689
imp 32690 89
+ 12032 2516
= 142 32692
imp 32693 89
all 32694
imp 32695 89
imp 32696 89
imp 32691 32697
imp 32698 89
imp 32687 32699
imp 31579 32700
imp 2642 32452
all 32702
spec 32703 142 3618
spec 32701 1 32704
mp 32672 32705 10496
mp 32334 32706 3618
mp 32559 32668 32707
mp 32313 32544 32708
intro 32709
mp 32316 32375 32710
intro 32711
mp 32374 3618 32712
intro 32713
gen 32714
mp 32336 32337 32715
intro 32716
dne 32717
intro 32718
mp 2550 3618 3618
intro 32720
intro 32721
mp 2552 3618 32722
intro 32723
dne 32724
mp 2550 32719 32725
intro 32726
mp 2534 3618 3618
intro 32728
intro 32729
mp 2552 3618 32730
intro 32731
dne 32732
mp 2534 32727 32733
intro 32734
mp 2553 3618 3618
intro 32736
intro 32737
mp 2555 3618 32738
intro 32739
dne 32740
mp 2553 32735 32741
intro 32742
mp 2473 3618 3618
intro 32744
intro 32745
mp 2555 3618 32746
intro 32747
dne 32748
mp 2473 32743 32749
intro 32750
mp 2556 32751 3618
mp 32319 3618 32752
intro 32753
gen 32754
mp 2558 3618 32755
intro 32756
dne 32757
mp 32269 3618 32758
intro 32759
gen 32760
mp 2561 3618 32761
intro 32762
dne 32763
intro 32764
gen 32765
gen 32766
gen 32767
mp 2620 32219 32768
intro 32769
= 293 32423
imp 32771 89
all 32772
imp 32773 89
+ 32428 142
= 127 32775
imp 32776 89
all 32777
imp 32778 89
imp 32779 89
imp 32774 32780
imp 32781 89
= 7 32423
imp 32783 89
all 32784
imp 32785 89
+ 32428 5
= 127 32787
imp 32788 89
all 32789
imp 32790 89
imp 32791 89
imp 32786 32792
imp 32793 89
= 127 1
imp 32794 32795
imp 32782 32796
= 184 256
imp 32798 89
all 32799
imp 32800 89
+ 261 17
= 142 32802
imp 32803 89
all 32804
imp 32805 89
imp 32806 89
imp 32801 32807
imp 32808 89
= 7 256
imp 32810 89
all 32811
imp 32812 89
+ 261 5
= 142 32814
imp 32815 89
all 32816
imp 32817 89
imp 32818 89
imp 32813 32819
imp 32820 89
imp 32821 119
imp 32809 32822
all 32823
= 313 915
imp 32825 89
all 32826
imp 32827 89
imp 32828 89
imp 913 32829
imp 32830 89
= 313 1035
imp 32832 89
all 32833
imp 32834 89
imp 32835 89
imp 1034 32836
imp 32837 89
imp 32838 119
imp 32831 32839
all 32840
all 32841
all 32842
spec 1048 5 3618
spec 32843 1 32844
spec 1046 0 32845
spec 32824 17 32846
spec 32797 51 32847
mp 1920 32848 3618
mp 2473 32849 3618
intro 32850
mp 2498 3618 32172
intro 32852
dne 32853
mp 1920 32851 32854
intro 32855
mp 2496 3618 3618
intro 32857
intro 32858
mp 2498 3618 32859
intro 32860
dne 32861
mp 2496 32856 32862
intro 32863
mp 2499 3618 3618
intro 32865
intro 32866
mp 2501 3618 32867
intro 32868
dne 32869
mp 2499 32864 32870
intro 32871
mp 2501 3618 32746
intro 32873
dne 32874
mp 2473 32872 32875
intro 32876
mp 2502 32877 3618
mp 12466 3618 32878
intro 32879
gen 32880
mp 2504 3618 32881
intro 32882
dne 32883
mp 2356 3618 32884
intro 32885
gen 32886
mp 2507 3618 32887
intro 32888
dne 32889
intro 32890
gen 32891
gen 32892
mp 2511 32770 32893
intro 32894
imp 17605 3882
all 32896
all 32897
all 32898
all 32899
all 32900
= 1246 17613
imp 32902 89
all 32903
imp 32904 89
+ 17618 320
= 142 32906
imp 32907 89
all 32908
imp 32909 89
imp 32910 89
imp 32905 32911
imp 32912 89
imp 32913 17639
imp 32914 89
imp 32915 89
imp 32901 32916
imp 32917 89
imp 32918 89
imp 284 32919
imp 32920 89
imp 32921 89
imp 269 32922
imp 32923 89
imp 32924 89
all 32925
imp 32926 89
imp 32927 89
all 32928
imp 32929 89
imp 32930 89
all 32931
imp 32932 89
imp 32933 89
all 32934
imp 32935 89
imp 16984 9593
imp 32937 89
imp 32938 89
imp 284 32939
imp 32940 89
imp 32941 89
imp 269 32942
imp 32943 89
imp 32944 89
all 32945
imp 32946 89
imp 32947 89
all 32948
imp 32949 89
imp 32950 89
all 32951
imp 32952 89
imp 32953 89
all 32954
imp 32955 89
imp 14040 12171
imp 32957 89
+ 313 2651
= 12174 32959
imp 32960 89
all 32961
imp 32962 89
imp 32963 89
all 32964
imp 32965 89
imp 32966 12192
imp 32967 89
imp 32968 89
imp 32958 32969
imp 32970 89
imp 32971 89
imp 32956 32972
imp 32973 89
imp 32974 89
all 32975
imp 32976 89
imp 32977 89
all 32978
imp 32979 89
imp 32936 32980
imp 17706 3523
all 32982
all 32983
all 32984
all 32985
all 32986
imp 32987 17747
imp 32988 89
imp 32989 89
imp 284 32990
imp 32991 89
imp 32992 89
imp 269 32993
imp 32994 89
imp 32995 89
all 32996
imp 32997 89
imp 32998 89
all 32999
imp 33000 89
imp 33001 89
all 33002
imp 33003 89
imp 33004 89
all 33005
imp 33006 89
imp 17176 12292
imp 33008 89
imp 33009 89
all 33010
imp 33011 89
imp 33012 89
all 33013
imp 33014 89
imp 33007 33015
all 33016
imp 2101 3202
all 33018
all 33019
all 33020
all 33021
all 33022
imp 33023 2142
imp 33024 89
imp 33025 89
imp 284 33026
imp 33027 89
imp 33028 89
imp 269 33029
imp 33030 89
imp 33031 89
all 33032
imp 33033 89
imp 33034 89
all 33035
imp 33036 89
imp 33037 89
all 33038
imp 33039 89
imp 33040 89
all 33041
imp 33042 89
imp 1177 4307
all 33044
all 33045
all 33046
all 33047
all 33048
imp 33049 2190
imp 33050 89
imp 33051 89
imp 284 33052
imp 33053 89
imp 33054 89
imp 269 33055
imp 33056 89
imp 33057 89
all 33058
imp 33059 89
imp 33060 89
all 33061
imp 33062 89
imp 33063 89
all 33064
imp 33065 89
imp 33066 89
all 33067
imp 33068 89
= 293 377
imp 33070 89
all 33071
imp 33072 89
imp 9892 89
imp 33073 33074
imp 33075 89
= 17572 3050
imp 33077 89
all 33078
imp 33079 89
imp 33080 89
all 33081
imp 33082 89
= 17580 3062
imp 33084 89
all 33085
imp 33086 89
imp 33087 89
all 33088
imp 33089 89
imp 33090 89
imp 33083 33091
imp 33092 89
imp 33093 89
imp 33076 33094
imp 33095 89
imp 33096 89
imp 33069 33097
imp 33098 89
imp 33099 89
all 33100
imp 33101 89
imp 33102 89
all 33103
imp 33104 89
imp 33043 33105
all 33106
all 33107
spec 2259 285 3618
spec 33108 142 33109
spec 33017 5 33110
spec 32981 1 33111
mp 1383 33112 3618
imp 2377 89
imp 2370 33114
imp 33115 89
+ 18838 2388
= 33117 2402
imp 33118 89
all 33119
imp 33120 89
imp 33121 89
all 33122
imp 33123 89
+ 18847 2388
= 33125 2413
imp 33126 89
all 33127
imp 33128 89
imp 33129 89
all 33130
imp 33131 89
imp 33132 89
imp 33124 33133
imp 33134 89
imp 33135 89
imp 33116 33136
imp 33137 89
+ 2387 3581
= 33139 24270
imp 33140 89
all 33141
imp 33142 89
imp 33143 89
all 33144
imp 33145 89
+ 2400 3581
= 33147 12097
imp 33148 89
all 33149
imp 33150 89
imp 33151 89
all 33152
imp 33153 89
imp 33154 89
imp 33146 33155
imp 33156 89
imp 33157 89
imp 24269 33158
imp 33159 89
mp 24269 3618 3618
+ 2230 19011
+ 33162 3301
= 33163 32959
imp 33164 89
all 33165
imp 33166 89
imp 33167 89
all 33168
imp 33169 89
+ 17 2385
+ 33171 3301
= 33172 12175
imp 33173 89
all 33174
imp 33175 89
imp 33176 89
all 33177
imp 33178 89
imp 33179 89
imp 33170 33180
imp 33181 89
= 1 313
mp 16930 17446 3618
mp 16904 33184 17501
intro 33185
dne 33186
refl 285
law 33188
subst 33183 285 5 33187 33189
+ 389 2219
+ 33191 3301
= 33192 32959
imp 33193 89
all 33194
imp 33195 89
imp 33196 89
all 33197
imp 33198 89
+ 142 2230
+ 33200 3301
= 33201 12175
imp 33202 89
all 33203
imp 33204 89
imp 33205 89
all 33206
imp 33207 89
imp 33208 89
imp 33199 33209
imp 33210 89
mp 16904 33184 17477
intro 33212
dne 33213
subst 7985 142 1 33214 7987
subst 33211 1 142 33215 3618
subst 33182 5 285 33190 33216
mp 33157 33161 33217
intro 33218
intro 33219
mp 24279 3618 3618
intro 33221
intro 33222
mp 24281 3618 33223
intro 33224
dne 33225
mp 24279 33220 33226
intro 33227
intro 33161
intro 33229
mp 24281 3618 33230
intro 33231
dne 33232
mp 24269 33228 33233
intro 33234
mp 24282 3618 3618
intro 33236
intro 33237
mp 24284 3618 33238
intro 33239
dne 33240
mp 24282 33235 33241
intro 33242
mp 16930 3618 3618
intro 33244
intro 33245
mp 24284 3618 33246
intro 33247
dne 33248
mp 16930 33243 33249
intro 33250
mp 24285 33251 3618
mp 33160 3618 33252
intro 33253
gen 33254
mp 24287 3618 33255
intro 33256
dne 33257
mp 33138 3618 33258
intro 33259
gen 33260
mp 24290 33113 33261
intro 33262
dne 33263
intro 33264
intro 33265
gen 33266
gen 33267
gen 33268
gen 33269
gen 33270
gen 33271
mp 2461 32895 33272
intro 33273
imp 1326 16538
imp 33275 89
imp 33276 89
imp 284 33277
imp 33278 89
imp 33279 89
imp 269 33280
imp 33281 89
imp 33282 89
all 33283
imp 33284 89
imp 33285 89
all 33286
imp 33287 89
imp 33288 89
all 33289
imp 33290 89
imp 33291 89
all 33292
imp 33293 89
imp 1383 637
imp 33294 33295
all 33296
all 33297
all 33298
all 33299
imp 2448 33300
all 33301
imp 12430 13678
imp 33303 89
imp 33304 89
imp 284 33305
imp 33306 89
imp 33307 89
imp 269 33308
imp 33309 89
imp 33310 89
all 33311
imp 33312 89
imp 33313 89
all 33314
imp 33315 89
imp 33316 89
all 33317
imp 33318 89
imp 33319 89
all 33320
imp 33321 89
imp 24140 637
imp 33322 33323
all 33324
all 33325
all 33326
all 33327
ind 2448
imp 12475 12445
imp 33330 89
imp 33331 89
imp 284 33332
imp 33333 89
imp 33334 89
imp 269 33335
imp 33336 89
imp 33337 89
all 33338
imp 33339 89
imp 33340 89
all 33341
imp 33342 89
imp 33343 89
all 33344
imp 33345 89
imp 33346 89
all 33347
imp 33348 89
imp 33349 12468
imp 13369 2335
imp 33351 89
imp 33352 89
imp 284 33353
imp 33354 89
imp 33355 89
imp 269 33356
imp 33357 89
imp 33358 89
all 33359
imp 33360 89
imp 33361 89
all 33362
imp 33363 89
imp 33364 89
all 33365
imp 33366 89
imp 33367 89
all 33368
imp 33369 89
imp 33370 2358
all 33371
spec 2361 142 3618
spec 33372 5 33373
spec 33350 1 33374
mp 24140 33375 3618
mp 2357 33376 12541
intro 33377
dne 33378
subst 508 5 51 33379 7471
imp 12475 16788
imp 33381 89
imp 33382 89
imp 284 33383
imp 33384 89
imp 33385 89
imp 269 33386
imp 33387 89
imp 33388 89
all 33389
imp 33390 89
imp 33391 89
all 33392
imp 33393 89
imp 33394 89
all 33395
imp 33396 89
imp 33397 89
all 33398
imp 33399 89
imp 33400 16810
spec 33372 127 33373
spec 33401 17 33402
mp 33322 33403 3618
mp 16773 33404 16872
intro 33405
dne 33406
subst 16902 51 5 33380 33407
mp 633 3618 33408
mp 2357 33376 12531
intro 33410
dne 33411
subst 12398 1 0 33412 5111
mp 16773 33404 16840
intro 33414
dne 33415
subst 32795 0 1 33413 33416
mp 634 33409 33417
intro 33418
intro 33419
intro 33420
gen 33421
gen 33422
gen 33423
gen 33424
mp 33328 33329 33425
imp 31485 89
imp 12083 33427
imp 33428 89
+ 313 1937
= 12096 33430
imp 33431 89
all 33432
imp 33433 89
imp 33434 89
all 33435
imp 33436 89
imp 33437 89
imp 12095 33438
imp 33439 89
imp 33440 89
imp 33429 33441
imp 33442 89
imp 33443 89
imp 16930 33444
imp 33445 89
imp 33446 89
all 33447
imp 33448 89
imp 33449 89
all 33450
imp 32901 17642
imp 33452 89
imp 33453 89
imp 284 33454
imp 33455 89
imp 33456 89
imp 269 33457
imp 33458 89
imp 33459 89
all 33460
imp 33461 89
imp 33462 89
all 33463
imp 33464 89
imp 33465 89
all 33466
imp 33467 89
imp 33468 89
all 33469
imp 33470 89
= 1246 301
imp 33472 89
all 33473
imp 33474 89
imp 33475 12171
imp 33476 89
= 12174 17507
imp 33478 89
all 33479
imp 33480 89
imp 33481 89
all 33482
imp 33483 89
imp 33484 12192
imp 33485 89
imp 33486 89
imp 33477 33487
imp 33488 89
imp 33489 89
imp 32956 33490
imp 33491 89
imp 33492 89
all 33493
imp 33494 89
imp 33495 89
all 33496
imp 33497 89
imp 33471 33498
spec 33017 127 33110
spec 33499 17 33500
mp 33294 33501 3618
= 142 17
imp 633 89
imp 33503 33504
imp 33505 89
= 285 127
imp 33503 89
imp 33507 33508
imp 33509 89
imp 6824 89
imp 31740 33511
imp 33512 89
+ 320 380
= 12268 33514
imp 33515 89
all 33516
imp 33517 89
imp 33518 89
all 33519
imp 33520 89
= 12277 9974
imp 33522 89
all 33523
imp 33524 89
imp 33525 89
all 33526
imp 33527 89
imp 33528 89
imp 33521 33529
imp 33530 89
imp 33531 89
imp 33513 33532
imp 33533 89
imp 33534 89
imp 17176 33535
imp 33536 89
imp 33537 89
all 33538
imp 33539 89
imp 33540 89
all 33541
= 1228 17715
imp 33543 89
all 33544
imp 33545 89
+ 17720 294
= 142 33547
imp 33548 89
all 33549
imp 33550 89
imp 33551 89
imp 33546 33552
imp 33553 89
= 1246 17730
imp 33555 89
all 33556
imp 33557 89
+ 17735 320
= 17 33559
imp 33560 89
all 33561
imp 33562 89
imp 33563 89
imp 33558 33564
imp 33565 89
imp 33566 89
imp 33554 33567
imp 33568 89
imp 33569 89
imp 32987 33570
imp 33571 89
imp 33572 89
imp 284 33573
imp 33574 89
imp 33575 89
imp 269 33576
imp 33577 89
imp 33578 89
all 33579
imp 33580 89
imp 33581 89
all 33582
imp 33583 89
imp 33584 89
all 33585
imp 33586 89
imp 33587 89
all 33588
imp 33589 89
= 287 20017
imp 33591 89
all 33592
imp 33593 89
imp 33594 3202
all 33595
all 33596
all 33597
all 33598
all 33599
s 2097
* 33601 127
s 33602
= 4606 33603
imp 33604 89
all 33605
imp 33606 89
* 1 33603
+ 33608 301
= 142 33609
imp 33610 89
all 33611
imp 33612 89
imp 33613 89
imp 33607 33614
imp 33615 89
* 33601 5
s 33617
= 287 33618
imp 33619 89
all 33620
imp 33621 89
* 1 33618
+ 33623 285
= 17 33624
imp 33625 89
all 33626
imp 33627 89
imp 33628 89
imp 33622 33629
imp 33630 89
imp 33631 89
imp 33616 33632
imp 33633 89
imp 33634 89
imp 33600 33635
imp 33636 89
imp 33637 89
imp 284 33638
imp 33639 89
imp 33640 89
imp 269 33641
imp 33642 89
imp 33643 89
all 33644
imp 33645 89
imp 33646 89
all 33647
imp 33648 89
imp 33649 89
all 33650
imp 33651 89
imp 33652 89
all 33653
imp 33654 89
imp 14675 33074
imp 33656 89
+ 294 3049
= 17572 33658
imp 33659 89
all 33660
imp 33661 89
imp 33662 89
all 33663
imp 33664 89
imp 33665 33091
imp 33666 89
imp 33667 89
imp 33657 33668
imp 33669 89
imp 33670 89
imp 17272 33671
imp 33672 89
imp 33673 89
all 33674
imp 33675 89
imp 33676 89
all 33677
imp 33678 89
imp 33655 33679
s 3160
= 287 33681
imp 33682 89
all 33683
imp 33684 89
imp 33685 4198
all 33686
all 33687
all 33688
all 33689
all 33690
s 5519
* 33692 127
s 33693
= 1328 33694
imp 33695 89
all 33696
imp 33697 89
* 1 33694
+ 33699 313
= 142 33700
imp 33701 89
all 33702
imp 33703 89
imp 33704 89
imp 33698 33705
imp 33706 89
* 33692 5
s 33708
= 287 33709
imp 33710 89
all 33711
imp 33712 89
* 1 33709
+ 33714 285
= 17 33715
imp 33716 89
all 33717
imp 33718 89
imp 33719 89
imp 33713 33720
imp 33721 89
imp 33722 89
imp 33707 33723
imp 33724 89
imp 33725 89
imp 33691 33726
imp 33727 89
imp 33728 89
imp 284 33729
imp 33730 89
imp 33731 89
imp 269 33732
imp 33733 89
imp 33734 89
all 33735
imp 33736 89
imp 33737 89
all 33738
imp 33739 89
imp 33740 89
all 33741
imp 33742 89
imp 33743 89
all 33744
imp 33745 89
= 293 1393
imp 33747 89
all 33748
imp 33749 89
imp 33750 17667
imp 33751 89
= 17670 18739
imp 33753 89
all 33754
imp 33755 89
imp 33756 89
all 33757
imp 33758 89
imp 33759 17687
imp 33760 89
imp 33761 89
imp 33752 33762
imp 33763 89
imp 33764 89
imp 17388 33765
imp 33766 89
imp 33767 89
all 33768
imp 33769 89
imp 33770 89
all 33771
imp 33772 89
imp 33746 33773
all 33774
imp 2101 4307
all 33776
all 33777
all 33778
all 33779
all 33780
imp 33781 2142
imp 33782 89
imp 33783 89
imp 284 33784
imp 33785 89
imp 33786 89
imp 269 33787
imp 33788 89
imp 33789 89
all 33790
imp 33791 89
imp 33792 89
all 33793
imp 33794 89
imp 33795 89
all 33796
imp 33797 89
imp 33798 89
all 33799
imp 33800 89
imp 17433 17818
imp 33802 89
imp 33803 89
all 33804
imp 33805 89
imp 33806 89
all 33807
imp 33808 89
imp 33801 33809
all 33810
all 33811
spec 2259 320 3618
spec 33812 313 33813
spec 33775 127 33814
spec 33680 17 33815
mp 33590 33816 3618
= 313 142
imp 33507 89
imp 33818 33819
imp 33820 89
= 320 285
imp 33818 89
imp 33822 33823
imp 33824 89
= 379 33514
imp 33826 89
all 33827
imp 33828 89
imp 33829 89
all 33830
imp 33831 89
= 391 9974
imp 33833 89
all 33834
imp 33835 89
imp 33836 89
all 33837
imp 33838 89
imp 33839 89
imp 33832 33840
imp 33841 89
+ 301 380
= 379 33843
imp 33844 89
all 33845
imp 33846 89
imp 33847 89
all 33848
imp 33849 89
+ 294 380
= 391 33851
imp 33852 89
all 33853
imp 33854 89
imp 33855 89
all 33856
imp 33857 89
imp 33858 89
imp 33850 33859
imp 33860 89
= 1228 361
imp 33862 89
all 33863
imp 33864 89
imp 31657 89
imp 33865 33866
imp 33867 89
= 4606 377
imp 33869 89
all 33870
imp 33871 89
= 1228 377
imp 33873 89
all 33874
imp 33875 89
imp 33876 89
imp 33872 33877
imp 33878 89
imp 14675 9893
imp 33880 89
+ 18838 3047
= 33882 23701
imp 33883 89
all 33884
imp 33885 89
imp 33886 89
all 33887
imp 33888 89
+ 18847 3047
+ 301 3049
= 33890 33891
imp 33892 89
all 33893
imp 33894 89
imp 33895 89
all 33896
imp 33897 89
imp 33898 89
imp 33889 33899
imp 33900 89
= 33882 33658
imp 33902 89
all 33903
imp 33904 89
imp 33905 89
all 33906
imp 33907 89
= 33890 3109
imp 33909 89
all 33910
imp 33911 89
imp 33912 89
all 33913
imp 33914 89
imp 33915 89
imp 33908 33916
imp 33917 89
= 294 313
= 320 1
imp 33920 89
imp 33919 33921
imp 33922 89
imp 33918 33923
imp 33901 33924
imp 33881 33925
imp 33879 33926
= 8011 1393
imp 33928 89
all 33929
imp 33930 89
= 4606 1393
imp 33932 89
all 33933
imp 33934 89
imp 33935 89
imp 33931 33936
imp 33937 89
+ 2387 2272
= 33939 23710
imp 33940 89
all 33941
imp 33942 89
imp 33943 89
all 33944
imp 33945 89
+ 2400 2272
+ 361 2274
= 33947 33948
imp 33949 89
all 33950
imp 33951 89
imp 33952 89
all 33953
imp 33954 89
imp 33955 89
imp 33946 33956
imp 33957 89
= 33939 2275
imp 33959 89
all 33960
imp 33961 89
imp 33962 89
all 33963
imp 33964 89
= 33947 2284
imp 33966 89
all 33967
imp 33968 89
imp 33969 89
all 33970
imp 33971 89
imp 33972 89
imp 33965 33973
imp 33974 89
= 301 5
imp 16390 89
imp 33976 33977
imp 33978 89
imp 33975 33979
imp 33958 33980
imp 2271 33981
imp 33938 33982
all 33983
= 5249 1398
imp 33985 89
all 33986
imp 33987 89
imp 33988 17792
imp 33989 89
+ 19012 1410
= 33991 23730
imp 33992 89
all 33993
imp 33994 89
imp 33995 89
all 33996
imp 33997 89
+ 19022 1410
= 33999 5442
imp 34000 89
all 34001
imp 34002 89
imp 34003 89
all 34004
imp 34005 89
imp 34006 89
imp 33998 34007
imp 34008 89
= 33991 1413
imp 34010 89
all 34011
imp 34012 89
imp 34013 89
all 34014
imp 34015 89
= 33999 1422
imp 34017 89
all 34018
imp 34019 89
imp 34020 89
all 34021
imp 34022 89
imp 34023 89
imp 34016 34024
imp 34025 89
= 361 5
imp 34027 635
imp 34028 89
imp 34026 34029
imp 34009 34030
imp 1409 34031
imp 33990 34032
all 34033
all 34034
+ 3075 5044
= 34036 17889
imp 34037 89
all 34038
imp 34039 89
imp 34040 89
all 34041
imp 34042 89
+ 3086 5044
= 34044 17898
imp 34045 89
all 34046
imp 34047 89
imp 34048 89
all 34049
imp 34050 89
imp 34051 89
imp 34043 34052
imp 34053 89
= 34036 5097
imp 34055 89
all 34056
imp 34057 89
imp 34058 89
all 34059
imp 34060 89
= 34044 5047
imp 34062 89
all 34063
imp 34064 89
imp 34065 89
all 34066
imp 34067 89
imp 34068 89
imp 34061 34069
imp 34070 89
imp 34071 637
imp 34054 34072
imp 7237 34073
imp 17887 34074
all 34075
all 34076
all 34077
+ 4205 2386
+ 34079 1191
= 34080 18453
imp 34081 89
all 34082
imp 34083 89
imp 34084 89
all 34085
imp 34086 89
+ 361 2399
+ 34088 1191
= 34089 7750
imp 34090 89
all 34091
imp 34092 89
imp 34093 89
all 34094
imp 34095 89
imp 34096 89
imp 34087 34097
imp 34098 89
= 34080 1194
imp 34100 89
all 34101
imp 34102 89
imp 34103 89
all 34104
imp 34105 89
= 34089 1203
imp 34107 89
all 34108
imp 34109 89
imp 34110 89
all 34111
imp 34112 89
imp 34113 89
imp 34106 34114
imp 34115 89
imp 34116 637
imp 34099 34117
imp 1189 34118
imp 18451 34119
all 34120
all 34121
all 34122
all 34123
+ 2387 3853
= 34125 18540
imp 34126 89
all 34127
imp 34128 89
imp 34129 89
all 34130
imp 34131 89
+ 2400 3853
= 34133 7773
imp 34134 89
all 34135
imp 34136 89
imp 34137 89
all 34138
imp 34139 89
imp 34140 89
imp 34132 34141
imp 34142 89
= 34125 3856
imp 34144 89
all 34145
imp 34146 89
imp 34147 89
all 34148
imp 34149 89
= 34133 3865
imp 34151 89
all 34152
imp 34153 89
imp 34154 89
all 34155
imp 34156 89
imp 34157 89
imp 34150 34158
imp 34159 89
imp 34160 637
imp 34143 34161
imp 3852 34162
imp 18538 34163
all 34164
all 34165
all 34166
all 34167
all 34168
spec 2441 301 3618
spec 34169 127 34170
spec 34124 17 34171
spec 34078 320 34172
spec 34035 313 34173
spec 33984 285 34174
spec 33927 142 34175
mp 33868 34176 3618
mp 33513 34177 3618
mp 33861 34178 3618
+ 2230 18837
+ 34180 3047
= 34181 33658
imp 34182 89
all 34183
imp 34184 89
imp 34185 89
all 34186
imp 34187 89
+ 17 373
+ 34189 3047
= 34190 3077
imp 34191 89
all 34192
imp 34193 89
imp 34194 89
all 34195
imp 34196 89
imp 34197 89
imp 34188 34198
imp 34199 89
imp 17080 19677
imp 34201 89
imp 34202 89
imp 284 34203
imp 34204 89
imp 34205 89
imp 269 34206
imp 34207 89
imp 34208 89
all 34209
imp 34210 89
imp 34211 89
all 34212
imp 34213 89
imp 34214 89
all 34215
imp 34216 89
imp 34217 89
all 34218
imp 34219 89
imp 17189 19712
imp 34221 89
imp 34222 89
imp 284 34223
imp 34224 89
imp 34225 89
imp 269 34226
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
= 1246 9161
imp 34241 89
all 34242
imp 34243 89
+ 9166 320
= 142 34245
imp 34246 89
all 34247
imp 34248 89
imp 34249 89
imp 34244 34250
imp 34251 89
imp 34252 17249
imp 34253 89
imp 34254 89
imp 17189 34255
imp 34256 89
imp 34257 89
imp 284 34258
imp 34259 89
imp 34260 89
imp 269 34261
imp 34262 89
imp 34263 89
all 34264
imp 34265 89
imp 34266 89
all 34267
imp 34268 89
imp 34269 89
all 34270
imp 34271 89
imp 34272 89
all 34273
imp 34274 89
imp 32795 89
imp 33503 34276
imp 34277 89
imp 34275 34278
imp 34240 34279
imp 17289 19813
imp 34281 89
imp 34282 89
imp 284 34283
imp 34284 89
imp 34285 89
imp 269 34286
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
imp 34297 89
all 34298
imp 34299 89
imp 16904 89
imp 17388 34301
imp 34300 34302
all 34303
imp 19857 4796
all 34305
all 34306
all 34307
all 34308
all 34309
imp 34310 19894
imp 34311 89
imp 34312 89
imp 284 34313
imp 34314 89
imp 34315 89
imp 269 34316
imp 34317 89
imp 34318 89
all 34319
imp 34320 89
imp 34321 89
all 34322
imp 34323 89
imp 34324 89
all 34325
imp 34326 89
imp 34327 89
all 34328
imp 34329 89
= 1328 19865
imp 34331 89
all 34332
imp 34333 89
+ 19870 313
= 142 34335
imp 34336 89
all 34337
imp 34338 89
imp 34339 89
imp 34334 34340
imp 34341 89
= 287 15375
imp 34343 89
all 34344
imp 34345 89
+ 15380 285
= 17 34347
imp 34348 89
all 34349
imp 34350 89
imp 34351 89
imp 34346 34352
imp 34353 89
imp 34354 89
imp 34342 34355
imp 34356 89
imp 34357 89
imp 34310 34358
imp 34359 89
imp 34360 89
imp 284 34361
imp 34362 89
imp 34363 89
imp 269 34364
imp 34365 89
imp 34366 89
all 34367
imp 34368 89
imp 34369 89
all 34370
imp 34371 89
imp 34372 89
all 34373
imp 34374 89
imp 34375 89
all 34376
imp 34377 89
imp 8170 635
imp 34379 89
imp 34378 34380
imp 34330 34381
all 34382
all 34383
imp 20010 5512
all 34385
all 34386
all 34387
all 34388
all 34389
imp 34390 20051
imp 34391 89
imp 34392 89
imp 284 34393
imp 34394 89
imp 34395 89
imp 269 34396
imp 34397 89
imp 34398 89
all 34399
imp 34400 89
imp 34401 89
all 34402
imp 34403 89
imp 34404 89
all 34405
imp 34406 89
imp 34407 89
all 34408
imp 34409 89
= 1328 20019
imp 34411 89
all 34412
imp 34413 89
+ 20024 313
= 142 34415
imp 34416 89
all 34417
imp 34418 89
imp 34419 89
imp 34414 34420
imp 34421 89
= 287 20034
imp 34423 89
all 34424
imp 34425 89
+ 20039 285
= 17 34427
imp 34428 89
all 34429
imp 34430 89
imp 34431 89
imp 34426 34432
imp 34433 89
imp 34434 89
imp 34422 34435
imp 34436 89
imp 34437 89
imp 34390 34438
imp 34439 89
imp 34440 89
imp 284 34441
imp 34442 89
imp 34443 89
imp 269 34444
imp 34445 89
imp 34446 89
all 34447
imp 34448 89
imp 34449 89
all 34450
imp 34451 89
imp 34452 89
all 34453
imp 34454 89
imp 34455 89
all 34456
imp 34457 89
imp 34458 637
imp 34410 34459
all 34460
all 34461
all 34462
spec 34463 127 3618
spec 34384 17 34464
spec 34304 5 34465
spec 34280 1 34466
mp 34220 34467 3618
mp 17176 34468 3618
mp 633 3618 3618
intro 34470
intro 34471
mp 636 34469 34472
intro 34473
dne 34474
subst 16869 127 5 34475 16877
+ 33191 3047
= 34477 33658
imp 34478 89
all 34479
imp 34480 89
imp 34481 89
all 34482
imp 34483 89
+ 33200 3047
= 34485 3077
imp 34486 89
all 34487
imp 34488 89
imp 34489 89
all 34490
imp 34491 89
imp 34492 89
imp 34484 34493
imp 34494 89
mp 634 3618 3618
intro 34496
intro 34497
mp 636 34469 34498
intro 34499
dne 34500
subst 483 17 1 34501 16845
subst 34495 1 17 34502 3618
subst 34200 5 127 34476 34503
mp 33842 34179 34504
intro 34505
mp 33531 3618 3618
intro 34507
intro 34508
mp 33533 3618 34509
intro 34510
dne 34511
mp 33531 34506 34512
intro 34513
mp 33513 3618 3618
intro 34515
intro 34516
mp 33533 3618 34517
intro 34518
dne 34519
mp 33513 34514 34520
intro 34521
mp 33534 3618 3618
intro 34523
intro 34524
mp 33536 3618 34525
intro 34526
dne 34527
mp 33534 34522 34528
intro 34529
mp 17176 3618 3618
intro 34531
intro 34532
mp 33536 3618 34533
intro 34534
dne 34535
mp 17176 34530 34536
intro 34537
mp 33537 34538 3618
mp 33825 3618 34539
intro 34540
gen 34541
mp 33539 3618 34542
intro 34543
dne 34544
mp 33821 3618 34545
intro 34546
gen 34547
mp 33542 33817 34548
intro 34549
dne 34550
intro 34551
mp 33440 3618 3618
intro 34553
intro 34554
mp 33442 3618 34555
intro 34556
dne 34557
mp 33440 34552 34558
intro 34559
mp 33429 3618 3618
intro 34561
intro 34562
mp 33442 3618 34563
intro 34564
dne 34565
mp 33429 34560 34566
intro 34567
mp 33443 3618 3618
intro 34569
intro 34570
mp 33445 3618 34571
intro 34572
dne 34573
mp 33443 34568 34574
intro 34575
mp 33445 3618 33246
intro 34577
dne 34578
mp 16930 34576 34579
intro 34580
mp 33446 34581 3618
mp 33510 3618 34582
intro 34583
gen 34584
mp 33448 3618 34585
intro 34586
dne 34587
mp 33506 3618 34588
intro 34589
gen 34590
mp 33451 33502 34591
intro 34592
dne 34593
intro 34594
intro 34595
gen 34596
gen 34597
gen 34598
gen 34599
intro 34600
gen 34601
mp 33302 33426 34602
gen 34603
mp 2450 33274 34604
intro 34605
= 24729 12802
imp 34607 89
all 34608
imp 34609 89
imp 34610 89
all 34611
imp 34612 89
imp 11777 16902
imp 31485 34614
imp 34613 34615
imp 1936 119
imp 3355 34617
imp 12834 34618
all 34619
spec 1627 313 3618
spec 34620 127 34621
spec 34616 5 34622
+ 19012 1937
= 24729 34624
imp 34625 89
all 34626
imp 34627 89
imp 34628 89
all 34629
imp 34630 89
+ 19012 3581
= 34632 12802
imp 34633 89
all 34634
imp 34635 89
imp 34636 89
all 34637
imp 34638 89
imp 34639 34613
imp 34631 34640
+ 320 3301
= 34642 3303
imp 34643 89
all 34644
imp 34645 89
imp 34646 89
all 34647
imp 34648 89
= 34642 3315
imp 34650 89
all 34651
imp 34652 89
imp 34653 89
all 34654
imp 34655 89
imp 12834 34656
imp 34649 34657
all 34658
spec 12863 127 12864
spec 34659 376 34660
spec 34641 5 34661
= 13042 34624
imp 34663 89
all 34664
imp 34665 89
imp 34666 89
all 34667
imp 34668 89
imp 34639 34669
= 10561 3303
imp 34671 89
all 34672
imp 34673 89
imp 34674 89
all 34675
imp 34676 89
imp 12834 34677
all 34678
spec 557 313 3618
spec 34679 376 34680
spec 34670 127 34681
mp 2398 3618 3618
intro 34683
intro 34684
mp 2411 3618 34685
intro 34686
dne 34687
mp 2398 34682 34688
mp 24715 34662 34689
mp 2420 3618 3618
intro 34691
intro 34692
mp 2430 3618 34693
intro 34694
dne 34695
mp 2420 34690 34696
mp 31090 34623 34697
mp 2366 3618 3618
intro 34699
intro 34700
mp 2372 3618 34701
intro 34702
dne 34703
mp 2366 34698 34704
mp 2377 3618 3618
intro 34706
intro 34707
mp 2383 3618 34708
intro 34709
dne 34710
mp 2377 34705 34711
mp 633 3618 34712
imp 11777 32795
imp 24267 34714
imp 12816 34715
spec 34620 17 34621
spec 34716 1 34717
+ 2400 2390
= 12759 34719
imp 34720 89
all 34721
imp 34722 89
imp 34723 89
all 34724
imp 34725 89
+ 19022 1937
= 12792 34727
imp 34728 89
all 34729
imp 34730 89
imp 34731 89
all 34732
imp 34733 89
= 29185 12802
imp 34735 89
all 34736
imp 34737 89
imp 34738 89
all 34739
imp 34740 89
imp 34741 12816
imp 34734 34742
spec 12844 390 12865
spec 34743 1 34744
= 13042 34727
imp 34746 89
all 34747
imp 34748 89
imp 34749 89
all 34750
imp 34751 89
imp 34741 34752
spec 34679 390 34680
spec 34753 17 34754
mp 2409 3618 3618
intro 34756
intro 34757
mp 2411 3618 34758
intro 34759
dne 34760
mp 2409 34755 34761
mp 34726 34745 34762
mp 2428 3618 3618
intro 34764
intro 34765
mp 2430 3618 34766
intro 34767
dne 34768
mp 2428 34763 34769
mp 30558 34718 34770
mp 2370 3618 3618
intro 34772
intro 34773
mp 2372 3618 34774
intro 34775
dne 34776
mp 2370 34771 34777
mp 2381 3618 3618
intro 34779
intro 34780
mp 2383 3618 34781
intro 34782
dne 34783
mp 2381 34778 34784
mp 634 34713 34785
intro 34786
intro 34787
intro 34788
intro 34789
intro 34790
gen 34791
gen 34792
gen 34793
gen 34794
gen 34795
gen 34796
gen 34797
mp 2442 34606 34798
intro 34799
imp 507 89
imp 12466 34801
imp 34802 89
imp 16773 89
imp 1716 89
imp 7946 34805
imp 34806 89
imp 2800 89
imp 8115 34808
imp 34809 89
s 28509
= 1246 34811
imp 34812 89
all 34813
imp 34814 89
* 1 34811
+ 34816 320
= 285 34817
imp 34818 89
all 34819
imp 34820 89
imp 34821 89
imp 34815 34822
imp 34823 89
= 7 34811
imp 34825 89
all 34826
imp 34827 89
+ 34816 5
= 285 34829
imp 34830 89
all 34831
imp 34832 89
imp 34833 89
imp 34828 34834
imp 34835 89
imp 34836 17177
imp 34824 34837
s 9806
= 184 34839
imp 34840 89
all 34841
imp 34842 89
* 1 34839
+ 34844 17
= 313 34845
imp 34846 89
all 34847
imp 34848 89
imp 34849 89
imp 34843 34850
imp 34851 89
= 7 34839
imp 34853 89
all 34854
imp 34855 89
+ 34844 5
= 313 34857
imp 34858 89
all 34859
imp 34860 89
imp 34861 89
imp 34856 34862
imp 34863 89
imp 34864 119
imp 34852 34865
all 34866
spec 32083 0 32104
spec 34867 285 34868
spec 34838 51 34869
mp 2319 34870 3618
mp 269 34871 3618
mp 8115 3618 34872
= 1328 32423
imp 34874 89
all 34875
imp 34876 89
+ 32428 313
= 127 34878
imp 34879 89
all 34880
imp 34881 89
imp 34882 89
imp 34877 34883
imp 34884 89
imp 32794 17069
imp 34885 34886
spec 32824 142 32846
spec 34887 0 34888
mp 2331 34889 3618
mp 284 34890 3618
mp 2800 34873 34891
intro 34892
intro 34893
mp 2331 3618 3618
intro 34895
intro 34896
mp 2333 3618 34897
intro 34898
dne 34899
mp 2331 34894 34900
intro 34901
mp 2319 3618 3618
intro 34903
intro 34904
mp 2333 3618 34905
intro 34906
dne 34907
mp 2319 34902 34908
intro 34909
mp 2334 3618 3618
intro 34911
intro 34912
mp 2336 3618 34913
intro 34914
dne 34915
mp 2334 34910 34916
intro 34917
mp 2307 3618 3618
intro 34919
intro 34920
mp 2336 3618 34921
intro 34922
dne 34923
mp 2307 34918 34924
intro 34925
mp 2337 3618 3618
intro 34927
intro 34928
mp 2339 3618 34929
intro 34930
dne 34931
mp 2337 34926 34932
intro 34933
mp 284 3618 3618
intro 34935
intro 34936
mp 2339 3618 34937
intro 34938
dne 34939
mp 284 34934 34940
intro 34941
mp 2340 3618 3618
intro 34943
intro 34944
mp 2342 3618 34945
intro 34946
dne 34947
mp 2340 34942 34948
intro 34949
mp 269 3618 3618
intro 34951
intro 34952
mp 2342 3618 34953
intro 34954
dne 34955
mp 269 34950 34956
intro 34957
mp 2343 34958 3618
mp 34810 3618 34959
intro 34960
gen 34961
mp 2345 3618 34962
intro 34963
dne 34964
mp 34807 3618 34965
intro 34966
gen 34967
mp 2348 3618 34968
intro 34969
dne 34970
mp 34804 3618 34971
intro 34972
gen 34973
mp 2351 3618 34974
intro 34975
dne 34976
mp 34803 3618 34977
intro 34978
gen 34979
mp 2354 3618 34980
intro 34981
dne 34982
intro 34983
gen 34984
gen 34985
gen 34986
mp 2362 34800 34987
intro 34988
imp 24238 11920
imp 34990 89
imp 34991 89
all 34992
imp 34993 89
imp 34994 89
all 34995
imp 34996 89
imp 33451 89
imp 31540 89
imp 33475 34999
imp 35000 89
= 12183 17488
imp 35002 89
all 35003
imp 35004 89
imp 35005 89
all 35006
imp 35007 89
imp 35008 89
imp 33484 35009
imp 35010 89
imp 35011 89
imp 35001 35012
imp 35013 89
imp 35014 89
imp 32956 35015
imp 35016 89
imp 35017 89
all 35018
imp 35019 89
imp 35020 89
all 35021
imp 35022 89
= 12268 33843
imp 35024 89
all 35025
imp 35026 89
imp 35027 89
all 35028
imp 35029 89
= 12277 33851
imp 35031 89
all 35032
imp 35033 89
imp 35034 89
all 35035
imp 35036 89
imp 35037 89
imp 35030 35038
imp 35039 89
imp 35040 89
imp 33868 35041
imp 35042 89
imp 35043 89
imp 17176 35044
imp 35045 89
imp 35046 89
all 35047
imp 35048 89
imp 35049 89
all 35050
imp 35051 89
* 1227 142
s 35053
= 7 35054
imp 35055 89
all 35056
imp 35057 89
* 1 35054
+ 35059 5
= 285 35060
imp 35061 89
all 35062
imp 35063 89
imp 35064 89
imp 35058 35065
imp 35066 89
imp 35067 89
all 35068
imp 31841 89
all 35070
imp 35071 89
imp 31766 89
all 35073
imp 35074 89
all 35075
spec 800 127 3618
spec 35076 17 35077
spec 35072 313 35078
= 17572 23701
imp 35080 89
all 35081
imp 35082 89
imp 35083 89
all 35084
imp 35085 89
= 17580 33891
imp 35087 89
all 35088
imp 35089 89
imp 35090 89
all 35091
imp 35092 89
imp 35093 89
imp 35086 35094
imp 35095 89
imp 35096 89
imp 33879 35097
imp 35098 89
imp 35099 89
imp 17272 35100
imp 35101 89
imp 35102 89
all 35103
imp 35104 89
imp 35105 89
all 35106
imp 35107 89
= 7 1231
imp 35109 89
all 35110
imp 35111 89
+ 1236 5
= 142 35113
imp 35114 89
all 35115
imp 35116 89
imp 35117 89
imp 35112 35118
imp 35119 89
imp 35120 89
all 35121
imp 1162 89
all 35123
imp 35124 89
imp 32389 89
all 35126
imp 35127 89
all 35128
spec 800 17 3618
spec 35129 5 35130
spec 35125 320 35131
= 17670 23710
imp 35133 89
all 35134
imp 35135 89
imp 35136 89
all 35137
imp 35138 89
= 17678 33948
imp 35140 89
all 35141
imp 35142 89
imp 35143 89
all 35144
imp 35145 89
imp 35146 89
imp 35139 35147
imp 35148 89
imp 35149 89
imp 33938 35150
imp 35151 89
imp 35152 89
imp 17388 35153
imp 35154 89
imp 35155 89
all 35156
imp 35157 89
imp 35158 89
all 35159
imp 35160 89
= 34477 23701
imp 35162 89
all 35163
imp 35164 89
imp 35165 89
all 35166
imp 35167 89
= 34485 33891
imp 35169 89
all 35170
imp 35171 89
imp 35172 89
all 35173
imp 35174 89
imp 35175 89
imp 35168 35176
imp 35177 89
imp 35178 89
imp 33879 35179
imp 35180 89
imp 35181 89
imp 34275 35182
imp 35183 89
imp 35184 89
all 35185
imp 35186 89
spec 35159 5 3618
spec 35185 1 3618
= 301 262
imp 35190 89
all 35191
imp 35192 89
imp 35193 89
imp 260 35194
imp 35195 89
= 1173 303
imp 35197 89
all 35198
imp 35199 89
imp 35200 89
imp 300 35201
imp 35202 89
= 1173 338
imp 35204 89
all 35205
imp 35206 89
imp 35207 89
imp 336 35208
imp 35209 89
imp 35210 3199
imp 329 35211
imp 35203 35212
imp 8838 35213
all 35214
all 35215
all 35216
all 35217
all 35218
= 287 8846
imp 35220 89
all 35221
imp 35222 89
+ 8851 285
= 301 35224
imp 35225 89
all 35226
imp 35227 89
imp 35228 89
imp 35223 35229
imp 35230 89
= 293 8861
imp 35232 89
all 35233
imp 35234 89
+ 8866 142
= 17 35236
imp 35237 89
all 35238
imp 35239 89
imp 35240 89
imp 35235 35241
imp 35242 89
imp 35243 89
imp 35231 35244
imp 35245 89
imp 35246 89
imp 35219 35247
imp 35248 89
imp 35249 89
imp 284 35250
imp 35251 89
imp 35252 89
imp 35196 35253
imp 35254 89
imp 35255 89
all 35256
imp 35257 89
imp 35258 89
all 35259
imp 35260 89
imp 35261 89
all 35262
imp 35263 89
spec 17174 285 3618
s 6912
= 254 35266
imp 35267 89
all 35268
imp 35269 89
* 1 35266
+ 35271 51
= 294 35272
imp 35273 89
all 35274
imp 35275 89
imp 35276 89
imp 35270 35277
imp 35278 89
* 286 1393
s 35280
= 293 35281
imp 35282 89
all 35283
imp 35284 89
* 1 35281
+ 35286 142
= 1398 35287
imp 35288 89
all 35289
imp 35290 89
imp 35291 89
imp 35285 35292
imp 35293 89
* 330 1393
s 35295
= 184 35296
imp 35297 89
all 35298
imp 35299 89
* 1 35296
+ 35301 17
= 1398 35302
imp 35303 89
all 35304
imp 35305 89
imp 35306 89
imp 35300 35307
imp 35308 89
imp 35309 3520
imp 329 35310
imp 35294 35311
imp 8682 35312
all 35313
all 35314
all 35315
all 35316
all 35317
* 5248 320
s 35319
= 293 35320
imp 35321 89
all 35322
imp 35323 89
* 1 35320
+ 35325 142
= 294 35326
imp 35327 89
all 35328
imp 35329 89
imp 35330 89
imp 35324 35331
imp 35332 89
= 312 8705
imp 35334 89
all 35335
imp 35336 89
+ 8710 127
= 17 35338
imp 35339 89
all 35340
imp 35341 89
imp 35342 89
imp 35337 35343
imp 35344 89
imp 35345 89
imp 35333 35346
imp 35347 89
imp 35348 89
imp 35318 35349
imp 35350 89
imp 35351 89
imp 284 35352
imp 35353 89
imp 35354 89
imp 35279 35355
imp 35356 89
imp 35357 89
all 35358
imp 35359 89
imp 35360 89
all 35361
imp 35362 89
spec 35262 142 3618
s 9808
= 254 35365
imp 35366 89
all 35367
imp 35368 89
* 1 35365
+ 35370 51
= 320 35371
imp 35372 89
all 35373
imp 35374 89
imp 35375 89
imp 35369 35376
imp 35377 89
= 285 277
imp 35379 89
all 35380
imp 35381 89
imp 35382 89
imp 275 35383
imp 35384 89
* 286 377
s 35386
= 293 35387
imp 35388 89
all 35389
imp 35390 89
* 1 35387
+ 35392 142
= 1393 35393
imp 35394 89
all 35395
imp 35396 89
imp 35397 89
imp 35391 35398
imp 35399 89
= 361 322
imp 35401 89
all 35402
imp 35403 89
imp 35404 89
imp 319 35405
imp 35406 89
* 330 377
s 35408
= 184 35409
imp 35410 89
all 35411
imp 35412 89
* 1 35409
+ 35414 17
= 1393 35415
imp 35416 89
all 35417
imp 35418 89
imp 35419 89
imp 35413 35420
imp 35421 89
= 361 353
imp 35423 89
all 35424
imp 35425 89
imp 35426 89
imp 351 35427
imp 35428 89
imp 35429 3878
imp 35422 35430
imp 35407 35431
imp 35400 35432
imp 8618 35433
all 35434
all 35435
all 35436
all 35437
all 35438
* 8010 313
s 35440
= 312 35441
imp 35442 89
all 35443
imp 35444 89
* 1 35441
+ 35446 127
= 320 35447
imp 35448 89
all 35449
imp 35450 89
imp 35451 89
imp 35445 35452
imp 35453 89
= 184 8641
imp 35455 89
all 35456
imp 35457 89
+ 8646 17
= 285 35459
imp 35460 89
all 35461
imp 35462 89
imp 35463 89
imp 35458 35464
imp 35465 89
imp 35466 89
imp 35454 35467
imp 35468 89
imp 35469 89
imp 35439 35470
imp 35471 89
imp 35472 89
imp 35385 35473
imp 35474 89
imp 35475 89
imp 35378 35476
imp 35477 89
imp 35478 89
all 35479
imp 35480 89
spec 35361 127 3618
= 254 34839
imp 35483 89
all 35484
imp 35485 89
+ 34844 51
= 313 35487
imp 35488 89
all 35489
imp 35490 89
imp 35491 89
imp 35486 35492
imp 35493 89
= 246 256
imp 35495 89
all 35496
imp 35497 89
+ 261 0
= 142 35499
imp 35500 89
all 35501
imp 35502 89
imp 35503 89
imp 35498 35504
imp 35505 89
* 286 361
s 35507
= 293 35508
imp 35509 89
all 35510
imp 35511 89
* 1 35508
+ 35513 142
= 377 35514
imp 35515 89
all 35516
imp 35517 89
imp 35518 89
imp 35512 35519
imp 35520 89
= 312 296
imp 35522 89
all 35523
imp 35524 89
+ 302 127
= 301 35526
imp 35527 89
all 35528
imp 35529 89
imp 35530 89
imp 35525 35531
imp 35532 89
* 330 361
s 35534
= 184 35535
imp 35536 89
all 35537
imp 35538 89
* 1 35535
+ 35540 17
= 377 35541
imp 35542 89
all 35543
imp 35544 89
imp 35545 89
imp 35539 35546
imp 35547 89
= 7 332
imp 35549 89
all 35550
imp 35551 89
+ 337 5
= 301 35553
imp 35554 89
all 35555
imp 35556 89
imp 35557 89
imp 35552 35558
imp 35559 89
imp 35560 1216
imp 35548 35561
imp 35533 35562
imp 35521 35563
imp 1177 35564
all 35565
all 35566
all 35567
all 35568
all 35569
* 1229 285
s 35571
= 184 35572
imp 35573 89
all 35574
imp 35575 89
* 1 35572
+ 35577 17
= 313 35578
imp 35579 89
all 35580
imp 35581 89
imp 35582 89
imp 35576 35583
imp 35584 89
imp 35585 35121
imp 35586 89
imp 35587 89
imp 35570 35588
imp 35589 89
imp 35590 89
imp 35506 35591
imp 35592 89
imp 35593 89
imp 35494 35594
imp 35595 89
spec 35479 17 3618
mp 35494 3618 3618
mp 35506 3618 3618
= 1328 15247
imp 35600 89
all 35601
imp 35602 89
* 1327 377
s 35604
= 287 35605
imp 35606 89
all 35607
imp 35608 89
* 1 35605
+ 35610 285
= 1393 35611
imp 35612 89
all 35613
imp 35614 89
imp 35615 89
imp 35609 35616
imp 35617 89
* 1327 301
s 35619
= 293 35620
imp 35621 89
all 35622
imp 35623 89
* 1 35620
+ 35625 142
= 361 35626
imp 35627 89
all 35628
imp 35629 89
imp 35630 89
imp 35624 35631
imp 35632 89
* 12025 377
s 35634
= 312 35635
imp 35636 89
all 35637
imp 35638 89
* 1 35635
+ 35640 127
= 1393 35641
imp 35642 89
all 35643
imp 35644 89
imp 35645 89
imp 35639 35646
imp 35647 89
* 12025 301
s 35649
= 7 35650
imp 35651 89
all 35652
imp 35653 89
* 1 35650
+ 35655 5
= 361 35656
imp 35657 89
all 35658
imp 35659 89
imp 35660 89
imp 35654 35661
imp 35662 89
imp 11592 3850
imp 35664 89
+ 18838 3853
= 35666 7773
imp 35667 89
all 35668
imp 35669 89
imp 35670 89
all 35671
imp 35672 89
+ 18847 3853
= 35674 3865
imp 35675 89
all 35676
imp 35677 89
imp 35678 89
all 35679
imp 35680 89
imp 35681 89
imp 35673 35682
imp 35683 89
imp 35684 89
imp 35665 35685
imp 35686 89
imp 35663 35687
imp 35648 35688
imp 35633 35689
imp 35618 35690
imp 35603 35691
= 1246 15373
imp 35693 89
all 35694
imp 35695 89
* 1245 1393
s 35697
= 1328 35698
imp 35699 89
all 35700
imp 35701 89
* 1 35698
+ 35703 313
= 1398 35704
imp 35705 89
all 35706
imp 35707 89
imp 35708 89
imp 35702 35709
imp 35710 89
* 1245 361
s 35712
= 287 35713
imp 35714 89
all 35715
imp 35716 89
* 1 35713
+ 35718 285
= 377 35719
imp 35720 89
all 35721
imp 35722 89
imp 35723 89
imp 35717 35724
imp 35725 89
* 2108 1393
s 35727
= 184 35728
imp 35729 89
all 35730
imp 35731 89
* 1 35728
+ 35733 17
= 1398 35734
imp 35735 89
all 35736
imp 35737 89
imp 35738 89
imp 35732 35739
imp 35740 89
* 2108 361
s 35742
= 7 35743
imp 35744 89
all 35745
imp 35746 89
* 1 35743
+ 35748 5
= 377 35749
imp 35750 89
all 35751
imp 35752 89
imp 35753 89
imp 35747 35754
imp 35755 89
+ 2387 3494
= 35757 3497
imp 35758 89
all 35759
imp 35760 89
imp 35761 89
all 35762
imp 35763 89
+ 2400 3494
= 35765 3506
imp 35766 89
all 35767
imp 35768 89
imp 35769 89
all 35770
imp 35771 89
imp 35772 89
imp 35764 35773
imp 35774 89
imp 35775 89
imp 3493 35776
imp 35777 89
imp 35756 35778
imp 35741 35779
imp 35726 35780
imp 35711 35781
imp 35696 35782
all 35783
= 1228 20017
imp 35785 89
all 35786
imp 35787 89
* 1227 1398
s 35789
= 1246 35790
imp 35791 89
all 35792
imp 35793 89
* 1 35790
+ 35795 320
= 1173 35796
imp 35797 89
all 35798
imp 35799 89
imp 35800 89
imp 35794 35801
imp 35802 89
* 1227 377
s 35804
= 312 35805
imp 35806 89
all 35807
imp 35808 89
* 1 35805
+ 35810 127
= 1393 35811
imp 35812 89
all 35813
imp 35814 89
imp 35815 89
imp 35809 35816
imp 35817 89
* 12609 1398
s 35819
= 184 35820
imp 35821 89
all 35822
imp 35823 89
* 1 35820
+ 35825 17
= 1173 35826
imp 35827 89
all 35828
imp 35829 89
imp 35830 89
imp 35824 35831
imp 35832 89
* 12609 377
s 35834
= 7 35835
imp 35836 89
all 35837
imp 35838 89
* 1 35835
+ 35840 5
= 1393 35841
imp 35842 89
all 35843
imp 35844 89
imp 35845 89
imp 35839 35846
imp 35847 89
+ 3085 375
+ 35849 3173
= 35850 3176
imp 35851 89
all 35852
imp 35853 89
imp 35854 89
all 35855
imp 35856 89
+ 294 389
+ 35858 3173
= 35859 3185
imp 35860 89
all 35861
imp 35862 89
imp 35863 89
all 35864
imp 35865 89
imp 35866 89
imp 35857 35867
imp 35868 89
imp 35869 89
imp 3171 35870
imp 35871 89
imp 35848 35872
imp 35833 35873
imp 35818 35874
imp 35803 35875
imp 35788 35876
all 35877
all 35878
= 4606 33681
imp 35880 89
all 35881
imp 35882 89
* 1229 1173
s 35884
= 293 35885
imp 35886 89
all 35887
imp 35888 89
* 1 35885
+ 35890 142
= 1178 35891
imp 35892 89
all 35893
imp 35894 89
imp 35895 89
imp 35889 35896
imp 35897 89
* 1229 1393
s 35899
= 312 35900
imp 35901 89
all 35902
imp 35903 89
* 1 35900
+ 35905 127
= 1398 35906
imp 35907 89
all 35908
imp 35909 89
imp 35910 89
imp 35904 35911
imp 35912 89
* 1329 1173
s 35914
= 184 35915
imp 35916 89
all 35917
imp 35918 89
* 1 35915
+ 35920 17
= 1178 35921
imp 35922 89
all 35923
imp 35924 89
imp 35925 89
imp 35919 35926
imp 35927 89
* 1329 1393
s 35929
= 7 35930
imp 35931 89
all 35932
imp 35933 89
* 1 35930
+ 35935 5
= 1398 35936
imp 35937 89
all 35938
imp 35939 89
imp 35940 89
imp 35934 35941
imp 35942 89
imp 35943 4194
imp 35928 35944
imp 35913 35945
imp 35898 35946
imp 35883 35947
all 35948
all 35949
all 35950
s 3172
= 287 35952
imp 35953 89
all 35954
imp 35955 89
* 286 1178
s 35957
= 293 35958
imp 35959 89
all 35960
imp 35961 89
* 1 35958
+ 35963 142
= 1190 35964
imp 35965 89
all 35966
imp 35967 89
imp 35968 89
imp 35962 35969
imp 35970 89
* 286 1398
s 35972
= 312 35973
imp 35974 89
all 35975
imp 35976 89
* 1 35973
+ 35978 127
= 1173 35979
imp 35980 89
all 35981
imp 35982 89
imp 35983 89
imp 35977 35984
imp 35985 89
* 330 1178
s 35987
= 184 35988
imp 35989 89
all 35990
imp 35991 89
* 1 35988
+ 35993 17
= 1190 35994
imp 35995 89
all 35996
imp 35997 89
imp 35998 89
imp 35992 35999
imp 36000 89
* 330 1398
s 36002
= 7 36003
imp 36004 89
all 36005
imp 36006 89
* 1 36003
+ 36008 5
= 1173 36009
imp 36010 89
all 36011
imp 36012 89
imp 36013 89
imp 36007 36014
imp 36015 89
imp 36016 4303
imp 36001 36017
imp 35986 36018
imp 35971 36019
imp 35956 36020
all 36021
all 36022
all 36023
all 36024
spec 36025 142 3618
spec 35951 127 36026
spec 35879 17 36027
spec 35784 5 36028
spec 35692 1 36029
= 14780 1316
imp 36031 89
all 36032
imp 36033 89
= 1328 1178
imp 36035 89
all 36036
imp 36037 89
+ 1178 1
= 36039 5
imp 36040 89
all 36041
imp 36042 89
imp 36043 10491
imp 36038 36044
= 1246 17
imp 36046 89
all 36047
imp 36048 89
= 1246 5
imp 36050 89
all 36051
imp 36052 89
imp 123 36053
imp 36049 36054
all 36055
spec 140 292 3618
spec 36056 1398 36057
spec 36045 5519 36058
mp 1177 36059 3618
spec 117 1398 3618
mp 36034 36060 36061
mp 1320 36030 36062
mp 35521 36063 3618
mp 35533 36064 3618
mp 35548 36065 3618
mp 35560 36066 3618
intro 36067
intro 36068
intro 36069
intro 36070
intro 36071
gen 36072
gen 36073
gen 36074
gen 36075
gen 36076
mp 35570 3618 36077
mp 35585 3618 3618
mp 35120 36079 3618
intro 36080
mp 35587 36078 36081
intro 36082
mp 35590 35599 36083
intro 36084
mp 35593 35598 36085
intro 36086
mp 35596 35597 36087
intro 36088
mp 35481 35482 36089
intro 36090
mp 35363 35364 36091
intro 36092
mp 35264 35265 36093
intro 36094
mp 17176 3618 36095
= 1246 1331
imp 36097 89
all 36098
imp 36099 89
+ 1336 320
= 142 36101
imp 36102 89
all 36103
imp 36104 89
imp 36105 89
imp 36100 36106
imp 36107 89
= 1228 32039
imp 36109 89
all 36110
imp 36111 89
+ 32044 294
= 313 36113
imp 36114 89
all 36115
imp 36116 89
imp 36117 89
imp 36112 36118
imp 36119 89
= 4606 1229
imp 36121 89
all 36122
imp 36123 89
= 8011 8010
imp 36125 89
all 36126
imp 36127 89
* 8010 142
s 36129
= 184 36130
imp 36131 89
all 36132
imp 36133 89
* 1 36130
+ 36135 17
= 285 36136
imp 36137 89
all 36138
imp 36139 89
imp 36140 89
imp 36134 36141
imp 36142 89
* 14102 313
s 36144
= 4606 36145
imp 36146 89
all 36147
imp 36148 89
* 1 36145
+ 36150 301
= 320 36151
imp 36152 89
all 36153
imp 36154 89
imp 36155 89
imp 36149 36156
imp 36157 89
* 14102 142
s 36159
= 7 36160
imp 36161 89
all 36162
imp 36163 89
* 1 36160
+ 36165 5
= 285 36166
imp 36167 89
all 36168
imp 36169 89
imp 36170 89
imp 36164 36171
imp 36172 89
imp 33872 9893
imp 36174 89
+ 18861 3047
= 36176 23701
imp 36177 89
all 36178
imp 36179 89
imp 36180 89
all 36181
imp 36182 89
+ 18870 3047
= 36184 3109
imp 36185 89
all 36186
imp 36187 89
imp 36188 89
all 36189
imp 36190 89
imp 36191 89
imp 36183 36192
imp 36193 89
imp 36194 89
imp 36175 36195
imp 36196 89
imp 36173 36197
imp 36158 36198
imp 36143 36199
imp 35454 36200
imp 36128 36201
= 5249 5248
imp 36203 89
all 36204
imp 36205 89
* 5248 285
s 36207
= 312 36208
imp 36209 89
all 36210
imp 36211 89
* 1 36208
+ 36213 127
= 313 36214
imp 36215 89
all 36216
imp 36217 89
imp 36218 89
imp 36212 36219
imp 36220 89
* 17713 320
s 36222
= 184 36223
imp 36224 89
all 36225
imp 36226 89
* 1 36223
+ 36228 17
= 294 36229
imp 36230 89
all 36231
imp 36232 89
imp 36233 89
imp 36227 36234
imp 36235 89
* 17713 285
s 36237
= 7 36238
imp 36239 89
all 36240
imp 36241 89
* 1 36238
+ 36243 5
= 313 36244
imp 36245 89
all 36246
imp 36247 89
imp 36248 89
imp 36242 36249
imp 36250 89
imp 36251 2297
imp 36236 36252
imp 36221 36253
imp 35333 36254
imp 36206 36255
all 36256
= 5316 2097
imp 36258 89
all 36259
imp 36260 89
* 2097 294
s 36262
= 287 36263
imp 36264 89
all 36265
imp 36266 89
* 1 36263
+ 36268 285
= 301 36269
imp 36270 89
all 36271
imp 36272 89
imp 36273 89
imp 36267 36274
imp 36275 89
* 2097 313
s 36277
= 312 36278
imp 36279 89
all 36280
imp 36281 89
* 1 36278
+ 36283 127
= 320 36284
imp 36285 89
all 36286
imp 36287 89
imp 36288 89
imp 36282 36289
imp 36290 89
* 33601 294
s 36292
= 184 36293
imp 36294 89
all 36295
imp 36296 89
* 1 36293
+ 36298 17
= 301 36299
imp 36300 89
all 36301
imp 36302 89
imp 36303 89
imp 36297 36304
imp 36305 89
* 33601 313
s 36307
= 7 36308
imp 36309 89
all 36310
imp 36311 89
* 1 36308
+ 36313 5
= 320 36314
imp 36315 89
all 36316
imp 36317 89
imp 36318 89
imp 36312 36319
imp 36320 89
+ 19035 1410
= 36322 1413
imp 36323 89
all 36324
imp 36325 89
imp 36326 89
all 36327
imp 36328 89
+ 19044 1410
= 36330 1422
imp 36331 89
all 36332
imp 36333 89
imp 36334 89
all 36335
imp 36336 89
imp 36337 89
imp 36329 36338
imp 36339 89
imp 36340 89
imp 1409 36341
imp 36342 89
imp 36321 36343
imp 36306 36344
imp 36291 36345
imp 36276 36346
imp 36261 36347
all 36348
all 36349
= 5520 5519
imp 36351 89
all 36352
imp 36353 89
* 5519 301
s 36355
= 293 36356
imp 36357 89
all 36358
imp 36359 89
* 1 36356
+ 36361 142
= 361 36362
imp 36363 89
all 36364
imp 36365 89
imp 36366 89
imp 36360 36367
imp 36368 89
* 5519 320
s 36370
= 312 36371
imp 36372 89
all 36373
imp 36374 89
* 1 36371
+ 36376 127
= 294 36377
imp 36378 89
all 36379
imp 36380 89
imp 36381 89
imp 36375 36382
imp 36383 89
* 33692 301
s 36385
= 184 36386
imp 36387 89
all 36388
imp 36389 89
* 1 36386
+ 36391 17
= 361 36392
imp 36393 89
all 36394
imp 36395 89
imp 36396 89
imp 36390 36397
imp 36398 89
* 33692 320
s 36400
= 7 36401
imp 36402 89
all 36403
imp 36404 89
* 1 36401
+ 36406 5
= 294 36407
imp 36408 89
all 36409
imp 36410 89
imp 36411 89
imp 36405 36412
imp 36413 89
imp 36414 11953
imp 36399 36415
imp 36384 36416
imp 36369 36417
imp 36354 36418
all 36419
all 36420
all 36421
imp 1320 35564
all 36423
all 36424
all 36425
all 36426
spec 36427 294 3618
spec 36422 5 36428
spec 36350 1 36429
spec 36257 320 36430
spec 36202 313 36431
spec 107 1227 3618
mp 36124 36432 36433
mp 35585 36434 3618
mp 35120 36435 3618
mp 36120 36436 3618
mp 36108 36437 3618
mp 35043 36096 36438
intro 36439
mp 35046 35189 36440
intro 36441
mp 35187 35188 36442
intro 36443
mp 35161 3618 36444
intro 36445
gen 36446
mp 35122 35132 36447
intro 36448
dne 36449
mp 35108 3618 36450
intro 36451
gen 36452
mp 35069 35079 36453
intro 36454
dne 36455
intro 36456
mp 2138 3618 3618
intro 36458
intro 36459
mp 2140 3618 36460
intro 36461
dne 36462
mp 2138 36457 36463
intro 36464
mp 2123 3618 3618
intro 36466
intro 36467
mp 2140 3618 36468
intro 36469
dne 36470
mp 2123 36465 36471
intro 36472
mp 2141 3618 3618
intro 36474
intro 36475
mp 2143 3618 36476
intro 36477
dne 36478
mp 2141 36473 36479
intro 36480
mp 2107 3618 3618
intro 36482
intro 36483
mp 2143 3618 36484
intro 36485
dne 36486
mp 2107 36481 36487
intro 36488
mp 2144 3618 3618
intro 36490
intro 36491
mp 2146 3618 36492
intro 36493
dne 36494
mp 2144 36489 36495
intro 36496
mp 2146 3618 34937
intro 36498
dne 36499
mp 284 36497 36500
intro 36501
mp 2147 3618 3618
intro 36503
intro 36504
mp 2149 3618 36505
intro 36506
dne 36507
mp 2147 36502 36508
intro 36509
mp 2149 3618 34953
intro 36511
dne 36512
mp 269 36510 36513
intro 36514
mp 2150 36515 3618
mp 35052 3618 36516
intro 36517
gen 36518
mp 2152 3618 36519
intro 36520
dne 36521
mp 35023 3618 36522
intro 36523
gen 36524
mp 2155 3618 36525
intro 36526
dne 36527
mp 34998 3618 36528
intro 36529
gen 36530
mp 2158 3618 36531
intro 36532
dne 36533
mp 34997 3618 36534
intro 36535
gen 36536
mp 2161 3618 36537
intro 36538
dne 36539
intro 36540
gen 36541
gen 36542
gen 36543
gen 36544
mp 2260 34989 36545
intro 36546
+ 5 3015
+ 5 70
= 36548 36549
imp 36550 89
all 36551
imp 36552 89
spec 2092 0 3618
+ 1 23918
= 36555 36555
spec 36551 0 3618
refl 36555
law 36558
mp 36556 36557 36559
intro 36560
mp 36553 36554 36561
intro 36562
gen 36563
gen 36564
mp 2096 36547 36565
intro 36566
+ 618 679
= 36568 2072
imp 36569 89
all 36570
imp 36571 89
imp 36572 89
all 36573
imp 36574 89
+ 618 681
= 2071 36576
imp 36577 89
all 36578
imp 36579 89
imp 36580 89
all 36581
imp 36582 89
+ 15600 1293
+ 2950 1295
= 36584 36585
imp 36586 89
all 36587
imp 36588 89
imp 36589 89
all 36590
imp 36591 89
+ 2950 1293
= 36593 1305
imp 36594 89
all 36595
imp 36596 89
imp 36597 89
all 36598
imp 36599 89
= 36584 1305
imp 36601 89
all 36602
imp 36603 89
imp 36604 89
all 36605
imp 36606 89
imp 36600 36607
imp 36592 36608
+ 3312 2388
= 36610 2413
imp 36611 89
all 36612
imp 36613 89
imp 36614 89
all 36615
imp 36616 89
= 36610 2421
imp 36618 89
all 36619
imp 36620 89
imp 36621 89
all 36622
imp 36623 89
imp 24640 36624
imp 36617 36625
all 36626
spec 24669 163 24670
spec 36627 69 36628
spec 36609 70 36629
+ 31120 1293
+ 8535 1295
= 36631 36632
imp 36633 89
all 36634
imp 36635 89
imp 36636 89
all 36637
imp 36638 89
imp 31018 36639
+ 16748 2388
+ 564 2390
= 36641 36642
imp 36643 89
all 36644
imp 36645 89
imp 36646 89
all 36647
imp 36648 89
imp 31037 36649
all 36650
+ 161 3581
+ 564 1937
= 36652 36653
imp 36654 89
all 36655
imp 36656 89
imp 36657 89
all 36658
imp 36659 89
imp 24658 36660
all 36661
all 36662
spec 2037 142 3618
spec 36663 127 36664
spec 36651 17 36665
spec 36640 5 36666
mp 2061 36667 3618
mp 36583 36630 36668
+ 1804 1293
+ 1809 1295
= 36670 36671
imp 36672 89
all 36673
imp 36674 89
imp 36675 89
all 36676
imp 36677 89
imp 31073 36678
+ 1799 2388
+ 1809 2390
= 36680 36681
imp 36682 89
all 36683
imp 36684 89
imp 36685 89
all 36686
imp 36687 89
imp 31090 36688
all 36689
+ 1804 3581
+ 1809 1937
= 36691 36692
imp 36693 89
all 36694
imp 36695 89
imp 36696 89
all 36697
imp 36698 89
imp 24658 36699
all 36700
all 36701
spec 2051 142 3618
spec 36702 5 36703
spec 36690 1 36704
spec 36679 17 36705
mp 2069 36706 3618
mp 36575 36669 36707
intro 36708
intro 36709
gen 36710
gen 36711
gen 36712
gen 36713
gen 36714
mp 2086 36567 36715
intro 36716
* 127 285
+ 36718 679
+ 15520 681
= 36719 36720
imp 36721 89
all 36722
imp 36723 89
imp 36724 89
all 36725
imp 36726 89
+ 15601 1293
+ 2951 1295
= 36728 36729
imp 36730 89
all 36731
imp 36732 89
imp 36733 89
all 36734
imp 36735 89
* 313 564
+ 36718 36737
= 36738 36720
imp 36739 89
all 36740
imp 36741 89
spec 36734 69 3618
* 285 69
+ 1804 36744
* 285 70
+ 1809 36746
= 36745 36747
spec 36740 70 3618
= 36738 1
* 17 1564
* 127 31130
= 36752 1
* 17 1565
* 127 31134
= 36755 1
* 1 1799
+ 36757 1809
* 313 163
+ 15520 36759
= 1 36760
= 36760 1
+ 1809 36757
+ 1 15520
= 25208 36764
spec 15 1809 3618
spec 36765 36757 36766
= 36760 25208
= 36759 1
* 285 10787
* 5 127
* 313 36771
= 36772 1
* 1 8535
* 5 14940
= 36775 59
spec 31172 17 31173
refl 36774
law 36778
subst 36776 8535 1799 36777 36779
* 22386 17
* 2474 1
* 5 681
= 36782 36783
spec 86 1 3618
spec 85 285 36785
spec 36784 17 36786
* 1555 17
* 679 127
= 36789 2609
refl 36788
law 36791
subst 36790 1555 22386 31174 36792
= 1 36789
* 679 1
* 313 59
= 36795 36796
* 1293 1
* 320 59
= 36798 36799
all 36800
spec 86 285 3618
spec 36801 1 36802
spec 36797 17 36803
subst 36794 36788 36770 36804 36792
subst 36773 36788 36781 36793 36805
subst 36773 36781 36774 36787 36806
subst 36773 36774 36757 36780 36807
= 36759 681
= 489 2609
spec 66 17 3618
spec 36810 1 36811
refl 36746
law 36813
subst 36809 70 10787 36812 36814
subst 36769 36770 36757 36808 36815
refl 36747
law 36817
subst 36768 36746 36757 36816 36818
subst 36762 36763 36758 36767 36819
subst 36761 36747 36758 36820 36818
* 17 31143
* 127 31187
= 36823 1
* 17 22386
+ 36825 1809
* 127 2474
+ 36827 15520
= 36828 36764
= 36827 1
* 10787 285
* 36771 1
* 5 489
= 36832 36833
spec 85 17 36785
spec 36834 285 36835
* 70 285
* 163 313
= 36838 9827
refl 36837
law 36840
subst 36839 70 10787 36812 36841
= 1 36838
* 163 1
* 127 59
= 36844 36845
* 535 1
* 142 59
= 36847 36848
all 36849
spec 86 17 3618
spec 36850 1 36851
spec 36846 285 36852
subst 36843 36837 36825 36853 36841
subst 36830 36837 36831 36842 36854
subst 36830 36831 36757 36836 36855
refl 36826
law 36857
subst 36829 36825 36757 36856 36858
* 127 31145
+ 36827 489
= 36860 36861
spec 26534 22386 26535
spec 36862 127 36863
subst 36824 36826 36758 36859 36864
= 36755 489
refl 36754
law 36867
subst 36866 1565 31143 31215 36868
subst 36756 36822 36758 36865 36869
subst 36756 36758 36747 36821 36870
= 36752 489
refl 36751
law 36873
subst 36872 1564 1565 3618 36874
subst 36753 36754 36747 36871 36875
* 5 1799
+ 36877 1804
= 1 36752
* 17 31229
* 127 31232
= 36881 1
* 17 31226
+ 36883 1804
* 127 31231
+ 36885 36718
+ 1 36718
= 36886 36887
= 36885 1
* 5 17
* 36890 285
* 1809 1
* 17 489
= 36892 36893
all 36846
spec 86 5 3618
spec 36895 17 36896
spec 36894 285 36897
* 69 285
* 564 313
= 36900 9827
spec 36810 5 36811
refl 36899
law 36903
subst 36901 69 36890 36902 36904
= 1 36900
* 127 70
= 1763 36907
spec 36850 5 36851
spec 36908 285 36909
subst 36906 36899 36883 36910 36904
subst 36889 36899 36891 36905 36911
subst 36889 36891 36877 36898 36912
refl 36884
law 36914
subst 36888 36883 36877 36913 36915
* 127 31237
+ 36885 489
= 36917 36918
spec 26534 31226 26535
spec 36919 142 36920
subst 36882 36884 36878 36916 36921
subst 36872 1564 31229 31264 36874
subst 36753 36880 36878 36922 36923
subst 36879 36751 36878 36924 36874
+ 1804 36877
+ 36718 1
= 36927 36887
spec 15 1804 3618
spec 36928 36877 36929
= 36738 36927
= 36737 1
* 285 36890
* 313 1809
= 36934 1
* 5 8535
* 17 14940
= 36937 70
refl 36936
law 36939
subst 36938 8535 1799 36777 36940
* 31226 17
* 31231 1
* 17 681
= 36943 36944
spec 36895 285 36896
spec 36945 17 36946
* 1552 17
* 31120 127
= 36949 2609
refl 36948
law 36951
subst 36950 1552 31226 31260 36952
= 1 36949
* 31120 1
* 313 70
= 36955 36956
spec 36801 5 36802
spec 36957 17 36958
subst 36954 36948 36933 36959 36952
subst 36935 36948 36942 36953 36960
subst 36935 36942 36936 36947 36961
subst 36935 36936 36877 36941 36962
= 36737 681
refl 36744
law 36965
subst 36964 69 36890 36902 36966
subst 36932 36933 36877 36963 36967
refl 36745
law 36969
subst 36931 36744 36877 36968 36970
subst 36750 36926 36878 36930 36971
subst 36750 36878 36751 36925 36972
subst 36750 36751 36747 36876 36973
mp 36748 36749 36974
intro 36975
mp 36742 36743 36976
intro 36977
mp 36736 3618 36978
intro 36979
gen 36980
mp 1568 3618 36981
intro 36982
dne 36983
mp 36727 3618 36984
intro 36985
gen 36986
mp 1571 3618 36987
intro 36988
dne 36989
intro 36990
gen 36991
gen 36992
gen 36993
gen 36994
mp 2052 36717 36995
intro 36996
+ 2070 36737
= 36998 36576
imp 36999 89
all 37000
imp 37001 89
spec 36590 69 3618
+ 161 36744
+ 564 36746
= 37004 37005
spec 37000 70 3618
= 36998 1
* 1564 17
* 31130 127
= 37010 1
* 1565 17
* 31134 127
= 37013 1
+ 618 36759
= 1 37015
= 37015 1
+ 1 36759
= 37015 37018
refl 37005
law 37020
subst 37019 564 1809 26496 37021
subst 37017 36747 36763 36819 37022
subst 37017 36763 36758 36767 37023
subst 37016 37005 36758 37024 37021
* 31143 17
* 31187 127
= 37027 1
+ 36781 564
* 2474 127
+ 37030 618
= 37031 1
+ 36757 564
* 127 313
* 5 37034
+ 37035 618
+ 37035 1
= 37036 37037
refl 37033
law 37039
subst 37038 564 1809 26496 37040
+ 1 618
= 37031 37042
= 37030 1
subst 37044 36774 36757 36780 36787
refl 37029
law 37046
subst 37043 36781 36757 37045 37047
subst 37032 37033 36758 37041 37048
* 31187 1
+ 36782 537
= 37050 37051
* 31200 1
* 31199 1
+ 37054 59
= 37053 37055
all 37056
spec 80 22386 3618
spec 37057 127 37058
spec 37052 17 37059
subst 37028 37029 36758 37049 37060
= 37013 2609
refl 37012
law 37063
subst 37062 1565 31143 31215 37064
subst 37014 37026 36758 37061 37065
subst 37014 36758 37005 37025 37066
= 37010 2609
refl 37009
law 37069
subst 37068 1564 1565 3618 37070
subst 37011 37012 37005 37067 37071
= 1 37010
* 31229 17
* 31232 127
= 37075 1
+ 36942 161
* 31231 127
+ 37078 2070
= 37079 1
+ 36877 161
* 17 37034
+ 37082 2070
+ 37082 1
= 37083 37084
= 1555 22386
spec 66 142 3618
spec 37086 17 37087
refl 37081
law 37089
subst 37085 161 1804 37088 37090
+ 1 2070
= 37079 37092
= 37078 1
subst 37094 36936 36877 36941 36947
refl 37077
law 37096
subst 37093 36942 36877 37095 37097
subst 37080 37081 36878 37091 37098
* 31232 1
+ 36943 1555
= 37100 37101
* 31247 1
* 31246 1
+ 37104 59
= 37103 37105
all 37106
spec 80 31226 3618
spec 37107 142 37108
spec 37102 17 37109
subst 37076 37077 36878 37099 37110
subst 37068 1564 31229 31264 37070
subst 37011 37074 36878 37111 37112
subst 37073 37009 36878 37113 37070
+ 1 36737
= 36998 37115
refl 37004
law 37117
subst 37116 161 1804 37088 37118
subst 37008 36745 36926 36971 37119
subst 37008 36926 36878 36930 37120
subst 37008 36878 37009 37114 37121
subst 37008 37009 37005 37072 37122
mp 37006 37007 37123
intro 37124
mp 37002 37003 37125
intro 37126
mp 36592 3618 37127
intro 37128
gen 37129
mp 1568 3618 37130
intro 37131
dne 37132
mp 36583 3618 37133
intro 37134
gen 37135
mp 1571 3618 37136
intro 37137
dne 37138
intro 37139
gen 37140
gen 37141
gen 37142
gen 37143
mp 2038 36997 37144
intro 37145
= 5 1886
imp 1716 37147
= 1723 1886
imp 37149 89
all 37150
imp 37151 89
imp 37152 89
imp 1722 37153
imp 37154 89
imp 821 37155
imp 37156 89
imp 37148 37157
imp 37158 89
imp 2800 1887
+ 1555 127
= 37161 1886
imp 37162 89
all 37163
imp 37164 89
imp 37165 89
imp 617 37166
imp 37167 89
imp 2808 37168
imp 37169 89
imp 37160 37170
imp 37171 89
= 127 1886
imp 1885 37173
+ 681 142
= 37175 1886
imp 37176 89
all 37177
imp 37178 89
imp 37179 89
imp 2214 37180
imp 37181 89
imp 1892 37182
imp 37183 89
imp 37174 37184
imp 37185 89
spec 32797 127 32847
mp 1920 37187 3618
mp 1989 37188 3618
subst 12926 17 127 37189 3618
intro 37190
mp 1989 3618 3618
intro 37192
intro 37193
mp 1991 3618 37194
intro 37195
dne 37196
mp 1989 37191 37197
intro 37198
mp 1977 3618 3618
intro 37200
intro 37201
mp 1991 3618 37202
intro 37203
dne 37204
mp 1977 37199 37205
intro 37206
mp 1992 3618 3618
intro 37208
intro 37209
mp 1994 3618 37210
intro 37211
dne 37212
mp 1992 37207 37213
intro 37214
mp 1994 3618 32172
intro 37216
dne 37217
mp 1920 37215 37218
intro 37219
mp 1995 3618 3618
intro 37221
intro 37222
mp 1997 3618 37223
intro 37224
dne 37225
mp 1995 37220 37226
intro 37227
mp 1908 3618 3618
intro 37229
intro 37230
mp 1997 3618 37231
intro 37232
dne 37233
mp 1908 37228 37234
intro 37235
mp 1998 37236 3618
mp 37186 3618 37237
intro 37238
gen 37239
mp 2000 3618 37240
intro 37241
dne 37242
mp 37172 3618 37243
intro 37244
gen 37245
mp 2003 3618 37246
intro 37247
dne 37248
mp 37159 3618 37249
intro 37250
gen 37251
mp 2006 3618 37252
intro 37253
dne 37254
intro 37255
gen 37256
gen 37257
gen 37258
mp 2024 37146 37259
intro 37260
= 51 5
= 51 1
imp 37263 89
imp 7259 37264
spec 204 51 3618
spec 37265 5 37266
mp 1868 3618 3618
intro 37268
intro 37269
mp 1874 3618 37270
intro 37271
dne 37272
mp 1868 37267 37273
subst 508 5 51 3618 7471
mp 37262 37274 37275
intro 37276
= 70 17
imp 37278 89
all 37279
imp 37280 89
spec 1827 5 3618
spec 92 5 3618
mp 37281 37282 37283
mp 1512 37284 3618
mp 2356 37277 37285
intro 37286
intro 37287
mp 1877 3618 37288
imp 1869 483
imp 946 37290
all 37291
imp 37292 89
imp 3341 37293
mp 37292 3618 3618
intro 37295
intro 37296
mp 37294 3618 37297
intro 37298
dne 37299
spec 37291 1 37300
mp 873 37301 3618
mp 1869 37302 3618
subst 873 1 17 37303 3618
mp 726 3618 37304
intro 37305
dne 37306
intro 37307
intro 37308
gen 37309
intro 37310
mp 1878 37289 37311
intro 37312
intro 37313
gen 37314
gen 37315
mp 1884 37261 37316
intro 37317
spec 53 17 3618
= 59 163
imp 37320 89
all 37321
imp 37322 89
imp 873 1836
imp 752 37324
all 37325
imp 37326 89
imp 1832 37327
imp 37328 89
imp 37329 89
imp 97 37330
imp 37331 89
= 55 127
imp 37333 89
all 37334
imp 37335 89
imp 946 1836
imp 873 37337
all 37338
imp 37339 89
imp 37336 37340
imp 37341 89
imp 37342 89
imp 1832 37343
imp 37344 89
= 59 618
imp 37346 89
all 37347
imp 37348 89
= 59 16397
imp 37350 89
all 37351
imp 37352 89
imp 37349 37353
imp 10608 37354
imp 37345 37355
= 55 142
imp 37357 89
all 37358
imp 37359 89
imp 829 1836
imp 946 37361
all 37362
imp 37363 89
imp 37360 37364
imp 37365 89
imp 37366 89
imp 37336 37367
imp 37368 89
= 59 3027
imp 37370 89
all 37371
imp 37372 89
imp 1808 37373
imp 1813 37374
imp 37369 37375
all 37376
imp 1789 946
imp 829 37378
all 37379
imp 37380 89
imp 1781 37381
imp 37382 89
imp 37383 89
imp 1785 37384
imp 37385 89
imp 1803 1813
imp 1808 37387
imp 37386 37388
all 37389
all 37390
spec 1820 1 3618
spec 1819 5 37392
spec 37391 51 37393
spec 37377 17 37394
spec 37356 1 37395
spec 1847 1 3618
spec 1846 5 37397
mp 1851 37398 3618
mp 37332 37396 37399
= 10787 70
spec 37321 17 3618
= 1 163
refl 70
law 37404
subst 37403 70 10787 36812 37405
mp 37401 37402 37406
intro 37407
mp 37323 37400 37408
mp 1855 37409 3618
subst 1512 3027 17 37319 37410
intro 37411
mp 1856 3618 37412
= 70 142
imp 37414 89
all 37415
imp 37416 89
= 70 535
imp 37418 89
all 37419
imp 37420 89
imp 37417 37421
spec 733 1 3618
spec 732 17 37423
spec 37422 5 37424
mp 873 37425 3618
intro 37426
mp 1857 37413 37427
intro 37428
intro 37429
gen 37430
gen 37431
gen 37432
mp 1864 37318 37433
intro 37434
spec 97 5 3618
mp 1832 3618 37436
spec 97 1 3618
mp 97 3618 37438
spec 1823 1 3618
spec 1822 51 37440
imp 946 1849
spec 37442 1 3618
mp 873 37443 3618
mp 752 37444 3618
mp 1825 37441 37445
intro 37446
intro 37447
gen 37448
mp 1839 37439 37449
intro 37450
mp 1842 37437 37451
intro 37452
intro 37453
gen 37454
gen 37455
mp 1848 37435 37456
intro 37457
subst 1529 5 1 3618 37283
intro 37459
gen 37460
gen 37461
mp 1824 37458 37462
intro 37463
= 59 37034
imp 37465 89
all 37466
imp 37467 89
= 59 36718
imp 37469 89
all 37470
imp 37471 89
* 142 320
= 59 37473
imp 37474 89
all 37475
imp 37476 89
= 59 15601
imp 37478 89
all 37479
imp 37480 89
imp 37481 752
imp 37477 37482
all 37483
imp 37484 89
imp 37472 37485
imp 37486 89
imp 37487 89
imp 37468 37488
imp 37489 89
imp 37490 89
all 37491
* 285 294
= 59 37493
imp 37494 89
all 37495
imp 37496 89
imp 37497 1639
all 37498
imp 37499 89
imp 752 37500
imp 37501 89
imp 37502 89
imp 37477 37503
imp 37504 89
imp 37505 89
all 37506
imp 37507 89
* 5 142
spec 1756 37509 3618
spec 37508 36771 37510
= 70 15520
imp 37512 89
all 37513
imp 37514 89
= 489 36718
imp 37516 89
all 37517
imp 37518 89
= 489 37034
imp 37520 89
all 37521
imp 37522 89
mp 37487 3618 3618
intro 37524
intro 37525
mp 37489 3618 37526
intro 37527
dne 37528
mp 37484 3618 3618
intro 37530
intro 37531
mp 37486 37529 37532
intro 37533
dne 37534
spec 37483 17 37535
= 1799 1799
spec 37521 285 3618
refl 1799
law 37539
mp 37537 37538 37540
intro 37541
mp 37523 37536 37542
= 1804 1804
spec 37517 142 3618
refl 1804
law 37546
mp 37544 37545 37547
intro 37548
mp 37519 37543 37549
= 489 2951
imp 37551 89
all 37552
imp 37553 89
= 70 2951
imp 37555 89
all 37556
imp 37557 89
= 537 5
imp 37559 89
all 37560
imp 37561 89
imp 1529 37562
imp 1686 37563
= 1555 17
imp 37565 89
all 37566
imp 37567 89
= 1555 5
imp 37569 89
all 37570
imp 37571 89
imp 1512 37572
imp 37568 37573
all 37574
spec 1761 17 3618
spec 37575 5 37576
spec 37564 15520 37577
= 489 15601
imp 37579 89
all 37580
imp 37581 89
= 489 37473
imp 37583 89
all 37584
imp 37585 89
* 285 320
= 59 37587
imp 37588 89
all 37589
imp 37590 89
imp 37591 873
imp 37497 37592
= 70 15601
imp 37594 89
all 37595
imp 37596 89
all 37593
imp 37598 89
imp 37597 37599
= 70 37473
imp 37601 89
all 37602
imp 37603 89
imp 37600 89
imp 37605 89
imp 37604 37606
mp 37605 3618 3618
intro 37608
intro 37609
mp 37607 3618 37610
intro 37611
dne 37612
mp 37598 3618 3618
intro 37614
intro 37615
mp 37600 37613 37616
intro 37617
dne 37618
spec 37593 17 37619
mp 37586 37620 3618
mp 37582 37621 3618
mp 726 37578 37622
= 59 8820
imp 37624 89
all 37625
imp 37626 89
* 8535 1
= 37628 1552
imp 37629 89
all 37630
imp 37631 89
imp 1512 37632
= 36955 679
imp 37634 89
all 37635
imp 37636 89
imp 1512 37637
all 37638
spec 1770 127 3618
spec 37639 1 37640
spec 37633 142 37641
= 59 320
imp 37643 89
all 37644
imp 37645 89
= 59 294
imp 37647 89
all 37648
imp 37649 89
imp 37646 1789
imp 37650 37651
= 1555 313
imp 37653 89
all 37654
imp 37655 89
all 37652
imp 37657 89
imp 37656 37658
= 1555 320
imp 37660 89
all 37661
imp 37662 89
imp 37659 89
imp 37664 89
imp 37663 37665
mp 37664 3618 3618
intro 37667
intro 37668
mp 37666 3618 37669
intro 37670
dne 37671
mp 37657 3618 3618
intro 37673
intro 37674
mp 37659 37672 37675
intro 37676
dne 37677
spec 37652 1 37678
= 36847 37473
imp 37680 89
all 37681
imp 37682 89
imp 37632 1512
imp 34808 37684
imp 1885 89
imp 37637 1512
imp 37686 37687
all 37688
spec 1776 127 3618
spec 37689 1 37690
spec 37685 313 37691
mp 34805 37692 3618
= 1 535
refl 489
law 37695
subst 37694 489 5 3618 37696
mp 37604 3618 3618
intro 37698
intro 37699
mp 37607 3618 37700
intro 37701
dne 37702
subst 37497 5 489 37697 37703
mp 37683 37693 37704
mp 37646 37679 37705
= 36847 15601
imp 37707 89
all 37708
imp 37709 89
spec 37685 285 37691
mp 34805 37711 3618
mp 37597 3618 3618
intro 37713
intro 37714
mp 37600 37613 37715
intro 37716
dne 37717
subst 37591 5 489 37697 37718
mp 37710 37712 37719
mp 1789 37706 37720
mp 829 37642 37721
subst 37627 489 5 3618 37722
mp 37558 37623 37723
mp 37554 3618 37724
intro 37725
gen 37726
mp 1528 37550 37727
intro 37728
dne 37729
mp 37515 3618 37730
intro 37731
gen 37732
mp 37492 37511 37733
intro 37734
dne 37735
mp 1813 3618 37736
intro 37737
= 1 1809
= 2609 0
subst 508 5 0 3618 7471
subst 37740 0 5 37741 8498
refl 36890
law 37743
subst 37739 36890 0 37742 37744
spec 102 1 3618
subst 1512 0 36890 37745 37746
mp 1813 3618 37747
intro 37748
mp 34801 37738 37749
intro 37750
dne 37751
intro 37752
intro 37753
intro 37754
gen 37755
gen 37756
gen 37757
gen 37758
gen 37759
mp 1821 37464 37760
intro 37761
spec 724 1 3618
= 142 208
imp 37764 89
all 37765
spec 213 127 3618
mp 34805 37767 3618
= 163 17
* 163 208
= 37770 235
* 161 208
* 127 208
= 37772 37773
= 161 127
imp 37774 37775
* 2070 208
= 37777 236
= 2070 5
imp 37778 37779
all 37780
spec 244 163 3618
spec 37781 17 37782
spec 37776 1 37783
* 161 1
= 37785 489
* 161 285
= 37787 1
* 618 5
* 2950 17
= 37790 1
subst 37791 161 1804 37088 3618
* 5 15520
= 1 37790
* 15520 5
* 2951 17
= 37796 1
* 127 37509
* 142 1799
= 37799 1
* 36771 142
* 1804 1
* 17 537
= 37802 37803
spec 36895 127 36896
spec 37804 142 37805
* 163 142
= 37787 22386
spec 26494 5 26495
refl 37807
law 37810
subst 37808 163 36771 37809 37811
= 1 37787
* 142 70
= 37785 37814
* 1552 1
* 285 59
= 37816 37817
all 37818
spec 86 127 3618
spec 37819 5 37820
spec 37815 142 37821
subst 37813 37807 37798 37822 37811
subst 37800 37807 37801 37812 37823
subst 37800 37801 37793 37806 37824
* 127 535
* 142 8535
= 37827 537
spec 37086 5 37087
refl 37826
law 37830
subst 37828 535 37509 37829 37831
* 2951 1
* 142 1555
= 37833 37834
spec 37819 142 37820
spec 37835 5 37836
subst 37797 37826 37798 37832 37837
subst 37797 37798 37793 37825 37838
= 37790 10787
spec 37086 127 37087
refl 37789
law 37842
subst 37840 618 15520 37841 37843
subst 37791 37795 37793 37839 37844
subst 37794 37789 37793 37845 37843
subst 37788 37801 37793 37806 37812
subst 37788 37793 37789 37846 37847
subst 37788 37789 1804 37792 37848
subst 37786 142 208 3618 37849
mp 37771 37784 37850
mp 37769 3618 37851
intro 37852
gen 37853
mp 37766 37768 37854
intro 37855
dne 37856
mp 1509 37763 37857
intro 37858
mp 726 3618 37859
intro 37860
gen 37861
mp 1766 3618 37862
intro 37863
dne 37864
intro 37865
intro 37866
gen 37867
gen 37868
gen 37869
mp 1777 37762 37870
intro 37871
* 618 1
= 37873 161
imp 37874 89
all 37875
imp 37876 89
spec 37875 1 3618
= 37789 1
* 142 163
= 37880 537
refl 36907
law 37882
subst 37881 70 5 3618 37883
* 1 1809
= 1 37880
= 37880 1
* 127 10787
* 142 36771
= 37889 1
* 1 564
* 5 618
= 37892 59
refl 37891
law 37894
subst 37893 564 1809 26496 37895
* 2609 17
* 37509 1
* 5 537
= 37898 37899
spec 85 127 36785
spec 37900 17 37901
* 489 17
* 535 127
= 37904 2609
spec 26494 1 26495
refl 37903
law 37907
subst 37905 489 2609 37906 37908
= 1 37904
spec 37819 1 37820
spec 36849 17 37911
subst 37910 37903 37888 37912 37908
subst 37890 37903 37897 37909 37913
subst 37890 37897 37891 37902 37914
subst 37890 37891 37885 37896 37915
subst 37881 70 10787 36812 37883
subst 37887 37888 37885 37916 37917
subst 37886 36907 37885 37918 37883
= 37795 1
* 17 2609
= 37798 1
* 10787 127
spec 36834 127 36835
* 70 127
= 37807 26493
refl 37925
law 37927
subst 37926 70 10787 36812 37928
= 1 37807
spec 36846 127 36852
subst 37930 37925 37921 37931 37928
subst 37922 37925 37923 37929 37932
subst 37922 37923 37885 37924 37933
= 37826 489
refl 36893
law 37936
subst 37935 489 2609 37906 37937
* 15520 1
* 127 537
= 37939 37940
spec 36850 127 36851
spec 37941 1 37942
subst 37920 36893 37921 37938 37943
subst 37920 37921 37885 37934 37944
= 37789 64
refl 1763
law 37947
subst 37946 564 1809 26496 37948
subst 37879 36892 37885 37945 37949
subst 37879 37885 36907 37919 37950
subst 37879 36907 163 37884 37951
mp 1764 37878 37952
intro 37953
mp 37877 3618 37954
intro 37955
gen 37956
mp 1511 3618 37957
intro 37958
dne 37959
intro 37960
gen 37961
gen 37962
gen 37963
mp 1771 37872 37964
intro 37965
= 537 17
imp 37967 89
all 37968
imp 37969 89
= 1555 127
imp 37971 89
all 37972
imp 37973 89
= 36848 17
spec 37972 59 3618
= 36744 1
* 8535 5
= 37978 1
= 37978 64
refl 36847
law 37981
subst 37980 535 127 3618 37982
subst 37979 489 17 3618 37983
= 1 37978
= 37628 36746
all 36797
spec 86 142 3618
spec 37987 5 37988
spec 37986 1 37989
subst 37985 36847 36848 37990 37982
subst 37977 36847 17 37984 37991
mp 37975 37976 37992
intro 37993
mp 37974 3618 37994
intro 37995
gen 37996
mp 725 3618 37997
intro 37998
dne 37999
mp 37970 3618 38000
intro 38001
gen 38002
mp 725 3618 38003
intro 38004
dne 38005
intro 38006
intro 38007
gen 38008
gen 38009
gen 38010
mp 1762 37966 38011
intro 38012
= 25 17
imp 38014 89
all 38015
imp 38016 89
= 128 127
imp 38018 89
all 38019
imp 38020 89
imp 829 1639
all 38022
imp 38023 89
imp 752 38024
imp 38025 89
imp 38026 89
imp 946 38027
imp 38028 89
imp 38029 89
all 38030
imp 38031 89
imp 38021 38032
= 25 142
imp 38034 89
all 38035
imp 38036 89
imp 38037 1751
all 38038
spec 1754 5 3618
spec 38039 5 38040
spec 38033 1 38041
spec 107 5 3618
mp 38017 38042 38043
gen 38044
gen 38045
mp 1757 38013 38046
intro 38047
= 25 311
imp 38049 89
all 38050
imp 38051 89
imp 38052 1751
all 38053
all 38054
imp 1754 38055
all 38056
= 25 0
imp 38058 89
all 38059
imp 38060 89
imp 38061 1751
all 38062
all 38063
ind 1754
imp 873 1629
all 38066
imp 38067 89
imp 92 38068
imp 38069 89
imp 38070 89
imp 752 38071
imp 38072 89
spec 1749 1 3618
imp 873 873
imp 752 38075
all 38076
imp 38077 89
imp 37281 38078
imp 38079 89
imp 38080 89
imp 1512 38081
imp 38082 89
spec 1520 5 3618
mp 38061 38084 3618
subst 508 5 0 38085 7471
spec 1637 1 3618
subst 38083 0 5 38086 38087
mp 38073 38074 38088
intro 38089
intro 38090
gen 38091
gen 38092
mp 38064 38065 38093
imp 482 12398
= 490 17
imp 38096 89
all 38097
imp 38098 89
imp 38099 89
imp 467 38100
imp 38101 89
imp 488 38102
imp 38103 89
imp 38095 38104
imp 38105 89
imp 38106 89
all 38107
spec 533 1 3618
spec 532 5 38109
imp 1742 89
all 38111
imp 38112 89
imp 1709 89
all 38114
= 25 285
imp 38116 89
all 38117
imp 38118 89
imp 38119 1751
imp 30595 1751
all 38121
spec 38122 1 3618
spec 38120 17 38123
= 7 292
imp 38125 89
all 38126
imp 38127 89
spec 736 1 3618
spec 735 127 38129
= 128 292
imp 38131 89
all 38132
imp 38133 89
imp 1053 201
imp 1722 38135
= 312 17
imp 38137 89
all 38138
imp 38139 89
imp 123 31970
imp 38140 38141
all 38142
spec 140 208 3618
spec 38143 17 38144
spec 38136 311 38145
mp 38103 3618 3618
intro 38147
intro 38148
mp 38105 3618 38149
intro 38150
dne 38151
mp 488 38152 11859
mp 467 3618 3618
intro 38154
intro 38155
mp 38101 38153 38156
intro 38157
dne 38158
mp 467 38146 38159
mp 38134 38160 3618
mp 38128 38130 38161
mp 825 38124 38162
imp 1789 1693
all 38164
imp 38165 89
imp 946 38166
imp 38167 89
imp 38168 89
imp 829 38169
imp 38170 89
imp 38171 89
all 38172
imp 38173 89
spec 38172 1 3618
= 17 127
imp 2800 38176
= 37161 142
imp 38178 89
all 38179
imp 38180 89
imp 38181 89
imp 617 38182
imp 38183 89
imp 2808 38184
imp 38185 89
imp 38177 38186
imp 38187 89
imp 1789 752
imp 946 38189
all 38190
imp 38191 89
imp 829 38192
imp 38193 89
imp 38194 89
imp 873 38195
imp 38196 89
imp 38197 38171
imp 38188 38198
= 5 142
imp 1885 38200
+ 681 17
= 38202 285
imp 38203 89
all 38204
imp 38205 89
imp 38206 89
imp 1100 38207
imp 38208 89
imp 1892 38209
imp 38210 89
imp 38201 38211
imp 38212 89
imp 37646 752
imp 873 38214
all 38215
imp 38216 89
imp 1789 38217
imp 38218 89
imp 38219 89
imp 752 38220
imp 38221 89
imp 37646 38189
all 38223
imp 38224 89
imp 829 38225
imp 38226 89
imp 38227 89
imp 1789 38228
imp 38229 89
imp 38222 38230
imp 38213 38231
all 38232
imp 2621 1717
+ 1295 17
= 38235 127
imp 38236 89
all 38237
imp 38238 89
imp 38239 89
imp 2377 38240
imp 38241 89
imp 2626 38242
imp 38243 89
imp 38234 38244
imp 38245 89
imp 37650 752
imp 873 38247
all 38248
imp 38249 89
imp 37646 38250
imp 38251 89
imp 38252 89
imp 752 38253
imp 38254 89
imp 37650 1648
all 38256
imp 38257 89
imp 873 38258
imp 38259 89
imp 38260 89
imp 37646 38261
imp 38262 89
imp 38255 38263
imp 38246 38264
all 38265
all 38266
spec 1747 127 3618
spec 38267 17 38268
spec 38233 5 38269
spec 38199 1 38270
mp 1734 38271 3618
mp 1709 38272 3618
mp 1742 38175 38273
intro 38274
mp 38174 3618 38275
intro 38276
gen 38277
mp 38115 38163 38278
intro 38279
dne 38280
mp 38113 3618 38281
intro 38282
gen 38283
mp 38108 38110 38284
intro 38285
dne 38286
mp 1751 3618 38287
intro 38288
subst 38083 0 5 37741 38087
mp 38073 38074 38290
intro 38291
mp 1751 3618 38292
intro 38293
mp 34801 38289 38294
intro 38295
dne 38296
intro 38297
gen 38298
gen 38299
intro 38300
gen 38301
mp 38057 38094 38302
mp 1755 38048 38303
intro 38304
imp 829 38189
all 38306
imp 38307 89
imp 829 38308
imp 38309 89
imp 38310 89
imp 946 38311
imp 38312 89
imp 38313 38171
imp 1789 1639
all 38315
imp 38316 89
imp 752 38317
imp 38318 89
imp 38319 89
imp 829 38320
imp 38321 89
imp 873 38189
all 38323
imp 38324 89
imp 829 38325
imp 38326 89
imp 38327 89
imp 752 38328
imp 38329 89
imp 38322 38330
all 38331
spec 1659 17 3618
spec 38332 127 38333
spec 38314 1 38334
+ 142 1555
= 1661 38336
imp 38337 89
all 38338
imp 38339 89
imp 38340 89
all 38341
imp 38342 89
+ 285 681
= 31134 38344
imp 38345 89
all 38346
imp 38347 89
imp 38348 89
all 38349
imp 38350 89
imp 38197 38313
imp 38351 38352
+ 285 1293
= 38354 1296
imp 38355 89
all 38356
imp 38357 89
imp 38358 89
all 38359
imp 38360 89
imp 829 38214
all 38362
imp 38363 89
imp 1789 38364
imp 38365 89
imp 38366 89
imp 946 38367
imp 38368 89
imp 38369 38222
imp 38361 38370
all 38371
imp 946 38247
all 38373
imp 38374 89
imp 37646 38375
imp 38376 89
imp 38377 89
imp 873 38378
imp 38379 89
imp 38380 38255
imp 30551 38381
all 38382
all 38383
spec 1714 127 3618
spec 38384 5 38385
spec 38372 17 38386
spec 38353 1 38387
imp 2800 483
= 30835 142
imp 38390 89
all 38391
imp 38392 89
imp 38393 89
imp 627 38394
imp 38395 89
imp 2808 38396
imp 38397 89
imp 38389 38398
imp 38399 89
= 30709 38344
imp 38401 89
all 38402
imp 38403 89
imp 38404 89
all 38405
imp 38406 89
imp 38400 38407
imp 507 16869
= 518 285
imp 38410 89
all 38411
imp 38412 89
imp 38413 89
imp 517 38414
imp 38415 89
imp 513 38416
imp 38417 89
imp 38409 38418
imp 38419 89
+ 313 489
= 659 38421
imp 38422 89
all 38423
imp 38424 89
imp 38425 89
all 38426
imp 38427 89
imp 38420 38428
all 38429
spec 670 17 3618
spec 38430 127 38431
spec 38408 5 38432
mp 1734 38433 3618
mp 38343 38388 38434
mp 1709 38435 3618
mp 1701 38335 38436
intro 38437
intro 38438
gen 38439
gen 38440
gen 38441
gen 38442
mp 1748 38305 38443
intro 38444
+ 127 69
+ 0 70
= 38446 38447
imp 38448 89
all 38449
imp 38450 89
imp 38451 89
all 38452
imp 38453 89
spec 1549 1 3618
spec 1548 5 38455
+ 142 69
= 38457 38447
imp 38458 89
all 38459
imp 38460 89
imp 38461 89
all 38462
imp 38463 89
+ 142 70
= 38446 38465
imp 38466 89
all 38467
imp 38468 89
imp 38469 89
all 38470
imp 38471 89
+ 142 163
+ 285 489
= 38473 38474
imp 38475 89
all 38476
imp 38477 89
imp 38478 89
all 38479
imp 38480 89
+ 285 163
= 38482 2087
imp 38483 89
all 38484
imp 38485 89
imp 38486 89
all 38487
imp 38488 89
= 38473 2087
imp 38490 89
all 38491
imp 38492 89
imp 38493 89
all 38494
imp 38495 89
imp 38489 38496
imp 38481 38497
+ 285 535
= 38499 547
imp 38500 89
all 38501
imp 38502 89
imp 38503 89
all 38504
imp 38505 89
= 38499 538
imp 38507 89
all 38508
imp 38509 89
imp 38510 89
all 38511
imp 38512 89
imp 545 38513
imp 38506 38514
all 38515
spec 1681 1 3618
spec 1680 5 38517
spec 38516 17 38518
spec 38498 0 38519
+ 127 70
= 38457 38521
imp 38522 89
all 38523
imp 38524 89
imp 38525 89
all 38526
imp 38527 89
= 659 38474
imp 38529 89
all 38530
imp 38531 89
imp 38532 89
all 38533
imp 38534 89
imp 38489 38535
spec 557 1 3618
spec 556 17 38537
spec 38536 5 38538
= 70 285
imp 38540 89
all 38541
imp 38542 89
= 2053 691
imp 38544 89
all 38545
imp 38546 89
imp 38547 89
all 38548
imp 38549 89
imp 38550 38489
imp 38543 38551
= 489 313
imp 38553 89
all 38554
imp 38555 89
imp 30472 545
imp 38556 38557
all 38558
spec 1691 1 3618
spec 1690 127 38560
spec 38559 17 38561
spec 38552 5 38562
mp 1698 3618 3618
intro 38564
intro 38565
mp 1700 3618 38566
intro 38567
dne 38568
mp 946 3618 3618
intro 38570
intro 38571
mp 1697 38569 38572
intro 38573
dne 38574
mp 946 38563 38575
mp 1572 38576 3618
mp 38528 38539 38577
mp 38472 38520 38578
spec 1584 1 3618
spec 1583 17 38580
mp 873 3618 3618
intro 38582
intro 38583
mp 1700 3618 38584
intro 38585
dne 38586
mp 873 38581 38587
mp 38464 38579 38588
mp 38454 38456 38589
mp 752 3618 38590
mp 946 3618 38575
imp 1789 873
imp 829 38593
all 38594
imp 38595 89
imp 38543 38596
imp 38597 89
imp 38598 89
imp 37417 38599
mp 38598 3618 3618
intro 38601
intro 38602
mp 38600 3618 38603
intro 38604
dne 38605
mp 38595 3618 3618
intro 38607
intro 38608
mp 38597 38606 38609
intro 38610
dne 38611
spec 38594 1 38612
+ 285 69
= 38614 38447
imp 38615 89
all 38616
imp 38617 89
imp 38618 89
all 38619
imp 38620 89
spec 1548 127 38455
= 38614 38465
imp 38623 89
all 38624
imp 38625 89
imp 38626 89
all 38627
imp 38628 89
+ 313 163
= 38630 38474
imp 38631 89
all 38632
imp 38633 89
imp 38634 89
all 38635
imp 38636 89
= 38630 2087
imp 38638 89
all 38639
imp 38640 89
imp 38641 89
all 38642
imp 38643 89
imp 38489 38644
imp 38637 38645
+ 320 535
= 38647 547
imp 38648 89
all 38649
imp 38650 89
imp 38651 89
all 38652
imp 38653 89
= 38647 538
imp 38655 89
all 38656
imp 38657 89
imp 38658 89
all 38659
imp 38660 89
imp 545 38661
imp 38654 38662
all 38663
spec 1680 127 38517
spec 38664 17 38665
spec 38646 0 38666
+ 285 70
= 38457 38668
imp 38669 89
all 38670
imp 38671 89
imp 38672 89
all 38673
imp 38674 89
spec 38536 127 38538
= 70 313
imp 38677 89
all 38678
imp 38679 89
= 38354 1305
imp 38681 89
all 38682
imp 38683 89
imp 38684 89
all 38685
imp 38686 89
imp 38687 38489
imp 38680 38688
= 489 320
imp 38690 89
all 38691
imp 38692 89
imp 24640 545
imp 38693 38694
all 38695
spec 1690 142 38560
spec 38696 17 38697
spec 38689 127 38698
mp 829 38699 3618
= 31011 1305
imp 38701 89
all 38702
imp 38703 89
imp 38704 89
all 38705
imp 38706 89
+ 313 1295
= 24784 38708
imp 38709 89
all 38710
imp 38711 89
imp 38712 89
all 38713
imp 38714 89
imp 38707 38715
spec 24801 127 24802
spec 38716 17 38717
mp 2061 38718 3618
mp 38351 38700 38719
mp 38675 38676 38720
mp 38629 38667 38721
mp 873 38581 3618
mp 38464 38722 38723
mp 38621 38622 38724
mp 946 38613 38725
mp 829 38726 3618
intro 38727
intro 38728
gen 38729
mp 1703 38592 38730
intro 38731
mp 1706 38591 38732
intro 38733
intro 38734
intro 38735
gen 38736
gen 38737
gen 38738
gen 38739
mp 1715 38445 38740
intro 38741
= 31134 682
imp 38743 89
all 38744
imp 38745 89
imp 38746 89
all 38747
imp 38748 89
= 38354 2233
imp 38750 89
all 38751
imp 38752 89
imp 38753 89
all 38754
imp 38755 89
+ 313 2388
= 38757 2391
imp 38758 89
all 38759
imp 38760 89
imp 38761 89
all 38762
imp 38763 89
* 320 564
+ 285 38765
= 38766 2233
imp 38767 89
all 38768
imp 38769 89
spec 38762 69 3618
* 313 69
+ 142 38772
+ 127 36956
= 38773 38774
spec 38768 70 3618
= 38766 1
* 31120 5
+ 142 38778
* 14962 17
+ 285 38780
= 38781 1
+ 127 36955
* 14962 5
+ 142 38784
= 38785 1
* 1 31231
+ 38787 127
* 320 163
+ 142 38789
= 1 38790
= 38790 1
+ 127 38787
spec 26589 38787 26590
= 38790 143
= 38789 1
* 313 10787
* 320 36771
= 38798 1
* 1 31120
* 5 14962
= 38801 59
= 1295 21931
spec 66 313 3618
spec 38803 17 38804
refl 38800
law 38806
subst 38802 31120 31231 38805 38807
* 9827 17
* 2516 1
* 5 1295
= 38810 38811
spec 85 313 36785
spec 38812 17 38813
* 681 17
* 1293 127
= 38816 2609
spec 38803 1 38804
refl 38815
law 38819
subst 38817 681 9827 38818 38820
= 1 38816
* 2388 1
* 294 59
= 38823 38824
all 38825
spec 86 313 3618
spec 38826 1 38827
spec 36800 17 38828
subst 38822 38815 38797 38829 38820
subst 38799 38815 38809 38821 38830
subst 38799 38809 38800 38814 38831
subst 38799 38800 38787 38808 38832
= 38789 1295
refl 36956
law 38835
subst 38834 70 10787 36812 38836
subst 38796 38797 38787 38833 38837
refl 38774
law 38839
subst 38795 36956 38787 38838 38840
subst 38792 38793 38788 38794 38841
subst 38791 38774 38788 38842 38840
= 38785 143
= 38784 1
* 31246 5
= 38846 1
* 17 9827
* 127 2516
= 38849 1
* 10787 313
spec 36834 313 36835
* 70 313
* 163 320
= 38854 21931
refl 38853
law 38856
subst 38855 70 10787 36812 38857
= 1 38854
spec 36846 313 36852
subst 38859 38853 38848 38860 38857
subst 38850 38853 38851 38858 38861
subst 38850 38851 38787 38852 38862
* 127 1293
= 38864 489
refl 36944
law 38866
subst 38865 681 9827 38818 38867
* 127 1295
= 37104 38869
spec 36850 313 36851
spec 38870 1 38871
subst 38847 36944 38848 38868 38872
subst 38847 38848 38787 38863 38873
= 38784 64
refl 36955
law 38876
subst 38875 31120 31231 38805 38877
subst 38845 36943 38787 38874 38878
refl 38783
law 38880
subst 38844 36955 38787 38879 38881
subst 38786 38793 38788 38794 38882
subst 38786 38788 38774 38843 38883
+ 142 64
= 31134 38885
= 1 14962
refl 31120
law 38888
subst 38887 31120 285 3618 38889
subst 38886 285 31120 38890 31213
subst 31210 38783 38774 38884 38891
subst 31256 1565 38774 38892 3618
+ 285 10787
= 38781 38894
refl 38779
law 38896
subst 38895 31120 285 3618 38897
subst 38782 1564 38774 38893 38898
* 5 31231
+ 38900 142
= 1 38781
+ 142 38900
spec 10403 38900 10404
= 38781 10401
= 38780 1
* 31231 5
* 31246 17
= 38908 1
* 17 2474
* 127 31199
= 38911 1
* 36890 313
spec 36894 313 36897
* 69 313
* 564 320
= 38916 21931
refl 38915
law 38918
subst 38917 69 36890 36902 38919
= 1 38916
spec 36908 313 36909
subst 38921 38915 38910 38922 38919
subst 38912 38915 38913 38920 38923
subst 38912 38913 38900 38914 38924
* 17 679
* 127 16748
= 38927 489
spec 38803 5 38804
refl 38926
law 38930
subst 38928 679 2474 38929 38931
spec 38870 5 38871
subst 38909 38926 38910 38932 38933
subst 38909 38910 38900 38925 38934
= 38780 10787
refl 38778
law 38937
subst 38936 31120 31231 38805 38938
subst 38906 38907 38900 38935 38939
subst 38905 38778 38900 38940 38897
subst 38782 38903 38901 38904 38941
subst 38902 38779 38901 38942 38897
= 38766 10401
= 38765 1
* 313 36890
* 320 1809
= 38947 1
* 5 31120
* 17 14962
= 38950 70
refl 38949
law 38952
subst 38951 31120 31231 38805 38953
* 2474 17
* 17 1295
= 37054 38956
spec 36895 313 36896
spec 38957 17 38958
* 679 17
* 16748 127
= 38961 2609
refl 38960
law 38963
subst 38962 679 2474 38929 38964
= 1 38961
* 16748 1
* 320 70
= 38967 38968
spec 38826 5 38827
spec 38969 17 38970
subst 38966 38960 38946 38971 38964
subst 38948 38960 38955 38965 38972
subst 38948 38955 38949 38959 38973
subst 38948 38949 38900 38954 38974
= 38765 1295
refl 38772
law 38977
subst 38976 69 36890 36902 38978
subst 38945 38946 38900 38975 38979
refl 38773
law 38981
subst 38944 38772 38900 38980 38982
subst 38777 38903 38901 38904 38983
subst 38777 38901 38779 38943 38984
subst 38777 38779 38774 38899 38985
mp 38775 38776 38986
intro 38987
mp 38770 38771 38988
intro 38989
mp 38764 3618 38990
intro 38991
gen 38992
mp 1568 3618 38993
intro 38994
dne 38995
mp 38756 3618 38996
intro 38997
gen 38998
mp 1571 3618 38999
intro 39000
dne 39001
mp 38749 3618 39002
intro 39003
gen 39004
mp 1685 3618 39005
intro 39006
dne 39007
intro 39008
intro 39009
gen 39010
gen 39011
gen 39012
gen 39013
mp 1692 38742 39014
intro 39015
= 2053 682
imp 39017 89
all 39018
imp 39019 89
imp 39020 89
all 39021
imp 39022 89
= 31011 2233
imp 39024 89
all 39025
imp 39026 89
imp 39027 89
all 39028
imp 39029 89
= 31030 2391
imp 39031 89
all 39032
imp 39033 89
imp 39034 89
all 39035
imp 39036 89
+ 294 3581
= 39038 33430
imp 39039 89
all 39040
imp 39041 89
imp 39042 89
all 39043
imp 39044 89
* 294 148
+ 320 39046
= 39047 2391
imp 39048 89
all 39049
imp 39050 89
spec 39043 150 3618
* 320 150
+ 313 39053
* 320 25
+ 142 39055
= 39054 39056
spec 39049 25 3618
= 39047 1
+ 313 14962
+ 39060 1293
+ 320 3311
+ 39062 16759
= 39063 1
+ 285 16748
+ 39065 1293
* 294 127
+ 313 39067
+ 39068 16759
= 39069 1
+ 38354 16748
+ 313 16759
+ 39072 39067
= 39073 1
+ 2233 16748
+ 12881 39067
= 39076 1
+ 31199 142
+ 21931 39078
* 294 150
+ 285 39080
= 1 39081
= 39081 1
+ 21931 31199
+ 142 39084
* 127 294
+ 2563 39086
+ 285 39087
= 39088 1
+ 142 31199
+ 21931 39090
+ 285 39086
+ 2563 39092
+ 2563 1
= 39093 39094
spec 10403 31199 10404
refl 39091
law 39097
subst 39095 39090 39078 39096 39098
+ 285 39094
+ 2563 10401
= 39100 39101
+ 313 8
+ 5 9813
= 39103 39104
all 39105
spec 34 142 3618
spec 39106 21931 39107
spec 39102 31199 39108
subst 39089 39091 39079 39099 39109
= 39081 10401
= 39080 1
* 320 42
* 294 1613
= 39114 1
+ 1295 16748
+ 2388 39067
= 39117 1
+ 21931 16748
+ 2563 39067
= 39120 39094
= 2390 6942
spec 66 320 3618
spec 39122 17 39123
refl 39119
law 39125
subst 39121 16748 31199 39124 39126
+ 1 39067
= 39117 39128
spec 39122 1 39123
refl 39116
law 39131
subst 39129 1295 21931 39130 39132
subst 39118 39119 39084 39127 39133
* 301 8
+ 3581 1937
= 39135 39136
all 39137
spec 74 320 3618
spec 39138 1 39139
spec 7671 17 39140
subst 39115 39116 39084 39134 39141
= 39080 2390
spec 30670 1 30671
refl 39055
law 39145
subst 39143 25 42 39144 39146
subst 39112 39113 39084 39142 39147
refl 39056
law 39149
subst 39111 39055 39084 39148 39150
subst 39083 39085 39079 39110 39151
subst 39082 39056 39079 39152 39150
+ 21931 142
+ 39154 31199
+ 2563 285
+ 39156 39086
= 39157 1
+ 39156 1
= 39159 39101
* 17 301
+ 39161 5
+ 39162 1
+ 39161 8
= 39163 39164
all 39165
spec 23 21931 3618
spec 39166 142 39167
spec 39160 31199 39168
subst 39158 39091 39079 39099 39169
+ 39154 16748
+ 39156 39067
= 39172 39159
refl 39171
law 39174
subst 39173 16748 31199 39124 39175
= 39076 39128
= 12881 1
+ 142 21931
spec 10403 21931 10404
= 12881 10401
refl 2233
law 39182
subst 39181 1295 21931 39130 39183
subst 39178 39179 39154 39180 39184
refl 39075
law 39186
subst 39177 2233 39154 39185 39187
subst 39077 39171 39155 39176 39188
subst 39077 39155 39079 39170 39189
subst 39077 39079 39056 39153 39190
= 39073 39128
refl 39071
law 39193
subst 39192 38354 2233 3618 39194
subst 39074 39075 39056 39191 39195
+ 31199 285
+ 2516 39197
= 1 39073
+ 2516 285
+ 39200 31199
* 17 294
+ 39202 313
+ 39203 39086
= 39204 1
+ 285 31199
+ 2516 39206
+ 313 39086
+ 39202 39208
+ 39202 1
= 39209 39210
spec 14516 31199 14517
refl 39207
law 39213
subst 39211 39206 39197 39212 39214
+ 39203 1
+ 39202 9813
= 39216 39217
* 127 301
+ 39219 5
+ 39220 1
+ 39219 8
= 39221 39222
all 39223
spec 23 2516 3618
spec 39224 285 39225
spec 39218 31199 39226
subst 39205 39207 39198 39215 39227
+ 39200 16748
+ 39203 39067
= 39230 39216
refl 39229
law 39232
subst 39231 16748 31199 39124 39233
= 39072 1
+ 285 2516
spec 14516 2516 14517
= 39072 9813
spec 39122 5 39123
refl 38354
law 39240
subst 39238 1293 2516 39239 39241
subst 39235 39236 39200 39237 39242
subst 39192 38354 39200 39243 39194
subst 39074 39229 39201 39234 39244
subst 39074 39201 39198 39228 39245
subst 39199 39071 39198 39246 39194
+ 39197 2516
+ 39086 313
+ 39249 39202
= 39250 1
+ 31199 39200
+ 39086 39210
+ 39086 1
+ 39202 39254
= 39253 39255
* 142 301
+ 39257 8
+ 39257 1
+ 5 39259
= 39258 39260
all 39261
spec 34 31199 3618
spec 39262 2516 39263
spec 39256 285 39264
+ 31199 39236
+ 313 39202
+ 39086 39267
= 39268 39254
refl 39266
law 39270
subst 39269 39236 39200 39237 39271
+ 39249 1
+ 39086 9813
= 39273 39274
+ 39257 5
+ 39276 1
= 39277 39258
all 39278
spec 23 31199 3618
spec 39279 285 39280
spec 39275 2516 39281
subst 39251 39266 39252 39272 39282
subst 39251 39252 39198 39265 39283
+ 39197 1293
+ 39249 16759
= 39286 39273
refl 39285
law 39288
subst 39287 1293 2516 39239 39289
+ 1 16759
= 39069 39291
= 39068 1
= 39068 9813
refl 39065
law 39295
subst 39294 16748 31199 39124 39296
subst 39293 39206 39197 39212 39297
refl 39066
law 39299
subst 39292 39065 39197 39298 39300
subst 39070 39285 39248 39290 39301
subst 39070 39248 39198 39284 39302
subst 39070 39198 39071 39247 39303
subst 39070 39071 39056 39196 39304
= 39063 39291
refl 39061
law 39307
subst 39306 39060 39065 3618 39308
subst 39064 39066 39056 39305 39309
+ 31246 313
+ 2516 39311
= 1 39063
+ 39311 2516
+ 22214 320
+ 39315 39202
= 39316 1
+ 2516 313
+ 31246 39318
+ 22214 39210
+ 22214 1
+ 39202 39321
= 39320 39322
+ 22215 8
+ 5 22235
= 39324 39325
all 39326
spec 34 31246 3618
spec 39327 2516 39328
spec 39323 313 39329
+ 313 2516
+ 31246 39331
+ 320 39202
+ 22214 39333
= 39334 39321
spec 7824 2516 7825
refl 39332
law 39337
subst 39335 39331 39318 39336 39338
+ 39315 1
+ 22214 7822
= 39340 39341
+ 22215 5
+ 39343 1
= 39344 39324
all 39345
spec 23 31246 3618
spec 39346 313 39347
spec 39342 2516 39348
subst 39317 39332 39319 39339 39349
subst 39317 39319 39312 39330 39350
+ 39311 1293
+ 39315 16759
= 39353 39340
refl 39352
law 39355
subst 39354 1293 2516 39239 39356
= 39062 1
+ 313 31246
spec 7824 31246 7825
= 39062 7822
spec 39122 127 39123
refl 39060
law 39363
subst 39361 14962 31246 39362 39364
subst 39358 39359 39311 39360 39365
subst 39306 39060 39311 39366 39308
subst 39064 39352 39314 39357 39367
subst 39064 39314 39312 39351 39368
subst 39313 39061 39312 39369 39308
+ 2516 31246
+ 313 39371
+ 39202 22214
+ 320 39373
= 39374 1
+ 2516 39359
+ 320 22214
+ 39202 39377
= 39378 39210
refl 39376
law 39380
subst 39379 39359 39311 39360 39381
+ 320 39210
+ 39202 7822
= 39383 39384
spec 14590 2516 14591
spec 39385 31246 39386
subst 39375 39376 39312 39382 39387
= 39047 7822
= 39046 1
* 320 1613
* 294 1551
= 39392 1
+ 1293 14962
+ 16759 3311
= 39395 1
+ 2516 14962
+ 39202 3311
= 39398 39210
refl 39397
law 39400
subst 39399 14962 31246 39362 39401
+ 1 3311
= 39395 39403
refl 39394
law 39405
subst 39404 1293 2516 39239 39406
subst 39396 39397 39371 39402 39407
* 294 25
+ 16759 2390
= 39409 39410
spec 39138 5 39139
spec 39411 127 39412
subst 39393 39394 39371 39408 39413
= 39046 2390
spec 26589 5 26590
refl 39053
law 39417
subst 39415 150 1613 39416 39418
subst 39390 39391 39371 39414 39419
refl 39054
law 39421
subst 39389 39053 39371 39420 39422
subst 39059 39372 39312 39388 39423
subst 39059 39312 39061 39370 39424
subst 39059 39061 39056 39310 39425
mp 39057 39058 39426
intro 39427
mp 39051 39052 39428
intro 39429
mp 39045 3618 39430
intro 39431
gen 39432
mp 38752 3618 39433
intro 39434
dne 39435
mp 39037 3618 39436
intro 39437
gen 39438
mp 38755 3618 39439
intro 39440
dne 39441
mp 39030 3618 39442
intro 39443
gen 39444
mp 1568 3618 39445
intro 39446
dne 39447
mp 39023 3618 39448
intro 39449
gen 39450
mp 1571 3618 39451
intro 39452
dne 39453
intro 39454
intro 39455
gen 39456
gen 39457
gen 39458
gen 39459
mp 1682 39016 39460
intro 39461
mp 1644 3618 3618
intro 39463
intro 39464
mp 1646 3618 39465
intro 39466
dne 39467
mp 752 3618 3618
intro 39469
intro 39470
mp 1643 39468 39471
intro 39472
dne 39473
mp 752 3618 39474
mp 1646 3618 38584
intro 39476
dne 39477
mp 873 3618 39478
imp 946 873
imp 829 39480
= 70 127
imp 39482 89
all 39483
imp 39484 89
all 39481
imp 39486 89
imp 39485 39487
imp 39488 89
imp 39489 89
imp 37417 39490
mp 39489 3618 3618
intro 39492
intro 39493
mp 39491 3618 39494
intro 39495
dne 39496
mp 39486 3618 3618
intro 39498
intro 39499
mp 39488 39497 39500
intro 39501
dne 39502
spec 39481 1 39503
mp 946 39504 3618
mp 873 39505 3618
intro 39506
intro 39507
gen 39508
mp 1650 39479 39509
intro 39510
mp 1653 39475 39511
intro 39512
intro 39513
gen 39514
gen 39515
gen 39516
mp 1660 39462 39517
intro 39518
mp 102 3618 37746
spec 92 1 3618
mp 92 3618 39521
intro 3618
intro 39523
gen 39524
mp 1631 39522 39525
intro 39526
mp 1634 39520 39527
intro 39528
gen 39529
mp 1638 39519 39530
intro 39531
imp 748 634
imp 136 39533
spec 229 5 3618
spec 39534 1 39535
+ 5 142
= 312 39537
imp 39538 89
all 39539
imp 39540 89
imp 39541 136
imp 1676 39542
+ 5 285
= 184 39544
imp 39545 89
all 39546
imp 39547 89
imp 39548 123
imp 2069 39549
all 39550
spec 1621 17 3618
spec 39551 5 39552
spec 39543 1 39553
mp 545 39554 3618
= 128 1613
imp 39556 89
all 39557
imp 39558 89
= 312 142
imp 39560 89
all 39561
imp 39562 89
imp 1053 31970
imp 39563 39564
spec 31983 17 31984
spec 39565 42 39566
mp 1155 39567 3618
= 25 42
spec 39557 1 3618
mp 39569 39570 39144
intro 39571
mp 39559 39568 39572
mp 1617 39555 39573
mp 123 39536 39574
= 7 1554
imp 39576 89
all 39577
imp 39578 89
= 184 39537
imp 39580 89
all 39581
imp 39582 89
imp 39583 123
imp 1669 39584
spec 39551 1 39552
spec 39585 5 39586
= 23954 38336
imp 39588 89
all 39589
imp 39590 89
imp 39591 89
all 39592
imp 39593 89
imp 1676 39594
= 30709 682
imp 39596 89
all 39597
imp 39598 89
imp 39599 89
all 39600
imp 39601 89
imp 2069 39602
all 39603
spec 557 17 3618
spec 39604 5 39605
spec 39595 1 39606
mp 545 39607 3618
mp 554 39587 39608
= 128 1554
imp 39610 89
all 39611
imp 39612 89
+ 5 17
spec 38136 39614 38145
mp 467 39615 3618
= 18 39614
spec 39611 5 3618
spec 30670 5 30671
mp 39617 39618 39619
intro 39620
mp 39613 39616 39621
mp 39579 39609 39622
mp 219 39575 39623
intro 39624
intro 39625
intro 39626
gen 39627
gen 39628
gen 39629
mp 1628 39532 39630
intro 39631
= 184 17
imp 39633 89
all 39634
imp 39635 89
spec 196 5 3618
+ 1613 1
= 39638 17
imp 39639 89
all 39640
imp 39641 89
= 312 1551
imp 39643 89
all 39644
imp 39645 89
+ 1551 1
= 39647 5
imp 39648 89
all 39649
imp 39650 89
imp 39651 31970
imp 39646 39652
spec 31983 42 31984
spec 39653 5 39654
mp 1617 39655 3618
imp 201 39651
imp 1669 39657
+ 31091 1
= 39659 5
imp 39660 89
all 39661
imp 39662 89
imp 201 39663
imp 2069 39664
all 39665
spec 1611 17 3618
spec 39666 1 39667
spec 39658 5 39668
mp 554 39669 39608
imp 756 467
spec 593 5 3618
spec 39671 1 39672
mp 215 39673 3618
mp 517 39670 39674
mp 39642 39656 39675
mp 39636 39637 39676
intro 39677
dne 39678
intro 39679
intro 39680
gen 39681
gen 39682
gen 39683
mp 1622 39632 39684
intro 39685
= 25 183
imp 39687 89
all 39688
imp 39689 89
= 128 311
imp 39691 89
all 39692
imp 39693 89
imp 31970 136
imp 39694 39695
= 143 17
imp 39697 89
all 39698
imp 39699 89
imp 123 1053
imp 39700 39701
all 39702
spec 140 5 3618
spec 39703 6 39704
spec 39696 1 39705
spec 117 5 3618
mp 39690 39706 39707
mp 201 39708 3618
= 31160 17
imp 39710 89
all 39711
imp 39712 89
= 174 17
imp 39714 89
all 39715
imp 39716 89
= 31160 150
imp 39718 89
all 39719
imp 39720 89
+ 142 285
+ 39722 1
= 39723 148
imp 39724 89
all 39725
imp 39726 89
= 149 5
imp 39728 89
all 39729
imp 39730 89
= 39723 5
imp 39732 89
all 39733
imp 39734 89
imp 39731 39735
imp 39727 39736
+ 285 313
+ 39738 1
= 39739 17
imp 39740 89
all 39741
imp 39742 89
= 39739 5
imp 39744 89
all 39745
imp 39746 89
imp 123 39747
imp 39743 39748
all 39749
spec 140 1554 3618
spec 39750 25 39751
spec 39737 5 39752
= 143 142
imp 39754 89
all 39755
imp 39756 89
= 10401 5
imp 39758 89
all 39759
imp 39760 89
= 39723 26550
imp 39762 89
all 39763
imp 39764 89
imp 39761 39765
imp 39757 39766
= 10401 285
imp 39768 89
all 39769
imp 39770 89
+ 31020 1
= 39772 928
imp 39773 89
all 39774
imp 39775 89
imp 123 39776
imp 39771 39777
all 39778
= 9813 127
imp 39780 89
all 39781
imp 39782 89
+ 23806 1
= 39784 150
imp 39785 89
all 39786
imp 39787 89
imp 123 39788
imp 39783 39789
all 39790
all 39791
spec 159 17 3618
spec 39792 17 39793
spec 39779 127 39794
spec 39767 1 39795
spec 107 17 3618
mp 38021 39796 39797
imp 207 39761
imp 37572 39799
spec 1515 127 3618
spec 39800 1 39801
+ 148 1555
= 1564 39803
imp 39804 89
all 39805
imp 39806 89
imp 39807 89
all 39808
imp 39809 89
imp 39810 37562
imp 37562 39810
imp 39812 89
imp 39811 39813
+ 31020 681
= 2053 39815
imp 39816 89
all 39817
imp 39818 89
imp 39819 89
all 39820
imp 39821 89
imp 39822 37572
imp 37572 39822
imp 39824 89
imp 39823 39825
imp 39826 89
+ 1586 1295
= 30465 39828
imp 39829 89
all 39830
imp 39831 89
imp 39832 89
all 39833
imp 39834 89
= 681 5
imp 39836 89
all 39837
imp 39838 89
imp 39835 39839
imp 39839 39835
imp 39841 89
imp 39840 39842
imp 39843 89
all 39844
spec 1601 127 3618
spec 39845 17 39846
spec 39827 1 39847
mp 39811 3618 3618
intro 39849
intro 39850
mp 39814 39848 39851
intro 39852
dne 39853
= 1 150
refl 25
law 39856
subst 39855 25 5 3618 39857
subst 38550 5 25 39858 3618
mp 39810 39854 39859
mp 37562 39802 39860
mp 207 39861 3618
mp 1053 39798 39862
mp 39721 39753 39863
= 150 1
imp 39865 39731
spec 125 25 3618
spec 39866 5 39867
mp 120 39868 3618
mp 39717 39864 39869
intro 39870
imp 31980 34276
spec 204 17 3618
spec 39872 5 39873
mp 38140 39874 3618
+ 17 0
+ 127 0
= 39877 1
= 39877 128
subst 12398 1 0 3618 5111
refl 39876
law 39881
subst 39879 0 1 39880 39882
subst 39878 25 5 3618 39883
= 1 39877
add0 17
law 39886
subst 39885 39876 17 39887 39882
subst 32795 39876 5 39884 39888
mp 37 39875 39889
intro 39890
mp 207 39871 39891
mp 39713 3618 39892
intro 39893
gen 39894
mp 122 39709 39895
intro 39896
dne 39897
intro 39898
intro 39899
gen 39900
gen 39901
gen 39902
mp 1612 39686 39903
intro 39904
+ 0 537
= 546 39906
imp 39907 89
all 39908
imp 39909 89
imp 39910 89
all 39911
imp 39912 89
+ 0 1555
= 23954 39914
imp 39915 89
all 39916
imp 39917 89
imp 39918 89
all 39919
imp 39920 89
imp 39921 37562
spec 1549 17 3618
spec 39922 1 39923
+ 1586 535
+ 39877 537
= 39925 39926
imp 39927 89
all 39928
imp 39929 89
imp 39930 89
all 39931
imp 39932 89
+ 1554 1552
+ 39876 1555
= 39934 39935
imp 39936 89
all 39937
imp 39938 89
imp 39939 89
all 39940
imp 39941 89
= 1661 39914
imp 39943 89
all 39944
imp 39945 89
imp 39946 89
all 39947
imp 39948 89
imp 39942 39949
+ 1551 679
+ 1554 681
= 39951 39952
imp 39953 89
all 39954
imp 39955 89
imp 39956 89
all 39957
imp 39958 89
imp 39959 38749
all 39960
imp 31082 31073
all 39962
all 39963
spec 1576 17 3618
spec 39964 1 39965
spec 39961 0 39966
spec 39950 5 39967
+ 26585 1552
= 39969 1662
imp 39970 89
all 39971
imp 39972 89
imp 39973 89
all 39974
imp 39975 89
= 1 39876
refl 23922
law 39978
subst 39977 23922 5 23924 39979
refl 8
law 39981
spec 39595 8 39606
mp 1594 39983 3618
subst 39594 8 8 39982 39984
subst 39976 5 23922 39980 39985
mp 39933 39968 39986
mp 39913 39924 39987
intro 39988
mp 1595 3618 39989
= 39925 547
imp 39991 89
all 39992
imp 39993 89
imp 39994 89
all 39995
imp 39996 89
+ 26585 1555
= 23954 39998
imp 39999 89
all 40000
imp 40001 89
imp 40002 89
all 40003
imp 40004 89
imp 39976 40005
spec 39604 8 39605
spec 40006 5 40007
+ 10409 1555
= 23954 40009
imp 40010 89
all 40011
imp 40012 89
imp 40013 89
all 40014
imp 40015 89
imp 39949 39942
imp 38749 39959
all 40018
all 31083
all 40020
spec 1581 17 3618
spec 40021 1 40022
spec 40019 0 40023
spec 40017 5 40024
imp 37562 39921
spec 1584 17 3618
spec 40026 1 40027
mp 1529 40028 3618
mp 39913 40025 40029
subst 40016 8 8 39982 40030
subst 39976 23922 5 23924 40031
mp 39997 40008 40032
intro 40033
mp 1596 39990 40034
intro 40035
gen 40036
gen 40037
gen 40038
mp 1602 39905 40039
intro 40040
= 536 39906
imp 40042 89
all 40043
imp 40044 89
imp 40045 89
all 40046
imp 40047 89
+ 17 3026
= 40049 1540
imp 40050 89
all 40051
imp 40052 89
spec 40046 0 3618
= 36548 38447
spec 40051 1 3618
= 40049 1
= 163 1
+ 0 163
= 1 40059
= 40059 1
+ 0 10787
spec 3 10787 3618
= 40059 2
refl 38447
law 40065
subst 40064 70 10787 36812 40066
subst 40061 40062 10787 40063 40067
subst 40060 38447 10787 40068 40066
subst 40058 10787 38447 40069 36812
subst 37403 70 5 3618 37405
subst 634 70 38447 40070 40071
= 40049 25
refl 36548
law 40074
subst 40073 3015 0 8492 40075
subst 40057 23922 5 23924 40076
subst 40057 5 38447 40072 40077
mp 40055 40056 40078
intro 40079
mp 40053 40054 40080
intro 40081
mp 40048 3618 40082
intro 40083
gen 40084
mp 1511 3618 40085
intro 40086
dne 40087
intro 40088
gen 40089
gen 40090
mp 1585 40041 40091
intro 40092
+ 31269 679
+ 26391 681
= 40094 40095
imp 40096 89
all 40097
imp 40098 89
imp 40099 89
all 40100
imp 40101 89
+ 142 313
+ 40103 1293
+ 39722 1295
= 40104 40105
imp 40106 89
all 40107
imp 40108 89
imp 40109 89
all 40110
imp 40111 89
= 31292 40095
imp 40113 89
all 40114
imp 40115 89
spec 40110 5 3618
spec 40114 1 3618
= 31292 1
+ 17 1564
+ 127 31130
= 40121 1
+ 17 1565
+ 127 31134
= 40124 1
= 1 31170
= 31170 1
subst 40127 31140 31137 31169 31177
subst 40126 1556 31137 40128 31176
= 40124 128
refl 40123
law 40131
subst 40130 1565 31143 31215 40132
subst 40125 31144 31137 31150 40133
subst 40125 31137 1556 40129 40134
= 40121 128
refl 40120
law 40137
subst 40136 1564 1565 3618 40138
subst 40122 40123 1556 40135 40139
= 1 40121
subst 40136 1564 31229 31264 40138
subst 40122 31272 31227 31277 40142
subst 40141 40120 31227 40143 40138
subst 40119 31268 31227 31291 31296
subst 40119 31227 40120 40144 40145
subst 40119 40120 1556 40140 40146
mp 1557 40118 40147
intro 40148
mp 40116 40117 40149
intro 40150
mp 40112 3618 40151
intro 40152
gen 40153
mp 1568 3618 40154
intro 40155
dne 40156
mp 40102 3618 40157
intro 40158
gen 40159
mp 1571 3618 40160
intro 40161
dne 40162
intro 40163
gen 40164
gen 40165
gen 40166
gen 40167
mp 1582 40093 40168
intro 40169
= 31130 2054
imp 40171 89
all 40172
imp 40173 89
spec 31016 5 3618
spec 40172 1 3618
= 40120 40123
+ 1 31130
+ 1 31134
= 40178 40179
= 31130 31134
imp 40180 40181
+ 1 39060
= 40183 13
= 39060 5
imp 40184 40185
all 40186
spec 46 1564 3618
spec 40187 1565 40188
spec 40182 17 40189
= 1 40124
subst 40191 40123 31137 40134 40132
subst 40127 31137 40123 40192 40128
subst 40119 1556 40123 40193 3618
= 1 31292
subst 40195 1553 31227 40145 31295
subst 40122 31227 1553 40196 40143
subst 40122 1553 40123 40194 40197
mp 40177 40190 40198
mp 1566 40176 40199
intro 40200
mp 40174 40175 40201
intro 40202
mp 31018 3618 40203
intro 40204
gen 40205
mp 1559 3618 40206
intro 40207
dne 40208
mp 2061 3618 40209
intro 40210
gen 40211
mp 1562 3618 40212
intro 40213
dne 40214
intro 40215
gen 40216
gen 40217
gen 40218
gen 40219
mp 1577 40170 40220
intro 40221
+ 127 161
= 537 40223
imp 40224 89
all 40225
imp 40226 89
= 537 161
imp 40228 89
all 40229
imp 40230 89
= 1555 26550
imp 40232 89
all 40233
imp 40234 89
imp 40235 2876
imp 37572 40236
= 681 18
imp 40238 89
all 40239
imp 40240 89
= 681 17
imp 40242 89
all 40243
imp 40244 89
imp 40241 40245
imp 39839 40246
all 40247
spec 1538 127 3618
spec 40248 17 40249
spec 40237 163 40250
= 163 163
spec 40229 5 3618
refl 163
law 40254
mp 40252 40253 40255
intro 40256
mp 40231 40251 40257
= 489 659
spec 40225 1 3618
= 535 1
= 1 40223
refl 659
law 40263
subst 40262 659 1540 3618 40264
+ 0 535
= 1 40266
= 40266 1
+ 0 2609
spec 3 2609 3618
= 40266 2
refl 1540
law 40272
subst 40271 489 2609 37906 40273
subst 40268 40269 2609 40270 40274
subst 40267 1540 2609 40275 40273
subst 40261 2609 1540 40276 37906
subst 40261 1540 659 40265 40277
mp 40259 40260 40278
intro 40279
mp 40227 40258 40280
mp 1686 3618 40281
intro 40282
gen 40283
mp 1543 3618 40284
intro 40285
dne 40286
mp 726 3618 40287
intro 40288
gen 40289
mp 1546 3618 40290
intro 40291
dne 40292
intro 40293
gen 40294
gen 40295
mp 1550 40222 40296
intro 40297
= 489 39614
imp 40299 89
all 40300
imp 40301 89
= 537 18
imp 40303 89
all 40304
imp 40305 89
imp 40306 37562
imp 37970 40307
= 1555 18
imp 40309 89
all 40310
imp 40311 89
imp 40312 37572
imp 37568 40313
all 40314
spec 1533 17 3618
spec 40315 1 40316
spec 40308 5 40317
mp 1529 40318 3618
spec 15 5 3618
spec 39569 1 40320
subst 37562 8 13 40321 3618
mp 40302 40319 40322
intro 40323
intro 40324
gen 40325
gen 40326
gen 40327
mp 1539 40298 40328
intro 40329
= 537 1586
imp 40331 89
all 40332
+ 26585 1
= 40334 142
imp 40335 89
all 40336
imp 40337 89
subst 483 17 0 3618 16845
spec 102 142 3618
subst 39839 0 17 40339 40340
intro 40341
= 128 0
imp 40343 89
all 40344
imp 40345 89
spec 1520 17 3618
+ 0 142
= 31160 40348
imp 40349 89
all 40350
imp 40351 89
+ 0 5
= 31162 40353
imp 40354 89
all 40355
imp 40356 89
= 143 0
imp 40358 89
all 40359
imp 40360 89
imp 40357 40361
= 28464 18
imp 40363 89
all 40364
imp 40365 89
= 10401 17
imp 40367 89
all 40368
imp 40369 89
imp 40366 40370
all 40371
spec 181 17 3618
spec 40372 0 40373
spec 40362 127 40374
= 40334 40348
imp 40376 89
all 40377
imp 40378 89
= 31160 26585
imp 40380 89
all 40381
imp 40382 89
= 39723 30963
imp 40384 89
all 40385
imp 40386 89
+ 30963 1
= 40388 5
imp 40389 89
all 40390
imp 40391 89
imp 40392 39735
imp 40387 40393
+ 0 127
spec 39750 1586 39751
spec 40394 40395 40396
= 1554 1586
= 26391 1
imp 40399 39735
spec 125 1554 3618
spec 40400 1586 40401
= 1 26585
refl 1586
law 40404
subst 40403 1586 1554 26591 40405
mp 40398 40402 40406
mp 40383 40397 40407
= 143 40348
imp 40409 89
all 40410
imp 40411 89
= 40388 285
imp 40413 89
all 40414
imp 40415 89
imp 39761 40392
imp 40416 40417
+ 313 285
+ 40419 1
= 40420 17
imp 40421 89
all 40422
imp 40423 89
= 40420 5
imp 40425 89
all 40426
imp 40427 89
imp 123 40428
imp 40424 40429
all 40430
spec 140 1586 3618
spec 40431 127 40432
spec 40418 40395 40433
mp 40338 40434 3618
= 127 40395
imp 16902 39761
spec 125 127 3618
spec 40437 40395 40438
= 1 40348
spec 3 127 3618
refl 40395
law 40442
subst 40440 40395 127 40441 40443
mp 40436 40439 40444
mp 40412 40435 40445
mp 40379 40408 40446
mp 40352 40375 40447
mp 40346 40347 40448
mp 482 40342 40449
intro 40450
+ 1552 1
= 40452 142
imp 40453 89
all 40454
imp 40455 89
= 40334 1552
imp 40457 89
all 40458
imp 40459 89
= 40388 31120
imp 40461 89
all 40462
imp 40463 89
+ 31120 1
= 40465 5
imp 40466 89
all 40467
imp 40468 89
imp 40469 40392
imp 40464 40470
spec 40431 537 40432
spec 40471 127 40472
= 1586 537
= 26585 1
imp 40475 40392
spec 125 1586 3618
spec 40476 537 40477
= 1 1552
refl 537
law 40480
subst 40479 537 1586 3618 40481
mp 40474 40478 40482
mp 40460 40473 40483
+ 8535 1
= 40485 142
imp 40486 89
all 40487
imp 40488 89
= 40452 8535
imp 40490 89
all 40491
imp 40492 89
= 40465 14940
imp 40494 89
all 40495
imp 40496 89
+ 14940 1
= 40498 5
imp 40499 89
all 40500
imp 40501 89
imp 40502 40469
imp 40497 40503
+ 14962 1
= 40505 17
imp 40506 89
all 40507
imp 40508 89
= 40505 5
imp 40510 89
all 40511
imp 40512 89
imp 123 40513
imp 40509 40514
all 40515
spec 140 537 3618
spec 40516 535 40517
spec 40504 127 40518
= 9813 313
imp 40520 89
all 40521
imp 40522 89
= 40465 679
imp 40524 89
all 40525
imp 40526 89
imp 123 40527
imp 40523 40528
= 7822 320
imp 40530 89
all 40531
imp 40532 89
+ 16748 1
= 40534 1293
imp 40535 89
all 40536
imp 40537 89
imp 123 40538
imp 40533 40539
all 40540
= 6893 127
imp 40542 89
all 40543
imp 40544 89
+ 16759 1
= 40546 163
imp 40547 89
all 40548
imp 40549 89
imp 123 40550
imp 40545 40551
all 40552
all 40553
spec 172 142 3618
spec 40554 142 40555
spec 40541 1 40556
spec 40529 5 40557
spec 107 142 3618
mp 39771 40558 40559
imp 756 748
spec 221 5 3618
spec 40561 1 40562
mp 215 40563 3618
mp 219 40560 40564
mp 40493 40519 40565
= 535 127
= 8535 1
imp 40568 40502
spec 125 535 3618
spec 40569 127 40570
mp 40567 40571 3618
mp 40489 40566 40572
mp 40456 40484 40573
mp 40338 40451 40574
mp 37974 3618 40575
intro 40576
= 681 142
imp 40578 89
all 40579
imp 40580 89
spec 40579 1 3618
= 38336 26585
= 31178 26588
= 679 142
imp 40584 40585
+ 1 16748
= 40587 13
= 16748 5
imp 40588 40589
all 40590
spec 46 1555 3618
spec 40591 127 40592
spec 40586 142 40593
= 2053 1
+ 8535 1555
+ 14940 679
= 40597 1
* 285 25
* 313 150
= 40600 1
= 40600 681
refl 40599
law 40603
subst 40602 25 5 3618 40604
subst 40601 1552 26585 3618 40605
= 1 40600
* 313 128
+ 14940 681
= 40608 40609
* 320 8
+ 1293 1295
= 40611 40612
all 40613
spec 74 285 3618
spec 40614 17 40615
spec 40610 1 40616
subst 40607 40599 40596 40617 40604
subst 40598 40599 26585 40606 40618
= 2053 31178
= 1 14940
refl 8535
law 40622
subst 40621 8535 142 3618 40623
refl 38336
law 40625
subst 40620 142 8535 40624 40626
subst 40595 40596 26585 40619 40627
mp 40583 40594 40628
mp 37971 40582 40629
intro 40630
mp 40581 3618 40631
intro 40632
gen 40633
mp 122 3618 40634
intro 40635
dne 40636
mp 37974 3618 40637
intro 40638
mp 215 40577 40639
intro 40640
dne 40641
mp 37974 3618 40642
intro 40643
gen 40644
mp 40333 3618 40645
intro 40646
dne 40647
mp 37970 3618 40648
intro 40649
gen 40650
mp 725 3618 40651
intro 40652
dne 40653
intro 40654
intro 40655
gen 40656
gen 40657
gen 40658
mp 1534 40330 40659
intro 40660
spec 229 1 3618
spec 228 0 40662
mp 1519 40663 3618
spec 112 1 3618
mp 112 40664 40665
intro 40666
gen 40667
mp 1521 40661 40668
intro 40669
+ 163 1
= 40671 17
imp 40672 89
all 40673
imp 40674 89
= 128 163
imp 40676 89
all 40677
imp 40678 89
= 143 161
imp 40680 89
all 40681
imp 40682 89
= 162 5
imp 40684 89
all 40685
imp 40686 89
imp 40687 1053
imp 40683 40688
imp 123 39761
imp 40370 40690
all 40691
spec 140 17 3618
spec 40692 70 40693
spec 40689 5 40694
= 143 535
imp 40696 89
all 40697
imp 40698 89
imp 250 40699
spec 743 17 3618
spec 40700 1 40701
spec 11851 1 11852
mp 112 40703 40665
subst 206 0 1 3618 7819
mp 206 3618 40705
intro 40706
mp 8117 40704 40707
mp 250 40702 40708
mp 40679 40695 40709
imp 40058 40687
spec 125 70 3618
spec 40711 5 40712
mp 1509 40713 3618
mp 40675 40710 40714
intro 40715
= 163 489
subst 40717 1 0 3618 37405
subst 40058 3015 0 8492 40718
subst 634 70 0 40719 40071
mp 507 3618 40720
intro 40721
mp 207 40716 40722
mp 132 3618 40723
intro 40724
gen 40725
mp 1511 3618 40726
intro 40727
dne 40728
intro 40729
intro 40730
gen 40731
gen 40732
mp 1516 40670 40733
intro 40734
imp 2162 89
all 40736
imp 40737 89
imp 40738 89
all 40739
imp 40740 89
imp 1505 40741
all 40742
imp 2355 89
all 40744
imp 40745 89
imp 40746 89
all 40747
imp 40748 89
ind 1505
imp 360 13727
imp 345 40751
imp 329 40752
imp 310 40753
imp 291 40754
all 40755
all 40756
all 40757
all 40758
all 40759
imp 269 2332
imp 40761 89
imp 40762 89
imp 40760 40763
imp 40764 89
imp 40765 89
imp 284 40766
imp 40767 89
imp 40768 89
imp 269 40769
imp 40770 89
imp 40771 89
all 40772
imp 40773 89
imp 40774 89
all 40775
imp 40776 89
imp 40777 89
all 40778
imp 40779 89
imp 40780 89
all 40781
imp 40782 89
imp 40783 89
all 40784
imp 40785 89
spec 40747 51 3618
spec 40784 0 3618
spec 439 1 3618
mp 439 40788 40789
intro 40790
mp 40786 40787 40791
intro 40792
mp 40749 40750 40793
= 1328 24163
imp 40795 89
all 40796
imp 40797 89
+ 24168 313
= 142 40799
imp 40800 89
all 40801
imp 40802 89
imp 40803 89
imp 40798 40804
imp 40805 89
imp 40806 24189
imp 40807 89
imp 40808 89
imp 24161 40809
imp 40810 89
imp 40811 89
imp 284 40812
imp 40813 89
imp 40814 89
imp 269 40815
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
imp 40829 89
all 40830
imp 40831 89
imp 40832 89
all 40833
imp 40834 89
imp 1383 89
all 40836
imp 40837 89
imp 40838 89
all 40839
imp 40840 89
imp 2453 89
all 40842
imp 40843 89
imp 40844 89
all 40845
+ 19035 2388
= 40847 2413
imp 40848 89
all 40849
imp 40850 89
imp 40851 89
all 40852
imp 40853 89
+ 19044 2388
= 40855 2421
imp 40856 89
all 40857
imp 40858 89
imp 40859 89
all 40860
imp 40861 89
imp 40862 89
imp 40854 40863
imp 40864 89
imp 40865 89
imp 2384 40866
imp 40867 89
imp 40868 89
all 40869
imp 40870 89
imp 40871 89
all 40872
imp 40873 89
imp 2808 40874
imp 11779 89
imp 24393 89
imp 40876 40877
imp 40878 89
imp 40879 89
all 40880
imp 40881 89
imp 40882 89
all 40883
imp 40884 89
imp 1892 40885
all 40886
spec 713 127 3618
spec 40887 5 40888
spec 40875 1 40889
mp 821 40890 3618
= 1328 17613
imp 40892 89
all 40893
imp 40894 89
+ 17618 313
= 142 40896
imp 40897 89
all 40898
imp 40899 89
imp 40900 89
imp 40895 40901
imp 40902 89
imp 40903 17639
imp 40904 89
imp 40905 89
imp 32901 40906
imp 40907 89
imp 40908 89
imp 284 40909
imp 40910 89
imp 40911 89
imp 269 40912
imp 40913 89
imp 40914 89
all 40915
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
imp 40929 89
all 40930
imp 40931 89
imp 33007 89
all 40933
imp 40934 89
imp 40935 89
all 40936
imp 40937 89
imp 32936 89
all 40939
imp 40940 89
spec 40936 5 3618
spec 40939 1 3618
= 4606 8626
imp 40944 89
all 40945
imp 40946 89
+ 8631 301
= 142 40948
imp 40949 89
all 40950
imp 40951 89
imp 40952 89
imp 40947 40953
imp 40954 89
= 1228 8641
imp 40956 89
all 40957
imp 40958 89
+ 8646 294
= 17 40960
imp 40961 89
all 40962
imp 40963 89
imp 40964 89
imp 40959 40965
imp 40966 89
imp 40967 89
imp 40955 40968
imp 40969 89
imp 40970 89
imp 24218 40971
imp 40972 89
imp 40973 89
imp 284 40974
imp 40975 89
imp 40976 89
imp 269 40977
imp 40978 89
imp 40979 89
all 40980
imp 40981 89
imp 40982 89
all 40983
imp 40984 89
imp 40985 89
all 40986
imp 40987 89
imp 40988 89
all 40989
imp 40990 89
imp 2370 2382
imp 40992 89
= 33125 2421
imp 40994 89
all 40995
imp 40996 89
imp 40997 89
all 40998
imp 40999 89
imp 41000 89
imp 33124 41001
imp 41002 89
imp 41003 32936
imp 40993 41004
imp 40991 41005
= 33139 16721
imp 41007 89
all 41008
imp 41009 89
imp 41010 89
all 41011
imp 41012 89
= 33147 12802
imp 41014 89
all 41015
imp 41016 89
imp 41017 89
all 41018
imp 41019 89
imp 41020 89
imp 41013 41021
imp 41022 89
imp 41023 33007
imp 40876 41024
imp 16978 41025
all 41026
imp 16996 14994
imp 41028 89
imp 41029 89
imp 16984 41030
imp 41031 89
imp 41032 89
imp 284 41033
imp 41034 89
imp 41035 89
imp 269 41036
imp 41037 89
imp 41038 89
all 41039
imp 41040 89
imp 41041 89
all 41042
imp 41043 89
imp 41044 89
all 41045
imp 41046 89
imp 41047 89
all 41048
imp 41049 89
+ 35849 3301
= 41051 3303
imp 41052 89
all 41053
imp 41054 89
imp 41055 89
all 41056
imp 41057 89
+ 35858 3301
= 41059 3315
imp 41060 89
all 41061
imp 41062 89
imp 41063 89
all 41064
imp 41065 89
imp 41066 89
imp 41058 41067
imp 41068 89
= 1328 33603
imp 41070 89
all 41071
imp 41072 89
+ 33608 313
= 142 41074
imp 41075 89
all 41076
imp 41077 89
imp 41078 89
imp 41073 41079
imp 41080 89
imp 41081 33632
imp 41082 89
imp 41083 89
imp 33600 41084
imp 41085 89
imp 41086 89
imp 284 41087
imp 41088 89
imp 41089 89
imp 269 41090
imp 41091 89
imp 41092 89
all 41093
imp 41094 89
imp 41095 89
all 41096
imp 41097 89
imp 41098 89
all 41099
imp 41100 89
imp 41101 89
all 41102
imp 41103 89
imp 41069 41104
imp 13536 41105
imp 41050 41106
all 41107
all 41108
imp 402 33746
imp 372 41110
imp 34220 41111
all 41112
all 41113
all 41114
imp 33049 1265
imp 41116 89
imp 41117 89
imp 284 41118
imp 41119 89
imp 41120 89
imp 269 41121
imp 41122 89
imp 41123 89
all 41124
imp 41125 89
imp 41126 89
all 41127
imp 41128 89
imp 41129 89
all 41130
imp 41131 89
imp 41132 89
all 41133
imp 41134 89
imp 1320 4307
all 41136
all 41137
all 41138
all 41139
all 41140
imp 41141 1363
imp 41142 89
imp 41143 89
imp 284 41144
imp 41145 89
imp 41146 89
imp 269 41147
imp 41148 89
imp 41149 89
all 41150
imp 41151 89
imp 41152 89
all 41153
imp 41154 89
imp 41155 89
all 41156
imp 41157 89
imp 41158 89
all 41159
imp 41160 89
imp 3119 41161
imp 11789 41162
imp 41135 41163
all 41164
all 41165
all 41166
all 41167
spec 1391 285 3618
spec 41168 142 41169
spec 41115 127 41170
spec 41109 17 41171
spec 41027 5 41172
spec 41006 1 41173
mp 1285 41174 3618
mp 1292 41175 3618
mp 1315 41176 3618
mp 1383 40943 41177
intro 41178
mp 40941 40942 41179
intro 41180
intro 41181
mp 1315 3618 3618
intro 41183
intro 41184
mp 2452 3618 41185
intro 41186
dne 41187
mp 1315 41182 41188
intro 41189
mp 1292 3618 3618
intro 41191
intro 41192
mp 2452 3618 41193
intro 41194
dne 41195
mp 1292 41190 41196
intro 41197
mp 2453 41198 3618
mp 40938 3618 41199
intro 41200
gen 41201
mp 40843 3618 41202
intro 41203
dne 41204
mp 40932 3618 41205
intro 41206
gen 41207
mp 40846 40891 41208
intro 41209
dne 41210
mp 40841 3618 41211
intro 41212
gen 41213
mp 1501 3618 41214
intro 41215
dne 41216
mp 40835 3618 41217
intro 41218
gen 41219
mp 1504 3618 41220
intro 41221
dne 41222
intro 41223
gen 41224
mp 40743 40794 41225
intro 41226
gen 41227
mp 1508 40735 41228
intro 41229
= 1328 14104
imp 41231 89
all 41232
imp 41233 89
+ 14109 313
= 17 41235
imp 41236 89
all 41237
imp 41238 89
imp 41239 89
imp 41234 41240
imp 41241 89
imp 41242 89
imp 32913 41243
imp 41244 89
imp 41245 89
imp 32901 41246
imp 41247 89
imp 41248 89
imp 284 41249
imp 41250 89
imp 41251 89
imp 269 41252
imp 41253 89
imp 41254 89
all 41255
imp 41256 89
imp 41257 89
all 41258
imp 41259 89
imp 41260 89
all 41261
imp 41262 89
imp 41263 89
all 41264
imp 41265 89
= 1228 33618
imp 41267 89
all 41268
imp 41269 89
+ 33623 294
= 17 41271
imp 41272 89
all 41273
imp 41274 89
imp 41275 89
imp 41270 41276
imp 41277 89
imp 41278 89
imp 33616 41279
imp 41280 89
imp 41281 89
imp 33600 41282
imp 41283 89
imp 41284 89
imp 284 41285
imp 41286 89
imp 41287 89
imp 269 41288
imp 41289 89
imp 41290 89
all 41291
imp 41292 89
imp 41293 89
all 41294
imp 41295 89
imp 41296 89
all 41297
imp 41298 89
imp 41299 89
all 41300
imp 41301 89
= 8011 33694
imp 41303 89
all 41304
imp 41305 89
+ 33699 361
= 142 41307
imp 41308 89
all 41309
imp 41310 89
imp 41311 89
imp 41306 41312
imp 41313 89
= 4606 33709
imp 41315 89
all 41316
imp 41317 89
+ 33714 301
= 17 41319
imp 41320 89
all 41321
imp 41322 89
imp 41323 89
imp 41318 41324
imp 41325 89
imp 41326 89
imp 41314 41327
imp 41328 89
imp 41329 89
imp 33691 41330
imp 41331 89
imp 41332 89
imp 284 41333
imp 41334 89
imp 41335 89
imp 269 41336
imp 41337 89
imp 41338 89
all 41339
imp 41340 89
imp 41341 89
all 41342
imp 41343 89
imp 41344 89
all 41345
imp 41346 89
imp 41347 89
all 41348
imp 41349 89
= 1228 17730
imp 41351 89
all 41352
imp 41353 89
+ 17735 294
= 17 41355
imp 41356 89
all 41357
imp 41358 89
imp 41359 89
imp 41354 41360
imp 41361 89
= 184 5519
imp 41363 89
all 41364
imp 41365 89
imp 41366 1116
all 41367
all 41368
imp 41369 89
imp 41362 41370
imp 41371 89
imp 41372 89
all 41373
imp 41374 89
imp 41375 89
all 41376
= 312 33618
imp 41378 89
all 41379
imp 41380 89
+ 33623 127
= 17 41382
imp 41383 89
all 41384
imp 41385 89
imp 41386 89
imp 41381 41387
imp 41388 89
= 184 1316
imp 41390 89
all 41391
imp 41392 89
imp 1147 790
imp 41393 41394
all 41395
all 41396
imp 41397 89
imp 41389 41398
imp 41399 89
imp 41400 89
all 41401
imp 41402 89
imp 41403 89
all 41404
imp 41405 89
* 183 301
s 41407
= 7 41408
imp 41409 89
all 41410
imp 41411 89
* 1 41408
+ 41413 5
= 361 41414
imp 41415 89
all 41416
imp 41417 89
imp 41418 89
imp 41412 41419
imp 41420 89
imp 41421 790
imp 1100 41422
all 41423
all 41424
imp 41425 89
imp 1096 41426
imp 41427 89
imp 41428 89
all 41429
imp 41430 89
imp 41431 89
all 41432
imp 41433 89
all 41434
= 377 1108
imp 41436 89
all 41437
imp 41438 89
imp 41439 89
imp 1106 41440
imp 41441 89
imp 41442 790
imp 1100 41443
all 41444
all 41445
imp 41446 89
imp 1096 41447
imp 41448 89
imp 41449 89
all 41450
imp 41451 89
imp 41452 89
all 41453
imp 41454 89
all 41455
all 41456
spec 1131 127 3618
spec 41457 17 41458
spec 41435 1227 41459
spec 41406 285 41460
imp 35956 4307
all 41462
all 41463
all 41464
all 41465
all 41466
s 1316
* 41468 127
s 41469
= 5249 41470
imp 41471 89
all 41472
imp 41473 89
* 1 41470
+ 41475 377
= 142 41476
imp 41477 89
all 41478
imp 41479 89
imp 41480 89
imp 41474 41481
imp 41482 89
* 41468 5
s 41484
= 8011 41485
imp 41486 89
all 41487
imp 41488 89
* 1 41485
+ 41490 361
= 17 41491
imp 41492 89
all 41493
imp 41494 89
imp 41495 89
imp 41489 41496
imp 41497 89
imp 41498 89
imp 41483 41499
imp 41500 89
imp 41501 89
imp 41467 41502
imp 41503 89
imp 41504 89
imp 284 41505
imp 41506 89
imp 41507 89
imp 269 41508
imp 41509 89
imp 41510 89
all 41511
imp 41512 89
imp 41513 89
all 41514
imp 41515 89
imp 41516 89
all 41517
imp 41518 89
imp 41519 89
all 41520
imp 41521 89
s 4168
= 287 41523
imp 41524 89
all 41525
imp 41526 89
imp 41527 4688
all 41528
all 41529
all 41530
all 41531
all 41532
s 15247
* 41534 127
s 41535
= 5316 41536
imp 41537 89
all 41538
imp 41539 89
* 1 41536
+ 41541 1393
= 142 41542
imp 41543 89
all 41544
imp 41545 89
imp 41546 89
imp 41540 41547
imp 41548 89
* 41534 5
s 41550
= 5249 41551
imp 41552 89
all 41553
imp 41554 89
* 1 41551
+ 41556 377
= 17 41557
imp 41558 89
all 41559
imp 41560 89
imp 41561 89
imp 41555 41562
imp 41563 89
imp 41564 89
imp 41549 41565
imp 41566 89
imp 41567 89
imp 41533 41568
imp 41569 89
imp 41570 89
imp 284 41571
imp 41572 89
imp 41573 89
imp 269 41574
imp 41575 89
imp 41576 89
all 41577
imp 41578 89
imp 41579 89
all 41580
imp 41581 89
imp 41582 89
all 41583
imp 41584 89
imp 41585 89
all 41586
imp 41587 89
= 184 15247
imp 41589 89
all 41590
imp 41591 89
imp 41592 1116
all 41593
all 41594
imp 41595 89
imp 41326 41596
imp 41597 89
imp 41598 89
all 41599
imp 41600 89
imp 41601 89
all 41602
= 312 41485
imp 41604 89
all 41605
imp 41606 89
+ 41490 127
= 17 41608
imp 41609 89
all 41610
imp 41611 89
imp 41612 89
imp 41607 41613
imp 41614 89
= 184 15373
imp 41616 89
all 41617
imp 41618 89
imp 41619 41394
all 41620
all 41621
imp 41622 89
imp 41615 41623
imp 41624 89
imp 41625 89
all 41626
imp 41627 89
imp 41628 89
all 41629
imp 41630 89
spec 41435 8010 41459
spec 41631 313 41632
s 4277
= 287 41634
imp 41635 89
all 41636
imp 41637 89
imp 41638 4796
all 41639
all 41640
all 41641
all 41642
all 41643
s 15373
* 41645 127
s 41646
= 5520 41647
imp 41648 89
all 41649
imp 41650 89
* 1 41647
+ 41652 1398
= 142 41653
imp 41654 89
all 41655
imp 41656 89
imp 41657 89
imp 41651 41658
imp 41659 89
* 41645 5
s 41661
= 5316 41662
imp 41663 89
all 41664
imp 41665 89
* 1 41662
+ 41667 1393
= 17 41668
imp 41669 89
all 41670
imp 41671 89
imp 41672 89
imp 41666 41673
imp 41674 89
imp 41675 89
imp 41660 41676
imp 41677 89
imp 41678 89
imp 41644 41679
imp 41680 89
imp 41681 89
imp 284 41682
imp 41683 89
imp 41684 89
imp 269 41685
imp 41686 89
imp 41687 89
all 41688
imp 41689 89
imp 41690 89
all 41691
imp 41692 89
imp 41693 89
all 41694
imp 41695 89
imp 41696 89
all 41697
imp 41698 89
s 4658
= 287 41700
imp 41701 89
all 41702
imp 41703 89
imp 41704 5512
all 41705
all 41706
all 41707
all 41708
all 41709
s 20017
* 41711 127
s 41712
= 5723 41713
imp 41714 89
all 41715
imp 41716 89
* 1 41713
+ 41718 1173
= 142 41719
imp 41720 89
all 41721
imp 41722 89
imp 41723 89
imp 41717 41724
imp 41725 89
* 41711 5
s 41727
= 5520 41728
imp 41729 89
all 41730
imp 41731 89
* 1 41728
+ 41733 1398
= 17 41734
imp 41735 89
all 41736
imp 41737 89
imp 41738 89
imp 41732 41739
imp 41740 89
imp 41741 89
imp 41726 41742
imp 41743 89
imp 41744 89
imp 41710 41745
imp 41746 89
imp 41747 89
imp 284 41748
imp 41749 89
imp 41750 89
imp 269 41751
imp 41752 89
imp 41753 89
all 41754
imp 41755 89
imp 41756 89
all 41757
imp 41758 89
imp 41759 89
all 41760
imp 41761 89
imp 41762 89
all 41763
imp 41764 89
= 320 262
imp 41766 89
all 41767
imp 41768 89
imp 41769 89
imp 260 41770
imp 41771 89
= 1393 303
imp 41773 89
all 41774
imp 41775 89
imp 41776 89
imp 300 41777
imp 41778 89
= 1393 338
imp 41780 89
all 41781
imp 41782 89
imp 41783 89
imp 336 41784
imp 41785 89
imp 41786 4793
imp 329 41787
imp 41779 41788
imp 41638 41789
all 41790
all 41791
all 41792
all 41793
all 41794
= 320 41653
imp 41796 89
all 41797
imp 41798 89
imp 41799 89
imp 41651 41800
imp 41801 89
imp 41802 41676
imp 41803 89
imp 41804 89
imp 41795 41805
imp 41806 89
imp 41807 89
imp 284 41808
imp 41809 89
imp 41810 89
imp 41772 41811
imp 41812 89
imp 41813 89
all 41814
imp 41815 89
imp 41816 89
all 41817
imp 41818 89
imp 41819 89
all 41820
imp 41821 89
spec 41763 127 3618
imp 35548 4685
imp 329 41824
imp 35521 41825
imp 41527 41826
all 41827
all 41828
all 41829
all 41830
all 41831
* 41534 285
s 41833
= 5316 41834
imp 41835 89
all 41836
imp 41837 89
* 1 41834
+ 41839 1393
= 313 41840
imp 41841 89
all 41842
imp 41843 89
imp 41844 89
imp 41838 41845
imp 41846 89
imp 41847 41565
imp 41848 89
imp 41849 89
imp 41832 41850
imp 41851 89
imp 41852 89
imp 284 41853
imp 41854 89
imp 41855 89
imp 35494 41856
imp 41857 89
imp 41858 89
all 41859
imp 41860 89
imp 41861 89
all 41862
imp 41863 89
spec 41820 17 3618
= 254 34811
imp 41866 89
all 41867
imp 41868 89
+ 34816 51
= 285 41870
imp 41871 89
all 41872
imp 41873 89
imp 41874 89
imp 41869 41875
imp 41876 89
= 127 277
imp 41878 89
all 41879
imp 41880 89
imp 41881 89
imp 275 41882
imp 41883 89
* 286 301
s 41885
= 293 41886
imp 41887 89
all 41888
imp 41889 89
* 1 41886
+ 41891 142
= 361 41892
imp 41893 89
all 41894
imp 41895 89
imp 41896 89
imp 41890 41897
imp 41898 89
= 294 322
imp 41900 89
all 41901
imp 41902 89
imp 41903 89
imp 319 41904
imp 41905 89
* 330 301
s 41907
= 184 41908
imp 41909 89
all 41910
imp 41911 89
* 1 41908
+ 41913 17
= 361 41914
imp 41915 89
all 41916
imp 41917 89
imp 41918 89
imp 41912 41919
imp 41920 89
= 294 353
imp 41922 89
all 41923
imp 41924 89
imp 41925 89
imp 351 41926
imp 41927 89
imp 41928 4303
imp 41921 41929
imp 41906 41930
imp 41899 41931
imp 35956 41932
all 41933
all 41934
all 41935
all 41936
all 41937
* 41468 142
s 41939
= 5249 41940
imp 41941 89
all 41942
imp 41943 89
* 1 41940
+ 41945 377
= 285 41946
imp 41947 89
all 41948
imp 41949 89
imp 41950 89
imp 41944 41951
imp 41952 89
= 127 41491
imp 41954 89
all 41955
imp 41956 89
imp 41957 89
imp 41489 41958
imp 41959 89
imp 41960 89
imp 41953 41961
imp 41962 89
imp 41963 89
imp 41938 41964
imp 41965 89
imp 41966 89
imp 41884 41967
imp 41968 89
imp 41969 89
imp 41877 41970
imp 41971 89
imp 41972 89
all 41973
imp 41974 89
spec 41862 5 3618
spec 41973 1 3618
= 246 5519
imp 41978 89
all 41979
imp 41980 89
= 246 1316
imp 41982 89
all 41983
imp 41984 89
s 6914
= 7 41986
imp 41987 89
all 41988
imp 41989 89
* 1 41986
+ 41991 5
= 301 41992
imp 41993 89
all 41994
imp 41995 89
imp 41996 89
imp 41990 41997
imp 41998 89
imp 41999 34836
imp 41985 42000
imp 41421 31841
imp 41592 42002
all 42003
spec 42004 0 3618
spec 42001 51 42005
spec 444 1393 3618
mp 41981 42006 42007
mp 35279 42008 3618
mp 269 3618 42009
= 246 34839
imp 42011 89
all 42012
imp 42013 89
+ 34844 0
= 313 42015
imp 42016 89
all 42017
imp 42018 89
imp 42019 89
imp 42014 42020
imp 42021 89
= 7 35365
imp 42023 89
all 42024
imp 42025 89
+ 35370 5
= 320 42027
imp 42028 89
all 42029
imp 42030 89
imp 42031 89
imp 42026 42032
imp 42033 89
imp 42034 32794
imp 41985 42035
spec 41594 0 3618
spec 42036 0 42037
mp 41981 42038 42007
mp 42022 42039 3618
mp 284 3618 42040
= 142 3229
imp 42042 89
= 7 35535
imp 42044 89
all 42045
imp 42046 89
+ 35540 5
= 377 42048
imp 42049 89
all 42050
imp 42051 89
imp 42052 89
imp 42047 42053
imp 42054 89
= 312 35508
imp 42056 89
all 42057
imp 42058 89
+ 35513 127
= 377 42060
imp 42061 89
all 42062
imp 42063 89
imp 42064 89
imp 42059 42065
imp 42066 89
= 1328 3172
imp 42068 89
all 42069
imp 42070 89
* 1327 1398
s 42072
= 287 42073
imp 42074 89
all 42075
imp 42076 89
* 1 42073
+ 42078 285
= 1173 42079
imp 42080 89
all 42081
imp 42082 89
imp 42083 89
imp 42077 42084
imp 42085 89
= 293 35605
imp 42087 89
all 42088
imp 42089 89
+ 35610 142
= 1393 42091
imp 42092 89
all 42093
imp 42094 89
imp 42095 89
imp 42090 42096
imp 42097 89
* 12025 1398
s 42099
= 312 42100
imp 42101 89
all 42102
imp 42103 89
* 1 42100
+ 42105 127
= 1173 42106
imp 42107 89
all 42108
imp 42109 89
imp 42110 89
imp 42104 42111
imp 42112 89
= 7 35635
imp 42114 89
all 42115
imp 42116 89
+ 35640 5
= 1393 42118
imp 42119 89
all 42120
imp 42121 89
imp 42122 89
imp 42117 42123
imp 42124 89
= 312 4168
imp 42126 89
all 42127
imp 42128 89
imp 42129 4274
imp 42130 89
+ 18838 4278
= 42132 19350
imp 42133 89
all 42134
imp 42135 89
imp 42136 89
all 42137
imp 42138 89
+ 18847 4278
= 42140 4290
imp 42141 89
all 42142
imp 42143 89
imp 42144 89
all 42145
imp 42146 89
imp 42147 89
imp 42139 42148
imp 42149 89
imp 42150 89
imp 42131 42151
imp 42152 89
imp 42125 42153
imp 42113 42154
imp 42098 42155
imp 42086 42156
imp 42071 42157
= 1246 4168
imp 42159 89
all 42160
imp 42161 89
* 1245 1173
s 42163
= 1328 42164
imp 42165 89
all 42166
imp 42167 89
* 1 42164
+ 42169 313
= 1178 42170
imp 42171 89
all 42172
imp 42173 89
imp 42174 89
imp 42168 42175
imp 42176 89
= 287 35698
imp 42178 89
all 42179
imp 42180 89
+ 35703 285
= 1398 42182
imp 42183 89
all 42184
imp 42185 89
imp 42186 89
imp 42181 42187
imp 42188 89
* 2108 1173
s 42190
= 184 42191
imp 42192 89
all 42193
imp 42194 89
* 1 42191
+ 42196 17
= 1178 42197
imp 42198 89
all 42199
imp 42200 89
imp 42201 89
imp 42195 42202
imp 42203 89
= 7 35728
imp 42205 89
all 42206
imp 42207 89
+ 35733 5
= 1398 42209
imp 42210 89
all 42211
imp 42212 89
imp 42213 89
imp 42208 42214
imp 42215 89
+ 2387 4659
= 42217 4662
imp 42218 89
all 42219
imp 42220 89
imp 42221 89
all 42222
imp 42223 89
+ 2400 4659
= 42225 4671
imp 42226 89
all 42227
imp 42228 89
imp 42229 89
all 42230
imp 42231 89
imp 42232 89
imp 42224 42233
imp 42234 89
imp 42235 89
imp 4657 42236
imp 42237 89
imp 42216 42238
imp 42204 42239
imp 42189 42240
imp 42177 42241
imp 42162 42242
all 42243
= 1228 4277
imp 42245 89
all 42246
imp 42247 89
* 1227 1178
s 42249
= 1246 42250
imp 42251 89
all 42252
imp 42253 89
* 1 42250
+ 42255 320
= 1190 42256
imp 42257 89
all 42258
imp 42259 89
imp 42260 89
imp 42254 42261
imp 42262 89
= 312 35790
imp 42264 89
all 42265
imp 42266 89
+ 35795 127
= 1173 42268
imp 42269 89
all 42270
imp 42271 89
imp 42272 89
imp 42267 42273
imp 42274 89
* 12609 1178
s 42276
= 184 42277
imp 42278 89
all 42279
imp 42280 89
* 1 42277
+ 42282 17
= 1190 42283
imp 42284 89
all 42285
imp 42286 89
imp 42287 89
imp 42281 42288
imp 42289 89
= 7 35820
imp 42291 89
all 42292
imp 42293 89
+ 35825 5
= 1173 42295
imp 42296 89
all 42297
imp 42298 89
imp 42299 89
imp 42294 42300
imp 42301 89
+ 35849 4767
= 42303 4770
imp 42304 89
all 42305
imp 42306 89
imp 42307 89
all 42308
imp 42309 89
+ 35858 4767
= 42311 4779
imp 42312 89
all 42313
imp 42314 89
imp 42315 89
all 42316
imp 42317 89
imp 42318 89
imp 42310 42319
imp 42320 89
imp 42321 89
imp 4765 42322
imp 42323 89
imp 42302 42324
imp 42290 42325
imp 42275 42326
imp 42263 42327
imp 42248 42328
all 42329
all 42330
= 4606 4658
imp 42332 89
all 42333
imp 42334 89
* 1229 1190
s 42336
= 293 42337
imp 42338 89
all 42339
imp 42340 89
* 1 42337
+ 42342 142
= 3229 42343
imp 42344 89
all 42345
imp 42346 89
imp 42347 89
imp 42341 42348
imp 42349 89
= 312 35885
imp 42351 89
all 42352
imp 42353 89
+ 35890 127
= 1178 42355
imp 42356 89
all 42357
imp 42358 89
imp 42359 89
imp 42354 42360
imp 42361 89
* 1329 1190
s 42363
= 184 42364
imp 42365 89
all 42366
imp 42367 89
* 1 42364
+ 42369 17
= 3229 42370
imp 42371 89
all 42372
imp 42373 89
imp 42374 89
imp 42368 42375
imp 42376 89
= 7 35915
imp 42378 89
all 42379
imp 42380 89
+ 35920 5
= 1178 42382
imp 42383 89
all 42384
imp 42385 89
imp 42386 89
imp 42381 42387
imp 42388 89
imp 42389 5508
imp 42377 42390
imp 42362 42391
imp 42350 42392
imp 42335 42393
all 42394
all 42395
all 42396
= 287 4766
imp 42398 89
all 42399
imp 42400 89
* 286 3229
s 42402
= 293 42403
imp 42404 89
all 42405
imp 42406 89
* 1 42403
+ 42408 142
= 3160 42409
imp 42410 89
all 42411
imp 42412 89
imp 42413 89
imp 42407 42414
imp 42415 89
= 312 35958
imp 42417 89
all 42418
imp 42419 89
+ 35963 127
= 1190 42421
imp 42422 89
all 42423
imp 42424 89
imp 42425 89
imp 42420 42426
imp 42427 89
* 330 3229
s 42429
= 184 42430
imp 42431 89
all 42432
imp 42433 89
* 1 42430
+ 42435 17
= 3160 42436
imp 42437 89
all 42438
imp 42439 89
imp 42440 89
imp 42434 42441
imp 42442 89
= 7 35988
imp 42444 89
all 42445
imp 42446 89
+ 35993 5
= 1190 42448
imp 42449 89
all 42450
imp 42451 89
imp 42452 89
imp 42447 42453
imp 42454 89
imp 42455 5712
imp 42443 42456
imp 42428 42457
imp 42416 42458
imp 42401 42459
all 42460
all 42461
all 42462
all 42463
spec 42464 142 3618
spec 42397 127 42465
spec 42331 17 42466
spec 42244 5 42467
spec 42158 1 42468
mp 8996 42469 3618
= 184 41523
imp 42471 89
all 42472
imp 42473 89
* 183 1173
s 42475
= 7 42476
imp 42477 89
all 42478
imp 42479 89
* 1 42476
+ 42481 5
= 1178 42482
imp 42483 89
all 42484
imp 42485 89
imp 42486 89
imp 42480 42487
imp 42488 89
* 183 361
s 42490
= 7 42491
imp 42492 89
all 42493
imp 42494 89
* 1 42491
+ 42496 5
= 377 42497
imp 42498 89
all 42499
imp 42500 89
imp 42501 89
imp 42495 42502
imp 42503 89
imp 42489 42504
imp 42474 42505
all 42506
all 42507
= 184 41634
imp 42509 89
all 42510
imp 42511 89
* 183 1178
s 42513
= 7 42514
imp 42515 89
all 42516
imp 42517 89
* 1 42514
+ 42519 5
= 1190 42520
imp 42521 89
all 42522
imp 42523 89
imp 42524 89
imp 42518 42525
imp 42526 89
* 183 377
s 42528
= 7 42529
imp 42530 89
all 42531
imp 42532 89
* 1 42529
+ 42534 5
= 1393 42535
imp 42536 89
all 42537
imp 42538 89
imp 42539 89
imp 42533 42540
imp 42541 89
imp 42527 42542
imp 42512 42543
all 42544
all 42545
= 1328 35952
imp 42547 89
all 42548
imp 42549 89
= 7 35620
imp 42551 89
all 42552
imp 42553 89
+ 35625 5
= 361 42555
imp 42556 89
all 42557
imp 42558 89
imp 42559 89
imp 42554 42560
imp 42561 89
= 7 42073
imp 42563 89
all 42564
imp 42565 89
+ 42078 5
= 1173 42567
imp 42568 89
all 42569
imp 42570 89
imp 42571 89
imp 42566 42572
imp 42573 89
imp 42562 42574
imp 42550 42575
imp 42546 42576
= 184 41700
imp 42578 89
all 42579
imp 42580 89
* 183 1190
s 42582
= 7 42583
imp 42584 89
all 42585
imp 42586 89
* 1 42583
+ 42588 5
= 3229 42589
imp 42590 89
all 42591
imp 42592 89
imp 42593 89
imp 42587 42594
imp 42595 89
* 183 1393
s 42597
= 7 42598
imp 42599 89
all 42600
imp 42601 89
* 1 42598
+ 42603 5
= 1398 42604
imp 42605 89
all 42606
imp 42607 89
imp 42608 89
imp 42602 42609
imp 42610 89
imp 42596 42611
imp 42581 42612
all 42613
all 42614
imp 42504 42489
imp 42474 42616
imp 42615 42617
all 42618
* 183 3229
s 42620
= 7 42621
imp 42622 89
all 42623
imp 42624 89
* 1 42621
+ 42626 5
= 3160 42627
imp 42628 89
all 42629
imp 42630 89
imp 42631 89
imp 42625 42632
imp 42633 89
* 183 1398
s 42635
= 7 42636
imp 42637 89
all 42638
imp 42639 89
* 1 42636
+ 42641 5
= 1173 42642
imp 42643 89
all 42644
imp 42645 89
imp 42646 89
imp 42640 42647
imp 42648 89
imp 42634 42649
imp 675 42650
all 42651
all 42652
imp 42542 42527
imp 1155 42654
imp 42653 42655
all 42656
all 42657
* 183 3160
s 42659
= 7 42660
imp 42661 89
all 42662
imp 42663 89
* 1 42660
+ 42665 5
= 3172 42666
imp 42667 89
all 42668
imp 42669 89
imp 42670 89
imp 42664 42671
imp 42672 89
= 1178 964
imp 42674 89
all 42675
imp 42676 89
imp 42677 89
imp 962 42678
imp 42679 89
imp 42673 42680
imp 675 42681
all 42682
all 42683
= 1398 1061
imp 42685 89
all 42686
imp 42687 89
imp 42688 89
imp 1059 42689
imp 42690 89
imp 42691 42596
imp 1155 42692
imp 42684 42693
all 42694
all 42695
all 42696
* 183 3172
s 42698
= 7 42699
imp 42700 89
all 42701
imp 42702 89
* 1 42699
+ 42704 5
= 4168 42705
imp 42706 89
all 42707
imp 42708 89
imp 42709 89
imp 42703 42710
imp 42711 89
imp 42712 971
imp 675 42713
all 42714
all 42715
imp 1162 42634
imp 1155 42717
imp 42716 42718
all 42719
all 42720
all 42721
all 42722
= 4277 1140
imp 42724 89
all 42725
imp 42726 89
imp 42727 89
imp 1138 42728
imp 42729 89
imp 42730 971
imp 675 42731
all 42732
all 42733
= 3172 964
imp 42735 89
all 42736
imp 42737 89
imp 42738 89
imp 962 42739
imp 42740 89
imp 1162 42741
imp 1155 42742
imp 42734 42743
all 42744
all 42745
all 42746
all 42747
all 42748
spec 1171 1393 3618
spec 42749 377 42750
spec 42723 294 42751
spec 42697 320 42752
spec 42658 20017 42753
spec 42619 142 42754
spec 42577 127 42755
mp 42508 42756 3618
+ 3160 1
= 42758 33681
imp 42759 89
all 42760
imp 42761 89
+ 3172 1
= 42763 5
imp 42764 89
all 42765
imp 42766 89
imp 42767 10491
imp 42071 42768
spec 36056 3229 36057
spec 42769 20017 42770
mp 8996 42771 3618
spec 117 3229 3618
mp 42762 42772 42773
mp 33685 42757 42774
mp 310 42775 3618
mp 35294 42470 42776
imp 42611 1147
imp 42474 42778
all 42779
all 42780
imp 42649 41421
imp 42512 42782
all 42783
all 42784
* 1327 320
s 42786
= 7 42787
imp 42788 89
all 42789
imp 42790 89
* 1 42787
+ 42792 5
= 294 42793
imp 42794 89
all 42795
imp 42796 89
imp 42797 89
imp 42791 42798
imp 42799 89
= 7 35605
imp 42801 89
all 42802
imp 42803 89
+ 35610 5
= 1393 42805
imp 42806 89
all 42807
imp 42808 89
imp 42809 89
imp 42804 42810
imp 42811 89
imp 42800 42812
imp 42550 42813
imp 42785 42814
imp 42581 42505
all 42816
all 42817
imp 1147 42611
imp 42474 42819
imp 42818 42820
all 42821
imp 675 42543
all 42823
all 42824
imp 41421 42649
imp 1155 42826
imp 42825 42827
all 42828
all 42829
= 1398 964
imp 42831 89
all 42832
imp 42833 89
imp 42834 89
imp 962 42835
imp 42836 89
imp 42596 42837
imp 675 42838
all 42839
all 42840
= 377 1061
imp 42842 89
all 42843
imp 42844 89
imp 42845 89
imp 1059 42846
imp 42847 89
imp 42848 42489
imp 1155 42849
imp 42841 42850
all 42851
all 42852
all 42853
imp 42634 971
imp 675 42855
all 42856
all 42857
imp 1162 42527
imp 1155 42859
imp 42858 42860
all 42861
all 42862
all 42863
all 42864
= 3172 1140
imp 42866 89
all 42867
imp 42868 89
imp 42869 89
imp 1138 42870
imp 42871 89
imp 42872 971
imp 675 42873
all 42874
all 42875
= 3229 964
imp 42877 89
all 42878
imp 42879 89
imp 42880 89
imp 962 42881
imp 42882 89
imp 1162 42883
imp 1155 42884
imp 42876 42885
all 42886
all 42887
all 42888
all 42889
all 42890
spec 1171 361 3618
spec 42891 301 42892
spec 42865 313 42893
spec 42854 285 42894
spec 42830 20017 42895
spec 42822 142 42896
spec 42815 17 42897
mp 42781 42898 3618
mp 33685 42899 42774
mp 329 42900 3618
mp 42067 42777 42901
+ 330 1
= 42903 33681
imp 42904 89
all 42905
imp 42906 89
+ 12025 1
= 42908 35952
imp 42909 89
all 42910
imp 42911 89
= 7 42100
imp 42913 89
all 42914
imp 42915 89
+ 42105 5
= 1173 42917
imp 42918 89
all 42919
imp 42920 89
imp 42921 89
imp 42916 42922
imp 42923 89
imp 35663 42924
imp 42912 42925
imp 42546 42926
spec 42619 292 42754
spec 42927 5 42928
mp 42508 42929 3618
= 42908 6
imp 42931 89
all 42932
imp 42933 89
imp 10491 42934
spec 190 292 3618
spec 42935 3229 42936
mp 8996 42937 3618
mp 42907 42930 42938
mp 345 42939 3618
mp 35309 42902 42940
* 12025 320
s 42942
= 7 42943
imp 42944 89
all 42945
imp 42946 89
* 1 42943
+ 42948 5
= 294 42949
imp 42950 89
all 42951
imp 42952 89
imp 42953 89
imp 42947 42954
imp 42955 89
imp 42956 42125
imp 42912 42957
imp 42785 42958
spec 42822 292 42896
spec 42959 1 42960
mp 42781 42961 3618
mp 42907 42962 42938
mp 360 42963 3618
mp 42055 42941 42964
intro 42965
= 10401 3160
imp 42967 89
all 42968
imp 42969 89
= 9813 5
imp 42971 89
all 42972
imp 42973 89
imp 17070 10491
imp 42974 42975
spec 225 142 3618
spec 42976 3229 42977
= 1328 6
imp 42979 89
all 42980
imp 42981 89
imp 42982 42974
spec 736 142 3618
spec 42983 3229 42984
mp 33685 42985 3618
mp 42970 42978 42986
mp 42043 42987 3618
mp 8996 42966 42988
mp 4194 3618 42989
intro 42990
= 5723 347
imp 42992 89
all 42993
imp 42994 89
+ 352 1173
= 320 42996
imp 42997 89
all 42998
imp 42999 89
imp 43000 89
imp 42995 43001
imp 43002 89
= 184 42943
imp 43004 89
all 43005
imp 43006 89
+ 42948 17
= 294 43008
imp 43009 89
all 43010
imp 43011 89
imp 43012 89
imp 43007 43013
imp 43014 89
imp 42956 119
imp 43015 43016
* 2108 294
s 43018
= 184 43019
imp 43020 89
all 43021
imp 43022 89
* 1 43019
+ 43024 17
= 301 43025
imp 43026 89
all 43027
imp 43028 89
imp 43029 89
imp 43023 43030
imp 43031 89
= 7 43019
imp 43033 89
all 43034
imp 43035 89
+ 43024 5
= 301 43037
imp 43038 89
all 43039
imp 43040 89
imp 43041 89
imp 43036 43042
imp 43043 89
imp 43044 119
imp 43032 43045
all 43046
* 311 301
s 43048
= 184 43049
imp 43050 89
all 43051
imp 43052 89
* 1 43049
+ 43054 17
= 361 43055
imp 43056 89
all 43057
imp 43058 89
imp 43059 89
imp 43053 43060
imp 43061 89
= 7 43049
imp 43063 89
all 43064
imp 43065 89
+ 43054 5
= 361 43067
imp 43068 89
all 43069
imp 43070 89
imp 43071 89
imp 43066 43072
imp 43073 89
imp 43074 119
imp 43062 43075
all 43076
all 43077
= 377 915
imp 43079 89
all 43080
imp 43081 89
imp 43082 89
imp 913 43083
imp 43084 89
= 377 1035
imp 43086 89
all 43087
imp 43088 89
imp 43089 89
imp 1034 43090
imp 43091 89
imp 43092 119
imp 43085 43093
all 43094
all 43095
all 43096
spec 1048 313 3618
spec 43097 285 43098
spec 43078 292 43099
spec 43047 1 43100
spec 43017 1398 43101
mp 360 43102 3618
+ 15247 1
s 6
* 43105 320
s 43106
= 43104 43107
imp 43108 89
all 43109
imp 43110 89
* 1 43107
+ 43112 1178
= 294 43113
imp 43114 89
all 43115
imp 43116 89
imp 43117 89
imp 43111 43118
imp 43119 89
subst 7985 142 3229 3618 7987
subst 43120 3229 142 43121 3618
mp 43003 43103 43122
subst 12398 1 1398 43123 5111
= 43104 4168
imp 43125 89
all 43126
imp 43127 89
imp 43128 89
imp 4273 43129
imp 43130 89
= 42132 4290
imp 43132 89
all 43133
imp 43134 89
imp 43135 89
all 43136
imp 43137 89
+ 1190 4280
= 42140 43139
imp 43140 89
all 43141
imp 43142 89
imp 43143 89
all 43144
imp 43145 89
imp 43146 89
imp 43138 43147
imp 43148 89
imp 43149 89
imp 43131 43150
imp 43151 89
= 43104 332
imp 43153 89
all 43154
imp 43155 89
+ 337 1178
= 301 43157
imp 43158 89
all 43159
imp 43160 89
imp 43161 89
imp 43156 43162
imp 43163 89
= 312 35650
imp 43165 89
all 43166
imp 43167 89
+ 35655 127
= 361 43169
imp 43170 89
all 43171
imp 43172 89
imp 43173 89
imp 43168 43174
imp 43175 89
imp 35663 634
imp 43176 43177
= 184 35743
imp 43179 89
all 43180
imp 43181 89
+ 35748 17
= 377 43183
imp 43184 89
all 43185
imp 43186 89
imp 43187 89
imp 43182 43188
imp 43189 89
imp 35756 119
imp 43190 43191
all 43192
* 311 377
s 43194
= 184 43195
imp 43196 89
all 43197
imp 43198 89
* 1 43195
+ 43200 17
= 1393 43201
imp 43202 89
all 43203
imp 43204 89
imp 43205 89
imp 43199 43206
imp 43207 89
= 7 43195
imp 43209 89
all 43210
imp 43211 89
+ 43200 5
= 1393 43213
imp 43214 89
all 43215
imp 43216 89
imp 43217 89
imp 43212 43218
imp 43219 89
imp 43220 119
imp 43208 43221
all 43222
all 43223
= 1398 915
imp 43225 89
all 43226
imp 43227 89
imp 43228 89
imp 913 43229
imp 43230 89
= 1398 1035
imp 43232 89
all 43233
imp 43234 89
imp 43235 89
imp 1034 43236
imp 43237 89
imp 43238 119
imp 43231 43239
all 43240
all 43241
all 43242
spec 1048 294 3618
spec 43243 320 43244
spec 43224 292 43245
spec 43193 5 43246
spec 43178 1173 43247
mp 345 43248 3618
+ 15373 1
* 43105 301
s 43251
= 43250 43252
imp 43253 89
all 43254
imp 43255 89
* 1 43252
+ 43257 1190
= 361 43258
imp 43259 89
all 43260
imp 43261 89
imp 43262 89
imp 43256 43263
imp 43264 89
subst 43265 3229 142 43121 3618
mp 43164 43249 43266
subst 508 5 1173 43267 7471
= 43250 4168
imp 43269 89
all 43270
imp 43271 89
imp 43272 43129
imp 43273 89
+ 2399 2219
+ 43275 4278
+ 3229 4280
= 43276 43277
imp 43278 89
all 43279
imp 43280 89
imp 43281 89
all 43282
imp 43283 89
+ 313 2230
+ 43285 4278
= 43286 43139
imp 43287 89
all 43288
imp 43289 89
imp 43290 89
all 43291
imp 43292 89
imp 43293 89
imp 43284 43294
imp 43295 89
imp 43296 89
imp 43274 43297
imp 43298 89
= 43250 315
imp 43300 89
all 43301
imp 43302 89
+ 321 1190
= 320 43304
imp 43305 89
all 43306
imp 43307 89
imp 43308 89
imp 43303 43309
imp 43310 89
= 293 42787
imp 43312 89
all 43313
imp 43314 89
+ 42792 142
= 294 43316
imp 43317 89
all 43318
imp 43319 89
imp 43320 89
imp 43315 43321
imp 43322 89
imp 42800 32795
imp 43323 43324
* 1245 294
s 43326
= 184 43327
imp 43328 89
all 43329
imp 43330 89
* 1 43327
+ 43332 17
= 301 43333
imp 43334 89
all 43335
imp 43336 89
imp 43337 89
imp 43331 43338
imp 43339 89
= 7 43327
imp 43341 89
all 43342
imp 43343 89
+ 43332 5
= 301 43345
imp 43346 89
all 43347
imp 43348 89
imp 43349 89
imp 43344 43350
imp 43351 89
imp 43352 119
imp 43340 43353
all 43354
spec 43078 142 43099
spec 43355 17 43356
spec 43325 1178 43357
mp 329 43358 3618
+ 20017 1
* 6 320
s 43361
= 43360 43362
imp 43363 89
all 43364
imp 43365 89
* 1 43362
+ 43367 3229
= 294 43368
imp 43369 89
all 43370
imp 43371 89
imp 43372 89
imp 43366 43373
imp 43374 89
* 33681 361
s 43376
= 43250 43377
imp 43378 89
all 43379
imp 43380 89
* 1 43377
+ 43382 1190
= 377 43383
imp 43384 89
all 43385
imp 43386 89
imp 43387 89
imp 43381 43388
imp 43389 89
+ 33681 1
= 43391 33681
imp 43392 89
all 43393
imp 43394 89
+ 35952 1
= 43396 35952
imp 43397 89
all 43398
imp 43399 89
* 35952 377
s 43401
= 7 43402
imp 43403 89
all 43404
imp 43405 89
* 1 43402
+ 43407 5
= 1393 43408
imp 43409 89
all 43410
imp 43411 89
imp 43412 89
imp 43406 43413
imp 43414 89
* 35952 320
s 43416
= 7 43417
imp 43418 89
all 43419
imp 43420 89
* 1 43417
+ 43422 5
= 294 43423
imp 43424 89
all 43425
imp 43426 89
imp 43427 89
imp 43421 43428
imp 43429 89
imp 43415 43430
imp 43400 43431
spec 42780 3229 3618
spec 43432 1178 43433
spec 107 20017 3618
mp 43395 43434 43435
mp 43390 43436 3618
subst 43375 3229 142 43121 43437
mp 43311 43359 43438
subst 483 17 1178 43439 16845
* 374 3160
+ 2230 43441
+ 43442 4278
= 43443 43277
imp 43444 89
all 43445
imp 43446 89
imp 43447 89
all 43448
imp 43449 89
+ 17 5305
+ 43451 4278
= 43452 43139
imp 43453 89
all 43454
imp 43455 89
imp 43456 89
all 43457
imp 43458 89
imp 43459 89
imp 43450 43460
imp 43461 89
imp 43462 89
imp 43274 43463
imp 43464 89
= 43360 296
imp 43466 89
all 43467
imp 43468 89
+ 302 3229
= 301 43470
imp 43471 89
all 43472
imp 43473 89
imp 43474 89
imp 43469 43475
imp 43476 89
= 287 35620
imp 43478 89
all 43479
imp 43480 89
+ 35625 285
= 361 43482
imp 43483 89
all 43484
imp 43485 89
imp 43486 89
imp 43481 43487
imp 43488 89
imp 42562 16902
imp 43489 43490
= 184 35713
imp 43492 89
all 43493
imp 43494 89
+ 35718 17
= 377 43496
imp 43497 89
all 43498
imp 43499 89
imp 43500 89
imp 43495 43501
imp 43502 89
= 7 35713
imp 43504 89
all 43505
imp 43506 89
+ 35718 5
= 377 43508
imp 43509 89
all 43510
imp 43511 89
imp 43512 89
imp 43507 43513
imp 43514 89
imp 43515 119
imp 43503 43516
all 43517
spec 43224 142 43245
spec 43518 127 43519
spec 43491 1190 43520
mp 310 43521 3618
* 6 301
s 43523
= 43391 43524
imp 43525 89
all 43526
imp 43527 89
* 1 43524
+ 43529 3160
= 361 43530
imp 43531 89
all 43532
imp 43533 89
imp 43534 89
imp 43528 43535
imp 43536 89
* 33681 1393
s 43538
= 43360 43539
imp 43540 89
all 43541
imp 43542 89
* 1 43539
+ 43544 3229
= 1398 43545
imp 43546 89
all 43547
imp 43548 89
imp 43549 89
imp 43543 43550
imp 43551 89
* 35952 1398
s 43553
= 7 43554
imp 43555 89
all 43556
imp 43557 89
* 1 43554
+ 43559 5
= 1173 43560
imp 43561 89
all 43562
imp 43563 89
imp 43564 89
imp 43558 43565
imp 43566 89
* 35952 301
s 43568
= 7 43569
imp 43570 89
all 43571
imp 43572 89
* 1 43569
+ 43574 5
= 361 43575
imp 43576 89
all 43577
imp 43578 89
imp 43579 89
imp 43573 43580
imp 43581 89
imp 43567 43582
imp 43400 43583
spec 42507 3229 3618
spec 43584 1190 43585
mp 43395 43586 43435
mp 43552 43587 3618
subst 43537 3229 142 43121 43588
mp 43477 43522 43589
subst 16869 127 1190 43590 16877
* 374 3229
+ 5305 43592
+ 43593 4169
+ 1190 4171
= 43594 43595
imp 43596 89
all 43597
imp 43598 89
imp 43599 89
all 43600
imp 43601 89
+ 3160 5170
+ 43603 4169
+ 1178 4171
= 43604 43605
imp 43606 89
all 43607
imp 43608 89
imp 43609 89
all 43610
imp 43611 89
imp 43612 89
imp 43602 43613
imp 43614 89
= 43104 3172
imp 43616 89
all 43617
imp 43618 89
= 5723 3172
imp 43620 89
all 43621
imp 43622 89
imp 43623 89
imp 43619 43624
imp 43625 89
mp 43626 3618 3618
mp 43615 43627 3618
intro 43628
subst 43465 1190 127 43591 43629
subst 43299 1178 17 43440 43630
subst 43152 1173 5 43268 43631
subst 42153 1398 1 43124 43632
mp 4194 3618 43633
intro 43634
mp 42043 42991 43635
intro 43636
dne 43637
intro 43638
intro 43639
intro 43640
intro 43641
intro 43642
gen 43643
gen 43644
gen 43645
gen 43646
gen 43647
mp 33691 3618 43648
mp 41314 3618 3618
mp 41326 43650 3618
intro 43651
mp 41329 43649 43652
intro 43653
mp 41332 42041 43654
intro 43655
mp 41335 42010 43656
intro 43657
mp 41338 41977 43658
intro 43659
mp 41975 41976 43660
intro 43661
mp 41864 41865 43662
intro 43663
mp 41822 41823 43664
intro 43665
intro 43666
mp 41595 3618 3618
intro 43668
intro 43669
mp 41597 3618 43670
intro 43671
dne 43672
mp 41595 43667 43673
intro 43674
mp 41326 3618 3618
intro 43676
intro 43677
mp 41597 3618 43678
intro 43679
dne 43680
mp 41326 43675 43681
intro 43682
mp 41598 43683 3618
mp 41765 3618 43684
intro 43685
gen 43686
mp 41600 3618 43687
intro 43688
dne 43689
mp 41699 3618 43690
intro 43691
gen 43692
mp 41603 41633 43693
intro 43694
dne 43695
intro 43696
mp 41369 3618 3618
intro 43698
intro 43699
mp 41371 3618 43700
intro 43701
dne 43702
mp 41369 43697 43703
intro 43704
mp 41362 3618 3618
intro 43706
intro 43707
mp 41371 3618 43708
intro 43709
dne 43710
mp 41362 43705 43711
intro 43712
mp 41372 43713 3618
mp 41588 3618 43714
intro 43715
gen 43716
mp 41374 3618 43717
intro 43718
dne 43719
mp 41522 3618 43720
intro 43721
gen 43722
mp 41377 41461 43723
intro 43724
dne 43725
intro 43726
mp 1261 3618 3618
intro 43728
intro 43729
mp 1263 3618 43730
intro 43731
dne 43732
mp 1261 43727 43733
intro 43734
mp 1244 3618 3618
intro 43736
intro 43737
mp 1263 3618 43738
intro 43739
dne 43740
mp 1244 43735 43741
intro 43742
mp 1264 3618 3618
intro 43744
intro 43745
mp 1266 3618 43746
intro 43747
dne 43748
mp 1264 43743 43749
intro 43750
mp 1226 3618 3618
intro 43752
intro 43753
mp 1266 3618 43754
intro 43755
dne 43756
mp 1226 43751 43757
intro 43758
mp 1267 3618 3618
intro 43760
intro 43761
mp 1269 3618 43762
intro 43763
dne 43764
mp 1267 43759 43765
intro 43766
mp 1269 3618 34937
intro 43768
dne 43769
mp 284 43767 43770
intro 43771
mp 1270 3618 3618
intro 43773
intro 43774
mp 1272 3618 43775
intro 43776
dne 43777
mp 1270 43772 43778
intro 43779
mp 1272 3618 34953
intro 43781
dne 43782
mp 269 43780 43783
intro 43784
mp 1273 43785 3618
mp 41350 3618 43786
intro 43787
gen 43788
mp 1275 3618 43789
intro 43790
dne 43791
mp 41302 3618 43792
intro 43793
gen 43794
mp 1278 3618 43795
intro 43796
dne 43797
mp 33590 3618 43798
intro 43799
gen 43800
mp 1281 3618 43801
intro 43802
dne 43803
mp 41266 3618 43804
intro 43805
gen 43806
mp 1284 3618 43807
intro 43808
dne 43809
intro 43810
intro 43811
intro 43812
gen 43813
gen 43814
gen 43815
gen 43816
gen 43817
gen 43818
mp 1392 41230 43819
intro 43820
* 311 320
s 43822
= 7 43823
imp 43824 89
all 43825
imp 43826 89
* 1 43823
+ 43828 5
= 294 43829
imp 43830 89
all 43831
imp 43832 89
imp 43833 89
imp 43827 43834
imp 43835 89
imp 43836 89
all 43837
imp 1147 89
all 43839
imp 43840 89
= 361 783
imp 43842 89
all 43843
imp 43844 89
imp 43845 89
imp 772 43846
imp 43847 89
imp 43848 89
all 43849
imp 43850 89
all 43851
spec 800 313 3618
spec 43852 285 43853
spec 43841 5 43854
= 184 43823
imp 43856 89
all 43857
imp 43858 89
+ 43828 17
= 294 43860
imp 43861 89
all 43862
imp 43863 89
imp 43864 89
imp 43859 43865
imp 43866 89
* 292 294
s 43868
= 7 43869
imp 43870 89
all 43871
imp 43872 89
* 1 43869
+ 43874 5
= 301 43875
imp 43876 89
all 43877
imp 43878 89
imp 43879 89
imp 43873 43880
imp 43881 89
* 292 313
s 43883
= 184 43884
imp 43885 89
all 43886
imp 43887 89
* 1 43884
+ 43889 17
= 320 43890
imp 43891 89
all 43892
imp 43893 89
imp 43894 89
imp 43888 43895
imp 43896 89
= 7 43884
imp 43898 89
all 43899
imp 43900 89
+ 43889 5
= 320 43902
imp 43903 89
all 43904
imp 43905 89
imp 43906 89
imp 43901 43907
imp 43908 89
imp 43909 119
imp 43897 43910
* 286 320
s 43912
= 184 43913
imp 43914 89
all 43915
imp 43916 89
* 1 43913
+ 43918 17
= 294 43919
imp 43920 89
all 43921
imp 43922 89
imp 43923 89
imp 43917 43924
imp 43925 89
= 7 43913
imp 43927 89
all 43928
imp 43929 89
+ 43918 5
= 294 43931
imp 43932 89
all 43933
imp 43934 89
imp 43935 89
imp 43930 43936
imp 43937 89
imp 43938 119
imp 43926 43939
all 43940
* 311 294
s 43942
= 184 43943
imp 43944 89
all 43945
imp 43946 89
* 1 43943
+ 43948 17
= 301 43949
imp 43950 89
all 43951
imp 43952 89
imp 43953 89
imp 43947 43954
imp 43955 89
= 7 43943
imp 43957 89
all 43958
imp 43959 89
+ 43948 5
= 301 43961
imp 43962 89
all 43963
imp 43964 89
imp 43965 89
imp 43960 43966
imp 43967 89
imp 43968 119
imp 43956 43969
all 43970
all 43971
= 361 915
imp 43973 89
all 43974
imp 43975 89
imp 43976 89
imp 913 43977
imp 43978 89
= 361 1035
imp 43980 89
all 43981
imp 43982 89
imp 43983 89
imp 1034 43984
imp 43985 89
imp 43986 119
imp 43979 43987
all 43988
all 43989
all 43990
spec 1048 285 3618
spec 43991 142 43992
spec 43972 17 43993
spec 43941 1 43994
spec 43911 5 43995
= 293 285
imp 43997 89
all 43998
imp 43999 89
imp 43882 43909
imp 44000 44001
imp 41421 1115
imp 1100 44003
all 44004
spec 44005 17 3618
spec 44002 1 44006
mp 39563 44007 3618
mp 43836 44008 3618
mp 32479 43996 44009
mp 32639 44010 3618
subst 43882 1 5 44011 3618
mp 43867 3618 44012
intro 44013
gen 44014
mp 43838 43855 44015
intro 44016
dne 44017
intro 44018
intro 44019
intro 44020
gen 44021
gen 44022
gen 44023
gen 44024
gen 44025
gen 44026
gen 44027
mp 1172 43821 44028
intro 44029
imp 825 752
imp 250 44031
all 44032
= 39772 5
imp 44034 89
all 44035
imp 44036 89
imp 44037 89
imp 44033 44038
imp 44039 89
imp 44040 89
imp 250 44041
imp 44042 89
imp 44043 89
all 44044
+ 313 127
+ 44046 1
= 44047 5
imp 44048 89
all 44049
imp 44050 89
imp 44051 89
imp 755 44052
imp 44053 89
imp 44054 89
imp 250 44055
imp 44056 89
imp 44057 89
all 44058
imp 44059 89
spec 765 128 3618
spec 44060 5 44061
= 293 2583
imp 44063 89
all 44064
imp 44065 89
+ 2588 142
= 17 44067
imp 44068 89
all 44069
imp 44070 89
imp 44071 89
imp 44066 44072
imp 44073 89
imp 2377 41394
all 44075
all 44076
imp 44077 89
imp 44074 44078
imp 44079 89
imp 44080 89
all 44081
imp 44082 89
imp 44083 89
all 44084
imp 44085 89
imp 1115 1068
imp 1100 44087
all 44088
all 44089
imp 44090 89
all 44091
imp 30596 89
all 44093
imp 44094 89
imp 44095 752
imp 250 44096
all 44097
imp 1147 1068
imp 2377 44099
all 44100
all 44101
imp 44102 89
all 44103
imp 44104 89
imp 42974 44105
imp 44098 44106
imp 250 44107
= 7822 5
imp 44109 89
all 44110
imp 44111 89
imp 41421 1068
imp 675 44113
all 44114
all 44115
imp 44116 89
all 44117
imp 44118 89
imp 44112 44119
imp 755 44120
imp 250 44121
all 44122
= 377 964
imp 44124 89
all 44125
imp 44126 89
imp 44127 89
imp 962 44128
imp 44129 89
imp 44130 1068
imp 675 44131
all 44132
all 44133
imp 44134 89
all 44135
imp 44136 89
imp 32521 44137
imp 755 44138
imp 250 44139
all 44140
all 44141
spec 1081 142 3618
spec 44142 127 44143
spec 44123 17 44144
spec 44108 1 44145
mp 250 44146 3618
mp 44033 44147 3618
= 10401 31020
imp 44149 89
all 44150
imp 44151 89
= 9813 44046
imp 44153 89
all 44154
imp 44155 89
imp 44051 42974
imp 44156 44157
= 7822 17
imp 44159 89
all 44160
imp 44161 89
imp 123 44112
imp 44162 44163
all 44164
spec 140 142 3618
spec 44165 26550 44166
spec 44158 1 44167
= 26550 26550
spec 44150 5 3618
refl 26550
law 44171
mp 44169 44170 44172
intro 44173
mp 44152 44168 44174
mp 44037 44175 3618
mp 39761 44148 44176
= 287 2768
imp 44178 89
all 44179
imp 44180 89
+ 2773 285
= 17 44182
imp 44183 89
all 44184
imp 44185 89
imp 44186 89
imp 44181 44187
imp 44188 89
imp 2732 41422
all 44190
all 44191
imp 44192 89
imp 44189 44193
imp 44194 89
imp 44195 89
all 44196
imp 44197 89
imp 44198 89
all 44199
imp 44200 89
= 293 6832
imp 44202 89
all 44203
imp 44204 89
+ 6837 142
= 5 44206
imp 44207 89
all 44208
imp 44209 89
imp 44210 89
imp 44205 44211
imp 44212 89
= 142 31834
imp 44214 89
all 44215
imp 44216 89
imp 44217 89
imp 31832 44218
imp 44219 89
= 127 31834
imp 44221 89
all 44222
imp 44223 89
imp 44224 89
imp 31832 44225
imp 44226 89
imp 44220 44227
imp 2377 44228
all 44229
all 44230
imp 44231 89
imp 44213 44232
imp 44233 89
imp 44234 89
all 44235
imp 44095 873
imp 250 44237
all 44238
= 8 313
imp 44240 89
all 44241
imp 44242 89
imp 44243 946
imp 250 44244
all 44245
* 1327 142
s 44247
= 184 44248
imp 44249 89
all 44250
imp 44251 89
* 1 44248
+ 44253 17
= 5 44254
imp 44255 89
all 44256
imp 44257 89
imp 44258 89
imp 44252 44259
imp 44260 89
= 285 964
imp 44262 89
all 44263
imp 44264 89
imp 44265 89
imp 962 44266
imp 44267 89
imp 44268 978
imp 2732 44269
all 44270
all 44271
imp 44272 89
imp 44261 44273
imp 44274 89
imp 44275 89
all 44276
imp 44277 89
imp 748 44278
imp 44246 44279
imp 488 44280
imp 748 829
imp 250 44282
all 44283
= 5 32632
imp 44285 89
all 44286
imp 44287 89
imp 44288 89
imp 32631 44289
imp 44290 89
= 313 1108
imp 44292 89
all 44293
imp 44294 89
imp 44295 89
imp 1106 44296
imp 44297 89
= 127 1108
imp 44299 89
all 44300
imp 44301 89
imp 44302 89
imp 1106 44303
imp 44304 89
imp 44298 44305
imp 675 44306
all 44307
all 44308
imp 44309 89
imp 44291 44310
imp 44311 89
imp 44312 89
all 44313
imp 44314 89
imp 825 44315
imp 44284 44316
imp 821 44317
all 44318
spec 994 1 3618
spec 993 5 44320
spec 44319 127 44321
spec 44281 17 44322
mp 513 44323 3618
mp 44239 44324 3618
= 44047 17
imp 44326 89
all 44327
imp 44328 89
= 128 44046
imp 44330 89
all 44331
imp 44332 89
+ 320 142
= 143 44334
imp 44335 89
all 44336
imp 44337 89
+ 44334 1
= 44339 5
imp 44340 89
all 44341
imp 44342 89
imp 44343 1053
imp 44338 44344
spec 40692 31020 40693
spec 44345 5 44346
= 31091 31020
spec 44331 285 3618
spec 30670 285 30671
mp 44348 44349 44350
intro 44351
mp 44333 44347 44352
mp 44329 44353 3618
mp 132 44325 44354
imp 42504 790
imp 3355 44356
all 44357
all 44358
imp 44359 89
imp 3386 44360
imp 44361 89
imp 44362 89
all 44363
imp 44364 89
imp 44365 89
all 44366
imp 44367 89
spec 44366 1 3618
imp 1147 44227
imp 2377 44370
all 44371
all 44372
imp 44373 89
imp 44213 44374
imp 44375 89
spec 44196 17 3618
mp 44213 3618 3618
= 285 31902
imp 44379 89
all 44380
imp 44381 89
imp 44382 89
imp 31900 44383
imp 44384 89
= 142 31902
imp 44386 89
all 44387
imp 44388 89
imp 44389 89
imp 31900 44390
imp 44391 89
imp 44385 44392
imp 2716 44393
= 285 1108
imp 44395 89
all 44396
imp 44397 89
imp 44398 89
imp 1106 44399
imp 44400 89
imp 44298 44401
imp 3355 44402
all 44403
spec 44404 5 3618
spec 44394 1 44405
mp 2377 44406 3618
imp 43074 44385
imp 2716 44408
imp 42504 44298
imp 3355 44410
all 44411
spec 44412 5 3618
spec 44409 1 44413
mp 2377 44414 3618
mp 1147 44415 3618
mp 44220 44407 44416
intro 44417
intro 44418
gen 44419
gen 44420
mp 44373 44378 44421
intro 44422
mp 44376 44377 44423
intro 44424
mp 44198 44369 44425
intro 44426
intro 44427
mp 44231 3618 3618
intro 44429
intro 44430
mp 44233 3618 44431
intro 44432
dne 44433
mp 44231 44428 44434
intro 44435
intro 44378
intro 44437
mp 44233 3618 44438
intro 44439
dne 44440
mp 44213 44436 44441
intro 44442
mp 44234 44443 3618
mp 44368 3618 44444
intro 44445
gen 44446
mp 44236 44355 44447
intro 44448
dne 44449
mp 44201 3618 44450
intro 44451
gen 44452
mp 44092 44177 44453
intro 44454
dne 44455
intro 44456
mp 44037 3618 3618
intro 44458
intro 44459
mp 44039 3618 44460
intro 44461
dne 44462
mp 44037 44457 44463
intro 44464
mp 44033 3618 3618
intro 44466
intro 44467
mp 44039 3618 44468
intro 44469
dne 44470
mp 44033 44465 44471
intro 44472
mp 44040 3618 3618
intro 44474
intro 44475
mp 44042 3618 44476
intro 44477
dne 44478
mp 44040 44473 44479
intro 44480
mp 250 3618 3618
intro 44482
intro 44483
mp 44042 3618 44484
intro 44485
dne 44486
mp 250 44481 44487
intro 44488
mp 44043 44489 3618
mp 44086 3618 44490
intro 44491
gen 44492
mp 44045 44062 44493
intro 44494
dne 44495
gen 44496
gen 44497
gen 44498
gen 44499
mp 1132 44030 44500
intro 44501
imp 1115 44227
imp 1722 44503
all 44504
all 44505
imp 44506 89
all 44507
imp 44508 89
imp 748 44509
all 44510
spec 44510 5 3618
mp 38017 44512 38043
intro 44513
= 184 292
imp 44515 89
all 44516
imp 44517 89
imp 44518 44503
all 44519
all 44520
imp 44521 89
all 44522
imp 44523 89
imp 467 44524
imp 44510 44525
all 44526
= 2 17
imp 44528 89
all 44529
imp 44530 89
imp 1924 1069
all 44532
all 44533
imp 44534 89
all 44535
imp 44536 89
imp 44531 44537
ind 44510
= 0 783
imp 44540 89
all 44541
imp 44542 89
imp 44543 89
imp 772 44544
imp 44545 89
imp 31841 44546
imp 1924 44547
all 44548
all 44549
spec 44535 0 3618
= 312 0
imp 44552 89
all 44553
imp 44554 89
imp 112 31970
imp 44555 44556
spec 31983 0 31984
spec 44557 5 44558
mp 1924 44559 3618
spec 112 5 3618
mp 44531 44560 44561
mp 39636 39637 44562
intro 44563
dne 44564
intro 44565
intro 44566
gen 44567
gen 44568
mp 44550 44551 44569
intro 44570
intro 44571
mp 44538 44539 44572
mp 748 3618 3618
= 184 286
imp 44575 89
all 44576
imp 44577 89
imp 1147 978
imp 44578 44579
all 44580
all 44581
imp 44582 89
all 44583
imp 44584 89
imp 31909 89
all 44586
imp 1115 89
all 44588
imp 44589 89
= 301 783
imp 44591 89
all 44592
imp 44593 89
imp 44594 89
imp 772 44595
imp 44596 89
imp 44597 89
all 44598
imp 44599 89
all 44600
spec 800 285 3618
spec 44601 142 44602
spec 44590 5 44603
imp 41421 44305
imp 2515 44605
all 44606
all 44607
imp 44608 89
all 44609
imp 44610 89
* 292 285
s 44612
= 184 44613
imp 44614 89
all 44615
imp 44616 89
* 1 44613
+ 44618 17
= 5 44619
imp 44620 89
all 44621
imp 44622 89
imp 44623 89
imp 44617 44624
imp 44625 89
imp 44401 44305
imp 1100 44627
all 44628
all 44629
imp 44630 89
imp 44626 44631
imp 44632 89
imp 44633 89
all 44634
imp 44095 1789
imp 250 44636
all 44637
= 184 315
imp 44639 89
all 44640
imp 44641 89
+ 321 17
= 5 44643
imp 44644 89
all 44645
imp 44646 89
imp 44647 89
imp 44642 44648
imp 44649 89
= 313 1140
imp 44651 89
all 44652
imp 44653 89
imp 44654 89
imp 1138 44655
imp 44656 89
= 127 1140
imp 44658 89
all 44659
imp 44660 89
imp 44661 89
imp 1138 44662
imp 44663 89
imp 44657 44664
imp 2377 44665
all 44666
all 44667
imp 44668 89
imp 44650 44669
imp 44670 89
imp 44671 89
all 44672
imp 44673 89
imp 44095 44674
imp 44638 44675
imp 2808 44676
imp 748 37646
imp 250 44678
all 44679
= 5 43860
imp 44681 89
all 44682
imp 44683 89
imp 44684 89
imp 43859 44685
imp 44686 89
= 320 41414
imp 44688 89
all 44689
imp 44690 89
imp 44691 89
imp 41412 44692
imp 44693 89
= 127 41414
imp 44695 89
all 44696
imp 44697 89
imp 44698 89
imp 41412 44699
imp 44700 89
imp 44694 44701
imp 675 44702
all 44703
all 44704
imp 44705 89
imp 44687 44706
imp 44707 89
imp 44708 89
all 44709
imp 44710 89
imp 44243 44711
imp 44680 44712
imp 1892 44713
all 44714
= 294 964
imp 44716 89
all 44717
imp 44718 89
imp 44719 89
imp 962 44720
imp 44721 89
imp 44722 978
imp 675 44723
all 44724
all 44725
imp 44726 89
imp 956 44727
imp 44728 89
imp 44729 89
all 44730
imp 44731 89
imp 748 44732
imp 949 44733
imp 488 44734
all 44735
all 44736
spec 994 5 3618
spec 44737 127 44738
spec 44715 17 44739
spec 44677 1 44740
mp 821 44741 3618
= 8 320
imp 44743 89
all 44744
imp 44745 89
imp 44746 1789
imp 250 44747
spec 44748 1 3618
mp 250 44749 3618
= 143 313
imp 44751 89
all 44752
imp 44753 89
imp 39761 123
imp 38119 44755
spec 140 1 3618
spec 139 127 44757
spec 44756 285 44758
mp 825 44759 3618
mp 44754 44760 3618
mp 44243 44750 44761
intro 44762
intro 44763
gen 44764
mp 832 44742 44765
= 7822 142
imp 44767 89
all 44768
imp 44769 89
= 25 294
imp 44771 89
all 44772
imp 44773 89
imp 32521 123
imp 44774 44775
spec 139 313 44757
spec 44776 127 44777
* 292 320
s 44779
= 7 44780
imp 44781 89
all 44782
imp 44783 89
* 1 44780
+ 44785 5
= 294 44786
imp 44787 89
all 44788
imp 44789 89
imp 44790 89
imp 44784 44791
imp 44792 89
= 8 294
imp 44794 89
all 44795
imp 44796 89
imp 44793 44797
= 8 301
imp 44799 89
all 44800
imp 44801 89
imp 1147 44802
all 44803
= 8 361
imp 44805 89
all 44806
imp 44807 89
imp 43848 44808
all 44809
all 44810
spec 999 313 3618
spec 44811 285 44812
spec 44804 17 44813
spec 44798 1 44814
mp 31909 44815 3618
mp 44746 44778 44816
mp 44770 44817 3618
mp 825 44766 44818
imp 42504 44664
imp 2642 44820
all 44821
all 44822
imp 44823 89
all 44824
imp 44825 89
spec 44824 1 3618
= 5 285
imp 44828 89
= 313 43961
imp 44830 89
all 44831
imp 44832 89
imp 44833 89
imp 43960 44834
imp 44835 89
= 142 43961
imp 44837 89
all 44838
imp 44839 89
imp 44840 89
imp 43960 44841
imp 44842 89
imp 44836 44843
imp 2370 44844
= 285 41414
imp 44846 89
all 44847
imp 44848 89
imp 44849 89
imp 41412 44850
imp 44851 89
imp 44694 44852
imp 2732 44853
all 44854
spec 44855 5 3618
spec 44845 1 44856
mp 1100 44857 3618
* 311 361
s 44859
= 7 44860
imp 44861 89
all 44862
imp 44863 89
* 1 44860
+ 44865 5
= 377 44866
imp 44867 89
all 44868
imp 44869 89
imp 44870 89
imp 44864 44871
imp 44872 89
imp 44873 44836
imp 2370 44874
imp 42542 44694
imp 2732 44876
all 44877
spec 44878 5 3618
spec 44875 1 44879
mp 1100 44880 3618
mp 41421 44881 3618
mp 44401 44858 44882
intro 44883
imp 635 31970
imp 136 44885
spec 225 5 3618
spec 44886 285 44887
= 312 6
imp 44889 89
all 44890
imp 44891 89
imp 44892 136
spec 736 5 3618
spec 44893 285 44894
mp 2515 44895 3618
mp 30595 44888 44896
mp 44829 44897 3618
mp 1100 44884 44898
mp 44305 3618 44899
intro 44900
* 6 294
s 44902
= 184 44903
imp 44904 89
all 44905
imp 44906 89
* 1 44903
+ 44908 17
= 142 44909
imp 44910 89
all 44911
imp 44912 89
imp 44913 89
imp 44907 44914
imp 44915 89
subst 508 5 285 3618 7471
= 142 43345
imp 44918 89
all 44919
imp 44920 89
imp 44921 89
imp 43344 44922
imp 44923 89
imp 43515 16902
imp 35726 44925
= 184 35805
imp 44927 89
all 44928
imp 44929 89
+ 35810 17
= 1393 44931
imp 44932 89
all 44933
imp 44934 89
imp 44935 89
imp 44930 44936
imp 44937 89
= 7 35805
imp 44939 89
all 44940
imp 44941 89
+ 35810 5
= 1393 44943
imp 44944 89
all 44945
imp 44946 89
imp 44947 89
imp 44942 44948
imp 44949 89
imp 44950 119
imp 44938 44951
all 44952
* 311 1393
s 44954
= 184 44955
imp 44956 89
all 44957
imp 44958 89
* 1 44955
+ 44960 17
= 1398 44961
imp 44962 89
all 44963
imp 44964 89
imp 44965 89
imp 44959 44966
imp 44967 89
= 7 44955
imp 44969 89
all 44970
imp 44971 89
+ 44960 5
= 1398 44973
imp 44974 89
all 44975
imp 44976 89
imp 44977 89
imp 44972 44978
imp 44979 89
imp 44980 119
imp 44968 44981
all 44982
all 44983
= 1173 915
imp 44985 89
all 44986
imp 44987 89
imp 44988 89
imp 913 44989
imp 44990 89
= 1173 1035
imp 44992 89
all 44993
imp 44994 89
imp 44995 89
imp 1034 44996
imp 44997 89
imp 44998 119
imp 44991 44999
all 45000
all 45001
all 45002
spec 1048 301 3618
spec 45003 294 45004
spec 44984 285 45005
spec 44953 127 45006
spec 44926 1 45007
mp 35633 45008 3618
mp 42562 45009 3618
subst 44924 127 1 45010 3618
intro 45011
* 6 361
s 45013
= 184 45014
imp 45015 89
all 45016
imp 45017 89
* 1 45014
+ 45019 17
= 377 45020
imp 45021 89
all 45022
imp 45023 89
imp 45024 89
imp 45018 45025
imp 45026 89
subst 33183 285 5 44917 33189
subst 45027 5 285 45028 3618
mp 42562 45012 45029
subst 44916 285 5 44917 45030
mp 44305 3618 45031
intro 45032
mp 44829 44901 45033
intro 45034
dne 45035
intro 45036
intro 45037
gen 45038
gen 45039
mp 44608 44827 45040
intro 45041
intro 45042
mp 44630 3618 3618
intro 45044
intro 45045
mp 44632 3618 45046
intro 45047
dne 45048
mp 44630 45043 45049
intro 45050
mp 44626 3618 3618
intro 45052
intro 45053
mp 44632 3618 45054
intro 45055
dne 45056
mp 44626 45051 45057
intro 45058
mp 44633 45059 3618
mp 44826 3618 45060
intro 45061
gen 45062
mp 44635 44819 45063
intro 45064
dne 45065
mp 44611 3618 45066
intro 45067
gen 45068
mp 44587 44604 45069
intro 45070
dne 45071
mp 44585 3618 45072
intro 45073
gen 45074
mp 44508 44574 45075
intro 45076
dne 45077
intro 45078
imp 201 123
imp 39690 45080
spec 139 208 44757
spec 45081 17 45082
spec 117 1 3618
mp 117 45083 45084
mp 467 45085 3618
mp 748 45079 45086
intro 45087
intro 45088
gen 45089
mp 44527 44573 45090
mp 44511 44514 45091
intro 45092
intro 45093
intro 45094
gen 45095
gen 45096
gen 45097
gen 45098
mp 1082 44502 45099
intro 45100
+ 923 5
= 45102 285
imp 45103 89
all 45104
imp 45105 89
imp 45106 89
imp 1034 45107
imp 45108 89
+ 923 17
= 45110 285
imp 45111 89
all 45112
imp 45113 89
imp 45114 89
imp 913 45115
imp 45116 89
= 312 44613
imp 45118 89
all 45119
imp 45120 89
* 44613 1
+ 45122 127
= 45123 313
imp 45124 89
all 45125
imp 45126 89
imp 45127 89
imp 45121 45128
imp 45129 89
= 7 44613
imp 45131 89
all 45132
imp 45133 89
+ 45122 5
= 45135 313
imp 45136 89
all 45137
imp 45138 89
imp 45139 89
imp 45134 45140
imp 45141 89
imp 45142 634
imp 45130 45143
* 315 1
+ 45145 17
= 45146 320
imp 45147 89
all 45148
imp 45149 89
imp 45150 89
imp 44642 45151
imp 45152 89
= 7 315
imp 45154 89
all 45155
imp 45156 89
+ 45145 5
= 45158 320
imp 45159 89
all 45160
imp 45161 89
imp 45162 89
imp 45157 45163
imp 45164 89
imp 45165 119
imp 45153 45166
all 45167
= 1005 294
imp 45169 89
all 45170
imp 45171 89
imp 45172 89
imp 1004 45173
imp 45174 89
= 451 294
imp 45176 89
all 45177
imp 45178 89
imp 45179 89
imp 449 45180
imp 45181 89
imp 45182 119
imp 45175 45183
all 45184
all 45185
spec 1024 142 3618
spec 45186 767 45187
spec 45168 5 45188
spec 45144 1 45189
+ 44618 5
= 313 45191
imp 45192 89
all 45193
imp 45194 89
imp 45195 89
imp 45134 45196
imp 45197 89
imp 45198 45142
* 958 1
+ 45200 5
= 45201 320
imp 45202 89
all 45203
imp 45204 89
imp 45205 89
imp 962 45206
imp 45207 89
imp 971 45208
all 45209
= 294 783
imp 45211 89
all 45212
imp 45213 89
imp 45214 89
imp 772 45215
imp 45216 89
= 774 294
imp 45218 89
all 45219
imp 45220 89
imp 45221 89
imp 772 45222
imp 45223 89
imp 45217 45224
all 45225
all 45226
spec 1029 142 3618
spec 45227 127 45228
spec 45210 17 45229
spec 45199 5 45230
mp 922 45231 3618
mp 45117 45190 45232
spec 45199 1 45230
mp 1042 45234 3618
mp 45109 45233 45235
intro 45236
intro 45237
gen 45238
gen 45239
gen 45240
gen 45241
gen 45242
mp 1049 45101 45243
intro 45244
mp 772 3618 3618
intro 45246
intro 45247
mp 789 3618 45248
intro 45249
dne 45250
mp 772 3618 45251
mp 787 3618 3618
intro 45253
intro 45254
mp 789 3618 45255
intro 45256
dne 45257
spec 45112 1 3618
* 881 5
+ 45260 17
= 45261 1
subst 7985 142 783 3618 7987
= 45261 42
= 923 914
spec 66 768 3618
spec 45265 1 45266
refl 774
law 45268
subst 45264 773 782 45267 45269
subst 45262 783 142 45263 45270
mp 775 45259 45271
intro 45272
mp 45114 3618 45273
intro 45274
gen 45275
mp 786 45258 45276
intro 45277
dne 45278
mp 778 45252 45279
intro 45280
intro 45281
gen 45282
gen 45283
gen 45284
gen 45285
mp 1030 45245 45286
intro 45287
imp 604 89
all 45289
= 127 17
+ 599 17
= 600 45292
= 26588 30648
= 142 127
imp 45294 45295
= 10402 13
imp 45297 16901
all 45298
spec 46 127 3618
spec 45299 17 45300
spec 45296 599 45301
+ 32320 142
= 45303 1
* 286 1
+ 45305 127
+ 32320 127
= 45306 45307
= 312 286
imp 45309 89
all 45310
imp 45311 89
= 293 1327
imp 45313 89
all 45314
imp 45315 89
+ 2582 127
= 45317 313
+ 45305 142
= 45319 313
imp 45320 219
imp 45318 45321
imp 45316 45322
= 287 1245
imp 45324 89
all 45325
imp 45326 89
+ 2767 142
= 45328 320
* 1327 1
+ 45330 285
= 45331 320
imp 45332 219
imp 45329 45333
imp 45327 45334
all 45335
= 1328 1227
imp 45337 89
all 45338
imp 45339 89
+ 1461 285
= 45341 294
* 1245 1
+ 45343 17
= 45344 294
imp 45345 219
imp 45342 45346
imp 45340 45347
all 45348
all 45349
= 293 1229
imp 45351 89
all 45352
imp 45353 89
+ 3446 127
= 45355 301
* 1227 1
+ 45357 17
= 45358 301
imp 45359 219
imp 45356 45360
imp 45354 45361
all 45362
all 45363
all 45364
= 600 361
= 603 361
imp 45367 219
imp 45366 45368
imp 598 45369
all 45370
all 45371
all 45372
all 45373
spec 612 285 3618
spec 45374 142 45375
spec 45365 17 45376
spec 45350 127 45377
spec 45336 1 45378
spec 45323 5 45379
mp 45312 45380 3618
mp 604 45381 3618
mp 601 45382 3618
mp 123 39536 45383
= 287 1327
imp 45385 89
all 45386
imp 45387 89
= 45303 313
= 45306 313
imp 45390 748
imp 45389 45391
imp 45388 45392
= 1328 1245
imp 45394 89
all 45395
imp 45396 89
+ 2767 285
= 45398 320
+ 45330 142
= 45400 320
imp 45401 219
imp 45399 45402
imp 45397 45403
all 45404
= 1246 1227
imp 45406 89
all 45407
imp 45408 89
+ 1461 313
= 45410 294
imp 45411 45346
imp 45409 45412
all 45413
all 45414
spec 45365 127 45376
spec 45415 17 45416
spec 45405 5 45417
spec 45393 1 45418
mp 598 45419 3618
mp 601 45420 3618
mp 604 45421 3618
mp 219 45384 45422
subst 508 5 1 45423 7471
subst 12398 1 5 45424 5111
refl 45292
law 45426
subst 45308 5 1 45425 45427
= 1 45317
refl 603
law 45430
subst 45429 603 285 3618 45431
subst 17177 603 45292 45428 45432
subst 45304 285 45292 45433 3618
mp 45293 45302 45434
mp 45291 3618 45435
intro 45436
gen 45437
mp 45290 3618 45438
intro 45439
dne 45440
mp 37 3618 45441
intro 45442
gen 45443
mp 1008 3618 45444
intro 45445
dne 45446
intro 45447
mp 1016 3618 3618
intro 45449
intro 45450
mp 1018 3618 45451
intro 45452
dne 45453
mp 1016 45448 45454
intro 45455
mp 449 3618 3618
intro 45457
intro 45458
mp 1018 3618 45459
intro 45460
dne 45461
mp 449 45456 45462
intro 45463
mp 1019 45464 3618
intro 45465
mp 1009 3618 3618
intro 45467
intro 45468
mp 1011 3618 45469
intro 45470
dne 45471
mp 1009 45466 45472
intro 45473
mp 1004 3618 3618
intro 45475
intro 45476
mp 1011 3618 45477
intro 45478
dne 45479
mp 1004 45474 45480
intro 45481
mp 1012 45482 3618
intro 45483
intro 45484
gen 45485
gen 45486
gen 45487
gen 45488
mp 1025 45288 45489
intro 45490
+ 5 782
= 45492 142
spec 38117 782 3618
* 5 881
+ 17 45495
= 45496 1
spec 39569 782 40320
subst 45497 783 142 45263 45498
mp 45493 45494 45499
intro 45500
mp 38119 3618 45501
intro 45502
gen 45503
mp 786 45258 45504
intro 45505
dne 45506
intro 45507
gen 45508
gen 45509
gen 45510
gen 45511
mp 1000 45491 45512
intro 45513
* 6 285
s 45515
* 45516 1
* 44613 17
s 45518
= 45517 45519
imp 45520 89
all 45521
imp 45522 89
imp 563 45523
all 45524
imp 45525 89
all 45526
imp 219 829
imp 250 45528
all 45529
* 6 313
s 45531
* 45532 1
* 31896 17
s 45534
= 45533 45535
imp 45536 89
all 45537
imp 45538 89
imp 467 45539
all 45540
imp 45541 89
all 45542
imp 45543 89
imp 45530 45544
imp 821 45545
spec 895 17 3618
spec 45546 5 45547
mp 488 45548 3618
mp 949 45549 3618
+ 44618 127
= 5 45551
imp 45552 89
all 45553
imp 45554 89
imp 45555 89
imp 45121 45556
imp 45557 89
imp 1115 44305
imp 1100 45559
all 45560
all 45561
imp 45562 89
imp 45558 45563
imp 45564 89
imp 45565 89
all 45566
imp 45567 89
s 45260
* 880 285
+ 45570 17
* 45569 45571
+ 285 45572
= 45573 915
imp 45574 89
all 45575
imp 45576 89
imp 45577 89
imp 913 45578
imp 45579 89
* 315 127
s 45581
* 314 320
+ 45583 142
* 45582 45584
+ 320 45585
= 45586 964
imp 45587 89
all 45588
imp 45589 89
imp 45590 89
imp 962 45591
imp 45592 89
imp 971 45593
imp 675 45594
all 45595
all 45596
imp 45597 89
imp 45580 45598
imp 45599 89
s 773
* 767 142
+ 45602 5
* 45601 45603
+ 142 45604
spec 45566 45605 3618
= 25 880
imp 45607 89
all 45608
imp 45609 89
imp 136 44892
spec 190 5 3618
spec 45611 767 45612
= 143 880
imp 45614 89
all 45615
imp 45616 89
= 128 285
imp 45618 89
all 45619
imp 45620 89
imp 39761 136
imp 45621 45622
spec 39703 127 39704
spec 45623 767 45624
mp 38037 45625 3618
+ 28509 1
= 45627 880
imp 45628 89
all 45629
imp 45630 89
= 143 28509
imp 45632 89
all 45633
imp 45634 89
= 10401 9806
imp 45636 89
all 45637
imp 45638 89
+ 9806 1
= 45640 5
imp 45641 89
all 45642
imp 45643 89
imp 45644 39761
imp 45639 45645
imp 123 42974
imp 30601 45647
all 45648
spec 140 127 3618
spec 45649 255 45650
spec 45646 767 45651
= 127 255
spec 40437 255 40438
= 1 28509
refl 255
law 45656
subst 45655 255 127 28514 45657
mp 45653 45654 45658
mp 45635 45652 45659
= 246 311
imp 45661 89
all 45662
imp 45663 89
= 246 292
imp 45665 89
all 45666
imp 45667 89
= 45640 599
imp 45669 89
all 45670
imp 45671 89
imp 39761 45672
imp 45668 45673
= 246 286
imp 45675 89
all 45676
imp 45677 89
+ 10769 1
= 45679 2582
imp 45680 89
all 45681
imp 45682 89
imp 123 45683
imp 45678 45684
all 45685
= 45679 163
imp 45687 89
all 45688
imp 45689 89
imp 123 45690
imp 488 45691
all 45692
all 45693
spec 172 51 3618
spec 45694 183 45695
spec 45686 127 45696
spec 45674 127 45697
spec 444 17 3618
mp 45664 45698 45699
spec 107 127 3618
mp 39757 45700 45701
mp 45631 45660 45702
mp 45617 45626 45703
mp 45610 45613 45704
mp 913 3618 45705
* 1 45603
+ 45707 142
* 45708 768
+ 45709 5
= 45605 45710
spec 45575 45708 3618
s 923
* 45713 45571
+ 285 45714
* 1 45571
+ 45716 285
* 45717 881
+ 45718 17
= 45715 45719
s 45122
* 44612 313
+ 45722 5
* 45721 45723
+ 313 45724
* 1 45723
+ 45726 313
* 45727 44613
+ 45728 5
= 45725 45729
all 45730
s 45145
* 314 17
+ 45733 5
* 45732 45734
+ 17 45735
* 1 45734
+ 45737 17
* 45738 315
+ 45739 5
= 45736 45740
all 45741
all 45742
spec 908 767 3618
spec 45743 142 45744
spec 45731 5 45745
spec 45720 1 45746
mp 45711 45712 45747
intro 45748
mp 45577 45706 45749
intro 45750
mp 45580 3618 45751
= 45200 45585
imp 45753 89
all 45754
imp 45755 89
* 43823 1
= 45757 5
imp 45758 89
all 45759
imp 45760 89
= 18664 43860
imp 45762 89
all 45763
imp 45764 89
imp 45765 89
imp 43859 45766
imp 45767 89
imp 45761 45768
imp 43867 45769
+ 45722 127
* 45519 45771
= 184 43869
imp 45773 89
all 45774
imp 45775 89
+ 43874 17
= 301 45777
imp 45778 89
all 45779
imp 45780 89
imp 45781 89
imp 45776 45782
imp 45783 89
* 43869 1
= 45785 5
imp 45786 89
all 45787
imp 45788 89
= 6896 45777
imp 45790 89
all 45791
imp 45792 89
imp 45793 89
imp 45776 45794
imp 45795 89
imp 45789 45796
imp 45784 45797
all 45798
* 43049 1
= 45800 5
imp 45801 89
all 45802
imp 45803 89
= 21859 43055
imp 45805 89
all 45806
imp 45807 89
imp 45808 89
imp 43053 45809
imp 45810 89
imp 45804 45811
imp 43062 45812
all 45813
all 45814
+ 377 5
= 45816 915
imp 45817 89
all 45818
imp 45819 89
imp 45820 89
imp 913 45821
imp 45822 89
imp 927 45823
imp 43085 45824
all 45825
all 45826
all 45827
spec 941 313 3618
spec 45828 285 45829
spec 45815 5 45830
spec 45799 1 45831
spec 45770 45772 45832
mp 971 45833 3618
= 45200 45582
imp 45835 89
all 45836
imp 45837 89
* 42787 142
s 45839
= 45757 45840
imp 45841 89
all 45842
imp 45843 89
* 45840 5
= 45757 45845
imp 45846 89
all 45847
imp 45848 89
imp 45844 45849
= 45785 17
imp 45851 89
all 45852
imp 45853 89
= 45785 69
imp 45855 89
all 45856
imp 45857 89
imp 45854 45858
all 45859
spec 733 45516 3618
spec 45860 45519 45861
spec 45850 45771 45862
* 43362 1
= 45864 45840
imp 45865 89
all 45866
imp 45867 89
imp 1289 45868
spec 45869 5 3618
mp 675 45870 3618
mp 45838 45863 45871
mp 45756 45834 45872
intro 45873
intro 45874
gen 45875
gen 45876
mp 45597 45752 45877
intro 45878
mp 45600 45606 45879
intro 45880
mp 45568 3618 45881
intro 45882
gen 45883
mp 45527 45550 45884
intro 45885
dne 45886
intro 45887
intro 45888
intro 45889
gen 45890
gen 45891
gen 45892
gen 45893
mp 995 45514 45894
intro 45895
mp 913 3618 3618
intro 45897
intro 45898
mp 921 3618 45899
intro 45900
dne 45901
mp 913 3618 45902
mp 919 3618 3618
intro 45904
intro 45905
mp 921 3618 45906
intro 45907
dne 45908
= 23806 45551
imp 45910 89
all 45911
imp 45912 89
= 45122 17
imp 45914 89
all 45915
+ 320 127
+ 321 142
= 45917 45918
imp 45919 89
all 45920
imp 45921 89
* 8 44613
+ 45923 127
= 23806 45924
spec 45920 8 3618
* 18 315
+ 45927 142
= 30648 45928
* 5 44613
+ 45930 127
= 1 320
refl 313
law 45933
subst 45932 313 45931 3618 45934
* 17 315
+ 45936 142
+ 45937 1
= 45938 45928
* 315 5
= 1 45940
refl 45122
law 45942
subst 45941 45122 17 3618 45943
subst 483 17 45122 45944 16845
+ 45937 45940
= 45946 1
* 1 2951
* 5 2951
+ 31226 127
+ 45949 45950
+ 5 45951
+ 22386 45952
+ 45948 45953
+ 1 45954
= 1 45928
= 45928 1
+ 45949 31226
+ 5 45958
+ 22386 45959
+ 45948 45960
+ 1 45961
+ 45962 127
* 5 8820
* 17 8820
+ 45965 31231
+ 17 45966
+ 2474 45967
+ 45964 45968
+ 5 45969
+ 45970 142
= 45971 1
+ 45961 127
+ 1 45973
+ 45969 142
+ 5 45975
= 45976 8
= 45975 1
+ 45960 127
+ 45948 45979
+ 45968 142
+ 45964 45981
+ 45964 1
= 45982 45983
= 45981 1
+ 45959 127
+ 22386 45986
+ 45967 142
+ 2474 45988
= 45989 31145
= 45988 1
+ 45958 127
+ 5 45992
+ 45966 142
+ 17 45994
= 45995 25
+ 45966 1
+ 45965 31237
= 45997 45998
* 127 8977
+ 46000 5
+ 46001 1
+ 46000 8
= 46002 46003
all 46004
spec 23 45949 3618
spec 46005 31226 46006
spec 45999 127 46007
refl 45993
law 46009
subst 45996 45992 45951 46008 46010
+ 45967 1
+ 17 45997
= 46012 46013
+ 127 8
= 174 46015
all 46016
spec 23 5 3618
spec 46017 45958 46018
spec 46014 127 46019
subst 45991 45993 45952 46011 46020
refl 45987
law 46022
subst 45990 45986 45952 46021 46023
+ 45968 1
+ 2474 46012
= 46025 46026
spec 31204 45959 31205
spec 46027 127 46028
subst 45985 45987 45953 46024 46029
refl 45980
law 46031
subst 45984 45979 45953 46030 46032
+ 45969 1
+ 45964 46025
= 46034 46035
* 17 8977
+ 46037 5
+ 46038 1
+ 46037 8
= 46039 46040
all 46041
spec 23 45948 3618
spec 46042 45960 46043
spec 46036 127 46044
subst 45978 45980 45954 46033 46045
refl 45974
law 46047
subst 45977 45973 45954 46046 46048
+ 45970 1
+ 5 46034
= 46050 46051
spec 23 1 3618
spec 22 45961 46053
spec 46052 127 46054
subst 45972 45974 45955 46049 46055
= 45928 26588
= 45927 1
+ 2951 285
+ 51 46059
* 13 46060
+ 8820 313
+ 51 46062
* 39614 46063
= 46064 1
+ 45948 22386
+ 1 46066
+ 46067 45959
+ 45964 2474
+ 5 46069
+ 46070 45967
= 46071 1
+ 46066 45959
+ 1 46073
+ 46069 45967
+ 5 46075
= 46076 8
+ 46069 1
+ 45964 31145
= 46078 46079
spec 46042 22386 46043
spec 46080 45959 46081
refl 46074
law 46083
subst 46077 46073 45961 46082 46084
+ 46070 1
+ 5 46078
= 46086 46087
spec 22 46066 46053
spec 46088 45959 46089
subst 46072 46074 45962 46085 46090
* 1 46060
* 5 46060
+ 46092 46093
* 5 46063
* 17 46063
+ 46095 46096
= 46097 1
+ 46067 46093
+ 46070 46096
= 46100 46086
= 46096 1
* 5 46059
+ 10731 46103
* 17 46062
+ 3027 46105
= 46106 1
+ 5 46103
+ 17 46105
= 46109 25
+ 8820 1
* 17 46111
+ 45965 70
= 46112 46113
spec 10754 2951 10755
spec 46114 285 46115
refl 46108
law 46117
subst 46110 46103 45958 46116 46118
+ 1 46105
= 46106 46120
refl 46104
law 46122
subst 46121 10731 5 10738 46123
subst 46107 46108 45959 46119 46124
spec 10750 46059 10756
subst 46102 46104 45959 46125 46126
refl 46099
law 46128
subst 46101 46093 45959 46127 46129
+ 1 46096
= 46097 46131
= 46095 1
* 1 46059
+ 52 46134
* 5 46062
+ 10731 46136
= 46137 1
+ 1 46134
+ 5 46136
= 46140 8
* 5 46111
+ 45964 59
= 46142 46143
spec 74 1 3618
spec 73 2951 46145
spec 46144 285 46146
refl 46139
law 46148
subst 46141 46134 46066 46147 46149
+ 1 46136
= 46137 46151
refl 46135
law 46153
subst 46152 52 1 23991 46154
subst 46138 46139 46067 46150 46155
* 5 246
+ 10731 59
= 46157 46158
spec 73 51 46145
spec 46159 46059 46160
subst 46133 46135 46067 46156 46161
refl 46094
law 46163
subst 46132 46092 46067 46162 46164
subst 46098 46099 46068 46130 46165
* 39614 1
+ 59 70
= 46167 46168
spec 80 1 3618
spec 79 5 46170
spec 46169 46060 46171
subst 46065 46094 46068 46166 46172
subst 46065 46068 45962 46091 46173
* 13 44613
* 39614 315
= 46176 46167
= 315 1
+ 46059 51
+ 46062 51
= 46180 1
+ 2951 14480
+ 8820 246
+ 51 46111
= 46183 46184
+ 8977 8
+ 8977 1
+ 5 46187
= 46186 46188
all 46189
spec 34 2951 3618
spec 46190 51 46191
spec 46185 285 46192
+ 2951 10406
+ 8820 7619
= 46195 46111
refl 46194
law 46197
subst 46196 10406 14480 14518 46198
+ 46062 1
+ 8820 9813
= 46200 46201
+ 8977 5
+ 46203 1
= 46204 46186
all 46205
spec 23 2951 3618
spec 46206 285 46207
spec 46202 51 46208
subst 46181 46194 46182 46199 46209
subst 46181 46182 46060 46193 46210
s 46059
= 1 46180
+ 46059 0
s 46214
+ 46062 0
s 46216
= 46217 208
add0 46059
law 46219
refl 46215
law 46221
subst 46218 46214 46059 46220 46222
addS 46059 0
law 46224
subst 46181 46215 46212 46223 46225
refl 46179
law 46227
subst 46213 46179 46212 46226 46228
= 315 208
= 314 1
* 10267 285
* 14480 313
= 46233 1
+ 285 2951
spec 14516 2951 14517
+ 9806 2951
+ 9808 8820
+ 1 8820
= 46238 46239
refl 46237
law 46241
subst 46240 9806 285 9815 46242
* 14480 1
+ 55 1555
= 46244 46245
spec 6937 142 6938
spec 46246 285 46247
subst 46234 46237 46235 46243 46248
subst 46234 46235 46059 46236 46249
= 314 9827
refl 44612
law 46252
subst 46251 292 10267 10425 46253
subst 46231 46232 46059 46250 46254
refl 44613
law 46256
subst 46230 44612 46059 46255 46257
subst 46178 46212 46179 46229 46258
subst 46178 46179 46060 46211 46259
refl 46175
law 46261
subst 46177 44613 46060 46260 46262
= 45927 321
refl 45923
law 46265
subst 46264 8 13 40321 46266
subst 46058 46175 46061 46263 46267
subst 46058 46061 45962 46174 46268
refl 45924
law 46270
subst 46057 45923 45962 46269 46271
subst 45957 45963 45955 46056 46272
subst 45956 45924 45955 46273 46271
+ 45952 46067
+ 31231 142
+ 45965 46276
+ 17 46277
+ 46278 46070
= 46279 1
+ 22386 45951
+ 45948 46281
+ 1 46282
+ 5 46283
+ 2474 46277
+ 45964 46285
+ 5 46286
+ 17 46287
= 46288 1
+ 5 46282
+ 1 46290
+ 17 46286
+ 5 46292
= 46293 8
= 46292 1
+ 5 46281
+ 45948 46296
+ 17 46285
+ 45964 46298
= 46299 45983
+ 17 31145
+ 2474 25
= 46301 46302
+ 5 128
= 46015 46304
all 46305
spec 34 5 3618
spec 46306 22386 46307
spec 46303 45951 46308
refl 46297
law 46310
subst 46300 46296 45953 46309 46311
+ 17 45983
+ 45964 25
= 46313 46314
spec 46306 45948 46307
spec 46315 46281 46316
subst 46295 46297 45954 46312 46317
refl 46291
law 46319
subst 46294 46290 45954 46318 46320
spec 46306 1 46307
spec 32 46282 46322
subst 46289 46291 45955 46321 46323
+ 45951 46067
+ 5 46325
+ 46277 46070
+ 17 46327
= 46328 25
= 46327 1
+ 22386 45950
+ 45948 46331
+ 1 46332
+ 45949 46333
+ 2474 46276
+ 45964 46335
+ 5 46336
+ 45965 46337
= 46338 1
+ 45949 46332
+ 1 46340
+ 45965 46336
+ 5 46342
= 46343 8
= 46342 1
+ 45949 46331
+ 45948 46346
+ 45965 46335
+ 45964 46348
= 46349 45983
+ 45965 31145
+ 45965 1
+ 2474 46352
= 46351 46353
+ 46000 1
+ 5 46355
= 46003 46356
all 46357
spec 34 45949 3618
spec 46358 22386 46359
spec 46354 45950 46360
refl 46347
law 46362
subst 46350 46346 46281 46361 46363
+ 45965 45983
+ 45964 46352
= 46365 46366
spec 46358 45948 46359
spec 46367 46331 46368
subst 46345 46347 46282 46364 46369
refl 46341
law 46371
subst 46344 46340 46282 46370 46372
+ 45965 8
+ 5 46352
= 46374 46375
spec 46358 1 46359
spec 46376 46332 46377
subst 46339 46341 46283 46373 46378
+ 45950 46067
+ 45949 46380
+ 46276 46070
+ 45965 46382
= 46383 46352
= 46382 1
+ 45948 31143
+ 1 46386
+ 31226 46387
+ 45964 31187
+ 5 46389
+ 31231 46390
= 46391 1
+ 31226 46386
+ 1 46393
+ 31231 46389
+ 5 46395
= 46396 8
= 46395 1
+ 31226 31143
+ 45948 46399
+ 31231 31187
+ 45964 46401
= 46402 45983
+ 31231 31145
+ 2474 31237
= 46404 46405
+ 31246 1
+ 5 46407
= 31249 46408
all 46409
spec 34 31226 3618
spec 46410 22386 46411
spec 46406 127 46412
refl 46400
law 46414
subst 46403 46399 46331 46413 46415
+ 31231 45983
+ 45964 31237
= 46417 46418
spec 46410 45948 46411
spec 46419 31143 46420
subst 46398 46400 46332 46416 46421
refl 46394
law 46423
subst 46397 46393 46332 46422 46424
+ 31231 8
+ 5 31237
= 46426 46427
spec 46410 1 46411
spec 46428 46386 46429
subst 46392 46394 46333 46425 46430
+ 127 46067
+ 31226 46432
+ 142 46070
+ 31231 46434
= 46435 31237
= 46434 1
+ 127 46066
+ 1 46438
+ 142 46069
+ 5 46440
= 46441 8
= 46440 1
+ 45948 31151
+ 45964 31153
= 46445 45983
refl 46444
law 46447
subst 46446 31151 31143 31156 46448
+ 142 45983
+ 45964 143
= 46450 46451
spec 26601 45948 26602
spec 46452 22386 46453
subst 46443 46444 46386 46449 46454
refl 46439
law 46456
subst 46442 46438 46386 46455 46457
spec 26601 1 26602
spec 30681 46066 46459
subst 46437 46439 46387 46458 46460
refl 46433
law 46462
subst 46436 46432 46387 46461 46463
+ 46276 1
+ 31231 143
= 46465 46466
spec 31251 127 31252
spec 46467 46067 46468
subst 46385 46433 46388 46464 46469
subst 46385 46388 46333 46431 46470
refl 46381
law 46472
subst 46384 46380 46333 46471 46473
+ 46277 1
+ 45965 46465
= 46475 46476
spec 46005 45950 46006
spec 46477 46067 46478
subst 46330 46381 46334 46474 46479
subst 46330 46334 46283 46379 46480
refl 46326
law 46482
subst 46329 46325 46283 46481 46483
+ 46278 1
+ 17 46475
= 46485 46486
spec 46017 45951 46018
spec 46487 46067 46488
subst 46280 46326 46284 46484 46489
subst 46280 46284 45955 46324 46490
+ 45952 45122
+ 46278 45940
= 46493 46485
= 45940 1
* 46060 1
* 46063 5
= 46497 1
* 46059 1
+ 55 46499
* 46062 5
+ 270 46501
= 46502 1
+ 1 46499
+ 5 46501
= 46505 8
= 46501 1
+ 37833 1555
* 8820 5
+ 46509 679
= 46510 1
+ 45948 1555
+ 45964 679
= 46513 45983
refl 46512
law 46515
subst 46514 1555 22386 31174 46516
= 46510 31178
= 46509 1
* 142 22386
* 285 2474
= 46521 1
* 26493 285
* 31226 1
* 5 1555
= 46524 46525
spec 85 142 36785
spec 46526 285 46527
* 537 285
* 1552 313
= 46530 9827
spec 37086 1 37087
refl 46529
law 46533
subst 46531 537 26493 46532 46534
= 1 46530
spec 37987 1 37988
spec 37818 285 46537
subst 46536 46529 46520 46538 46534
subst 46522 46529 46523 46535 46539
subst 46522 46523 45948 46528 46540
* 285 679
= 46542 1555
refl 37834
law 46544
subst 46543 1555 22386 31174 46545
* 8820 1
* 285 681
= 46547 46548
spec 37987 285 37988
spec 46549 1 46550
subst 46519 37834 46520 46546 46551
subst 46519 46520 45948 46541 46552
refl 46508
law 46554
subst 46518 37833 45948 46553 46555
subst 46511 46512 46066 46517 46556
* 46062 1
+ 46547 681
= 46558 46559
* 46203 1
* 8977 1
+ 46562 59
= 46561 46563
all 46564
spec 80 2951 3618
spec 46565 285 46566
spec 46560 1 46567
subst 46507 46508 46066 46557 46568
refl 46504
law 46570
subst 46506 46499 46066 46569 46571
+ 1 46501
= 46502 46573
spec 56 1 3618
refl 46500
law 46576
subst 46574 55 1 46575 46577
subst 46503 46504 46067 46572 46578
* 46063 1
+ 55 46558
= 46580 46581
spec 6937 46059 6938
spec 46582 1 46583
subst 46498 46500 46067 46579 46584
= 45940 64
subst 46586 44613 46060 46260 45943
subst 46495 46496 46067 46585 46587
refl 46492
law 46589
subst 46494 45122 46067 46588 46590
+ 1 45940
= 45946 46592
= 45937 1
= 45937 26588
= 45936 1
= 45936 70
refl 45930
law 46598
subst 46597 44613 46060 46260 46599
subst 46596 46093 45959 46127 46600
refl 45931
law 46602
subst 46595 45930 45959 46601 46603
subst 46594 45986 45952 46021 46604
+ 45931 45122
refl 46606
law 46607
subst 46593 45931 45952 46605 46608
subst 45947 46492 46275 46591 46609
subst 45947 46275 45955 46491 46610
subst 45947 45955 45924 46274 46611
subst 45939 45122 17 45945 46612
subst 45929 45931 313 45935 46613
mp 45925 45926 46614
intro 46615
mp 45922 3618 46616
intro 46617
gen 46618
mp 45916 3618 46619
intro 46620
dne 46621
mp 45913 3618 46622
intro 46623
gen 46624
mp 918 45909 46625
intro 46626
dne 46627
mp 932 45903 46628
intro 46629
intro 46630
intro 46631
gen 46632
gen 46633
gen 46634
gen 46635
gen 46636
mp 942 45896 46637
intro 46638
* 1083 619
+ 127 46640
= 46641 1
* 1 36771
* 17 2910
* 1 46644
+ 17 1809
+ 5 46646
+ 46645 46647
+ 37885 46648
+ 46643 46649
+ 64 46650
* 5 619
+ 46652 127
* 46653 292
+ 46654 17
= 1 46655
= 46655 1
+ 46645 46646
+ 37885 46658
+ 46643 46659
+ 64 46660
+ 46661 5
* 5 1804
* 127 2930
* 5 46664
+ 127 15520
+ 46665 46666
+ 37793 46667
+ 46663 46668
+ 36890 46669
+ 46670 17
= 46671 1
+ 46660 5
+ 64 46673
+ 46669 17
+ 36890 46675
+ 36890 1
= 46676 46677
= 46675 1
+ 46659 5
+ 46643 46680
+ 46668 17
+ 46663 46682
+ 46663 1
= 46683 46684
= 46682 1
+ 46658 5
+ 37885 46687
+ 46667 17
+ 37793 46689
+ 37793 1
= 46690 46691
= 46689 1
+ 46646 5
+ 46645 46694
+ 46666 17
+ 46665 46696
+ 46665 1
= 46697 46698
= 46696 1
+ 5 1809
+ 17 46701
+ 127 25
+ 17 128
= 46703 46704
spec 30682 5 30683
spec 46705 1809 46706
+ 1809 5
+ 17 46708
+ 15520 17
+ 127 46710
= 46711 128
spec 36765 5 36766
refl 46709
law 46714
subst 46712 46708 46701 46713 46715
+ 46666 1
+ 127 25208
= 46717 46718
spec 31164 1809 31165
spec 46719 5 46720
subst 46700 46709 46702 46716 46721
subst 46700 46702 46647 46707 46722
refl 46695
law 46724
subst 46699 46694 46647 46723 46725
+ 46667 1
+ 46665 46717
= 46727 46728
* 142 2928
* 17 46730
+ 46731 5
+ 46732 1
+ 46731 8
= 46733 46734
all 46735
spec 23 46645 3618
spec 46736 46646 46737
spec 46729 5 46738
subst 46693 46695 46648 46726 46739
refl 46688
law 46741
subst 46692 46687 46648 46740 46742
+ 46668 1
+ 37793 46727
= 46744 46745
* 17 2951
+ 46747 5
+ 46748 1
+ 46747 8
= 46749 46750
all 46751
spec 23 37885 3618
spec 46752 46658 46753
spec 46746 5 46754
subst 46686 46688 46649 46743 46755
refl 46681
law 46757
subst 46685 46680 46649 46756 46758
+ 46669 1
+ 46663 46744
= 46760 46761
* 17 36718
+ 46763 5
+ 46764 1
+ 46763 8
= 46765 46766
all 46767
spec 23 46643 3618
spec 46768 46659 46769
spec 46762 5 46770
subst 46679 46681 46650 46759 46771
refl 46674
law 46773
subst 46678 46673 46650 46772 46774
+ 46670 1
+ 36890 46760
= 46776 46777
+ 46708 1
+ 1809 8
= 46779 46780
all 46781
spec 23 64 3618
spec 46782 46660 46783
spec 46778 5 46784
subst 46672 46674 46651 46775 46785
= 46655 42
= 46654 1
+ 37885 17
+ 64 46789
* 46790 29016
+ 37793 127
+ 36890 46792
* 46793 10267
= 46794 1
+ 64 46643
+ 46796 46659
+ 36890 46663
+ 46798 1
+ 36890 46684
= 46799 46800
spec 46782 46643 46783
spec 46801 46659 46802
* 64 29016
* 46789 29016
+ 46804 46805
* 36890 10267
* 46792 10267
+ 46807 46808
= 46809 1
+ 46796 46805
+ 46798 46808
= 46812 46799
= 46808 1
+ 37885 46645
+ 46815 46646
+ 37793 46665
+ 46817 1
+ 37793 46698
= 46818 46819
spec 46752 46645 46753
spec 46820 46646 46821
* 37885 29016
* 17 29016
+ 46823 46824
* 37793 10267
* 127 10267
+ 46826 46827
= 46828 1
+ 46815 46824
+ 46817 46827
= 46831 46818
= 46827 1
+ 3027 1809
+ 3014 15520
= 46835 36764
refl 46834
law 46837
subst 46836 3027 17 37319 46838
* 127 246
+ 3014 489
= 46840 46841
spec 26534 51 26535
spec 46842 127 46843
subst 46833 46834 46646 46839 46844
refl 46830
law 46846
subst 46832 46824 46646 46845 46847
+ 1 46827
= 46828 46849
= 46826 1
* 37885 51
* 37885 127
+ 46852 46853
* 37793 51
* 37793 142
+ 46855 46856
= 46857 1
+ 37885 46853
+ 37793 46856
= 46860 46691
= 46856 1
* 1809 127
* 1 46863
* 15520 142
* 5 46865
= 46866 59
spec 37941 127 37942
refl 46864
law 46869
subst 46867 46863 46644 46868 46870
* 37793 1
* 5 37939
= 46872 46873
spec 85 1809 36785
spec 46874 127 46875
subst 46862 46864 46645 46871 46876
refl 46859
law 46878
subst 46861 46853 46645 46877 46879
+ 1 46856
= 46857 46881
spec 53 37885 3618
refl 46854
law 46884
subst 46882 46852 37885 46883 46885
subst 46858 46859 46815 46880 46886
* 37793 246
+ 46855 46872
= 46888 46889
* 46747 8
* 46747 5
* 46747 1
+ 46892 46893
= 46891 46894
all 46895
spec 74 37885 3618
spec 46896 51 46897
spec 46890 127 46898
subst 46851 46854 46815 46887 46899
refl 46825
law 46901
subst 46850 46823 46815 46900 46902
subst 46829 46830 46816 46848 46903
* 46792 1
+ 46872 489
= 46905 46906
* 46748 1
+ 46893 59
= 46908 46909
all 46910
spec 80 37885 3618
spec 46911 17 46912
spec 46907 29016 46913
subst 46814 46825 46816 46904 46914
subst 46814 46816 46659 46822 46915
refl 46811
law 46917
subst 46813 46805 46659 46916 46918
+ 1 46808
= 46809 46920
= 46807 1
* 64 51
* 64 127
+ 46923 46924
* 36890 51
* 36890 142
+ 46926 46927
= 46928 1
+ 64 46924
+ 36890 46927
= 46931 46677
* 36890 1
* 5 70
= 46933 46934
spec 85 5 36785
spec 46935 127 46936
refl 46930
law 46938
subst 46932 46924 46643 46937 46939
+ 1 46927
= 46928 46941
spec 53 64 3618
refl 46925
law 46944
subst 46942 46923 64 46943 46945
subst 46929 46930 46796 46940 46946
* 36890 246
+ 46926 46933
= 46948 46949
* 1809 8
* 1809 5
+ 46952 36892
= 46951 46953
all 46954
spec 74 64 3618
spec 46955 51 46956
spec 46950 127 46957
subst 46922 46925 46796 46947 46958
refl 46806
law 46960
subst 46921 46804 46796 46959 46961
subst 46810 46811 46797 46919 46962
* 46793 1
+ 46933 46905
= 46964 46965
* 46708 1
+ 36892 59
= 46967 46968
all 46969
spec 80 64 3618
spec 46970 46789 46971
spec 46966 29016 46972
subst 46795 46806 46797 46963 46973
subst 46795 46797 46661 46803 46974
* 46790 311
* 46793 292
= 46977 46964
= 292 1
spec 26589 51 26590
= 1 10400
= 10400 1
s 39877
= 10410 208
add0 127
law 46985
refl 46983
law 46987
subst 46984 39877 127 46986 46988
addS 127 0
law 46990
subst 46982 46983 311 46989 46991
refl 30667
law 46993
subst 46981 30667 311 46992 46994
subst 46979 30667 29016 46980 46995
refl 46976
law 46997
subst 46978 311 29016 46996 46998
* 1 292
= 46654 47000
= 46653 1
+ 64 37885
+ 47003 17
+ 36890 37793
+ 47005 1
+ 36890 46691
= 47006 47007
spec 46782 37885 46783
spec 47008 17 47009
= 46653 30648
= 46652 1
* 1 46701
* 5 25
+ 36890 59
= 47014 47015
spec 73 5 46145
spec 47016 1809 47017
= 46652 59
= 619 1
= 619 42
refl 898
law 47022
subst 47021 564 1809 26496 47023
subst 47020 46708 46701 46713 47024
refl 901
law 47026
subst 47019 898 46701 47025 47027
subst 47012 47013 47003 47018 47028
refl 902
law 47030
subst 47011 901 47003 47029 47031
subst 47002 47004 46790 47010 47032
refl 903
law 47034
subst 47001 902 46790 47033 47035
subst 46788 46976 46791 46999 47036
subst 46788 46791 46661 46975 47037
refl 904
law 47039
subst 46787 903 46661 47038 47040
subst 46657 46662 46651 46786 47041
subst 46656 904 46651 47042 47040
+ 46645 46701
+ 37885 47044
+ 46643 47045
+ 64 47046
+ 17 47047
+ 17 15520
+ 46665 47049
+ 37793 47050
+ 46663 47051
+ 36890 47052
+ 127 47053
= 47054 1
+ 17 47046
+ 64 47056
+ 127 47052
+ 36890 47058
= 47059 46677
= 47058 1
+ 17 47045
+ 46643 47062
+ 127 47051
+ 46663 47064
= 47065 46684
= 47064 1
+ 17 47044
+ 37885 47068
+ 127 47050
+ 37793 47070
= 47071 46691
= 47070 1
+ 46645 46702
+ 127 47049
+ 46665 47075
= 47076 46698
refl 47074
law 47078
subst 47077 46702 46647 46707 47079
+ 127 46698
+ 46665 128
= 47081 47082
spec 30682 46645 30683
spec 47083 46701 47084
subst 47073 47074 46648 47080 47085
refl 47069
law 47087
subst 47072 47068 46648 47086 47088
+ 127 46691
+ 37793 128
= 47090 47091
spec 30682 37885 30683
spec 47092 47044 47093
subst 47067 47069 46649 47089 47094
refl 47063
law 47096
subst 47066 47062 46649 47095 47097
+ 127 46684
+ 46663 128
= 47099 47100
spec 30682 46643 30683
spec 47101 47045 47102
subst 47061 47063 46650 47098 47103
refl 47057
law 47105
subst 47060 47056 46650 47104 47106
+ 127 46677
+ 36890 128
= 47108 47109
spec 30682 64 30683
spec 47110 47046 47111
subst 47055 47057 46651 47107 47112
= 46641 128
= 46640 1
+ 1 2609
+ 51 47116
* 47117 46701
+ 5 37509
+ 51 47119
* 47120 47049
= 47121 1
+ 46643 46815
+ 64 47123
+ 46701 47124
+ 46663 46817
+ 36890 47126
+ 47049 47127
= 47128 1
+ 46645 1809
+ 37885 47130
+ 46643 47131
+ 64 47132
+ 5 47133
+ 46665 15520
+ 37793 47135
+ 46663 47136
+ 36890 47137
+ 17 47138
= 47139 1
+ 5 47132
+ 64 47141
+ 17 47137
+ 36890 47143
= 47144 46677
= 47143 1
+ 5 47131
+ 46643 47147
+ 17 47136
+ 46663 47149
= 47150 46684
= 47149 1
+ 5 47130
+ 37885 47153
+ 17 47135
+ 37793 47155
= 47156 46691
+ 17 46698
+ 46665 25
= 47158 47159
spec 46306 46645 46307
spec 47160 1809 47161
refl 47154
law 47163
subst 47157 47153 47044 47162 47164
+ 17 46691
+ 37793 25
= 47166 47167
spec 46306 37885 46307
spec 47168 47130 47169
subst 47152 47154 47045 47165 47170
refl 47148
law 47172
subst 47151 47147 47045 47171 47173
+ 17 46684
+ 46663 25
= 47175 47176
spec 46306 46643 46307
spec 47177 47131 47178
subst 47146 47148 47046 47174 47179
refl 47142
law 47181
subst 47145 47141 47046 47180 47182
+ 17 46677
+ 36890 25
= 47184 47185
spec 46306 64 46307
spec 47186 47132 47187
subst 47140 47142 47047 47183 47188
+ 1809 47124
+ 5 47190
+ 15520 47127
+ 17 47192
= 47193 25
= 47192 1
+ 1809 47123
+ 64 47196
+ 15520 47126
+ 36890 47198
= 47199 46677
= 47198 1
+ 1809 46815
+ 46643 47202
+ 15520 46817
+ 46663 47204
= 47205 46684
= 47204 1
+ 1809 46645
+ 37885 47208
+ 15520 46665
+ 37793 47210
= 47211 46691
spec 36765 46645 36766
refl 47209
law 47214
subst 47212 47208 47130 47213 47215
+ 15520 46691
+ 37793 25208
= 47217 47218
spec 25215 37885 25216
spec 47219 46645 47220
subst 47207 47209 47131 47216 47221
refl 47203
law 47223
subst 47206 47202 47131 47222 47224
+ 15520 46684
+ 46663 25208
= 47226 47227
spec 25215 46643 25216
spec 47228 46815 47229
subst 47201 47203 47132 47225 47230
refl 47197
law 47232
subst 47200 47196 47132 47231 47233
+ 15520 46677
+ 36890 25208
= 47235 47236
spec 25215 64 25216
spec 47237 47123 47238
subst 47195 47197 47133 47234 47239
refl 47191
law 47241
subst 47194 47190 47133 47240 47242
+ 47049 1
+ 17 25208
= 47244 47245
spec 46017 1809 46018
spec 47246 47124 47247
subst 47129 47191 47134 47243 47248
subst 47129 47134 47047 47189 47249
* 51 46701
* 47116 46701
+ 47251 47252
* 51 47049
* 47119 47049
+ 47254 47255
= 47256 1
+ 46701 47252
+ 47049 47255
= 47259 47244
= 47255 1
+ 46643 46645
+ 47003 47262
+ 46663 46665
+ 47005 47264
= 47265 1
+ 37885 47262
+ 64 47267
+ 37793 47264
+ 36890 47269
= 47270 46677
+ 37793 46684
+ 46663 46691
= 47272 47273
+ 46747 1
+ 5 47275
= 46750 47276
all 47277
spec 34 37885 3618
spec 47278 46643 47279
spec 47274 46645 47280
refl 47268
law 47282
subst 47271 47267 47123 47281 47283
spec 47008 47262 47009
subst 47266 47268 47124 47284 47285
* 2609 46701
+ 47013 47287
* 5 47049
* 37509 47049
+ 47289 47290
= 47291 1
+ 47003 47287
+ 47005 47290
= 47294 47006
= 47290 1
* 2609 5
* 2609 1809
+ 47297 47298
* 37509 17
* 37509 15520
+ 47300 47301
= 47302 1
+ 46643 47298
+ 46663 47301
= 47305 46684
= 47301 1
* 127 1809
* 1 47308
* 142 15520
* 5 47310
= 47311 59
= 47310 1
* 564 127
* 618 142
= 47315 26493
refl 47314
law 47317
subst 47316 564 1809 26496 47318
= 1 47315
* 142 489
= 37873 47321
spec 37819 17 37820
spec 47322 127 47323
subst 47320 47314 47308 47324 47318
subst 47313 47314 46863 47319 47325
subst 47313 46863 46644 46868 47326
refl 47309
law 47328
subst 47312 47308 46644 47327 47329
spec 37900 1809 37901
subst 47307 47309 46645 47330 47331
refl 47304
law 47333
subst 47306 47298 46645 47332 47334
+ 1 47301
= 47302 47336
= 47300 1
* 1 163
* 5 161
= 47340 59
refl 47339
law 47342
subst 47341 163 36771 37809 47343
spec 37900 5 37901
subst 47338 47339 46643 47344 47345
refl 47299
law 47347
subst 47337 47297 46643 47346 47348
subst 47303 47304 47262 47335 47349
* 37509 25
+ 47300 37898
= 47351 47352
* 1799 8
* 1799 5
* 1799 1
+ 47355 47356
= 47354 47357
all 47358
spec 74 2609 3618
spec 47359 5 47360
spec 47353 1809 47361
subst 47296 47299 47262 47350 47362
refl 47293
law 47364
subst 47295 47287 47262 47363 47365
+ 1 47290
= 47291 47367
refl 47288
law 47369
subst 47368 47013 47003 47018 47370
subst 47292 47293 47263 47366 47371
* 47119 1
+ 59 37898
= 47373 47374
spec 79 2609 46170
spec 47375 46701 47376
subst 47261 47288 47263 47372 47377
subst 47261 47263 47124 47286 47378
refl 47258
law 47380
subst 47260 47252 47124 47379 47381
+ 1 47255
= 47256 47383
= 47254 1
+ 270 26227
+ 10769 26230
= 47387 1
+ 5 26227
+ 17 26230
= 47390 25
refl 47389
law 47392
subst 47391 26227 1809 26269 47393
+ 1 26230
= 47387 47395
refl 47386
law 47397
subst 47396 270 5 10775 47398
subst 47388 47389 46701 47394 47399
* 51 25
+ 10769 55
= 47401 47402
spec 13085 5 13086
spec 47403 1809 47404
subst 47385 47386 46701 47400 47405
refl 47253
law 47407
subst 47384 47251 46701 47406 47408
subst 47257 47258 47125 47382 47409
* 47120 1
+ 55 47373
= 47411 47412
spec 6937 47116 6938
spec 47413 46701 47414
subst 47122 47253 47125 47410 47415
subst 47122 47125 47047 47250 47416
* 47117 898
* 47120 619
= 47419 47411
refl 47418
law 47421
subst 47420 898 46701 47025 47422
* 1 619
= 46640 47424
= 1083 1
+ 47116 51
+ 47119 51
= 47428 1
+ 51 2609
+ 1 47430
+ 5 246
= 47432 7036
spec 34 1 3618
spec 33 51 47434
spec 47433 2609 47435
+ 2609 51
+ 1 47437
+ 37509 51
+ 5 47439
= 47440 8
+ 37509 1
+ 1 37509
= 47442 47443
spec 15 2609 3618
spec 47444 51 47445
refl 47438
law 47447
subst 47441 47437 47430 47446 47448
+ 47119 1
+ 5 47442
= 47450 47451
spec 22 2609 46053
spec 47452 51 47453
subst 47429 47438 47431 47449 47454
subst 47429 47431 47117 47436 47455
s 47116
= 1 47428
+ 47116 0
s 47459
+ 47119 0
s 47461
= 47462 208
add0 47116
law 47464
refl 47460
law 47466
subst 47463 47459 47116 47465 47467
addS 47116 0
law 47469
subst 47429 47460 47457 47468 47470
refl 47427
law 47472
subst 47458 47427 47457 47471 47473
= 1083 208
= 599 1
* 29016 1
* 10267 5
= 47478 1
+ 55 489
+ 270 535
= 47481 1
+ 1 489
+ 5 535
= 47484 8
refl 47483
law 47486
subst 47485 489 2609 37906 47487
+ 1 535
= 47481 47489
refl 47480
law 47491
subst 47490 55 1 46575 47492
subst 47482 47483 47116 47488 47493
* 10267 1
+ 55 537
= 47495 47496
spec 6937 127 6938
spec 47497 1 47498
subst 47479 47480 47116 47494 47499
= 599 64
refl 450
law 47502
subst 47501 311 29016 46996 47503
subst 47476 47477 47116 47500 47504
refl 897
law 47506
subst 47475 450 47116 47505 47507
subst 47426 47457 47427 47474 47508
subst 47426 47427 47117 47456 47509
refl 899
law 47511
subst 47425 897 47117 47510 47512
subst 47115 47418 47118 47423 47513
subst 47115 47118 47047 47417 47514
refl 900
law 47516
subst 47114 899 47047 47515 47517
subst 46642 47048 46651 47113 47518
subst 46642 46651 904 47043 47519
gen 47520
gen 47521
gen 47522
gen 47523
mp 909 46639 47524
intro 47525
imp 467 45523
all 47527
imp 47528 89
all 47529
imp 47530 89
imp 219 47531
all 47532
spec 47532 1 3618
spec 107 1 3618
mp 107 47534 47535
intro 47536
imp 449 45523
all 47538
imp 47539 89
all 47540
imp 47541 89
imp 517 47542
imp 47532 47543
all 47544
= 7 0
imp 47546 89
all 47547
imp 47548 89
imp 47549 887
all 47550
imp 47551 89
all 47552
imp 47553 89
imp 112 47554
ind 47532
* 6 127
s 47557
* 47558 1
* 768 0
s 47560
= 47559 47561
imp 47562 89
all 47563
imp 47564 89
imp 47549 47565
all 47566
spec 47552 0 3618
spec 196 1 3618
imp 112 201
imp 1924 47570
spec 38143 0 38144
spec 47571 1 47572
mp 47549 47573 3618
mp 112 47574 40665
mp 195 47569 47575
intro 47576
dne 47577
intro 47578
gen 47579
mp 47567 47568 47580
intro 47581
intro 47582
mp 47555 47556 47583
spec 45081 5 45082
mp 117 47585 45084
mp 517 47586 3618
mp 219 3618 47587
* 315 17
s 47589
= 45533 47590
imp 47591 89
all 47592
imp 47593 89
imp 38128 47594
all 47595
imp 47596 89
all 47597
imp 47598 89
* 841 5
= 47600 45721
imp 47601 89
all 47602
imp 47603 89
imp 47604 89
all 47605
* 958 5
= 47607 45732
imp 47608 89
all 47609
imp 47610 89
imp 47611 89
all 47612
imp 47613 89
imp 563 47614
imp 39757 47615
imp 44638 47616
imp 2808 47617
imp 44243 37646
imp 250 47619
all 47620
* 1102 5
s 45757
= 47622 47623
imp 47624 89
all 47625
imp 47626 89
imp 47627 89
all 47628
imp 47629 89
imp 517 47630
imp 38119 47631
imp 47621 47632
imp 1892 47633
all 47634
imp 825 37650
imp 250 47636
all 47637
* 1134 5
* 43943 1
s 47640
= 47639 47641
imp 47642 89
all 47643
imp 47644 89
imp 47645 89
all 47646
imp 47647 89
imp 517 47648
imp 836 47649
imp 47638 47650
imp 2626 47651
all 47652
all 47653
spec 857 127 3618
spec 47654 17 47655
spec 47635 17 47656
spec 47618 5 47657
mp 821 47658 3618
mp 832 47659 3618
mp 38021 47660 39797
mp 1155 47661 3618
= 7 286
imp 47663 89
all 47664
imp 47665 89
* 42787 17
s 47667
= 45864 47668
imp 47669 89
all 47670
imp 47671 89
imp 47666 47672
all 47673
imp 47674 89
all 47675
imp 47676 89
= 7 1327
imp 47678 89
all 47679
imp 47680 89
* 44903 1
* 43327 17
s 47683
= 47682 47684
imp 47685 89
all 47686
imp 47687 89
imp 47681 47688
all 47689
imp 47690 89
all 47691
imp 47692 89
* 142 47668
+ 47694 17
* 42787 47695
s 47696
= 45864 47697
imp 47698 89
all 47699
imp 47700 89
imp 47666 47701
all 47702
* 17 45721
+ 47704 1
spec 47691 47705 3618
* 1134 1
= 47707 5
imp 47708 89
all 47709
imp 47710 89
s 45940
* 45582 47712
* 127 47712
+ 47714 5
* 315 47715
s 47716
= 1 47697
* 42787 1
s 47719
* 142 47720
+ 47721 1
* 42787 47722
s 47723
* 45840 47720
= 47724 47725
* 43327 1
s 47727
* 5 47728
+ 47729 1
* 43327 47730
s 47731
* 43327 5
s 47733
* 47734 47728
= 47732 47735
all 47736
spec 868 315 3618
spec 47737 127 47738
spec 47726 5 47739
refl 47717
law 47741
subst 47718 47717 47713 47740 47742
imp 16869 89
* 45840 47668
= 45864 47745
imp 47746 89
all 47747
imp 47748 89
* 43327 285
s 47750
= 47707 47751
imp 47752 89
all 47753
imp 47754 89
* 47751 5
= 47707 47756
imp 47757 89
all 47758
imp 47759 89
imp 47755 47760
= 45800 17
imp 47762 89
all 47763
imp 47764 89
= 45800 69
imp 47766 89
all 47767
imp 47768 89
imp 47765 47769
all 47770
* 208 313
s 47772
spec 733 47773 3618
spec 47771 45582 47774
spec 47761 47712 47775
= 47682 47751
imp 47777 89
all 47778
imp 47779 89
imp 1289 47780
spec 47781 1 3618
spec 225 1 3618
spec 224 142 47783
spec 735 142 38129
mp 47666 47785 3618
mp 44095 47784 47786
mp 47744 47787 3618
mp 627 47782 47788
mp 45868 47776 47789
mp 47749 3618 47790
intro 47791
* 43327 127
s 47793
* 47751 47794
= 47682 47795
imp 47796 89
all 47797
imp 47798 89
subst 12398 1 142 3618 5111
* 1327 294
s 47801
* 47802 1
= 47803 5
imp 47804 89
all 47805
imp 47806 89
* 47712 45582
= 1 47745
* 45840 1
* 1 45840
= 47810 47811
spec 66 45582 3618
spec 47812 47712 47813
refl 47713
law 47815
subst 47809 47713 47808 47814 47816
* 43913 1
= 47818 47668
imp 47819 89
all 47820
imp 47821 89
= 47803 47794
imp 47823 89
all 47824
imp 47825 89
* 47794 5
= 47803 47827
imp 47828 89
all 47829
imp 47830 89
imp 47826 47831
* 1245 301
s 47833
* 47834 1
= 47835 17
imp 47836 89
all 47837
imp 47838 89
= 47835 69
imp 47840 89
all 47841
imp 47842 89
imp 47839 47843
all 47844
spec 733 43884 3618
spec 47845 47712 47846
spec 47832 45582 47847
* 43884 17
= 47849 47712
spec 47820 17 3618
mp 47850 47851 3618
intro 47852
mp 47822 47848 47853
subst 47807 47808 47713 47817 47854
subst 47799 142 1 47800 47855
mp 47749 3618 47856
intro 47857
mp 47744 47792 47858
intro 47859
dne 47860
subst 47711 47713 47717 47743 47861
intro 47862
gen 47863
mp 47703 47706 47864
intro 47865
mp 47693 3618 47866
intro 47867
gen 47868
mp 47603 3618 47869
intro 47870
dne 47871
mp 47677 3618 47872
intro 47873
gen 47874
mp 47606 47662 47875
intro 47876
dne 47877
mp 47599 3618 47878
intro 47879
gen 47880
mp 47530 47588 47881
intro 47882
dne 47883
intro 47884
intro 47885
gen 47886
mp 47545 47584 47887
mp 47533 47537 47888
intro 47889
intro 47890
gen 47891
gen 47892
mp 896 47526 47893
intro 47894
s 163
* 17 47896
+ 47897 5
* 127 47898
s 47899
= 47900 1
* 5 1939
* 1 47902
+ 10787 36890
+ 47903 47904
+ 51 47905
s 564
* 47907 47896
= 1 47908
= 47908 1
+ 51 36890
+ 51 10787
* 47911 47912
+ 51 1809
+ 51 36771
* 47914 47915
= 47916 1
+ 47903 36890
+ 47912 47918
* 5 46644
+ 47920 1809
+ 47915 47921
= 47922 1
+ 10787 47918
+ 51 47924
+ 36771 47921
+ 51 47926
= 47927 246
+ 47920 1
+ 36771 47929
+ 36771 1
+ 47920 47931
= 47930 47932
+ 1804 8
+ 1804 1
+ 5 47935
= 47934 47936
all 47937
spec 34 10787 3618
spec 47938 47903 47939
spec 47933 36890 47940
refl 47925
law 47942
subst 47928 47924 47905 47941 47943
+ 47915 1
+ 51 47931
= 47945 47946
spec 7038 10787 7039
spec 47947 47918 47948
subst 47923 47925 47906 47944 47949
* 51 47912
* 36890 47912
+ 47951 47952
* 51 47915
* 1809 47915
+ 47954 47955
= 47956 1
+ 47912 47952
+ 47915 47955
= 47959 47945
= 47955 1
+ 36890 47903
+ 1809 1
+ 1 1809
= 47963 47964
spec 15 36890 3618
spec 47965 47903 47966
* 36890 10787
+ 46926 47968
* 1809 51
* 1809 36771
+ 47970 47971
= 47972 1
+ 36890 47968
+ 1809 47971
= 47975 47963
= 47971 1
* 1 1939
* 5 47978
* 5 2910
* 17 47980
= 47981 1
* 64 1939
spec 46935 1939 46936
* 59 1939
* 69 2910
= 47986 10138
= 70 10787
spec 66 5 3618
spec 47988 1 47989
refl 47985
law 47991
subst 47987 59 64 47990 47992
= 1 47986
spec 36895 1 36896
spec 84 1939 47995
subst 47994 47985 47979 47996 47992
subst 47982 47985 47983 47993 47997
subst 47982 47983 47903 47984 47998
* 17 10787
* 5 48000
* 127 36771
* 17 48002
= 48003 70
= 48002 1
* 10787 17
spec 36834 17 36835
* 70 17
* 163 127
= 48009 2609
refl 48008
law 48011
subst 48010 70 10787 36812 48012
= 1 48009
spec 36846 17 36852
subst 48014 48008 48000 48015 48012
subst 48005 48008 48006 48013 48016
subst 48005 48006 47978 48007 48017
refl 48001
law 48019
subst 48004 48000 47978 48018 48020
spec 36894 10787 36897
subst 47977 48001 47979 48021 48022
subst 47977 47979 47903 47999 48023
refl 47974
law 48025
subst 47976 47968 47903 48024 48026
+ 1 47971
= 47972 48028
spec 53 36890 3618
refl 47969
law 48031
subst 48029 46926 36890 48030 48032
subst 47973 47974 47962 48027 48033
* 1809 246
+ 47970 36892
= 48035 48036
* 15520 8
+ 37795 37939
= 48038 48039
all 48040
spec 74 36890 3618
spec 48041 51 48042
spec 48037 10787 48043
subst 47961 47969 47962 48034 48044
subst 47961 47962 47918 47967 48045
refl 47958
law 48047
subst 47960 47952 47918 48046 48048
+ 1 47955
= 47956 48050
= 47954 1
* 51 10787
+ 13064 48053
* 51 36771
+ 13064 48055
= 48056 1
+ 51 48053
+ 51 48055
= 48059 246
spec 56 10787 3618
refl 48058
law 48062
subst 48060 48053 10787 48061 48063
+ 1 48055
= 48056 48065
refl 48054
law 48067
subst 48066 13064 51 13069 48068
subst 48057 48058 47912 48064 48069
spec 13081 10787 13087
subst 48052 48054 47912 48070 48071
refl 47953
law 48073
subst 48051 47951 47912 48072 48074
subst 47957 47958 47919 48049 48075
* 47914 1
+ 55 36892
= 48077 48078
spec 6937 36890 6938
spec 48079 47912 48080
subst 47917 47953 47919 48076 48081
subst 47917 47919 47906 47950 48082
* 47911 859
* 47914 47896
= 48085 48077
= 47896 1
+ 10787 51
+ 1 36771
= 47931 48089
spec 15 10787 3618
spec 48090 51 48091
s 10787
+ 36771 51
= 1 48094
= 48094 1
+ 10787 0
s 48097
+ 36771 0
s 48099
= 48100 208
add0 10787
law 48102
refl 48098
law 48104
subst 48101 48097 10787 48103 48105
addS 10787 0
law 48107
subst 48096 48098 48093 48106 48108
refl 48088
law 48110
subst 48095 48088 48093 48109 48111
= 47896 208
refl 859
law 48114
subst 48113 70 10787 36812 48115
subst 48087 48093 48088 48112 48116
subst 48087 48088 47912 48092 48117
refl 48084
law 48119
subst 48086 859 47912 48118 48120
* 1 47896
= 47908 48122
= 47907 1
+ 36890 51
spec 47965 51 47966
s 36890
+ 1809 51
= 1 48128
= 48128 1
+ 36890 0
s 48131
+ 1809 0
s 48133
= 48134 208
add0 36890
law 48136
refl 48132
law 48138
subst 48135 48131 36890 48137 48139
addS 36890 0
law 48141
subst 48130 48132 48127 48140 48142
refl 48125
law 48144
subst 48129 48125 48127 48143 48145
= 47907 208
refl 864
law 48148
subst 48147 69 36890 36902 48149
subst 48124 48127 48125 48146 48150
subst 48124 48125 47911 48126 48151
refl 865
law 48153
subst 48123 864 47911 48152 48154
subst 47910 48084 47913 48121 48155
subst 47910 47913 47906 48083 48156
subst 47909 865 47906 48157 48154
+ 47905 51
+ 36771 1809
+ 47920 48160
+ 48161 51
= 48162 1
+ 51 47904
+ 47903 48164
+ 47920 246
+ 51 47929
= 48166 48167
* 17 46664
+ 48169 8
+ 48169 1
+ 5 48171
= 48170 48172
all 48173
spec 34 47903 3618
spec 48174 51 48175
spec 48168 47904 48176
+ 47904 51
+ 47903 48178
+ 48160 51
+ 47920 48180
= 48181 47929
= 48180 1
+ 10787 47911
+ 36771 246
= 48185 47946
spec 47938 51 47939
spec 48186 36890 48187
+ 10787 48125
+ 36771 48128
= 48190 47931
refl 48189
law 48192
subst 48191 48125 47911 48126 48193
+ 48160 1
+ 36771 47963
= 48195 48196
+ 1804 5
+ 48198 1
= 48199 47934
all 48200
spec 23 10787 3618
spec 48201 36890 48202
spec 48197 51 48203
subst 48183 48189 48184 48194 48204
subst 48183 48184 48164 48188 48205
refl 48179
law 48207
subst 48182 48178 48164 48206 48208
+ 48161 1
+ 47920 48195
= 48210 48211
+ 48169 5
+ 48213 1
= 48214 48170
all 48215
spec 23 47903 3618
spec 48216 47904 48217
spec 48212 51 48218
subst 48163 48179 48165 48209 48219
subst 48163 48165 47906 48177 48220
s 47905
= 1 48162
+ 47905 0
s 48224
+ 48161 0
s 48226
= 48227 208
add0 47905
law 48229
refl 48225
law 48231
subst 48228 48224 47905 48230 48232
addS 47905 0
law 48234
subst 48163 48225 48222 48233 48235
refl 48159
law 48237
subst 48223 48159 48222 48236 48238
= 47900 208
= 47899 1
* 1 36890
+ 48242 5
+ 1 48243
* 17 48244
* 5 1809
+ 48246 17
+ 5 48247
* 127 48248
= 48249 1
* 17 48243
+ 70 48251
* 127 48247
+ 163 48253
= 48254 1
+ 10787 48251
+ 36771 48253
= 48257 47931
= 48253 1
* 17 48242
+ 48260 69
* 127 48246
+ 48262 564
= 48263 1
+ 47903 69
+ 47920 564
= 48266 47929
refl 48265
law 48268
subst 48267 69 36890 36902 48269
+ 1 564
= 48263 48271
= 48262 1
* 17 36890
* 1 48274
* 5 47308
= 48276 59
= 47308 1
* 36890 17
spec 36894 17 36897
* 69 17
= 47314 2609
refl 48281
law 48283
subst 48282 69 36890 36902 48284
= 1 47314
spec 36908 17 36909
subst 48286 48281 48274 48287 48284
subst 48278 48281 48279 48285 48288
subst 48278 48279 47902 48280 48289
refl 48275
law 48291
subst 48277 48274 47902 48290 48292
* 10787 36890
spec 36834 36890 36835
* 70 36890
* 163 1809
= 48297 37885
refl 48296
law 48299
subst 48298 70 10787 36812 48300
= 1 48297
spec 36846 36890 36852
subst 48302 48296 48260 48303 48300
subst 48273 48296 48294 48301 48304
subst 48273 48294 48275 48295 48305
subst 48273 48275 47903 48293 48306
refl 48261
law 48308
subst 48272 48260 47903 48307 48309
subst 48264 48265 47918 48270 48310
+ 48246 1
* 127 48312
+ 48262 489
= 48313 48314
spec 26534 48242 26535
spec 48315 5 48316
subst 48259 48261 47918 48311 48317
refl 48256
law 48319
subst 48258 48251 47918 48318 48320
+ 1 48253
= 48254 48322
refl 48252
law 48324
subst 48323 70 10787 36812 48325
subst 48255 48256 47924 48321 48326
spec 26534 1 26535
spec 10753 48243 48328
subst 48250 48252 47924 48327 48329
subst 48250 47924 47905 47941 48330
= 47899 489
= 47898 1
+ 48243 1
+ 48247 5
= 48335 1
+ 48242 13
+ 48246 8
+ 5 48312
= 48338 48339
* 17 15520
+ 48341 8
+ 48341 1
+ 5 48343
= 48342 48344
all 48345
spec 34 48242 3618
spec 48346 1 48347
spec 48340 5 48348
+ 48242 8
+ 48246 18
= 48351 48312
refl 48350
law 48353
subst 48352 8 13 40321 48354
+ 48247 1
+ 48246 25
= 48356 48357
+ 48341 5
+ 48359 1
= 48360 48342
all 48361
spec 23 48242 3618
spec 48362 5 48363
spec 48358 1 48364
subst 48336 48350 48337 48355 48365
subst 48336 48337 48244 48349 48366
= 47898 13
= 47897 1
* 5 47912
* 17 47915
= 48371 1
+ 5 48242
spec 39569 48242 40320
* 5 10787
+ 10731 48375
* 17 36771
+ 3027 48377
= 48378 1
+ 5 48375
+ 17 48377
= 48381 25
= 48377 1
* 64 17
spec 46935 17 46936
* 59 17
* 69 127
= 48387 2609
refl 48386
law 48389
subst 48388 59 64 47990 48390
= 1 48387
spec 84 17 47995
subst 48392 48386 48375 48393 48390
subst 48383 48386 48384 48391 48394
subst 48383 48384 48242 48385 48395
refl 48380
law 48397
subst 48382 48375 48242 48396 48398
+ 1 48377
= 48378 48400
refl 48376
law 48402
subst 48401 10731 5 10738 48403
subst 48379 48380 48373 48399 48404
spec 10750 10787 10756
subst 48372 48376 48373 48405 48406
subst 48372 48373 48243 48374 48407
= 47897 70
refl 860
law 48410
subst 48409 859 47912 48118 48411
subst 48369 48370 48243 48408 48412
refl 861
law 48414
subst 48368 860 48243 48413 48415
subst 48333 48334 48244 48367 48416
refl 862
law 48418
subst 48332 861 48244 48417 48419
subst 48241 48245 47905 48331 48420
refl 863
law 48422
subst 48240 862 47905 48421 48423
subst 47901 48222 48159 48239 48424
subst 47901 48159 47906 48221 48425
subst 47901 47906 865 48158 48426
gen 48427
gen 48428
gen 48429
mp 869 47895 48430
intro 48431
* 31896 5
* 43884 1
s 48434
= 48433 48435
imp 48436 89
all 48437
imp 48438 89
imp 48439 89
all 48440
imp 48441 89
= 58 285
imp 48443 89
all 48444
spec 44637 208 3618
spec 444 1 3618
mp 444 48446 48447
= 128 142
imp 48449 89
all 48450
imp 48451 89
spec 38136 127 38145
+ 208 5
= 48454 17
spec 465 5 3618
+ 6 17
= 48457 1
+ 51 13
+ 183 5
= 1 48460
= 48460 1
+ 28996 5
= 48463 1
+ 51 18
= 48465 246
refl 7036
law 48467
subst 48466 8 13 40321 48468
+ 28996 1
+ 51 25
= 48470 48471
spec 7038 5 7039
spec 48472 1 48473
subst 48464 7036 48459 48469 48474
= 48460 13
= 183 1
+ 5 51
spec 39569 51 40320
= 1 7533
= 7533 1
s 23922
s 39876
= 48483 208
refl 48482
law 48485
subst 48484 23922 5 23924 48486
addS 5 0
law 48488
subst 48481 48482 6 48487 48489
refl 48478
law 48491
subst 48480 48478 6 48490 48492
subst 48477 48478 6933 48479 48493
refl 7
law 48495
subst 48476 6 6933 48494 48496
subst 48462 7035 48459 48475 48497
subst 48461 7 48459 48498 48496
+ 246 5
spec 7038 1 7039
spec 7037 5 48501
= 48457 42
= 6 1
+ 1 51
spec 15 1 3618
spec 14 51 48506
= 1 48478
= 48478 1
+ 1 0
s 48510
= 48482 208
add0 1
law 48513
refl 48511
law 48515
subst 48512 48510 1 48514 48516
addS 1 0
law 48518
subst 48509 48511 208 48517 48519
refl 48505
law 48521
subst 48508 48505 208 48520 48522
subst 48504 48505 246 48507 48523
refl 48454
law 48525
subst 48503 208 246 48524 48526
subst 48458 48500 48459 48502 48527
subst 48458 48459 7 48499 48528
subst 48458 7 17 3618 48529
mp 48455 48456 48530
intro 48531
mp 467 48453 48532
mp 48452 48533 3618
mp 563 48448 48534
* 44780 5
s 47818
= 48536 48537
imp 48538 89
all 48539
imp 48540 89
imp 48541 89
all 48542
imp 48543 89
* 31896 1
* 31895 31895
* 31895 48546
s 48547
= 48545 48548
imp 48549 89
all 48550
= 246 31895
imp 48552 89
all 48553
imp 48554 89
spec 809 837 3618
= 246 599
imp 48557 89
all 48558
imp 48559 89
imp 250 48560
imp 45668 48561
spec 721 183 3618
spec 48562 285 48563
mp 45664 48564 45699
mp 1892 48565 3618
mp 48555 48556 48566
* 296 5
s 47803
= 48568 48569
imp 48570 89
all 48571
imp 48572 89
imp 48573 89
all 48574
imp 48575 89
* 292 17
* 292 44779
* 48577 48578
+ 48579 5
* 44780 48580
= 48581 48537
imp 48582 89
all 48583
imp 48584 89
* 311 5
* 311 31895
* 48586 48587
+ 48588 1
spec 48574 48589 3618
* 31896 48589
* 43884 48588
s 48592
= 48591 48593
spec 48583 48588 3618
= 48581 1
* 31896 48588
+ 48597 48545
* 44780 48579
+ 48599 48536
= 48600 1
+ 48597 48548
* 44779 44779
* 44779 48603
s 48604
+ 48599 48605
= 48606 1
* 957 48588
s 48608
+ 48597 48609
* 43822 48579
s 48611
+ 48599 48612
= 48613 1
+ 31896 957
* 48615 48588
s 48616
+ 44780 43822
* 48618 48579
s 48619
* 1 48579
s 48621
= 48620 48622
= 1 43913
= 43913 1
+ 311 183
* 48626 313
s 48627
+ 292 311
* 48629 320
s 48630
= 48631 1
+ 31895 957
s 48633
= 1 48618
+ 44780 1
+ 44779 1
s 48637
= 48636 48638
spec 11 31895 3618
spec 48639 957 48640
refl 48615
law 48642
subst 48635 48615 48634 48641 48643
= 48631 208
* 48629 1
+ 602 450
= 48646 48647
+ 286 5
* 48649 1
+ 45305 59
= 48650 48651
all 48652
spec 80 311 3618
spec 48653 183 48654
spec 48648 313 48655
refl 48628
law 48657
subst 48645 48627 48633 48656 48658
subst 48632 48634 48615 48644 48659
s 21931
= 43913 48661
+ 311 17
s 48663
= 1 48629
addS 311 17
law 48666
refl 48626
law 48668
subst 48665 48626 48664 48667 48669
= 286 208
+ 292 127
= 1 48672
refl 48663
law 48674
subst 48673 48663 142 3618 48675
refl 292
law 48677
subst 48671 142 48663 48676 48678
subst 10399 48664 48626 48670 48679
refl 43884
law 48681
subst 48662 292 48626 48680 48682
subst 48625 48628 48615 48660 48683
subst 48624 43884 48615 48684 48682
refl 48617
law 48686
subst 48623 48615 43884 48685 48687
+ 48597 48608
s 48689
+ 48599 48611
s 48691
= 48692 208
= 1 48619
* 48618 1
* 44780 1
* 43822 1
+ 48696 48697
= 48695 48698
+ 296 5
* 48700 1
* 296 1
+ 48702 59
= 48701 48703
all 48704
spec 80 31896 3618
spec 48705 957 48706
spec 48699 48588 48707
refl 48616
law 48709
subst 48694 48616 48689 48708 48710
refl 48690
law 48712
subst 48693 48689 48616 48711 48713
addS 48597 48608
law 48715
subst 48614 48690 48617 48714 48716
subst 48614 48617 48593 48688 48717
+ 48599 208
= 48606 48719
= 1 48611
= 48611 1
* 183 48586
* 313 48587
* 48723 48724
* 320 48578
* 1 48726
= 48727 48604
* 311 48577
= 1 48729
= 48729 1
* 183 5
* 311 48732
* 311 17
* 292 48734
= 48735 602
refl 48733
law 48737
subst 48736 48732 313 3618 48738
+ 48246 36771
+ 36890 48740
+ 5 48741
= 1 48735
= 48735 1
+ 5 36890
* 29016 48745
* 10267 46646
= 48747 1
+ 48745 48740
+ 46646 1
+ 17 47963
= 48750 48751
spec 46017 36890 46018
spec 48752 48740 48753
* 51 48745
* 127 48745
+ 48755 48756
* 51 46646
* 142 46646
+ 48758 48759
= 48760 1
+ 48745 48756
+ 46646 48759
= 48763 48750
= 48759 1
+ 36771 48246
+ 1 1804
= 47935 48767
spec 15 36771 3618
spec 48768 48246 48769
* 127 36890
+ 163 48771
* 142 1809
+ 161 48773
= 48774 1
+ 36771 48771
+ 1804 48773
= 48777 47935
= 48773 1
* 5 564
* 17 618
= 48781 70
refl 48780
law 48783
subst 48782 564 1809 26496 48784
* 36771 17
spec 37804 17 37805
* 163 17
* 161 127
= 48789 2609
refl 48788
law 48791
subst 48790 163 36771 37809 48792
= 1 48789
spec 37815 17 37821
subst 48794 48788 48771 48795 48792
subst 48779 48788 48786 48793 48796
subst 48779 48786 48780 48787 48797
subst 48779 48780 48246 48785 48798
refl 48776
law 48800
subst 48778 48771 48246 48799 48801
+ 1 48773
= 48774 48803
refl 48772
law 48805
subst 48804 163 36771 37809 48806
subst 48775 48776 48766 48802 48807
* 142 25
+ 161 537
= 48809 48810
spec 16419 5 16420
spec 48811 36890 48812
subst 48765 48772 48766 48808 48813
subst 48765 48766 48740 48770 48814
refl 48762
law 48816
subst 48764 48756 48740 48815 48817
+ 1 48759
= 48760 48819
= 48758 1
* 51 36890
+ 270 48822
+ 10769 26227
= 48824 1
+ 5 48822
+ 17 26227
= 48827 25
spec 56 36890 3618
refl 48826
law 48830
subst 48828 48822 36890 48829 48831
+ 1 26227
= 48824 48833
refl 48823
law 48835
subst 48834 270 5 10775 48836
subst 48825 48826 48745 48832 48837
spec 47403 36890 47404
subst 48821 48823 48745 48838 48839
refl 48757
law 48841
subst 48820 48755 48745 48840 48842
subst 48761 48762 48749 48818 48843
spec 47497 48745 47498
subst 48748 48757 48749 48844 48845
subst 48748 48749 48742 48754 48846
* 29016 48732
* 10267 48734
= 48849 47495
= 48734 1
* 28996 5
* 29016 17
= 48853 1
+ 270 69
+ 10769 564
= 48856 1
+ 5 69
+ 17 564
= 48859 25
refl 48858
law 48861
subst 48860 69 36890 36902 48862
= 48856 48271
refl 48855
law 48865
subst 48864 270 5 10775 48866
subst 48857 48858 48745 48863 48867
= 47477 47480
spec 6937 17 6938
spec 48869 5 48870
subst 48854 48855 48745 48868 48871
= 48734 10787
= 311 1
= 1 30667
= 30667 1
= 46983 208
refl 48483
law 48878
subst 48877 39876 17 39887 48879
addS 17 0
law 48881
subst 48876 48483 183 48880 48882
refl 7533
law 48884
subst 48875 7533 183 48883 48885
subst 48874 7533 28996 30672 48886
refl 48732
law 48888
subst 48873 183 28996 48887 48889
subst 48851 48852 48745 48872 48890
refl 48848
law 48892
subst 48850 48732 48745 48891 48893
* 1 48734
= 48735 48895
subst 48896 311 29016 46996 48738
subst 48744 48848 48746 48894 48897
subst 48744 48746 48742 48847 48898
subst 48743 48733 48742 48899 48738
+ 5 36771
* 28996 48901
+ 17 1804
* 29016 48903
= 48904 1
+ 36890 48246
+ 48901 48906
+ 1809 48341
+ 48903 48908
= 48909 1
+ 36771 48906
+ 5 48911
+ 1804 48908
+ 17 48913
= 48914 25
= 48913 1
+ 36890 48766
+ 1804 48341
+ 1809 48918
= 48919 47963
refl 48917
law 48921
subst 48920 48766 48740 48770 48922
+ 1804 47963
+ 1809 47935
= 48924 48925
+ 36718 8
+ 5 36927
= 48927 48928
all 48929
spec 34 36771 3618
spec 48930 36890 48931
spec 48926 48246 48932
subst 48916 48917 48741 48923 48933
refl 48912
law 48935
subst 48915 48911 48741 48934 48936
+ 48903 1
+ 17 47935
= 48938 48939
spec 46017 36771 46018
spec 48940 48906 48941
subst 48910 48912 48742 48937 48942
* 51 48901
* 17 48901
+ 48944 48945
* 51 48903
* 127 48903
+ 48947 48948
= 48949 1
+ 48901 48945
+ 48903 48948
= 48952 48938
= 48948 1
+ 69 48377
* 127 1804
+ 564 48956
= 48957 1
+ 36890 48377
+ 1809 48956
= 48960 47963
= 48956 1
* 36890 127
spec 36894 127 36897
* 564 142
= 48965 26493
refl 48387
law 48967
subst 48966 69 36890 36902 48968
= 1 48965
spec 36908 127 36909
subst 48970 48387 48377 48971 48968
subst 48962 48387 48963 48969 48972
subst 48962 48963 48246 48964 48973
refl 48959
law 48975
subst 48961 48377 48246 48974 48976
+ 1 48956
= 48957 48978
refl 48955
law 48980
subst 48979 69 36890 36902 48981
subst 48958 48959 48906 48977 48982
* 127 25
+ 564 489
= 48984 48985
spec 26534 5 26535
spec 48986 36771 48987
subst 48954 48955 48906 48983 48988
refl 48951
law 48990
subst 48953 48945 48906 48989 48991
+ 1 48948
= 48949 48993
= 48947 1
+ 270 48055
* 51 1804
+ 10769 48997
= 48998 1
+ 5 48055
+ 17 48997
= 49001 25
spec 56 36771 3618
refl 49000
law 49004
subst 49002 48055 36771 49003 49005
+ 1 48997
= 48998 49007
refl 48996
law 49009
subst 49008 270 5 10775 49010
subst 48999 49000 48901 49006 49011
spec 47403 36771 47404
subst 48995 48996 48901 49012 49013
refl 48946
law 49015
subst 48994 48944 48901 49014 49016
subst 48950 48951 48907 48992 49017
spec 48869 48901 48870
subst 48905 48946 48907 49018 49019
subst 48905 48907 48742 48943 49020
* 28996 48586
* 29016 48577
= 49023 47477
= 48577 1
* 29016 5
* 10267 17
= 49027 1
+ 270 163
+ 10769 161
= 49030 1
+ 5 163
+ 17 161
= 49033 25
refl 49032
law 49035
subst 49034 163 36771 37809 49036
+ 1 161
= 49030 49038
refl 49029
law 49040
subst 49039 270 5 10775 49041
subst 49031 49032 48901 49037 49042
spec 47497 5 47498
subst 49028 49029 48901 49043 49044
= 48577 10787
refl 48586
law 49047
subst 49046 311 29016 46996 49048
subst 49025 49026 48901 49045 49049
refl 49022
law 49051
subst 49024 48586 48901 49050 49052
* 1 48577
= 48729 49054
refl 48723
law 49056
subst 49055 183 28996 48887 49057
subst 48731 49022 48902 49053 49058
subst 48731 48902 48742 49021 49059
subst 48731 48742 48733 48900 49060
subst 48731 48733 31895 48739 49061
subst 48730 48723 31895 49062 49057
* 44779 1
= 49064 48604
= 1 48726
= 48726 1
* 313 311
* 49068 31895
* 320 292
* 49070 44779
* 1 44779
= 49071 49072
spec 38803 311 38804
refl 49069
law 49075
subst 49073 49068 31895 49074 49076
= 1 49071
* 49070 1
* 320 602
= 49079 49080
spec 38826 311 38827
spec 49081 31895 49082
subst 49078 49069 48724 49083 49076
subst 49067 49069 48546 49077 49084
refl 48724
law 49086
subst 49066 48724 48546 49085 49087
refl 48547
law 49089
subst 49065 48546 48724 49088 49090
subst 48728 31895 48723 49063 49091
* 48577 1
* 43822 49093
* 48729 1295
= 49094 49095
* 43868 59
* 599 2390
= 49097 49098
all 49099
* 32320 59
* 2582 70
= 49101 49102
all 49103
all 49104
spec 816 183 3618
spec 49105 313 49106
spec 49100 48586 49107
spec 49096 48587 49108
subst 48722 48725 48547 49092 49109
refl 48608
law 49111
subst 48721 48608 48547 49110 49112
refl 48602
law 49114
subst 48720 48547 48608 49113 49115
subst 48607 48610 48593 48718 49116
+ 48599 1
= 48600 49118
refl 48598
law 49120
subst 49119 48545 48548 3618 49121
subst 48601 48602 48593 49117 49122
+ 48579 1
* 44780 49124
+ 48599 48696
= 49125 49126
* 296 8
+ 48568 48702
= 49128 49129
all 49130
spec 74 31896 3618
spec 49131 48588 49132
spec 49127 1 49133
subst 48596 48598 48593 49123 49134
mp 48594 48595 49135
intro 49136
mp 48585 48590 49137
intro 49138
mp 48576 3618 49139
intro 49140
gen 49141
mp 48551 48567 49142
intro 49143
dne 49144
mp 48544 3618 49145
intro 49146
gen 49147
mp 48445 48535 49148
intro 49149
dne 49150
mp 48442 3618 49151
intro 49152
gen 49153
mp 516 3618 49154
intro 49155
dne 49156
intro 49157
intro 49158
intro 49159
intro 49160
gen 49161
gen 49162
gen 49163
gen 49164
mp 858 48432 49165
intro 49166
* 618 69
= 49168 1
* 127 83
* 127 69
* 142 49171
= 49172 1
* 127 46934
* 161 163
= 1 49175
spec 37815 70 37821
refl 812
law 49178
subst 49176 812 49174 49177 49179
= 49172 537
= 49171 1
* 17 163
= 1 49183
= 49183 1
= 49183 70
refl 46934
law 49187
subst 49186 70 10787 36812 49188
subst 49185 48375 48242 48396 49189
subst 49184 46934 48242 49190 49188
* 17 64
= 48771 1
* 1 69
= 48780 59
refl 49194
law 49196
subst 49195 69 36890 36902 49197
* 10787 5
spec 36834 5 36835
* 70 5
= 48788 10787
refl 49201
law 49203
subst 49202 70 10787 36812 49204
= 1 48788
spec 36846 5 36852
subst 49206 49201 49192 49207 49204
subst 49193 49201 49199 49205 49208
subst 49193 49199 49194 49200 49209
subst 49193 49194 48242 49198 49210
= 49171 489
refl 83
law 49213
subst 49212 59 64 47990 49214
subst 49182 49192 48242 49211 49215
subst 49182 48242 46934 49191 49216
refl 49170
law 49218
subst 49181 83 46934 49217 49219
subst 49173 49174 812 49180 49220
spec 47322 59 47323
subst 49169 49170 812 49221 49222
gen 49223
gen 49224
gen 49225
gen 49226
mp 817 49167 49227
intro 49228
spec 251 1 3618
mp 250 49230 3618
* 183 1
* 17 1939
s 49233
= 49232 49234
imp 49235 89
all 49236
imp 49237 89
s 59
* 6 49239
= 49240 804
spec 49236 49239 3618
s 64
* 208 49243
* 1 2801
s 49245
= 49244 49246
subst 508 5 208 3618 7471
* 6 5
s 49249
* 43105 49250
= 49251 1
+ 2801 49245
+ 2801 49253
+ 2801 49254
+ 1 49255
+ 1 49256
+ 1 49257
+ 51 49258
+ 51 49259
* 208 208
* 208 49261
s 49262
* 6 6
* 6 49264
s 49265
= 1 49266
= 49266 1
+ 49259 51
+ 802 803
+ 802 49270
+ 802 49271
+ 5 49272
+ 5 49273
+ 5 49274
+ 51 49275
+ 49276 51
= 49277 1
+ 49258 51
+ 51 49279
+ 49275 51
+ 51 49281
= 49282 246
= 49281 1
+ 51 49257
+ 1 49285
spec 47433 49257 47435
+ 49257 51
+ 1 49288
+ 49274 51
+ 5 49290
= 49291 8
= 49290 1
+ 51 49256
+ 1 49294
spec 47433 49256 47435
+ 49256 51
+ 1 49297
+ 49273 51
+ 5 49299
= 49300 8
= 49299 1
+ 51 49255
+ 1 49303
spec 47433 49255 47435
+ 49255 51
+ 1 49306
+ 49272 51
+ 5 49308
= 49309 8
= 49308 1
+ 51 49254
+ 2801 49312
+ 802 246
+ 802 1
+ 51 49315
= 49314 49316
+ 1939 8
+ 5 30576
= 49318 49319
all 49320
spec 34 2801 3618
spec 49321 51 49322
spec 49317 49254 49323
+ 49254 51
+ 2801 49325
+ 49271 51
+ 802 49327
= 49328 49315
= 49327 1
+ 51 49253
+ 2801 49331
spec 49317 49253 49323
+ 49253 51
+ 2801 49334
+ 49270 51
+ 802 49336
= 49337 49315
= 49336 1
+ 51 49245
+ 2801 49340
spec 49317 49245 49323
+ 49245 51
+ 2801 49343
+ 803 51
+ 802 49345
= 49346 49315
+ 803 1
+ 1 803
= 49348 49349
spec 15 49245 3618
spec 49350 51 49351
refl 49344
law 49353
subst 49347 49343 49340 49352 49354
+ 49270 1
+ 802 49348
= 49356 49357
+ 1939 5
+ 49359 1
= 49360 49318
all 49361
spec 23 2801 3618
spec 49362 49245 49363
spec 49358 51 49364
subst 49339 49344 49341 49355 49365
subst 49339 49341 49331 49342 49366
refl 49335
law 49368
subst 49338 49334 49331 49367 49369
+ 49271 1
+ 802 49356
= 49371 49372
spec 49362 49253 49363
spec 49373 51 49374
subst 49330 49335 49332 49370 49375
subst 49330 49332 49312 49333 49376
refl 49326
law 49378
subst 49329 49325 49312 49377 49379
+ 49272 1
+ 802 49371
= 49381 49382
spec 49362 49254 49363
spec 49383 51 49384
subst 49311 49326 49313 49380 49385
subst 49311 49313 49303 49324 49386
refl 49307
law 49388
subst 49310 49306 49303 49387 49389
+ 49273 1
+ 5 49381
= 49391 49392
spec 22 49255 46053
spec 49393 51 49394
subst 49302 49307 49304 49390 49395
subst 49302 49304 49294 49305 49396
refl 49298
law 49398
subst 49301 49297 49294 49397 49399
+ 49274 1
+ 5 49391
= 49401 49402
spec 22 49256 46053
spec 49403 51 49404
subst 49293 49298 49295 49400 49405
subst 49293 49295 49285 49296 49406
refl 49289
law 49408
subst 49292 49288 49285 49407 49409
+ 49275 1
+ 5 49401
= 49411 49412
spec 22 49257 46053
spec 49413 51 49414
subst 49284 49289 49286 49410 49415
subst 49284 49286 49259 49287 49416
refl 49280
law 49418
subst 49283 49279 49259 49417 49419
+ 49276 1
+ 51 49411
= 49421 49422
spec 7038 49258 7039
spec 49423 51 49424
subst 49278 49280 49260 49420 49425
s 49259
= 1 49277
+ 49259 0
s 49429
+ 49276 0
s 49431
= 49432 208
add0 49259
law 49434
refl 49430
law 49436
subst 49433 49429 49259 49435 49437
addS 49259 0
law 49439
subst 49278 49430 49427 49438 49440
refl 49269
law 49442
subst 49428 49269 49427 49441 49443
= 49266 208
= 49265 1
+ 1 2801
+ 1 49447
+ 51 49448
* 246 49449
+ 5 802
+ 5 49451
+ 51 49452
* 6933 49453
= 49454 1
+ 1 49254
+ 49449 49456
+ 5 49271
+ 49453 49458
= 49459 1
+ 49448 49456
+ 51 49461
+ 49452 49458
+ 51 49463
= 49464 246
= 49463 1
+ 49447 49456
+ 1 49467
+ 49451 49458
+ 5 49469
= 49470 8
= 49469 1
+ 2801 49456
+ 1 49473
+ 802 49458
+ 5 49475
= 49476 8
+ 802 8
+ 5 49315
= 49478 49479
spec 49321 1 49322
spec 49480 49254 49481
refl 49474
law 49483
subst 49477 49473 49256 49482 49484
+ 49451 1
= 49486 49479
spec 22 2801 46053
spec 49487 49456 49488
subst 49472 49474 49257 49485 49489
refl 49468
law 49491
subst 49471 49467 49257 49490 49492
+ 49452 1
+ 5 49486
= 49494 49495
spec 22 49447 46053
spec 49496 49456 49497
subst 49466 49468 49258 49493 49498
refl 49462
law 49500
subst 49465 49461 49258 49499 49501
+ 49453 1
+ 51 49494
= 49503 49504
spec 7038 49448 7039
spec 49505 49456 49506
subst 49460 49462 49259 49502 49507
* 51 49449
* 1 49449
+ 49509 49510
* 51 49453
* 5 49453
+ 49512 49513
= 49514 1
+ 49449 49510
+ 49453 49513
= 49517 49503
= 49513 1
* 1 49448
+ 52 49520
* 5 49452
+ 10731 49522
= 49523 1
+ 1 49520
+ 5 49522
= 49526 8
= 49522 1
* 1 49447
+ 2801 49529
* 5 49451
+ 802 49531
= 49532 49315
* 5 8
+ 802 59
= 49534 49535
spec 73 1 46145
spec 49536 2801 49537
refl 49530
law 49539
subst 49533 49529 49253 49538 49540
spec 49536 49447 49537
subst 49528 49530 49254 49541 49542
refl 49525
law 49544
subst 49527 49520 49254 49543 49545
+ 1 49522
= 49523 49547
refl 49521
law 49549
subst 49548 52 1 23991 49550
subst 49524 49525 49456 49546 49551
spec 46159 49448 46160
subst 49519 49521 49456 49552 49553
refl 49516
law 49555
subst 49518 49510 49456 49554 49556
+ 1 49513
= 49514 49558
= 49512 1
* 51 49448
+ 13064 49561
* 51 49452
+ 13064 49563
= 49564 1
+ 51 49561
+ 51 49563
= 49567 246
= 49563 1
* 51 49447
+ 55 49570
* 51 49451
+ 270 49572
= 49573 1
+ 1 49570
+ 5 49572
= 49576 8
= 49572 1
* 51 2801
+ 55 49579
* 51 802
+ 270 49581
= 49582 1
+ 1 49579
+ 5 49581
= 49585 8
spec 56 2801 3618
refl 49584
law 49588
subst 49586 49579 2801 49587 49589
+ 1 49581
= 49582 49591
refl 49580
law 49593
subst 49592 55 1 46575 49594
subst 49583 49584 49447 49590 49595
spec 13085 1 13086
spec 13084 2801 49597
subst 49578 49580 49447 49596 49598
refl 49575
law 49600
subst 49577 49570 49447 49599 49601
+ 1 49572
= 49573 49603
refl 49571
law 49605
subst 49604 55 1 46575 49606
subst 49574 49575 49448 49602 49607
spec 13084 49447 49597
subst 49569 49571 49448 49608 49609
refl 49566
law 49611
subst 49568 49561 49448 49610 49612
+ 1 49563
= 49564 49614
refl 49562
law 49616
subst 49615 13064 51 13069 49617
subst 49565 49566 49449 49613 49618
spec 13081 49448 13087
subst 49560 49562 49449 49619 49620
refl 49511
law 49622
subst 49559 49509 49449 49621 49623
subst 49515 49516 49457 49557 49624
spec 6937 1 6938
spec 6936 49449 49626
subst 49455 49511 49457 49625 49627
subst 49455 49457 49259 49508 49628
* 246 49261
* 6933 49264
= 49631 6934
= 49264 1
* 246 246
* 6933 6933
= 49635 1
+ 246 49447
spec 7037 49447 48501
* 1 246
+ 13079 49639
* 51 6933
* 5 6933
+ 49641 49642
= 49643 1
+ 246 49639
+ 6933 49642
= 49646 7035
= 49642 1
+ 52 2801
+ 10731 802
+ 1 802
= 49650 49651
refl 49649
law 49653
subst 49652 52 1 23991 49654
spec 46159 1 46160
subst 49648 49649 49447 49655 49656
refl 49645
law 49658
subst 49647 49639 49447 49657 49659
+ 1 49642
= 49643 49661
= 49641 1
+ 13064 270
= 49664 1
+ 51 55
+ 51 270
= 49667 246
refl 49666
law 49669
subst 49668 55 1 46575 49670
+ 1 270
= 49664 49672
refl 13080
law 49674
subst 49673 13064 51 13069 49675
subst 49665 49666 246 49671 49676
spec 13081 1 13087
subst 49663 13080 246 49677 49678
refl 49640
law 49680
subst 49662 13079 246 49679 49681
subst 49644 49645 49637 49660 49682
spec 6936 246 49626
subst 49636 49640 49637 49683 49684
subst 49636 49637 49449 49638 49685
* 246 208
* 6933 6
= 49688 6934
refl 49687
law 49690
subst 49689 208 246 48524 49691
* 1 6
= 49264 49693
refl 49261
law 49695
subst 49694 208 246 48524 49696
subst 49633 49687 49634 49692 49697
subst 49633 49634 49449 49686 49698
refl 49630
law 49700
subst 49632 49261 49449 49699 49701
* 1 49264
= 49265 49703
refl 49262
law 49705
subst 49704 208 246 48524 49706
subst 49446 49630 49450 49702 49707
subst 49446 49450 49259 49629 49708
refl 49263
law 49710
subst 49445 49262 49259 49709 49711
subst 49268 49427 49269 49444 49712
subst 49268 49269 49260 49426 49713
subst 49267 49263 49260 49714 49711
+ 51 49447
* 7033 49716
+ 51 6933
+ 51 49451
* 49718 49719
= 49720 1
+ 1 49456
+ 51 49722
+ 49716 49723
+ 5 49458
+ 51 49725
+ 49719 49726
= 49727 1
+ 49447 49723
+ 51 49729
+ 49451 49726
+ 51 49731
= 49732 246
= 49731 1
+ 2801 49723
+ 1 49735
+ 802 49726
+ 5 49737
= 49738 8
= 49737 1
+ 2801 49722
+ 51 49741
+ 802 49725
+ 51 49743
= 49744 246
= 49743 1
spec 49480 49456 49481
subst 49746 49474 49257 49485 49747
refl 49742
law 49749
subst 49745 49741 49257 49748 49750
spec 49317 49722 49323
subst 49740 49742 49285 49751 49752
refl 49736
law 49754
subst 49739 49735 49285 49753 49755
spec 49487 49723 49488
subst 49734 49736 49286 49756 49757
subst 49734 49286 49259 49287 49758
refl 49730
law 49760
subst 49733 49729 49259 49759 49761
+ 49719 1
+ 51 49486
= 49763 49764
spec 7038 49447 7039
spec 49765 49723 49766
subst 49728 49730 49260 49762 49767
* 51 49716
* 246 49716
+ 49769 49770
* 51 49719
* 6933 49719
+ 49772 49773
= 49774 1
+ 49716 49770
+ 49719 49773
= 49777 49763
= 49773 1
+ 1 49253
+ 49716 49780
+ 5 49270
+ 49719 49782
= 49783 1
+ 49447 49780
+ 51 49785
+ 49451 49782
+ 51 49787
= 49788 246
= 49787 1
+ 2801 49780
+ 1 49791
+ 802 49782
+ 5 49793
= 49794 8
spec 49480 49253 49481
refl 49792
law 49797
subst 49795 49791 49456 49796 49798
spec 49487 49780 49488
subst 49790 49792 49722 49799 49800
refl 49786
law 49802
subst 49789 49785 49722 49801 49803
spec 49765 49780 49766
subst 49784 49786 49723 49804 49805
* 1 49716
+ 49769 49807
* 5 49719
+ 49772 49809
= 49810 1
+ 49716 49807
+ 49719 49809
= 49813 49763
= 49809 1
+ 52 49529
+ 10731 49531
= 49817 1
+ 1 49529
+ 5 49531
= 49820 8
refl 49819
law 49822
subst 49821 49529 49253 49538 49823
+ 1 49531
= 49817 49825
refl 49816
law 49827
subst 49826 52 1 23991 49828
subst 49818 49819 49780 49824 49829
spec 46159 49447 46160
subst 49815 49816 49780 49830 49831
refl 49812
law 49833
subst 49814 49807 49780 49832 49834
+ 1 49809
= 49810 49836
= 49772 1
+ 13064 49570
+ 13064 49572
= 49840 1
+ 51 49570
+ 51 49572
= 49843 246
refl 49842
law 49845
subst 49844 49570 49447 49599 49846
= 49840 49603
refl 49839
law 49849
subst 49848 13064 51 13069 49850
subst 49841 49842 49716 49847 49851
spec 13081 49447 13087
subst 49838 49839 49716 49852 49853
refl 49808
law 49855
subst 49837 49769 49716 49854 49856
subst 49811 49812 49781 49835 49857
spec 6936 49716 49626
subst 49779 49808 49781 49858 49859
subst 49779 49781 49723 49806 49860
refl 49776
law 49862
subst 49778 49770 49723 49861 49863
+ 1 49773
= 49774 49865
refl 49771
law 49867
subst 49866 49769 49716 49854 49868
subst 49775 49776 49724 49864 49869
* 49718 1
+ 55 6934
= 49871 49872
spec 6937 246 6938
spec 49873 49716 49874
subst 49721 49771 49724 49870 49875
subst 49721 49724 49260 49768 49876
* 208 1
s 49878
* 7033 49879
* 49718 49250
= 49881 49871
= 49250 1
+ 49447 51
+ 49451 51
= 49885 1
+ 51 2801
+ 1 49887
spec 47433 2801 47435
+ 2801 51
+ 1 49890
+ 802 51
+ 5 49892
= 49893 8
= 49315 49651
spec 15 2801 3618
spec 49895 51 49896
refl 49891
law 49898
subst 49894 49890 49887 49897 49899
spec 49487 51 49488
subst 49886 49891 49888 49900 49901
subst 49886 49888 49716 49889 49902
s 49447
= 1 49885
+ 49447 0
s 49906
+ 49451 0
s 49908
= 49909 208
add0 49447
law 49911
refl 49907
law 49913
subst 49910 49906 49447 49912 49914
addS 49447 0
law 49916
subst 49886 49907 49904 49915 49917
refl 49884
law 49919
subst 49905 49884 49904 49918 49920
= 49250 208
= 49249 1
* 246 1
* 6933 5
= 49925 1
+ 55 2801
+ 270 802
= 49928 49651
refl 49927
law 49930
subst 49929 55 1 46575 49931
spec 6936 1 49626
subst 49926 49927 49447 49932 49933
= 49249 64
refl 49878
law 49936
subst 49935 208 246 48524 49937
subst 49923 49924 49447 49934 49938
refl 49879
law 49940
subst 49922 49878 49447 49939 49941
subst 49883 49904 49884 49921 49942
subst 49883 49884 49716 49903 49943
refl 49880
law 49945
subst 49882 49879 49716 49944 49946
* 1 49250
= 49251 49948
s 208
= 43105 1
+ 246 51
+ 6933 51
= 49953 1
+ 51 48505
+ 51 48478
= 49956 246
refl 49955
law 49958
subst 49957 48505 246 48507 49959
spec 7037 51 48501
subst 49954 49955 7033 49960 49961
s 246
= 1 49953
+ 246 0
s 49965
+ 6933 0
s 49967
= 49968 208
add0 246
law 49970
refl 49966
law 49972
subst 49969 49965 246 49971 49973
addS 246 0
law 49975
subst 49954 49966 49963 49974 49976
refl 49952
law 49978
subst 49964 49952 49963 49977 49979
= 43105 208
refl 49950
law 49982
subst 49981 208 246 48524 49983
subst 49951 49963 49952 49980 49984
subst 49951 49952 7033 49962 49985
* 49950 49879
refl 49987
law 49988
subst 49949 49950 7033 49986 49989
subst 49252 49880 49717 49947 49990
subst 49252 49717 49260 49877 49991
subst 49252 49260 49263 49715 49992
subst 49247 208 5 49248 49993
mp 49241 49242 49994
intro 49995
mp 49238 3618 49996
intro 49997
gen 49998
mp 211 49231 49999
intro 50000
dne 50001
intro 50002
gen 50003
mp 810 49229 50004
intro 50005
imp 781 89
all 50007
= 45102 17
imp 50009 89
all 50010
imp 50011 89
imp 50012 89
imp 1034 50013
imp 50014 89
imp 50015 89
all 50016
imp 50017 89
* 208 5
spec 462 50019 3618
spec 50018 17 50020
imp 1042 89
all 50022
imp 50023 89
spec 50022 1 3618
imp 45109 1042
* 838 1
+ 50027 5
= 50028 313
imp 50029 89
all 50030
imp 50031 89
imp 50032 89
imp 31832 50033
imp 50034 89
imp 50035 31841
all 50036
= 774 320
imp 50038 89
all 50039
imp 50040 89
imp 50041 89
imp 772 50042
imp 50043 89
imp 50044 31766
all 50045
all 50046
spec 794 127 3618
spec 50047 17 50048
spec 50037 5 50049
spec 50026 1 50050
mp 781 50051 3618
mp 790 50025 50052
intro 50053
mp 50024 3618 50054
intro 50055
gen 50056
mp 50008 50021 50057
intro 50058
dne 50059
gen 50060
gen 50061
gen 50062
mp 801 50006 50063
intro 50064
mp 780 3618 45248
intro 50066
dne 50067
mp 772 3618 50068
mp 778 3618 3618
intro 50070
intro 50071
mp 780 3618 50072
intro 50073
dne 50074
spec 917 1 3618
= 1 45261
subst 50077 774 142 3618 45269
subst 17069 774 783 45270 50078
mp 784 50076 50079
intro 50080
mp 919 3618 50081
intro 50082
gen 50083
mp 777 50075 50084
intro 50085
dne 50086
mp 787 50069 50087
intro 50088
intro 50089
gen 50090
gen 50091
gen 50092
gen 50093
mp 795 50065 50094
intro 50095
= 8 311
imp 50097 89
all 50098
imp 50099 89
imp 50100 752
imp 250 50101
all 50102
imp 50103 756
imp 50104 89
imp 50105 89
imp 250 50106
imp 50107 89
imp 50108 89
all 50109
imp 50110 89
imp 764 50111
all 50112
imp 1519 752
imp 250 50114
all 50115
imp 50116 215
imp 50117 89
imp 50118 89
imp 250 50119
imp 50120 89
imp 50121 89
all 50122
imp 50123 89
ind 764
= 59 183
imp 50126 89
all 50127
imp 50128 89
imp 1519 50129
imp 250 50130
all 50131
imp 117 89
imp 50132 50133
imp 50134 89
imp 50135 89
imp 444 50136
imp 50137 89
spec 50122 208 3618
mp 444 3618 48447
= 246 0
imp 50141 89
all 50142
imp 50143 89
spec 196 0 3618
spec 3637 1 3638
spec 3636 0 50146
mp 250 50147 3618
mp 1519 50148 3618
mp 50144 50145 50149
intro 50150
dne 50151
intro 50152
intro 50153
gen 50154
mp 50132 3618 50155
mp 117 50156 45084
intro 50157
mp 50135 50140 50158
intro 50159
mp 50138 50139 50160
intro 50161
mp 50124 50125 50162
= 8 292
imp 50164 89
all 50165
imp 50166 89
imp 50167 752
imp 250 50168
all 50169
imp 1053 89
imp 50170 50171
imp 50172 89
imp 50173 89
imp 250 50174
imp 50175 89
imp 50176 89
all 50177
imp 50178 89
* 5 183
= 246 50180
imp 50181 89
all 50182
imp 50183 89
* 17 311
= 59 50185
imp 50186 89
all 50187
imp 50188 89
imp 50100 50189
imp 250 50190
all 50191
= 128 50180
imp 50193 89
all 50194
imp 50195 89
imp 50196 89
imp 50192 50197
imp 50198 89
imp 50199 89
imp 50184 50200
imp 50201 89
spec 50177 49693 3618
= 246 183
imp 50204 89
all 50205
imp 50206 89
spec 721 1 3618
spec 720 6 50208
mp 250 50209 3618
spec 444 5 3618
mp 50207 50210 50211
mp 50184 3618 50212
= 1 183
imp 50214 89
= 70 163
imp 50216 89
all 50217
imp 50218 89
imp 39485 50219
spec 732 5 37423
spec 50220 183 50221
imp 825 873
imp 250 50223
spec 50224 1 3618
mp 250 50225 3618
spec 735 17 38129
spec 224 183 47783
mp 50100 50228 3618
mp 50215 50229 3618
mp 449 50227 50230
mp 748 50226 50231
mp 752 50222 50232
mp 50189 3618 50233
intro 50234
= 64 50180
spec 50187 5 3618
= 10787 50185
subst 12398 1 183 3618 5111
* 1 311
= 450 50240
spec 66 183 3618
spec 50241 5 50242
subst 50238 183 1 50239 50243
mp 50236 50237 50244
intro 50245
mp 50189 3618 50246
intro 50247
mp 50215 50235 50248
intro 50249
dne 50250
intro 50251
intro 50252
gen 50253
mp 50192 3618 50254
= 8 50180
imp 50256 89
all 50257
imp 50258 89
spec 40692 1 40693
spec 39702 49693 50260
mp 136 50261 3618
spec 743 1 3618
spec 742 6 50263
mp 50207 50264 50211
mp 50259 50262 50265
mp 50196 50255 50266
intro 50267
mp 50199 50213 50268
intro 50269
mp 50202 50203 50270
intro 50271
intro 50272
mp 136 3618 3618
intro 50274
intro 50275
mp 757 3618 50276
intro 50277
dne 50278
mp 136 50273 50279
intro 50280
mp 755 3618 3618
intro 50282
intro 50283
mp 757 3618 50284
intro 50285
dne 50286
mp 755 50281 50287
intro 50288
mp 758 3618 3618
intro 50290
intro 50291
mp 760 3618 50292
intro 50293
dne 50294
mp 758 50289 50295
intro 50296
mp 760 3618 44484
intro 50298
dne 50299
mp 250 50297 50300
intro 50301
mp 761 50302 3618
mp 50179 3618 50303
intro 50304
gen 50305
mp 763 3618 50306
intro 50307
dne 50308
intro 50309
gen 50310
mp 50113 50163 50311
gen 50312
mp 766 50096 50313
intro 50314
+ 3027 1
= 50316 69
imp 50317 89
all 50318
imp 50319 89
= 25 3027
imp 50321 89
all 50322
imp 50323 89
= 128 3014
imp 50325 89
all 50326
imp 50327 89
+ 3014 1
= 50329 5
imp 50330 89
all 50331
imp 50332 89
imp 50333 136
imp 50328 50334
spec 39703 10731 39704
spec 50335 59 50336
= 5 10731
imp 634 136
spec 125 5 3618
spec 50339 10731 50340
= 1 3027
refl 10731
law 50343
subst 50342 10731 5 10738 50344
mp 50338 50341 50345
mp 50324 50337 50346
= 50329 163
imp 50348 89
all 50349
imp 50350 89
imp 250 50351
imp 38021 50352
= 162 535
imp 50354 89
all 50355
imp 50356 89
imp 123 50357
imp 39757 50358
all 50359
= 10401 127
imp 50361 89
all 50362
imp 50363 89
= 40485 163
imp 50365 89
all 50366
imp 50367 89
imp 123 50368
imp 50364 50369
all 50370
all 50371
spec 172 5 3618
spec 50372 5 50373
spec 50360 51 50374
spec 50353 1 50375
mp 38017 50376 38043
mp 250 50377 3618
mp 50320 50347 50378
intro 50379
gen 50380
gen 50381
mp 744 50315 50382
intro 50383
+ 7533 1
= 50385 48478
imp 50386 89
all 50387
imp 50388 89
= 31162 18
imp 50390 89
all 50391
imp 50392 89
imp 50393 39700
all 50394
spec 181 5 3618
spec 50395 1 50396
spec 179 51 50397
= 184 48478
imp 50399 89
all 50400
imp 50401 89
= 50385 183
imp 50403 89
all 50404
imp 50405 89
+ 30667 1
= 50407 311
imp 50408 89
all 50409
imp 50410 89
= 50407 5
imp 50412 89
all 50413
imp 50414 89
imp 31970 50415
imp 50411 50416
+ 10400 1
= 50418 17
imp 50419 89
all 50420
imp 50421 89
= 50418 5
imp 50423 89
all 50424
imp 50425 89
imp 123 50426
imp 50422 50427
all 50428
spec 140 48478 3618
spec 50429 6 50430
spec 50417 48505 50431
= 48478 6
imp 48481 50415
spec 125 48478 3618
spec 50434 6 50435
refl 6
law 50437
subst 50214 6 6933 48494 50438
subst 48481 6933 6 50439 48479
mp 50433 50436 50440
mp 50406 50432 50441
= 7 48478
imp 50443 89
all 50444
imp 50445 89
= 312 183
imp 50447 89
all 50448
imp 50449 89
imp 201 31970
imp 50450 50451
spec 31983 208 31984
spec 50452 48505 50453
mp 188 50454 3618
= 208 48505
imp 48504 201
spec 125 208 3618
spec 50457 48505 50458
subst 48508 48505 246 48507 48522
subst 48504 246 48505 50460 48524
mp 50456 50459 50461
mp 50446 50455 50462
mp 50402 50442 50463
mp 50389 50398 50464
intro 50465
gen 50466
gen 50467
mp 737 50384 50468
intro 50469
= 537 564
imp 50471 89
all 50472
imp 50473 89
* 127 64
= 50475 69
spec 50472 64 3618
* 142 36890
= 50478 1
* 489 5
* 535 17
= 50481 10787
refl 50480
law 50483
subst 50482 489 17 3618 50484
= 1 50481
spec 36849 5 37911
subst 50486 50480 50475 50487 50484
subst 50479 50480 69 50485 50488
mp 50476 50477 50489
intro 50490
mp 50474 3618 50491
intro 50492
gen 50493
mp 725 3618 50494
intro 50495
dne 50496
intro 50497
gen 50498
gen 50499
gen 50500
mp 734 50470 50501
intro 50502
+ 13064 1
= 50504 69
imp 50505 89
all 50506
imp 50507 89
= 246 13064
imp 50509 89
all 50510
imp 50511 89
= 50504 5
imp 50513 89
all 50514
imp 50515 89
imp 50516 250
imp 50512 50517
spec 3637 13064 3638
spec 50518 59 50519
= 51 13064
imp 37263 250
spec 125 51 3618
spec 50522 13064 50523
= 1 13064
subst 50525 13064 51 13069 24093
mp 50521 50524 50526
mp 50512 50520 50527
= 50504 163
imp 50529 89
all 50530
imp 50531 89
imp 250 50532
imp 488 50533
= 45679 535
imp 50535 89
all 50536
imp 50537 89
imp 123 50538
imp 821 50539
all 50540
spec 45694 5 45695
spec 50541 51 50542
spec 50534 1 50543
mp 513 50544 3618
mp 250 50545 3618
mp 50508 50528 50546
intro 50547
intro 50548
gen 50549
gen 50550
mp 722 50503 50551
intro 50552
* 374 5
+ 2230 50554
= 1 50555
imp 1716 50556
= 2895 2220
imp 50558 89
all 50559
imp 50560 89
imp 50561 89
imp 563 50562
imp 50563 89
imp 821 50564
imp 50565 89
imp 50557 50566
imp 50567 89
imp 50568 89
all 50569
= 1 2220
imp 507 50571
= 518 18861
imp 50573 89
all 50574
imp 50575 89
imp 50576 89
imp 517 50577
imp 50578 89
imp 513 50579
imp 50580 89
imp 50572 50581
imp 50582 89
imp 50583 89
all 50584
imp 50585 89
* 374 1
+ 10723 50587
spec 533 50588 3618
spec 50586 17 50589
= 24776 1296
imp 50591 89
all 50592
imp 50593 89
imp 50594 89
all 50595
imp 50596 89
imp 29161 89
imp 50597 50598
imp 50599 89
imp 50600 89
imp 1292 50601
imp 50602 89
imp 50603 89
all 50604
imp 50605 89
imp 50606 89
all 50607
imp 50608 89
= 1 2231
imp 2800 50610
= 30835 18870
imp 50612 89
all 50613
imp 50614 89
imp 50615 89
imp 627 50616
imp 50617 89
imp 2808 50618
imp 50619 89
imp 50611 50620
imp 50621 89
imp 50622 89
all 50623
= 1 18870
imp 507 50625
= 518 390
imp 50627 89
all 50628
imp 50629 89
imp 50630 89
imp 517 50631
imp 50632 89
imp 513 50633
imp 50634 89
imp 50626 50635
imp 50636 89
imp 50637 89
all 50638
imp 50639 89
+ 17 10723
spec 533 50641 3618
spec 50640 127 50642
imp 2431 89
imp 2384 50644
imp 50645 89
imp 50646 89
all 50647
imp 50648 89
imp 50649 89
all 50650
imp 50651 89
imp 1896 1290
imp 50653 89
= 24776 2233
imp 50655 89
all 50656
imp 50657 89
imp 50658 89
all 50659
imp 50660 89
imp 50661 50598
imp 50662 89
imp 50663 89
imp 50654 50664
imp 50665 89
imp 50666 89
all 50667
imp 50668 89
spec 50650 5 3618
spec 50667 1 3618
= 2809 18861
imp 50672 89
all 50673
imp 50674 89
imp 50675 89
imp 675 50676
= 5 2220
imp 2800 50678
imp 50677 89
imp 2808 50680
imp 50681 89
imp 50679 50682
mp 50681 3618 3618
intro 50684
intro 50685
mp 50683 3618 50686
intro 50687
dne 50688
mp 2808 50689 3618
mp 675 3618 3618
intro 50691
intro 50692
mp 50677 50690 50693
intro 50694
dne 50695
mp 675 3618 50696
mp 50619 3618 3618
intro 50698
intro 50699
mp 50621 3618 50700
intro 50701
dne 50702
mp 2808 50703 3618
mp 627 3618 3618
intro 50705
intro 50706
mp 50617 50704 50707
intro 50708
dne 50709
mp 627 50697 50710
intro 50711
mp 678 3618 50712
= 24784 2233
imp 50714 89
all 50715
imp 50716 89
imp 50717 89
all 50718
imp 50719 89
imp 24696 50720
spec 24801 5 24802
spec 50721 2220 50722
imp 50683 89
= 1 18861
imp 1885 50725
+ 681 5
= 50727 376
imp 50728 89
all 50729
imp 50730 89
imp 50731 89
imp 1289 50732
imp 50733 89
imp 1892 50734
imp 50735 89
imp 50726 50736
imp 50737 89
imp 50738 24791
= 1 376
imp 507 50740
= 518 18838
imp 50742 89
all 50743
imp 50744 89
imp 50745 89
imp 517 50746
imp 50747 89
imp 513 50748
imp 50749 89
imp 50741 50750
imp 50751 89
+ 2387 489
= 659 50753
imp 50754 89
all 50755
imp 50756 89
imp 50757 89
all 50758
imp 50759 89
imp 50752 50760
all 50761
spec 670 2220 3618
spec 50762 142 50763
spec 50739 5 50764
mp 50724 50765 3618
mp 24681 50723 50766
mp 689 3618 50767
+ 390 681
= 30709 50769
imp 50770 89
all 50771
imp 50772 89
imp 50773 89
all 50774
imp 50775 89
= 24784 1296
imp 50777 89
all 50778
imp 50779 89
imp 50780 89
all 50781
imp 50782 89
imp 30472 50783
spec 24801 1 24802
spec 50784 2231 50785
imp 1885 50625
= 50727 390
imp 50788 89
all 50789
imp 50790 89
imp 50791 89
imp 1289 50792
imp 50793 89
imp 1892 50794
imp 50795 89
imp 50787 50796
imp 50797 89
+ 18847 1295
= 24784 50799
imp 50800 89
all 50801
imp 50802 89
imp 50803 89
all 50804
imp 50805 89
imp 50798 50806
= 1 390
imp 507 50808
= 518 18847
imp 50810 89
all 50811
imp 50812 89
imp 50813 89
imp 517 50814
imp 50815 89
imp 513 50816
imp 50817 89
imp 50809 50818
imp 50819 89
+ 2400 489
= 659 50821
imp 50822 89
all 50823
imp 50824 89
imp 50825 89
all 50826
imp 50827 89
imp 50820 50828
all 50829
spec 670 2231 3618
spec 50830 142 50831
spec 50807 1 50832
mp 50622 50833 3618
mp 50776 50786 50834
mp 698 50768 50835
intro 50836
mp 701 50713 50837
intro 50838
mp 704 50671 50839
intro 50840
mp 50669 50670 50841
intro 50842
mp 50652 3618 50843
intro 50844
gen 50845
mp 50624 50643 50846
intro 50847
dne 50848
mp 50609 3618 50849
intro 50850
gen 50851
mp 50570 50590 50852
intro 50853
dne 50854
intro 50855
gen 50856
gen 50857
gen 50858
mp 714 50553 50859
intro 50860
imp 482 206
= 40671 142
imp 50863 89
imp 563 50864
imp 50865 89
imp 50866 89
all 50867
imp 50868 89
imp 488 50869
imp 50870 89
imp 50862 50871
imp 50872 89
imp 50873 89
all 50874
= 468 285
imp 50876 89
imp 467 50877
imp 50878 89
imp 50879 89
all 50880
imp 50881 89
imp 513 50882
imp 50883 89
imp 582 50884
imp 50885 89
imp 50886 89
all 50887
imp 50888 89
spec 590 17 3618
spec 50889 5 50890
+ 285 537
= 536 50892
imp 50893 89
all 50894
imp 50895 89
imp 50896 89
all 50897
imp 50898 89
spec 50897 1 3618
+ 127 3015
= 36549 50901
spec 662 0 3618
= 659 1
+ 163 17
= 50905 1
+ 142 3026
= 1 50907
= 50907 1
= 50907 143
refl 50901
law 50911
subst 50910 3015 0 8492 50912
subst 50909 39877 127 46986 50913
subst 50908 50901 127 50914 50912
= 5 127
imp 482 50916
+ 489 17
= 50918 142
imp 50919 89
all 50920
imp 50921 89
imp 50922 89
imp 1155 50923
imp 50924 89
imp 488 50925
imp 50926 89
imp 50917 50927
imp 50928 89
imp 1716 507
= 162 285
imp 50931 89
imp 627 50932
imp 50933 89
imp 50934 89
all 50935
imp 50936 89
imp 821 50937
imp 50938 89
imp 50930 50939
imp 50940 89
imp 1716 16869
= 2895 285
imp 50943 89
all 50944
imp 50945 89
imp 50946 89
imp 563 50947
imp 50948 89
imp 821 50949
imp 50950 89
imp 50942 50951
imp 50952 89
imp 50953 50863
imp 50941 50954
imp 2800 507
= 40485 313
imp 50957 89
imp 1289 50958
imp 50959 89
imp 50960 89
all 50961
imp 50962 89
imp 2808 50963
imp 50964 89
imp 50956 50965
imp 50966 89
imp 2800 7985
= 30835 313
imp 50969 89
all 50970
imp 50971 89
imp 50972 89
imp 627 50973
imp 50974 89
imp 2808 50975
imp 50976 89
imp 50968 50977
imp 50978 89
imp 50979 629
imp 50967 50980
all 50981
= 565 320
imp 50983 89
imp 563 50984
imp 50985 89
imp 50986 89
all 50987
imp 50988 89
imp 488 50989
imp 50990 89
imp 559 50991
imp 50992 89
imp 482 33183
= 490 320
imp 50995 89
all 50996
imp 50997 89
imp 50998 89
imp 467 50999
imp 51000 89
imp 488 51001
imp 51002 89
imp 50994 51003
imp 51004 89
= 468 313
imp 51005 51006
imp 50993 51007
all 51008
all 51009
spec 657 127 3618
spec 51010 17 51011
spec 50982 1 51012
spec 50955 5 51013
mp 50873 51014 3618
mp 50929 51015 3618
subst 50906 127 50901 50915 51016
+ 10787 5
= 1 50905
= 50905 42
refl 518
law 51021
subst 51020 70 10787 36812 51022
subst 51019 518 51018 51023 51022
+ 5 10787
spec 39569 10787 40320
= 659 25
refl 36549
law 51028
subst 51027 70 10787 36812 51029
subst 50904 51025 51018 51026 51030
subst 50904 51018 518 51024 51031
subst 50904 518 50901 51017 51032
mp 50902 50903 51033
intro 51034
mp 664 50900 51035
intro 51036
mp 50899 3618 51037
intro 51038
gen 51039
mp 50875 50891 51040
intro 51041
dne 51042
intro 51043
gen 51044
gen 51045
gen 51046
mp 671 50861 51047
intro 51048
imp 1716 482
+ 618 1
= 51051 285
imp 51052 89
imp 627 51053
imp 51054 89
imp 51055 89
all 51056
imp 51057 89
imp 821 51058
imp 51059 89
imp 51050 51060
imp 51061 89
imp 50953 569
imp 51062 51063
imp 821 51064
imp 50979 632
imp 50967 51066
imp 2808 51067
all 51068
imp 51006 89
imp 467 51070
imp 51071 89
imp 51005 51072
imp 50993 51073
imp 488 51074
all 51075
all 51076
spec 651 127 3618
spec 51077 17 51078
spec 51069 5 51079
spec 51065 1 51080
mp 488 51081 11859
mp 576 51082 3618
mp 501 51083 3618
mp 469 3618 3618
intro 51085
intro 51086
mp 471 51084 51087
intro 51088
dne 51089
mp 469 3618 51090
intro 51091
= 898 1
mp 484 3618 3618
intro 51094
intro 51095
mp 500 3618 51096
intro 51097
dne 51098
mp 482 51099 3618
= 898 13
= 564 1
* 0 5
spec 49 5 3618
= 564 10787
refl 69
law 51106
subst 51105 17 0 3618 51107
subst 51102 51103 0 51104 51108
refl 468
law 51110
subst 51101 69 0 51109 51111
subst 51093 2 1 23987 51112
subst 51093 1 127 51100 51113
mp 469 3618 51114
intro 51115
mp 1772 51092 51116
intro 51117
dne 51118
intro 51119
intro 51120
gen 51121
gen 51122
gen 51123
gen 51124
mp 658 51049 51125
intro 51126
mp 573 3618 3618
intro 51128
intro 51129
mp 575 3618 51130
intro 51131
dne 51132
mp 488 51133 3618
= 898 142
imp 51135 89
imp 1722 51136
imp 51137 89
= 1723 285
imp 51139 89
all 51140
imp 51141 89
imp 51142 89
imp 1722 51143
imp 51144 89
imp 617 51140
imp 51146 89
+ 2950 1
= 51148 313
imp 51149 89
imp 1289 51150
imp 51151 89
imp 1717 89
imp 32795 51153
+ 618 5
= 51155 285
imp 51156 89
imp 675 51157
imp 51158 89
+ 2950 17
= 51160 313
imp 51161 89
imp 1896 51162
imp 51163 89
= 40452 313
imp 51165 89
imp 1289 51166
imp 51167 89
= 142 5
imp 51169 635
imp 51170 89
imp 51168 51171
imp 51164 51172
+ 8819 127
= 51174 320
imp 51175 89
imp 2366 51176
imp 51177 89
+ 679 1
= 51179 320
imp 51180 89
imp 2381 51181
imp 51182 89
imp 16901 34276
imp 51184 89
imp 51183 51185
imp 51178 51186
all 51187
+ 8976 17
= 51189 294
imp 51190 89
imp 2716 51191
imp 51192 89
+ 1293 1
= 51194 294
imp 51195 89
imp 11777 51196
imp 51197 89
imp 51198 34380
imp 51193 51199
all 51200
all 51201
+ 39067 17
= 51203 301
imp 51204 89
imp 10535 51205
imp 51206 89
+ 2388 1
= 51208 301
imp 51209 89
imp 1936 51210
imp 51211 89
imp 51212 637
imp 51207 51213
all 51214
all 51215
all 51216
= 619 361
imp 51218 89
imp 617 51219
imp 51220 89
= 628 361
imp 51222 89
imp 627 51223
imp 51224 89
imp 51225 637
imp 51221 51226
all 51227
all 51228
all 51229
all 51230
spec 644 285 3618
spec 51231 142 51232
spec 51217 127 51233
spec 51202 5 51234
spec 51188 1 51235
spec 51173 17 51236
mp 51159 51237 3618
mp 51147 51238 3618
mp 1717 3618 3618
intro 51240
intro 51241
mp 51154 51239 51242
intro 51243
dne 51244
subst 51152 5 17 51245 3618
intro 51246
mp 617 3618 3618
mp 51139 51248 3618
intro 51249
mp 51147 51247 51250
mp 623 3618 51251
intro 51252
gen 51253
mp 51141 3618 51254
intro 51255
dne 51256
intro 51257
mp 51142 3618 3618
intro 51259
intro 51260
mp 51144 3618 51261
intro 51262
dne 51263
mp 51142 51258 51264
intro 51265
mp 1722 3618 3618
intro 51267
intro 51268
mp 51144 3618 51269
intro 51270
dne 51271
mp 1722 51266 51272
intro 51273
imp 1716 38200
imp 821 51145
imp 51276 89
imp 51275 51277
mp 51276 3618 3618
intro 51279
intro 51280
mp 51278 3618 51281
intro 51282
dne 51283
mp 821 51284 3618
mp 51145 51274 51285
intro 51286
mp 566 3618 3618
intro 51288
intro 51289
mp 568 3618 51290
intro 51291
dne 51292
mp 566 51287 51293
intro 51294
mp 563 3618 3618
intro 51296
intro 51297
mp 568 3618 51298
intro 51299
dne 51300
mp 563 51295 51301
intro 51302
mp 569 51303 3618
mp 51138 3618 51304
intro 51305
gen 51306
mp 571 51134 51307
intro 51308
dne 51309
intro 51310
intro 51311
intro 51312
gen 51313
gen 51314
gen 51315
gen 51316
mp 652 51127 51317
intro 51318
imp 31980 250
imp 45668 51320
spec 3637 183 3638
spec 51321 142 51322
spec 3645 17 3646
mp 11849 51324 11854
mp 45664 51323 51325
intro 51248
intro 51327
mp 622 3618 51328
intro 51329
dne 51330
mp 617 51326 51331
mp 2808 3619 51332
= 293 6
imp 51334 89
all 51335
imp 51336 89
* 208 142
+ 51338 127
= 51339 313
imp 51340 89
imp 51337 51341
imp 51342 89
* 208 17
+ 51344 5
= 51345 313
imp 51346 89
imp 188 51347
imp 51348 89
imp 44243 17069
imp 42974 51350
spec 229 142 3618
spec 51351 17 51352
+ 47557 17
= 51354 320
+ 58 142
= 51356 320
imp 51357 825
imp 51355 51358
imp 50450 51359
= 293 311
imp 51361 89
all 51362
imp 51363 89
+ 48732 127
= 51365 294
+ 49232 285
= 51367 294
imp 51368 219
imp 51366 51369
imp 51364 51370
all 51371
= 287 292
imp 51373 89
all 51374
imp 51375 89
+ 48586 142
= 51377 301
= 1005 301
imp 51379 219
imp 51378 51380
imp 51376 51381
all 51382
all 51383
= 600 377
= 603 377
imp 51386 219
imp 51385 51387
imp 598 51388
all 51389
all 51390
all 51391
all 51392
spec 612 313 3618
spec 51393 1 51394
spec 45373 5 51395
spec 51384 127 51396
spec 51372 17 51397
spec 51360 142 51398
mp 188 51399 3618
mp 51346 51400 3618
mp 51340 51401 3618
mp 50364 51353 51402
= 287 183
imp 51404 89
all 51405
imp 51406 89
+ 45515 142
= 51408 320
+ 58 17
= 51410 320
imp 51411 44243
imp 51409 51412
imp 51407 51413
= 1328 311
imp 51415 89
all 51416
imp 51417 89
+ 48732 285
= 51419 294
+ 49232 127
= 51421 294
imp 51422 219
imp 51420 51423
imp 51418 51424
all 51425
= 1246 292
imp 51427 89
all 51428
imp 51429 89
+ 48586 313
= 51431 301
imp 51432 51380
imp 51430 51433
all 51434
all 51435
spec 45373 127 51395
spec 51436 5 51437
spec 51426 142 51438
spec 51414 17 51439
mp 51337 51440 3618
mp 51340 51441 3618
mp 51346 51442 3618
mp 45621 51403 51443
mp 33503 3618 51444
+ 51338 5
= 51339 51446
= 26588 42
imp 51448 33503
spec 45299 5 45300
spec 51449 51338 51450
= 51408 1
= 51354 51410
subst 7985 142 17 51444 7987
refl 51345
law 51455
subst 51453 17 142 51454 51456
= 1 51354
subst 51458 51345 313 3618 51456
subst 33920 51345 51446 51457 51459
subst 51452 313 51446 51460 3618
mp 51447 51451 51461
mp 633 51445 51462
intro 51463
intro 51464
mp 51346 3618 3618
intro 51466
intro 51467
mp 51348 3618 51468
intro 51469
dne 51470
mp 51346 51465 51471
intro 51472
mp 188 3618 3618
intro 51474
intro 51475
mp 51348 3618 51476
intro 51477
dne 51478
mp 188 51473 51479
intro 51480
+ 2609 17
= 51482 320
imp 51483 89
imp 31970 51484
imp 51485 89
subst 51486 285 208 3618 3618
mp 51349 51481 51487
intro 51488
mp 51340 3618 3618
intro 51490
intro 51491
mp 51342 3618 51492
intro 51493
dne 51494
mp 51340 51489 51495
intro 51496
mp 51337 3618 3618
intro 51498
intro 51499
mp 51342 3618 51500
intro 51501
dne 51502
mp 51337 51497 51503
intro 51504
= 287 5
imp 51506 89
all 51507
imp 51508 89
+ 22386 142
= 51510 320
imp 51511 89
imp 51509 51512
imp 51513 89
subst 51514 285 208 3618 3618
mp 51343 51505 51515
mp 33506 3618 51516
intro 51517
gen 51518
mp 3617 51333 51519
intro 51520
dne 51521
intro 51522
intro 51523
gen 51524
gen 51525
gen 51526
gen 51527
gen 51528
gen 51529
mp 645 51319 51530
intro 51531
s 45303
+ 51533 1
= 51534 45303
imp 51535 89
all 51536
imp 51537 89
spec 196 600 3618
+ 45317 1
= 51540 45303
imp 51541 89
all 51542
imp 51543 89
= 51534 45317
imp 51545 89
all 51546
imp 51547 89
+ 32673 285
s 51549
+ 51550 1
+ 31504 142
= 51551 51552
imp 51553 89
all 51554
imp 51555 89
+ 51552 1
= 51557 5
imp 51558 89
all 51559
imp 51560 89
= 51551 5
imp 51562 89
all 51563
imp 51564 89
imp 51561 51565
imp 51556 51566
* 1245 142
+ 51568 313
s 51569
+ 51570 1
= 51571 17
imp 51572 89
all 51573
imp 51574 89
= 51571 5
imp 51576 89
all 51577
imp 51578 89
imp 123 51579
imp 51575 51580
all 51581
s 600
spec 140 51583 3618
spec 51582 603 51584
spec 51567 600 51585
+ 32320 286
+ 51587 1
= 51588 45317
imp 51589 89
all 51590
imp 51591 89
= 51534 51587
imp 51593 89
all 51594
imp 51595 89
+ 32673 1327
= 51551 51597
imp 51598 89
all 51599
imp 51600 89
+ 51597 1
= 51602 5
imp 51603 89
all 51604
imp 51605 89
imp 51606 51565
imp 51601 51607
+ 599 292
spec 51582 51609 51584
spec 51608 603 51610
+ 32320 292
+ 51612 1
= 51613 51587
imp 51614 89
all 51615
imp 51616 89
= 51534 51612
imp 51618 89
all 51619
imp 51620 89
+ 32673 286
= 51551 51622
imp 51623 89
all 51624
imp 51625 89
+ 51622 1
= 51627 5
imp 51628 89
all 51629
imp 51630 89
imp 51631 51565
imp 51626 51632
+ 599 311
spec 51582 51634 51584
spec 51633 51609 51635
= 51583 51634
= 51533 1
imp 51638 51565
spec 125 51583 3618
spec 51639 51634 51640
= 1 51612
addS 599 127
law 51643
refl 51634
law 51645
subst 51642 51634 51583 51644 51646
mp 51637 51641 51647
mp 51621 51636 51648
+ 32320 1
= 51650 32320
imp 51651 89
all 51652
imp 51653 89
+ 32673 1
= 51655 32673
imp 51656 89
all 51657
imp 51658 89
+ 32673 5
= 51627 51660
imp 51661 89
all 51662
imp 51663 89
imp 51509 51664
imp 51659 51665
+ 51568 1
= 51667 51568
imp 51668 89
all 51669
imp 51670 89
+ 51568 17
+ 51672 1
+ 51568 5
= 51673 51674
imp 51675 89
all 51676
imp 51677 89
imp 123 51678
imp 51671 51679
all 51680
* 1227 285
+ 51682 1
= 51683 127
imp 51684 89
all 51685
imp 51686 89
+ 51682 17
+ 51688 1
= 51689 150
imp 51690 89
all 51691
imp 51692 89
imp 123 51693
imp 51687 51694
all 51695
all 51696
spec 159 599 3618
spec 51697 599 51698
spec 51681 311 51699
spec 51666 292 51700
spec 107 599 3618
mp 51654 51701 51702
mp 598 51703 3618
mp 51617 51649 51704
mp 51596 51611 51705
+ 2582 1
= 51707 45317
imp 51708 89
all 51709
imp 51710 89
= 51588 2582
imp 51712 89
all 51713
imp 51714 89
= 51602 31504
imp 51716 89
all 51717
imp 51718 89
+ 31504 1
= 51720 5
imp 51721 89
all 51722
imp 51723 89
imp 51724 51606
imp 51719 51725
+ 51568 1245
+ 51727 1
= 51728 17
imp 51729 89
all 51730
imp 51731 89
= 51728 5
imp 51733 89
all 51734
imp 51735 89
imp 123 51736
imp 51732 51737
all 51738
spec 140 51609 3618
spec 51739 602 51740
spec 51726 603 51741
* 286 183
+ 51743 1
= 51744 2582
imp 51745 89
all 51746
imp 51747 89
= 51588 51743
imp 51749 89
all 51750
imp 51751 89
* 1327 311
= 51602 51753
imp 51754 89
all 51755
imp 51756 89
+ 51753 1
= 51758 5
imp 51759 89
all 51760
imp 51761 89
imp 51762 51606
imp 51757 51763
* 292 6
spec 51739 51765 51740
spec 51764 602 51766
= 51609 51765
= 51587 1
imp 51769 51606
spec 125 51609 3618
spec 51770 51765 51771
= 1 51743
mulS 292 5
law 51774
refl 51765
law 51776
subst 51773 51765 51609 51775 51777
mp 51768 51772 51778
mp 51752 51767 51779
= 51758 2767
imp 51781 89
all 51782
imp 51783 89
imp 31970 51784
imp 31579 51785
* 1245 17
+ 51787 1
= 51788 1461
imp 51789 89
all 51790
imp 51791 89
imp 123 51792
imp 31583 51793
all 51794
= 1228 127
imp 51796 89
all 51797
imp 51798 89
* 1227 17
+ 51800 1
= 51801 163
imp 51802 89
all 51803
imp 51804 89
imp 123 51805
imp 51799 51806
all 51807
all 51808
spec 172 292 3618
spec 51809 292 51810
spec 51795 6 51811
spec 51786 1 51812
mp 32672 51813 10496
mp 201 51814 3618
mp 51748 51780 51815
mp 51715 51742 51816
= 603 603
spec 51709 17 3618
mp 51818 51819 45431
intro 51820
mp 51711 51817 51821
mp 51592 51706 51822
mp 51548 51586 51823
= 603 600
= 45317 1
imp 51826 51561
spec 125 603 3618
spec 51827 600 51828
= 1 45303
refl 600
law 51831
subst 51830 600 285 3618 51832
subst 51826 285 600 51833 3618
mp 51825 51829 51834
mp 51544 51824 51835
mp 51538 51539 51836
intro 51837
imp 219 89
spec 593 1 3618
spec 592 5 51840
mp 51839 51841 3618
mp 201 51838 51842
intro 51843
dne 51844
intro 51845
intro 51846
intro 51847
gen 51848
gen 51849
gen 51850
gen 51851
gen 51852
gen 51853
mp 613 51532 51854
intro 51855
imp 12398 89
spec 224 5 47783
mp 219 51858 40564
spec 50339 1 50340
subst 12398 1 5 3618 5111
mp 119 51860 51861
mp 123 3618 51862
intro 51863
mp 51857 51859 51864
intro 51865
gen 51866
gen 51867
mp 594 51856 51868
intro 51869
= 468 142
imp 51871 89
imp 467 51872
imp 51873 89
imp 51874 89
all 51875
imp 51876 89
imp 51877 89
all 51878
imp 51879 89
imp 250 51880
spec 480 5 3618
spec 51881 1 51882
mp 250 51883 40708
imp 50875 89
imp 1716 206
imp 632 89
all 51887
imp 51888 89
imp 821 51889
imp 51890 89
imp 51886 51891
imp 51892 89
imp 51893 89
all 51894
imp 51895 89
spec 51894 5 3618
imp 569 51062
imp 632 50967
all 51899
imp 51072 50993
all 51901
all 51902
spec 580 127 3618
spec 51903 17 51904
spec 51900 5 51905
spec 51898 1 51906
mp 472 51907 3618
mp 576 51897 51908
intro 51909
mp 51896 3618 51910
intro 51911
gen 51912
mp 474 3618 51913
intro 51914
dne 51915
mp 51885 3618 51916
intro 51917
gen 51918
mp 477 51884 51919
intro 51920
dne 51921
mp 589 3618 51922
intro 51923
imp 206 7997
+ 23918 1
= 51926 17
imp 51927 89
imp 517 51928
imp 51929 89
imp 51930 89
all 51931
imp 51932 89
imp 250 51933
imp 51934 89
imp 51925 51935
imp 51936 89
spec 587 0 3618
intro 7819
mp 51925 3618 51939
spec 10702 1 10703
mp 250 51941 3618
mp 8116 51942 39880
intro 51943
dne 51944
intro 51945
mp 51934 51940 51946
intro 51947
mp 51937 51938 51948
intro 51949
mp 589 3618 51950
intro 51951
mp 207 51924 51952
intro 51953
dne 51954
gen 51955
gen 51956
mp 591 51870 51957
intro 51958
spec 10702 17 10703
imp 201 250
imp 50207 51961
spec 3637 208 3638
spec 51962 17 51963
spec 3645 1 3646
mp 112 51965 40665
mp 444 51964 51966
mp 471 3618 38156
intro 51968
dne 51969
mp 467 51967 51970
mp 488 51960 51971
mp 11844 51972 40339
intro 51973
dne 51974
intro 51975
mp 559 3618 51976
spec 570 1 3618
mp 472 51978 3618
intro 51979
intro 51980
mp 573 51977 51981
intro 51982
intro 51983
gen 51984
gen 51985
gen 51986
gen 51987
mp 581 51959 51988
intro 51989
spec 38349 1 3618
= 538 536
spec 38338 5 3618
+ 142 8535
= 1 51994
refl 536
law 51996
subst 51995 536 538 3618 51997
mp 51992 51993 51998
intro 51999
mp 38340 51991 52000
intro 52001
mp 38351 3618 52002
intro 52003
gen 52004
mp 541 3618 52005
intro 52006
dne 52007
mp 38343 3618 52008
intro 52009
gen 52010
mp 544 3618 52011
intro 52012
dne 52013
intro 52014
gen 52015
gen 52016
gen 52017
mp 558 51990 52018
intro 52019
imp 501 89
all 52021
imp 52022 89
imp 50953 89
all 52024
imp 52025 89
spec 52024 1 3618
imp 569 50953
imp 632 50979
all 52029
imp 51072 51005
all 52031
all 52032
spec 505 127 3618
spec 52033 17 52034
spec 52030 5 52035
spec 52028 1 52036
mp 472 52037 3618
mp 501 52027 52038
intro 52039
mp 52026 3618 52040
intro 52041
gen 52042
mp 474 3618 52043
intro 52044
dne 52045
mp 52023 3618 52046
intro 52047
gen 52048
mp 477 51884 52049
intro 52050
dne 52051
mp 532 3618 52052
intro 52053
= 5 5
imp 206 52055
+ 59 17
= 52057 17
imp 52058 89
all 52059
imp 52060 89
imp 52061 89
imp 201 52062
imp 52063 89
imp 250 52064
imp 52065 89
imp 52056 52066
imp 52067 89
spec 530 5 3618
intro 7471
mp 52056 3618 52070
mp 52065 52071 51946
intro 52072
mp 52068 52069 52073
intro 52074
mp 532 3618 52075
intro 52076
mp 207 52054 52077
intro 52078
dne 52079
gen 52080
gen 52081
mp 534 52020 52082
intro 52083
mp 484 3618 51976
mp 467 3618 51970
spec 492 5 3618
mp 471 3618 51087
intro 52088
dne 52089
mp 469 52087 52090
intro 52091
mp 494 52086 52092
intro 52093
intro 52094
mp 498 52085 52095
intro 52096
intro 52097
gen 52098
gen 52099
gen 52100
gen 52101
mp 506 52084 52102
intro 52103
imp 50869 89
all 52105
imp 52106 89
imp 50882 89
all 52108
imp 52109 89
= 7 183
imp 52111 89
all 52112
imp 52113 89
+ 49232 5
= 52115 142
imp 52116 89
all 52117
imp 52118 89
imp 52119 89
imp 52114 52120
imp 52121 89
imp 52122 89
all 52123
spec 462 1 3618
spec 461 17 52125
+ 48586 1
= 52127 285
imp 52128 89
imp 38128 52129
imp 52130 89
imp 52131 89
all 52132
imp 52133 89
imp 52134 89
all 52135
imp 52136 89
+ 599 1
= 52138 313
imp 52139 89
imp 47666 52140
imp 52141 89
imp 52142 89
all 52143
imp 52144 89
imp 52145 89
all 52146
imp 52147 89
spec 52146 1 3618
imp 1004 52117
imp 52150 89
spec 52132 5 3618
mp 52116 45475 3618
intro 52153
mp 52151 52152 52154
intro 52155
mp 52134 52149 52156
intro 52157
mp 52148 3618 52158
intro 52159
gen 52160
mp 52118 3618 52161
intro 52162
dne 52163
intro 52164
mp 52119 3618 3618
intro 52166
intro 52167
mp 52121 3618 52168
intro 52169
dne 52170
mp 52119 52165 52171
intro 52172
mp 52114 3618 3618
intro 52174
intro 52175
mp 52121 3618 52176
intro 52177
dne 52178
mp 52114 52173 52179
intro 52180
mp 52122 52181 3618
mp 52137 3618 52182
intro 52183
gen 52184
mp 52124 52126 52185
intro 52186
dne 52187
subst 52110 208 5 49248 52188
mp 52107 3618 52189
intro 52190
gen 52191
mp 211 49231 52192
intro 52193
dne 52194
intro 52195
gen 52196
gen 52197
mp 481 52104 52198
intro 52199
= 451 183
imp 52201 89
all 52202
imp 52203 89
imp 52204 89
imp 449 52205
imp 52206 89
imp 52207 89
all 52208
imp 52209 89
imp 461 52210
all 52211
= 52115 0
imp 52213 89
all 52214
imp 52215 89
imp 52216 89
imp 52114 52217
imp 52218 89
imp 52219 89
all 52220
imp 52221 89
ind 461
+ 58 0
= 52224 0
imp 52225 89
all 52226
imp 52227 89
imp 52228 89
imp 444 52229
imp 52230 89
spec 52220 0 3618
* 208 0
+ 52233 0
= 52234 0
spec 52226 0 3618
* 6 0
+ 52237 0
= 52238 1
mul0 208
law 52240
add0 52233
law 52242
subst 52239 52233 0 52241 52243
mp 52235 52236 52244
intro 52245
mp 52228 50140 52246
intro 52247
mp 52231 52232 52248
intro 52249
mp 52222 52223 52250
+ 602 5
= 52252 311
imp 52253 89
all 52254
imp 52255 89
imp 52256 89
imp 38128 52257
imp 52258 89
imp 52259 89
all 52260
imp 52261 89
mp 455 3618 3618
intro 52263
intro 52264
mp 457 3618 52265
intro 52266
dne 52267
+ 45305 5
= 52269 292
imp 52270 89
all 52271
imp 52272 89
imp 52273 89
imp 47666 52274
imp 52275 89
imp 52276 89
all 52277
imp 52278 89
= 6 311
imp 52280 89
+ 2477 1
= 52282 292
imp 52283 89
all 52284
imp 52285 89
+ 602 183
= 52287 311
imp 52288 89
all 52289
imp 52290 89
imp 52291 89
imp 52286 52292
imp 52293 89
spec 52277 6 3618
imp 48477 89
+ 1952 1
= 52297 5
imp 52298 89
all 52299
imp 52300 89
imp 52296 52301
imp 31970 52302
spec 225 6 3618
spec 52303 311 52304
mp 44518 52305 3618
mp 52281 52306 3618
mp 52286 3618 52307
+ 450 6
= 52309 183
spec 52289 1 3618
+ 599 183
= 52312 1
s 451
s 45292
= 52315 208
refl 52314
law 52317
subst 52316 451 17 3618 52318
addS 450 5
law 52320
subst 52313 52314 183 52319 52321
mp 52310 52311 52322
intro 52323
mp 52291 52308 52324
intro 52325
mp 52294 52295 52326
intro 52327
mp 52279 3618 52328
intro 52329
+ 602 0
= 52331 311
imp 52332 89
all 52333
imp 52334 89
imp 52335 89
imp 45668 52336
imp 52337 89
spec 52277 0 3618
spec 444 127 3618
mp 45668 3618 52340
* 311 208
+ 52342 0
= 52343 183
spec 52333 208 3618
+ 51765 0
= 52346 1
+ 450 311
= 51609 1
+ 64 1
+ 64 183
= 52350 52351
= 1 292
subst 50214 6 311 3618 50438
refl 311
law 52355
subst 52353 311 6 52354 52356
+ 58 6
refl 52358
law 52359
subst 52352 6 311 52357 52360
subst 52349 52309 183 52322 52361
mulS 311 1
law 52363
add0 52342
law 52365
subst 52347 52342 52348 52364 52366
subst 52347 52348 183 52362 52367
mp 52344 52345 52368
intro 52369
mp 52335 52341 52370
intro 52371
mp 52338 52339 52372
intro 52373
mp 52279 3618 52374
intro 52375
mp 52281 52330 52376
intro 52377
dne 52378
mp 52279 3618 52379
intro 52380
gen 52381
mp 454 52268 52382
intro 52383
dne 52384
intro 52385
mp 457 3618 45459
intro 52387
dne 52388
mp 449 52386 52389
mp 52262 3618 52390
intro 52391
gen 52392
mp 460 3618 52393
intro 52394
dne 52395
intro 52396
gen 52397
mp 52212 52251 52398
gen 52399
mp 463 52200 52400
intro 52401
gen 51966
mp 445 52402 52403
intro 52404
= 51 262
imp 52406 89
all 52407
imp 52408 89
imp 52409 89
imp 260 52410
imp 52411 89
= 51 303
imp 52413 89
all 52414
imp 52415 89
imp 52416 89
imp 300 52417
imp 52418 89
= 51 338
imp 52420 89
all 52421
imp 52422 89
imp 52423 89
imp 336 52424
imp 52425 89
+ 376 3301
= 52427 3303
imp 52428 89
all 52429
imp 52430 89
imp 52431 89
all 52432
imp 52433 89
+ 390 3301
= 52435 3315
imp 52436 89
all 52437
imp 52438 89
imp 52439 89
all 52440
imp 52441 89
imp 52442 89
imp 52434 52443
imp 52444 89
imp 52445 89
imp 13536 52446
imp 52447 89
imp 360 52448
imp 52426 52449
imp 329 52450
imp 52419 52451
imp 291 52452
all 52453
all 52454
all 52455
all 52456
all 52457
imp 52412 416
imp 52459 89
imp 52460 89
imp 52458 52461
imp 52462 89
imp 52463 89
imp 284 52464
imp 52465 89
imp 52466 89
imp 52412 52467
imp 52468 89
imp 52469 89
all 52470
imp 52471 89
imp 52472 89
all 52473
imp 52474 89
imp 52475 89
all 52476
imp 52477 89
spec 437 51 3618
s 13064
= 254 52480
imp 52481 89
all 52482
imp 52483 89
* 1 52480
+ 52485 51
= 51 52486
imp 52487 89
all 52488
imp 52489 89
imp 52490 89
imp 52484 52491
imp 52492 89
* 286 51
s 52494
= 293 52495
imp 52496 89
all 52497
imp 52498 89
* 1 52495
+ 52500 142
= 51 52501
imp 52502 89
all 52503
imp 52504 89
imp 52505 89
imp 52499 52506
imp 52507 89
* 330 51
s 52509
= 184 52510
imp 52511 89
all 52512
imp 52513 89
* 1 52510
+ 52515 17
= 51 52516
imp 52517 89
all 52518
imp 52519 89
imp 52520 89
imp 52514 52521
imp 52522 89
imp 360 40879
imp 52523 52524
imp 329 52525
imp 52508 52526
imp 291 52527
all 52528
all 52529
all 52530
all 52531
all 52532
imp 52493 416
imp 52534 89
imp 52535 89
imp 52533 52536
imp 52537 89
imp 52538 89
imp 284 52539
imp 52540 89
imp 52541 89
imp 52493 52542
imp 52543 89
imp 52544 89
all 52545
imp 52546 89
imp 52547 89
all 52548
imp 52549 89
spec 52476 51 3618
= 0 277
imp 52552 89
all 52553
imp 52554 89
imp 52555 89
imp 275 52556
imp 52557 89
= 0 322
imp 52559 89
all 52560
imp 52561 89
imp 52562 89
imp 319 52563
imp 52564 89
= 0 353
imp 52566 89
all 52567
imp 52568 89
imp 52569 89
imp 351 52570
imp 52571 89
+ 376 2388
= 52573 2413
imp 52574 89
all 52575
imp 52576 89
imp 52577 89
all 52578
imp 52579 89
+ 390 2388
= 52581 2421
imp 52582 89
all 52583
imp 52584 89
imp 52585 89
all 52586
imp 52587 89
imp 52588 89
imp 52580 52589
imp 52590 89
imp 52591 89
imp 2384 52592
imp 52593 89
imp 52572 52594
imp 52523 52595
imp 52565 52596
imp 52508 52597
imp 291 52598
all 52599
all 52600
all 52601
all 52602
all 52603
imp 52558 89
imp 52493 52605
imp 52606 89
imp 52607 89
imp 52604 52608
imp 52609 89
imp 52610 89
imp 52558 52611
imp 52612 89
imp 52613 89
imp 52493 52614
imp 52615 89
imp 52616 89
all 52617
imp 52618 89
spec 52548 0 3618
= 246 52480
imp 52621 89
all 52622
imp 52623 89
+ 52485 0
= 0 52625
imp 52626 89
all 52627
imp 52628 89
imp 52629 89
imp 52624 52630
imp 52631 89
= 312 52495
imp 52633 89
all 52634
imp 52635 89
+ 52500 127
= 0 52637
imp 52638 89
all 52639
imp 52640 89
imp 52641 89
imp 52636 52642
imp 52643 89
= 7 52510
imp 52645 89
all 52646
imp 52647 89
+ 52515 5
= 0 52649
imp 52650 89
all 52651
imp 52652 89
imp 52653 89
imp 52648 52654
imp 52655 89
imp 52656 2453
imp 52523 52657
imp 52644 52658
imp 52508 52659
imp 291 52660
all 52661
all 52662
all 52663
all 52664
all 52665
imp 52632 89
imp 52493 52667
imp 52668 89
imp 52669 89
imp 52666 52670
imp 52671 89
imp 52672 89
imp 52632 52673
imp 52674 89
imp 52675 89
imp 52493 52676
imp 52677 89
spec 52617 51 3618
+ 253 0
= 52680 52480
spec 52482 0 3618
= 52680 1
= 1 52480
= 52480 1
= 52480 208
refl 52480
law 52687
subst 52686 13064 51 13069 52688
subst 52685 253 6908 6959 52689
subst 52684 52480 6908 52690 52688
= 52680 48510
refl 52680
law 52693
subst 52692 253 6908 6959 52694
subst 52683 7072 6908 7076 52695
subst 52683 6908 52480 52691 52696
mp 52681 52682 52697
intro 52698
mp 52484 3618 52699
* 0 52480
+ 52701 51
= 51 52702
spec 52488 0 3618
= 1 52702
= 52702 1
+ 0 51
spec 3 51 3618
= 52702 48505
= 52701 1
* 0 6908
spec 49 6908 3618
= 52701 48
refl 52701
law 52714
subst 52713 52480 6908 52690 52715
subst 52710 52711 0 52712 52716
refl 52702
law 52718
subst 52709 52701 0 52717 52719
subst 52706 52707 51 52708 52720
subst 52705 52702 51 52721 52719
mp 52703 52704 52722
intro 52723
mp 52490 52700 52724
intro 52725
mp 52493 3618 52726
= 6908 52480
spec 52622 51 3618
mp 52728 52729 52691
intro 52730
mp 52624 3618 52731
+ 52701 0
= 0 52733
spec 52627 0 3618
= 1 52733
= 52733 1
= 52733 48510
refl 52733
law 52739
subst 52738 52701 0 52717 52740
subst 52737 5126 0 5128 52741
subst 52736 52733 0 52742 52740
mp 52734 52735 52743
intro 52744
mp 52629 52732 52745
intro 52746
mp 52632 3618 52747
= 287 285
imp 52749 89
all 52750
imp 52751 89
spec 196 142 3618
= 2 285
imp 52754 89
all 52755
imp 52756 89
= 1328 0
imp 52758 89
all 52759
imp 52760 89
imp 112 10491
imp 52761 52762
spec 36056 0 36057
spec 52763 142 52764
mp 291 52765 3618
spec 112 142 3618
mp 52757 52766 52767
mp 52752 52753 52768
intro 52769
dne 52770
intro 52771
intro 52772
intro 52773
intro 52774
intro 52775
gen 52776
gen 52777
gen 52778
gen 52779
gen 52780
mp 52666 3618 52781
mp 52632 52727 52747
intro 52783
mp 52669 52782 52784
intro 52785
mp 52672 52748 52786
intro 52787
mp 52675 52727 52788
intro 52789
mp 52678 52679 52790
intro 52791
mp 52619 52620 52792
intro 52793
mp 52550 52551 52794
intro 52795
mp 52478 52479 52796
intro 52797
gen 52798
mp 440 52405 52799
intro 52800
spec 213 1 3618
mp 207 52802 51944
intro 52803
gen 52804
mp 252 52801 52805
intro 52806
imp 132 89
= 236 235
= 235 37773
imp 52810 38176
imp 48452 52811
= 37773 236
imp 52813 633
imp 39700 52814
all 52815
spec 241 5 3618
spec 52816 17 52817
spec 52812 1 52818
imp 50171 825
spec 221 17 3618
spec 52820 5 52821
mp 52808 52822 3618
mp 836 52819 52823
* 127 6
= 1 52825
refl 235
law 52827
subst 52826 235 236 3618 52828
mp 52809 52824 52829
subst 508 5 17 52830 7471
mp 37 3618 52831
intro 52832
= 37773 235
imp 52834 45291
imp 147 52835
* 142 208
= 52837 236
imp 52838 51169
imp 40370 52839
all 52840
spec 241 17 3618
spec 52841 5 52842
spec 52836 1 52843
mp 132 52844 3618
mp 237 52845 3618
mp 37 3618 52846
intro 52847
mp 52808 52833 52848
intro 52849
dne 52850
intro 52851
gen 52852
gen 52853
gen 52854
mp 245 52807 52855
intro 52856
= 49693 0
= 142 143
= 1 10409
refl 39877
law 52861
subst 52860 39877 127 46986 52862
subst 52859 0 1 39880 52863
subst 16902 128 17 3618 52864
intro 52865
= 52350 0
= 46677 0
imp 52868 206
spec 233 64 3618
spec 52869 1 52870
+ 36890 5
= 52872 1
= 1 50180
mulS 1 5
law 52875
refl 49693
law 52877
subst 52874 49693 52350 52876 52878
subst 52873 49693 0 3618 52879
mp 52867 52871 52880
mp 206 52866 52881
intro 52882
+ 52825 49693
+ 52825 0
= 52884 52885
+ 1 50180
= 52887 48510
= 50180 0
imp 52888 52889
+ 1 50185
= 52891 13
= 50185 5
imp 52892 52893
all 52894
spec 46 49693 3618
spec 52895 0 52896
spec 52890 52825 52897
* 142 183
+ 52899 50180
= 52900 1
* 128 6
* 26550 183
= 52903 1
* 17 6
* 127 183
= 52906 1
+ 52899 0
= 1 52908
add0 52825
law 52910
refl 52885
law 52912
subst 52909 52885 52825 52911 52913
= 1 52899
refl 52825
law 52916
subst 52915 52825 52905 3618 52917
subst 52907 52825 52885 52914 52918
* 1 183
= 52903 52920
refl 52902
law 52922
subst 52921 128 17 3618 52923
subst 52904 52905 52885 52919 52924
+ 36771 127
+ 64 52926
+ 1 52927
= 1 52903
* 30648 6933
* 39537 28996
= 52931 1
+ 1 64
+ 52933 52926
+ 48745 1
+ 5 46677
= 52935 52936
spec 22 64 46053
spec 52937 52926 52938
* 1 6933
* 127 6933
+ 52940 52941
* 5 28996
* 142 28996
+ 52943 52944
= 52945 1
+ 52933 52941
+ 48745 52944
= 52948 52935
= 52944 1
+ 127 36771
spec 26589 36771 26590
+ 3014 163
+ 16397 161
= 52954 1
+ 127 163
+ 142 161
= 52957 143
refl 52956
law 52959
subst 52958 163 36771 37809 52960
= 52954 49038
refl 52953
law 52963
subst 52962 3014 127 16403 52964
subst 52955 52956 52951 52961 52965
spec 16415 5 16421
subst 52950 52953 52951 52966 52967
subst 52950 52951 52926 52952 52968
refl 52947
law 52970
subst 52949 52941 52926 52969 52971
+ 1 52944
= 52945 52973
= 52943 1
+ 52 64
+ 10731 36890
+ 1 36890
= 52977 52978
refl 52976
law 52980
subst 52979 52 1 23991 52981
spec 46159 5 46160
subst 52975 52976 52933 52982 52983
refl 52942
law 52985
subst 52974 52940 52933 52984 52986
subst 52946 52947 52934 52972 52987
* 39537 1
+ 59 537
= 52989 52990
spec 79 127 46170
spec 52991 6933 52992
subst 52932 52942 52934 52988 52993
subst 52932 52934 52928 52939 52994
* 30648 6
* 39537 183
= 52997 52989
refl 52996
law 52999
subst 52998 6 6933 48494 53000
spec 26589 1 26590
subst 52921 128 30648 53002 52923
subst 52904 52996 52930 53001 53003
subst 52904 52930 52928 52995 53004
subst 52929 52902 52928 53005 52923
+ 52926 52933
+ 1804 142
+ 53008 48745
= 53009 1
+ 64 127
+ 1 53011
+ 36771 53012
+ 36890 142
+ 5 53014
+ 1804 53015
= 53016 1
+ 36771 53011
+ 1 53018
+ 1804 53014
+ 5 53020
= 53021 8
+ 1804 46677
+ 36890 47935
= 53023 53024
spec 48930 64 48931
spec 53025 127 53026
refl 53019
law 53028
subst 53022 53018 52927 53027 53029
spec 48930 1 48931
spec 47937 53011 53031
subst 53017 53019 52928 53030 53032
+ 127 52933
+ 36771 53034
+ 142 48745
+ 1804 53036
= 53037 47935
= 53036 1
+ 127 64
+ 1 53040
+ 142 36890
+ 5 53042
= 53043 8
spec 26589 64 26590
refl 53041
law 53046
subst 53044 53040 53011 53045 53047
spec 30681 64 46459
subst 53039 53041 53012 53048 53049
refl 53035
law 53051
subst 53038 53034 53012 53050 53052
+ 53008 1
+ 1804 143
= 53054 53055
+ 36718 5
+ 53057 1
= 53058 48927
all 53059
spec 23 36771 3618
spec 53060 127 53061
spec 53056 52933 53062
subst 53010 53035 53013 53053 53063
subst 53010 53013 52928 53033 53064
+ 52926 49693
+ 53008 50180
= 53067 53054
= 50180 1
= 50180 59
subst 53070 6 6933 48494 52878
subst 53069 52940 52933 52984 53071
refl 53066
law 53073
subst 53068 49693 52933 53072 53074
= 52900 52887
= 52899 1
= 52899 537
subst 53078 6 6933 48494 52917
subst 53077 52941 52926 52969 53079
refl 52884
law 53081
subst 53076 52825 52926 53080 53082
subst 52901 53066 53007 53075 53083
subst 52901 53007 52928 53065 53084
subst 52901 52928 52902 53006 53085
subst 52901 52902 52885 52925 53086
mp 52886 52898 53087
mp 52858 52883 53088
mp 45291 3618 53089
intro 53090
gen 53091
mp 131 3618 53092
intro 53093
dne 53094
intro 53095
intro 53096
gen 53097
gen 53098
gen 53099
mp 242 52857 53100
intro 53101
+ 5 208
= 53103 0
= 208 0
imp 53104 53105
imp 232 53106
all 53107
= 48510 0
imp 53109 7997
ind 232
mp 53110 53111 51939
= 9 0
nz 8
law 53114
s 18
= 53116 1
+ 17 6
= 1 53118
addS 5 1
law 53120
refl 53103
law 53122
subst 53119 53103 9 53121 53123
subst 53117 53103 0 3618 53124
mp 53113 53115 53125
intro 53126
dne 53127
intro 53128
intro 53129
gen 53130
mp 53108 53112 53131
gen 53132
mp 234 53102 53133
intro 53134
spec 31983 1 31984
spec 38142 5 53136
spec 44886 1 44887
mp 123 53138 3618
mp 202 53139 3618
mp 201 53137 53140
mp 219 53141 3618
mp 39636 39637 53142
intro 53143
dne 53144
intro 53145
intro 53146
gen 53147
gen 53148
mp 230 53135 53149
intro 53150
mp 207 52802 3618
= 293 127
imp 53153 89
all 53154
imp 53155 89
spec 53154 1 3618
+ 292 5
= 53158 1
= 1 148
refl 150
law 53161
subst 53160 150 17 3618 53162
subst 483 17 150 53163 16845
= 53158 143
+ 51 30648
+ 127 208
+ 142 6
= 1 53168
= 53168 1
+ 142 6933
= 53171 1
+ 51 26550
= 53173 246
refl 30677
law 53175
subst 53174 128 30648 53002 53176
+ 142 246
+ 51 143
= 53178 53179
spec 26601 51 26602
spec 53180 1 53181
subst 53172 30677 53166 53177 53182
= 53168 143
refl 53167
law 53185
subst 53184 208 246 48524 53186
subst 53170 30676 53166 53183 53187
subst 53169 53167 53166 53188 53186
+ 29016 1
+ 10267 5
= 53191 1
+ 10267 1
= 53193 53179
spec 7038 127 7039
spec 53194 1 53195
subst 53192 30677 53166 53177 53196
= 53158 13
refl 312
law 53199
subst 53198 311 29016 46996 53200
subst 53159 53190 53166 53197 53201
subst 53159 53166 53167 53189 53202
subst 53165 208 5 49248 53203
subst 53159 150 17 53164 53204
mp 38137 53157 53205
intro 53206
mp 53156 3618 53207
intro 53208
gen 53209
mp 211 53152 53210
intro 53211
dne 53212
mp 38140 3618 53213
intro 53214
= 127 128
subst 53216 0 1 39880 39888
subst 32795 25 5 3618 53217
mp 37 3618 53218
intro 53219
dne 53220
mp 38140 3618 53221
intro 53222
mp 207 53215 53223
intro 53224
dne 53225
mp 38140 3618 53226
intro 53227
gen 53228
mp 122 3618 53229
intro 53230
dne 53231
intro 53232
intro 53233
gen 53234
gen 53235
mp 226 53151 53236
intro 53237
imp 201 89
= 8 183
imp 53240 89
all 53241
imp 53242 89
imp 53239 53243
all 53244
imp 221 53245
all 53246
imp 112 89
imp 53248 1519
all 53249
ind 221
mp 112 3618 40665
intro 53252
dne 53253
intro 53254
gen 53255
mp 53250 53251 53256
spec 190 1 3618
spec 189 17 53258
spec 52820 1 3618
imp 1053 51337
spec 190 17 3618
spec 53261 1 53262
mp 136 53263 3618
subst 31980 208 5 49248 53264
mp 38140 3618 53265
intro 53266
mp 756 53260 53267
mp 748 53259 53268
subst 50167 208 5 49248 53269
mp 38052 3618 53270
intro 53271
gen 53272
mp 211 53152 53273
intro 53274
dne 53275
mp 53243 3618 53276
intro 53277
spec 112 6 3618
subst 50100 0 1 39880 53279
mp 53243 3618 53280
intro 53281
mp 207 53278 53282
intro 53283
dne 53284
intro 53285
gen 53286
intro 53287
gen 53288
mp 53247 53257 53289
mp 222 53238 53290
intro 53291
imp 53105 89
= 6 208
imp 53294 89
all 53295
imp 53296 89
imp 53293 53297
imp 213 53298
all 53299
= 0 208
imp 53301 89
all 53302
imp 53303 89
imp 7998 53304
ind 213
mp 7997 3618 7819
intro 53307
dne 53308
intro 53309
mp 53305 53306 53310
= 208 208
spec 53295 1 3618
refl 208
law 53314
mp 53312 53313 53315
intro 53316
intro 53317
intro 53318
gen 53319
mp 53300 53311 53320
mp 214 53292 53321
intro 53322
mp 201 53137 3618
spec 125 1 3618
spec 124 5 53325
subst 508 5 1 3618 7471
mp 12398 53326 53327
mp 219 53324 53328
mp 39636 39637 53329
intro 53330
intro 53331
gen 53332
gen 53333
mp 205 53323 53334
intro 53335
nz 1
law 53337
= 53103 23922
+ 1 6
= 53340 48510
= 6 0
imp 53341 53342
+ 1 183
= 53344 13
= 183 5
imp 53345 53346
all 53347
spec 46 208 3618
spec 53348 0 53349
spec 53343 5 53350
= 53118 1
subst 48462 5 23922 39980 3618
+ 17 6933
= 53354 1
+ 17 246
= 53356 48471
spec 46306 51 46307
spec 53357 1 53358
subst 53355 7036 48459 48469 53359
= 53118 25
subst 53361 208 246 48524 53123
subst 53352 47432 48459 53360 53362
subst 53352 48459 7 48499 53363
subst 53352 7 23922 53353 53364
mp 53339 53351 53365
mp 53105 53338 53366
mp 89 3618 53367
intro 53368
gen 53369
mp 194 3618 53370
intro 53371
dne 53372
intro 53373
gen 53374
mp 197 53336 53375
intro 53376
spec 50448 1 3618
+ 311 5
= 53379 208
subst 508 5 25 39858 7471
= 53379 1
+ 51 42
s 25
s 150
= 1 53385
= 53385 1
+ 42 51
+ 1613 51
= 53389 1
+ 1 28996
spec 47433 17 47435
+ 1 7533
+ 5 30667
= 53394 8
refl 53393
law 53396
subst 53395 7533 28996 30672 53397
= 39638 46304
spec 22 17 46053
spec 53399 51 53400
subst 53390 53393 53391 53398 53401
subst 53390 53391 53383 53392 53402
s 42
= 1 53389
+ 42 0
s 53406
+ 1613 0
s 53408
= 53409 208
add0 42
law 53411
refl 53407
law 53413
subst 53410 53406 42 53412 53414
addS 42 0
law 53416
subst 53390 53407 53404 53415 53417
refl 53388
law 53419
subst 53405 53388 53404 53418 53420
= 53385 208
refl 53384
law 53423
subst 53422 25 42 39144 53424
subst 53387 53404 53388 53421 53425
subst 53387 53388 53383 53403 53426
subst 53386 53384 53383 53427 53424
+ 29016 5
= 53429 1
+ 51 150
= 53431 246
refl 48471
law 53433
subst 53432 25 42 39144 53434
= 53190 30677
spec 7038 17 7039
spec 53436 1 53437
subst 53430 48471 53383 53435 53438
= 53379 13
refl 184
law 53441
subst 53440 183 28996 48887 53442
subst 53382 48470 53383 53439 53443
subst 53382 53383 53384 53428 53444
subst 53380 25 5 53381 53445
mp 185 53378 53446
intro 53447
mp 50450 3618 53448
intro 53449
gen 53450
mp 122 3618 53451
intro 53452
dne 53453
intro 53454
gen 53455
gen 53456
mp 191 53377 53457
intro 53458
spec 145 1 3618
+ 128 5
= 53461 18
= 31162 128
= 26550 127
imp 53463 53464
= 39772 8
= 31020 5
imp 53466 53467
all 53468
spec 40 128 3618
spec 53469 17 53470
spec 53465 5 53471
+ 26550 17
= 53473 1
+ 1 1613
+ 148 5
= 1 53476
= 53476 1
+ 1551 5
= 53479 1
+ 5 30648
spec 32 127 46322
+ 17 26550
= 53483 25
refl 46304
law 53485
subst 53484 128 30648 53002 53486
+ 17 143
= 39647 53488
spec 46017 127 46018
spec 53489 1 53490
subst 53480 46304 53481 53487 53491
subst 53480 53481 53475 53482 53492
= 53476 13
refl 174
law 53495
subst 53494 150 1613 39416 53496
subst 53478 39638 53475 53493 53497
subst 53477 174 53475 53498 53496
+ 30648 5
+ 39537 17
= 53501 1
+ 1 150
+ 5 148
= 53504 8
refl 53503
law 53506
subst 53505 150 1613 39416 53507
+ 39537 1
= 53509 30680
spec 22 127 46053
spec 53510 5 53511
subst 53502 53503 53475 53508 53512
= 53473 42
refl 53461
law 53515
subst 53514 128 30648 53002 53516
subst 53474 53500 53475 53513 53517
subst 53474 53475 174 53499 53518
subst 53474 174 18 3618 53519
mp 53462 53472 53520
mp 129 53460 53521
intro 53522
mp 147 3618 53523
intro 53524
gen 53525
mp 177 3618 53526
intro 53527
dne 53528
intro 53529
gen 53530
gen 53531
gen 53532
mp 182 53459 53533
intro 53534
+ 2070 1
= 53536 161
imp 53537 89
all 53538
imp 53539 89
+ 15600 1
= 53541 2070
imp 53542 89
all 53543
imp 53544 89
+ 36771 537
+ 2070 53546
= 53547 161
spec 53543 53546 3618
+ 1804 64
+ 15600 53550
= 53551 2609
= 1 23806
refl 928
law 53554
subst 53553 928 142 3618 53555
subst 7985 142 928 53556 7987
* 23806 5
+ 1804 53558
+ 15600 53559
* 23806 1
= 53560 53561
= 1 26550
refl 128
law 53564
subst 53563 128 17 3618 53565
subst 483 17 128 53566 16845
= 53560 1
+ 36771 36718
+ 22386 53569
+ 64 53570
* 928 128
* 23806 26550
= 1 53573
= 53573 1
* 39544 30648
+ 17 313
* 53577 39537
= 53578 1
+ 64 36771
+ 22386 36718
+ 53580 53581
+ 36890 1804
+ 2474 15601
+ 53583 53584
= 53585 1
+ 36771 53581
+ 64 53587
+ 1804 53584
+ 36890 53589
= 53590 46677
+ 1804 31145
+ 2474 47935
= 53592 53593
spec 48930 22386 48931
spec 53594 36718 53595
refl 53588
law 53597
subst 53591 53587 53570 53596 53598
+ 53583 1
= 53600 53024
spec 46782 36771 46783
spec 53601 53581 53602
subst 53586 53588 53571 53599 53603
* 5 30648
* 285 30648
+ 53605 53606
* 17 39537
* 313 39537
+ 53608 53609
= 53610 1
+ 53580 53606
+ 53583 53609
= 53613 53600
= 53609 1
+ 1555 2070
+ 679 15600
= 53617 1
+ 22386 2070
+ 2474 15600
= 53620 31145
spec 31172 127 31173
refl 53619
law 53623
subst 53621 2070 36718 53622 53624
+ 1 15600
= 53617 53626
refl 53616
law 53628
subst 53627 1555 22386 31174 53629
subst 53618 53619 53581 53625 53630
* 313 8
+ 679 681
= 53632 53633
spec 40614 1 40615
spec 53634 127 53635
subst 53615 53616 53581 53631 53636
refl 53612
law 53638
subst 53614 53606 53581 53637 53639
+ 1 53609
= 53610 53641
= 53608 1
+ 59 36771
+ 69 1804
= 53645 48767
refl 53644
law 53647
subst 53646 59 64 47990 53648
spec 10754 1 10755
spec 72 127 53650
subst 53643 53644 53580 53649 53651
refl 53607
law 53653
subst 53642 53605 53580 53652 53654
subst 53611 53612 53582 53640 53655
* 53577 1
+ 70 681
= 53657 53658
* 150 1
+ 489 59
= 53660 53661
all 53662
spec 80 5 3618
spec 53663 285 53664
spec 53659 30648 53665
subst 53579 53607 53582 53656 53666
subst 53579 53582 53571 53604 53667
* 39544 128
* 53577 26550
= 53670 53657
refl 53669
law 53672
subst 53671 128 30648 53002 53673
* 1 26550
= 53573 53675
spec 14516 5 14517
refl 53572
law 53678
subst 53676 928 39544 53677 53679
subst 53575 53669 53576 53674 53680
subst 53575 53576 53571 53668 53681
subst 53574 53572 53571 53682 53679
+ 22386 36771
+ 64 53684
+ 36718 53685
+ 2474 1804
+ 36890 53687
+ 15601 53688
= 53689 1
+ 36718 53684
+ 64 53691
+ 15601 53687
+ 36890 53693
= 53694 46677
= 53693 1
+ 36718 36771
+ 22386 53697
+ 15601 1804
+ 2474 53699
= 53700 31145
+ 15601 1
+ 1 15601
= 53702 53703
spec 15 36718 3618
spec 53704 36771 53705
refl 53698
law 53707
subst 53701 53697 53569 53706 53708
+ 15601 31145
+ 2474 53702
= 53710 53711
+ 37587 8
+ 37587 1
+ 5 53714
= 53713 53715
all 53716
spec 34 36718 3618
spec 53717 22386 53718
spec 53712 36771 53719
subst 53696 53698 53570 53709 53720
refl 53692
law 53722
subst 53695 53691 53570 53721 53723
+ 15601 46677
+ 36890 53702
= 53725 53726
spec 53717 64 53718
spec 53727 53684 53728
subst 53690 53692 53571 53724 53729
+ 36771 28313
+ 36718 53731
+ 15601 53559
= 53733 53702
= 53559 1
+ 64 22386
+ 36771 53736
+ 36890 2474
+ 1804 53738
= 53739 1
+ 36771 22386
+ 64 53741
+ 1804 2474
+ 36890 53743
= 53744 46677
spec 48768 22386 48769
refl 53742
law 53747
subst 53745 53741 53684 53746 53748
spec 53025 22386 53026
subst 53740 53742 53685 53749 53750
= 53559 47935
= 53558 1
* 39544 1
* 53577 5
= 53755 1
+ 59 1555
+ 69 679
= 53758 1
+ 64 1555
+ 36890 679
= 53761 46677
refl 53760
law 53763
subst 53762 1555 22386 31174 53764
= 53758 31178
refl 53757
law 53767
subst 53766 59 64 47990 53768
subst 53759 53760 53736 53765 53769
spec 53659 1 53665
subst 53756 53757 53736 53770 53771
= 53558 64
refl 28313
law 53774
subst 53773 928 39544 53677 53775
subst 53753 53754 53736 53772 53776
refl 53731
law 53778
subst 53752 28313 53736 53777 53779
subst 53735 53737 53685 53751 53780
refl 53732
law 53782
subst 53734 53731 53685 53781 53783
+ 1 53559
= 53560 53785
+ 2070 53731
refl 53787
law 53788
subst 53786 2070 36718 53622 53789
subst 53568 53732 53686 53784 53790
subst 53568 53686 53571 53730 53791
subst 53568 53571 53572 53683 53792
subst 53562 128 17 53567 53793
subst 53552 928 142 53557 53794
mp 53548 53549 53795
intro 53796
mp 53545 3618 53797
intro 53798
gen 53799
mp 131 3618 53800
intro 53801
dne 53802
mp 53540 3618 53803
intro 53804
gen 53805
mp 146 3618 53806
intro 53807
dne 53808
intro 53809
intro 53810
gen 53811
gen 53812
gen 53813
gen 53814
mp 173 53535 53815
intro 53816
+ 2856 1
= 53818 148
imp 53819 89
all 53820
imp 53821 89
+ 30961 1
= 53823 2856
imp 53824 89
all 53825
imp 53826 89
+ 2856 8
= 53828 148
spec 53825 8 3618
+ 30961 18
= 53831 30648
= 53831 39784
= 53831 1
+ 5 31269
+ 1 53835
+ 928 128
+ 23806 26550
= 1 53838
= 53838 1
+ 39544 30648
+ 53577 39537
= 53842 1
+ 1 31269
+ 5 53844
spec 32 31269 46322
+ 285 30648
+ 5 53847
+ 313 39537
+ 17 53849
= 53850 25
= 53849 1
+ 1 2856
+ 5 30961
= 53854 8
spec 14516 127 14517
refl 53853
law 53857
subst 53855 2856 31269 53856 53858
spec 14497 1 14498
spec 39105 127 53860
subst 53852 53853 53844 53859 53861
refl 53848
law 53863
subst 53851 53847 53844 53862 53864
+ 53577 1
+ 17 9813
= 53866 53867
spec 46017 285 46018
spec 53868 30648 53869
subst 53843 53848 53845 53865 53870
subst 53843 53845 53836 53846 53871
+ 39544 128
+ 53577 26550
= 53874 53866
refl 53873
law 53876
subst 53875 128 30648 53002 53877
+ 1 26550
= 53838 53879
refl 53837
law 53881
subst 53880 928 39544 53677 53882
subst 53840 53873 53841 53878 53883
subst 53840 53841 53836 53872 53884
subst 53839 53837 53836 53885 53882
+ 31269 13
+ 40103 39614
= 53888 1
+ 1 39544
+ 127 53890
+ 5 53577
+ 142 53892
= 53893 1
+ 127 39544
+ 1 53895
+ 142 53577
+ 5 53897
= 53898 8
+ 142 25
= 53900 53488
spec 26601 5 26602
spec 53901 285 53902
refl 53896
law 53904
subst 53899 53895 53835 53903 53905
spec 30681 39544 46459
subst 53894 53896 53836 53906 53907
+ 285 13
+ 127 53909
+ 313 39614
+ 142 53911
= 53912 143
= 53911 1
+ 1 928
+ 5 23806
= 53916 8
refl 53915
law 53918
subst 53917 928 39544 53677 53919
spec 39105 5 53860
subst 53914 53915 53890 53920 53921
refl 53910
law 53923
subst 53913 53909 53890 53922 53924
+ 40103 1
+ 142 9813
= 53926 53927
spec 28466 285 28467
spec 53928 13 53929
subst 53889 53910 53891 53925 53930
subst 53889 53891 53836 53908 53931
+ 31269 8
+ 40103 18
= 53934 53926
refl 53933
law 53936
subst 53935 8 13 40321 53937
+ 1 18
= 53831 53939
refl 53828
law 53941
subst 53940 2856 31269 53856 53942
subst 53834 53933 53887 53938 53943
subst 53834 53887 53836 53932 53944
subst 53834 53836 53837 53886 53945
subst 53833 128 17 53567 53946
subst 53832 928 142 53557 53947
mp 53829 53830 53948
intro 53949
mp 53827 3618 53950
intro 53951
gen 53952
mp 131 3618 53953
intro 53954
dne 53955
mp 53822 3618 53956
intro 53957
gen 53958
mp 146 3618 53959
intro 53960
dne 53961
intro 53962
intro 53963
gen 53964
gen 53965
gen 53966
gen 53967
mp 160 53817 53968
intro 53969
= 30679 17
spec 50362 8 3618
+ 285 18
= 53973 1
= 53973 13
= 1 31020
subst 53976 26550 127 3618 44172
subst 16869 127 26550 53977 16877
+ 1 39537
+ 31020 5
= 1 53980
= 53980 1
+ 31091 5
= 53983 1
+ 5 26588
spec 32 142 46322
+ 17 928
= 53987 25
spec 10403 1 10404
refl 30680
law 53990
subst 53988 143 26588 53989 53991
+ 17 10401
= 39659 53993
spec 46017 142 46018
spec 53994 1 53995
subst 53984 30680 53985 53992 53996
subst 53984 53985 53979 53986 53997
= 53980 13
spec 10403 5 10404
refl 31162
law 54001
subst 53999 26550 39537 54000 54002
subst 53982 53509 53979 53998 54003
subst 53981 31162 53979 54004 54002
+ 142 13
+ 285 39614
= 54007 1
+ 5 31020
= 54009 8
refl 53879
law 54011
subst 54010 26550 39537 54000 54012
spec 39106 1 39107
spec 26600 5 54014
subst 54008 53879 53979 54013 54015
= 53973 10401
refl 30679
law 54018
subst 54017 8 13 40321 54019
subst 53974 54006 53979 54016 54020
subst 53974 53979 31162 54005 54021
subst 53975 26550 127 53978 54022
subst 53974 128 17 53567 54023
mp 53971 53972 54024
intro 54025
mp 50364 3618 54026
intro 54027
gen 54028
mp 131 3618 54029
intro 54030
dne 54031
mp 39700 3618 54032
intro 54033
gen 54034
mp 131 3618 54035
intro 54036
dne 54037
intro 54038
intro 54039
gen 54040
gen 54041
gen 54042
mp 141 53970 54043
intro 54044
= 23922 1
spec 121 0 3618
= 39876 1
subst 54048 5 1 3618 23924
mp 54046 54047 54049
intro 54050
intro 54051
gen 54052
gen 54053
mp 126 54045 54054
intro 54055
= 48505 208
spec 115 51 3618
= 1 6
subst 54059 208 246 48524 53315
subst 48509 246 208 54060 48507
mp 54057 54058 54061
intro 54062
gen 54063
mp 118 54056 54064
intro 54065
spec 110 1 3618
mp 3 54067 23987
intro 54068
gen 54069
mp 113 54066 54070
intro 54071
= 48510 1
spec 105 0 3618
mp 54073 54074 48514
intro 54075
gen 54076
mp 108 54072 54077
intro 54078
= 13252 0
spec 100 0 3618
mp 54080 54081 23933
intro 54082
gen 54083
mp 103 54079 54084
intro 54085
spec 95 1 3618
mp 56 54087 46575
intro 54088
gen 54089
mp 98 54086 54090
intro 54091
spec 90 51 3618
mp 53 54093 23991
intro 54094
gen 54095
mp 93 54092 54096
intro 54097
* 69 208
* 17 236
= 54099 54100
imp 84 54101
all 54102
* 59 0
* 5 13252
= 54104 54105
ind 84
* 69 0
= 54108 1
= 3015 70
= 1 23918
refl 13252
law 54112
subst 54111 13252 0 23933 54113
refl 23918
law 54115
subst 54110 0 13252 54114 54116
= 1 3015
subst 54118 23918 0 23998 54116
subst 8116 23918 54105 54117 54119
mul0 59
law 54121
subst 54109 0 54105 54120 54122
mp 54106 54107 54123
* 564 6
= 54125 1
+ 82 69
* 564 5
+ 54128 564
= 54129 1
+ 83 69
+ 49171 564
= 54132 1
+ 59 5
* 17 54134
+ 69 17
* 127 54136
= 54137 489
= 1 52905
mulS 5 1
law 54140
refl 236
law 54142
subst 54139 236 54134 54141 54143
refl 54135
law 54145
subst 54138 54134 236 54144 54146
= 1 54137
* 127 468
+ 49171 489
= 54149 54150
spec 26534 59 26535
spec 54151 5 54152
subst 54148 54135 54131 54153 54146
subst 54133 54135 54100 54147 54154
= 54129 48271
refl 54127
law 54157
subst 54156 82 83 3618 54158
subst 54130 54131 54100 54155 54159
mulS 69 1
law 54161
subst 54126 54127 54100 54160 54162
intro 54163
gen 54164
mp 54103 54124 54165
gen 54166
gen 54167
mp 87 54098 54168
intro 54169
* 1586 5
= 54171 1
* 1 18
* 5 1586
= 54174 1
+ 10787 64
+ 36771 36890
= 54177 1
+ 70 64
+ 163 36890
= 54180 40671
spec 66 1 3618
spec 65 5 54182
refl 54179
law 54184
subst 54181 64 59 54183 54185
= 54177 52978
spec 65 17 54182
refl 54176
law 54189
subst 54187 10787 70 54188 54190
subst 54178 54179 77 54186 54191
* 5 128
+ 36771 59
= 54193 54194
spec 73 17 46145
spec 54195 5 54196
subst 54175 54176 77 54192 54197
* 1586 1
* 1 1586
= 54199 54200
spec 66 18 3618
spec 54201 1 54202
subst 54172 54173 77 54198 54203
gen 54204
gen 54205
gen 54206
mp 81 54170 54207
intro 54208
* 17 53103
+ 69 235
= 54210 54211
imp 72 54212
all 54213
* 5 48510
+ 59 23918
= 54215 54216
ind 72
* 17 23922
= 54219 1
= 69 1
+ 59 0
+ 69 0
= 54223 468
refl 54222
law 54225
subst 54224 0 23918 54119 54226
= 1 54223
add0 59
law 54229
subst 54228 54222 59 54230 54226
subst 54221 54222 54216 54227 54231
= 54219 70
refl 54215
law 54234
subst 54233 48510 1 48514 54235
subst 54220 59 54216 54232 54236
mp 54217 54218 54237
* 127 53118
= 54239 1
* 17 9
* 127 53116
= 54242 1
+ 68 17
* 127 18
+ 54245 127
= 54246 1
+ 71 17
+ 564 163
+ 54249 127
= 54250 1
+ 70 17
+ 69 54252
+ 163 127
+ 564 54254
= 54255 565
mulS 17 1
law 54257
subst 52826 235 54252 54258 52828
refl 54253
law 54260
subst 54256 54252 235 54259 54261
+ 54249 1
+ 564 40671
= 54263 54264
+ 51155 1
+ 618 8
= 54266 54267
all 54268
spec 23 69 3618
spec 54269 70 54270
spec 54265 17 54271
subst 54251 54253 54211 54262 54272
= 54246 30648
refl 54244
law 54275
subst 54274 68 71 3618 54276
subst 54247 54248 54211 54273 54277
mulS 17 8
law 54279
subst 54243 54244 54211 54278 54280
= 54239 489
refl 54210
law 54283
subst 54282 53103 9 53121 54284
subst 54240 54241 54211 54281 54285
intro 54286
gen 54287
mp 54214 54238 54288
gen 54289
gen 54290
mp 75 54209 54291
intro 54292
= 236 50019
imp 65 54294
all 54295
= 13252 48
ind 65
= 23918 1
= 1 51103
spec 49 1 3618
refl 48
law 54302
subst 54300 48 0 54301 54303
subst 54299 0 48 54304 23933
mp 54297 54298 54305
= 52905 1
= 54136 1
+ 64 5
* 6 17
= 1 54310
spec 62 1 3618
spec 61 5 54312
refl 50019
law 54314
subst 54311 50019 54309 54313 54315
= 54136 42
refl 54134
law 54318
subst 54317 59 64 3618 54319
subst 54308 54309 50019 54316 54320
subst 54307 54134 50019 54321 54141
intro 54322
gen 54323
mp 54296 54306 54324
gen 54325
mp 67 54293 54326
intro 54327
* 6 208
+ 236 208
= 54329 54330
imp 61 54331
all 54332
+ 13252 0
= 52233 54334
ind 61
= 52237 1
+ 23918 0
= 1 54338
add0 13252
law 54340
refl 54334
law 54342
subst 54339 54334 13252 54341 54343
subst 8116 13252 54334 54344 54114
subst 54337 0 54334 54345 52241
mp 54335 54336 54346
* 183 6
= 54348 1
+ 48732 183
= 54350 1
+ 60 6
+ 69 5
+ 54353 183
= 54354 1
+ 60 5
s 54356
+ 54353 17
s 54358
= 54359 1
+ 54134 1
s 54361
+ 54136 5
s 54363
= 54364 1
+ 54134 208
+ 54136 6
= 54367 53340
refl 54366
law 54369
subst 54368 54134 236 54144 54370
= 1 54367
addS 54134 1
law 54373
subst 54372 54366 54362 54374 54370
subst 54365 54366 54330 54371 54375
= 54359 208
+ 54353 1
+ 468 5
= 54378 54379
+ 898 1
+ 565 5
= 54381 54382
all 54383
spec 29 59 3618
spec 54384 1 54385
spec 54380 5 54386
refl 54357
law 54388
subst 54377 54356 54361 54387 54389
subst 54360 54362 54330 54376 54390
addS 60 5
law 54392
subst 54355 54357 54330 54391 54393
= 54350 53344
subst 54395 58 60 3618 52360
subst 54351 54352 54330 54394 54396
mulS 6 1
law 54398
subst 54349 52358 54330 54397 54399
intro 54400
gen 54401
mp 54333 54347 54402
gen 54403
mp 63 54328 54404
intro 54405
* 51 208
= 54407 208
imp 56 54408
all 54409
* 51 0
= 54411 0
ind 56
mul0 51
law 54414
mp 54412 54413 54415
* 51 6
= 54417 1
+ 55 51
+ 270 51
= 54420 1
+ 55 0
s 54422
+ 270 0
s 54424
= 54425 1
s 55
= 271 208
refl 54427
law 54429
subst 54428 55 1 3618 54430
= 54425 208
add0 55
law 54433
refl 54423
law 54435
subst 54432 54422 55 54434 54436
subst 54426 54427 208 54431 54437
addS 55 0
law 54439
subst 54421 54423 208 54438 54440
mulS 51 1
law 54442
subst 54418 54419 208 54441 54443
intro 54444
gen 54445
mp 54410 54416 54446
mp 57 54406 54447
intro 54448
= 10731 1
+ 13252 1
+ 23918 5
= 54452 1
= 54452 13
refl 54451
law 54455
subst 54454 13252 0 23933 54456
subst 54453 2 1 23987 54457
mulS 1 0
law 54459
subst 54450 54451 1 54458 54460
gen 54461
mp 54 54449 54462
intro 54463
* 0 208
= 54465 0
imp 49 54466
all 54467
= 5146 0
ind 49
mp 54469 54470 7495
* 0 6
= 54472 1
+ 48 0
+ 51103 0
= 54475 1
add0 48
law 54477
subst 54476 48 0 3618 54478
mulS 0 1
law 54480
subst 54473 54474 0 54479 54481
intro 54482
gen 54483
mp 54468 54471 54484
mp 50 54464 54485
intro 54486
= 128 25
imp 54488 45291
= 143 8
imp 54490 51169
all 54491
spec 40 17 3618
spec 54492 5 54493
spec 54489 1 54494
= 1613 1
spec 14 5 48506
subst 54496 13 8 54497 3618
subst 39865 42 8 54498 39144
mp 36 54495 54499
intro 54500
gen 54501
gen 54502
gen 54503
mp 47 54487 54504
intro 54505
+ 17 208
= 54507 53103
imp 54508 37
imp 38 54509
all 54510
= 23922 48510
imp 54512 119
ind 38
subst 54048 48510 1 48514 3618
subst 634 23922 1 54515 39980
intro 54516
mp 54513 54514 54517
= 53384 9
inj 25 8
law 54520
+ 127 6
= 54522 1
subst 54523 53103 9 53121 3618
= 1 54522
addS 17 1
law 54526
refl 54507
law 54528
subst 54525 54507 53384 54527 54529
subst 53387 54507 9 54524 54530
mp 54519 54521 54531
mp 36 3618 54532
intro 54533
intro 54534
gen 54535
mp 54511 54518 54536
gen 54537
gen 54538
mp 41 54506 54539
intro 54540
+ 127 18
= 54542 1
+ 1586 5
= 54544 1
+ 39614 1
= 1603 46704
spec 46017 17 46018
spec 54547 1 54548
= 54544 13
refl 19
law 54551
subst 54550 18 39614 39619 54552
subst 54545 54546 31 54549 54553
= 1 54544
+ 1586 1
= 54556 46703
spec 31164 5 31165
spec 54557 1 54558
subst 54555 19 20 54559 54552
subst 54543 19 31 54554 54560
gen 54561
gen 54562
gen 54563
mp 35 54541 54564
intro 54565
+ 17 13
+ 150 17
= 1 54568
spec 31164 1 31165
spec 46016 5 54570
refl 26
law 54572
subst 54569 26 54567 54571 54573
= 54542 128
refl 20
law 54576
subst 54575 8 13 40321 54577
subst 54543 54567 26 54574 54578
subst 54545 20 26 54579 54559
gen 54580
gen 54581
gen 54582
mp 30 54566 54583
intro 54584
+ 18 208
+ 17 53103
= 54586 54587
imp 21 54588
all 54589
+ 8 0
+ 5 48510
= 54591 54592
ind 21
+ 18 0
= 54595 1
= 18 25
= 1 23922
refl 48510
law 54599
subst 54598 48510 1 48514 54600
subst 54597 1 48510 54601 39982
add0 8
law 54603
subst 54596 8 54592 54602 54604
mp 54593 54594 54605
+ 1586 6
= 54607 1
s 19
s 54544
= 54610 1
s 20
s 54542
= 54613 1
+ 17 9
+ 127 53116
= 54616 128
refl 54615
law 54618
subst 54617 9 53103 53124 54619
= 1 54616
addS 17 8
law 54622
subst 54621 54615 54612 54623 54619
subst 54614 54615 54587 54620 54624
= 54610 208
refl 54609
law 54627
subst 54626 19 20 3618 54628
subst 54611 54612 54587 54625 54629
addS 18 1
law 54631
subst 54608 54609 54587 54630 54632
intro 54633
gen 54634
mp 54590 54606 54635
gen 54636
gen 54637
mp 24 54585 54638
intro 54639
= 53103 48454
imp 14 54641
all 54642
= 48510 2
ind 14
= 1 40353
refl 2
law 54647
subst 54646 2 1 23987 54648
subst 54046 1 2 54649 48514
mp 54644 54645 54650
s 13
= 1 48457
spec 11 1 3618
spec 10 5 54654
subst 54653 48454 54652 54655 48526
= 53116 208
refl 9
law 54658
subst 54657 8 13 3618 54659
subst 53117 54652 48454 54656 54660
subst 53352 9 48454 54661 53121
intro 54662
gen 54663
mp 54643 54651 54664
gen 54665
mp 16 54640 54666
intro 54667
+ 6 208
s 53103
= 54669 54670
imp 10 54671
all 54672
+ 208 0
= 54674 48511
ind 10
+ 6 0
= 54677 1
subst 53294 1 48510 54601 53315
add0 208
law 54680
subst 54678 208 48511 54679 54681
mp 54675 54676 54682
+ 183 6
= 54684 1
s 7
s 48460
= 54687 1
s 9
s 53116
= 54690 208
refl 54689
law 54692
subst 54691 9 53103 53124 54693
= 54687 208
refl 54686
law 54696
subst 54695 7 9 3618 54697
subst 54688 54689 54670 54694 54698
addS 6 1
law 54700
subst 54685 54686 54670 54699 54701
intro 54702
gen 54703
mp 54673 54683 54704
gen 54705
mp 12 54668 54706
intro 54707
+ 0 208
= 54709 208
imp 3 54710
all 54711
= 5126 0
ind 3
mp 54713 54714 5128
+ 0 6
= 54716 1
s 2
s 40353
= 54719 208
refl 54718
law 54721
subst 54720 2 1 3618 54722
addS 0 1
law 54724
subst 54717 54718 208 54723 54725
intro 54726
gen 54727
mp 54712 54715 54728
mp 4 54708 54729"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 10
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 9
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 5
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 11
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 7
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 9
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 6
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 4
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 5
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 1
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 1
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 2
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 1
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 1
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take Peanis.Theory.pa part21.rest 2
theorem result22 : part22.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part22.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 10 result3
    (link Peanis.Theory.pa target part3.rest 9 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 5 result9
    (link Peanis.Theory.pa target part9.rest 5 result10
    (link Peanis.Theory.pa target part10.rest 11 result11
    (link Peanis.Theory.pa target part11.rest 7 result12
    (link Peanis.Theory.pa target part12.rest 9 result13
    (link Peanis.Theory.pa target part13.rest 6 result14
    (link Peanis.Theory.pa target part14.rest 4 result15
    (link Peanis.Theory.pa target part15.rest 5 result16
    (link Peanis.Theory.pa target part16.rest 1 result17
    (link Peanis.Theory.pa target part17.rest 1 result18
    (link Peanis.Theory.pa target part18.rest 2 result19
    (link Peanis.Theory.pa target part19.rest 1 result20
    (link Peanis.Theory.pa target part20.rest 1 result21
    (link Peanis.Theory.pa target part21.rest 2 result22 bodyOk)))))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n0 * n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((n1 = 0) → (n5 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n1) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n1) → False)) → False) → (((∀ n8 : Nat, ((((n1 * n8) + n5) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + n5)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((((((n1 = 0) → (n10 = ((n9 * n9) + n2))) → ((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n1) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n1) → False)) → False) → (((∀ n11 : Nat, ((((n1 * n11) + n10) = ((n9 * n9) + n2)) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n9) + n14) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n0) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, ((((((Nat.succ (Nat.succ 0)) * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11)) + (n0 * n14)) = (n12 + (n0 * n15))) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, ((((n10 + ((Nat.succ (Nat.succ 0)) * n11)) + (n0 * n14)) = (n13 + (n0 * n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n8))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n9) + n14) = ((Nat.succ (Nat.succ 0)) * n4)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n0) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, ((((((Nat.succ (Nat.succ 0)) * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11)) + (n0 * n14)) = (n12 + (n0 * n15))) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, ((((n10 + ((Nat.succ (Nat.succ 0)) * n11)) + (n0 * n14)) = (n13 + (n0 * n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n8))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n5) = n0)) → ((∃ n5 : Nat, ((n0 * n5) = n1)) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n5 : Nat, ((n1 + n5) = (Nat.succ (Nat.succ 0)))) → (n2 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((n1 = 0) → (n5 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n1)) → ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n1)) ∧ (∃ n8 : Nat, (((n1 * n8) + n5) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) ∧ (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + n5)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (∃ n10 : Nat, ((((n1 = 0) → (n10 = ((n9 * n9) + n2))) ∧ ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n1)) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n1)) ∧ (∃ n11 : Nat, (((n1 * n11) + n10) = ((n9 * n9) + n2)))))) ∧ ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + 0)))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n9) + n14) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4))) → (((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n13)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) ∧ (∃ n14 : Nat, (((Nat.succ n13) + n14) = n0))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11)) + (n0 * n14)) = (n12 + (n0 * n15))))) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (((n10 + ((Nat.succ (Nat.succ 0)) * n11)) + (n0 * n14)) = (n13 + (n0 * n15))))))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n6))) + (Nat.succ 0))))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n8))) + 0)))))))))))) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n9) + n14) = ((Nat.succ (Nat.succ 0)) * n4))) → (((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n13)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) ∧ (∃ n14 : Nat, (((Nat.succ n13) + n14) = n0))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11)) + (n0 * n14)) = (n12 + (n0 * n15))))) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (((n10 + ((Nat.succ (Nat.succ 0)) * n11)) + (n0 * n14)) = (n13 + (n0 * n15))))))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n6))) + (Nat.succ 0))))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n8))) + 0)))))))))))) → False)))))))))))))) :=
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
